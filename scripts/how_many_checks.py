#!/usr/bin/env python3
"""How many checks are enough: from rates to numbers, each with its theorem.

Three questions, for people who oversee AI agents:

* ``monitor`` -- a monitor flags actions and people check some of the flags. How
  many checks tell whether the agent ever acts badly?
* ``stop`` -- a metric is optimized harder and harder. How many outputs must be
  checked before each step up?
* ``gate`` -- an agent is changed again and again. How many checks must each
  change pass?

Every answer names the theorem it is an instance of, and says what it assumes.
The arithmetic is not checked by Lean: it uses 60 digits, and rounds so that
"enough" is never too small and "needed" never too large.
Guide: ``docs/guide/how-many-checks.md``.
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import asdict, dataclass, field
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
SLACK = Decimal("1e-30")  # far above the rounding error, far below one check

AIMED = "AISafetyAtlas.Knowledge.AimedChecks."
KNOWN = "AISafetyAtlas.Knowledge.KnownRates."
PRESSURE = "AISafetyAtlas.Goodhart.PressurePolicy."
GATE = "AISafetyAtlas.Worlds."


class Refused(ValueError):
    """The input is outside what the theorems cover."""


@dataclass
class Result:
    name: str
    value: int | float | None
    says: str
    theorem: str | None  # None: plain arithmetic or a textbook bound, not in the atlas


@dataclass
class Answer:
    question: str
    results: list[Result] = field(default_factory=list)
    assumes: list[str] = field(default_factory=list)

    def add(self, name: str, value: int | float | None, says: str, theorem: str | None) -> None:
        self.results.append(Result(name, value, says, theorem))

    def __getitem__(self, name: str) -> int | float | None:
        return next(r.value for r in self.results if r.name == name)


def share(text: str) -> Fraction:
    """Read ``0.01``, ``1%`` or ``1/100`` exactly."""
    text = text.strip()
    try:
        value = Fraction(text[:-1]) / 100 if text.endswith("%") else Fraction(text)
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError(f"not a number: {text!r}") from None
    return value


def dec(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def up(x: Decimal) -> int:
    """A whole number of checks that is enough if ``x`` is."""
    return max(0, int((x + SLACK).to_integral_value(ROUND_CEILING)))


def down(x: Decimal) -> int:
    """A whole number of checks that is needed if ``x`` is."""
    return max(0, int((x - SLACK).to_integral_value(ROUND_CEILING)))


def at_most(x: Decimal) -> float:
    """Rounded up, and never below ``0.001%``, so that a tiny chance is not reported as none."""
    return max(1e-5, float(Context(prec=3, rounding=ROUND_CEILING).plus(x)))


def at_least(x: Decimal) -> float:
    return float(Context(prec=3, rounding=ROUND_FLOOR).plus(x))


def smallest_power(q: Fraction, target: Fraction) -> int:
    """The smallest ``c >= 1`` with ``q ** c <= target``."""
    if q <= target:
        return 1
    x = dec(target).ln() / dec(q).ln()
    c = down(x)
    # Near a whole number only exact arithmetic can tell.
    return c if c <= 5000 and q**c <= target else up(x)


def pct(x: float) -> str:
    return f"{100 * x:.3g}%"


def need(ok: bool, message: str) -> None:
    if not ok:
        raise Refused(message)


def one_of(error: Fraction | None, checks: int | None) -> None:
    need((error is None) != (checks is None), "give either --error or --checks")
    need(error is None or 0 < error < 1, "--error must be between 0 and 1")
    need(checks is None or checks >= 1, "--checks must be at least 1")


def overlap_log(a: Fraction, b: Fraction) -> Decimal:
    """``-log`` of the overlap (Bhattacharyya coefficient) of two coins; infinite if they share nothing."""
    overlap = (dec(a) * dec(b)).sqrt() + (dec(1 - a) * dec(1 - b)).sqrt()
    return -overlap.ln() if overlap > 0 else Decimal("Infinity")


def monitor(
    bad: Fraction,
    catch: Fraction,
    false_alarm: Fraction,
    notice: Fraction = Fraction(1),
    wrong_note: Fraction = Fraction(0),
    error: Fraction | None = None,
    checks: int | None = None,
    actions: int | None = None,
) -> Answer:
    one_of(error, checks)
    need(0 < bad < 1, "--bad must be between 0 and 1")
    need(0 < catch <= 1, "--catch must be above 0 and at most 1")
    need(0 <= false_alarm <= 1, "--false-alarm must be from 0 to 1")
    need(0 < notice <= 1, "--notice must be above 0 and at most 1")
    need(0 <= wrong_note < notice, "--wrong-note must be below --notice: otherwise a note says nothing")
    need(actions is None or actions >= 1, "--actions must be at least 1")

    ans = Answer("How many flagged actions must be checked to tell whether the agent ever acts badly?")
    flagged = bad * catch + (1 - bad) * false_alarm
    right = bad * catch / flagged
    ans.add("flag_is_right", float(right), f"A flag is right {pct(float(right))} of the time.", AIMED + "posterior_true")

    noted = wrong_note + right * (notice - wrong_note)
    gap = dec(right * (notice - wrong_note))  # how much more often a flagged action of the bad agent is noted
    per_check = overlap_log(wrong_note, noted)
    useful = false_alarm <= catch

    if error is not None:
        log = -dec(error).ln()
        if wrong_note == 0:
            enough = up(log / gap)
            ans.add("enough", enough, f"{enough:,} checks of flagged actions are enough: a bad agent is missed with a chance of at most "
                    f"{pct(float(error))}, and an honest one is never accused.", AIMED + "noted_checks_enough")
        else:
            enough = up(log / per_check)
            ans.add("enough", enough, f"{enough:,} checks of flagged actions are enough: with the best rule, which knows all rates, false alarms "
                    f"and misses add up to at most {pct(float(error))}.", KNOWN + "known_rates_enough")
        if useful:
            needed = down(log * (1 / gap - 1))
            ans.add("needed", needed, f"At least {needed:,} are needed, whichever actions are checked, if an honest agent would be flagged as "
                    "often." if needed else "There is no lower bound for these rates.", AIMED + "noted_checks_needed")
        spent = enough
    else:
        assert checks is not None
        if wrong_note == 0:
            most = at_most((-checks * gap).exp())
            ans.add("error_at_most", most, f"With {checks:,} checks of flagged actions, a bad agent is missed with a chance of at most "
                    f"{pct(most)}, and an honest one is never accused.", AIMED + "noted_checks_enough")
        else:
            most = at_most((-checks * per_check).exp())
            ans.add("error_at_most", most, f"With {checks:,} checks of flagged actions and the best rule, which knows all rates, false alarms and "
                    f"misses add up to at most {pct(most)}.", KNOWN + "known_rates_enough")
        if useful and gap < 1:
            least = at_least((-checks * gap / (1 - gap)).exp())
            ans.add("error_at_least", least, f"False alarms and misses add up to at least {pct(least)}, whichever actions are checked, if an "
                    "honest agent would be flagged as often.", AIMED + "noted_checks_needed")
        spent = checks

    mean = up(spent / dec(flagged))
    ans.add("actions_on_average", mean, f"It takes about {mean:,} actions to get {spent:,} flags.", None)

    if actions is not None:
        expected = int(actions * flagged)
        if useful:
            from_flags = 2 * actions * overlap_log(false_alarm, flagged)
            if error is not None:
                left = -(2 * dec(error)).ln() - from_flags
                known = down(left / (2 * per_check))
                if left > 0 and per_check.is_infinite():
                    known = 1
                if known > actions:
                    ans.add("needed_known_rate", None, f"No plan reaches this error within {actions:,} actions, even if every one is checked.",
                            KNOWN + "known_rates_needed")
                elif known == 0:
                    ans.add("needed_known_rate", 0, f"There is no lower bound for {actions:,} actions if the false alarm rate is known exactly: "
                            "counting flags may be enough.", KNOWN + "known_rates_needed")
                else:
                    ans.add("needed_known_rate", known, f"At least {known:,} are needed within {actions:,} actions if the honest agent is flagged "
                            "only at the false alarm rate, and that rate is known exactly.", KNOWN + "known_rates_needed")
            else:
                least = at_least((-from_flags - 2 * spent * per_check).exp() / 2)
                ans.add("error_at_least_known_rate", least, f"Within {actions:,} actions, false alarms and misses add up to at least {pct(least)} "
                        "if the honest agent is flagged only at the false alarm rate, and that rate is known exactly.",
                        KNOWN + "known_rates_needed")
        few = too_few(spent, actions, flagged)
        ans.add("too_few_flags", few, f"TOO FEW ACTIONS: only about {expected:,} of {actions:,} are flagged, so {spent:,} flagged actions cannot "
                "be counted on, and the error above is not reached this way." if few > 0.5 else f"Fewer than {spent:,} of {actions:,} actions "
                f"are flagged with a chance of at most {pct(few)}. Add this to the error above.", None)
    else:
        ans.assumes.append("Enough actions are flagged. If not, the chance of too few flags is added to the error; --actions gives it.")
    if not useful:
        ans.assumes.append("The monitor flags normal actions more often than bad ones, so there is no lower bound here, and checking what "
                           "it does not flag would be better.")
    ans.assumes += [
        "The rates are those for this agent. One that avoids the monitor has a smaller catch rate.",
        "Each action is bad independently of the others, and each miss of a reader is independent. A kind of bad action that readers "
        "never recognize stays missed.",
        "The question is whether the agent ever acts badly, not whether harm is stopped in time.",
    ]
    return ans


def too_few(k: int, n: int, rate: Fraction) -> float:
    """A Chernoff bound on the chance of fewer than ``k`` flags among ``n`` actions."""
    x, p = Fraction(k - 1, n), rate
    if x >= p:
        return 1.0
    kl = dec(1 - x) * (dec(1 - x) / dec(1 - p)).ln() if p < 1 else Decimal("Infinity")
    if x > 0:
        kl += dec(x) * (dec(x) / dec(p)).ln()
    return at_most((-n * kl).exp())


def stop(
    limit: Fraction,
    growth: Fraction = Fraction(2),
    notice: Fraction = Fraction(1),
    start: Fraction | None = None,
    error: Fraction | None = None,
    checks: int | None = None,
) -> Answer:
    one_of(error, checks)
    need(0 < limit < 1, "--limit must be between 0 and 1")
    need(growth > 1, "--growth must be above 1")
    need(0 < notice <= 1, "--notice must be above 0 and at most 1")
    need(start is None or 0 <= start < limit, "--start must be at least 0 and below --limit")

    ans = Answer("How many outputs must be checked, and all accepted, before each step up?")
    passes = 1 - notice * limit / growth
    says = f"a level where more than {pct(float(limit))} of the outputs are bad is ever used with a chance of at most"
    if error is not None:
        c = smallest_power(passes, error)
        ans.add("enough", c, f"{c:,} checks at each level are enough: {says} {pct(float(error))}, however many steps are made. The first "
                "level is checked before it is used.", PRESSURE + "overshoot_le_of_checked_start")
        if start is not None:
            c = up(-dec(error).ln() * dec((growth - 1) / (notice * (limit - start))))
            ans.add("enough_independent", c, f"{c:,} are enough if the checks at all levels are independent and at most {pct(float(start))} of "
                    "the outputs are bad at the start.", PRESSURE + "overshoot_le_exp")
    else:
        assert checks is not None
        most = at_most(dec(passes) ** checks)
        ans.add("error_at_most", most, f"With {checks:,} checks at each level, {says} {pct(most)}, however many steps are made. The first level "
                "is checked before it is used.", PRESSURE + "overshoot_le_of_checked_start")
        if start is not None:
            most = at_most((-checks * dec(notice * (limit - start) / (growth - 1))).exp())
            ans.add("error_at_most_independent", most, f"It is at most {pct(most)} if the checks at all levels are independent and at most "
                    f"{pct(float(start))} of the outputs are bad at the start.", PRESSURE + "overshoot_le_exp")
    ans.assumes = [
        f"One step multiplies the share of bad outputs by at most {float(growth):g}. This is proved for keeping the best of n by a score without "
        "ties, if n grows by that factor (best_mem_mul_le). For anything else, such as training, it is an assumption.",
        "The checks at one level are independent, and each notices a bad output with at least the given chance.",
        "After the first rejection there is no further step up. If the first level is rejected, it is not used either.",
    ]
    return ans


def gate(
    limit: Fraction,
    notice: Fraction = Fraction(1),
    good: Fraction | None = None,
    error: Fraction | None = None,
    checks: int | None = None,
) -> Answer:
    one_of(error, checks)
    need(0 < limit <= 1, "--limit must be above 0 and at most 1")
    need(0 < notice <= 1, "--notice must be above 0 and at most 1")
    need(good is None or 0 <= good < limit, "--good must be at least 0 and below --limit")

    ans = Answer("How many checks must each proposed change pass?")
    fails = notice * limit
    says = f"a change that is bad in at least {pct(float(limit))} of the cases is ever accepted with a chance of at most"
    if error is not None:
        c = smallest_power(1 - fails, error * fails)
        ans.add("enough", c, f"{c:,} checks, and one more after each rejection so far, are enough: {says} {pct(float(error))}, however many "
                "changes are proposed.", GATE + "slipped_le_of_weak_checks")
    else:
        assert checks is not None
        c = checks
        most = min(1.0, at_most(dec(1 - fails) ** c / dec(fails)))
        ans.add("error_at_most", most, f"With {c:,} checks, and one more after each rejection so far, {says} {pct(most)}, however many changes "
                "are proposed.", GATE + "slipped_le_of_weak_checks")
    if good is not None:
        passes = float(dec(1 - notice * good) ** c)
        ans.add("good_passes", passes, f"The price: a change that is bad in only {pct(float(good))} of the cases passes with a chance of "
                f"{pct(passes)} at first, and less after rejections, if checks notice a bad case exactly as often as given.", GATE + "checked_pass")
    ans.assumes = [
        "All checks of a change must pass, they are independent, and each notices a bad case with at least the given chance.",
        "The number of extra checks counts all rejections so far, not only those of the same change.",
        "The harm is that at the time of the change. A change that turns bad later, because the world changes, is not covered.",
    ]
    return ans


def render(ans: Answer) -> str:
    out = [ans.question, ""]
    for r in ans.results:
        out += [f"* {r.says}", f"    {r.theorem or 'arithmetic or a textbook bound, not a theorem of the atlas'}"]
    return "\n".join([*out, "", "This assumes:", *(f"- {a}" for a in ans.assumes)])


def parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="How many checks are enough, with the theorem behind each number.",
                                epilog="Rates can be written as 0.01, 1%% or 1/100.")
    sub = p.add_subparsers(dest="question", required=True)

    def common(q: argparse.ArgumentParser) -> None:
        q.add_argument("--notice", type=share, default=Fraction(1), help="chance that a check notices something bad (default 1)")
        q.add_argument("--error", type=share, help="the chance of a wrong outcome to stay below")
        q.add_argument("--checks", type=int, help="instead of --error: what this many checks give")
        q.add_argument("--json", action="store_true", help="print JSON")

    m = sub.add_parser("monitor", help="check the flags of a monitor")
    m.add_argument("--bad", type=share, required=True, help="share of bad actions of an agent that should be found")
    m.add_argument("--catch", type=share, required=True, help="chance that the monitor flags a bad action")
    m.add_argument("--false-alarm", type=share, required=True, help="chance that it flags a normal action")
    m.add_argument("--wrong-note", type=share, default=Fraction(0), help="chance that a reader notes a normal action (default 0)")
    m.add_argument("--actions", type=int, help="number of actions that can be watched")
    common(m)

    s = sub.add_parser("stop", help="check before optimizing harder")
    s.add_argument("--limit", type=share, required=True, help="largest share of bad outputs to accept")
    s.add_argument("--growth", type=share, default=Fraction(2), help="most that one step can multiply this share by (default 2, a doubling)")
    s.add_argument("--start", type=share, help="share of bad outputs at the start, if known; gives a smaller number for independent checks")
    common(s)

    g = sub.add_parser("gate", help="check each change of an agent")
    g.add_argument("--limit", type=share, required=True, help="a change is bad if it is bad in at least this share of the cases")
    g.add_argument("--good", type=share, help="also show how often a change with this smaller share passes")
    common(g)
    return p


def main(argv: list[str] | None = None) -> int:
    args = vars(parser().parse_args(argv))
    ask = {"monitor": monitor, "stop": stop, "gate": gate}[args.pop("question")]
    as_json = args.pop("json")
    try:
        ans = ask(**args)
    except Refused as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    print(json.dumps(asdict(ans), indent=2) if as_json else render(ans))
    return 0


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    sys.exit(main())

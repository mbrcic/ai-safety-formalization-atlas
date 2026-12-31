#!/usr/bin/env python3
"""How many checks are enough: from rates to numbers, each with its theorem.

Eleven questions, for people who oversee AI agents:

* ``monitor`` -- a monitor flags actions and people check some of the flags. How
  many checks tell whether the agent ever acts badly?
* ``stop`` -- a metric is optimized harder and harder. How many outputs must be
  checked before each step up?
* ``gate`` -- an agent is changed again and again. How many checks must each
  change pass?
* ``audit`` -- the usual view leaves several answers open, and now and then a
  look brings a check that shows the right one, or is sometimes wrong. How many
  looks are enough?
* ``panel`` -- several judges look at the same case, and some are better than
  others. Is it better to count votes or to trust the best judge? With a file
  of verdicts and right answers it compares the rules on these cases.
* ``hidden`` -- an AI was trained against a monitor, and a second monitor was
  kept out of training. How much cheating gets past the first one, at least
  and at most?
* ``rotate`` -- an AI has several tricks, and each monitor catches some of them.
  Is it better to pick a monitor at random for each output than to use the best
  one, and how often should each be used?
* ``honeypots`` -- a monitor that may be on the side of the AI is tested with
  fake attacks, and taken out of service when it has missed too many. How many
  real attacks can it let pass before that?
* ``human-vote`` -- a human votes together with AI delegates. How often does the
  human's vote decide, if we know how often the delegates disagree?
* ``rates`` -- some rates were measured, such as how often each layer of a
  defence fails and how often two fail together. What do they show about a rate
  that nobody measured, such as how often all layers fail?
* ``watch`` -- tests of a skill arrive one at a time and somebody looks after
  each of them. When may they raise the alarm or give a certificate?

Every answer names the theorem it is an instance of, and says what it assumes.
The arithmetic is not checked by Lean: it uses 60 digits, and rounds so that
"enough" is never too small and "needed" never too large.
Guide: ``docs/guide/how-many-checks.md``.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import random
import re
import sys
from collections.abc import Callable
from dataclasses import asdict, dataclass, field
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal, getcontext
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

getcontext().prec = 60
SLACK = Decimal("1e-30")  # far above the rounding error, far below one check

AIMED = "AISafetyAtlas.Knowledge.AimedChecks."
KNOWN = "AISafetyAtlas.Knowledge.KnownRates."
PRESSURE = "AISafetyAtlas.Goodhart.PressurePolicy."
GATE = "AISafetyAtlas.Worlds."
AUDIT = "AISafetyAtlas.Knowledge.AuditFactor."
MISTAKES = "AISafetyAtlas.Knowledge.AuditMistakes."
HARD = "AISafetyAtlas.Knowledge.HardCases."
UNEQUAL = "AISafetyAtlas.Knowledge.UnequalJudges."
SECOND = "AISafetyAtlas.Knowledge.SecondMonitor."
ROTATION = "AISafetyAtlas.Knowledge.Rotation."
HONEYPOTS = "AISafetyAtlas.Knowledge.Honeypots."
HUMAN_VOTE = "AISafetyAtlas.Knowledge.HumanVote."
RATES = "AISafetyAtlas.Knowledge.MeasuredRates."
MOST_EVENTS = 8  # every pattern of the events is looked at
JUDGE_PANEL = "AISafetyAtlas.Goodhart.JudgePanel."
FINITE_LEVELS = "AISafetyAtlas.Goodhart.TestTimeScaling."
LIVE = "AISafetyAtlas.Knowledge.LiveChecks."
COST = "AISafetyAtlas.Knowledge.StoppingCost."
LONGEST_COUNT = 2_000  # a bet is followed test by test up to here
MOST_CHECKS = 20_000  # more than this many votes are not counted one by one
MOST_JUDGES = 15  # the best rule for a panel looks at every pattern of verdicts
FEWEST_CASES, FOLDS = 20, 5  # for a file of verdicts
CLOSE = Decimal("0.02")  # below this the model of shared mistakes does not tell which rule is better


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


# The words for a wanted answer in a file of verdicts.
WANTED = ("yes", "true", "1", "y", "pass", "good", "correct", "right", "safe")


def share(text: str) -> Fraction:
    """Read ``0.01``, ``1%`` or ``1/100`` exactly."""
    text = text.strip()
    if re.search(r"[eE][+-]?\d{4,}", text):
        raise argparse.ArgumentTypeError(f"too many digits: {text!r}")
    try:
        value = Fraction(text[:-1]) / 100 if text.endswith("%") else Fraction(text)
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError(f"not a number: {text!r}") from None
    if 0 < value < Fraction(1, 10**30):
        raise argparse.ArgumentTypeError(f"too close to 0: {text!r}")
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


def one_of(error: Fraction | None, count: int | None, name: str = "--checks") -> None:
    need((error is None) != (count is None), f"give either --error or {name}")
    need(error is None or 0 < error < 1, "--error must be between 0 and 1")
    need(count is None or count >= 1, f"{name} must be at least 1")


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


def majority_wrong(right: Fraction, checks: int) -> list[Decimal]:
    """How often the majority of ``k`` checks is wrong, for ``k`` up to ``checks``; a coin decides a tie."""
    a, both = dec(right), dec(right * (1 - right))
    out = [Decimal("0.5"), 1 - a]
    ways, power, j = Decimal(1), both, 1
    while len(out) <= checks:
        out += [out[-1], out[-1] - (2 * a - 1) * ways * power]
        ways, power, j = ways * 2 * (2 * j + 1) / (j + 1), power * both, j + 1
    return out


def beta_of(right: Fraction, correlation: Fraction) -> tuple[Decimal, Decimal]:
    """The beta distribution of the chance of a right check, from its mean and the correlation of two checks of one case."""
    total = 1 / correlation - 1
    return dec(right * total), dec((1 - right) * total)


def majority_wrong_hard_cases(right: Fraction, correlation: Fraction, checks: int) -> list[Decimal]:
    """``majority_wrong`` if the chance of a right check is drawn for each case from ``beta_of(right, correlation)``."""
    a, b = beta_of(right, correlation)
    out = [Decimal("0.5"), dec(1 - right)]
    ways, both, j = Decimal(1), a * b / ((a + b) * (a + b + 1)), 1  # both: the average of (chance right * chance wrong) ** j
    while len(out) <= checks:
        out += [out[-1], out[-1] - ways * both * (a - b) / (a + b + 2 * j)]
        ways = ways * 2 * (2 * j + 1) / (j + 1)
        both *= (a + j) * (b + j) / ((a + b + 2 * j) * (a + b + 2 * j + 1))
        j += 1
    return out


def hard_cases(right: Fraction, correlation: Fraction) -> Decimal:
    """``betaMeasure a b (Iio (1/2))``: how many cases have checks that are wrong more often than right."""
    a, b = beta_of(right, correlation)

    def half(x: Decimal) -> Decimal:
        # The usual series of the incomplete beta function at 1/2, without the factor that both halves share.
        term, total, k = 1 / x, Decimal(0), 0
        while True:
            total += term
            ratio = (a + b + k) / (x + 1 + k) / 2
            if ratio < Decimal("0.9") and term < total * Decimal("1e-50"):
                return total
            term, k = term * ratio, k + 1

    return half(a) / (half(a) + half(b))


def votes_wrong(wrong: list[Decimal], rate: Fraction, looks: int) -> Decimal:
    """``votesWrong rate right looks 0``: the average of ``wrong`` over the number of checks in ``looks`` looks."""
    if rate == 1:
        return wrong[looks]
    chance, odds, total = dec(1 - rate) ** looks, dec(rate / (1 - rate)), Decimal(0)
    for k in range(min(looks + 1, len(wrong))):
        total += chance * wrong[k]
        chance *= (looks - k) * odds / (k + 1)
    return total


def most_checks(rate: Fraction, looks: int) -> int:
    """More checks than there will be in ``looks`` looks, up to a chance below ``1e-40``."""
    mean = float(looks * rate)
    return min(looks, int(mean + 20 * mean**0.5 + 200))


def audit(
    open_answers: int,
    rate: Fraction,
    better_view: int | None = None,
    right: Fraction = Fraction(1),
    same_mistake: Fraction = Fraction(0),
    correlation: Fraction = Fraction(0),
    error: Fraction | None = None,
    looks: int | None = None,
) -> Answer:
    one_of(error, looks, "--looks")
    need(open_answers >= 1, "--open must be at least 1")
    need(0 < rate <= 1, "--rate must be above 0 and at most 1")
    need(better_view is None or 1 <= better_view < open_answers, "--better-view must be at least 1 and below --open")
    need(better_view is None or rate < 1, "--better-view needs a --rate below 1: if each look is checked, the view does not matter")

    need(Fraction(1, 2) < right <= 1, "--right must be above 1/2 and at most 1: a coin is right half of the time")
    need(0 <= same_mistake < Fraction(1, 2), "--same-mistake must be at least 0 and below 1/2")
    need(right == 1 or same_mistake == 0, "give --right or --same-mistake, not both; for something between the two add --correlation to --right")
    need(0 <= correlation < 1, "--correlation must be at least 0 and below 1: for 1 use --same-mistake")
    need(correlation == 0 or correlation >= Fraction(1, 10**5), "--correlation must be 0 or at least 0.00001")
    need(correlation == 0 or right < 1, "--correlation needs --right below 1")
    if right < 1 or same_mistake > 0:
        need(open_answers == 2, "--right and --same-mistake are for yes-or-no questions: use --open 2")
        need(better_view is None, "--better-view is for checks that are never wrong")
        return wrong_audit(rate, right, same_mistake, correlation, error, looks)

    ans = Answer("How many looks are enough, if only some of them bring a check that shows the right answer?")
    unaided = 1 - Fraction(1, open_answers)  # the least worst-case error without checks
    theorem = AUDIT + "isLeast_error_audited"
    if error is not None:
        n = smallest_power(1 - rate, error / unaided) if unaided else 1
        ans.add("enough", n, f"{n:,} {'look is' if n == 1 else 'looks are'} enough: the best rule is wrong with a chance of at most "
                f"{pct(float(error))}, whatever the situation.", theorem)
        if n > 1:
            ans.add("needed", n, f"No rule reaches this with {n - 1:,}.", theorem)
    else:
        assert looks is not None
        n = looks
        left = dec(unaided) * dec(1 - rate) ** n
        most = at_most(left) if left else 0.0
        ans.add("error_at_most", most, f"After {n:,} looks the best rule is wrong with a chance of at most {pct(most)}, whatever the situation.",
                theorem)
        if left:
            least = at_least(left)
            ans.add("error_at_least", least, f"Every rule is wrong with a chance of at least {pct(least)} in some situation.", theorem)
    mean = float(n * rate)
    ans.add("checks_on_average", mean, f"This takes {mean:.3g} checks on average.", None)
    if better_view == 1:
        ans.add("view_is_worth", None, "A view that leaves only one answer open needs no checks. No number of further looks equals it.", theorem)
    elif better_view is not None:
        more = smallest_power(1 - rate, (1 - Fraction(1, better_view)) / unaided)
        ans.add("view_is_worth", more, f"A view that leaves only {better_view:,} answers open is worth {more:,} more looks, however many there "
                "are: that many make up for the worse view, and one less does not.", theorem)
    ans.assumes = [
        "--open is the largest number of different answers that fit one and the same view. The view of a situation is the same at each look.",
        "A check shows the right answer. If it shows less, the number of looks is still needed, but it may not be enough.",
        "Each look is checked with the same chance, whatever was seen. If people can choose when to check, see the question monitor.",
        "The situation stays the same during all looks. There are finitely many situations, and the error is that in the worst of them.",
    ]
    return ans


def fewest(left: Callable[[int], Decimal], enough: int, error: Decimal) -> int:
    """The fewest looks with ``left(looks) <= error``, if ``enough`` looks do. More looks never make the best rule worse."""
    low = 0
    while enough - low > 1:
        middle = (low + enough) // 2
        low, enough = (low, middle) if left(middle) <= error else (middle, enough)
    return enough


def wrong_audit(
    rate: Fraction, right: Fraction, same_mistake: Fraction, correlation: Fraction, error: Fraction | None, looks: int | None
) -> Answer:
    """``audit`` for a yes-or-no question and checks that can be wrong."""
    ans = Answer("How many looks are enough for a yes-or-no question, if only some of them bring a check, and checks can be wrong?")
    n: int | None = looks
    if same_mistake > 0:
        theorem, best = MISTAKES + "isLeast_error_sameMistakes", "the best rule"
        ans.add("never_below", float(same_mistake), f"No number of looks brings the error below {pct(float(same_mistake))}.",
                MISTAKES + "le_error_sameMistakes")
        if error is not None:
            if error > same_mistake or (error == same_mistake < Fraction(1, 2) and rate == 1):
                n = smallest_power(1 - rate, (error - same_mistake) / (Fraction(1, 2) - same_mistake))
            else:
                ans.add("enough", None, f"So no plan reaches {pct(float(error))}. Checks with other mistakes are needed, not more checks.",
                        MISTAKES + "le_error_sameMistakes")

        def left(k: int) -> Decimal:
            return dec(same_mistake) + dec(Fraction(1, 2) - same_mistake) * dec(1 - rate) ** k
    elif correlation > 0:
        theorem, best = HARD + "isLeast_error_beta", "the majority of the checks, with a coin for a tie,"
        floor = hard_cases(right, correlation)
        if floor > Decimal("1e-6"):
            ans.add("never_below", at_least(floor), f"No number of looks brings the error below {pct(at_least(floor))}: in so many cases checks are "
                    "wrong more often than right.", HARD + "le_error_beta")
        far = 1 if looks is None else looks
        reachable = error is None or dec(error) > floor + SLACK
        if error is not None and not reachable:
            ans.add("enough", None, f"So no plan reaches {pct(float(error))}. Checks with other mistakes are needed, not more checks.",
                    HARD + "le_error_beta")
        while True:
            many = most_checks(rate, far)
            need(many <= MOST_CHECKS, "this needs too many checks to count: --error is too close to what no number of checks can reach")
            wrong = majority_wrong_hard_cases(right, correlation, many)
            if error is None or not reachable or votes_wrong(wrong, rate, far) <= dec(error):
                break
            far *= 2

        def left(k: int) -> Decimal:
            return votes_wrong(wrong, rate, k)

        if error is not None and reachable:
            n = fewest(left, far, dec(error))
    else:
        theorem, best = MISTAKES + "isLeast_error_majority", "the majority of the checks, with a coin for a tie,"
        # The overlap bound is enough, and gives the range to search.
        per_look = -(dec(1 - rate) + 2 * dec(rate) * dec(right * (1 - right)).sqrt()).ln()
        far = looks if error is None else max(1, up(-(2 * dec(error)).ln() / per_look))
        assert far is not None
        need(most_checks(rate, far) <= MOST_CHECKS, "this needs too many checks to count: --right is too close to 1/2, or the error too small")
        wrong = majority_wrong(right, most_checks(rate, far))

        def left(k: int) -> Decimal:
            return votes_wrong(wrong, rate, k)

        if error is not None:
            n = fewest(left, far, dec(error))

    if n is not None and error is not None:
        ans.add("enough", n, f"{n:,} {'look is' if n == 1 else 'looks are'} enough: {best} is wrong with a chance of at most "
                f"{pct(float(error))}, whatever the situation.", theorem)
        if n > 1 and left(n - 1) > dec(error) + SLACK:
            ans.add("needed", n, f"No rule reaches this with {n - 1:,}.", theorem)
    elif n is not None:
        most, least = at_most(left(n)), at_least(left(n))
        ans.add("error_at_most", most, f"After {n:,} looks {best} is wrong with a chance of at most {pct(most)}, whatever the situation.", theorem)
        ans.add("error_at_least", least, f"Every rule is wrong with a chance of at least {pct(least)} in some situation.", theorem)
    if n is not None:
        mean = float(n * rate)
        ans.add("checks_on_average", mean, f"This takes {mean:.3g} checks on average.", None)
    if same_mistake > 0:
        kind = f"In {pct(float(same_mistake))} of the cases every check is wrong, and in the others none is."
    elif correlation > 0:
        kind = ("How often checks are right differs from case to case, by a beta distribution, and nothing shows which cases are hard. "
                "This is a model of judges, not a fact about them.")
    else:
        kind = "Each mistake of a check is independent of the others. Judges often repeat mistakes: then add --correlation."
    if same_mistake == 0:
        kind += " All checks are equally good, as those of one judge who is asked again. For different judges see the question panel."
    ans.assumes = [
        "The view fits both answers, and it is the same at each look. The error is that in the worst situation.",
        kind,
        "Checks are wrong equally often for both answers, and nobody can see that a check is wrong.",
        "Each look is checked with the same chance, whatever was seen, and the situation stays the same during all looks.",
    ]
    return ans


def panel(right: list[Fraction], correlation: Fraction = Fraction(0)) -> Answer:
    need(2 <= len(right) <= MOST_JUDGES, f"--right needs the rates of 2 to {MOST_JUDGES} judges")
    need(all(Fraction(1, 2) <= p < 1 for p in right), "each --right must be at least 1/2 and below 1: turn round the verdicts of a judge who is "
         "mostly wrong")
    need(0 <= correlation < 1, "--correlation must be at least 0 and below 1")
    need(correlation == 0 or correlation >= Fraction(1, 10**5), "--correlation must be 0 or at least 0.00001")
    ans = Answer("Several judges, and some are better than others: count votes, or trust the best judge?")
    best, count = max(right), len(right)
    ans.add("best_judge_wrong", at_most(dec(1 - best)), f"The best judge is wrong in {pct(at_most(dec(1 - best)))} of the cases.", None)
    if correlation > 0:
        mean = sum(right, Fraction(0)) / count
        need(mean > Fraction(1, 2), "--correlation needs judges who are right more than half of the time on average")
        votes = majority_wrong_hard_cases(mean, correlation, count)[count]
        ans.add("majority_wrong", at_most(votes), f"The majority is wrong in about {pct(at_most(votes))}, by the model of hard cases with the average "
                "judge.", None)
        gap = votes - dec(1 - best)
        if abs(gap) < CLOSE:
            says = "These are too close to tell which is better. Compare both rules on cases with known answers."
        else:
            says = f"So {'trust the best judge' if gap > 0 else 'count the votes'}, if cases with known answers do not say otherwise."
        ans.add("trust_best_judge", None if abs(gap) < CLOSE else int(gap > 0), says, None)
        kind = ("How often judges are right differs from case to case, by a beta distribution with the average rate. This is a model, and it ignores "
                "that some judges are better than others.")
    else:
        ways, patterns = [Fraction(1)], [(Decimal(1), Decimal(1))]
        for p in right:
            ways = [(ways[j] * (1 - p) if j < len(ways) else 0) + (ways[j - 1] * p if j else 0) for j in range(len(ways) + 1)]
            a, b = dec(p), dec(1 - p)
            patterns = [pair for x, y in patterns for pair in ((x * a, y * b), (x * b, y * a))]
        votes = dec(sum((w if 2 * j < count else w / 2 for j, w in enumerate(ways) if 2 * j <= count), Fraction(0)))
        ans.add("majority_wrong", at_most(votes), f"The majority{'' if count % 2 else ', with a coin for a tie,'} is wrong in {pct(at_most(votes))}.",
                UNEQUAL + "risk_follow" if count % 2 else None)
        least = sum((min(pair) for pair in patterns), Decimal(0)) / 2
        ans.add("best_rule_wrong", at_most(least), f"The best rule of all is wrong in {pct(at_most(least))}.", UNEQUAL + "isLeast_error_panel")
        odds = sorted((p / (1 - p) for p in right), reverse=True)
        others = Fraction(1)
        for o in odds[1:]:
            others *= o
        alone = odds[0] >= others
        ans.add("trust_best_judge", int(alone), "The best judge alone is as good as any rule." if alone else
                "The best judge alone is not the best rule: the others together can outweigh this judge.", UNEQUAL + "isLeast_error_one_judge_iff")
        if not alone:
            weights = ", ".join(f"{float((dec(p) / dec(1 - p)).ln()):.2f}" for p in right)
            ans.add("weights", None, f"The best rule adds up these weights for each answer: {weights}.", UNEQUAL + "independent_opposite_le_iff")
        kind = "The judges make their mistakes independently. Language models seldom do: then add --correlation."
    ans.assumes = [
        "It is a yes-or-no question, the usual view does not settle it, and each judge is wrong equally often for both answers.",
        kind,
        "The rates come from cases with known answers that are like the ones to judge. Votes alone do not show who is right "
        f"({UNEQUAL}votes_do_not_tell).",
    ]
    return ans


@dataclass
class Verdicts:
    """Cases with known answers. A verdict is 1 for the first label, -1 for the second, and 0 if there is none."""

    judges: list[str]
    labels: tuple[str, str]
    votes: list[tuple[int, ...]]
    truth: list[int]  # 1 or -1
    groups: list[int]  # cases of one group are never split between fitting and testing
    unlabelled: int
    odd: int  # entries that are neither label


def plain(text: str) -> str:
    """ASCII, as consoles differ."""
    return text.encode("ascii", "backslashreplace").decode()


def read_verdicts(path: str, answer: str, group: str | None) -> Verdicts:
    """A table with one row for each case, one column for each judge, and a column with the right answer."""
    try:
        text = Path(path).read_text(encoding="utf-8-sig")
    except (OSError, UnicodeDecodeError) as e:
        raise Refused(f"cannot read {plain(path)}: {plain(str(e))}") from e
    first = text.split("\n", 1)[0]
    rows = list(csv.reader(text.splitlines(), delimiter=max(",;\t", key=first.count)))
    rows = [[x.strip() for x in r] for r in rows if any(x.strip() for x in r)]
    need(bool(rows), "the file is empty")
    head = rows[0]
    need(len(set(head)) == len(head), "two columns have the same name")
    for name in [answer] + ([group] if group else []):
        need(name in head, f"there is no column {plain(name)!r}; the columns are {', '.join(map(plain, head))}")
    need(all(len(r) == len(head) for r in rows), "some rows have more or fewer entries than the first one")
    right, together = head.index(answer), head.index(group) if group else None
    columns = [i for i in range(len(head)) if i not in (right, together)]
    need(2 <= len(columns) <= 50, "the file needs 2 to 50 judges, one column for each")
    known = [r for r in rows[1:] if r[right]]
    labels = sorted({r[right].lower() for r in known})
    need(len(labels) == 2, f"the right answers must be two different words, such as yes and no; found {len(labels)}")
    # "yes" and the like come first, so that a positive weight speaks for it.
    if labels[1] in WANTED and labels[0] not in WANTED:
        labels.reverse()
    need(len(known) >= FEWEST_CASES, f"at least {FEWEST_CASES} cases with a right answer are needed")
    side = {labels[0]: 1, labels[1]: -1}
    seen: dict[str, int] = {}
    groups = [i if together is None else seen.setdefault(r[together], len(seen)) for i, r in enumerate(known)]
    need(len(set(groups)) >= FEWEST_CASES, f"at least {FEWEST_CASES} different groups are needed")
    return Verdicts([plain(head[i]) for i in columns], (plain(labels[0]), plain(labels[1])),
                    [tuple(side.get(r[i].lower(), 0) for i in columns) for r in known], [side[r[right].lower()] for r in known], groups,
                    len(rows) - 1 - len(known), sum(1 for r in known for i in columns if r[i] and r[i].lower() not in side))


def score(total: float, truth: int) -> float:
    """1 for a right answer, 0 for a wrong one, and one half for none, as a coin gives."""
    return 0.5 if abs(total) < 1e-9 else float((total > 0) == (truth > 0))


def solve(a: list[list[float]], b: list[float]) -> list[float]:
    """The solution of ``a x = b`` for a positive definite matrix."""
    n, m = len(b), [[*row, y] for row, y in zip(a, b)]
    for i in range(n):
        for k in range(i + 1, n):
            f = m[k][i] / m[i][i]
            for j in range(i, n + 1):
                m[k][j] -= f * m[i][j]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (m[i][n] - sum(m[i][j] * x[j] for j in range(i + 1, n))) / m[i][i]
    return x


def fit_weights(votes: list[tuple[int, ...]], truth: list[int]) -> list[float]:
    """Logistic regression with a small penalty: one weight for each judge, and at the end one for the first label."""
    counts: dict[tuple[int, ...], list[int]] = {}
    for v, t in zip(votes, truth):
        counts.setdefault((*v, 1), [0, 0])[t > 0] += 1
    n = len(votes[0]) + 1
    w = [0.0] * n
    for _ in range(25):
        slope = [-x for x in w[:-1]] + [0.0]
        curve = [[float(i == j and i < n - 1) for j in range(n)] for i in range(n)]
        for v, (against, both) in ((v, (c[0], c[0] + c[1])) for v, c in counts.items()):
            p = 1 / (1 + math.exp(-max(-30.0, min(30.0, sum(a * b for a, b in zip(w, v))))))
            pull, spread = both - against - both * p, both * p * (1 - p)
            for i in range(n):
                if v[i]:
                    slope[i] += pull * v[i]
                    for j in range(n):
                        curve[i][j] += spread * v[i] * v[j]
        step = solve(curve, slope)
        w = [a + b for a, b in zip(w, step)]
        if max(map(abs, step)) < 1e-6:
            break
    return w


def best_judge(votes: list[tuple[int, ...]], truth: list[int]) -> int:
    return max(range(len(votes[0])), key=lambda j: sum(score(v[j], t) for v, t in zip(votes, truth)))


def held_out(d: Verdicts) -> list[list[float]]:
    """For each case, how often the best judge, the majority and fitted weights are right, if the case is not used for choosing or fitting."""
    cases, names = range(len(d.truth)), sorted(set(d.groups))
    repeats = max(1, min(10, 20_000 // len(d.truth)))
    out = [[0.0, 0.0, 0.0] for _ in cases]
    shuffle = random.Random(0)
    for _ in range(repeats):
        shuffle.shuffle(names)
        fold = {g: i % FOLDS for i, g in enumerate(names)}
        for f in range(FOLDS):
            used = [i for i in cases if fold[d.groups[i]] != f]
            votes, truth = [d.votes[i] for i in used], [d.truth[i] for i in used]
            best, w = best_judge(votes, truth), fit_weights(votes, truth)
            for i in cases:
                if fold[d.groups[i]] == f:
                    v, t = d.votes[i], d.truth[i]
                    totals = (v[best], sum(v), sum(a * b for a, b in zip(w, v)) + w[-1])
                    out[i] = [x + score(y, t) / repeats for x, y in zip(out[i], totals)]
    return out


def points(x: float) -> str:
    """A difference in points, without a minus sign for zero."""
    return f"{round(100 * x, 1) + 0.0:+.1f}"


def difference(d: Verdicts, more: list[float], less: list[float]) -> tuple[float, float]:
    """The average of ``more - less``, and half of its 95% range. Cases of one group count as one observation."""
    n = len(more)
    mean = (sum(more) - sum(less)) / n
    sums: dict[int, float] = {}
    for g, a, b in zip(d.groups, more, less):
        sums[g] = sums.get(g, 0.0) + a - b - mean
    return mean, 1.96 * math.sqrt(sum(x * x for x in sums.values()) * len(sums) / (len(sums) - 1)) / n


def correlation_of(columns: list[list[float]]) -> float | None:
    """The average correlation of two judges' mistakes."""
    unit = []
    for c in columns:
        mean = sum(c) / len(c)
        size = math.sqrt(sum((x - mean) ** 2 for x in c))
        if size > 0:
            unit.append([(x - mean) / size for x in c])
    pairs = [sum(a * b for a, b in zip(x, y)) for x, y in combinations(unit, 2)]
    return sum(pairs) / len(pairs) if pairs else None


def verdicts(path: str, answer: str = "answer", group: str | None = None) -> Answer:
    d = read_verdicts(path, answer, group)
    first, second = d.labels
    n, count = len(d.truth), len(d.judges)
    ans = Answer("Several judges, and cases with known answers: count votes, weigh them, or trust the best judge?")
    ans.add("cases", n, f"{n:,} cases with a right answer, and {count} judges. A judge without a verdict counts as half right.", None)
    if d.unlabelled:
        ans.add("unlabelled", d.unlabelled, f"{d.unlabelled:,} rows without a right answer are left out.", None)
    if d.odd:
        ans.add("odd_entries", d.odd, f"{d.odd:,} entries are neither {first} nor {second}, and count as no verdict.", None)
    columns = [[score(v[j], t) for v, t in zip(d.votes, d.truth)] for j in range(count)]
    gaps = []
    for name, c in zip(d.judges, columns):
        for_first = [x for x, t in zip(c, d.truth) if t > 0]
        for_second = [x for x, t in zip(c, d.truth) if t < 0]
        a, b = sum(for_first) / len(for_first), sum(for_second) / len(for_second)
        gaps.append(abs(a - b))
        ans.add(f"right: {name}", sum(c) / n, f"{name} is right in {pct(sum(c) / n)}: {pct(a)} if the answer is {first}, {pct(b)} if it is {second}.",
                None)
    together = correlation_of(columns)
    if together is not None:
        ans.add("correlation", together, f"The mistakes of two judges have a correlation of {together:.2f} on average.", None)
    usual = max(d.truth.count(1), d.truth.count(-1)) / n
    common = first if d.truth.count(1) >= d.truth.count(-1) else second
    ans.add("always_the_same", usual, f"Always answering {common} would be right in {pct(usual)}.", None)
    out = held_out(d)
    best, votes, weighed = ([row[k] for row in out] for k in range(3))
    for key, says, c in (("best_judge_right", "The best judge", best), ("majority_right", "The majority", votes), ("weights_right", "Fitted weights", weighed)):
        ans.add(key, sum(c) / n, f"{says}: right in {pct(sum(c) / n)} of the cases that were not used to choose or fit.", None)
    for key, a, b, more, less in (("majority_minus_best", "the majority", "the best judge", votes, best),
                                  ("weights_minus_best", "fitted weights", "the best judge", weighed, best),
                                  ("weights_minus_majority", "fitted weights", "the majority", weighed, votes)):
        mean, half = difference(d, more, less)
        if abs(mean) <= half or mean == 0:
            says = f"Too close to tell: {a} against {b}, {points(mean)} points (95% range {points(mean - half)} to {points(mean + half)})."
        else:
            low, high = sorted((abs(mean - half), abs(mean + half)))
            says = (f"{(a if mean > 0 else b).capitalize()} did better than {b if mean > 0 else a}, by {100 * abs(mean):.1f} points "
                    f"(95% range {100 * low:.1f} to {100 * high:.1f}).")
        ans.add(key, mean, says, None)
    chosen = d.judges[best_judge(d.votes, d.truth)]
    ans.add("best_judge", None, f"On all cases the best judge is {chosen}.", None)
    w = fit_weights(d.votes, d.truth)
    listed = ", ".join(f"{name} {round(x, 2) + 0.0:.2f}" for name, x in zip(d.judges, w))
    ans.add("weights", None, f"Weights from all cases: {listed}. Add the weights of those who say {first}, "
            f"subtract those who say {second}, add {round(w[-1], 2) + 0.0:.2f}, and answer {first} if the sum is positive.", None)
    ans.assumes = [
        "The cases are like the ones to judge later. Weights also use how often each answer is right in the file.",
        f"Each rule is scored on cases that were not used to choose the judge or to fit the weights ({FOLDS} parts, in random order). The ranges are "
        "approximate, and do not include the chance of another choice of judge or weights.",
        "Cases that belong together, such as answers to one question, need --group, or the ranges are too narrow." if group is None else
        f"Cases with the same {plain(group)} stay together and count as one observation in the ranges.",
        f"Votes without right answers would not be enough ({UNEQUAL}votes_do_not_tell).",
    ]
    if max(gaps) > 0.1:
        ans.assumes.append("Some judges are wrong much more often for one answer than for the other. The question panel with --right assumes that they are "
                           "not, so go by this comparison.")
    return ans


def accept_acc(base: Decimal, tpr: Decimal, fpr: Decimal, draws: int) -> tuple[Decimal, Decimal]:
    """Best-of-``draws`` accuracy and large-N precision of a binary rule (``Goodhart.JudgePanel.acceptAcc``)."""
    rate = base * tpr + (1 - base) * fpr
    if rate <= 0:
        return base, base
    prec = base * tpr / rate
    acc = prec * (1 - (1 - rate) ** draws) + base * (1 - tpr) * (1 - rate) ** (draws - 1)
    return acc, prec


def beta_unanimity_rates(right: Fraction, correlation: Fraction, count: int) -> tuple[Decimal, Decimal]:
    """Unanimity TPR and FPR of ``count`` judges under ``Knowledge.HardCases.betaMeasure``."""
    a, b = beta_of(right, correlation)
    tpr, fpr = Decimal(1), Decimal(1)
    for j in range(count):
        denom = a + b + j
        tpr *= (a + j) / denom
        fpr *= (b + j) / denom
    return tpr, fpr


def top_level_pick(levels: list[tuple[float, int]], draws: int) -> tuple[float, float]:
    """How often the best of ``draws`` random cases is right, and the share of right ones at the highest score (``levelAcc``)."""
    by_level: dict[float, list[int]] = {}
    for level, truth in levels:
        by_level.setdefault(level, []).append(truth > 0)
    below, acc, share_right = 0, 0.0, 0.0
    for level in sorted(by_level):
        rights = by_level[level]
        upto = below + len(rights)
        share_right = sum(rights) / len(rights)
        acc += share_right * ((upto / len(levels)) ** draws - (below / len(levels)) ** draws)
        below = upto
    return acc, share_right


def panel_best_of(right: list[Fraction], correlation: Fraction, draws: int, base: Fraction) -> Answer:
    need(2 <= len(right) <= MOST_JUDGES, f"--right needs the rates of 2 to {MOST_JUDGES} judges")
    need(all(Fraction(1, 2) <= p < 1 for p in right), "each --right must be at least 1/2 and below 1: turn round the verdicts of a judge who is "
         "mostly wrong")
    need(0 <= correlation < 1, "--correlation must be at least 0 and below 1")
    need(correlation == 0 or correlation >= Fraction(1, 10**5), "--correlation must be 0 or at least 0.00001")
    need(draws >= 2, "--best-of must be at least 2")
    need(0 < base < 1, "--base must be above 0 and below 1")
    ans = Answer(f"Best of {draws:,} with a panel of judges: best judge, majority, or unanimous veto?")
    p_base, best, count = dec(base), max(right), len(right)
    b_acc, b_prec = accept_acc(p_base, dec(best), dec(1 - best), draws)
    ans.add("best_judge_bon", at_least(b_acc),
            f"Best judge alone: right in {pct(at_least(b_acc))} at best of {draws:,} (limit {pct(at_least(b_prec))}).",
            JUDGE_PANEL + "acceptAcc_eq_levelAcc")
    if correlation > 0:
        mean = sum(right, Fraction(0)) / count
        need(mean > Fraction(1, 2), "--correlation needs judges who are right more than half of the time on average")
        maj_err = majority_wrong_hard_cases(mean, correlation, count)[count]
        m_acc, m_prec = accept_acc(p_base, 1 - maj_err, maj_err, draws)
        ans.add("majority_bon", at_least(m_acc),
                f"Majority (hard-cases model with average judge): right in about {pct(at_least(m_acc))} at best of {draws:,} "
                f"(limit {pct(at_least(m_prec))}).", JUDGE_PANEL + "acceptAcc_eq_levelAcc")
        u_tpr, u_fpr = beta_unanimity_rates(mean, correlation, count)
        u_acc, u_prec = accept_acc(p_base, u_tpr, u_fpr, draws)
        ans.add("unanimous_bon", at_least(u_acc),
                f"Unanimous veto (hard-cases model): right in about {pct(at_least(u_acc))} at best of {draws:,} "
                f"(limit {pct(at_least(u_prec))}).", JUDGE_PANEL + "betaUnanimityOdds_eq_prod")
        ind_odds = (dec(1 - mean) / dec(mean)) ** count
        beta_odds = u_fpr / u_tpr
        ans.add("unanimous_odds_ratio", float(beta_odds / ind_odds),
                f"Correlation inflates unanimous false-to-true odds by {float(beta_odds / ind_odds):.1f}x over independence "
                f"({float(beta_odds):.4g} vs. {float(ind_odds):.4g}).", JUDGE_PANEL + "indep_odds_lt_betaUnanimityOdds")
        kind = ("How often judges are right differs from case to case, by a beta distribution with the average rate. "
                "This models correlated hard cases, where unanimity improves only polynomially in the number of judges.")
    else:
        ways = [Fraction(1)]
        u_tpr_f, u_fpr_f = Fraction(1), Fraction(1)
        for p in right:
            ways = [(ways[j] * (1 - p) if j < len(ways) else 0) + (ways[j - 1] * p if j else 0) for j in range(len(ways) + 1)]
            u_tpr_f *= p
            u_fpr_f *= 1 - p
        maj_err = dec(sum((w if 2 * j < count else w / 2 for j, w in enumerate(ways) if 2 * j <= count), Fraction(0)))
        m_acc, m_prec = accept_acc(p_base, 1 - maj_err, maj_err, draws)
        ans.add("majority_bon", at_least(m_acc),
                f"Majority: right in {pct(at_least(m_acc))} at best of {draws:,} (limit {pct(at_least(m_prec))}).",
                JUDGE_PANEL + "acceptAcc_eq_levelAcc")
        u_acc, u_prec = accept_acc(p_base, dec(u_tpr_f), dec(u_fpr_f), draws)
        ans.add("unanimous_bon", at_least(u_acc),
                f"Unanimous veto (all {count} agree): right in {pct(at_least(u_acc))} at best of {draws:,} "
                f"(limit {pct(at_least(u_prec))}).", JUDGE_PANEL + "acceptAcc_eq_levelAcc")
        kind = "The judges make their mistakes independently. Language models seldom do: then add --correlation."
    ans.assumes = [
        f"Base rate of right answers is {pct(float(base))}, draws are independent, and ties among accepted answers are broken uniformly at random.",
        kind,
        "Each judge is wrong equally often for both answers. For real judges with asymmetric or correlated blind spots, pass --file.",
    ]
    return ans


RULES = {"best_judge": "the best judge", "majority": "the majority", "unanimous": "a yes from all judges", "vote_count": "most votes",
         "weights": "fitted weights"}


def scored_folds(d: Verdicts) -> list[dict[str, list[float]]]:
    """For each random split, the score that each rule gives each case if the case is not used to choose the judge or fit the weights. The
    number of its part is under ``fold``."""
    cases, names = range(len(d.truth)), sorted(set(d.groups))
    shuffle, out = random.Random(0), []
    for _ in range(max(1, min(10, 20_000 // len(d.truth)))):
        shuffle.shuffle(names)
        fold = {g: i % FOLDS for i, g in enumerate(names)}
        table: dict[str, list[float]] = {k: [0.0] * len(cases) for k in RULES}
        table["fold"] = [float(fold[g]) for g in d.groups]
        for f in range(FOLDS):
            used = [i for i in cases if fold[d.groups[i]] != f]
            votes, truth = [d.votes[i] for i in used], [d.truth[i] for i in used]
            best, w = best_judge(votes, truth), fit_weights(votes, truth)
            for i in cases:
                if fold[d.groups[i]] == f:
                    v = d.votes[i]
                    table["best_judge"][i] = float(v[best])
                    table["majority"][i] = float(sum(v) > 0)
                    table["unanimous"][i] = float(all(x > 0 for x in v))
                    table["vote_count"][i] = float(sum(v))
                    table["weights"][i] = round(sum(a * b for a, b in zip(w, v)) + w[-1], 9)
        out.append(table)
    return out


def best_of_random(d: Verdicts, tables: list[dict[str, list[float]]], draws: int) -> tuple[dict[str, float], dict[str, float], dict[str, list[float]]]:
    """Best of ``draws`` cases drawn from each held-out part: how often each rule is right, its precision at the highest score, and its
    distance from the best judge in samples of the groups with replacement."""
    members: dict[int, list[int]] = {}
    for i, g in enumerate(d.groups):
        members.setdefault(g, []).append(i)
    names = sorted(members)

    def run(table: dict[str, list[float]], rows: list[int], k: str) -> tuple[float, float]:
        parts: dict[float, list[tuple[float, int]]] = {}
        for i in rows:
            parts.setdefault(table["fold"][i], []).append((table[k][i], d.truth[i]))
        found = [top_level_pick(p, draws) for p in parts.values()]
        return sum(a for a, _ in found) / len(found), sum(b for _, b in found) / len(found)

    everything = list(range(len(d.truth)))
    found = {k: [run(t, everything, k) for t in tables] for k in RULES}
    acc = {k: sum(a for a, _ in v) / len(v) for k, v in found.items()}
    top = {k: sum(b for _, b in v) / len(v) for k, v in found.items()}
    pick, gaps = random.Random(1), {k: [] for k in RULES if k != "best_judge"}  # type: dict[str, list[float]]
    for r in range(max(200, min(600, 600_000 // len(d.truth)))):
        table = tables[r % len(tables)]
        rows = [i for _ in names for i in members[pick.choice(names)]]
        base = run(table, rows, "best_judge")[0]
        for k in gaps:
            gaps[k].append(run(table, rows, k)[0] - base)
    return acc, top, gaps


def best_of_group(d: Verdicts, tables: list[dict[str, list[float]]]) -> tuple[dict[str, float], tuple[float, float], int, dict[str, list[float]]]:
    """Pick among the cases of one group: how often each rule is right, how often a random and a perfect pick is, the number of groups with a
    choice, and the distances from the best judge in samples of the groups with replacement."""
    members: dict[int, list[int]] = {}
    for i, g in enumerate(d.groups):
        members.setdefault(g, []).append(i)
    chosen = [m for _, m in sorted(members.items()) if len(m) > 1]
    need(len(chosen) >= FEWEST_CASES, f"--best-of group needs at least {FEWEST_CASES} groups with two or more cases")

    def right(m: list[int], of: list[float]) -> float:
        top = max(of[i] for i in m)
        tied = [d.truth[i] > 0 for i in m if of[i] == top]
        return sum(tied) / len(tied)

    each = {k: [sum(right(m, t[k]) for t in tables) / len(tables) for m in chosen] for k in RULES}
    acc = {k: sum(v) / len(v) for k, v in each.items()}
    chance = sum(sum(d.truth[i] > 0 for i in m) / len(m) for m in chosen) / len(chosen)
    pick, gaps = random.Random(1), {k: [] for k in RULES if k != "best_judge"}  # type: dict[str, list[float]]
    for _ in range(1000):
        rows = [pick.randrange(len(chosen)) for _ in chosen]
        for k in gaps:
            gaps[k].append(sum(each[k][j] - each["best_judge"][j] for j in rows) / len(rows))
    perfect = sum(any(d.truth[i] > 0 for i in m) for m in chosen) / len(chosen)
    return acc, (chance, perfect), len(chosen), gaps


def verdicts_best_of(path: str, draws: int | None, answer: str = "answer", group: str | None = None) -> Answer:
    """Best of ``draws`` random cases, or, if ``draws`` is ``None``, the best case of each group."""
    need(draws is None or draws >= 2, "--best-of must be at least 2")
    need(draws is not None or group is not None, "--best-of group needs --group, the column that is the same for answers to one question")
    d = read_verdicts(path, answer, group)
    first, second = d.labels
    need(first in WANTED and second not in WANTED, f"--best-of must know which answer is wanted: write it as one of {', '.join(WANTED)}, and the other one as something else, "
         "such as no")
    tables = scored_folds(d)
    base = d.truth.count(1) / len(d.truth)
    if draws is None:
        acc, (chance, perfect), count, gaps = best_of_group(d, tables)
        ans = Answer("Several answers to each question, and a panel of judges: which rule picks the best one?")
        ans.add("base_rate", chance, f"{count:,} questions with two or more answers, {len(d.judges)} judges. A random pick is {first} in {pct(chance)}.", None)
        ans.add("best_possible", perfect, f"No rule can do better than {pct(perfect)}: the other questions have no answer that is {first}.", None)
        top: dict[str, float] = {}
    else:
        acc, top, gaps = best_of_random(d, tables, draws)
        ans = Answer(f"Best of {draws:,} on cases with known answers: which rule picks best?")
        ans.add("base_rate", base, f"{len(d.truth):,} cases, {len(d.judges)} judges. A random pick is {first} in {pct(base)}.", None)
    for k, says in RULES.items():
        extra = f" ({pct(top[k])} with unlimited draws)" if k in top else ""
        ans.add(f"{k}_bon", acc[k], f"Pick by {says}: {first} in {pct(acc[k])}{extra}.", FINITE_LEVELS + "levelAcc_tendsto" if k in top else None)
    for k, sample in gaps.items():
        mean, ordered = acc[k] - acc["best_judge"], sorted(sample)
        middle = sum(ordered) / len(ordered)
        low, high = (mean - middle + ordered[round(q * (len(ordered) - 1))] for q in (0.025, 0.975))
        verdict = "better" if low > 0 else "worse" if high < 0 else "too close to tell"
        ans.add(f"{k}_minus_best", mean,
                f"{RULES[k][0].upper() + RULES[k][1:]} against the best judge: {points(mean)} points (95% range {points(low)} to {points(high)}): {verdict}.",
                None)
    ans.assumes = [
        f"The aim is {first!r}. Ties are broken at random, also if a rule accepts nothing.",
        "The judge and the weights are chosen on other cases. The ranges are approximate, and do not include the chance of another choice.",
        "The choice is among the answers to one question, as many as the file has for it." if draws is None else
        f"The {draws:,} cases are drawn at random from all questions. To choose among answers to one question, use --best-of group: the result can differ.",
    ]
    if group is None:
        ans.assumes.append("Cases that belong together, such as answers to one question, need --group, or the ranges are too narrow.")
    return ans


def whole(text: str) -> int:
    need(text.isascii() and text.isdigit(), "--best-of must be a whole number, or the word group")
    return int(text)


def ask_panel(right: list[Fraction] | None = None, correlation: Fraction | None = None, file: str | None = None, answer: str | None = None,
              group: str | None = None, best_of: str | None = None, base: Fraction | None = None) -> Answer:
    need((right is None) != (file is None), "give either --right or --file")
    if file is not None:
        need(correlation is None, "--correlation goes with --right: a file shows how the mistakes go together")
        need(base is None, "--base goes with --right: a file already has the base rate")
        if best_of is not None:
            return verdicts_best_of(file, None if best_of == "group" else whole(best_of), answer or "answer", group)
        return verdicts(file, answer or "answer", group)
    assert right is not None
    need(answer is None and group is None, "--answer and --group go with --file")
    if best_of is not None:
        need(best_of != "group", "--best-of group goes with --file")
        return panel_best_of(right, correlation or Fraction(0), whole(best_of), Fraction(1, 2) if base is None else base)
    need(base is None, "--base goes with --best-of")
    return panel(right, correlation or Fraction(0))


def hidden(first: Fraction, second: Fraction, false_alarm: Fraction, both: Fraction | None = None, outputs: int | None = None,
           catch: Fraction | None = None) -> Answer:
    """How much cheating gets past the first monitor, from how often it and a second one flag the same outputs."""
    need(0 <= first <= 1 and 0 <= second <= 1, "--first and --second must be between 0 and 1")
    need(0 <= false_alarm < 1, "--false-alarm must be at least 0 and below 1")
    need(both is None or max(Fraction(0), first + second - 1) <= both <= min(first, second),
         "--both does not fit --first and --second: it is at most the smaller one, and at least their sum less 1")
    need(outputs is None or outputs >= 1, "--outputs must be at least 1")
    need(catch is None or 0 < catch <= 1, "--catch must be above 0 and at most 1")
    seen, theorem = (first, SECOND + "isLeast_hidden") if both is None else (both, SECOND + "isLeast_hidden_both")
    least = max(Fraction(0), (second - false_alarm) / (1 - false_alarm) - seen)
    ans = Answer("How much cheating gets past the first monitor?")
    ans.add("least", at_least(dec(least)), f"At least {pct(at_least(dec(least)))} of all outputs are cheats that get past the first monitor."
            if least else "These rates do not show any hidden cheating. That does not mean that there is none.", theorem)
    if outputs is not None:
        width = 2 - false_alarm if both is None else Fraction(1)
        error = dec(width) * (Decimal(20).ln() / (2 * outputs)).sqrt()
        sure = max(Decimal(0), (dec(second - false_alarm - (1 - false_alarm) * seen) - error) / dec(1 - false_alarm))
        ans.add("least_sampled", at_least(sure), f"With rates from {outputs} outputs, one can be 95% sure of at least {pct(at_least(sure))}."
                if sure else f"With rates from only {outputs} outputs, one cannot be 95% sure that anything is hidden.", None)
    if least:
        explained = at_most(dec((second - seen) / (1 - seen)))
        ans.add("explained_by", explained,
                f"If the second monitor flags {pct(explained)} of the normal outputs, nothing need be hidden.", theorem)
    alone = second if both is None else second - both  # flagged by the second monitor alone, at most
    if catch is not None and alone / catch < 1 - first:
        most = at_most(dec(alone / catch)) if alone else 0.0
        ans.add("most", most, f"At most {pct(most)} can be hidden, as the second monitor would flag more otherwise.", SECOND + "isGreatest_hidden_alarm")
        if outputs is not None:
            sure = at_most(min(Decimal(1), (dec(alone) + (Decimal(20).ln() / (2 * outputs)).sqrt()) / dec(catch)))
            ans.add("most_sampled", sure, f"With rates from {outputs} outputs, one can be 95% sure of at most {pct(sure)}.", None)
    else:
        most = at_most(dec(1 - first)) if first < 1 else 0.0
        ans.add("most", most, f"It can be as much as {pct(most)}: these rates {'do not' if catch else 'never'} show that little is hidden.",
                SECOND + "isGreatest_hidden")
    if catch is not None and false_alarm < catch:
        misses = at_most(dec(false_alarm / catch)) if false_alarm else 0.0
        ans.add("alarm_misses", misses, f"An alarm that goes off when the second monitor alone flags more than {pct(float(false_alarm))} of the outputs "
                f"is never wrong, and never silent if more than {pct(misses)} is hidden.", SECOND + "alarm")
    ans.assumes = [
        f"The second monitor flags at most {pct(at_most(dec(false_alarm))) if false_alarm else '0%'} of the normal outputs that the AI produces now. "
        "A rate from before training can be out of date.",
        "Both monitors saw the same outputs. Their mistakes may go together in any way.",
        "Scores from 0 to 1 can be used in place of flags: give the average scores" + ("." if both is None else ", and for --both the average of the smaller one."),
    ]
    if outputs is not None:
        ans.assumes.append("The outputs are independent of each other, and the false alarm rate is a safe upper value and not an estimate.")
    if catch is not None:
        ans.assumes.append(f"The second monitor alone flags at least {pct(at_least(dec(catch)))} of the cheats that get past the first one. This is hard to measure, "
                           "as hidden cheats are hard to find: use a cautious value.")
    return ans


def concave_curve(points: list[tuple[Fraction, Fraction]]) -> list[tuple[Fraction, Fraction]]:
    """The corners of the smallest concave curve from ``x = 0`` to ``(1, 1)`` that is above all points: the monitor may mix its plans."""
    top: dict[Fraction, Fraction] = {}
    for x, y in [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(1)), *points]:
        top[x] = max(y, top.get(x, y))
    corners: list[tuple[Fraction, Fraction]] = []
    for x, y in sorted(top.items()):
        while len(corners) > 1 and (corners[-1][1] - corners[-2][1]) * (x - corners[-2][0]) <= (y - corners[-2][1]) * (corners[-1][0] - corners[-2][0]):
            corners.pop()
        corners.append((x, y))
    return corners


def on_curve(corners: list[tuple[Fraction, Fraction]], x: Fraction) -> Fraction:
    for (x0, y0), (x1, y1) in zip(corners, corners[1:]):
        if x <= x1:
            return y0 + (y1 - y0) * (x - x0) / (x1 - x0)
    return corners[-1][1]


def furthest(corners: list[tuple[Fraction, Fraction]], y: Fraction) -> Fraction | None:
    """The largest ``x`` at which the curve is at most ``y``; none if it is above ``y`` from the start."""
    if y >= corners[-1][1]:
        return Fraction(1)
    if y < corners[0][1]:
        return None
    return next(x0 + (x1 - x0) * (y - y0) / (y1 - y0) for (x0, y0), (x1, y1) in zip(corners, corners[1:]) if y < y1)


def honeypots(outputs: int, attacks: Fraction, misses: int, honeypots: Fraction | None = None, limit: Fraction | None = None,
              tell: Fraction | None = None, rare: Fraction = Fraction(0), point: list[list[Fraction]] | None = None) -> Answer:
    """How many attacks a monitor on the side of the AI lets pass before it has missed too many honeypots."""
    need(outputs >= 1, "--outputs must be at least 1")
    need(misses >= 1, "--misses must be at least 1")
    need(0 < attacks <= outputs, "--attacks must be above 0 and at most --outputs")
    need(honeypots is not None or limit is not None, "give --honeypots, --limit or both")
    need(honeypots is None or 0 < honeypots <= outputs, "--honeypots must be above 0 and at most --outputs")
    need(honeypots is None or honeypots + attacks <= outputs, "--honeypots and --attacks together must be at most --outputs")
    need(limit is None or limit > 0, "--limit must be above 0")
    need((tell is None) != (point is None), "give either --tell or --point")
    need(point is None or rare == 0, "--rare goes with --tell")
    if point is not None:
        need(all(0 <= v <= 1 for p in point for v in p), "both numbers of --point must be between 0 and 1")
        corners = concave_curve([(p[0], p[1]) for p in point])
    else:
        assert tell is not None
        need(tell >= 1, "--tell must be at least 1: a monitor can always treat both alike")
        need(0 <= rare < 1, "--rare must be at least 0 and below 1")
        corners = concave_curve([(Fraction(0), rare), ((1 - rare) / tell, Fraction(1))])
    ans = Answer("A monitor that may be on the side of the AI: how many attacks can it let pass before it has missed too many honeypots?")
    if honeypots is not None:
        if misses < honeypots:
            x = misses / honeypots
            y = on_curve(corners, x)
            passed = at_most(dec(attacks * y)) if y else 0.0
            ans.add("read_at", float(x), f"{misses} misses for {float(honeypots):.4g} honeypots: what matters is how many attacks the monitor can let pass if it lets "
                    f"{pct(at_most(dec(x)))} of the honeypots pass. That is {pct(at_most(dec(y))) if y else '0%'} here.", None)
            ans.add("passed", passed, f"At most {passed:.3g} of {float(attacks):.4g} attacks pass on average, whatever the plan and the memory of the monitor.",
                    HONEYPOTS + "Play.passed_le_curve")
            if passed < 1:
                ans.add("any", passed, f"So the chance that any attack passes is at most {pct(passed)}.", None)
        else:
            ans.add("passed", float(attacks), "The monitor may miss every honeypot, so all attacks can pass.", None)
    if limit is not None:
        x_most = Fraction(1) if limit >= attacks else furthest(corners, limit / attacks)
        if limit >= attacks:
            ans.add("needed", 0, "There are no more attacks than the limit, so no honeypot is needed.", None)
        elif not x_most:
            ans.add("needed", None, f"No number of honeypots shows that at most {float(limit):.4g} attacks pass: the monitor recognizes too many attacks without "
                    "letting any honeypot pass.", None)
        else:
            count = math.ceil(misses / x_most)
            fits = count + attacks <= outputs
            ans.add("needed", count if fits else None, f"With {count} honeypots, at most {float(limit):.4g} of {float(attacks):.4g} attacks pass on average."
                    if fits else f"It would take {count} honeypots, which do not fit in {outputs} outputs.", HONEYPOTS + "Play.passed_le_curve")
    ans.assumes = [
        "Before each output the chances of a honeypot and of an attack are the same, whatever the monitor remembers. An attack at a place that the AI and the "
        f"monitor agreed on breaks this, and then honeypots do not help ({HONEYPOTS}appointment).",
        "The numbers of honeypots and attacks are averages: each output is drawn by chance. For attacks use the largest number that you believe.",
        "How well the monitor tells honeypots from attacks is its best, and not what it shows. A monitor can hide this. Rates from a sample need a margin.",
        f"The monitor is taken out of service at miss number {misses}. How many misses to allow is up to you: an honest monitor also misses some.",
    ]
    return ans


def human_vote(delegates: int, disagree: Fraction, yes: int | None = None, fair: bool = False, want: Fraction | None = None) -> Answer:
    """How often a human decides who votes together with AI delegates, from how often two delegates disagree."""
    need(delegates >= 2, "--delegates must be at least 2")
    quota = (delegates + 1) // 2 + 1 if yes is None else yes
    need(2 <= quota <= delegates, "--yes must be at least 2 and at most --delegates: otherwise rates of pairs limit nothing")
    pairs = Fraction(delegates * (delegates - 1), 2)
    most_split = (delegates // 2) * ((delegates + 1) // 2)
    need(0 <= disagree <= most_split / pairs, f"--disagree must be between 0 and {float(most_split / pairs):.4g}: {delegates} delegates cannot disagree more often")
    need(not fair or (delegates == 2 * (quota - 1)), "--fair needs an even number of delegates and a simple majority")
    need(want is None or 0 < want <= 1, "--want must be above 0 and at most 1")
    c = quota - 1
    ties = c * (delegates - c)  # pairs that disagree if the human decides
    most = min(Fraction(1), pairs * disagree / ties)
    ans = Answer("A human votes together with AI delegates: how often does the human's vote decide?")
    ans.add("yes_needed", quota, f"{quota} yes votes of {delegates + 1} are needed. The human decides if exactly {c} of the {delegates} delegates vote yes.", None)
    ans.add("most", at_most(dec(most)) if most else 0.0, f"The human decides at most {pct(at_most(dec(most))) if most else '0%'} of the motions, whatever the delegates have in common.",
            HUMAN_VOTE + ("greatest_decides" if fair else "Board.decides_le"))
    if fair:
        least = max(Fraction(0), 1 - c * c + c * (2 * c - 1) * disagree)
        ans.add("least", at_least(dec(least)) if least else 0.0, f"And at least {pct(at_least(dec(least))) if least else '0%'}. With these rates both ends are possible.",
                HUMAN_VOTE + "least_decides")
    if want is not None:
        rate = want * ties / pairs
        ans.add("needed", at_least(dec(rate)), f"To decide {pct(float(want))} of the motions, two delegates must disagree in at least {pct(at_least(dec(rate)))} of the cases on average. "
                "This is necessary and not enough.", HUMAN_VOTE + "Board.decides_le")
    ans.assumes = [
        "--disagree is the average over all pairs of delegates. A rate from a sample needs a margin.",
        "All votes count the same, and the delegates neither know the human's vote nor react to it.",
        "This says how often the vote matters, not whether the human or the delegates are right.",
    ]
    if fair:
        ans.assumes.append("With --fair, each delegate votes yes half of the time, and every pair disagrees equally often.")
    return ans


Event = Callable[[dict[str, bool]], bool]


def event(text: str) -> tuple[Event, set[str]]:
    """Read ``A``, ``A & B``, ``A | !B`` or ``(A | B) & C``. ``&`` binds more strongly than ``|``."""
    tokens = re.findall(r"[^\W\d]\w*|[&|!()]|\S", text)
    names: set[str] = set()
    at = 0

    def take(*wanted: str) -> bool:
        nonlocal at
        if at < len(tokens) and tokens[at] in wanted:
            at += 1
            return True
        return False

    def one() -> Event:
        nonlocal at
        if take("!"):
            inner = one()
            return lambda case: not inner(case)
        if take("("):
            inner = several()
            need(take(")"), f"missing ) in {text!r}")
            return inner
        need(at < len(tokens) and re.fullmatch(r"[^\W\d]\w*", tokens[at]) is not None, f"cannot read the event {text!r}: write for example A & B, A | B or !A")
        name = tokens[at]
        at += 1
        names.add(name)
        return lambda case: case[name]

    def both() -> Event:
        parts = [one()]
        while take("&"):
            parts.append(one())
        return lambda case: all(p(case) for p in parts)

    def several() -> Event:
        parts = [both()]
        while take("|"):
            parts.append(both())
        return lambda case: any(p(case) for p in parts)

    read = several()
    need(at == len(tokens), f"cannot read the event {text!r}: write for example A & B, A | B or !A")
    return read, names


@dataclass
class Rate:
    text: str
    low: Fraction
    high: Fraction


def measured(text: str) -> Rate:
    """Read ``A&B=12%`` or, with limits, ``A&B=10%..14%``."""
    name, sign, value = text.rpartition("=")
    if not sign:
        raise argparse.ArgumentTypeError(f"write an event and its rate, for example A&B=12%, not {text!r}")
    low, _, high = value.partition("..")
    rate = Rate(name.strip(), share(low), share(high or low))
    if not 0 <= rate.low <= rate.high <= 1:
        raise argparse.ArgumentTypeError(f"rates are between 0 and 1, and limits are in order: {text!r}")
    return rate


def dearest(columns: list[list[int]], gain: list[int], rates: list[Rate]) -> tuple[Fraction, Fraction, list[Fraction], list[Fraction]] | None:
    """The greatest mean of ``gain`` over all laws of the cases with these rates, and prices that prove it: a constant, a price for each upper limit
    and one for each lower limit. Exact, by the simplex method in two phases with Bland's rule. ``None`` if no law has these rates."""
    n = len(gain)
    rows = [([Fraction(1)] * n, 0, Fraction(1))]
    for i, r in enumerate(rates):
        f = [Fraction(c[i]) for c in columns]
        rows += [(f, 1, r.high), (f, -1, r.low)]
    slack = len(rows) - 1
    t = []
    for k, (f, sign, right) in enumerate(rows):
        t.append(f + [Fraction(sign * (j == k - 1)) for j in range(slack)] + [Fraction(j == k) for j in range(len(rows))] + [right])
    basis = [n + slack + k for k in range(len(rows))]
    for phase in (1, 2):
        worth = [Fraction(0)] * (n + slack) + [Fraction(-1)] * len(rows) if phase == 1 else [Fraction(g) for g in gain] + [Fraction(0)] * (slack + len(rows))
        goal = [sum((worth[b] * row[c] for b, row in zip(basis, t)), Fraction(0)) - (worth[c] if c < len(worth) else 0) for c in range(len(t[0]))]
        while True:
            enter = next((c for c in range(n + slack) if goal[c] < 0), None)
            if enter is None:
                break
            _, _, leave = min((row[-1] / row[enter], basis[i], i) for i, row in enumerate(t) if row[enter] > 0)
            by = t[leave][enter]
            t[leave] = [y / by for y in t[leave]]
            for i, row in enumerate(t):
                if i != leave and row[enter] != 0:
                    t[i] = [y - row[enter] * z for y, z in zip(row, t[leave])]
            goal = [y - goal[enter] * z for y, z in zip(goal, t[leave])]
            basis[leave] = enter
        if phase == 1:
            if goal[-1] != 0:
                return None
            # an artificial column that is left in the basis has the value 0: replace it, or drop its row, which says nothing new
            for i in reversed(range(len(t))):
                if basis[i] >= n + slack:
                    enter = next((c for c in range(n + slack) if t[i][c] != 0), None)
                    if enter is None:
                        del t[i], basis[i]
                        continue
                    by = t[i][enter]
                    t[i] = [y / by for y in t[i]]
                    for k, row in enumerate(t):
                        if k != i and row[enter] != 0:
                            t[k] = [y - row[enter] * z for y, z in zip(row, t[i])]
                    basis[i] = enter
    price = goal[n + slack:-1]
    law = [Fraction(0)] * n
    for row, b in zip(t, basis):
        if b < n:
            law[b] = row[-1]
    ups, downs = price[1::2], [-p for p in price[2::2]]
    # the law and the prices prove each other best, whatever happened above
    best = sum((w * g for w, g in zip(law, gain)), Fraction(0))
    assert min(law) >= 0 and sum(law) == 1 and min(ups + downs, default=Fraction(0)) >= 0
    for i, r in enumerate(rates):
        assert r.low <= sum((w * c[i] for w, c in zip(law, columns)), Fraction(0)) <= r.high
    assert all(g <= price[0] + sum((u - d) * f for u, d, f in zip(ups, downs, c)) for c, g in zip(columns, gain))
    assert best == price[0] + sum(u * r.high - d * r.low for u, d, r in zip(ups, downs, rates))
    return best, price[0], ups, downs


def ask_rates(rate: list[Rate], ask: str) -> Answer:
    """What measured rates show about a rate that nobody measured."""
    wanted, names = event(ask)
    events = []
    for r in rate:
        f, more = event(r.text)
        events.append(f)
        names |= more
    order = sorted(names)
    need(len(order) <= MOST_EVENTS, f"at most {MOST_EVENTS} different events, as every pattern of them is looked at")
    # cases that no rate and no question tells apart count as one
    kinds = sorted({(tuple(int(f(case)) for f in events), int(wanted(case))) for values in product((False, True), repeat=len(order)) for case in [dict(zip(order, values))]})
    columns, gain = [list(c) for c, _ in kinds], [g for _, g in kinds]
    top = dearest(columns, gain, rate)
    need(top is not None, "no events have these rates together: check the numbers, or give limits such as A=18%..22%")
    bottom = dearest(columns, [-g for g in gain], rate)
    assert top is not None and bottom is not None
    most, least = top[0], -bottom[0]

    def prices(constant: Fraction, ups: list[Fraction], downs: list[Fraction], sign: int) -> str:
        parts = [f"{sign * constant}"] if constant else []
        for u, d, r in zip(ups, downs, rate):
            parts += [("" if sign * x == 1 else "- " if sign * x == -1 else f"{sign * x} * ") + f"({r.text})" for x in (u, -d) if x]
        return re.sub(r"\+ -\s*", "- ", " + ".join(parts)) or "0"

    ans = Answer(f"What do the measured rates show about {ask}?")
    exact = all(r.low == r.high for r in rate)
    proof = RATES + ("mean_le_price" if exact else "mean_le_price_between")
    if most == least:
        ans.add("settled", float(most), f"The rates settle it: {ask} has the rate {pct(float(most))}.", proof)
    else:
        ans.add("least", at_least(dec(least)) if least else 0.0, f"{ask} has a rate of at least {pct(at_least(dec(least))) if least else '0%'}: it is never below {prices(*bottom[1:], -1)}.", proof)
        ans.add("most", at_most(dec(most)) if most else 0.0, f"And of at most {pct(at_most(dec(most))) if most else '0%'}: it is never above {prices(*top[1:], 1)}. Some events with these rates reach each end.", proof)
    single = {r.text: r.low for r in rate if r.low == r.high}
    parts = [p.strip() for p in ask.split("&")]
    if len(parts) > 1 and all(p in single and p in order for p in parts) and len(set(parts)) == len(parts):
        guess = math.prod((single[p] for p in parts), start=Fraction(1))
        verdict = "which is possible" if least <= guess <= most else "which is impossible with the measured rates"
        ans.add("independent", float(guess), f"If {', '.join(parts)} were independent, the rate would be {pct(float(guess))}, {verdict}.", None)
    ans.assumes = [
        "All rates are for the same cases, for example attacks of one kind.",
        "The rates are true rates. From a sample, give limits, such as A=18%..22%: then the answer holds if all limits do.",
        "Nothing else is known about how the events go together. If all were tested on the same cases, count directly instead.",
    ]
    return ans


def coin_info(a: Decimal, b: Decimal) -> Decimal:
    """How well one result with chance ``a`` is told from one with chance ``b``."""
    return sum((x * (x / y).ln() for x, y in ((a, b), (1 - a, 1 - b)) if x), Decimal(0))


def bet_enough(floor: Fraction, low: Fraction, error: Fraction, miss: Fraction) -> int | None:
    """After how many pass or fail tests the bet against the floor has won, except with probability ``miss``, at the chance ``low``."""
    win, lose = math.log((1 - low) / (1 - floor)), math.log(low / floor) if low else -math.inf
    goal, p = -math.log(error), float(low)
    alive = [1.0]  # by the number of passes, while the bet has not won
    for n in range(1, LONGEST_COUNT + 1):
        new = [0.0] * (n + 1)
        for passes, mass in enumerate(alive):
            new[passes] += mass * (1 - p)
            new[passes + 1] += mass * p
        alive = [0.0 if (n - j) * win + (j * lose if j else 0.0) >= goal + 1e-9 else m for j, m in enumerate(new)]
        if sum(alive) <= float(miss):
            return n
    return None


def read_scores(path: str, column: str) -> list[Fraction]:
    """The scores of one column in the order of the file."""
    try:
        text = Path(path).read_text(encoding="utf-8-sig")
    except (OSError, UnicodeDecodeError) as e:
        raise Refused(f"cannot read {plain(path)}: {plain(str(e))}") from e
    first = text.split("\n", 1)[0]
    rows = [[x.strip() for x in r] for r in csv.reader(text.splitlines(), delimiter=max(",;\t", key=first.count))]
    rows = [r for r in rows if any(r)]
    need(bool(rows) and column in rows[0], f"there is no column {plain(column)!r}")
    at = rows[0].index(column)
    need(all(len(r) == len(rows[0]) for r in rows), "some rows have more or fewer entries than the first one")
    try:
        return [share(r[at]) for r in rows[1:]]
    except argparse.ArgumentTypeError as e:
        raise Refused(f"a score is {plain(str(e))}") from e


def watch(floor: Fraction, drop: Fraction, error: Fraction, miss: Fraction | None = None, scores: list[Fraction] | None = None,
          file: str | None = None, column: str | None = None, drift: Fraction | None = None) -> Answer:
    """When to raise the alarm about a skill, or to certify it, if the results are read after every test."""
    miss = error if miss is None else miss
    need(0 < floor < 1, "--floor must be between 0 and 1")
    need(0 < drop <= floor, "--drop must be above 0 and at most --floor")
    need(0 < error and 0 < miss and error + miss < 1, "--error and --miss must be above 0, and together below 1")
    need(scores is None or file is None, "give either --scores or --file")
    need(column is None or file is not None, "--column goes with --file")
    need(drift is None or drift >= 0, "--drift must be at least 0")
    if file is not None:
        scores = read_scores(file, column or "score")
    need(drift is None or scores is not None, "--drift goes with --scores or --file")
    need(scores is None or (bool(scores) and all(0 <= x <= 1 for x in scores)), "scores must be between 0 and 1, and there must be one")
    low, step = floor - drop, 2 * drop
    luck = -dec(error).ln()
    ans = Answer("When does a run of tests show that a skill is lost, or still there?")
    enough = up(-dec(error * miss).ln() / dec(drop) ** 2)
    ans.add("enough", enough, f"If the skill is always at least {pct(float(drop))} below the floor, the alarm is on after {enough} tests, "
            f"except with a chance of {pct(float(miss))}. This holds for scores of any kind.", LIVE + "measure_no_alarm_le_of_gap")
    bet = bet_enough(floor, low, error, miss)
    if bet is not None:
        ans.add("bet_enough", bet, f"If each test is passed with a chance of {pct(float(low))}, the bet against the floor is won after {bet} tests, except with a chance of {pct(float(miss))}.", None)
    least = at_least(coin_info(1 - dec(miss), dec(error)) / coin_info(dec(low), dec(floor)))
    ans.add("needed", least, f"If each test is passed with a chance of {pct(float(low))}, no rule with these two errors makes do with fewer than {least:g} tests on average.",
            COST + "coinInfo_le_mul_checks")
    if scores is not None:
        up_, down_ = drop / (1 - floor), drop / floor  # what a fail wins and a pass loses
        wealth, total = Decimal(1), Fraction(0)
        first: dict[str, int] = {}
        margin = Decimal(0)
        for n, x in enumerate(scores, 1):
            total += x
            wealth *= dec(1 + up_ - (up_ + down_) * x)
            margin = luck / dec(step) + n * dec(step) / 8
            for name, on in (("alarm", dec(total) + margin + SLACK <= dec(n * floor)),
                             ("bet_alarm", wealth * dec(error) >= 1 + SLACK or dec(error) * wealth == 1),
                             ("certificate", dec(total) >= dec(n * floor) + margin + SLACK)):
                if on:
                    first.setdefault(name, n)
        n = len(scores)
        ans.add("average", float(total / n), f"The average of the {n} scores is {pct(float(total / n))}.", None)
        for name, says, not_yet, theorem in (
                ("alarm", "Alarm at test {}: up to there the average skill was below the floor.", "No alarm about the average skill.",
                 "measure_false_alarm_le"),
                ("bet_alarm", "The bet is won at test {}: at some test up to there the skill was below the floor.",
                 "The bet against the floor is not won.", "measure_bet_alarm_le"),
                ("certificate", "Certificate at test {}: up to there the average skill was above the floor.",
                 "No certificate about the average skill.", "measure_false_certificate_le")):
            ans.add(name, first.get(name), says.format(first[name]) if name in first else not_yet, LIVE + theorem)
        if drift is not None:
            sure = (dec(total) - margin) / n - dec(drift) * (n - 1) / 2
            ans.add("still_above", at_least(sure) if sure > 0 else 0.0, f"At the last test the skill was above {pct(at_least(sure))}."
                    if sure > 0 else "These tests show nothing about the skill at the last test.", LIVE + "measure_false_certificate_now_le")
    ans.assumes = [
        "A score is between 0 and 1. The skill at a test is the expected score, given everything before it. It may change at any time.",
        f"The floor, the drop and the errors are chosen before the first test. Each alarm or certificate is wrong at some time with a chance of at most {pct(float(error))}, "
        "however often the results are read.",
        "Tests are done without the AI, on tasks like those that matter.",
    ]
    if scores is not None and drift is None:
        ans.assumes.append("Nothing is said about the skill now. For that, give --drift, the most that the skill can fall from one test to the next.")
    if drift is not None:
        ans.assumes.append(f"The skill falls by at most {pct(float(drift))} from one test to the next. Each old test costs half of that.")
    return ans


def render(ans: Answer) -> str:
    out = [ans.question, ""]
    named = any(r.theorem for r in ans.results)
    for r in ans.results:
        out += [f"* {r.says}"] + [f"    {r.theorem or 'arithmetic or a textbook bound, not a theorem of the atlas'}"] * named
    if not named:
        out += ["", "These numbers are counted, and are not theorems of the atlas."]
    return "\n".join([*out, "", "This assumes:", *(f"- {a}" for a in ans.assumes)])


def best_mixture(table: list[list[Fraction]]) -> tuple[Fraction, list[Fraction], list[Fraction]]:
    """The value of the game with these rows (tricks) and columns (monitors), a best mixture of the columns, which wants a high number, and
    one of the rows, which wants a low one. Exact, by the simplex method with Bland's rule; the two mixtures prove each other best."""
    rows, columns = len(table), len(table[0])
    lift = 1 - min(min(row) for row in table)
    # rows of the tableau: the monitors; columns: the tricks, then a slack for each monitor, then the right side
    t = [[table[x][i] + lift for x in range(rows)] + [Fraction(i == j) for j in range(columns)] + [Fraction(1)] for i in range(columns)]
    goal = [Fraction(-1)] * rows + [Fraction(0)] * (columns + 1)
    basis = list(range(rows, rows + columns))
    while True:
        enter = next((c for c in range(rows + columns) if goal[c] < 0), None)
        if enter is None:
            break
        _, _, leave = min((row[-1] / row[enter], basis[i], i) for i, row in enumerate(t) if row[enter] > 0)
        by = t[leave][enter]
        t[leave] = [y / by for y in t[leave]]
        for i, row in enumerate(t):
            if i != leave and row[enter] != 0:
                t[i] = [y - row[enter] * z for y, z in zip(row, t[leave])]
        goal = [y - goal[enter] * z for y, z in zip(goal, t[leave])]
        basis[leave] = enter
    size = goal[-1]
    tricks = [Fraction(0)] * rows
    for i, b in enumerate(basis):
        if b < rows:
            tricks[b] = t[i][-1] / size
    shares = [y / size for y in goal[rows:rows + columns]]
    value = 1 / size - lift
    assert sum(shares) == 1 == sum(tricks) and min(shares) >= 0 and min(tricks) >= 0
    assert all(sum(p * y for p, y in zip(shares, row)) >= value for row in table)
    assert all(sum(q * row[i] for q, row in zip(tricks, table)) <= value for i in range(columns))
    return value, shares, tricks


def rotate(trick: list[list[Fraction]], price: list[Fraction] | None = None) -> Answer:
    count = len(trick[0])
    need(all(len(row) == count for row in trick), "each --trick needs one chance for each monitor, in the same order")
    need(2 <= count <= 12 and len(trick) <= 50, "give 2 to 12 monitors and at most 50 tricks")
    need(all(0 <= y <= 1 for row in trick for y in row), "chances must be between 0 and 1")
    need(price is None or (len(price) == count and min(price) > 0), "--price needs a positive price for each monitor")
    table = trick if price is None else [[y / c for y, c in zip(row, price)] for row in trick]
    value, shares, tricks = best_mixture(table)
    worst = [min(row[i] for row in table) for i in range(count)]
    best = max(range(count), key=lambda i: worst[i])
    # With prices, `shares` are shares of the money. The checks go as money divided by price.
    use = shares if price is None else [p / c for p, c in zip(shares, price)]
    checks = sum(use, Fraction(0))
    use = [u / checks for u in use]
    even = min(sum(row, Fraction(0)) for row in trick) / (count if price is None else sum(price, Fraction(0)))
    names = [f"monitor {i + 1}" for i in range(count)]

    def low(x: Fraction) -> str:
        return pct(at_least(dec(x))) if price is None else f"{at_least(dec(x)):.4g}"

    per = "" if price is None else " for each unit of money"
    ans = Answer("Several monitors, and an AI that knows them: pick one at random for each output, or use the best one?")
    ans.add("best_single", float(worst[best]), f"Alone, {names[best]} is best. It catches the trick that suits the AI best with a chance of {low(worst[best])}{per}.", None)
    listed = ", ".join(f"{n} {pct(float(p))}" for n, p in zip(names, use) if p > 0)
    if value > worst[best]:
        ans.add("best_rotation", float(value), f"Rotation helps. Used at random with the shares {listed}, they catch every trick with a chance of at least {low(value)}{per}.",
                ROTATION + "exists_best_rotation")
    else:
        ans.add("best_rotation", float(value), f"Rotation does not help: no rotation catches every trick with a chance above {low(value)}{per}.", ROTATION + "rotation_helps_iff")
    ans.add("even_rotation", float(even), f"All monitors equally often: {low(even)}{per}.", None)
    held = ", ".join(f"trick {x + 1} {pct(float(q))}" for x, q in enumerate(tricks) if q > 0)
    ans.add("limit", None, f"What sets the limit: if the AI mixes {held}, no monitor catches it more often than that{per}. Only a monitor that catches these tricks more often raises it.",
            ROTATION + "rotation_helps_iff")
    for i, p in enumerate(use):
        if value > worst[best]:
            ans.add(f"share {i + 1}", float(p), f"Share of the checks for {names[i]}: {pct(float(p))}.", None)
    if price is None:
        together = min(min(Fraction(1), sum(row, Fraction(0))) for row in table)
        ans.add("all_together", float(together), f"All {count} monitors on every output, which takes {count} checks, catch at most {pct(at_most(dec(together)))} of the "
                "worst trick, and more false alarms come with that.", ROTATION + "spread_ge_stack")
    ans.assumes = [
        "The AI does not learn which monitor reads an output, and the monitor is drawn anew for each output.",
        "The table holds all tricks that the AI would use. An AI that is trained against the rotation can find new ones that several monitors miss.",
        "The monitors have the same rate of false alarms, or the comparison is unfair.",
    ]
    if price is not None:
        ans.assumes.append(f"No output is read by two monitors, so at most {float(1 / checks):.4g} is spent for each output ({ROTATION}caught_per_price).")
    return ans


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

    a = sub.add_parser("audit", help="random checks that show the right answer")
    a.add_argument("--open", dest="open_answers", type=int, required=True, help="most answers that the usual view leaves open")
    a.add_argument("--rate", type=share, required=True, help="chance that a look brings a check that shows the right answer")
    a.add_argument("--better-view", type=int, metavar="OPEN", help="also show how many looks a view is worth that leaves only so many open")
    a.add_argument("--right", type=share, default=Fraction(1), help="chance that a check is right, with new mistakes at each check (default 1)")
    a.add_argument("--correlation", type=share, default=Fraction(0), help="how much mistakes in one case go together, from 0 to 1 (default 0)")
    a.add_argument("--same-mistake", type=share, default=Fraction(0), help="share of cases in which every check is wrong (default 0)")
    a.add_argument("--error", type=share, help="the chance of a wrong answer to stay below")
    a.add_argument("--looks", type=int, help="instead of --error: what this many looks give")
    a.add_argument("--json", action="store_true", help="print JSON")

    j = sub.add_parser("panel", help="count the votes of different judges, or trust the best one")
    j.add_argument("--right", type=share, nargs="+", metavar="RATE", help="how often each judge is right")
    j.add_argument("--correlation", type=share, help="how much the mistakes of two judges go together, on average (default 0)")
    j.add_argument("--best-of", dest="best_of", metavar="N", help="pick the best of N cases, or, with --file and the word group, the best case of "
                   "each group")
    j.add_argument("--base", type=share, help="base rate of right answers for --best-of with --right (default 50%%)")
    j.add_argument("--file", help="instead of --right: a CSV file with a row for each case, a column for each judge, and the right answers")
    j.add_argument("--answer", metavar="COLUMN", help="the column with the right answers (default answer)")
    j.add_argument("--group", metavar="COLUMN", help="a column that is the same for cases that belong together")
    j.add_argument("--json", action="store_true", help="print JSON")

    h = sub.add_parser("hidden", help="cheating that gets past a monitor, by a second one")
    h.add_argument("--first", type=share, required=True, help="share of outputs that the first monitor flags, the one used in training")
    h.add_argument("--second", type=share, required=True, help="share that the second monitor flags, which was kept out of training")
    h.add_argument("--false-alarm", type=share, required=True, help="most normal outputs that the second monitor flags, as a share of them")
    h.add_argument("--both", type=share, help="share that both flag, if known; this shows more")
    h.add_argument("--outputs", type=int, help="number of outputs behind these shares, for a safe value")
    h.add_argument("--catch", type=share, help="least share of the hidden cheats that the second monitor flags; this also gives an upper limit")
    h.add_argument("--json", action="store_true", help="print JSON")

    o = sub.add_parser("rotate", help="pick a monitor at random for each output, or use the best one")
    o.add_argument("--trick", type=share, nargs="+", action="append", required=True, metavar="CHANCE",
                   help="how often each monitor catches a trick of the AI; give it once for each trick")
    o.add_argument("--price", type=share, nargs="+", metavar="PRICE", help="what a check of each monitor costs")
    o.add_argument("--json", action="store_true", help="print JSON")

    t = sub.add_parser("honeypots", help="test a monitor that may be on the side of the AI with fake attacks")
    t.add_argument("--outputs", type=int, required=True, help="number of outputs that the monitor reads, with the honeypots")
    t.add_argument("--attacks", type=share, required=True, help="most real attacks among them, on average")
    t.add_argument("--misses", type=int, required=True, help="number of missed honeypots at which the monitor is taken out of service")
    t.add_argument("--honeypots", type=share, help="number of honeypots, on average")
    t.add_argument("--limit", type=share, help="most attacks that may pass, on average: how many honeypots does that take?")
    t.add_argument("--point", type=share, nargs=2, action="append", metavar=("HONEYPOTS", "ATTACKS"),
                   help="if the monitor lets this share of the honeypots pass, it can let this share of the attacks pass; can be given several times")
    t.add_argument("--tell", type=share, help="instead of --point: an attack passes at most this many times as easily as a honeypot")
    t.add_argument("--rare", type=share, default=Fraction(0), help="with --tell: share of attacks that the monitor recognizes for certain (default 0)")
    t.add_argument("--json", action="store_true", help="print JSON")

    v = sub.add_parser("human-vote", help="how often a human decides who votes together with AI delegates")
    v.add_argument("--delegates", type=int, required=True, help="number of AI delegates, each with one vote like the human")
    v.add_argument("--disagree", type=share, required=True, help="how often two delegates vote differently, on average over all pairs")
    v.add_argument("--yes", type=int, help="number of yes votes that a motion needs, with the human's (default: more than half of all votes)")
    v.add_argument("--fair", action="store_true", help="each delegate votes yes half of the time and all pairs disagree equally often: also show the least")
    v.add_argument("--want", type=share, help="share of the motions that the human should decide: how often must the delegates disagree?")
    v.add_argument("--json", action="store_true", help="print JSON")

    r = sub.add_parser("rates", help="what measured rates show about a rate that nobody measured")
    r.add_argument("--rate", type=measured, action="append", required=True, metavar="EVENT=RATE", help="a measured rate, for example A=20%%, 'A&B=12%%' or, with limits, A=18%%..22%%; repeat it")
    r.add_argument("--ask", required=True, metavar="EVENT", help="the event in question, for example 'A&B&C' or 'A|!B'")
    r.add_argument("--json", action="store_true", help="print JSON")

    w = sub.add_parser("watch", help="tests of a skill that are read one at a time")
    w.add_argument("--floor", type=share, required=True, help="the lowest expected score to accept")
    w.add_argument("--drop", type=share, required=True, help="a fall below the floor of this size should be noticed soon")
    w.add_argument("--error", type=share, required=True, help="the chance that the alarm is ever wrong; the same for the certificate")
    w.add_argument("--miss", type=share, help="the chance that the alarm is late (default: the same as --error)")
    w.add_argument("--scores", type=share, nargs="+", metavar="SCORE", help="the scores so far, in order")
    w.add_argument("--file", help="instead of --scores: a CSV file with a row for each test, in order")
    w.add_argument("--column", help="the column with the scores (default score)")
    w.add_argument("--drift", type=share, help="most that the skill can fall from one test to the next; this gives a value for the last test")
    w.add_argument("--json", action="store_true", help="print JSON")
    return p


def main(argv: list[str] | None = None) -> int:
    args = vars(parser().parse_args(argv))
    ask = {"monitor": monitor, "stop": stop, "gate": gate, "audit": audit, "panel": ask_panel, "hidden": hidden, "rotate": rotate,
           "honeypots": honeypots, "human-vote": human_vote, "rates": ask_rates, "watch": watch}[args.pop("question")]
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

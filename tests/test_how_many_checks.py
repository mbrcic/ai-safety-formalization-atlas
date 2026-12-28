"""The calculator's numbers against exact arithmetic, and its theorems against the library.

Lean proves the inequalities; the script turns them into whole numbers. These
tests look for the two ways that can go wrong: a number that does not follow
from the inequality it cites, and a citation of a theorem that is not there.
"""

from __future__ import annotations

import itertools
import json
import math
import subprocess
import sys
from collections.abc import Callable
from fractions import Fraction as F
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from how_many_checks import Refused, gate, main, monitor, share, smallest_power, stop, too_few  # noqa: E402

RARE = (F(1, 10000), F(1, 2), F(1, 100))  # the made-up monitor of the examples: bad, catch, false alarm
FIVE = F(1, 20)


def number(value: int | float | None) -> float:
    assert value is not None
    return value


def binomial(k: int, p: float) -> list[float]:
    return [math.comb(k, j) * p**j * (1 - p) ** (k - j) for j in range(k + 1)]


def shared(k: int, g: float, m: float) -> float:
    """The least that false alarms and misses add up to after ``k`` notes."""
    return sum(map(min, binomial(k, g), binomial(k, m)))


def test_worked_examples_of_the_library() -> None:
    """``Examples.Knowledge.AimedChecks``, ``KnownRates``, ``Goodhart.PressurePolicy`` and ``Worlds.Gate``.

    Lean uses round constants, so its bounds may be a little weaker, never stronger.
    """
    a = monitor(*RARE, error=FIVE, actions=10**6)
    assert a["enough"] == 603
    assert a["needed"] == 600 >= 598
    assert a["needed_known_rate"] == 450 >= 440
    half = monitor(*RARE, notice=F(1, 2), error=FIVE)
    assert half["enough"] == 1205 <= 1206
    assert half["needed"] == 1202 >= 1199
    hasty = monitor(*RARE, notice=F(1, 2), wrong_note=F(1, 100), error=FIVE, actions=5_500_000)
    assert number(hasty["enough"]) <= 50000
    assert number(hasty["needed_known_rate"]) >= 13000
    s = stop(F(1, 10), start=F(1, 1000), error=FIVE)
    assert (s["enough"], s["enough_independent"]) == (59, 31)
    assert stop(F(1, 10), notice=F(1, 2), start=F(1, 1000), error=FIVE)["enough_independent"] == 61 <= 62
    assert stop(F(1, 10), growth=F(8), error=FIVE)["enough"] == 239
    assert gate(F(1, 10), error=F(1, 50))["enough"] == 59
    assert gate(F(1, 10), notice=F(1, 2), error=FIVE)["enough"] == 117 <= 118


def test_every_theorem_named_is_in_the_library() -> None:
    index = json.loads((ROOT / "docs/status/declaration-index.json").read_text(encoding="utf-8"))
    known = {d["name"] for d in index["declarations"]}
    answers = [
        monitor(*RARE, wrong_note=g, actions=10**6, error=e, checks=c)
        for g in (F(0), F(1, 100)) for e, c in ((FIVE, None), (None, 100))
    ] + [f(F(1, 10), error=e, checks=c, **more) for e, c in ((FIVE, None), (None, 100))
         for f, more in ((stop, {"start": F(1, 100)}), (gate, {"good": F(1, 100)}))]
    named = {r.theorem for a in answers for r in a.results if r.theorem}
    assert len(named) == 9
    assert named <= known


@pytest.mark.parametrize("bad, catch, alarm, notice", list(itertools.product(
    (F(1, 3), F(1, 50)), (F(1), F(3, 5)), (F(0), F(1, 20)), (F(1), F(1, 2)))))
def test_monitor_without_wrong_notes(bad: F, catch: F, alarm: F, notice: F) -> None:
    a = monitor(bad, catch, alarm, notice, error=FIVE)
    right = bad * catch / (bad * catch + (1 - bad) * alarm)
    miss = 1 - right * notice  # for one check, at the best moment
    assert miss ** int(number(a["enough"])) <= FIVE
    needed = int(number(a["needed"]))
    assert needed <= number(a["enough"])
    if needed:
        assert miss ** (needed - 1) > FIVE


@pytest.mark.parametrize("bad, alarm, notice, wrong", list(itertools.product(
    (F(1, 3), F(1, 5)), (F(0), F(1, 10)), (F(1), F(7, 10)), (F(1, 100), F(1, 10)))))
def test_monitor_with_wrong_notes(bad: F, alarm: F, notice: F, wrong: F) -> None:
    a = monitor(bad, F(4, 5), alarm, notice, wrong, error=FIVE)
    right = number(a["flag_is_right"])
    g, m = float(wrong), float(wrong) + right * float(notice - wrong)
    assert shared(int(number(a["enough"])), g, m) <= 0.05
    needed = int(number(a["needed"]))
    if needed:
        assert shared(needed - 1, g, m) > 0.05
    k = 7
    b = monitor(bad, F(4, 5), alarm, notice, wrong, checks=k)
    assert shared(k, g, m) <= number(b["error_at_most"])
    if 0 < right * float(notice - wrong) < 1:
        assert number(b["error_at_least"]) <= shared(k, g, m)


def test_known_rate_bound_is_below_what_an_overseer_can_reach() -> None:
    """All of six actions are watched and all are checked: what is seen of each is one of four outcomes."""
    bad, catch, alarm, notice, wrong, n = 0.3, 0.8, 0.2, 0.9, 0.1, 6
    honest = [(1 - alarm) * (1 - wrong), (1 - alarm) * wrong, alarm * (1 - wrong), alarm * wrong]
    guilty = [0.0] * 4
    for b, q in ((True, bad), (False, 1 - bad)):
        f, r = (catch, notice) if b else (alarm, wrong)
        for i, p in enumerate([(1 - f) * (1 - r), (1 - f) * r, f * (1 - r), f * r]):
            guilty[i] += q * p
    best = sum(min(math.prod(honest[i] for i in w), math.prod(guilty[i] for i in w)) for w in itertools.product(range(4), repeat=n))
    a = monitor(F(3, 10), F(8, 10), F(2, 10), F(9, 10), F(1, 10), checks=n, actions=n)
    assert 0 < number(a["error_at_least_known_rate"]) <= best


def test_too_few_actions_is_said() -> None:
    """A plan that needs more flags than there will be must not look like a plan."""
    a = monitor(*RARE, notice=F(1, 2), wrong_note=F(1, 100), error=FIVE, actions=10**6)
    assert a["too_few_flags"] == 1
    assert any(r.says.startswith("TOO FEW ACTIONS") for r in a.results)
    b = monitor(*RARE, error=FIVE, actions=400)
    assert b["needed_known_rate"] is None
    assert any(r.says.startswith("No plan") for r in b.results)


@pytest.mark.parametrize("k, n, p", [(3, 40, F(1, 5)), (10, 60, F(1, 4)), (1, 20, F(1, 10)), (5, 20, F(1, 5)), (5, 5, F(1))])
def test_chance_of_too_few_flags(k: int, n: int, p: F) -> None:
    assert sum(binomial(n, float(p))[:k]) <= too_few(k, n, p) <= 1


@pytest.mark.parametrize("limit, growth, notice", list(itertools.product((F(1, 10), F(1, 3)), (F(3, 2), F(2)), (F(1), F(1, 2)))))
def test_stop_on_paths(limit: F, growth: F, notice: F) -> None:
    a = stop(limit, growth, notice, start=F(1, 1000), error=FIVE)
    c = int(number(a["enough"]))
    # The worst path sits just at the last level that may still lead above the limit.
    assert (1 - notice * limit / growth) ** c <= FIVE < (1 - notice * limit / growth) ** (c - 1)
    together = int(number(a["enough_independent"]))
    for first in (0.001, 0.0008, 0.0005):
        h, passed = first, 1.0
        while h <= limit:
            passed *= (1 - float(notice) * h) ** together
            h *= float(growth)
        assert passed <= 0.05


@pytest.mark.parametrize("limit, notice", list(itertools.product((F(1, 10), F(1, 2), F(1)), (F(1), F(1, 2)))))
def test_gate_against_an_agent_that_only_proposes_bad_changes(limit: F, notice: F) -> None:
    c = int(number(gate(limit, notice, error=FIVE)["enough"]))
    q = float(1 - limit * notice)
    never = math.prod(1 - q ** (c + k) for k in range(2000))
    assert 1 - never <= 0.05
    assert number(gate(limit, notice, checks=c)["error_at_most"]) <= 0.0501


def test_exact_at_whole_numbers() -> None:
    assert smallest_power(F(1, 2), F(1, 16)) == 4
    assert smallest_power(F(1, 2), F(1, 16) - F(1, 10**40)) == 5
    assert smallest_power(F(0), F(1, 16)) == 1


@pytest.mark.parametrize("ask", [
    lambda: monitor(*RARE), lambda: monitor(*RARE, error=FIVE, checks=3), lambda: monitor(F(0), F(1), F(0), error=FIVE),
    lambda: monitor(*RARE, notice=F(1, 100), wrong_note=F(1, 100), error=FIVE), lambda: stop(F(1, 10), start=F(1, 5), error=FIVE),
    lambda: stop(F(1, 10), growth=F(1), error=FIVE), lambda: gate(F(0), error=FIVE), lambda: gate(F(1, 10), good=F(1, 5), error=FIVE),
    lambda: gate(F(1, 10), error=F(1)), lambda: gate(F(1, 10), checks=0)])
def test_refuses_what_no_theorem_covers(ask: Callable[[], object]) -> None:
    with pytest.raises(Refused):
        ask()


def test_no_lower_bound_for_a_monitor_that_points_the_wrong_way() -> None:
    a = monitor(F(1, 100), F(1, 10), F(1, 2), error=FIVE, actions=1000)
    assert not {"needed", "needed_known_rate"} & {r.name for r in a.results}


def test_command_line(capsys: pytest.CaptureFixture[str]) -> None:
    assert [share(t) for t in ("1%", "0.01", "1/100")] == [F(1, 100)] * 3
    assert main(["gate", "--limit", "10%", "--error", "2%", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["results"][0]["value"] == 59
    assert main(["gate", "--limit", "10%"]) == 2
    run = subprocess.run([sys.executable, str(ROOT / "scripts/how_many_checks.py"), "stop", "--limit", "0.1", "--error", "0.05"],
                         capture_output=True, text=True, encoding="utf-8", check=True)
    assert "59 checks" in run.stdout and "overshoot_le_of_checked_start" in run.stdout

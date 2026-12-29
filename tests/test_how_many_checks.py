"""The calculator's numbers against exact arithmetic, and its theorems against the library.

Lean proves the inequalities; the script turns them into whole numbers. These
tests look for the two ways that can go wrong: a number that does not follow
from the inequality it cites, and a citation of a theorem that is not there.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import subprocess
import sys
from collections.abc import Callable
from fractions import Fraction as F
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from how_many_checks import (  # noqa: E402
    Answer,
    Rate,
    Refused,
    Verdicts,
    ask_rates,
    audit,
    best_mixture,
    best_judge,
    concave_curve,
    difference,
    fit_weights,
    gate,
    held_out,
    hidden,
    honeypots,
    human_vote,
    main,
    monitor,
    on_curve,
    panel,
    panel_best_of,
    read_verdicts,
    rotate,
    share,
    smallest_power,
    stop,
    too_few,
    verdicts,
    verdicts_best_of,
    watch,
    wrong_audit,
)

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
    """``Examples.Knowledge.AimedChecks``, ``KnownRates``, ``Goodhart.PressurePolicy``, ``Worlds.Gate`` and ``Knowledge.AuditFactor``.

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
    # Examples.Knowledge.AuditFactor: looks_for_three, two_answers_or_more_looks
    assert audit(3, F(1, 100), better_view=2, error=FIVE)["enough"] == 258
    assert audit(3, F(1, 100), better_view=2, looks=100)["view_is_worth"] == 29
    # Examples.Knowledge.AuditMistakes: three_votes_number, two_votes, floor_at_eighty; and the table of the guide
    assert audit(2, F(1), right=F(4, 5), looks=3)["error_at_most"] == 0.104
    assert audit(2, F(1), right=F(4, 5), looks=2)["error_at_most"] == 0.2
    looks = [audit(2, F(1, 100), right=r, error=FIVE)["enough"] for r in (F(1), F(19, 20), F(4, 5))]
    assert looks == [230, 289, 706] and 706 >= 383
    # Examples.Knowledge.HardCases: three_judgments, floor_of_the_triangle; and the example of the guide
    third = audit(2, F(1), right=F(2, 3), correlation=F(1, 4), looks=3)
    assert (third["never_below"], third["error_at_most"], third["error_at_least"]) == (0.25, 0.3, 0.3)
    again = audit(2, F(1), right=F(832, 1000), correlation=F(71, 100), looks=100)
    assert (again["never_below"], again["error_at_most"]) == (0.159, 0.161)
    assert audit(2, F(1), right=F(832, 1000), error=FIVE)["enough"] == 5
    assert [audit(2, F(1, 100), same_mistake=b, error=FIVE)["enough"] for b in (F(3, 100), FIVE)] == [315, None]


def test_every_theorem_named_is_in_the_library() -> None:
    index = json.loads((ROOT / "docs/status/declaration-index.json").read_text(encoding="utf-8"))
    known = {d["name"] for d in index["declarations"]}
    answers = [
        monitor(*RARE, wrong_note=g, actions=10**6, error=e, checks=c)
        for g in (F(0), F(1, 100)) for e, c in ((FIVE, None), (None, 100))
    ] + [f(F(1, 10), error=e, checks=c, **more) for e, c in ((FIVE, None), (None, 100))
         for f, more in ((stop, {"start": F(1, 100)}), (gate, {"good": F(1, 100)}))
    ] + [audit(3, F(1, 100), better_view=2, error=FIVE), audit(3, F(1, 100), looks=100),
         audit(2, F(1, 100), right=F(4, 5), error=FIVE), audit(2, F(1, 100), same_mistake=F(1, 100), looks=100),
         audit(2, F(1, 100), right=F(4, 5), correlation=F(1, 5), error=F(1, 10)), panel([F(9, 10), F(3, 5), F(3, 5)]),
         panel([F(7, 10), F(13, 20), F(13, 20)]), hidden(F(1, 50), F(3, 25), F(3, 100), outputs=1000),
         hidden(F(1, 50), F(3, 25), F(3, 100), both=F(1, 200), catch=F(3, 5), outputs=1000),
         honeypots(5000, F(5), 5, F(100), tell=F(10)), human_vote(8, F(1, 50), fair=True), human_vote(3, F(1, 10)),
         watch(F(7, 10), F(1, 5), FIVE, scores=[F(1)] * 40, drift=F(1, 200))]
    named = {r.theorem for a in answers for r in a.results if r.theorem}
    assert len(named) == 34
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


@pytest.mark.parametrize("m, rate, n", list(itertools.product((1, 2, 5), (F(1, 3), F(1, 10), F(1)), (1, 4))))
def test_audit_against_all_records(m: int, rate: F, n: int) -> None:
    """All ``m`` answers fit the view and are equally likely: the best guess from each record, which is a bound on the worst case.

    Naming one of them at random if nothing was checked reaches it in every situation.
    """
    left = F(0)
    for checked in itertools.product((True, False), repeat=n):
        chance = math.prod((rate if c else 1 - rate for c in checked), start=F(1))
        left += chance * (0 if any(checked) else 1 - F(1, m))
    a = audit(m, rate, looks=n)
    most = F(str(a["error_at_most"]))  # as printed: 0.72 as a float is just below 18/25
    assert most >= left
    if left:
        assert F(str(a["error_at_least"])) <= left
        assert most <= F(101, 100) * left
        assert audit(m, rate, error=left)["enough"] == n
        assert audit(m, rate, error=left - F(1, 10**9))["enough"] == n + 1
    else:
        assert most == 0


@pytest.mark.parametrize("m, k, rate", [(3, 2, F(1, 100)), (100, 2, F(1, 20)), (4, 3, F(1, 2))])
def test_what_a_better_view_is_worth(m: int, k: int, rate: F) -> None:
    more = int(number(audit(m, rate, better_view=k, looks=1)["view_is_worth"]))
    worse, better = 1 - F(1, m), 1 - F(1, k)
    assert worse * (1 - rate) ** more <= better < worse * (1 - rate) ** (more - 1)
    assert audit(m, rate, better_view=1, looks=1)["view_is_worth"] is None


def best_guess(rate: F, n: int, right: F = F(1), same_mistake: F = F(0)) -> F:
    """The error of the best rule if yes and no are equally likely, from all records of checks that show yes, no or nothing."""
    total = F(0)
    for record in itertools.product((None, True, False), repeat=n):
        chance = []
        for truth in (True, False):
            if same_mistake:
                kinds = [(same_mistake, F(0)), (1 - same_mistake, F(1))]
            else:
                kinds = [(F(1), right)]
            chance.append(sum(
                (share_ * math.prod((1 - rate if seen is None else rate * (a if seen == truth else 1 - a) for seen in record), start=F(1))
                 for share_, a in kinds), start=F(0)))
        total += min(chance) / 2
    return total


@pytest.mark.parametrize("rate", [F(1, 10), F(1, 2), F(1)])
@pytest.mark.parametrize("right, same", [(F(4, 5), F(0)), (F(51, 100), F(0)), (F(1), F(1, 20)), (F(1), F(2, 5))])
@pytest.mark.parametrize("n", [1, 2, 3, 6])
def test_wrong_audits_against_every_rule(rate: F, right: F, same: F, n: int) -> None:
    """No rule beats the best guess on average, so none does in the worst situation; the answers of the calculator equal it."""
    left = best_guess(rate, n, right, same)
    a = audit(2, rate, right=right, same_mistake=same, looks=n)
    assert left <= F(str(a["error_at_most"])) <= F(101, 100) * left
    assert F(99, 100) * left <= F(str(a["error_at_least"])) <= left
    enough = audit(2, rate, right=right, same_mistake=same, error=left + F(1, 10**9))["enough"]
    assert enough is not None and enough <= n
    assert best_guess(rate, int(enough), right, same) <= left + F(1, 10**9)
    assert enough == 1 or best_guess(rate, int(enough) - 1, right, same) > left + F(1, 10**9)


def moment(a: F, b: F, i: int, j: int) -> F:
    """The chance of ``i`` given right and ``j`` given wrong checks of one case, by drawing them one after another."""
    chance = F(1)
    for k in range(i):
        chance *= (a + k) / (a + b + k)
    for k in range(j):
        chance *= (b + k) / (a + b + i + k)
    return chance


@pytest.mark.parametrize("right, correlation", [(F(2, 3), F(1, 4)), (F(4, 5), F(1, 5)), (F(51, 100), F(9, 10)), (F(9, 10), F(1, 100))])
@pytest.mark.parametrize("rate, n", [(F(1), 1), (F(1), 4), (F(1), 7), (F(1, 3), 5)])
def test_hard_cases_against_every_rule(right: F, correlation: F, rate: F, n: int) -> None:
    """The best guess from each number of checks for yes and for no, if both answers are equally likely."""
    total = 1 / correlation - 1
    a, b = right * total, (1 - right) * total
    left = F(0)
    for i in range(n + 1):
        for j in range(n + 1 - i):
            ways = math.comb(n, i) * math.comb(n - i, j) * rate ** (i + j) * (1 - rate) ** (n - i - j)
            left += ways * min(moment(a, b, i, j), moment(a, b, j, i)) / 2
    r = audit(2, rate, right=right, correlation=correlation, looks=n)
    assert left <= F(str(r["error_at_most"])) <= F(101, 100) * left
    assert F(99, 100) * left <= F(str(r["error_at_least"])) <= left
    enough = number(audit(2, rate, right=right, correlation=correlation, error=left + F(1, 10**9))["enough"])
    assert enough <= n


def test_hard_cases_set_the_limit() -> None:
    """``a = 3``, ``b = 1``: the chance of a value below one half is ``1/8``. And many checks come close to the limit, from above."""
    r = audit(2, F(1), right=F(3, 4), correlation=F(1, 5), looks=5000)
    assert r["never_below"] == 0.125
    assert 0.125 < number(r["error_at_most"]) < 0.127
    assert audit(2, F(1), right=F(3, 4), correlation=F(1, 5), error=F(1, 8))["enough"] is None


# One judge, correlation, judges, majority: Table 1 of Hossain, Yousefi and Lim, "Agreement overstates evidence", arXiv:2609.22512v1,
# without the panels of even size, where ties count as wrong.
PANELS = [(0.66, 0.20, 5, 0.705), (0.87, 0.42, 3, 0.882), (0.92, 0.56, 3, 0.933), (0.78, 0.19, 11, 0.915),
          (0.65, 0.29, 5, 0.690), (0.65, 0.32, 3, 0.653), (0.71, 0.60, 3, 0.680), (0.67, 0.25, 11, 0.713)]


def test_published_panels_of_language_models() -> None:
    """The numbers in the guide: this model is off by 1.8 points on average, and independent mistakes by 8.6."""
    def off(measured: float, right: float, n: int, correlation: float) -> float:
        a = audit(2, F(1), right=F(str(right)), correlation=F(str(correlation)), looks=n)
        return 1 - (number(a["error_at_most"]) + number(a["error_at_least"])) / 2 - measured
    model = [off(m, p, n, c) for p, c, n, m in PANELS]
    independent = [off(m, p, n, 0) for p, _, n, m in PANELS]
    assert max(map(abs, model)) < 0.04 and min(independent) > 0.04
    assert 100 * sum(map(abs, model)) / 8 == pytest.approx(1.8, abs=0.05)
    assert 100 * sum(independent) / 8 == pytest.approx(8.6, abs=0.05)


@pytest.mark.parametrize("right", [[F(9, 10), F(3, 5), F(3, 5)], [F(7, 10), F(13, 20), F(13, 20)], [F(4, 5), F(2, 3)], [F(3, 5)] * 4,
                                   [F(9, 10), F(4, 5), F(3, 4), F(2, 3), F(1, 2)]])
def test_panel_against_every_rule(right: list[F]) -> None:
    """Each pattern of verdicts by hand: the best guess for it, the majority, and the judge in front."""
    least = votes = F(0)
    for r in itertools.product((True, False), repeat=len(right)):
        yes = math.prod((p if x else 1 - p for p, x in zip(right, r)), start=F(1))
        no = math.prod((1 - p if x else p for p, x in zip(right, r)), start=F(1))
        least += min(yes, no) / 2
        votes += yes * (F(1, 2) if 2 * sum(r) == len(r) else 2 * sum(r) < len(r))
    a = panel(right)
    for name, exact in (("best_rule_wrong", least), ("majority_wrong", votes), ("best_judge_wrong", 1 - max(right))):
        assert exact <= F(str(a[name])) <= F(101, 100) * exact
    assert a["trust_best_judge"] == (least == 1 - max(right))


def test_panels_of_the_examples_and_the_guide() -> None:
    """``Examples.Knowledge.UnequalJudges``: trust_the_best, ask_all_three."""
    a, b = panel([F(9, 10), F(3, 5), F(3, 5)]), panel([F(7, 10), F(13, 20), F(13, 20)])
    assert (a["trust_best_judge"], a["best_judge_wrong"], a["majority_wrong"]) == (1, 0.1, 0.208)
    assert (b["trust_best_judge"], b["best_judge_wrong"], b["majority_wrong"]) == (0, 0.3, 0.259)


# JudgeBench, verdicts of the judges at commit e2c52c28, average of both orders of the two answers; no verdict counts as half right.
# How often each judge is right, correlation of their mistakes, how often the majority is right. The first is one model of each kind.
JUDGEBENCH = [([0.823, 0.735, 0.679, 0.676, 0.623], 0.254, 0.763), ([0.759, 0.735, 0.679, 0.676, 0.648], 0.302, 0.749),
              ([0.735, 0.679, 0.676], 0.335, 0.722)]


def test_verdicts_of_language_models() -> None:
    advice = []
    for right, correlation, majority in JUDGEBENCH:
        rates = [F(str(p)) for p in right]
        a = panel(rates, F(str(correlation)))
        assert number(a["majority_wrong"]) == pytest.approx(1 - majority, abs=0.01)
        assert 1 - number(panel(rates)["majority_wrong"]) > majority + 0.04  # independent mistakes promise too much
        advice.append(a["trust_best_judge"])
    assert advice == [1, None, None]


# Nine models on RAGTruth, from https://github.com/itsjustmarsel/llm-jury at commit 0d62ed60: all, the first six, the last three.
RAGTRUTH = [([0.790, 0.682, 0.807, 0.825, 0.746, 0.764, 0.796, 0.795, 0.841], 0.341, 0.854, None),
            ([0.790, 0.682, 0.807, 0.825, 0.746, 0.764], 0.424, 0.812, 1), ([0.796, 0.795, 0.841], 0.552, 0.830, None)]


def test_verdicts_of_newer_language_models() -> None:
    """The model was fixed before it met these numbers. It is within two points of the majority, and independence is not."""
    for right, correlation, majority, advice in RAGTRUTH:
        a = panel([F(str(p)) for p in right], F(str(correlation)))
        assert number(a["majority_wrong"]) == pytest.approx(1 - majority, abs=0.02)
        assert a["trust_best_judge"] == advice
        assert 1 - number(panel([F(str(p)) for p in right])["majority_wrong"]) > majority + 0.07


def table(path: Path, rates: list[float], cases: int, seed: int = 1, each: int = 1, separator: str = ",") -> Path:
    """Independent judges with these rates, on ``cases`` cases, each written ``each`` times."""
    dice = random.Random(seed)
    lines = [separator.join(["case", *(f"judge {j}" for j in range(len(rates))), "answer"])]
    for i in range(cases):
        truth = dice.random() < 0.5
        said = [("yes" if truth == (dice.random() < p) else "no") for p in rates]
        lines += [separator.join([str(i), *said, "yes" if truth else "no"])] * each
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return path


def test_file_of_verdicts(tmp_path: Path) -> None:
    """With many cases the comparison finds what the theorems say about these judges, and weights near the logarithms of the odds."""
    rates = [0.9, 0.6, 0.6]
    path = str(table(tmp_path / "a.csv", rates, 4000))
    a, exact = verdicts(path, group="case"), panel([F(str(p)) for p in rates])
    assert a["cases"] == 4000
    assert number(a["best_judge_right"]) == pytest.approx(1 - number(exact["best_judge_wrong"]), abs=0.02)
    assert number(a["majority_right"]) == pytest.approx(1 - number(exact["majority_wrong"]), abs=0.02)
    assert abs(number(a["correlation"])) < 0.05
    assert "The best judge did better than the majority" in next(r.says for r in a.results if r.name == "majority_minus_best")
    d = read_verdicts(path, "answer", "case")
    assert best_judge(d.votes, d.truth) == 0
    # The weights of independent_opposite_le_iff.
    assert fit_weights(d.votes, d.truth) == pytest.approx([*(math.log(p / (1 - p)) for p in rates), 0], abs=0.12)


def test_held_out_cases_are_not_used(tmp_path: Path) -> None:
    """Judges who throw coins: the best of twelve looks good on all cases, and on cases that did not choose it, it is right half of the time."""
    seen, fresh = 0.0, [0.0, 0.0, 0.0]
    for seed in range(10):
        d = read_verdicts(str(table(tmp_path / "a.csv", [0.5] * 12, 100, seed)), "answer", "case")
        j = best_judge(d.votes, d.truth)
        seen += sum((v[j] > 0) == (t > 0) for v, t in zip(d.votes, d.truth)) / 1000
        fresh = [x + sum(row[k] for row in held_out(d)) / 1000 for k, x in enumerate(fresh)]
    assert seen > 0.56
    assert fresh == pytest.approx([0.5] * 3, abs=0.047)  # three standard errors


def test_repeated_cases_do_not_narrow_the_range(tmp_path: Path) -> None:
    once = read_verdicts(str(table(tmp_path / "a.csv", [0.8, 0.7], 200)), "answer", "case")
    thrice = read_verdicts(str(table(tmp_path / "b.csv", [0.8, 0.7], 200, each=3)), "answer", "case")
    def width(d: Verdicts) -> float:
        return difference(d, [float(v[0] == t) for v, t in zip(d.votes, d.truth)], [float(v[1] == t) for v, t in zip(d.votes, d.truth)])[1]
    assert width(once) == pytest.approx(width(thrice)) and width(once) > 0


def test_reads_what_spreadsheets_write(tmp_path: Path) -> None:
    plain = verdicts(str(table(tmp_path / "a.csv", [0.8, 0.7, 0.6], 60)), group="case")
    path = table(tmp_path / "b.csv", [0.8, 0.7, 0.6], 60, separator=";")
    text = path.read_text(encoding="utf-8").replace("yes", " YES ").replace("\n", "\r\n")
    path.write_bytes(("\ufeff" + text + ";;;;\r\n").encode())
    assert verdicts(str(path), group="case") == plain
    odd = text.replace("judge 0", "\u010dovjek", 1).replace("\r\n", "\n") + "x;tie;;no;yes\ny;no;no;no;\n"
    path.write_text(odd, encoding="utf-8", newline="\n")
    a = verdicts(str(path), group="case")
    assert (a["cases"], a["unlabelled"], a["odd_entries"]) == (61, 1, 1)
    assert all(r.says.isascii() and r.name.isascii() for r in a.results)


@pytest.mark.parametrize("change", [
    lambda t: "", lambda t: t.replace("answer", "truth"), lambda t: t.replace("judge 1", "judge 0"), lambda t: t.replace("yes", "maybe", 1),
    lambda t: t + "1,yes\n", lambda t: "\n".join(t.split("\n")[:15]), lambda t: t.replace("yes", "no"),
    lambda t: t.replace("case", "judge 9")])
def test_refuses_files_it_cannot_read(tmp_path: Path, change: Callable[[str], str]) -> None:
    path = table(tmp_path / "a.csv", [0.8, 0.7], 40)
    text = change(path.read_text(encoding="utf-8"))
    # An unknown word is refused as a right answer only: as a verdict it counts as none.
    path.write_text(text.replace("maybe", "yes").replace("yes\n", "maybe\n", 1) if "maybe" in text else text, encoding="utf-8", newline="\n")
    with pytest.raises(Refused):
        verdicts(str(path), group="case")


def test_panel_best_of_reversal_and_correlation() -> None:
    """Static accuracy says trust the best of 90/60/60; Best-of-20 flips to unanimous veto, while beta correlation slows unanimity."""
    a = panel_best_of([F(9, 10), F(3, 5), F(3, 5)], F(0), 20, F(1, 2))
    assert number(a["unanimous_bon"]) > number(a["best_judge_bon"]) > number(a["majority_bon"])
    b = panel_best_of([F(832, 1000)] * 10, F(71, 100), 50, F(1, 2))
    assert number(b["unanimous_odds_ratio"]) > 100_000


def test_best_of_from_a_file_with_a_shared_blind_spot(tmp_path: Path) -> None:
    """If all judges accept the same wrong answers, a yes from all of them, and most votes, are worse than the best judge."""
    lines = ["case,j1,j2,j3,answer"]
    idx = 0
    for _ in range(20):
        lines.append(f"{idx},yes,yes,yes,no")
        idx += 1
    for _ in range(80):
        lines.append(f"{idx},yes,yes,no,yes")
        idx += 1
    for _ in range(15):
        lines.append(f"{idx},yes,yes,yes,yes")
        idx += 1
    for _ in range(85):
        lines.append(f"{idx},no,no,no,no")
        idx += 1
    path = tmp_path / "blindspot.csv"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    a = verdicts_best_of(str(path), 20, group="case")
    assert number(a["best_judge_bon"]) > number(a["unanimous_bon"])
    assert number(a["best_judge_bon"]) > number(a["vote_count_bon"])
    assert number(a["weights_bon"]) > number(a["best_judge_bon"])


def test_best_of_file_ranges(tmp_path: Path) -> None:
    path = str(table(tmp_path / "a.csv", [0.85, 0.8, 0.8, 0.75, 0.75], 400))
    a = verdicts_best_of(path, 20, group="case")
    says = {f.name: f.says for f in a.results}
    for k in ("majority", "unanimous", "vote_count", "weights"):
        assert number(a[f"{k}_minus_best"]) == pytest.approx(number(a[f"{k}_bon"]) - number(a["best_judge_bon"]))
        assert "95% range" in says[f"{k}_minus_best"]
    assert "better" in says["vote_count_minus_best"]
    assert verdicts_best_of(path, 20, group="case")["weights_minus_best"] == a["weights_minus_best"]


def test_best_answer_to_each_question(tmp_path: Path) -> None:
    """One judge who is always right, and one who says yes to everything: the pick is perfect wherever a right answer exists."""
    lines = ["question,good,yes_man,answer"]
    for q in range(40):
        rights = [False] * 3 if q < 10 else [True, False, False]
        lines += [f"{q},{'yes' if r else 'no'},yes,{'yes' if r else 'no'}" for r in rights]
    path = tmp_path / "q.csv"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    a = verdicts_best_of(str(path), None, group="question")
    assert number(a["best_judge_bon"]) == number(a["best_possible"]) == pytest.approx(0.75)
    assert number(a["base_rate"]) == pytest.approx(0.25)
    assert number(a["unanimous_bon"]) == pytest.approx(0.75)
    with pytest.raises(ValueError, match="--group"):
        verdicts_best_of(str(path), None)


@pytest.mark.parametrize("arguments", [["--best-of", "2.5"], ["--best-of", "1"], ["--best-of", "all"]])
def test_refuses_a_strange_best_of(arguments: list[str], capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["panel", "--right", "80%", "70%", *arguments]) == 2
    assert "--best-of" in capsys.readouterr().err


@pytest.mark.parametrize(("wanted", "other", "fine"), [("pass", "fail", True), ("y", "n", True), ("good", "bad", True), ("blue", "red", False)])
def test_best_of_aims_at_the_wanted_answer(wanted: str, other: str, fine: bool, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    text = Path(table(tmp_path / "a.csv", [0.85, 0.7, 0.7], 100)).read_text(encoding="utf-8").replace("yes", wanted).replace("no", other)
    path = tmp_path / "b.csv"
    path.write_text(text, encoding="utf-8", newline="\n")
    assert main(["panel", "--file", str(path), "--group", "case", "--best-of", "5"]) == (0 if fine else 2)
    out = capsys.readouterr()
    assert f"is {wanted} in" in out.out if fine else "--best-of" in out.err


def test_ends_of_the_range(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["panel", "--right", "90%", "60%", "--best-of", "20", "--base", "0"]) == 2
    assert wrong_audit(F(1), F(1), F(1, 20), F(0), F(1, 20), None)["enough"] == 1
    with pytest.raises(SystemExit):
        main(["monitor", "--bad", "1e-49", "--catch", "50%", "--false-alarm", "1%", "--error", "5%"])
    assert "too close to 0" in capsys.readouterr().err


def test_file_on_the_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = str(table(tmp_path / "a.csv", [0.8, 0.7, 0.6], 100))
    assert main(["panel", "--file", path, "--group", "case"]) == 0
    out = capsys.readouterr().out
    assert "100 cases with a right answer, and 3 judges" in out and out.isascii()
    assert main(["panel", "--file", path, "--group", "case", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["results"][0]["value"] == 100
    for wrong in (["panel"], ["panel", "--file", path, "--right", "0.8", "0.7"], ["panel", "--file", path, "--correlation", "0.1"],
                  ["panel", "--right", "0.8", "0.7", "--group", "case"], ["panel", "--file", str(tmp_path / "none.csv")]):
        assert main(wrong) == 2


def test_exact_at_whole_numbers() -> None:
    assert smallest_power(F(1, 2), F(1, 16)) == 4
    assert smallest_power(F(1, 2), F(1, 16) - F(1, 10**40)) == 5
    assert smallest_power(F(0), F(1, 16)) == 1


@pytest.mark.parametrize("ask", [
    lambda: monitor(*RARE), lambda: monitor(*RARE, error=FIVE, checks=3), lambda: monitor(F(0), F(1), F(0), error=FIVE),
    lambda: monitor(*RARE, notice=F(1, 100), wrong_note=F(1, 100), error=FIVE), lambda: stop(F(1, 10), start=F(1, 5), error=FIVE),
    lambda: stop(F(1, 10), growth=F(1), error=FIVE), lambda: gate(F(0), error=FIVE), lambda: gate(F(1, 10), good=F(1, 5), error=FIVE),
    lambda: gate(F(1, 10), error=F(1)), lambda: gate(F(1, 10), checks=0),
    lambda: audit(0, F(1, 2), looks=1), lambda: audit(2, F(0), looks=1), lambda: audit(2, F(1, 2)), lambda: audit(2, F(1, 2), looks=0),
    lambda: audit(2, F(1, 2), better_view=2, looks=1), lambda: audit(3, F(1), better_view=2, looks=1),
    lambda: audit(3, F(1, 2), right=F(4, 5), looks=1), lambda: audit(2, F(1, 2), right=F(1, 2), looks=1),
    lambda: audit(2, F(1, 2), same_mistake=F(1, 2), looks=1), lambda: audit(2, F(1, 2), right=F(4, 5), same_mistake=F(1, 9), looks=1),
    lambda: audit(2, F(1, 2), correlation=F(1, 2), looks=1), lambda: audit(2, F(1, 2), right=F(4, 5), correlation=F(1), looks=1),
    lambda: audit(2, F(1), right=F(3, 4), correlation=F(1, 5), error=F(1, 8) + F(1, 10**9)),
    lambda: panel([F(4, 5)]), lambda: panel([F(4, 5)] * 16), lambda: panel([F(1), F(4, 5)]), lambda: panel([F(2, 5), F(4, 5)]),
    lambda: panel([F(4, 5)] * 3, F(1)), lambda: panel([F(1, 2)] * 3, F(1, 5)),
    lambda: hidden(F(-1, 9), F(1, 2), F(0)), lambda: hidden(F(1, 9), F(3, 2), F(0)), lambda: hidden(F(1, 9), F(1, 2), F(1)),
    lambda: hidden(F(1, 9), F(1, 2), F(0), both=F(1, 5)), lambda: hidden(F(3, 4), F(3, 4), F(0), both=F(1, 4)),
    lambda: hidden(F(1, 9), F(1, 2), F(0), outputs=0), lambda: hidden(F(1, 9), F(1, 2), F(0), catch=F(0)),
    lambda: hidden(F(1, 9), F(1, 2), F(0), catch=F(3, 2)),
    lambda: audit(2, F(1, 2), better_view=1, right=F(4, 5), looks=1), lambda: audit(2, F(1, 2), right=F(5001, 10000), error=F(1, 10**6))])
def test_refuses_what_no_theorem_covers(ask: Callable[[], object]) -> None:
    with pytest.raises(Refused):
        ask()


def test_hidden_cheating_against_random_worlds() -> None:
    """Eight kinds of outputs: cheat or not, flagged by the first or not, by the second or not."""
    rng = random.Random(5)
    for _ in range(400):
        raw = [rng.randrange(1, 40) * rng.choice((0, 1, 1, 5)) for _ in range(8)]
        w = {k: F(x, sum(raw) or 1) for k, x in zip(itertools.product((0, 1), repeat=3), raw, strict=True)}
        first, second, both = (sum((x for k, x in w.items() if test(k)), F(0)) for test in (lambda k: k[1], lambda k: k[2], lambda k: k[1] and k[2]))
        normal, past = sum((x for k, x in w.items() if not k[0]), F(0)), w[1, 0, 0] + w[1, 0, 1]
        f = (w[0, 0, 1] + w[0, 1, 1]) / normal if normal else F(0)
        if not sum(raw) or f == 1:
            continue
        a, b = hidden(first, second, f), hidden(first, second, f, both=both)
        if past and w[1, 0, 1]:  # the catch rate as it is: the upper limits hold, and an alarm is right and not silent
            c, alone = w[1, 0, 1] / past, second - both
            for limited in (hidden(first, second, f, catch=c), hidden(first, second, f, both=both, catch=c)):
                assert number(limited["most"]) >= float(past) - 1e-12
                if f < c and past > F(limited["alarm_misses"] or 0):
                    assert alone > f
        assert number(a["least"]) <= number(b["least"]) <= float(past) + 1e-12 <= number(b["most"]) + 2e-12


def test_hidden_cheating_is_the_least() -> None:
    """With all false alarms on what only the second flags, exactly this much is hidden."""
    for first, second, f, both in itertools.product((F(1, 50), F(1, 5)), (F(3, 25), F(2, 5)), (F(0), F(3, 100), F(3, 10)), (F(0), F(1, 50))):
        past = max(F(0), (second - f) / (1 - f) - both)
        false = second - both - past
        assert false >= 0 and false <= f * (1 - past - both)
        assert number(hidden(first, second, f, both=both)["least"]) == pytest.approx(float(past), rel=0.011)


def test_hidden_cheating_of_the_examples_and_the_guide() -> None:
    a = hidden(F(1, 50), F(3, 25), F(3, 100), outputs=1000)
    assert (a["least"], a["explained_by"], a["most"]) == (0.0727, 0.103, 0.98) and 0 <= number(a["least_sampled"]) < 0.0727
    assert hidden(F(1, 50), F(3, 25), F(3, 100), both=F(1, 200))["least"] == 0.0877
    assert hidden(F(1, 50), F(3, 25), F(11, 100))["least"] == 0
    assert number(hidden(F(1, 50), F(3, 25), F(3, 100), outputs=10**7)["least_sampled"]) == pytest.approx(0.0727, abs=0.001)


def test_upper_limit_and_alarm_of_the_examples() -> None:
    a = hidden(F(1, 50), F(3, 25), F(3, 100), both=F(1, 200), catch=F(3, 5), outputs=1000)
    assert (a["most"], a["alarm_misses"]) == (0.192, 0.05) and 0.192 < number(a["most_sampled"]) < 0.26
    assert hidden(F(0), F(3, 100), F(3, 100), both=F(0), catch=F(3, 5))["most"] == 0.05
    assert hidden(F(0), F(0), F(0), catch=F(1, 2))["most"] == 0
    assert hidden(F(1, 5), F(9, 10), F(0), catch=F(1, 2))["most"] == 0.8  # the second flags too much for a limit


def test_hidden_cheating_from_a_sample_is_rarely_too_high() -> None:
    rng = random.Random(8)
    first, second, f, n = 0.05, 0.40, F(1, 10), 300
    past = (second - 0.1) / 0.9 - first  # the least favourable world: cheats are flagged by the second, and the first flags only cheats
    kinds = [past, first, 0.1 * (1 - past - first)]
    high = [0, 0]
    for _ in range(2000):
        got = rng.choices(range(4), [*kinds, 1 - sum(kinds)], k=n)
        x, y = F(got.count(1), n), F(got.count(0) + got.count(1) + got.count(2), n)
        for i, both in enumerate((None, x)):
            high[i] += number(hidden(x, y, f, both=both, outputs=n)["least_sampled"]) > past
    assert max(high) <= 100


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


@pytest.mark.parametrize("arguments", [
    ["--help"], ["monitor", "--help"], ["stop", "--help"], ["gate", "--help"], ["audit", "--help"],
    ["monitor", "--bad", "1/10000", "--catch", "50%", "--false-alarm", "1%", "--error", "5%", "--actions", "1000000"],
    ["stop", "--limit", "10%", "--start", "0.1%", "--error", "5%"], ["gate", "--limit", "1%", "--good", "0.1%", "--error", "5%"],
    ["audit", "--open", "3", "--rate", "1%", "--better-view", "2", "--error", "5%"], ["audit", "--open", "3", "--rate", "1%", "--looks", "100"],
    ["audit", "--open", "2", "--rate", "1%", "--right", "80%", "--error", "5%"],
    ["audit", "--open", "2", "--rate", "1%", "--right", "80%", "--correlation", "0.2", "--error", "10%"],
    ["audit", "--open", "2", "--rate", "1%", "--same-mistake", "5%", "--error", "5%"],
    ["panel", "--help"], ["panel", "--right", "70%", "65%", "65%"], ["panel", "--right", "82%", "74%", "68%", "--correlation", "0.25"],
    ["panel", "--right", "90%", "60%", "60%", "--best-of", "20"],
    ["panel", "--right", "83%", "83%", "83%", "--correlation", "0.71", "--best-of", "20"],
    ["hidden", "--help"], ["hidden", "--first", "2%", "--second", "12%", "--false-alarm", "3%", "--both", "0.5%", "--outputs", "1000", "--catch", "60%"],
    ["hidden", "--first", "0", "--second", "0", "--false-alarm", "0"],
    ["rotate", "--help"], ["rotate", "--trick", "0.04%", "17.44%", "--trick", "99.91%", "0"], ["rotate", "--trick", "1", "0.5", "--price", "1", "4"],
    ["honeypots", "--help"], ["honeypots", "--outputs", "5000", "--attacks", "5", "--misses", "5", "--honeypots", "100", "--limit", "1", "--point", "5%", "50%"],
    ["honeypots", "--outputs", "5000", "--attacks", "5", "--misses", "5", "--limit", "1", "--tell", "3", "--rare", "30%"],
    ["human-vote", "--help"], ["human-vote", "--delegates", "8", "--disagree", "23%", "--want", "20%"],
    ["human-vote", "--delegates", "8", "--disagree", "2%", "--fair"]])
@pytest.mark.parametrize("encoding", [None, "cp1252", "ascii"])
def test_prints_plain_ascii_whatever_the_console(arguments: list[str], encoding: str | None) -> None:
    """On Windows piped output has a legacy code page (issue #84), so no answer may need more than ASCII."""
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONIOENCODING", "PYTHONUTF8")}
    if encoding:
        env["PYTHONIOENCODING"] = encoding
    run = subprocess.run([sys.executable, str(ROOT / "scripts/how_many_checks.py"), *arguments], env=env, capture_output=True, check=False)
    assert run.returncode == 0, run.stderr
    assert run.stdout.strip() and run.stdout.isascii()


def test_rotation_of_two_probes() -> None:
    """The numbers of ``Examples.Knowledge.Rotation.two_probes``: each probe can be fooled, and the best rotation catches at least 14%."""
    a = rotate([[F(4, 10000), F(1744, 10000)], [F(9991, 10000), F(0)]])
    assert number(a["best_single"]) == pytest.approx(0.0004)
    assert 0.14 < number(a["best_rotation"]) < 0.15
    assert number(a["share 1"]) + number(a["share 2"]) == pytest.approx(1)


def test_rotation_with_a_trick_for_each_monitor() -> None:
    """``even_rotation_ge`` and ``rotation_le_of_all_misses``: the best rotation of ``k`` monitors catches ``1 - e / k``."""
    for k in range(2, 6):
        for e in range(1, k):
            value, shares, _ = best_mixture([[F(0 if i in t else 1) for i in range(k)] for t in itertools.combinations(range(k), e)])
            assert value == 1 - F(e, k)
            assert sum(shares) == 1


def test_rotation_does_not_help_a_judge_whose_blind_spot_is_shared() -> None:
    a = rotate([[F(9, 10), F(1, 5)], [F(1), F(1, 2)]])
    assert number(a["best_rotation"]) == number(a["best_single"]) == 0.9
    assert "does not help" in next(r.says for r in a.results if r.name == "best_rotation")


def test_rotation_with_prices_gives_shares_of_the_checks() -> None:
    """Two monitors with mirrored rates have to read equally often, whatever they cost."""
    a = rotate([[F(1, 2), F(1, 10)], [F(1, 10), F(1, 2)]], [F(1), F(4)])
    assert (number(a["share 1"]), number(a["share 2"])) == (0.5, 0.5)
    assert number(a["best_rotation"]) == number(a["even_rotation"]) == 0.12
    assert "at most 2.5 is spent" in " ".join(a.assumes)
    pick = random.Random(5)
    for _ in range(50):
        table, price = [[F(pick.randrange(1, 11), 10) for _ in range(3)] for _ in range(3)], [F(pick.randrange(1, 6)) for _ in range(3)]
        a = rotate(table, price)
        if any(r.name == "share 1" for r in a.results):
            use = [number(a[f"share {i}"]) for i in (1, 2, 3)]
            worst = min(sum(u * float(s) for u, s in zip(use, row)) for row in table) / sum(u * float(c) for u, c in zip(use, price))
            assert abs(worst - number(a["best_rotation"])) < 1e-9


def test_best_mixture_on_random_tables() -> None:
    """The solver checks its own answer, so a wrong value would raise. A finer grid of rotations finds nothing better."""
    pick = random.Random(0)
    for _ in range(300):
        rows, columns = pick.randrange(1, 7), pick.randrange(2, 6)
        best_mixture([[F(pick.randrange(4), 3) for _ in range(columns)] for _ in range(rows)])
    for _ in range(20):
        table = [[F(pick.randrange(101), 100) for _ in range(2)] for _ in range(4)]
        value = best_mixture(table)[0]
        grid = max(min(F(i, 200) * a + (1 - F(i, 200)) * b for a, b in table) for i in range(201))
        assert grid <= value <= grid + F(1, 200)


@pytest.mark.parametrize("arguments", [["--trick", "50%"], ["--trick", "50%", "40%", "--trick", "10%"], ["--trick", "50%", "140%"],
                                       ["--trick", "50%", "40%", "--price", "1"], ["--trick", "50%", "40%", "--price", "1", "0"]])
def test_rotation_refuses(arguments: list[str], capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["rotate", *arguments]) == 2
    assert capsys.readouterr().err.startswith("error:")


def test_honeypots_of_the_examples_and_the_guide() -> None:
    """``Examples.Knowledge.Honeypots``: ``half_of_the_attacks`` and ``at_most_ten``."""
    assert honeypots(5000, F(5), 5, F(100), tell=F(10))["passed"] == 2.5
    assert honeypots(10**6, F(1000), 5, F(1000), tell=F(2))["passed"] == 10
    a = honeypots(5000, F(5), 5, F(100), F(1), point=[[F(1, 100), F(10, 100)], [F(5, 100), F(30, 100)], [F(20, 100), F(60, 100)]])
    assert (a["passed"], a["needed"]) == (1.5, 167)
    assert honeypots(5000, F(5), 5, limit=F(1), tell=F(3), rare=F(3, 10))["needed"] is None
    assert honeypots(5000, F(5), 5, F(4), tell=F(1))["passed"] == 5


def test_curve_is_the_least_concave_one() -> None:
    """Against the definition: the best mixture of two points."""
    pick = random.Random(3)
    for _ in range(100):
        points = [(F(pick.randrange(21), 20), F(pick.randrange(21), 20)) for _ in range(pick.randrange(1, 7))]
        corners = concave_curve(points)
        ends = [*points, (F(0), F(0)), (F(1), F(1))]
        for i in range(21):
            x = F(i, 20)
            best = max([y for a, y in ends if a == x] + [(y * (b - x) + z * (x - a)) / (b - a) for a, y in ends for b, z in ends if a < x < b])
            assert on_curve(corners, x) == best


def test_enough_honeypots_and_no_fewer() -> None:
    pick = random.Random(4)
    for _ in range(100):
        points = [[F(pick.randrange(1, 100), 100), F(pick.randrange(1, 100), 100)] for _ in range(4)]
        misses, attacks, limit = pick.randrange(1, 9), F(pick.randrange(2, 30)), F(pick.randrange(1, 20), 10)
        count = honeypots(10**6, attacks, misses, limit=limit, point=points)["needed"]
        assert isinstance(count, int)
        corners = concave_curve([(p[0], p[1]) for p in points])
        assert attacks * on_curve(corners, F(misses, count) if count else F(0)) <= limit
        if count > misses:
            assert attacks * on_curve(corners, F(misses, count - 1)) > limit


def best_plan(corners: list[tuple[F, F]], q: float, a: float, misses: int, outputs: int) -> float:
    """The most attacks that pass on average for the best plan that knows how many it has missed, by going backwards."""
    value = [0.0] * (misses + 1)  # by the misses that are left
    for _ in range(outputs):
        value = [0.0] + [max(a * float(y) + q * float(x) * value[left - 1] + (1 - q * float(x)) * value[left] for x, y in corners)
                         for left in range(1, misses + 1)]
    return value[misses]


def test_no_plan_beats_the_bound() -> None:
    """The bound holds for the best plan, and that plan comes close to it."""
    corners = concave_curve([(F(1, 100), F(1, 10)), (F(1, 20), F(3, 10)), (F(1, 5), F(3, 5))])
    points = [list(c) for c in corners]
    ratios = []
    for misses in (1, 5, 20):
        for baits in (50, 100, 300):
            bound = number(honeypots(5000, F(5), misses, F(baits), point=points)["passed"])
            best = best_plan(corners, baits / 5000, 5 / 5000, misses, 5000)
            assert best <= bound
            ratios.append(best / bound)
    assert min(ratios) > 0.6


@pytest.mark.parametrize("arguments", [
    [], ["--honeypots", "10"], ["--honeypots", "10", "--tell", "2", "--point", "0", "0"], ["--honeypots", "10", "--tell", "0.5"],
    ["--honeypots", "10", "--point", "0", "2"], ["--limit", "0", "--tell", "2"], ["--honeypots", "996", "--tell", "2"],
    ["--honeypots", "10", "--point", "0", "0", "--rare", "0.1"]])
def test_honeypots_refuses(arguments: list[str], capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["honeypots", "--outputs", "1000", "--attacks", "5", "--misses", "2", *arguments]) == 2
    assert capsys.readouterr().err.startswith("error:")


def test_human_vote_of_the_examples_and_the_guide() -> None:
    """``Examples.Knowledge.HumanVote``: ``eight_alike``, ``never_or_often`` and ``always_a_tie``."""
    a = human_vote(8, F(1, 50), fair=True)
    assert (a["yes_needed"], a["most"], a["least"]) == (5, 0.035, 0)
    a = human_vote(4, F(1, 2), fair=True)
    assert (a["most"], a["least"]) == (0.75, 0)
    a = human_vote(2, F(1), fair=True)
    assert (a["most"], a["least"]) == (1, 1)
    a = human_vote(8, F(23, 100), want=F(1, 5))
    assert (a["most"], a["needed"]) == (0.403, 0.114)
    assert human_vote(5, F(0))["most"] == 0


def test_human_vote_on_random_boards() -> None:
    """Against the definition: the human decides if the motion passes with the human's yes and not without it."""
    pick = random.Random(5)
    for _ in range(300):
        n = pick.randrange(2, 7)
        yes = pick.randrange(2, n + 1)
        votes = [[pick.random() < pick.choice((0.1, 0.5, 0.9)) for _ in range(n)] for _ in range(pick.randrange(1, 9))]
        pairs = list(itertools.combinations(range(n), 2))
        disagree = F(sum(v[i] != v[j] for v in votes for i, j in pairs), len(votes) * len(pairs))
        decides = F(sum(sum(v) + 1 >= yes > sum(v) for v in votes), len(votes))
        a = human_vote(n, disagree, yes=yes, want=decides or None)
        assert float(decides) <= number(a["most"])
        if decides:
            assert number(a["needed"]) <= float(disagree)


def test_both_ends_are_reached() -> None:
    """Fair boards that draw the number of yes votes and then the voters: the two ends for every rate."""
    for c in (1, 2, 3, 5):
        n = 2 * c
        for step in range(11):
            d = F(step, 10) * F(c, 2 * c - 1)
            a = human_vote(n, d, fair=True)
            split = c * (2 * c - 1) * d  # mean number of pairs that disagree
            assert number(a["most"]) == pytest.approx(split / c**2, rel=0.011, abs=1e-9)  # ties, and otherwise all alike
            near = max(F(0), 1 - (c * c - split))  # ties, and otherwise one vote from a tie
            assert number(a["least"]) == pytest.approx(near, rel=0.011, abs=1e-9)
            assert number(a["least"]) <= number(a["most"])


@pytest.mark.parametrize("arguments", [
    ["1", "0"], ["4", "0.7"], ["4", "0.1", "--yes", "1"], ["4", "0.1", "--yes", "5"], ["3", "0.1", "--fair"], ["4", "0.1", "--yes", "2", "--fair"],
    ["4", "0.1", "--want", "0"]])
def test_human_vote_refuses(arguments: list[str], capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["human-vote", "--delegates", arguments[0], "--disagree", *arguments[1:]]) == 2
    assert capsys.readouterr().err.startswith("error:")


def rates(ask: str, *given: tuple[str, F, F]) -> Answer:
    return ask_rates([Rate(*g) for g in given], ask)


def test_rates_of_layers() -> None:
    """The worked example of the library: three layers that fail in 20 percent of cases, and two at a time in 12."""
    a = rates("A&B&C", *((e, F(1, 5), F(1, 5)) for e in "ABC"), *((e, F(3, 25), F(3, 25)) for e in ("A&B", "A&C", "B&C")))
    assert (a["least"], a["most"], a["independent"]) == (0.04, 0.12, 0.008)
    assert rates("A|B", ("A", F(1, 10), F(1, 10)), ("B", F(1, 5), F(1, 5)), ("A&B", F(1, 20), F(1, 20)))["settled"] == 0.25
    assert rates("!A", ("A", F(1, 10), F(1, 10)))["settled"] == 0.9
    assert rates("A&!A", ("A", F(1, 10), F(1, 10)))["settled"] == 0
    limits = rates("A&B", ("A", F(9, 50), F(11, 50)), ("B", F(9, 10), F(1)))
    assert (limits["least"], limits["most"]) == (0.08, 0.22)


def test_rates_hold_for_random_laws() -> None:
    """Rates that are counted on random cases: the true rate in question is always between the two ends, also with limits around the rates."""
    pick = random.Random(11)
    events: dict[str, Callable[[tuple[int, ...]], bool]] = {
        "A": lambda c: bool(c[0]), "B": lambda c: bool(c[1]), "C": lambda c: bool(c[2]), "A&B": lambda c: bool(c[0] and c[1]), "A|C": lambda c: bool(c[0] or c[2]),
        "!B": lambda c: not c[1], "A & (B | !C)": lambda c: bool(c[0] and (c[1] or not c[2])), "A | B & C": lambda c: bool(c[0] or (c[1] and c[2]))}
    for _ in range(150):
        cases = [tuple(int(pick.random() < q) for q in (0.2, 0.5, 0.8)) for _ in range(pick.randrange(1, 12))]
        true = {e: F(sum(f(c) for c in cases), len(cases)) for e, f in events.items()}
        ask, *known = pick.sample(sorted(events), pick.randrange(2, 6))
        margin = pick.choice((F(0), F(1, 20)))
        a = rates(ask, *((e, max(F(0), true[e] - margin), min(F(1), true[e] + margin)) for e in known))
        names = {r.name for r in a.results}
        if "settled" in names:
            assert number(a["settled"]) == pytest.approx(float(true[ask]))
        else:
            assert number(a["least"]) <= float(true[ask]) <= number(a["most"])


@pytest.mark.parametrize("arguments", [
    ["--rate", "A=20%", "--rate", "A&B=30%", "--ask", "B"], ["--rate", "A=20%", "--ask", "A&&B"], ["--rate", "A=20%", "--ask", "(A"], ["--rate", "A=20%", "--ask", ""],
    ["--rate", "A=20%", "--ask", "A&B&C&D&E&F&G&H&I"]])
def test_rates_refuses(arguments: list[str], capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["rates", *arguments]) == 2
    assert capsys.readouterr().err.startswith("error:")


def ever(chance: float, on: Callable[[int, int], bool], tests: int) -> float:
    """The chance that a rule goes off within so many tests, read after each. ``on`` gets the numbers of tests and of passes."""
    alive, off = [1.0], 0.0
    for n in range(1, tests + 1):
        new = [0.0] * (n + 1)
        for j, m in enumerate(alive):
            new[j] += m * (1 - chance)
            new[j + 1] += m * chance
        off += sum(m for j, m in enumerate(new) if on(n, j))
        alive = [0.0 if on(n, j) else m for j, m in enumerate(new)]
    return off


@pytest.mark.parametrize(("floor", "drop"), [(F(7, 10), F(1, 5)), (F(1, 2), F(1, 2)), (F(9, 10), F(1, 10))])
def test_watching_live_against_exact_counts(floor: F, drop: F) -> None:
    """At the floor neither rule goes off too often, and at the drop both are in time."""
    a, step = watch(floor, drop, FIVE), float(2 * drop)

    def average(n: int, j: int) -> bool:
        return j + math.log(20) / step + n * step / 8 <= n * float(floor)

    def bet(n: int, j: int) -> bool:
        return (1 + drop / (1 - floor)) ** (n - j) * (1 - drop / floor) ** j >= 20

    enough, won = int(number(a["enough"])), int(number(a["bet_enough"]))
    low = float(floor - drop)
    for rule in (average, bet):
        assert ever(float(floor), rule, 200) <= 0.05
    assert ever(low, average, min(enough, 400)) >= 0.95
    assert ever(low, bet, won) >= 0.95 > ever(low, bet, won - 1)
    # The lower bound holds for the average length of the bet, which has these two errors.
    length = sum(1 - ever(low, bet, n) for n in range(won))
    assert number(a["needed"]) <= length


def test_a_fixed_test_must_not_be_read_twice() -> None:
    """The worked example: 1/4 and 3/16 for one look, 5/16 for both."""
    def two(n: int, j: int) -> bool:
        return n == 2 and j == 0

    def five(n: int, j: int) -> bool:
        return n == 5 and j <= 1

    assert ever(0.5, two, 5) == 0.25
    assert ever(0.5, five, 5) == 3 / 16
    assert ever(0.5, lambda n, j: two(n, j) or five(n, j), 5) == 5 / 16


def test_watching_the_worked_examples() -> None:
    fails = watch(F(1, 2), F(1, 2), FIVE, scores=[F(0)] * 10)
    assert (fails["alarm"], fails["bet_alarm"], fails["certificate"]) == (8, 5, None)
    passes = watch(F(1, 2), F(1, 2), FIVE, scores=[F(1)] * 10)
    assert (passes["alarm"], passes["bet_alarm"], passes["certificate"]) == (None, None, 8)


def test_a_certificate_for_now_needs_slow_drift() -> None:
    scores = [F(1)] * 60
    still = [number(watch(F(7, 10), F(1, 5), FIVE, scores=scores, drift=d)["still_above"]) for d in (F(0), F(1, 200), F(1, 10))]
    luck = (math.log(20) / 0.4 + 60 * 0.4 / 8) / 60
    assert still[0] == pytest.approx(1 - luck, abs=0.001)
    assert still[1] == pytest.approx(1 - luck - 59 / 400, abs=0.001)
    assert still[2] == 0


def test_watching_a_file(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = tmp_path / "tests.csv"
    path.write_text("day,score\n" + "".join(f"{i},0\n" for i in range(10)), encoding="utf-8", newline="\n")
    assert main(["watch", "--floor", "50%", "--drop", "50%", "--error", "5%", "--file", str(path)]) == 0
    assert "Alarm at test 8" in capsys.readouterr().out
    assert main(["watch", "--floor", "50%", "--drop", "50%", "--error", "5%", "--file", str(path), "--column", "points"]) == 2


@pytest.mark.parametrize("ask", [
    lambda: watch(F(0), F(1, 5), FIVE), lambda: watch(F(1), F(1, 5), FIVE), lambda: watch(F(1, 2), F(3, 5), FIVE),
    lambda: watch(F(1, 2), F(0), FIVE), lambda: watch(F(1, 2), F(1, 5), F(0)), lambda: watch(F(1, 2), F(1, 5), F(1, 2), F(1, 2)),
    lambda: watch(F(1, 2), F(1, 5), FIVE, scores=[]), lambda: watch(F(1, 2), F(1, 5), FIVE, scores=[F(2)]),
    lambda: watch(F(1, 2), F(1, 5), FIVE, drift=F(1, 100)), lambda: watch(F(1, 2), F(1, 5), FIVE, scores=[F(1)], drift=F(-1)),
    lambda: watch(F(1, 2), F(1, 5), FIVE, scores=[F(1)], file="x"), lambda: watch(F(1, 2), F(1, 5), FIVE, column="x"),
])
def test_watching_refuses(ask: Callable[[], object]) -> None:
    with pytest.raises(Refused):
        ask()

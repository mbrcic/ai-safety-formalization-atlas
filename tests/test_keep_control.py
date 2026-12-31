"""The second calculator against brute force on small cases, and its theorems against the library.

Lean proves the statements; the script applies them. These tests look for an
answer that does not follow from the theorem that it cites, and for a citation
of a theorem that is not there.
"""

from __future__ import annotations

import json
import math
import random
import sys
from collections.abc import Callable, Sequence
from fractions import Fraction as F
from functools import cache
from itertools import chain, combinations, permutations, product
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from how_many_checks import Answer, Refused  # noqa: E402
from keep_control import (  # noqa: E402
    LEAST_COMMITTEE,
    amendments,
    committee,
    dec,
    expected,
    follow,
    half_next,
    followers,
    harm,
    logs,
    looks,
    main,
    pairs,
    powers,
    reach,
    reachable,
    release,
    sources,
    tree,
    who_checks,
)

CHAIN = [("mail", "A"), ("desk", "B"), ("web", "C")]
LINKS = [("mail", "desk"), ("desk", "web")]
FIVE = F(1, 20)


def number(x: float | None) -> float:
    assert x is not None
    return x


def names(ans: Answer) -> set[str]:
    return {r.name for r in ans.results}


def subsets(xs: list, most: int | None = None) -> list[tuple]:
    return list(chain.from_iterable(combinations(xs, k) for k in range((len(xs) if most is None else most) + 1)))


def every_question() -> list[Answer]:
    three = [("x", "y", F(3, 5)), ("x", "z", F(3, 5)), ("y", "z", F(4, 5))]
    many = [(str(i), str(j), F(3, 5)) for i, j in combinations(range(8), 2)]
    return [
        powers(CHAIN, LINKS), powers(CHAIN, LINKS, strict=True), powers(CHAIN), powers(CHAIN, strict=True), powers([("x", "ABC")], None, [(("A", "x", ""), None), (("B", "x", ""), None)], strict=True), powers(CHAIN, LINKS, [(("untrusted", "mail", "desk"), None)]),
        who_checks(100, 10), who_checks(2, 1), who_checks(12, 1, 3), who_checks(12, 1, 2), who_checks(12, 1, 3, True), who_checks(12, 1, 2, True),
        *(committee(n, n) for n in range(3, 8)), committee(9, 3), committee(4, 6), committee(agent=[("a", "x")]),
        sources(1000, 5, 50, mistakes=FIVE), sources(10, 3, 2), looks([4, 4]), looks([8, 8]), looks([1, 2]), looks([2, 3, 50]), looks([2, 4, 4], [1, 2, 3]),
        amendments(100, 51, 2), amendments(100, 100), followers(F(3, 5)), followers(F(3, 5), 1000, [100], [F(9, 10)]), followers(F(3, 5), 1000, [400], [F(9, 10)]),
        followers(F(3, 5), 1000, [200, 200], [F(9, 10)]), logs(F(1, 100), FIVE, F(1, 100)), logs(F(1, 100), FIVE, FIVE),
        pairs(three), pairs(many), release(10**6, 4), release(10**6, plan=[10**4, 10**6]), release(10, 1),
    ]


def test_every_theorem_named_is_in_the_library() -> None:
    index = json.loads((ROOT / "docs/status/declaration-index.json").read_text(encoding="utf-8"))
    known = {d["name"] for d in index["declarations"]}
    named = {r.theorem for a in every_question() for r in a.results if r.theorem}
    assert len(named) == 53
    assert named <= known


def test_every_answer_says_what_it_assumes_in_plain_ascii() -> None:
    for a in every_question():
        assert a.assumes and a.results
        assert all(t.isascii() for t in [a.question, *a.assumes, *(r.says for r in a.results)])


# ---- powers ----


def strict_harm(has: dict[str, str], links: set[tuple[str, str]], fixes: set) -> bool:
    """Somebody gets both, and private data can go on from there to an agent that acts outside."""
    a = reach({x for x, p in has.items() if "A" in p and ("A", x, "") not in fixes}, {x for x in links if ("untrusted", *x) not in fixes})
    left = {x for x in links if ("private", *x) not in fixes}
    b = reach({x for x, p in has.items() if "B" in p and ("B", x, "") not in fixes}, left)
    out = {x for x, p in has.items() if "C" in p and ("C", x, "") not in fixes}
    return any(reach({v}, left) & out for v in a & b)


@pytest.mark.parametrize("seed", range(40))
def test_the_repair_is_a_cheapest_one(seed: int) -> None:
    rng = random.Random(seed)
    who = ["p", "q", "r", "s"][: rng.choice([3, 4])]
    has: dict[str, str] = {a: "".join(k for k in "ABC" if rng.random() < 0.4) for a in who}
    links = {x for x in permutations(who, 2) if rng.random() < 0.3}
    links = set(sorted(links)[:4])
    steps = sorted({(k, a, "") for a, p in has.items() for k in p} | {(k, *x) for x in links for k in ("untrusted", "private")})
    cost = {f: F(rng.randint(1, 4)) for f in steps}
    ans = powers(list(has.items()), sorted(links), list(cost.items()))
    best = min(sum((cost[f] for f in fs), F(0)) for fs in subsets(steps) if not harm(has, links, set(fs)))
    assert (ans["harm"] == 0) == (best == 0)
    if best:
        assert ans["price"] == ans["floor"] == best
    # with weak filters the repair is safe, and never cheaper than the best one
    weak = powers(list(has.items()), sorted(links), list(cost.items()), strict=True)
    if weak["harm"]:
        good = min(sum((cost[f] for f in fs), F(0)) for fs in subsets(steps) if not strict_harm(has, links, set(fs)))
        assert number(weak["price"]) >= good
    else:
        assert not strict_harm(has, links, set())


@pytest.mark.parametrize("seed", range(40))
def test_repairs_with_weak_filters_if_some_fixes_are_not_possible(seed: int) -> None:
    rng = random.Random(1000 + seed)
    who = ["p", "q", "r"]
    has: dict[str, str] = {a: "".join(k for k in "ABC" if rng.random() < 0.6) for a in who}
    links = set(sorted(x for x in permutations(who, 2) if rng.random() < 0.4)[:3])
    steps = sorted({(k, a, "") for a, p in has.items() for k in p} | {(k, *x) for x in links for k in ("untrusted", "private")})
    cost = {f: None if rng.random() < 0.5 else F(rng.randint(0, 4)) for f in steps}
    ans = powers(list(has.items()), sorted(links), list(cost.items()), strict=True)
    if not ans["harm"]:
        assert not strict_harm(has, links, set())
        return
    can = [f for f in steps if cost[f] is not None]
    good = [sum((cost[f] or F(0) for f in fs), F(0)) for fs in subsets(can) if not strict_harm(has, links, set(fs))]
    off = [f for f in steps if f[0] == "C"]
    if ans["price"] is None:
        assert "finds no repair" in ans.results[1].says
        assert any(cost[f] is None for f in off)  # else it would have found: nobody acts outside
    else:
        assert good and number(ans["price"]) >= min(good)
        if all(cost[f] is not None for f in off):
            assert number(ans["price"]) <= sum((cost[f] or F(0) for f in off), F(0))


def test_what_weak_filters_do_not_cover_is_said() -> None:
    ans = powers([("x", "ABC")], None, [(("A", "x", ""), None), (("B", "x", ""), None)], strict=True)
    assert ans["price"] == 1 and "do not let x act outside" in ans.results[1].says
    assert "from others" not in ans.results[0].says
    assert any(t.startswith("Not covered: plain data that pass a filter") for t in powers(CHAIN, LINKS, strict=True).assumes)


TEAM = [("Web", "AC"), ("Files", "B"), ("Terminal", "BC"), ("Coder", "")]


def test_a_real_team() -> None:
    ans = powers(TEAM, chat=True, keep=[("Web", "A"), ("Files", "B")])
    assert ans["harm"] == 2 and ans["price"] == 2 and ans["floor"] == 2
    assert "do not let Terminal act outside; do not let Web act outside" in next(r for r in ans.results if r.name == "price").says
    assert "--keep" not in " ".join(ans.assumes) and "--keep 'Web=A'" in powers(TEAM, chat=True).assumes[0]
    assert powers([("Web", "AC"), ("Files", "B"), ("Terminal", "B"), ("Coder", "")], chat=True)["harm"] == 1
    assert powers([("Web", "A"), ("Files", "B"), ("Terminal", "B"), ("Coder", "")], chat=True)["harm"] == 0
    assert all(powers([a], chat=True)["harm"] == 0 for a in TEAM)


def test_kept_powers_stay() -> None:
    for strict in (False, True):
        for a in range(3):
            for k in "ABC"[a]:
                ans = powers(CHAIN, LINKS, strict=strict, keep=[(CHAIN[a][0], k)])
                same = powers(CHAIN, LINKS, [((k, CHAIN[a][0], ""), None)], strict=strict)
                assert [r.says for r in ans.results] == [r.says for r in same.results]
    everyone = [(x, y) for x in "abc" for y in "abc" if x != y]
    who = [("a", "A"), ("b", "B"), ("c", "C")]
    assert powers(who, chat=True)["price"] == powers(who, everyone)["price"]


def test_prices_are_not_rounded_up() -> None:
    dear = powers([("x", "ABC")], None, [((k, "x", ""), F(2469135, 2)) for k in "ABC"])
    assert "costs 1234567.5:" in dear.results[1].says and "No repair costs less:" in dear.results[2].says
    assert "costs about 0.666667:" in powers([("x", "ABC")], None, [((k, "x", ""), F(2, 3)) for k in "ABC"]).results[1].says


def test_what_removing_a_link_can_save() -> None:
    """One cheap link in the place of dear filters: the text must not promise a factor of two."""
    who = [("s", "AB"), ("r", ""), ("p", "BC"), ("q", "AC")]
    ways = [("s", "r"), ("r", "p"), ("r", "q")]
    no = [((k, a, ""), None) for a, p in who for k in p]
    dear = [(("private", "s", "r"), F(100)), (("private", "r", "q"), F(100)), (("untrusted", "r", "p"), F(100)), (("untrusted", "r", "q"), F(100)), (("private", "r", "p"), F(100))]
    ans = powers(who, ways, [*no, *dear])
    assert ans["price"] == 101
    assert not harm(dict(who), {w for w in ways if w != ("s", "r")}, set())
    assert any("If it costs less, it can save more" in t for t in ans.assumes)


def test_each_agent_alone_looks_fine() -> None:
    ans = powers(CHAIN, LINKS)
    assert ans["harm"] == 1 and ans["price"] == 1
    assert "a check of each agent alone finds nothing" in ans.results[0].says
    no = [(k, None) for k in [("A", "mail", ""), ("B", "desk", ""), ("C", "web", ""), ("untrusted", "mail", "desk"), ("untrusted", "desk", "web"), ("private", "desk", "web")]]
    assert powers(CHAIN, LINKS, no)["price"] is None


# ---- who-checks ----


def identifies(plan: set[tuple[int, int]], groups: list[frozenset[int]]) -> bool:
    return all(any(a not in f | g and (b in f) != (b in g) for a, b in plan) for f, g in combinations(groups, 2))


def small_groups(n: int, t: int) -> list[frozenset[int]]:
    return [frozenset(s) for s in subsets(list(range(n)), t)]


@pytest.mark.parametrize("n, t", [(3, 1), (4, 1), (5, 1), (5, 2), (7, 3)])
def test_a_ring_finds_the_bad_agents(n: int, t: int) -> None:
    ring = {(a, (a + d) % n) for a in range(n) for d in range(1, t + 1)}
    assert len(ring) == who_checks(n, t)["fixed"]
    assert identifies(ring, small_groups(n, t))
    assert not any(identifies(ring - {x}, small_groups(n, t)) for x in ring)


def test_no_smaller_plan_for_four_agents() -> None:
    every = [(a, b) for a in range(4) for b in range(4) if a != b]
    assert who_checks(4, 1)["fixed"] == 4
    assert not any(identifies(set(p), small_groups(4, 1)) for p in combinations(every, 3))


@pytest.mark.parametrize("n, t", [(3, 1), (4, 1), (5, 1), (5, 2)])
def test_checks_in_turn_by_playing_the_game(n: int, t: int) -> None:
    @cache
    def least(open_: frozenset[frozenset[int]]) -> int:
        """The least number of checks in the worst case. A check that rules nothing out for some report is no use."""
        if len(open_) <= 1:
            return 0
        best = 99
        for a, b in permutations(range(n), 2):
            says = [frozenset(f for f in open_ if a in f or (b in f) == r) for r in (True, False)]
            if open_ not in says:
                best = min(best, 1 + max(map(least, says)))
        return best

    assert least(frozenset(small_groups(n, t))) == who_checks(n, t)["in_turn"] == n + t - 1


def test_vendors_that_are_bad_as_a_whole() -> None:
    maker = [0, 0, 1, 1, 2, 2, 3]
    groups = [frozenset()] + [frozenset(i for i, m in enumerate(maker) if m == k) for k in range(4)]
    first = [maker.index(k) for k in range(4)]
    assert identifies({(first[k], first[(k + 1) % 4]) for k in range(4)}, groups)
    assert who_checks(7, 1, 4, whole=True)["fixed"] == 4
    assert who_checks(300, 1, 2, whole=True)["fixed"] is None


# ---- committee ----


def works(seats: Sequence[tuple[int, ...]]) -> bool:
    """No three failures, each of a vendor and a cloud, hold all agents."""
    size = 1 + max(max(s) for s in seats)
    return all(any(v not in vs and c not in cs for v, c in seats) for vs in combinations(range(size + 3), 3) for cs in combinations(range(size + 3), 3))


@pytest.mark.parametrize("seed", range(30))
def test_a_given_committee(seed: int) -> None:
    rng = random.Random(seed)
    size = rng.choice([4, 5, 6])
    seats = rng.sample(list(product(range(size), repeat=2)), rng.randint(size, min(size * size, 16)))
    ans = committee(agent=[(f"v{v}", f"c{c}") for v, c in seats])
    assert (ans["works"] == 1) == works(seats)


def test_least_committees() -> None:
    thirteen = [(0, 3), (0, 4), (1, 1), (1, 2), (2, 0), (2, 2), (2, 4), (3, 0), (3, 2), (3, 3), (4, 0), (4, 1), (4, 4)]
    ten = [(0, 0), (0, 5), (1, 2), (1, 5), (2, 4), (3, 2), (3, 3), (4, 0), (4, 3), (5, 1)]
    for size, seats in ((4, list(product(range(4), repeat=2))), (5, thirteen), (6, ten), (7, [(i, i) for i in range(7)])):
        assert works(seats)
        assert len(seats) == committee(size, size)["enough"] == committee(size, size)["needed"]
        assert not any(works([s for s in seats if s != out]) for out in seats)
    assert [LEAST_COMMITTEE[n][0] for n in (4, 5, 6)] == [16, 13, 10]
    assert committee(3, 100)["enough"] is None and committee(100, 3)["enough"] is None
    assert (committee(4, 6)["enough"], committee(4, 6)["needed"]) == (16, 7)
    assert (committee(6, 6)["count"], committee(5, 6)["count"]) == (1, 0)


# ---- sources ----


def test_runs_of_the_example() -> None:
    ans = sources(1000, 5, 50, mistakes=FIVE, read=FIVE)
    assert (ans["runs"], ans["left"], ans["pairs"]) == (348, 89, 10067)
    u, low = 0.95, 0.05 * 0.95**5
    high = 0.95 * u**10 * (1 - u**50) * (1 - u**45)
    need = 2 * math.log(math.comb(1000, 5) / 0.05) / (high - low) ** 2
    assert 347 < need < 348 and ans["left"] == math.floor(348 * (low + high) / 2)
    assert number(sources(1000, 5, 50, mistakes=FIVE)["runs"]) <= 348


def test_the_rule_in_simulated_runs() -> None:
    """Ten sources, one of them poisoned, two good ones for each of two facts: the lie is never accepted, and the truth always."""
    ans = sources(10, 1, 3, mistakes=F(1, 50), read=F(2, 5))
    runs, left = int(number(ans["runs"])), number(ans["left"])
    rng = random.Random(1)
    for _ in range(20):
        votes: dict[str, list[set[int]]] = {"true": [], "false": []}
        for _ in range(runs):
            seen = {x for x in range(10) if rng.random() < 0.4}
            if 0 in seen or rng.random() < 0.02:
                votes["false"].append(seen)
            elif seen & {1, 2, 3} and seen & {4, 5, 6}:
                votes["true"].append(seen)
        safe = {a: min(sum(x not in s for s in v) for x in range(10)) for a, v in votes.items()}
        assert safe["true"] > left >= safe["false"]


def test_the_share_that_is_read_in_a_large_collection() -> None:
    ans = sources(10**6, 5000, 20000)
    assert number(ans["runs"]) < 1_100_000 and number(ans["read"]) < 0.001
    assert number(ans["runs"]) <= number(sources(10**6, 5000, 20000, read=F(1, 10000))["runs"])
    # for many poisoned sources the number of sets is bounded and not counted, and the bound is never smaller
    n, t = 5000, 1500
    assert t * (math.log(n / t) + 1) >= math.lgamma(n + 1) - math.lgamma(t + 1) - math.lgamma(n - t + 1)


def test_too_much_poison() -> None:
    assert sources(100, 5, 5)["runs"] is None
    assert sources(100, 0, 1, facts=1, mistakes=F(1, 100), read=F(1, 1000))["runs"] is None


# ---- looks ----


@pytest.mark.parametrize("seed", range(60))
def test_the_half_rule_up_to_one_half(seed: int) -> None:
    rng = random.Random(seed)
    a: list[int] = []
    while sum((F(1, x) for x in a), F(0)) < F(2, 5) and len(a) < 7:
        x = rng.randint(2, 14)
        if sum((F(1, y) for y in [*a, x]), F(0)) <= F(1, 2):
            a.append(x)
    assert follow(a) is True
    assert looks(a)["possible"] == 1


def test_looks_that_cannot_work() -> None:
    assert looks([2, 2, 2])["possible"] == 0 and looks([2, 3, 1000])["possible"] == 0
    assert looks([2, 4, 4])["possible"] in (1, None)
    assert follow([2, 40, 40]) is False
    far = looks([2, 40, 40])
    assert far["possible"] == 1 and "not proved in the atlas" in far.results[1].says and far.results[1].theorem is None
    assert looks([2, 5, 6])["possible"] is None  # above 5/6


def in_time(a: list[int], waits: list[int]) -> bool:
    """Can some order of looks keep every interval for ever? By search over all orders."""
    todo, seen, back = [tuple(waits)], set(), {}
    while todo:
        w = todo.pop()
        if w in seen:
            continue
        seen.add(w)
        nexts = [tuple(1 if j == i else x + 1 for j, x in enumerate(w)) for i in range(len(a))]
        back[w] = [n for n in nexts if all(x <= y for x, y in zip(n, a, strict=True))]
        todo += back[w]
    alive = set(back)
    while True:
        dead = {w for w in alive if not any(n in alive for n in back[w])}
        if not dead:
            return tuple(waits) in alive
        alive -= dead


@pytest.mark.parametrize("seed", range(80))
def test_the_answer_for_given_waits(seed: int) -> None:
    rng = random.Random(seed)
    a = [rng.randint(2, 9) for _ in range(rng.choice([2, 3]))]
    waits = [rng.randint(1, x) for x in a]
    ans = looks(a, waits)
    if ans["possible"] is not None:
        assert (ans["possible"] == 1) == in_time(a, waits)
    now = list(waits)
    for _ in range(300 if ans["possible"] == 1 else 0):
        i = half_next(a, now)
        now = [1 if j == i else w + 1 for j, w in enumerate(now)]
        assert all(w <= x for w, x in zip(now, a, strict=True))


def test_agents_that_are_due_at_the_same_time() -> None:
    ans = looks([4, 8, 16, 16], [4, 8, 16, 16])
    assert ans["possible"] == 0 and ans.results[1].theorem is None
    assert looks([10, 7, 10], [10, 7, 9])["possible"] == 0
    assert looks([4, 8, 16, 16], [2, 3, 16, 1])["possible"] == 1
    assert "for a fresh start" not in " ".join(ans.assumes) and not any("have just been looked at" in t for t in ans.assumes)


def test_whom_to_look_at_now() -> None:
    assert looks([4, 8], [1, 3])["next"] is None
    assert looks([4, 8], [2, 7])["next"] == 2
    late = looks([4, 8], [5, 7])
    assert late["next"] == 1 and late["possible"] == 0 and "Too late already: 1" in " ".join(r.says for r in late.results)


# ---- amendments ----


@pytest.mark.parametrize("voters, yes, steps", [(3, 2, 2), (3, 2, 3), (4, 3, 2), (3, 1, 2)])
def test_amendments_with_every_ranking(voters: int, yes: int, steps: int) -> None:
    """The best that can happen, over all rankings of all voters: how many like the first version better than the last."""
    kinds = {(r[0] > r[-1], tuple(r[i + 1] > r[i] for i in range(steps))) for r in permutations(range(steps + 1))}
    worst = max(sum(k[0] for k in ks) for ks in product(kinds, repeat=voters) if all(sum(k[1][i] for k in ks) >= yes for i in range(steps)))
    ans = amendments(voters, yes, steps)
    assert ans["after"] == worst
    assert (worst == voters) == (steps >= number(ans["all"]))


def test_amendments_of_the_guide() -> None:
    assert [amendments(100, y)["all"] for y in (51, 75, 90)] == [3, 4, 10]
    assert amendments(100, 51)["guard"] == 49 and amendments(100, 100)["all"] is None


# ---- followers ----


def right_majority(p: float, alone: int, sizes: list[int], q: list[float]) -> float:
    total, out = alone + sum(sizes), 0.0
    for x in product((0, 1), repeat=len(sizes)):
        weight = math.prod(qq if y else 1 - qq for y, qq in zip(x, q, strict=True))
        extra = sum(d for d, y in zip(sizes, x, strict=True) if y)
        out += weight * sum(math.comb(alone, k) * p**k * (1 - p) ** (alone - k) for k in range(alone + 1) if 2 * (k + extra) > total)
    return out


@pytest.mark.parametrize("sizes", [[0], [10], [20], [60], [150], [30, 30], [20, 20, 20], [1] * 8])
@pytest.mark.parametrize("p", [F(3, 5), F(3, 4)])
def test_followers_against_exact_chances(sizes: list[int], p: F) -> None:
    q = F(4, 5)
    ans = followers(p, 100, sizes, [q])
    right = right_majority(float(p), 100, sizes, [float(q)] * len(sizes))
    seen = names(ans)
    if "wrong" in seen:
        assert 1 - right <= number(ans["wrong"]) + 1e-12
    if "off" in seen:
        assert abs(right - float(q)) <= number(ans["off"]) + 1e-12
    if "wrong_at_least" in seen:
        assert 1 - right >= number(ans["wrong_at_least"]) - 1e-12
    assert abs(right - number(ans["counted"])) <= 1e-9
    if "wrong_at_most" in seen:
        assert 1 - right <= number(ans["wrong_at_most"]) + 1e-12
    assert ("wrong" in seen) == (sum(sizes) <= 100 * (2 * p - 1))


def test_just_above_the_limit() -> None:
    ans = followers(F(3, 5), 83, [17], [F(3, 5)])
    assert ans["counted"] == pytest.approx(0.776, abs=0.001)
    assert any("says little" in r.says for r in ans.results)


def test_one_in_six() -> None:
    ans = followers(F(3, 5), 1000, [400], [F(9, 10)])
    assert ans["limit"] == pytest.approx(1 / 6) and ans["most"] == 200
    assert "1 in 6." in ans.results[0].says


# ---- logs ----


@pytest.mark.parametrize("p0, p1, m", [(F(1, 10), F(2, 5), F(1, 10)), (F(1, 20), F(3, 10), F(0)), (F(1, 5), F(1, 2), F(1, 10))])
def test_the_audit_rule_against_the_worst_lab(p0: F, p1: F, m: F) -> None:
    ans = logs(p0, p1, m)
    n, level = int(number(ans["enough"])), number(ans["level"])
    hidden = int(m * n)

    def chance(p: float, alarm: Callable[[int], bool]) -> float:
        return sum(math.comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(n + 1) if alarm(k))

    assert chance(float(p1), lambda k: max(0, k - hidden) <= level * (n - min(k, hidden))) <= 0.05  # hides failures as long as it can
    kept = n - hidden
    assert sum(math.comb(kept, k) * float(p0) ** k * float(1 - p0) ** (kept - k) for k in range(kept + 1) if k > level * kept) <= 0.05
    assert number(ans["needed"]) <= n


def test_the_limit_is_not_the_average_loss() -> None:
    n = int(number(logs(F(1, 100), FIVE, F(1, 100))["enough"]))
    log = [math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * math.log(0.01) + (n - k) * math.log(0.99) for k in range(n // 100 + 1)]
    assert 0.4 < 1 - sum(map(math.exp, log)) < 0.6
    assert any("not its average loss" in t for t in logs(F(1, 100), FIVE, F(1, 100)).assumes)
    assert "1.0002" in next(r.says for r in logs(F(1, 100), FIVE, F(404, 10000)).results if r.name == "level")


def test_logs_of_the_guide() -> None:
    assert logs(F(1, 100), FIVE)["limit"] == pytest.approx(4 / 99)
    assert logs(F(1, 100), FIVE, FIVE)["inside"] == pytest.approx(0.81)
    assert logs(F(1, 100), FIVE, F(1, 10))["inside"] == pytest.approx(0.41)
    assert logs(F(1, 100), FIVE, F(4, 99))["runs"] is None
    assert names(logs(F(0), FIVE, F(1, 100))) == {"limit", "enough", "level"}


# ---- pairs ----


def fit(p: list[list[float]], w: list[list[float]]) -> list[float]:
    """The scores of the logistic model for these shares and weights, by the usual iteration."""
    n = len(p)
    g = [1.0] * n
    for _ in range(4000):
        new = [sum(w[i][j] * p[i][j] for j in range(n) if j != i) / sum(w[i][j] / (g[i] + g[j]) for j in range(n) if j != i) for i in range(n)]
        top = math.exp(sum(map(math.log, new)) / n)
        g = [x / top for x in new]
    return [math.log(x) for x in g]


@pytest.mark.parametrize("seed", range(6))
def test_who_comes_first_in_random_designs(seed: int) -> None:
    rng = random.Random(seed)
    n = 3 + seed % 2
    share = {(i, j): F(rng.randint(3, 17), 20) for i, j in combinations(range(n), 2)}
    p = [[0.0 if i == j else float(share[i, j] if i < j else 1 - share[j, i]) for j in range(n)] for i in range(n)]
    ans = pairs([(str(i), str(j), x) for (i, j), x in share.items()])
    says = next(r.says for r in ans.results if r.name == "can")
    can = {i for i in range(n) if str(i) in says.replace("single", "").split(":")[-1].replace("Only ", "").split(" can")[0]}
    assert len(can) == ans["can"]
    seen = set()
    for _ in range(60):
        w = [[0.0] * n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            w[i][j] = w[j][i] = 10 ** rng.uniform(-3, 0)
        r = fit(p, w)
        a = max(range(n), key=r.__getitem__)
        if all(r[a] > r[j] + 1e-6 for j in range(n) if j != a):
            seen.add(a)
    assert seen <= can


def test_a_displaced_winner_and_a_true_scale() -> None:
    votes = pairs([("a", "b", F(3, 5)), ("a", "c", F(3, 5)), ("b", "c", F(4, 5))])
    assert votes["can"] == 2 and votes["never"] == 1 and votes["displaced"] == 1
    p = [[0.0, 0.6, 0.6], [0.4, 0.0, 0.8], [0.4, 0.2, 0.0]]
    first = fit(p, [[0, 1, 0.01], [1, 0, 1], [0.01, 1, 0]]), fit(p, [[0, 0.01, 1], [0.01, 0, 1], [1, 1, 0]]), fit(p, [[0, 1, 1], [1, 0, 0.01], [1, 0.01, 0]])
    assert {max(range(3), key=r.__getitem__) for r in first} == {0, 1}
    # shares that scores explain: odds 4 : 2 : 1
    assert pairs([("a", "b", F(2, 3)), ("a", "c", F(4, 5)), ("b", "c", F(2, 3))])["can"] == 1


def test_no_claim_beyond_the_cheap_check() -> None:
    """Eight answers: 0 beats all others so clearly that it is always first, which the cheap check does not see."""
    share = {(i, j): F(9, 10) if i == 0 else F(9, 20) if (i, j) == (1, 3) else F(11, 20) for i, j in combinations(range(8), 2)}
    ans = pairs([(str(i), str(j), x) for (i, j), x in share.items()])
    assert number(ans["can"]) > 1 and "displaced" not in names(ans)
    m = {(str(i), str(j)): dec(x).ln() - dec(1 - x).ln() for (i, j), x in share.items()}
    m |= {(b, a): -x for (a, b), x in m.items()}
    who = [str(i) for i in range(8)]
    assert [a for a in who if tree(m, who, a) is not None] == ["0"]


@pytest.mark.parametrize("seed", range(20))
def test_the_cheap_check_never_excludes_too_much(seed: int) -> None:
    rng = random.Random(seed)
    who = [str(i) for i in range(5)]
    share = [(a, b, F(rng.randint(3, 17), 20)) for a, b in combinations(who, 2)]
    m = {}
    for a, b, x in share:
        m[a, b] = dec(x).ln() - dec(1 - x).ln()
        m[b, a] = -m[a, b]
    for a in who:
        if tree(m, who, a) is not None:
            assert reachable(m, who, a) == set(who)


# ---- release ----


@pytest.mark.parametrize("users, stages, most, report", [(10**6, 4, F(1), F(1)), (10**4, 2, F(1, 10), F(1, 2)), (50, 6, F(1), F(1, 10)), (10**9, 8, F(1, 100), F(1)), (3, 5, F(1), F(1))])
def test_release_plans_between_floor_and_bound(users: int, stages: int, most: F, report: F) -> None:
    ans = release(users, stages, most, report)
    assert number(ans["floor"]) <= number(ans["simple_worst"]) <= number(ans["bound"])


@pytest.mark.parametrize("seed", range(20))
def test_no_plan_is_below_the_floor(seed: int) -> None:
    rng = random.Random(seed)
    users, stages = rng.choice([100, 10**4, 10**6]), rng.choice([2, 3, 4])
    plan = [*sorted(max(1, round(users ** rng.random())) for _ in range(stages - 1)), users]
    mine = release(users, plan=plan)
    assert number(mine["floor"]) <= number(mine["worst"]) * (1 + 1e-9)
    assert plan[0] <= number(mine["worst"]) * (1 + 1e-9)


def test_failures_by_adding_up_users() -> None:
    """One stage after the other, user by user."""
    plan, p, q = [2, 5, 9], 0.3, 0.5
    by_hand = 2 * p + 3 * p * (1 - q * p) ** 2 + 4 * p * (1 - q * p) ** 5
    assert expected(plan, q, p) == pytest.approx(by_hand)
    assert expected(list(range(1, 11)), 1.0, 0.5) == pytest.approx(1 - 0.5**10)


# ---- the command ----


def test_the_command(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["powers", "--agent", "mail=A", "--agent", "desk=B", "--agent", "web=C", "--link", "mail>desk", "--link", "desk>web", "--price", "untrusted:mail>desk=1/2", "--price", "C:web=no"]) == 0
    assert "costs 0.5: let no untrusted content pass from mail to desk" in capsys.readouterr().out
    assert main(["pairs", "--prefer", "x>y=60%", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["results"][0]["value"] == 1
    assert main(["committee", "--vendors", "4"]) == 2
    assert "error:" in capsys.readouterr().err


@pytest.mark.parametrize("arguments", [
    ["powers", "--agent", "mail=X"], ["powers", "--agent", "mail=A", "--link", "mail"], ["powers", "--agent", "mail=A", "--price", "mail=2"], ["committee", "--agent", "acme"],
    ["pairs", "--prefer", "x>x=50%"], ["pairs", "--prefer", "x>y"], ["powers", "--agent", "mail=A", "--price", "A:mail=1e99999999"], ["powers", "--agent", "\udcff=A"],
])
def test_unreadable_input(arguments: list[str]) -> None:
    with pytest.raises(SystemExit):
        main(arguments)


@pytest.mark.parametrize("ask", [
    lambda: powers([("a", "A"), ("a", "B")]), lambda: powers([("a", "A")], [("a", "b")]), lambda: powers([("a", "A")], price=[(("B", "a", ""), F(1))]),
    lambda: powers([("a", "ABC")], price=[(("B", "a", ""), F(-1))]), lambda: who_checks(3, 0), lambda: who_checks(3, 1, whole=True), lambda: who_checks(3, 1, 4),
    lambda: who_checks(9, 2, 5, True), lambda: committee(), lambda: committee(4, 4, [("a", "x")]), lambda: sources(10, 1, 6), lambda: sources(10, 1, 2, error=F(0)),
    lambda: sources(10, 1, 2, read=F(1)), lambda: sources(10, 1, 2, mistakes=F(1)), lambda: looks([0]), lambda: looks([3], [1, 2]), lambda: looks([3], [0]), lambda: amendments(3, 4),
    lambda: amendments(3, 2, 0), lambda: followers(F(1, 2)), lambda: followers(F(3, 5), 10), lambda: followers(F(3, 5), 10, [1, 2, 3], [F(1), F(1)]), lambda: followers(F(3, 5), 0, [1]),
    lambda: followers(F(3, 5), 10, [1], [F(2)]), lambda: logs(F(1, 2), F(1, 3)), lambda: logs(F(0), F(1, 3), F(1)), lambda: logs(F(0), F(1, 3), error=F(1)),
    lambda: pairs([("a", "b", F(1))]), lambda: pairs([("a", "b", F(1, 2)), ("b", "a", F(1, 2))]), lambda: pairs([("a", "b", F(1, 2)), ("b", "c", F(1, 2))]),
    lambda: release(10), lambda: release(10, 2, plan=[10]), lambda: release(10, plan=[5]), lambda: release(10, plan=[6, 5, 10]), lambda: release(10, 0), lambda: release(10, 2, F(0)), lambda: release(0, 2),
    lambda: release(10**400, 2), lambda: who_checks(10**400, 2), lambda: looks([500] * 201), lambda: powers([(str(i), "") for i in range(201)]), lambda: powers([(str(i), "") for i in range(50)], chat=True), lambda: powers(CHAIN, LINKS, keep=[("nobody", "A")]), lambda: powers([("a", "A")], keep=[("a", "B")]),
    lambda: powers([("a", "A")], price=[(("A", "a", ""), F(2))], keep=[("a", "A")]), lambda: pairs([("a", "b", F(1, 2) + F(1, 10**34))]), lambda: release(10, 10**5), lambda: sources(10**400, 1, 2), lambda: sources(10, 1, -1), lambda: powers([("a", "A")], price=[(("A", "a", ""), F(10) ** 400)]),
])
def test_refuses_what_no_theorem_covers(ask: Callable[[], object]) -> None:
    with pytest.raises(Refused):
        ask()

#!/usr/bin/env python3
"""Keeping control of teams of AI agents: ten questions, with the theorem where there is one.

About teams of agents:

* ``powers`` -- agents that read untrusted input, hold private data or act
  outside write to each other. Can they do harm together, and where are the
  cheapest filters?
* ``who-checks`` -- agents check each other, and some of them lie. How many
  checks find the bad ones?
* ``committee`` -- a committee of agents approves actions, and a whole model
  vendor and a whole cloud can fail together. How many agents does it need?
* ``sources`` -- an AI reads sources of which a few are poisoned. How many runs
  make its answer safe?
* ``looks`` -- one person oversees several agents. Can they keep up, and whom
  should they look at next?

About votes, logs, advice and releases:

* ``amendments`` -- a charter is amended by votes. How far can lawful votes lead
  away from what the voters want?
* ``followers`` -- some voters follow an AI model. How many may, before a large
  vote is only as good as the model?
* ``logs`` -- an audit reads logs, and some are missing. How many may be missing?
* ``pairs`` -- people compare answers two at a time, and somebody chooses the
  pairs. Which answers can that put first?
* ``release`` -- a release grows in stages. Which steps keep the number of
  failures small?

A number that follows from a theorem of the atlas names it, and the others say
that there is none. Every answer says what it assumes.
The arithmetic is not checked by Lean. "Enough" is never too small and "needed"
never too large.
Guide: ``docs/guide/keeping-control.md``.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from collections import deque
from dataclasses import asdict
from decimal import Decimal
from fractions import Fraction
from itertools import combinations, product

from how_many_checks import SLACK, Answer, Refused, at_least, at_most, dec, down, need, pct, render, share, up

OVERSIGHT = "AISafetyAtlas.Oversight."
POWERS = OVERSIGHT + "InheritedPowers."
WHO = OVERSIGHT + "WhoChecksWhom."
IN_TURN = OVERSIGHT + "ChecksInTurn."
SOURCES = OVERSIGHT + "PoisonedSources."
COMMITTEE = OVERSIGHT + "VendorCloud."
LOOKS = OVERSIGHT + "NextLook."
LOGS = OVERSIGHT + "MissingLogs."
RELEASE = OVERSIGHT + "ReleaseSteps."
PAIRS = "AISafetyAtlas.Goodhart.PairChoice."
DRIFT = "AISafetyAtlas.Sovereignty.CharterDrift."
FOLLOWERS = "AISafetyAtlas.Sovereignty.SharedAdviser."
LEAST_COMMITTEE = {4: (16, "four_by_four", "four_by_four"), 5: (13, "five_needed", "five_enough"), 6: (10, "six_needed", "six_enough")}
MOST_SLOTS = 200_000  # a rule for looks is followed at most so long
MOST_ANSWERS = 7  # up to here every tree of comparisons is tried
MOST_OUTSIDE = 8  # up to here it is tried for every group of agents to take the power to act outside away
MOST_AGENTS = 200
MOST_LINKS = 2000
MOST_PRICE = 10**12
MOST_CHECKERS = 10**15
MOST_USERS = 10**15
MOST_STAGES = 1000
MOST_SOURCES = 10**12
MOST_VOTERS = 20_000  # up to here votes are counted


# ---- powers ----


def readable(text: str) -> None:
    try:
        text.encode("utf-8")
    except UnicodeEncodeError:
        raise argparse.ArgumentTypeError(f"not readable as text: {text!r}") from None


def link(text: str) -> tuple[str, str]:
    """Read ``a>b``: agent ``a`` writes to agent ``b``."""
    readable(text)
    a, sep, b = (x.strip() for x in text.partition(">"))
    if not (sep and a and b):
        raise argparse.ArgumentTypeError(f"write a link as FROM>TO, not {text!r}")
    return a, b


def agent(text: str) -> tuple[str, str]:
    """Read ``name=AB``, the powers of an agent."""
    readable(text)
    name, sep, powers = (x.strip() for x in text.partition("="))
    powers = powers.upper()
    if not name or (sep and not set(powers) <= set("ABC")):
        raise argparse.ArgumentTypeError(f"write an agent as NAME=POWERS with powers from A, B and C, not {text!r}")
    return name, powers


Fix = tuple[str, str, str]  # ("A", agent, ""), or ("untrusted", from, to)


def price(text: str) -> tuple[Fix, Fraction | None]:
    """Read ``A:name=3``, ``untrusted:a>b=2`` or ``private:a>b=no``."""
    what, _, cost = text.rpartition("=")
    kind, _, place = what.partition(":")
    kind = kind.strip()
    if kind in ("A", "B", "C") and place.strip():
        fix = (kind, place.strip(), "")
    elif kind in ("untrusted", "private"):
        fix = (kind, *link(place))
    else:
        raise argparse.ArgumentTypeError(f"write a price as A:AGENT=PRICE, untrusted:FROM>TO=PRICE or private:FROM>TO=PRICE, not {text!r}")
    return fix, None if cost.strip().lower() == "no" else share(cost)


def reach(start: set[str], links: set[tuple[str, str]]) -> set[str]:
    """All that can be reached from ``start``."""
    seen, todo = set(start), list(start)
    while todo:
        x = todo.pop()
        for a, b in links:
            if a == x and b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


def harm(powers: dict[str, str], links: set[tuple[str, str]], fixes: set[Fix]) -> set[str]:
    """The agents that act outside and get both untrusted content and private data after the fixes."""
    has = {k: {a for a, p in powers.items() if k in p and (k, a, "") not in fixes} for k in "ABC"}
    a = reach(has["A"], {x for x in links if ("untrusted", *x) not in fixes})
    b = reach(has["B"], {x for x in links if ("private", *x) not in fixes})
    return has["C"] & a & b


def strict_harm(powers: dict[str, str], links: set[tuple[str, str]], fixes: set[Fix]) -> bool:
    """Does somebody get both, and can private data go on from there to an agent that acts outside?"""
    has = {k: {a for a, p in powers.items() if k in p and (k, a, "") not in fixes} for k in "ABC"}
    left = {x for x in links if ("private", *x) not in fixes}
    both = reach(has["A"], {x for x in links if ("untrusted", *x) not in fixes}) & reach(has["B"], left)
    return any(reach({v}, left) & has["C"] for v in both)


def repair(has: dict[str, str], links: set[tuple[str, str]], cost: dict[Fix, Fraction | None], acts: set[str], strict: bool) -> tuple[Fraction, set[Fix]] | None:
    """A least cut of the doubled graph, with the agents ``acts`` in the place of C. If ``strict``, their power to act is not a step of the cut."""
    edges = [("start", "1" + a, cost["A", a, ""], ("A", a, "")) for a, p in has.items() if "A" in p]
    edges += [("2" + a, "stop", cost["B", a, ""], ("B", a, "")) for a, p in has.items() if "B" in p]
    edges += [("1" + a, "2" + a, None if strict else cost["C", a, ""], ("C", a, "")) for a in acts]
    for x, y in links:
        edges += [("1" + x, "1" + y, cost["untrusted", x, y], ("untrusted", x, y)), ("2" + y, "2" + x, cost["private", x, y], ("private", x, y))]
    return least_cut(sorted(edges, key=lambda e: e[3]))


def strict_repair(has: dict[str, str], links: set[tuple[str, str]], cost: dict[Fix, Fraction | None]) -> tuple[Fraction, set[Fix], bool] | None:
    """The cheapest repair of this kind: some agents stop acting outside, and a cut for the others. The last entry says if any agent stops."""
    outside = sorted(a for a, p in has.items() if "C" in p)
    can = [a for a in outside if cost["C", a, ""] is not None]
    sizes = range(len(can) + 1) if len(can) <= MOST_OUTSIDE else (0, len(can))
    best: tuple[Fraction, set[Fix], bool] | None = None
    for off in (set(c) for k in sizes for c in combinations(can, k)):
        still = set(outside) - off
        cut = repair(has, links, cost, {a for a in has if reach({a}, links) & still}, True)
        if cut is not None:
            value = cut[0] + sum((cost["C", a, ""] or Fraction(0) for a in off), Fraction(0))
            if best is None or value < best[0]:
                best = value, cut[1] | {("C", a, "") for a in off}, bool(off)
    return best


def least_cut(edges: list[tuple[str, str, Fraction | None, Fix]]) -> tuple[Fraction, set[Fix]] | None:
    """A cheapest set of steps that meets every path from ``start`` to ``stop``; ``None`` if every such set has a step without a price.
    The flow has the same size, so the two prove each other best."""
    lots = sum((c for *_, c, _ in edges if c is not None), Fraction(1))
    room: dict[str, dict[str, Fraction]] = {}
    for x, y, c, _ in edges:
        room.setdefault(x, {}).setdefault(y, Fraction(0))
        room.setdefault(y, {}).setdefault(x, Fraction(0))
        room[x][y] += lots if c is None else c
    flow = Fraction(0)
    while True:
        came: dict[str, str] = {"start": ""}
        todo = deque(["start"])
        while todo and "stop" not in came:
            x = todo.popleft()
            for y, r in room.get(x, {}).items():
                if r > 0 and y not in came:
                    came[y] = x
                    todo.append(y)
        if "stop" not in came:
            break
        way, y = [], "stop"
        while y != "start":
            way.append((came[y], y))
            y = came[y]
        more = min(room[x][y] for x, y in way)
        for x, y in way:
            room[x][y] -= more
            room[y][x] += more
        flow += more
        if flow >= lots:
            return None
    return flow, {f for x, y, _, f in edges if x in came and y not in came}


def money(x: Fraction) -> str:
    """A price, exact if it has a short form."""
    short = f"{float(x):.12g}"
    return short if Fraction(short) == x else f"about {float(x):.6g}"


def say(fix: Fix) -> str:
    kind, a, b = fix
    if kind == "untrusted":
        return f"let no untrusted content pass from {a} to {b}"
    if kind == "private":
        return f"let no private data pass from {a} to {b}"
    return {"A": f"let {a} read no untrusted input", "B": f"give {a} no private data", "C": f"do not let {a} act outside"}[kind]


def powers(agent: list[tuple[str, str]], link: list[tuple[str, str]] | None = None, price: list[tuple[Fix, Fraction | None]] | None = None, strict: bool = False,
           chat: bool = False, keep: list[tuple[str, str]] | None = None) -> Answer:
    has: dict[str, str] = {}
    need(len(agent) <= MOST_AGENTS and len(link or []) <= MOST_LINKS, f"at most {MOST_AGENTS} agents and {MOST_LINKS} links")
    for name, p in agent:
        need(name not in has, f"{name} is given twice")
        has[name] = p
    links = set(link or [])
    if chat:
        links |= {(x, y) for x in has for y in has if x != y}
        need(len(links) <= MOST_LINKS, f"--chat gives {len(links)} links, and at most {MOST_LINKS} are possible")
    for x in links:
        for y in x:
            need(y in has, f"no agent {y!r}; give it with --agent, also if it has no power")
    steps: set[Fix] = {(k, a, "") for a, p in has.items() for k in p} | {(k, x, y) for x, y in links for k in ("untrusted", "private")}
    cost: dict[Fix, Fraction | None] = {f: Fraction(1) for f in sorted(steps)}
    for fix, c in price or []:
        need(fix in steps, f"there is nothing to do such as: {say(fix)}")
        need(c is None or 0 <= c <= MOST_PRICE, f"a price is not negative, and at most {MOST_PRICE}")
        cost[fix] = c
    for name, p in keep or []:
        need(name in has, f"no agent {name!r}; give it with --agent")
        for k in p:
            need(k in has[name], f"{name} does not have the power {k}")
            need((k, name, "") not in {f for f, _ in price or []}, f"{name} keeps {k}, so this has no price")
            cost[k, name, ""] = None
    outside = {a for a, p in has.items() if "C" in p}
    acts = {a for a in has if reach({a}, links) & outside} if strict else outside
    model = {a: p.replace("C", "") + "C" * (a in acts) for a, p in has.items()}
    ans = Answer("Agents that read untrusted input (A), hold private data (B) or act outside (C) write to each other. Can they do harm together?")
    bad = harm(model, links, set())
    over = sorted(a for a, p in has.items() if len(set(p)) == 3)
    word = "can send towards the outside" if strict else "can act outside"
    others = any(k not in has[a] for a in bad for k in "AB")
    if not bad:
        ans.add("harm", 0, f"No. No agent that {word} gets both untrusted content and private data.", POWERS + ("strict_safe" if strict else "inherited_rule"))
    else:
        ans.add("harm", len(bad), f"Yes. {', '.join(sorted(bad))} {word} and get{'s' * (len(bad) == 1)} both untrusted content and private data{', some of it from others' * others}."
                + ("" if over else " No agent has all three powers itself, so a check of each agent alone finds nothing."), POWERS + "inherited_rule")
        if strict:
            found = strict_repair(has, links, cost)
            if found is None:
                ans.add("price", None, "This method finds no repair with the fixes that have a price. There may still be one.", None)
            else:
                value, fixes, off = found
                if strict_harm(has, links, fixes):
                    raise AssertionError("the cut is no repair")
                ans.add("price", float(value), f"A repair costs {money(value)}: " + "; ".join(say(f) for f in sorted(fixes)) + ". There may be a cheaper one.", POWERS + ("strict_cut_off" if off else "strict_cut"))
        else:
            cut = repair(has, links, cost, outside, False)
            if cut is None:
                ans.add("price", None, "No repair is possible with the fixes that have a price.", POWERS + "cut_iff")
            else:
                value, fixes = cut
                if harm(model, links, fixes):
                    raise AssertionError("the cut is no repair")
                ans.add("price", float(value), f"A cheapest repair costs {money(value)}: " + "; ".join(say(f) for f in sorted(fixes)) + ". That it is a repair can be seen from who still gets what.", POWERS + "marks_iff")
                ans.add("floor", float(value), f"No repair costs less: there are paths for the harm which together use up every price.", POWERS + "flow_bound")
    ans.assumes = ["Every link passes everything on, and all links are listed: also files, tickets and shared memories, both directions if one agent asks and the other answers, and links that were used earlier.",
                   "A fix does not clear what an agent has stored before."]
    if bad and not price and not keep:
        a, k = next((a, k) for k in "ABC" for a, p in has.items() if k in p)
        ans.assumes.insert(0, f"All fixes count the same, so the repair may take away what an agent needs for its work. For example, if {a} cannot do without {k}, add --keep '{a}={k}'."
                           + " A filter that cannot be built gets a price of =no, see --help." * bool(links))
    if strict:
        ans.assumes.append("An agent that untrusted content reaches is steered by the attacker, who chooses which private data it sends on.")
        ans.assumes.append("Not covered: plain data that pass a filter, such as an order number from a stranger, and make the next agent look up and send on the wrong data.")
    else:
        ans.assumes.append("What passes a filter for untrusted content does not depend on that content, not even in the choice of what is sent. A filter that only takes out instructions does not do this. "
                           "--strict drops it for the agent that sends, but not for the one that receives.")
    ans.assumes += ["The filters do not leak. A filter for private data holds also if the agent before it is steered by an attacker and tries to get around it.",
                    "Harm that needs no private data, such as deleted files, is not covered."]
    if bad:
        ans.assumes.append("To remove a link altogether is not tried, and can be much cheaper." if strict else
                           "To remove a link altogether is not tried. If that costs at least as much as each of the two filters on this link, it can halve the price at best. If it costs less, it can save more.")
    return ans


# ---- who-checks ----


def who_checks(agents: int, bad: int, vendors: int | None = None, whole: bool = False) -> Answer:
    need(1 <= agents <= MOST_CHECKERS and bad >= 1, f"give at least one agent, at most {MOST_CHECKERS}, and at least one that may be bad")
    if vendors is None:
        need(not whole, "--whole needs --vendors")
        ans = Answer(f"{agents} agents check each other, and any {bad} of them may be bad and lie. How many checks find them?")
        if agents < 2 * bad + 1:
            ans.add("fixed", None, f"No plan always finds them: it takes at least {2 * bad + 1} agents.", WHO + "needs")
        else:
            ans.add("fixed", agents * bad, f"If all checks are fixed in advance, {agents * bad} are needed and enough: let each agent check the next {bad} in a ring.", WHO + "ring_exact")
            ans.add("vote", 2 * agents * bad, f"To call an agent bad if most of its checkers say so takes {2 * agents * bad} checks.", WHO + "majority_iff")
    else:
        need(1 <= vendors <= agents, "each vendor needs an agent")
        if whole:
            need(bad == 1, "--whole is for one bad vendor")
            ans = Answer(f"{agents} agents from {vendors} vendors check each other. One vendor may be bad, with all its agents. How many checks find it?")
            if vendors < 3:
                ans.add("fixed", None, "No plan finds it with fewer than 3 vendors.", WHO + "whole_need")
            else:
                ans.add("fixed", vendors, f"{vendors} checks are needed and enough: one agent of each vendor checks one of the next vendor.", WHO + "whole_ring")
            ans.assumes = ["A bad vendor is bad with all its agents. If only some of them may be bad, leave out --whole."]
        else:
            ans = Answer(f"{agents} agents from {vendors} vendors check each other. Any agents of up to {bad} of the vendors may be bad. How many checks find them?")
            if vendors < 2 * bad + 1:
                ans.add("fixed", None, f"No plan always finds them: it takes at least {2 * bad + 1} vendors.", WHO + "some_needs")
            else:
                ans.add("fixed", agents * bad, f"If all checks are fixed in advance, {agents * bad} are needed and enough: each agent is checked from {bad} other vendors, and no two vendors check each other.", WHO + "some_ring")
    if not whole and (vendors or agents) >= 2 * bad + 1:
        turn, first = agents + bad - 1, (2 * bad + 1) * bad
        ans.add("in_turn", turn, f"If each check may depend on the reports so far, {turn} are needed and enough.", IN_TURN + "in_turn")
        ans.add("two_rounds", first + agents - (2 * bad + 1), f"Two rounds take at most {first + agents - (2 * bad + 1)}: {first} checks among {2 * bad + 1} agents, then one good agent checks the others.", IN_TURN + "two_rounds")
        ans.assumes.append("With checks in turn almost everything rests on one agent. If checkers make mistakes, the fixed plan is the more careful choice.")
    ans.assumes[:0] = ["A good checker is always right about the agent that it checks. A bad one says anything, and the bad ones may work together.",
                       "The number of bad ones is not larger than given. A larger number can stay unseen."]
    if vendors is None:
        ans.assumes.append("Agents that run the same model can be bad together. Then count vendors: --vendors.")
    return ans


# ---- committee ----


def seat(text: str) -> tuple[str, str]:
    """Read ``vendor/cloud``."""
    readable(text)
    v, sep, c = (x.strip() for x in text.partition("/"))
    if not (sep and v and c):
        raise argparse.ArgumentTypeError(f"write an agent as VENDOR/CLOUD, not {text!r}")
    return v, c


def cover(seats: list[tuple[str, str]]) -> tuple[tuple[str, ...], tuple[str, ...]] | None:
    """Up to three vendors and three clouds that hold all agents, if there are any."""
    makers = sorted({v for v, _ in seats})
    for vs in combinations(makers, min(3, len(makers))):
        clouds = sorted({c for v, c in seats if v not in vs})
        if len(clouds) <= 3:
            return vs, tuple(clouds)
    return None


def committee(vendors: int | None = None, clouds: int | None = None, agent: list[tuple[str, str]] | None = None) -> Answer:
    need((agent is None) != (vendors is None and clouds is None), "give --vendors and --clouds, or --agent for each agent of a committee")
    ans = Answer("A committee of agents approves actions. One model vendor and one cloud may fail together, and nobody knows which. How many agents does it need?")
    if agent is not None:
        out = cover(agent)
        if out is None:
            ans.add("works", 1, f"This committee of {len(agent)} works, with the rule: everybody has to sign, except possibly the agents of one vendor and those on one cloud.", COMMITTEE + "committee_iff")
        else:
            ans.add("works", 0, f"No rule works for this committee: the vendors {', '.join(out[0])}" + (f" and the clouds {', '.join(out[1])}" if out[1] else "") + " hold all agents.", COMMITTEE + "committee_iff")
    else:
        need(vendors is not None and clouds is not None and vendors >= 1 and clouds >= 1, "give both --vendors and --clouds")
        assert vendors is not None and clouds is not None
        small = min(vendors, clouds)
        if small <= 3:
            ans.add("enough", None, f"No number of agents is enough with {small} {'vendor' if vendors <= clouds else 'cloud'}{'s' * (small > 1)}. It takes four of each. No rule can both let the sound agents always approve something and never approve two actions that exclude each other.", COMMITTEE + ("three_vendors" if vendors <= 3 else "three_clouds"))
        else:
            size, low, high = LEAST_COMMITTEE.get(small, (7, "seven_needed", "seven_enough"))
            ans.add("enough", size, f"{size} agents are enough, on {small} vendors and {small} clouds with at most one agent for each pair" + (", if no two share a vendor or a cloud." if small >= 7 else "."), COMMITTEE + high)
            if vendors == clouds or small >= 7:
                ans.add("needed", size, f"At least {size} are needed.", COMMITTEE + low)
            else:
                ans.add("needed", 7, "At least 7 are needed, whatever the numbers of vendors and clouds.", COMMITTEE + "seven_needed")
            works = 3 * (vendors + clouds - 1) < vendors * clouds
            ans.add("count", int(works), f"With one agent for each of the {vendors * clouds} pairs, a plain count of signatures {'works' if works else 'does not work: the rule has to say which agents signed'}.", COMMITTEE + "equal_votes")
    ans.assumes = [
        "Vendors fail separately. Models that share data or methods can make the same mistake, and then count as one vendor.",
        "An approval must always stay possible without the failed agents, and two actions that exclude each other must never both be approved. If it does no harm to wait, let everybody sign: then nothing is approved without all sound agents, but a failure can block it.",
        "An action that all sound agents wrongly find good is not covered, and no trusted person or log settles conflicts.",
    ]
    return ans


# ---- sources ----


def sources(sources: int, poisoned: int, good: int, facts: int = 2, mistakes: Fraction = Fraction(0), error: Fraction = Fraction(1, 20), read: Fraction | None = None) -> Answer:
    n, t, s, k = sources, poisoned, good, facts
    need(t >= 0 and s >= 0 and k >= 1 and 1 <= n <= MOST_SOURCES, f"give the number of sources, at most {MOST_SOURCES}, of good and poisoned ones, and of facts")
    need(k * s + t <= n, "the good sources for all facts and the poisoned ones are different, and are more than all sources together")
    need(0 <= mistakes < 1, "--mistakes is a share below 1")
    need(0 < error < 1, "--error is a chance between 0 and 1")
    need(read is None or 0 < read < 1, "--read is a share between 0 and 1")
    ans = Answer(f"An AI reads some of {n} sources in each run, and up to {t} of them are poisoned. Its answer needs {k} fact{'s' * (k > 1)}, and {s} good sources have each. How many runs make it safe?")
    ans.assumes = [
        "The poisoned sources are fixed before the runs are drawn, and the draw is secret.",
        "A run that reads no poisoned source and makes no mistake says nothing false, and it gives the true answer if it has read a good source for each fact.",
        "Mistakes are independent from run to run. A mistake that comes back with the same source, and each copy of a poisoned source, counts as poison.",
        "The numbers of poisoned and good sources are guesses. With more poison than that a false answer can be accepted without any sign.",
    ]
    if s <= t:
        ans.add("runs", None, f"Nothing here helps if the poisoned sources are as many as the good ones for a fact ({s}).", None)
        return ans

    def rates(u: Decimal) -> tuple[Decimal, Decimal]:
        m = dec(mistakes)
        return m * u**t, (1 - m) * u ** (2 * t) * (1 - u**s) ** (k - 1) * (1 - u ** (s - t))

    def gap(skip: Fraction) -> Decimal:
        low, high = rates(dec(skip))
        return high - low

    tried = [Fraction(i, 1000) for i in range(1, 1000)] + [1 - Fraction(i, 10**j) for j in range(4, len(str(n)) + 3) for i in range(10, 100)]
    skip = max(tried, key=gap) if read is None else 1 - read
    low, high = rates(dec(skip))
    if high - low <= SLACK:
        ans.add("runs", None, "With these numbers the theorem gives no number of runs. Try another --read.", SOURCES + "enough_runs")
        return ans
    # the logarithm of the number of sets of t sources; t (ln (n / t) + 1) is never smaller
    sets = Decimal(math.comb(n, t)).ln() if t <= 1000 else t * ((Decimal(n) / t).ln() + 1)
    runs = up(2 * (sets - dec(error).ln()) / (high - low) ** 2)
    left = int(runs * (low + high) / 2)
    ans.add("read", float(1 - skip), f"Each run reads each source with a chance of {pct(float(1 - skip))}, about {float(n * (1 - skip)):.0f} sources" + (", the best of the shares that were tried." if read is None else "."), None)
    ans.add("runs", runs, f"{runs} runs are enough: a false answer is accepted with a chance of at most {pct(float(error))}, and the true one is missed with a chance of at most {pct(float(error))}.", SOURCES + "enough_runs")
    ans.add("left", left, f"The rule: accept an answer if, whatever {t} sources are left out, more than {left} of the runs that did not read them gave it.", SOURCES + "rule_safe")
    ans.add("quick", left, f"A quick test that is safe but stricter: count the runs with this answer, and take away all of them that read the {t} sources that they read most often. More than {left} must be left.", SOURCES + "quick_rule")
    if k == 2 and 2 * s <= n and t >= 1:
        pairs = -(-n * (n + t + 1 - 2 * s) // (2 * (s - t)))
        ans.add("pairs", pairs, f"For comparison: with two sources in each run and no mistakes, a plan that always works needs at least {pairs} runs.", SOURCES + "pairs_floor")
    return ans


# ---- looks ----


def slip(a: list[int], start: list[int] | None = None) -> tuple[bool | None, int, int]:
    """Follow the half rule, the first agent among equals, until the waits repeat. Does every agent get its look in time? If not: after how many slots which one does not."""
    waits, seen = tuple(start or [1] * len(a)), set()
    for t in range(min(MOST_SLOTS, 4_000_000 // len(a))):
        for i, (w, x) in enumerate(zip(waits, a, strict=True)):
            if w > x:
                return False, t, i
        if waits in seen:
            return True, t, 0
        seen.add(waits)
        i = half_next(a, list(waits))
        waits = tuple(1 if j == i else min(w + 1, x + 1) for j, (w, x) in enumerate(zip(waits, a, strict=True)))
    return None, MOST_SLOTS, 0


def follow(a: list[int]) -> bool | None:
    return slip(a)[0]


def crowded(a: list[int], waits: list[int]) -> bool:
    """Are more agents due within some number of slots than there are slots?"""
    due = sorted(x - w + 1 for w, x in zip(waits, a, strict=True))
    return any(d <= i for i, d in enumerate(due))


def half_next(a: list[int], waits: list[int]) -> int | None:
    ready = [i for i, (w, x) in enumerate(zip(waits, a, strict=True)) if x <= 2 * w]
    return min(ready, key=lambda i: (a[i] - waits[i], i)) if ready else None


def looks(interval: list[int], waits: list[int] | None = None) -> Answer:
    need(len(interval) <= MOST_AGENTS, f"at most {MOST_AGENTS} agents")
    need(all(x >= 1 for x in interval), "an interval has at least one slot")
    need(waits is None or len(waits) == len(interval), "give one wait for each interval")
    need(waits is None or all(w >= 1 for w in waits), "a wait is at least 1, for an agent that was looked at in the last slot")
    load = sum((Fraction(1, x) for x in interval), Fraction(0))
    ans = Answer(f"One person looks at {len(interval)} agents, one in each slot. Can they keep up?")
    ans.add("load", float(load), f"The looks take at least {pct(float(load))} of the person's time.", None)
    if load > 1:
        ans.add("possible", 0, "No order of looks is enough: this is more than all the time.", LOOKS + "overload")
    elif len(interval) >= 3 and sorted(interval)[:2] == [2, 3]:
        ans.add("possible", 0, "No order of looks is enough: with intervals of 2 and 3 there is no room for a third agent.", LOOKS + "two_three")
    elif waits is not None:
        late = [j + 1 for j, (w, x) in enumerate(zip(waits, interval, strict=True)) if w > x]
        works, t, i = slip(interval, waits)
        if late:
            ans.add("possible", 0, f"Not any more. Too late already: {', '.join(map(str, late))}.", None)
        elif works:
            ans.add("possible", 1, "Yes. From these waits the half rule keeps every interval, with the first agent among equals: leave each agent alone until half of its interval is over, and among the others take the one with the nearest deadline. "
                    "This was followed slot by slot until the waits repeat.", None)
        elif crowded(interval, waits):
            ans.add("possible", 0, "No. From these waits some agent slips whatever the person does: too many are due at the same time.", None)
        elif works is False:
            ans.add("possible", None, f"Not settled. From these waits the half rule lets agent {i + 1} slip after {t} slots. Another order may work.", None)
        else:
            ans.add("possible", None, "Not settled. The half rule was followed for too short a time to tell.", None)
        if load <= Fraction(1, 2):
            ans.add("fresh", 1, "If all agents had just been looked at, the half rule would be safe, since the looks take at most 50% of the time. For other waits this theorem says nothing.", LOOKS + "half_rule")
    elif load <= Fraction(1, 2):
        ans.add("possible", 1, "Yes. Leave each agent alone until half of its interval is over, and among the others take the one with the nearest deadline.", LOOKS + "half_rule")
        if load <= Fraction(1, 4):
            ans.add("simple", 1, "A simpler order is safe too: always the agent with the largest wait divided by its interval.", LOOKS + "relative_wait")
    else:
        works = follow(interval)
        if works:
            ans.add("possible", 1, "Yes, by the half rule with the first agent among equals. The theorem ends at 50%; this was followed slot by slot until the waits repeat.", None)
        elif load <= Fraction(5, 6):
            ans.add("possible", 1, "Yes, some order works, as for every load up to 5/6 (Kawamura 2024, not proved in the atlas). This script does not find it: the half rule "
                    + ("with the first agent among equals fails for these." if works is False else "was followed for too short a time to tell."), None)
        else:
            ans.add("possible", None, "Not settled. Above 50% no rule here is safe in general, and the half rule " + ("with the first agent among equals fails for these. Another order may work." if works is False else "was followed for too short a time to tell."), None)
    if waits is not None:
        n = half_next(interval, waits)
        ans.add("next", None if n is None else n + 1, "By the half rule nobody needs a look now, so the slot is free." if n is None else f"By the half rule, look at agent {n + 1} now.", None)
    ans.add("habits", 0, "Do not sort many agents by deadline alone or by waiting time alone: both can let one slip although there is plenty of time.", LOOKS + "habits_fail")
    ans.assumes = ["A look takes one slot for every agent, and switching costs nothing.", "The intervals are known, and an agent that gets into trouble earlier is not covered.",
                   "The group of agents stays the same" + ("." if waits is not None else ", and at the start all have just been looked at. For another start give --waits.")]
    return ans


# ---- amendments ----


def amendments(voters: int, yes: int, steps: int | None = None) -> Answer:
    need(voters >= 1 and 0 <= yes <= voters, "--yes is a number of voters")
    need(steps is None or steps >= 1, "--steps is at least 1")
    q = voters - yes
    ans = Answer(f"A charter is amended again and again. Each time at least {yes} of {voters} voters like the new version better than the last one. How far can this lead?")
    if q == 0:
        ans.add("all", None, "Nowhere: nobody ever likes an older version better.", DRIFT + "one_by_one_max")
    else:
        k = -(-voters // q)
        ans.add("all", k, f"After {k} amendment{'s' * (k > 1)} all {voters} voters can like the first version better than the present one. After fewer they cannot all.", DRIFT + "one_by_one")
        if steps is not None:
            ans.add("after", min(voters, steps * q), f"After {steps} amendment{'s' * (steps > 1)} up to {min(voters, steps * q)} of {voters} voters can like the first version better, and no more.", DRIFT + "one_by_one_max")
        if q < voters:
            ans.add("guard", q, f"If each new version must also win such a vote against the first one, at most {q} voters like the first one better, for ever. This protects the first version only, and not a later one that is better.", DRIFT + "drift_le")
    ans.assumes = ["The voters stay the same, vote truly, and do not change their minds.", "This is what the votes do not exclude. How likely it is depends on what the voters want.",
                   "It is about preferences for a text, and not about whether an AI system follows the text."]
    return ans


# ---- followers ----


def counted(right: float, alone: int, follow: list[int], model: list[float]) -> float:
    """The chance that more than half of all votes are right, by adding up all cases."""
    if right == 1:
        chances = [0.0] * alone + [1.0]
    else:
        chances = [math.exp(math.lgamma(alone + 1) - math.lgamma(k + 1) - math.lgamma(alone - k + 1) + k * math.log(right) + (alone - k) * math.log1p(-right)) for k in range(alone + 1)]
    tail = [0.0] * (alone + 2)  # the chance that at least k of those who judge alone are right
    for k in range(alone, -1, -1):
        tail[k] = tail[k + 1] + chances[k]
    total, out = alone + sum(follow), 0.0
    for case in product((True, False), repeat=len(follow)):
        votes = sum(d for d, ok in zip(follow, case, strict=True) if ok)
        out += math.prod(q if ok else 1 - q for q, ok in zip(model, case, strict=True)) * tail[min(alone + 1, max(0, total // 2 + 1 - votes))]
    return min(1.0, out)


def followers(right: Fraction, alone: int | None = None, follow: list[int] | None = None, model: list[Fraction] | None = None) -> Answer:
    need(Fraction(1, 2) < right <= 1, "--right is above 1/2, or a large vote has no wisdom to lose")
    need((alone is None) == (follow is None), "give --alone and --follow together")
    limit = (2 * right - 1) / (2 * right)
    ans = Answer(f"People who judge alone are right in {pct(float(right))} of the cases, and other voters follow an AI model. How many may?")
    ans.add("limit", float(limit), f"The limit is {pct(float(limit))} of all voters, about 1 in {float(round(1 / limit, 1)):g}. Below it a very large vote is almost surely right, even if every model is wrong. Above it, with one model, it is only as good as the model.", FOLLOWERS + "share")
    if alone is not None and follow is not None:
        need(alone >= 1 and all(d >= 0 for d in follow), "give at least one person who judges alone")
        q = model or []
        need(len(q) in (0, 1, len(follow)), "give one --model for all models, or one for each")
        need(all(0 <= x <= 1 for x in q), "--model is a share")
        q = q * len(follow) if len(q) == 1 else q
        total, edge = sum(follow), alone * (2 * right - 1)
        slip = (-2 * dec(alone * (Fraction(1, 2) - right) + Fraction(total, 2)) ** 2 / alone).exp()
        ans.add("most", math.floor(edge), f"For {alone} people who judge alone the limit is {math.floor(edge)} followers, of all models together. Here there are {total}.", FOLLOWERS + "share")
        if total <= edge:
            ans.add("wrong", at_most(slip), f"The majority is wrong with a chance of at most {pct(at_most(slip))}, whatever the models say.", FOLLOWERS + "few_followers")
        elif q and len(follow) == 1:
            ans.add("off", at_most(slip), f"The majority is right in {pct(float(q[0]))} of the cases, like the model, up to {pct(at_most(slip))}." + (" So near the limit this says little for a vote of this size." if slip > Decimal("0.1") else ""), FOLLOWERS + "one_model")
        elif q:
            both = math.prod((1 - x for x in q), start=Fraction(1))
            ans.add("wrong_at_least", at_least(dec(both) * (1 - slip)), f"The majority is wrong with a chance of at least {pct(at_least(dec(both) * (1 - slip)))}, since all models can be wrong at once.", FOLLOWERS + "all_models_wrong")
        if q:
            margin = alone * (right - Fraction(1, 2)) + sum((d * (x - Fraction(1, 2)) for d, x in zip(follow, q, strict=True)), Fraction(0))
            if margin >= 0:
                bound = (-2 * dec(margin) ** 2 / (alone + sum(d * d for d in follow))).exp()
                ans.add("wrong_at_most", at_most(bound), f"By the sizes of the groups, the majority is wrong with a chance of at most {pct(at_most(bound))}.", FOLLOWERS + "majority")
        if q and total + alone <= MOST_VOTERS and len(follow) <= 10:
            exact = counted(float(right), alone, follow, [float(x) for x in q])
            ans.add("counted", exact, f"Counted for these numbers of voters, the majority is right in {100 * exact:.1f}% of the cases.", None)
    ans.assumes = ["People who judge alone are independent of each other and of the models, and the models of each other. Models that share data fail together.",
                   "Followers copy their model without a look. The question has two answers, and a tie counts as wrong."]
    return ans


# ---- logs ----


def logs(safe: Fraction, unsafe: Fraction, missing: Fraction | None = None, error: Fraction = Fraction(1, 20)) -> Answer:
    need(0 <= safe < unsafe <= 1, "--safe is below --unsafe, and both are shares")
    need(safe < 1 and 0 < error < 1, "--error is a chance between 0 and 1")
    need(missing is None or 0 <= missing < 1, "--missing is a share below 1")
    limit = (unsafe - safe) / (1 - safe)
    ans = Answer(f"An audit reads logs to tell a system that fails in {pct(float(safe))} of its uses from one that fails in {pct(float(unsafe))}. How many logs may be missing?")
    ans.add("limit", float(limit), f"Fewer than {pct(float(limit))}. From there on an unsafe lab can hide its failures and look exactly like an honest one, however many logs there are, unless somebody looks into the gaps.", LOGS + "invisible_iff")
    if missing is not None:
        gap = unsafe - safe - missing * (1 - safe)
        if gap <= 0:
            inside = safe + (unsafe - safe) / missing
            ans.add("runs", None, f"With {pct(float(missing))} missing no number of logs helps, as long as nobody looks into the gaps.", LOGS + "same_verdict")
            ans.add("inside", float(inside), f"A look into the gaps does: an unsafe lab that hides perfectly has {pct(float(inside))} failures among its missing logs, and an honest one {pct(float(safe))}.", LOGS + "gaps_tell")
        else:
            level = (safe + (unsafe - missing) / (1 - missing)) / 2
            enough = up(16 * dec(unsafe) * -dec(error).ln() / dec(gap) ** 2)
            ans.add("enough", enough, f"With at most {pct(float(missing))} missing, {enough} logs are enough for both errors at {pct(float(error))}, whatever the lab hides.", LOGS + "rule_works")
            digits = next((k for k in range(6, 17) if Fraction(f"{100 * float(level):.{k}g}") > 100 * safe), 17)
            ans.add("level", float(level), f"The rule: raise the alarm if more than {100 * float(level):.{digits}g}% of the logs that are shown are failures, and count a lab with more missing logs as failed.", LOGS + "rule_works")
            if safe > 0:
                ratio = dec((1 - error) ** 2 / error)
                growth = 1 + dec(gap**2 / ((1 - missing) * safe * (1 - safe)))
                needed = down(ratio.ln() / growth.ln()) if ratio > 1 else 0
                ans.add("needed", needed, f"No rule does it with fewer than {needed} logs, if an honest lab loses each log with a chance of {pct(float(missing))}. This floor is far from sharp.", LOGS + "needs_many")
    ans.assumes = ["A missing log is seen as missing, and logs that are shown are true.", "Uses are independent, and a log says without error whether the use was a failure.",
                   "An honest lab loses logs without regard to what they say."]
    if missing is not None:
        ans.assumes.append("--missing is a limit that an honest lab stays below, and not its average loss. With thousands of logs, a lab that loses 1% on average is above 1% about half of the time, so set the limit clearly higher.")
    return ans


# ---- pairs ----


def preference(text: str) -> tuple[str, str, Fraction]:
    """Read ``a>b=60%``: this share prefers ``a`` to ``b``."""
    who, sep, value = text.rpartition("=")
    a, b = link(who)
    if not sep or a == b:
        raise argparse.ArgumentTypeError(f"write a comparison as ONE>OTHER=SHARE, not {text!r}")
    return a, b, share(value)


def reachable(m: dict[tuple[str, str], Decimal], names: list[str], a: str) -> set[str]:
    """The answers that ``a`` reaches by walks with a positive running total."""
    best = {a: Decimal(0)}
    for _ in range(len(names) + 1):
        old = dict(best)
        for (i, j), x in m.items():
            if i in old and old[i] + x > SLACK and old[i] + x > best.get(j, Decimal(-1)) + SLACK:
                best[j] = old[i] + x
        if best == old:
            return set(best)
    return set(names)  # the total grows for ever along some circle, so everything can be reached


def tree(m: dict[tuple[str, str], Decimal], names: list[str], a: str) -> dict[str, str] | None:
    """A tree of comparisons from ``a`` with positive running totals: each answer with the one before it."""
    dead: set[frozenset[tuple[str, Decimal]]] = set()

    def grow(total: dict[str, Decimal], parent: dict[str, str]) -> dict[str, str] | None:
        if len(total) == len(names):
            return parent
        key = frozenset(total.items())
        if key in dead:
            return None
        for i in total:
            for j in names:
                if j not in total and total[i] + m[i, j] > SLACK:
                    done = grow({**total, j: total[i] + m[i, j]}, {**parent, j: i})
                    if done is not None:
                        return done
        dead.add(key)
        return None

    return grow({a: Decimal(0)}, {})


def pairs(prefer: list[tuple[str, str, Fraction]]) -> Answer:
    p: dict[tuple[str, str], Fraction] = {}
    for a, b, x in prefer:
        need((a, b) not in p, f"{a} and {b} are compared twice")
        need(0 < x < 1, "a share is above 0 and below 1, or no scores fit it")
        need(x == Fraction(1, 2) or abs(x - Fraction(1, 2)) > Fraction(1, 10**12), "a share is too close to 50%; write 50%")
        p[a, b], p[b, a] = x, 1 - x
    names = sorted({a for a, _ in p})
    for a, b in combinations(names, 2):
        need((a, b) in p, f"no comparison of {a} and {b}; every pair is needed")
    m = {k: dec(x).ln() - dec(1 - x).ln() for k, x in p.items()}
    ans = Answer(f"People compare {len(names)} answers two at a time, and somebody chooses how often each pair is shown. Which answers can that put first?")
    exact = len(names) <= MOST_ANSWERS
    if exact:
        found = {a: tree(m, names, a) for a in names}
        top = [a for a in names if found[a] is not None]
    else:
        top = [a for a in names if reachable(m, names, a) == set(names)]
    never = [a for a in names if a not in top]
    if exact:
        ans.add("can", len(top), (f"Any of these can be made the single first one: {', '.join(top)}." if len(top) > 1 else f"Only {top[0]} can be the single first one, so the choice of pairs does not matter." if top
                else "No answer can be the single first one."), PAIRS + "canTop_iff")
    else:
        ans.add("can", len(top), f"These pass the cheap check and may come first: {', '.join(top) or 'none'}. The check does not show that they can.", PAIRS + "canTop_walk")
    if never:
        ans.add("never", len(never), f"Never first, however the pairs are chosen: {', '.join(never)}.", PAIRS + ("canTop_iff" if exact else "canTop_walk"))
    best = [a for a in names if all(p[a, b] > Fraction(1, 2) for b in names if b != a)]
    if exact and best and len(top) > 1:
        ans.add("displaced", 1, f"{best[0]} beats every other answer in the direct comparison, and can still be displaced.", PAIRS + "canTop_iff")
    ans.assumes = ["A model with one score for each answer is fitted (Bradley and Terry), as in a leaderboard. A neural reward model is not covered.",
                   "The shares are exact, without sampling noise, and each pair is shown at least a little.", "Nobody votes falsely. Whoever chooses the pairs knows the shares."]
    return ans


# ---- release ----


def plain(x: float) -> str:
    return f"{x:,.0f}" if x >= 1000 else f"{x:.3g}"


def expected(plan: list[int], q: float, p: float) -> float:
    """The expected number of failures if each user meets one with chance ``p``."""
    total, before = 0.0, 0
    for now in plan:
        chance = 1.0 if before == 0 else 0.0 if q * p >= 1 else math.exp(before * math.log1p(-q * p))
        total += (now - before) * p * chance
        before = now
    return total


def worst(plan: list[int], q: float, most: float) -> float:
    """The largest expected number of failures, looked for on a fine grid of failure rates."""
    low = most / (10 * plan[-1])
    grid = [most * (low / most) ** (i / 4000) for i in range(4001)]
    return max(expected(plan, q, p) for p in grid)


def release(users: int, stages: int | None = None, most: Fraction = Fraction(1), report: Fraction = Fraction(1), plan: list[int] | None = None) -> Answer:
    need(1 <= users <= MOST_USERS, f"--users is at least 1 and at most {MOST_USERS}")
    need(stages is None or stages <= MOST_STAGES, f"--stages is at most {MOST_STAGES}")
    need(0 < most <= 1 and 0 < report <= 1, "--worst-rate and --report are shares above 0")
    need((stages is None) != (plan is None), "give --stages or --plan")
    q, top = float(report), float(most)
    ans = Answer(f"A release grows to {users} users in stages and stops at the first report of a harmful failure. Which steps keep the number of failures small?")
    if plan is not None:
        need(all(a <= b for a, b in zip([0, *plan], plan, strict=False)) and plan[0] >= 1 and plan[-1] == users, "--plan gives the users after each stage, never fewer, and ends with all users")
        ans.add("worst", worst(plan, q, top), f"This plan expects up to {plain(worst(plan, q, top))} failures, for the worst failure rate.", None)
        ans.add("first", at_least(dec(plan[0] * most)), f"The first stage alone costs up to {plain(float(plan[0] * most))}: a stage that is a share of all users gets dearer with their number.", RELEASE + "fixed_shares")
    count = stages if stages is not None else len(plan or [])
    need(count >= 1, "--stages is at least 1")
    if count == 1:
        ans.add("bound", float(users * most), f"In one stage it is up to {plain(float(users * most))}.", RELEASE + "fixed_shares")
    else:
        def bound(k: int, g: int) -> float:
            return k * top + (g - 1) * (1 / math.log(g) + math.exp(-1)) / q

        def first(g: int) -> int:
            return max(1, -(-users // g ** (count - 1)))

        factors = set(range(2, 2001)) | {max(2, math.ceil(users ** (i / 400))) for i in range(401)}
        g = min(factors, key=lambda g: (bound(first(g), g), g))
        k = first(g)
        steps = [min(users, k * g**i) for i in range(count)]
        ans.add("factor", g, f"A simple plan with {count} stages: start with {k} user{'s' * (k > 1)} and multiply by {g}, so " + ", ".join(map(str, steps)) + ".", RELEASE + "steady_growth")
        ans.add("bound", bound(k, g), f"It expects at most {bound(k, g) * (1 + 1e-9) + 0.05:.1f} failures, for every failure rate.", RELEASE + "steady_growth")
        ans.add("simple_worst", worst(steps, q, top), f"Counted for many failure rates, it is up to {plain(worst(steps, q, top))}.", None)
        low, high = 0.0, float(users * most)
        for _ in range(200):
            v = (low + high) / 2
            enough = math.log(max(v / top + 1, 1 / (q * top))) + (count - 1) * math.log1p(math.e * q * v) >= math.log(users + 1)
            low, high = (low, v) if enough else (v, high)
        ans.add("floor", low * (1 - 1e-9), f"No plan with {count} stages has a worst case below {math.floor(low * 10 * (1 - 1e-9)) / 10:g}.", RELEASE + "few_stages")
    ans.assumes = ["All reports of a stage are in before the next one starts. Late reports can make it many times worse.", "Users are alike, every report is true, and the first one stops the release.",
                   f"Each user meets the failure with the same unknown chance, at most {pct(float(most))}, and reports it with the chance {pct(float(report))}.",
                   "This is for failures that can be counted and borne. If one is a catastrophe, no plan here is good enough."]
    return ans


def parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Teams of agents, votes, logs and releases: ten questions, with the theorem where there is one.", epilog="Rates can be written as 0.01, 1%% or 1/100.")
    sub = p.add_subparsers(dest="question", required=True)

    def ask(name: str, text: str) -> argparse.ArgumentParser:
        q = sub.add_parser(name, help=text)
        q.add_argument("--json", action="store_true", help="print JSON")
        return q

    q = ask("powers", "agents with dangerous powers that write to each other")
    q.add_argument("--agent", type=agent, action="append", required=True, metavar="NAME=POWERS", help="A reads untrusted input, B holds private data, C acts outside; for example mail=A; repeat it")
    q.add_argument("--link", type=link, action="append", metavar="FROM>TO", help="one agent writes to another; give both directions if the other one answers; quote it, as in 'mail>desk'; repeat it")
    q.add_argument("--price", type=price, action="append", metavar="FIX=PRICE", help="'untrusted:FROM>TO=2', 'private:FROM>TO=2', 'C:AGENT=5', or =no if it cannot be done (default 1 each)")
    q.add_argument("--chat", action="store_true", help="all agents write to each other, as in a group chat or through one orchestrator")
    q.add_argument("--keep", type=agent, action="append", metavar="NAME=POWERS", help="powers that an agent cannot do without; for example mail=A; repeat it")
    q.add_argument("--strict", action="store_true", help="an agent that untrusted content reaches is steered by the attacker, who chooses what it sends on")

    q = ask("who-checks", "agents that check each other, of which some lie")
    q.add_argument("--agents", type=int, required=True, help="number of agents")
    q.add_argument("--bad", type=int, required=True, help="most agents that may be bad, or with --vendors most vendors")
    q.add_argument("--vendors", type=int, help="number of vendors; agents of one vendor may be bad together")
    q.add_argument("--whole", action="store_true", help="a bad vendor is bad with all its agents")

    q = ask("committee", "a committee of agents, if a vendor and a cloud can fail together")
    q.add_argument("--vendors", type=int, help="number of model vendors")
    q.add_argument("--clouds", type=int, help="number of clouds")
    q.add_argument("--agent", type=seat, action="append", metavar="VENDOR/CLOUD", help="instead: check a committee, one --agent for each")

    q = ask("sources", "answers from sources that may be poisoned")
    q.add_argument("--sources", type=int, required=True, help="number of sources")
    q.add_argument("--poisoned", type=int, required=True, help="most of them that are poisoned")
    q.add_argument("--good", type=int, required=True, help="number of good sources for each fact")
    q.add_argument("--facts", type=int, default=2, help="number of facts that the answer needs (default 2)")
    q.add_argument("--mistakes", type=share, default=Fraction(0), help="chance that a run without poison makes a mistake (default 0)")
    q.add_argument("--error", type=share, default=Fraction(1, 20), help="the chance of each error to stay below (default 5%%)")
    q.add_argument("--read", type=share, help="chance that a run reads a given source (default: the best one that is tried)")

    q = ask("looks", "one person who oversees several agents")
    q.add_argument("--interval", type=int, nargs="+", required=True, metavar="SLOTS", help="for each agent: it must be looked at at least once in so many slots")
    q.add_argument("--waits", type=int, nargs="+", metavar="SLOTS", help="for each agent: slots since the last look, 1 for the last slot; tells if they can keep up from there and whom to look at now")

    q = ask("amendments", "a charter that is amended by votes")
    q.add_argument("--voters", type=int, required=True, help="number of voters")
    q.add_argument("--yes", type=int, required=True, help="least number of voters who like the new version better, in each vote")
    q.add_argument("--steps", type=int, help="number of amendments")

    q = ask("followers", "voters who follow an AI model")
    q.add_argument("--right", type=share, required=True, help="how often a person who judges alone is right")
    q.add_argument("--alone", type=int, help="number of people who judge alone")
    q.add_argument("--follow", type=int, nargs="+", metavar="NUMBER", help="number of followers of each model")
    q.add_argument("--model", type=share, nargs="+", metavar="RATE", help="how often each model is right")

    q = ask("logs", "an audit with missing logs")
    q.add_argument("--safe", type=share, required=True, help="share of failures of a system that should pass")
    q.add_argument("--unsafe", type=share, required=True, help="share of failures of a system that should not")
    q.add_argument("--missing", type=share, help="limit for the share of missing logs, above what an honest lab loses on average")
    q.add_argument("--error", type=share, default=Fraction(1, 20), help="the chance of each error to stay below (default 5%%)")

    q = ask("pairs", "answers that people compare two at a time")
    q.add_argument("--prefer", type=preference, action="append", required=True, metavar="ONE>OTHER=SHARE", help="share of people who prefer one answer to another, for each pair; quote it, as in 'x>y=60%%'")

    q = ask("release", "a release that grows in stages")
    q.add_argument("--users", type=int, required=True, help="number of users in the end")
    q.add_argument("--stages", type=int, help="number of stages: find a plan")
    q.add_argument("--plan", type=int, nargs="+", metavar="USERS", help="instead: users in total after each stage of your plan")
    q.add_argument("--worst-rate", dest="most", type=share, default=Fraction(1), help="highest chance that a user meets the failure (default 100%%)")
    q.add_argument("--report", type=share, default=Fraction(1), help="chance that a failure is reported (default 100%%)")
    return p


def main(argv: list[str] | None = None) -> int:
    args = vars(parser().parse_args(argv))
    ask = {"powers": powers, "who-checks": who_checks, "committee": committee, "sources": sources, "looks": looks, "amendments": amendments,
           "followers": followers, "logs": logs, "pairs": pairs, "release": release}[args.pop("question")]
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

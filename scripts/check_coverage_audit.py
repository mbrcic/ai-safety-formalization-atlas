"""Check the source-coverage audit's tables against its own totals.

The audit grades every printed statement of each source it covers on two axes. Its numbers
are quoted in commit messages and in a published artifact, so they have to be
mechanically checkable rather than hand-counted — an earlier revision published a
grand total no consistent counting of its own rows could reach.

Counting convention (also stated in the document):
  * a row is counted in exactly one column;
  * `Beyond` rows are those whose Coverage cell is a dash — they record something
    the atlas proves that the source does not state, so there is no printed
    statement to grade;
  * a row covering a printed statement is counted under Yes/Partial/No even when
    its Scope verdict is `Beyond`.

Also verifies that every backticked Lean declaration named in the Atlas column
exists in the pinned public API or in an Examples module.
"""

from __future__ import annotations

import collections
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "docs" / "provenance" / "source-coverage-audit.md"
PUBLIC_API = ROOT / "docs" / "status" / "public-api.txt"

SECTION_RE = re.compile(r"^## (\d+)\. (.+)$")
# The bold per-section tallies a reader actually sees, e.g. "**9 Yes, 0 Partial, 0 No.**"
SUMMARY_RE = re.compile(
    r"\*\*(\d+) Yes\s*[,/]\s*(\d+) Partial\s*[,/]\s*(\d+) No"
    r"(?:\s*[,/]\s*(\d+) Beyond)?"
)
# Backticked names whose head component belongs to a dependency, not the atlas.
CAMEL_CASE = re.compile(r"^[A-Z][A-Za-z0-9']*[a-z][A-Z][A-Za-z0-9']*$")
# Backticked names whose head component belongs to a dependency, not the atlas.
EXTERNAL_ROOTS = {
    "Set", "Finset", "Nat", "Real", "Function", "Equiv", "PMF", "ZMod", "Measure",
    "Fin", "Prod", "Bool", "Classical", "ENNReal", "Filter", "Fintype", "Mathlib",
    "MeasureTheory", "ProbabilityTheory", "PFR", "GaloisField", "IsUniform",
    "CondIndepFun", "IndepFun", "SimpleGraph", "FiniteRange",
    "IsProbabilityMeasure", "IsZeroOrProbabilityMeasure", "LinearOrder",
    # d-separation and Ville's inequality are vendored from Causalean under its
    # own module names; see vendor/Causalean/PROVENANCE.md.
    "Causalean",
    # Isserlis' theorem, vendored from ELU; see vendor/ELU/PROVENANCE.md.
    "ELU",
}
# Mathlib names that are lowercase-initial, so the "looks like an atlas
# declaration" heuristic below would otherwise flag them.
EXTERNAL_LOWERCASE = {"sInf", "sSup", "iInf", "iSup", "uniformOn", "binEntropy"}
# A backticked token is treated as a declaration name only if it looks like one:
# an identifier with an underscore or an internal capital, and not a known piece
# of notation or a Mathlib/PFR name the atlas does not own.
_UNUSED_LOOKS_LIKE_DECL = re.compile(r"^(?:[A-Za-z][A-Za-z0-9']*\.)*[A-Za-z][A-Za-z0-9']*(?:_[A-Za-z0-9_']+|[a-z][A-Z][A-Za-z0-9_']*)$")
TOTALS_ROW_RE = re.compile(r"^\| ([^|]+?) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$")
GRAND_RE = re.compile(r"^\| \*\*total\*\* \| \*\*(\d+)\*\* \| \*\*(\d+)\*\* \| \*\*(\d+)\*\* \| \*\*(\d+)\*\* \|$")


def strip_markup(cell: str) -> str:
    return cell.replace("**", "").strip()


COVERAGE_MISMATCHES: list[str] = []


class Unclassifiable(Exception):
    """A six-cell data row that falls in no column — silently uncounted."""


def classify(coverage: str, scope: str) -> str:
    """Which column a data row is counted in.

    Raises rather than returning None: a row that lands in no column would be
    dropped from every total while the arithmetic still balanced, which is the
    failure mode this whole script exists to prevent.
    """
    cov = strip_markup(coverage)
    if cov in {"Yes", "Partial", "No"}:
        return cov
    if cov in {"—", "-", ""}:
        if strip_markup(scope) == "Beyond":
            return "Beyond"
        raise Unclassifiable(
            f"row with dash coverage and scope {strip_markup(scope)!r} is counted nowhere"
        )
    raise Unclassifiable(f"unrecognised coverage cell {cov!r}")


def parse_sections(
    text: str,
) -> tuple[
    dict[str, dict[str, int]],
    dict[str, list[tuple[int, ...]]],
    dict[str, list[str]],
    list[tuple[str, str]],
    collections.Counter[str],
]:
    """Row counts, printed tallies, row keys, Atlas cells, and the scope tally."""
    counts: dict[str, dict[str, int]] = {}
    summaries: dict[str, list[tuple[int, ...]]] = {}
    rows: dict[str, list[str]] = {}
    atlas_cells: list[tuple[str, str]] = []
    # The scope axis, tallied on the same rows the coverage axis is tallied on.
    # Without this the owed `Narrower`/`Mixed` debt is only ever hand-counted,
    # and four hand counts of this file have produced four different answers.
    scope_counts: collections.Counter[str] = collections.Counter()
    current: str | None = None
    for line in text.splitlines():
        if line.startswith("## "):
            m = SECTION_RE.match(line)
            # any other `## ` heading closes the current section, so a stray
            # six-cell table below the last source is not attributed to it
            current = m.group(2).strip() if m else None
            if current is not None:
                counts.setdefault(current, {"Yes": 0, "Partial": 0, "No": 0, "Beyond": 0})
                rows.setdefault(current, [])
            continue
        if current is not None and not line.startswith("|"):
            # every tally in the section is checked, not only the first: a
            # second, contradicting one further down is exactly as misleading
            for m in SUMMARY_RE.finditer(line):
                g = m.groups()
                summaries.setdefault(current, []).append(
                    tuple(int(x) for x in g[:3])
                    + (int(g[3]) if g[3] is not None else -1,)
                )
        if not line.startswith("|"):
            continue
        if current is None:
            # a six-cell grading table outside any numbered section would be
            # counted nowhere; refuse rather than skip
            masked = line.replace(r"\|", "\x00")
            if len(masked.split("|")) - 2 == 6 and strip_markup(masked.split("|")[4]) in {
                "Yes", "Partial", "No", "—", "-"
            }:
                raise Unclassifiable("grading row found outside any numbered source section")
            continue
        # cells may contain escaped pipes (`\|`) inside inline maths
        masked = line.replace(r"\|", "\x00")
        cells = masked.split("|")[1:-1]
        if len(cells) != 6:
            # a grading table's rows are six cells; a row of any other width in a
            # numbered section is dropped by every counter but read by a human
            probe = [strip_markup(c.replace("\x00", "|")) for c in cells]
            if any(v in {"Yes", "Partial", "No"} for v in probe):
                raise Unclassifiable(
                    f"section {current!r} has a {len(cells)}-cell row carrying a verdict: "
                    f"{' | '.join(probe)[:90]}"
                )
            continue
        cells = [c.replace("\x00", "|") for c in cells]
        if strip_markup(cells[0]) in {"#", "§", "source"} or set(strip_markup(cells[0])) <= {"-"}:
            continue  # header or separator row
        counts[current][classify(cells[3], cells[4])] += 1
        g = re.split(r"[,(]", strip_markup(cells[4]), maxsplit=1)[0].strip()
        if g in COVERAGE_OF and "and closed" not in cells[4] and strip_markup(cells[3]) != COVERAGE_OF[g]:
            COVERAGE_MISMATCHES.append(
                f"section {current!r}: row {strip_markup(cells[0])!r} has coverage "
                f"{strip_markup(cells[3])!r} but scope {g!r} computes {COVERAGE_OF[g]!r}"
            )
        scope_counts[strip_markup(cells[4])] += 1
        rows[current].append(strip_markup(cells[0]) + "||" + strip_markup(cells[2]))
        atlas_cells.append((current, cells[2]))
    return counts, summaries, rows, atlas_cells, scope_counts


SCOPE_GRADES = ("Same", "Wider", "Narrower", "Mixed", "None", "Refuted", "Beyond")
# SPEC v6 (docs/guide/scope-grading.md): coverage is computed from the scope grade.
COVERAGE_OF = {"Same": "Yes", "Wider": "Yes", "Narrower": "Partial", "Mixed": "Partial",
               "None": "No", "Refuted": "No"}


def tally_scope(
    scope_counts: "collections.Counter[str]",
) -> tuple[dict[str, int], int, int]:
    """(per-grade counts, cells owed, cells recorded closed).

    A scope cell may carry a qualifier -- `Wider (repaired)`, `Narrower, and
    closed` -- so the grade is the leading word and the qualifier is read
    separately. A cell that says it is closed is not owed; that distinction is
    the whole point of counting, and collapsing it would report discharged work
    as debt.

    An unrecognised spelling raises rather than being dropped, for the same
    reason `classify` raises: a row counted nowhere leaves the arithmetic
    balanced while the total is wrong.
    """
    buckets = dict.fromkeys(SCOPE_GRADES + ("ungraded",), 0)
    owed = 0
    closed = 0
    for cell, count in scope_counts.items():
        text = cell.strip()
        if text in {"—", "-", ""}:
            buckets["ungraded"] += count
            continue
        grade = re.split(r"[,(]", text, maxsplit=1)[0].strip()
        if grade not in SCOPE_GRADES:
            raise Unclassifiable(f"unrecognised scope cell {cell!r}")
        if "and closed" in text:
            closed += count
            continue
        buckets[grade] += count
        if grade in {"Narrower", "Mixed", "None", "Refuted"}:
            owed += count
    return buckets, owed, closed


def parse_totals(text: str) -> tuple[list[tuple[str, tuple[int, ...]]], tuple[int, ...]]:
    rows: list[tuple[str, tuple[int, ...]]] = []
    grand: tuple[int, ...] | None = None
    in_totals = False
    for line in text.splitlines():
        if line.strip() == "## Totals":
            in_totals = True
            continue
        if in_totals and line.startswith("## "):
            break
        if not in_totals:
            continue
        g = GRAND_RE.match(line)
        if g:
            grand = tuple(int(x) for x in g.groups())
            continue
        m = TOTALS_ROW_RE.match(line)
        if m:
            rows.append((m.group(1).strip(), tuple(int(x) for x in m.groups()[1:])))
    if grand is None:
        raise SystemExit("check_coverage_audit: no grand-total row found")
    return rows, grand


def label_matches(label: str, section: str) -> bool:
    """Does a totals-table label name the section it is aligned with?

    Compared on alphanumeric words, so "Cover & Thomas §2.8" matches
    "Cover & Thomas, §2.8 → `AISafetyAtlas...`" but not "§2.10".
    """
    def words(s: str) -> set[str]:
        drop = {"and", "the", "of", "et", "al", "ch", "book"}
        return {
            w.strip(".,")
            for w in re.findall(r"[A-Za-z0-9.§]+", s.lower())
            if len(w) > 1 and w not in drop
        }
    lw, sw = words(label), words(section)
    if not lw:
        return False
    # every token carrying a number must match: those are what distinguish
    # "§2.8" from "§2.10" and "ch. 11" from "ch. 12"
    numeric = {w for w in lw if any(c.isdigit() for c in w)}
    if not numeric <= sw:
        return False
    # and at least one word must match, so a wholesale rename is caught
    return bool((lw - numeric) & sw) or bool(numeric)


def check_name(raw: str, known: set[str], modules: set[str]) -> list[str]:
    """Flag `raw` if it looks like an atlas declaration and resolves to none.

    Fully-qualified `AISafetyAtlas.…` names are resolved *in full*: a real tail
    under a fictional namespace is not a resolution.
    """
    parts = raw.split(".")
    if raw.startswith("AISafetyAtlas."):
        if raw in known or raw in modules:
            return []
        return [f"audit names `{raw}`, which is neither a declaration nor a module"]
    if {".".join(parts[i:]) for i in range(len(parts))} & known or raw in modules:
        return []
    # A repo script may be cited by name, but only if it is really there — an
    # audit that promises a check no file performs is the failure this guards.
    # Checked before the shape heuristics below, which a name like `nosuch.py`
    # slips through entirely (no underscore, no internal capital).
    if raw.endswith(".py"):
        if (ROOT / "scripts" / raw).is_file():
            return []
        return [f"audit names the script `{raw}`, which is not in scripts/"]
    if raw in EXTERNAL_LOWERCASE:
        return []
    if parts[0][0].islower() and ("_" in raw or re.search(r"[a-z][A-Z]", raw)):
        return [f"audit names `{raw}`, which is not a declaration in the atlas"]
    if (
        parts[0] not in EXTERNAL_ROOTS
        and not raw.endswith(".lean")
        and CAMEL_CASE.match(parts[0])
    ):
        return [
            f"audit names `{raw}`, which is not a declaration in the atlas "
            f"(add {parts[0]!r} to EXTERNAL_ROOTS if it belongs to a dependency)"
        ]
    return []


def known_modules() -> set[str]:
    """Module paths under `AISafetyAtlas/`, as the audit writes them."""
    names = {"AISafetyAtlas"}
    for path in (ROOT / "AISafetyAtlas").rglob("*.lean"):
        rel = path.relative_to(ROOT).with_suffix("")
        names.add(".".join(rel.parts))
    return names


def known_declarations() -> set[str]:
    names: set[str] = set()
    for line in PUBLIC_API.read_text(encoding="utf-8").splitlines():
        if "::" in line:
            names.add(line.split("::", 1)[1].strip())
    for path in (ROOT / "AISafetyAtlas").rglob("*.lean"):
        for m in re.finditer(r"^(?:@\[[^\]]*\]\s*)?public (?:noncomputable )?(?:theorem|def|abbrev|instance|structure|inductive) ([A-Za-z_][A-Za-z0-9_'.′₀-₉]*)", path.read_text(encoding="utf-8"), re.M):
            names.add(m.group(1))
    return names


def registry_modules() -> set[str]:
    """Every in-tree Lean module some registry row hosts.

    A module this audit grades but no row hosts is invisible to every generated
    status page, so a reader of `formalization-status.md` cannot see that the
    work exists. That was true of all three information-theory modules until
    2026-08-16; nothing but this check stops it recurring.
    """
    registry = json.loads((ROOT / "registry.yaml").read_text(encoding="utf-8"))
    modules: set[str] = set()
    for row in registry.get("results", []):
        for record in row.get("formalizations", []):
            if record.get("version") == "IN_TREE" and record.get("module"):
                modules.add(record["module"])
    return modules


LEDGER_HEADING = "### The module ledger, checked"
LEDGER_EXCLUDED = (
    "AISafetyAtlas.Examples",
    "AISafetyAtlas.Upstream",
    "AISafetyAtlas.Conjectures",
)


def root_cluster_modules() -> list[str]:
    """Library modules the root imports, outside examples and the two sandboxes.

    These are the atlas's public surface. A module here that no registry row
    hosts has no scope claims any script reads, so it is *silently compliant* --
    which is how Sovereignty, Goodhart and Decision merged on 2026-09-10 with
    fourteen modules and zero rows and every gate green.
    """
    modules: list[str] = []
    for line in (ROOT / "AISafetyAtlas.lean").read_text(encoding="utf-8").splitlines():
        m = re.match(r"^(?:public )?import (AISafetyAtlas\.[A-Za-z0-9_.]+)\s*$", line)
        if m and not m.group(1).startswith(LEDGER_EXCLUDED):
            modules.append(m.group(1))
    return modules


def ledger_exempt_modules(text: str) -> set[str] | None:
    """Modules named in the audit's module-ledger block.

    `None` when the block is absent, which is itself a failure: the check would
    otherwise pass by having nothing to read.
    """
    lines = text.splitlines()
    start = next((i for i, l in enumerate(lines) if l.startswith(LEDGER_HEADING)), None)
    if start is None:
        return None
    exempt: set[str] = set()
    for line in lines[start + 1 :]:
        if line.startswith("## "):
            break
        if line.startswith("* `"):
            m = re.match(r"^\* `(AISafetyAtlas\.[A-Za-z0-9_.]+)`", line)
            if m:
                exempt.add(m.group(1))
    return exempt


def audit_target_modules(text: str) -> list[tuple[str, str]]:
    """`(source name, module)` for each `## N. source → `Module`` heading.

    The first component drops the arrow, so it is *not* the key `parse_sections`
    uses; `audit_declared_headings` gives that.
    """
    targets: list[tuple[str, str]] = []
    for line in text.splitlines():
        m = re.match(r"^## \d+\. (.+?) *(?:→|->) *`([A-Za-z0-9_.]+)`\s*$", line)
        if m:
            targets.append((m.group(1).strip(), m.group(2)))
    return targets


def audit_declared_headings(text: str) -> set[str]:
    """The `parse_sections` keys of sections that declare a target module."""
    declared: set[str] = set()
    for line in text.splitlines():
        m = re.match(r"^## \d+\. (.+?) *(?:→|->) *`[A-Za-z0-9_.]+`\s*$", line)
        if m:
            declared.add(re.sub(r"^## \d+\. ", "", line).strip())
    return declared


def main() -> int:
    text = AUDIT.read_text(encoding="utf-8")
    try:
        per_section, summaries, section_rows, atlas_cells, scope_counts = parse_sections(text)
    except Unclassifiable as exc:
        print(f"check_coverage_audit: {exc}", file=sys.stderr)
        return 1
    totals_rows, grand = parse_totals(text)

    problems: list[str] = list(COVERAGE_MISMATCHES)

    counted = [c for c in per_section.values() if any(c.values())]
    if len(counted) != len(totals_rows):
        problems.append(
            f"totals table has {len(totals_rows)} source rows but {len(counted)} sections carry graded rows"
        )

    for (label, quoted), (name, actual) in zip(
        totals_rows, [(k, v) for k, v in per_section.items() if any(v.values())]
    ):
        want = (actual["Yes"], actual["Partial"], actual["No"], actual["Beyond"])
        if quoted != want:
            problems.append(
                f"{label!r}: totals table says {quoted}, section {name!r} rows count {want}"
            )
        # the totals label has to name the section it is aligned with, or the
        # table can be silently reordered or relabelled
        if not label_matches(label, name):
            problems.append(
                f"totals row {label!r} does not name section {name!r} — "
                "the table is reordered or relabelled"
            )

    for name, entries in section_rows.items():
        seen: dict[str, int] = {}
        for e in entries:
            seen[e] = seen.get(e, 0) + 1
        for e, n in seen.items():
            if n > 1 and e.split("||")[1]:
                problems.append(f"section {name!r} repeats a row for {e.split('||')[1]!r}")

    for name, actual in per_section.items():
        if not any(actual.values()):
            continue
        quoted_list = summaries.get(name)
        if not quoted_list:
            problems.append(f"section {name!r} prints no tally, so nothing cross-checks its rows")
            continue
        want = (actual["Yes"], actual["Partial"], actual["No"])
        for quoted in quoted_list:
            if quoted[:3] != want:
                problems.append(
                    f"section {name!r} prints the tally {quoted[:3]} but its rows count {want}"
                )
            if quoted[3] < 0:
                # an omitted "N Beyond" clause reads as a complete tally
                if actual["Beyond"]:
                    problems.append(
                        f"section {name!r} has {actual['Beyond']} Beyond row(s) but its tally "
                        "omits the Beyond clause, so it reads as a complete count"
                    )
            elif quoted[3] != actual["Beyond"]:
                problems.append(
                    f"section {name!r} prints {quoted[3]} Beyond but its rows count {actual['Beyond']}"
                )

    summed = tuple(sum(r[1][i] for r in totals_rows) for i in range(4))
    if summed != grand:
        problems.append(f"grand total {grand} does not equal the column sums {summed}")

    hosted = registry_modules()
    targets = audit_target_modules(text)
    if not targets:
        problems.append(
            "no section heading names a target module — the "
            "'## N. source → `Module`' form changed and the registry-row check is dead"
        )
    for heading, module in targets:
        if module not in hosted:
            problems.append(
                f"section {heading!r} grades `{module}`, which no registry row hosts "
                "as an IN_TREE formalization — every status page will omit it"
            )
    # The loop above only reaches sections that *declare* a target. A graded
    # section whose heading drops the `→ `Module`` suffix would be counted into
    # the totals and never checked, which is the whole point of the check.
    # Every library module the root imports must be reachable from some ledger:
    # a registry row, or an explicit line in the audit's module-ledger block.
    # Without this, a cluster with no rows has no scope claims to check and is
    # silently compliant -- the failure recorded at the top of the audit.
    exempt = ledger_exempt_modules(text)
    if exempt is None:
        problems.append(
            f"the audit has no {LEDGER_HEADING!r} block, so the module-ledger "
            "check reads nothing and passes vacuously -- restore it"
        )
    else:
        unledgered = [
            m for m in root_cluster_modules() if m not in hosted and m not in exempt
        ]
        for m in unledgered:
            problems.append(
                f"`{m}` is imported by the root, hosts no IN_TREE registry row, and is "
                f"not named in the audit's module-ledger block -- nothing reads its "
                "scope claims. Add a row, or list it there with the reason"
            )
        stale = sorted(m for m in exempt if m in hosted)
        for m in stale:
            problems.append(
                f"`{m}` is listed in the module-ledger block as holding no registry "
                "row, but a row now hosts it -- remove the line"
            )

    declared = audit_declared_headings(text)
    for name, counts in per_section.items():
        if any(counts.values()) and name not in declared:
            problems.append(
                f"section {name!r} carries graded rows but its heading names no target "
                "module, so no registry row is required of it — restore the "
                "'## N. source → `Module`' form"
            )

    known = known_declarations()
    modules = known_modules()

    # The Atlas column is unambiguous: every backticked name in it is a claim
    # that a declaration of that name exists. Resolve those strictly, which
    # catches the all-lowercase names the general heuristic cannot.
    for section, cell in atlas_cells:
        for m in re.finditer(r"`([^`]+)`", cell):
            for nm in re.finditer(r"[A-Za-z][A-Za-z0-9_.'\u2032\u2081-\u2089]*", m.group(1)):
                raw = nm.group(0)
                if raw in {"Examples", "and", "via", "from", "the"}:
                    continue
                parts = raw.split(".")
                if {".".join(parts[i:]) for i in range(len(parts))} & known:
                    continue
                problems.append(
                    f"section {section!r}: the Atlas column names `{raw}`, "
                    "which is not a declaration in the atlas"
                )
    for span in re.finditer(r"`([^`\n]+)`", text):
        # a backtick span may hold several names, or prose around one
        # subscript digits are identifier characters (`F₂Of`); without them the
        # tail of `F₁_of_compatible` is checked as a name of its own
        for m in re.finditer(r"[A-Za-z][A-Za-z0-9_.'′₀-₉]*", span.group(1)):
            problems.extend(check_name(m.group(0), known, modules))

    if problems:
        for p in sorted(set(problems)):
            print(f"check_coverage_audit: {p}", file=sys.stderr)
        return 1

    print(
        f"coverage audit ok: {len(totals_rows)} sources, "
        f"{grand[0]} Yes / {grand[1]} Partial / {grand[2]} No / {grand[3]} Beyond, "
        f"row counts and declaration names consistent"
    )
    buckets, owed, closed = tally_scope(scope_counts)
    if sum(buckets.values()) + closed != sum(grand):
        print(
            "check_coverage_audit: the scope tally and the coverage tally count "
            f"different rows ({sum(buckets.values()) + closed} vs {sum(grand)})",
            file=sys.stderr,
        )
        return 1
    print(
        "  scope: "
        + " / ".join(
            f"{buckets[grade]} {grade}"
            for grade in ("Same", "Wider", "Narrower", "Mixed", "None", "Refuted", "Beyond", "ungraded")
        )
        + f", {closed} closed -- "
        + f"{owed} cells owed a closure, a regrade, an unclosability proof or a cost"
    )
    return 0


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    raise SystemExit(main())

#!/usr/bin/env python3
"""Generate current status and Lean declaration checks from registry data."""

from __future__ import annotations

import argparse
import html
import json
from collections import Counter
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_frontier_evidence import FRONTIERS  # noqa: E402
from check_print_axioms import OFF_ROOT_FACADES  # noqa: E402
from source_review.catalog import render_source_catalog  # noqa: E402
from source_review.report import render_source_review  # noqa: E402
from check_statement_freeze import DECLARATION_NAME  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "registry.yaml"
CONJECTURES = ROOT / "conjectures.yaml"
TASKS = ROOT / "tasks.yaml"
SEARCH_EVIDENCE = ROOT / "docs/provenance/formalization-search.json"
SOURCE_REVIEW = ROOT / "docs/provenance/source-review.json"
SOURCE_REVIEW_DISPOSITIONS = ROOT / "docs/provenance/source-review-dispositions.json"
STATUS = ROOT / "docs/status/formalization-status.md"
BY_AREA = ROOT / "docs/status/by-area.md"
CONTRIBUTOR_TASKS = ROOT / "docs/guide/contributor-tasks.md"
CONJECTURE_CHECKS = ROOT / "AISafetyAtlas/Conjectures/Checks.lean"
SOURCE_INDEX = ROOT / "docs/status/sources/README.md"
SURVEY_SOURCE_REPORT = ROOT / "docs/status/sources/brcic-yampolskiy-2023.md"
SOURCE_CATALOG_REPORT = ROOT / "docs/status/sources/source-catalog.md"
SOURCE_REVIEW_REPORT = ROOT / "docs/status/sources/source-review.md"
LANDSCAPE_INDEX = ROOT / "docs/status/landscape-index.md"
RELATIONS = ROOT / "docs/status/relations.md"
ESCAPE_ROUTES = ROOT / "docs/status/escape-routes.md"
STATABILITY = ROOT / "docs/status/uncovered-rows.md"
BLUEPRINT = ROOT / "docs/status/blueprint.md"
BLUEPRINT_JSON = ROOT / "docs/agent/blueprint.json"
APPLICATIONS = ROOT / "docs/status/applications.md"
MAIS_SOLUTIONS = ROOT / "docs/status/mais-solutions.md"
MAIS_SOURCE_REPORT = ROOT / "docs/status/sources/mais-2026.md"
AGENT_INDEX = ROOT / "docs/agent/INDEX.md"
AGENT_BY_ID = ROOT / "docs/agent/by-id.json"
AGENT_SEARCH_SUMMARY = ROOT / "docs/agent/search-summary.json"
STATE = ROOT / "STATE.md"
SITE_PAGE = ROOT / "site/index.html"
LAKEFILE = ROOT / "lakefile.toml"
CITATION = ROOT / "CITATION.cff"
RELEASES_DIR = ROOT / "docs/releases"
README = ROOT / "README.md"
LEAN_CHECKS = ROOT / "AISafetyAtlas/Examples/Registry.lean"
README_START = "<!-- BEGIN GENERATED REGISTRY SCOPE -->"
README_END = "<!-- END GENERATED REGISTRY SCOPE -->"
STATE_START = "<!-- BEGIN GENERATED REGISTRY SNAPSHOT -->"
STATE_END = "<!-- END GENERATED REGISTRY SNAPSHOT -->"
ROUTING_START = "<!-- BEGIN GENERATED ROUTING -->"
ROUTING_END = "<!-- END GENERATED ROUTING -->"
RELEASE_START = "<!-- BEGIN GENERATED RELEASE STATUS -->"
RELEASE_END = "<!-- END GENERATED RELEASE STATUS -->"
SITE_RESULTS_START = "<!-- BEGIN GENERATED RESULTS -->"
SITE_RESULTS_END = "<!-- END GENERATED RESULTS -->"
SITE_MAIS_START = "<!-- BEGIN GENERATED MAIS -->"
SITE_MAIS_END = "<!-- END GENERATED MAIS -->"

# Display order for the public page. A row's `public.group` must be one of
# these; the validator enforces it, so a new group needs a decision here rather
# than appearing silently at the bottom of the page.
PUBLIC_GROUPS = (
    "Limits of verification",
    "Limits of self-knowledge and reflection",
    "What an observer can recover",
    "Limits of control and regulation",
    "Learning and generalization",
    "Preferences, rewards and incentives",
    "Aggregation and multi-agent structure",
    "Composition and interpretability",
    "Assembled from other proof assistants",
)
COVERAGE_RELATIONSHIPS = {"EXACT", "EQUIVALENT"}
SEARCH_SUMMARY_MAX_PATHS = 3



def all_declarations(registry: dict) -> list[str]:
    """Every atlas declaration in the ledger, claims and artifacts alike."""
    return unique([
        d["atlas_declaration"]
        for r in registry["results"] if r["lean_artifact"] is not None
        for d in r["lean_artifact"]["declarations"]
    ])


def bridge_review_counts(registry: dict) -> tuple[int, int, int]:
    """Declaration-level bridges: every `BRIDGE` declaration, on any row.

    The review label lives on the declaration (`review_status`), not the row, so
    this is the count the bridge register reports. It is a different unit from a
    claim row's `ai_interpretation_status`, and a front page that prints both must
    say which is which, or "3 reviewed" and "37 reviewed" read as one quantity.
    Returns (bridges, REVIEWED, STATEMENT_REVIEWED).
    """
    bridges = [
        d
        for r in registry["results"] if r["lean_artifact"] is not None
        for d in r["lean_artifact"]["declarations"] if d["type"] == "BRIDGE"
    ]
    return (
        len(bridges),
        sum(d.get("review_status") == "REVIEWED" for d in bridges),
        sum(d.get("review_status") == "STATEMENT_REVIEWED" for d in bridges),
    )


def claim_rows(registry: dict) -> list[dict]:
    """Rows stating something a source asserted."""
    return [r for r in registry["results"] if "informal_claim" in r]


def survey_claim_rows(registry: dict) -> list[dict]:
    """The closed Brcic–Yampolskiy claim block, not every claim in the ledger."""
    return [r for r in claim_rows(registry) if r["id"].startswith("BY-")]


def artifact_rows(registry: dict) -> list[dict]:
    """Rows recording a formalization that stands on its own account."""
    return [r for r in registry["results"] if "informal_claim" not in r]


def open_conjectures(conjectures: dict) -> int:
    """Open rows of kind claim or answer.

    The ledger holds every printed MAIS target since 2026-08-24, including
    determine-problems whose specification exists and whose answer does not, and
    problems the atlas cannot state at all. Neither is an open conjecture, and
    counting them on the front page would turn a headline number into a count of
    the source's table of contents.
    """
    return sum(
        c["status"] == "OPEN" and c.get("kind", "claim") in {"claim", "answer"}
        for c in conjectures["conjectures"]
    )


def conjecture_rows(conjectures: dict) -> int:
    """Rows that are conjectures: kind claim or answer."""
    return sum(
        c.get("kind", "claim") in {"claim", "answer"}
        for c in conjectures["conjectures"]
    )


def rows_of_kind(conjectures: dict, kind: str) -> int:
    return sum(c.get("kind") == kind for c in conjectures["conjectures"])


def code_list(items: list[str]) -> str:
    return "<br>".join(f"`{item}`" for item in items)


def record_declarations(record: dict) -> list[str]:
    """Return one normalized list for singular and plural ledger spellings."""
    if record.get("declarations") is not None:
        return list(record["declarations"])
    declaration = record.get("declaration")
    return [declaration] if declaration else []


def unique(items: list[str]) -> list[str]:
    return list(dict.fromkeys(items))


def has_reproduced_relationship(result: dict, relationships: set[str]) -> bool:
    return any(
        record.get("reproduced") and record.get("relationship") in relationships
        for record in result["formalizations"]
    )


def strongest_relationship(result: dict) -> str:
    reproduced = [
        record.get("relationship")
        for record in result["formalizations"]
        if record.get("reproduced") and record.get("relationship")
    ]
    coverage = [r for r in reproduced if r in COVERAGE_RELATIONSHIPS]
    if coverage:
        return code_list(unique(coverage))
    if reproduced:
        return code_list(unique(reproduced))
    return "—"


def render_survey_source_report(registry: dict) -> str:
    """Per-source coverage report for the Brcic–Yampolskiy survey.

    One report among several: a source records provenance, and no source defines
    what the workbench owes. Rows here are inputs the atlas has catalogued, not a
    backlog it is measured against.
    """
    results = survey_claim_rows(registry)
    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Source report — Brcic–Yampolskiy impossibility survey",
        "",
        "Coverage report for one catalogued source",
        "([CSUR](https://doi.org/10.1145/3603371)), generated from",
        "[`registry.yaml`](../../../registry.yaml). A source contributes results; it",
        "does not set the workbench's agenda, and an uncovered row is a catalogued",
        "input rather than an outstanding obligation. `Formalization` is the",
        "strongest reproduced relationship; `Bridge` is the AI-system interpretation",
        "review state; `Candidate` counts manually discovered leads not yet accepted",
        "as coverage. Workbench totals live in",
        "[formalization status](../formalization-status.md); next actions in",
        "[open work](../../guide/open-work.md).",
        "",
        "| ID | Survey result | Informal claim | Source paper(s) | Formalization "
        "| Atlas declarations | Bridge | Candidate leads |",
        "|---|---|---|---|---|---|---|---:|",
    ]
    catalog = registry["source_catalog"]
    for result in results:
        claim = result["informal_claim"].replace("|", "\\|")
        leads = result.get("candidate_formalizations", [])
        candidate = str(len(leads)) if leads else "—"
        refs = result.get("original_source_refs") or []
        papers = (
            "<br>".join(_md_cell(_short_citation(catalog[ref]["citation"])) for ref in refs)
            if refs
            else "—"
        )
        artifact = result["lean_artifact"]
        declarations = (
            code_list(
                sorted({d["atlas_declaration"] for d in artifact["declarations"]})
            )
            if artifact is not None
            else "—"
        )
        lines.append(
            f"| {result['id']} | {result['name']} | {claim} | {papers} | "
            f"{strongest_relationship(result)} | {declarations} | "
            f"`{result['ai_interpretation_status']}` | {candidate} |"
        )
    lines.append("")
    return "\n".join(lines)


def _mais_problem_sort_key(problem: str) -> tuple[int, str]:
    """Order printed problems by number, keeping clause suffixes together."""
    match = re.match(r"MAIS-O(\d+)(.*)", problem)
    if not match:
        return (10**6, problem)
    return (int(match.group(1)), match.group(2))


def _mais_agendas(row: dict) -> list[str]:
    """Which MAIS agenda a row's printed problem is posed in."""
    refs = (row.get("source_ref") or []) + (row.get("context_source_ref") or [])
    found = {
        f"A{match.group(1)}"
        for ref in refs
        if (match := re.match(r"mais-a(\d+)-", str(ref)))
    }
    return sorted(found)


def render_mais_source_report(registry: dict, conjectures: dict) -> str:
    """Per-source coverage report for the MAIS open-problems agenda.

    The other report in this directory is driven by `registry.yaml`, because the
    survey's claims are registry rows. MAIS problems are not: an open problem is
    a question, not an asserted theorem, so it lands in `conjectures.yaml` and a
    registry-driven report cannot see it. That is why MAIS had no report while
    being the source the atlas has drawn on most recently.

    The report carries the one thing a reader cannot get from the row list: the
    assumed propositions. A theorem stated over a frontier reads exactly as
    strong as an unconditional one, and the ledger's `OPEN` status does not say
    which of its clauses is conditional and on what.
    """
    rows = [
        row
        for row in conjectures["conjectures"]
        if str(row.get("problem", "")).startswith("MAIS-")
    ]
    rows.sort(key=lambda row: (_mais_problem_sort_key(row["problem"]), row["id"]))

    verdicts = {
        block["problem"]: (key, block)
        for key, value in registry["source_catalog"].items()
        if (block := value.get("mais_solution"))
    }

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Source report — MAIS open problems",
        "",
        "An index over the MAIS agenda **works** — the agenda files and problem",
        "pages whose statements the atlas transcribes — generated from",
        "[`conjectures.yaml`](../../../conjectures.yaml) and keyed by printed",
        "problem, because a row's problem number is what crosses agendas.",
        "",
        "**This is not a coverage report against MAIS.** The master list at",
        "[MAIS](https://github.com/Math-for-AI-Safety/MAIS) is catalogued as a",
        "*directory* — a curated map of numbered questions, which states nothing",
        "of its own — so nothing is graded against it and **its problem count is",
        "never a denominator here**. The `Graded against` column names the work",
        "each row actually answers to, which is the only kind of source a",
        "statement-match grade may cite; `validate_conjectures.py` rejects a",
        "graded row that cites only directories.",
        "",
        "An open problem is a question, not an asserted theorem, so a MAIS row is a",
        "conjecture-ledger row rather than a registry claim. **A row here is never",
        "headline coverage**, and `RESOLVED` means the atlas settled the printed",
        "question it transcribes — sometimes negatively, by refuting it.",
        "",
        "A problem the atlas cannot state carries no row at all and is recorded",
        "against its source instead, so absence from this table is not a gap in it.",
        "Submitted solutions and what checking them found are a separate page:",
        "[MAIS submitted solutions](../mais-solutions.md).",
        "",
        "**`Status` is what a check in this repository settled, and nothing else.**",
        "`OPEN` therefore does not mean that nobody has an answer. `At MAIS` is what",
        "MAIS says about the problem, and `Claimed, not checked here` names solutions",
        "that others claim and what each would do to the row if it holds:",
        "`WOULD_ANSWER`, `WOULD_REFUTE`, or `NOT_COMPARED` with it yet. All 92 problems",
        "are in [State of the 92 MAIS problems](../../provenance/mais-problem-states.md).",
        "",
        "| Problem | Agenda | Row | Kind | Status | At MAIS | Claimed, not checked here "
        "| Graded against | Scope / fidelity | Graded declarations | Submitted |",
        "|---|---|---|---|---|---|---|---|---|---|---|",
    ]
    for row in rows:
        agendas = ", ".join(_mais_agendas(row)) or "—"
        graded = [row["lean"]] if row.get("lean") else []
        graded += [
            name
            for name in row.get("answer_correct") or []
            if isinstance(name, str) and DECLARATION_NAME.fullmatch(name)
        ]
        declarations = code_list(sorted(dict.fromkeys(graded))) if graded else "—"
        # Both fields take a list when one row answers to more than one reading
        # of its printed clause -- CONJ-023 is graded `DetermineProblem` and
        # `Selected` at once -- so neither may be assumed to be a string.
        def _grade_part(value: object) -> str:
            if isinstance(value, list):
                return " + ".join(str(item) for item in value)
            return str(value) if value else ""

        grade = "/".join(
            part
            for part in (
                _grade_part(row.get("source_scope")),
                _grade_part(row.get("source_fidelity")),
            )
            if part
        ) or "—"
        problem = row["problem"]
        entry = verdicts.get(problem) or verdicts.get(
            re.sub(r"\(.*\)$", "", problem)
        )
        submitted = (
            f"[`{entry[1]['verdict']}`]"
            f"({registry['source_catalog'][entry[0]]['locator']})"
            if entry
            else "—"
        )
        graded_against = (
            "<br>".join(f"`{ref}`" for ref in row.get("source_ref") or []) or "—"
        )
        upstream = row.get("upstream") or {}
        claimed = (
            "<br>".join(
                f"`{claim['effect']}` [{claim['by']}]({claim['locator']})"
                for claim in upstream.get("claims") or []
            )
            or "—"
        )
        at_mais = f"`{upstream['mais_status']}`" if upstream else "—"
        lines += [
            f"| {problem} | {agendas} | `{row['id']}` | {row.get('kind') or '—'} "
            f"| `{row.get('status') or '—'}` | {at_mais} | {claimed} "
            f"| {graded_against} | {grade} "
            f"| {declarations} | {submitted} |"
        ]

    lines += [
        "",
        "## Assumed propositions",
        "",
        "Some results above are **conditional**: proved over a `Prop` the atlas",
        "states and does not prove. A theorem `frontier → X` reads exactly as",
        "strong whether the frontier is true or false, and neither a green build",
        "nor a clean axiom audit distinguishes the two — so the assumptions are",
        "listed here rather than left to be discovered in a binder.",
        "",
        "`Owed to` is the distinction that must not be collapsed. **candidate**",
        "means the submitted solution cites the proposition rather than deriving",
        "it, so assuming it leaves that submission's own derivation intact.",
        "**source** means the printed problem asserts it. **atlas** would mean we",
        "chose a formulation the source did not — the expensive kind. Never report",
        "a total across the three.",
        "",
        "| Frontier | Proposition | Owed to | Decision |",
        "|---|---|---|---|",
    ]
    for frontier in FRONTIERS:
        lines.append(
            f"| `{frontier.identifier}` | `{frontier.proposition}` "
            f"| {frontier.owed_to} | `{frontier.decision}` |"
        )
    lines += [
        "",
        "Each carries a frozen specification surface, an entry in",
        "[the frontier manifest](../../provenance/frontier-manifest.md), and",
        "unconditional stress artifacts, all checked by",
        "`scripts/check_frontier_evidence.py`, which prints the reasons in full on",
        "every run. **Passing that check is not evidence a frontier is true.** An",
        "artifact may only probe a formula or rule out a cheap branch.",
        "",
    ]
    return "\n".join(lines)


def render_status(registry: dict, search_evidence: dict) -> str:
    results = claim_rows(registry)
    survey_results = survey_claim_rows(registry)
    all_results = registry["results"]
    covered = [
        result
        for result in results
        if has_reproduced_relationship(result, COVERAGE_RELATIONSHIPS)
    ]
    related_only = [
        result
        for result in results
        if not has_reproduced_relationship(result, COVERAGE_RELATIONSHIPS)
        and has_reproduced_relationship(result, {"RELATED"})
    ]
    formalizations = [
        record for result in all_results for record in result["formalizations"]
    ]
    artifacts = [
        declaration
        for result in all_results
        if result["lean_artifact"] is not None
        for declaration in result["lean_artifact"]["declarations"]
    ]
    declared_reproduced = sum(bool(record.get("reproduced")) for record in formalizations)
    # Records may exceed unique names when one declaration legitimately serves
    # two rows. Left unexplained, the gap reads as an off-by-one; the validator
    # forbids two *owners*, so any gap here is deliberate and can be named.
    names = [artifact["atlas_declaration"] for artifact in artifacts]
    shared = sorted({name for name in names if names.count(name) > 1})
    duplicate_note = (
        f" (one declaration on two rows: {', '.join(f'`{n}`' for n in shared)})"
        if shared
        else ""
    )
    bridges = [artifact for artifact in artifacts if artifact["type"] == "BRIDGE"]
    wrappers = [artifact for artifact in artifacts if artifact["type"] == "WRAPPER"]
    new_proofs = [artifact for artifact in artifacts if artifact["type"] == "NEW_PROOF"]
    references = [artifact for artifact in artifacts if artifact["type"] == "REFERENCE"]
    rows_with_bridge = sum(
        result["lean_artifact"] is not None
        and any(d["type"] == "BRIDGE" for d in result["lean_artifact"]["declarations"])
        for result in all_results
    )
    rows_wrapper_only = sum(
        result["lean_artifact"] is not None
        and all(d["type"] == "WRAPPER" for d in result["lean_artifact"]["declarations"])
        for result in all_results
    )
    candidate_leads = sum(
        len(result.get("candidate_formalizations") or []) for result in results
    )
    external = [
        (result, record)
        for result in all_results
        for record in result["formalizations"]
        if record["framework"] != "Lean" and record["reproduced"]
    ]
    # Only REVIEWED is a reviewed AI-system bridge. STATEMENT_REVIEWED accepts the
    # encoded statement and withholds the interpretation, so folding it in here
    # reported an interpretation nobody had signed. The other site that counts
    # these already kept them apart; this one did not, and said "3" while two
    # rows were reviewed.
    reviewed_results = sum(
        result.get("ai_interpretation_status") == "REVIEWED" for result in results
    )
    statement_reviewed_results = sum(
        result.get("ai_interpretation_status") == "STATEMENT_REVIEWED" for result in results
    )
    candidate_results = sum(
        any(hit["hit_count"] for hit in evidence["candidate_hits"].values())
        for evidence in search_evidence["results"].values()
    )

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Formalization Status",
        "",
        "Sources: [`registry.yaml`](../../registry.yaml) and",
        "[`formalization-search.json`](../provenance/formalization-search.json).",
        "Regenerate: `python3 scripts/generate_registry_views.py`.",
        "",
        "Workbench capital vs statement-match grades: see",
        "[methodology](../guide/methodology.md#workbench-metrics-vs-statement-match-grades).",
        "`RELATED` is scoped capital (not failed match; not by itself finished).",
        "Statement-match is not the primary success score.",
        "",
        "| Metric | Current |",
        "|---|---:|",
        f"| Results stating a source claim | {len(results)} |",
        f"| Results recording a formalization only | {len(artifact_rows(registry))} |",
        f"| Registry results with atlas Lean (any grade) | {sum(result['lean_artifact'] is not None for result in all_results)} |",
        f"| Claim results with statement-match (`EXACT` or `EQUIVALENT`) | {len(covered)} |",
        f"| Claim results with workbench formalizations (`RELATED` only) | {len(related_only)} |",
        # "Verified" overstated it: the ledger *declares* reproduction, and the
        # gate does not re-execute those builds. Say what the number counts.
        f"| Formalization records | {len(formalizations)} |",
        f"| … declaring reproduction (self-attested; see methodology) "
        f"| {declared_reproduced} |",
        f"| Atlas Lean theorem declarations (unique names) | {len(all_declarations(registry))} |",
        f"| Registry Lean declaration records | {len(artifacts)}"
        f"{duplicate_note} |",
        f"| … of which `WRAPPER` | {len(wrappers)} |",
        f"| … of which `BRIDGE` | {len(bridges)} |",
        f"| … of which `NEW_PROOF` | {len(new_proofs)} |",
        f"| … of which `REFERENCE` | {len(references)} |",
        f"| Registry rows whose atlas Lean is wrapper-only | {rows_wrapper_only} |",
        f"| Registry rows with at least one `BRIDGE` declaration | {rows_with_bridge} |",
        f"| Structured `candidate_formalizations` leads | {candidate_leads} |",
        f"| Reproduced external formalization records | {len(external)} across {len({result['id'] for result, _ in external})} registry results |",
        f"| Claim results with reviewed AI-system bridges | {reviewed_results} |",
        f"| … statement-reviewed only, interpretation withheld | {statement_reviewed_results} |",
        f"| Brcic–Yampolskiy survey rows catalogued (that source, complete) | {len(survey_results)} / {registry['survey']['expected_result_count']} |",
        f"| Survey rows with atlas Lean (any grade) | {sum(result['lean_artifact'] is not None for result in survey_results)} |",
        f"| … with six-corpus discovery evidence (that source, complete) | {len(search_evidence['results'])} / {len(survey_results)} |",
        "",
        "## Registry Lean declarations",
        "",
        "| ID | Registry result | Formalization relationships | Source declarations | Atlas declarations and layers |",
        "|---|---|---|---|---|",
    ]

    for result in all_results:
        artifact = result["lean_artifact"]
        if artifact is None:
            continue
        declarations = artifact["declarations"]
        sources = unique(
            [
                source
                for declaration in declarations
                for source in declaration["source_declarations"]
            ]
        )
        atlas = [
            f"{declaration['atlas_declaration']} ({declaration['type']})"
            for declaration in declarations
        ]
        relationships = unique(
            [record.get("relationship") for record in result["formalizations"] if record.get("relationship")]
        )
        lines.append(
            f"| {result['id']} | {result['name']} | {code_list(relationships)} | "
            f"{code_list(sources) or '—'} | {code_list(atlas)} |"
        )

    lines.extend(
        [
            "",
            "The generated declaration-presence checks live in",
            "[`AISafetyAtlas/Examples/Registry.lean`](../../AISafetyAtlas/Examples/Registry.lean).",
            "The hand-written `PublicAPI` examples separately protect the intended theorem",
            "signatures and root-import usability.",
            "",
            "## Reproduced external formalization records",
            "",
            "| ID | Registry result | Framework | Declaration | Relationship | Reproduction command |",
            "|---|---|---|---|---|---|",
        ]
    )
    for result, record in external:
        lines.append(
            f"| {result['id']} | {result['name']} | {record['framework']} | "
            f"{code_list(record_declarations(record)) or '—'} | "
            f"{record.get('relationship', '—')} | "
            f"`{record['build_command']}` |"
        )

    lines.extend(
        [
            "",
            "Additional reproduced variants and adjacent developments, including vNM",
            "expected utility, remain provenance rather than extra survey coverage; see",
            "[`external-formalizations.md`](../provenance/external-formalizations.md) and the",
            "[landscape index](landscape-index.md).",
            "",
            "## Discovery coverage",
            "",
            f"All {len(survey_results)} rows have a **baseline classical six-corpus** search",
            "(Mathlib, Isabelle AFP, Rocq Undecidability, HOL4, HOL Light, Agda stdlib);",
            f"{candidate_results} rows produced raw candidate-file hits. That pass is",
            "**scoped** negative/positive evidence for those corpora only — it does not",
            "search third-party Lean packages (Foundation, KolmogorovMathlib, SocialChoiceLean,",
            "DASH, …). Manually discovered package leads are recorded as",
            "`candidate_formalizations` on a claim row, or as an artifact row when the",
            "formalization stands on its own account. Candidate hits are discovery",
            "evidence, not verified formalizations. Relationship labels are",
            "`EXACT`, `EQUIVALENT`, `RELATED`, `DEPENDENCY_ONLY`, and `UNCLEAR`.",
            "An AI-safety interpretation remains `HUMAN_REVIEW` unless it has been",
            "separately defined and reviewed.",
            "",
        ]
    )
    return "\n".join(lines)


def _md_cell(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ")


def _inline_code(text: object) -> str:
    """Render a code span safely when the value itself contains backticks."""
    return f"`{_md_cell(str(text)).replace('`', '&#96;')}`"


def _short_citation(citation: str, limit: int = 120) -> str:
    citation = " ".join(citation.split())
    if len(citation) <= limit:
        return citation
    return citation[: limit - 1] + "…"


def render_conjecture_checks(conjectures: dict) -> str:
    """Require every conjecture statement named in the ledger to be a closed Prop.

    The ledger records a Lean name as a string, and a string that looks like a
    declaration is not one. Emitting `example : Prop := <name>` under CI is what
    makes the claim "this conjecture has a compiling statement" true rather than
    asserted, and it rejects a declaration that is not a proposition — `#check`
    would only print whatever type the declaration happens to have. Mirrors
    `AISafetyAtlas/Examples/Registry.lean`, which does the weaker `#check` job
    for registry declarations whose types are not constrained.
    """
    entries = conjectures["conjectures"]
    modules = sorted({entry["lean_module"] for entry in entries if entry["lean_module"]})
    lines = [
        "-- Generated by scripts/generate_registry_views.py; do not edit directly.",
        "module",
        "",
    ]
    # An empty ledger is the normal resting state, so the import block and the
    # separators around it are emitted only when there is something to import.
    # Unconditional blanks left a doubled line after `module` and a blank line
    # at EOF, which `git diff --check` reports on every regeneration.
    if modules:
        lines.extend(f"public import {module}" for module in modules)
        lines.append("")
    lines.extend(
        [
            "/-!",
            "# Conjecture statement checks",
            "",
            "Every Lean name recorded in `conjectures.yaml`, checked against what",
            "its row claims it is. A row of kind *claim* or *answer* names a",
            "doubted proposition, so `example : Prop := name` holds it to being",
            "closed and `Prop`-valued -- `#check` would only print whatever type it",
            "happens to have. A row of kind *target* names a **specification**,",
            "whose type is deliberately not `Prop`: a candidate type, a quantity, a",
            "predicate over a candidate answer. There `#check` is the right",
            "strength, because what is being asserted is that the declaration",
            "exists. A row of kind *blocked* names nothing, and its recorded",
            "absences are checked the other way round, by",
            "`scripts/check_cited_declarations.py`.",
            "",
            "Nothing here is proved, and this module is not on the atlas root import.",
            "-/",
        ]
    )
    for entry in entries:
        lines.append("")
        lines.append(
            f"-- {entry['id']} ({entry['kind']}, {entry['status']})"
        )
        if entry["kind"] == "blocked":
            lines.append(
                "-- No Lean declaration: "
                + ", ".join(entry["absent_declarations"])
                + " are recorded absent."
            )
            continue
        if entry["kind"] in {"claim", "answer"}:
            lines.append(f"example : Prop := {entry['lean']}")
        else:
            lines.append(f"#check @{entry['lean']}")
        for field in ("answer_admissible", "answer_correct"):
            for name in entry[field]:
                if name:
                    lines.append(f"#check @{name}")
    return "\n".join(lines) + "\n"



def render_contributor_tasks(tasks: dict) -> str:
    """Contributor task board, rendered from `tasks.yaml`.

    The board used to be maintained directly in Markdown while GitHub issues
    carried the same units, so a task's state lived in two places and drifted.
    One maintained record, many generated conveniences: the prose bodies stay
    prose — whether a task is worth doing is not a thing a script decides — but
    id, size, rung and done/open state become checkable, and the document cannot
    disagree with them.

    Issues are referenced, never mirrored. Their lifecycle stays on GitHub.
    """
    lines = [
        "<!-- Generated by scripts/generate_registry_views.py from tasks.yaml;"
        " do not edit directly. -->",
        tasks["preamble"],
        "",
    ]
    for task in tasks["tasks"]:
        hashes = "#" * task["heading_level"]
        lines.append(
            f"{hashes} {task['id']} — {task['title']} "
            f"({task['size']}) — **{task['rung']}**"
        )
        lines.append("")
        lines.append(task["body"])
        lines.append("")
    lines.append(tasks["footer"])
    return "\n".join(lines).rstrip("\n") + "\n"



def render_routing() -> str:
    """One routing table, rendered wherever a contributor might start.

    It existed four times — README prose, the agent index, the setup script's
    output, and the task-board preamble — each phrased differently. A newcomer
    does not have too much to learn here; they had too many places telling them
    where to begin, and the divergence between those places was itself the drift.

    Deliberately says nothing about *why* anything is arranged this way. Purpose
    and argument live in prose that carries no facts and therefore cannot go
    stale; this table carries only facts and therefore must be generated.
    """
    rows = [
        (
            "a pointer to a result, or a proof, that is not recorded here",
            "the [discovery issue form]"
            "(https://github.com/mbrcic/ai-safety-formalization-atlas/issues/new"
            "?template=known-formalization.yml) — we classify it and place it",
            "nothing to install",
        ),
        (
            "a correction to a record you have already found",
            "the ledger file that holds it",
            "`scripts/setup.sh --pointer`",
        ),
        (
            "an open question and no proof",
            "the [conjecture issue form]"
            "(https://github.com/mbrcic/ai-safety-formalization-atlas/issues/new"
            "?template=conjecture.yml)",
            "no Lean needed; the statement enters the ledger after it compiles",
        ),
        (
            "a proof to write, or any Lean change",
            "the facade for your area (see Domain imports); for new coverage,"
            " dependencies, or public API, start with the [formalization proposal]"
            "(https://github.com/mbrcic/ai-safety-formalization-atlas/issues/new"
            "?template=formalization-proposal.yml)",
            "`scripts/setup.sh`, then build + gate + `check_print_axioms.py`",
        ),
        (
            "a change to a contributor task",
            "`tasks.yaml` — never the generated Markdown",
            "regenerate + gate",
        ),
        (
            "evidence that something does not exist",
            "`novelty_checks` in `docs/provenance/formalization-search.json`",
            "update search evidence, then regenerate + gate",
        ),
        (
            "a new source to catalogue",
            "`source_catalog` in `registry.yaml`, with its `role`; add a `CLM-*`"
            " row with `original_source_refs` if it states a result",
            "regenerate + gate",
        ),
    ]
    lines = [
        ROUTING_START,
        "<!-- Generated by scripts/generate_registry_views.py; do not edit by hand. -->",
        "",
        "| I have… | It goes in | Then |",
        "|---|---|---|",
        *(f"| {have} | {where} | {then} |" for have, where, then in rows),
        "",
        "**regenerate** `python3 scripts/generate_registry_views.py` ·"
        " **gate** `./scripts/agent_gate.sh` · **build** `lake build`",
        "",
        "Nothing here needs the whole picture: take the row that matches what you",
        "have and ignore the rest.",
        ROUTING_END,
    ]
    return "\n".join(lines)


def render_by_area(registry: dict) -> str:
    """The atlas indexed by mathematical area, spanning the single registry ledger.

    A contributor arrives knowing an area, not an identifier. This is the entry
    point for "I work on provability logic / learning theory / social choice —
    what is here, and what is not." An area with no shipped Lean is not a
    backlog; it is where the workbench is thin, which is useful to know.
    """
    tags = registry["vocabulary"]["tag"]
    shipped: dict[str, list[str]] = {tag: [] for tag in tags}
    mapped: dict[str, list[str]] = {tag: [] for tag in tags}

    for result in registry["results"]:
        artifact = result["lean_artifact"]
        declarations = (
            sorted(
                {
                    declaration["atlas_declaration"]
                    for declaration in artifact["declarations"]
                }
            )
            if artifact is not None
            else []
        )
        for tag in result["tags"]:
            if declarations:
                shipped[tag].append(
                    f"| {result['id']} | {result['name']} | "
                    f"{code_list(declarations)} |"
                )
            else:
                mapped[tag].append(f"| {result['id']} | {result['name']} |")

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# The atlas by mathematical area",
        "",
        "Generated from [`registry.yaml`](../../registry.yaml). Areas come from the shared `tag`",
        "vocabulary; a result carries every area it belongs to, so entries repeat",
        "across sections.",
        "",
        "**Shipped** means an atlas Lean declaration exists — importable, kernel-checked,",
        "under the axiom policy. **Catalogued** means the result is recorded with its",
        "provenance and no Lean stands behind it yet. A thin area is not a backlog; it",
        "is where the workbench is thin, which is the useful thing to know before",
        "picking work. Grades and reproduction evidence:",
        "[formalization status](formalization-status.md).",
        "",
        "| Area | Shipped | Catalogued |",
        "|---|---:|---:|",
    ]
    for tag in tags:
        anchor = tag.replace("-", "-")
        lines.append(
            f"| [{tag}](#{anchor}) | {len(shipped[tag])} | {len(mapped[tag])} |"
        )
    lines.append("")

    for tag in tags:
        lines += [f"## {tag}", ""]
        if shipped[tag]:
            lines += [
                "| ID | Result | Atlas declarations |",
                "|---|---|---|",
                *shipped[tag],
                "",
            ]
        else:
            lines += ["No atlas Lean in this area yet.", ""]
        if mapped[tag]:
            lines += [
                "Catalogued, no atlas Lean:",
                "",
                "| ID | Result |",
                "|---|---|",
                *mapped[tag],
                "",
            ]
    return "\n".join(lines)


def render_source_index(registry: dict) -> str:
    """Catalogued sources, split by the only distinction that carries rules.

    A *directory* is a curated map whose purpose is to hand work to others: it
    enumerates pointers and has no statement of its own, so it is never graded
    against and its entry count never becomes a metric. A *work* is
    statement-bearing — a paper, report, or library that makes a claim of its own
    — and is the only thing a statement-match grade can compare to. Listing a directory signals that we read it and makes the atlas
    reachable from that direction; it creates no obligation to cover it.
    """
    sources = registry["source_catalog"]
    directories = {
        key: value
        for key, value in sources.items()
        if value.get("role") == "directory"
    }
    works = len(sources) - len(directories)
    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Sources",
        "",
        "Catalogued in [`registry.yaml`](../../../registry.yaml): "
        f"**{len(directories)}** directories and **{works}** works.",
        "",
        "A **directory** is a curated map whose purpose is to hand work to others.",
        "It enumerates pointers and states nothing of its own, so it is never the",
        "thing a grade compares against, and its entry count never becomes a metric.",
        "Listing one means we read it and can be found from that direction — not that",
        "we owe it coverage. A **work** is statement-bearing: it makes a claim of its",
        "own that a statement-match grade can be related to.",
        "",
        "## Directories",
        "",
        "| Source | Retrieved | Locator |",
        "|---|---|---|",
    ]
    for key, value in sorted(directories.items()):
        locator = value.get("locator")
        link = f"[{locator}]({locator})" if locator else "—"
        lines.append(f"| `{key}` | {value.get('retrieved') or '—'} | {link} |")
    report_paths = sorted(
        path
        for path in SOURCE_INDEX.parent.glob("*.md")
        if path.name != SOURCE_INDEX.name
    )
    lines += [
        "",
        "## Generated source reports",
        "",
        *(
            f"- [`{path.name}`]({path.name})"
            for path in report_paths
        ),
        "" if report_paths else "No source report has been generated yet.",
        "",
        "Coverage reports follow one catalogued source. The source catalog is a complete,",
        "human-readable record of all metadata, provenance, and citing claims for every catalogued entry.",
        "The source-review report is a generated, rate-limited metadata and rights comparison across works.",
        "",
    ]
    return "\n".join(lines)



def render_applications(registry: dict) -> str:
    """What the atlas states about models of AI systems, grouped by domain.

    Someone arriving from AI safety looks for their own area first, not for the
    classical theorem that supplies the machinery. Indexing by the source theorem
    hid the work: the alignment undecidability result appeared in every generated
    view as "Rice's theorem" and nowhere as itself.

    Each entry states a proposed model reading, over which model it is stated,
    and where the statement comes from. The application line is deliberately
    separate from `ai_interpretation_status`: it is useful discovery prose, not review
    evidence. `HUMAN_REVIEW` means the Lean statement stands but no reviewed
    AI-system reading is asserted.
    """
    entries: dict[str, list[tuple[dict, dict]]] = {}
    for result in registry["results"]:
        if result["lean_artifact"] is None:
            continue
        for declaration in result["lean_artifact"]["declarations"]:
            if not declaration.get("application"):
                continue
            for tag in result.get("tags") or ["uncategorised"]:
                entries.setdefault(tag, []).append((result, declaration))
    total = len({d["atlas_declaration"] for group in entries.values() for _, d in group})
    reviewed = {
        r["id"]
        for group in entries.values()
        for r, _ in group
        if r.get("ai_interpretation_status") == "REVIEWED"
    }
    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Applications by area",
        "",
        "Proposed model readings for results stated over an AI-system model, grouped",
        "by the area a reader is likely to arrive from. Each entry says what is claimed,",
        "over which model, and where the statement comes from. A result appears under",
        "every area its row is tagged with. An application line is not itself a reviewed",
        "AI-system bridge.",
        "",
        f"**{total}** applications across **{len(entries)}** areas; "
        f"**{len(reviewed)}** rows carry a maintainer-reviewed AI-system",
        "interpretation, with evidence under [`docs/interpretation-reviews/`](../interpretation-reviews/).",
        "",
        "## Why these matter, and what they do not settle",
        "",
        "Impossibility and limitation results are cited constantly in AI-safety",
        "argument, and almost always in prose. What is usually missing is the model:",
        "which object is the agent, what the verifier is allowed to do, which property",
        "is being decided. A machine-checked statement cannot omit any of that — the",
        "elaborator will not let it. So each entry above records a model precise enough",
        "to inspect and argue with, while the proof is checked against the kernel rather",
        "than against a reader's patience. The proposed reading still requires the review",
        "status below before it is treated as an AI-system claim.",
        "",
        "That is the whole of what is being claimed. In particular:",
        "",
        "- **A result is about its model, not about a system.** `no_behavioral_safety",
        "  _verifier` is about encoded programs and total computable deciders. It says",
        "  nothing about a bounded model with a finite context window, a sound-but-",
        "  incomplete checker, or a system a person is actually shipping.",
        "- **Undecidable does not mean hopeless.** Every result here rules out a *total*",
        "  procedure deciding *every* instance. Sound incomplete methods, restricted",
        "  classes, and probabilistic guarantees are untouched, and are where practical",
        "  assurance lives.",
        "- **Most of the machinery is classical.** The engines are Rice, halting, Arrow,",
        "  Angluin. What is contributed is the model, the reduction, and the boundary —",
        "  stated in a form someone else can reuse or refute.",
        "- **Review status is separate from the application line.** `HUMAN_REVIEW`",
        "  means no theorem connecting the mathematics to an AI-system claim has",
        "  passed semantic review. `STATEMENT_REVIEWED` means the encoded bridge",
        "  statement was reviewed, but not its AI-system interpretation. `REVIEWED`",
        "  means both were reviewed, with evidence under",
        "  [`docs/interpretation-reviews/`](../interpretation-reviews/).",
        "- **A reviewed row does not review its classical mathematics.** The",
        "  signature covers the AI-facing bridges named in its evidence. A line",
        "  reading *row `REVIEWED`, not this line* is a classical proof sharing a",
        "  row with a reviewed bridge; it carries no AI-system claim of its own.",
        "- **Unreviewed application lines are proposals.** A line on a non-`REVIEWED`",
        "  row helps a contributor find a possible use; it does not claim that the",
        "  model faithfully represents a deployed or real-world AI system.",
        "- **Scope deltas are recorded, not hidden.** Where a formalization covers less",
        "  than its source paper, the row says so and points at the evidence.",
        "",
        "Scope and review policy: [methodology](../guide/methodology.md). The full",
        "declaration surface, including results with no AI-system reading, is in",
        "[by mathematical area](by-area.md).",
        "",
    ]
    for tag in sorted(entries):
        lines += [f"## {tag}", "", "| What it says | Declaration | Row | Bridge |",
                  "|---|---|---|---|"]
        for result, declaration in sorted(
            entries[tag], key=lambda pair: pair[1]["atlas_declaration"]
        ):
            status = result.get("ai_interpretation_status")
            # A reviewed row documents the AI-facing bridges named in its
            # evidence, "not a re-review of every upstream classical proof"
            # (methodology.md). Printing the row's status against a NEW_PROOF of
            # classical mathematics would say the opposite, so a non-BRIDGE
            # declaration on a reviewed row shows what it is instead.
            if status in {"REVIEWED", "STATEMENT_REVIEWED"} and declaration.get(
                "type"
            ) != "BRIDGE":
                cell = f"row `{status}`, not this line"
            elif status:
                cell = f"`{status}`"
            else:
                cell = "—"
            lines.append(
                f"| {_md_cell(declaration['application'])} "
                f"| `{declaration['atlas_declaration']}` "
                f"| {result['id']} | {cell} |"
            )
        lines.append("")
    # Rows with Lean but no application line are classical results the atlas
    # exposes without an AI-system model over them. Listing them here is
    # discovery, not a claim: someone asking "can an agent verify its own
    # proofs?" should find Löb without us pretending the wrapper says that.
    foundations = [
        result
        for result in registry["results"]
        if result["lean_artifact"] is not None
        and not any(d.get("application") for d in result["lean_artifact"]["declarations"])
    ]
    if foundations:
        lines += [
            "## Foundations available to build on",
            "",
            "Classical results the atlas exposes with **no AI-system model over them**.",
            "They are here so they can be found, not because the atlas claims an AI",
            "reading for them. Putting one to work means adding that model and stating",
            "it — which is what the entries above are.",
            "",
            "| Result | Declarations | Row |",
            "|---|---|---|",
        ]
        for result in foundations:
            names = code_list(
                sorted({d["atlas_declaration"] for d in result["lean_artifact"]["declarations"]})
            )
            lines.append(f"| {_md_cell(result['name'])} | {names} | {result['id']} |")
        lines.append("")
    lines += [
        "Every `BRIDGE` declaration must record what it applies and where; the",
        "validator rejects one that does not. Other declarations may carry a proposed",
        "application line when the result is stated about an AI-system model. The line",
        "becomes a reviewed AI-system interpretation only through the bridge-status",
        "process described above.",
        "",
    ]
    return "\n".join(lines)


MAIS_VERDICTS = {
    "CHECKED": "the submission's own claim is transcribed and proved outright",
    "PARTIAL": "some of it is proved and some is not, or what is proved is "
               "narrower than what is claimed",
    "CONDITIONAL": "proved, but under propositions the submission cites rather "
                   "than derives",
    "STATED_ONLY": "transcribed at the submission's own quantifiers and not proved",
}


def mais_grade_target(
    key: str, conjectures: dict, registry: dict
) -> tuple[str, list[str]]:
    """Which artifact the rows citing this issue are *graded against*.

    `source_ref` names the artifact whose statement a row transcribes, and a row
    may name only one. So a row graded against the issue is a verdict on the
    submission's own wording; a row graded against the agenda is a verdict on the
    printed problem that happens to cite the submission. Those are different
    claims and a reader who conflates them will over-read the second. Neither is
    the same fact as whether the mathematics checks, which is the `verdict`
    column -- MAIS issue #30 is graded against the agenda and its submitted claim
    is nonetheless proved.
    """
    graded, cited = [], []
    for entry in conjectures["conjectures"]:
        if key in entry.get("source_ref", []):
            graded.append(entry["id"])
        elif key in entry.get("context_source_ref", []):
            cited.append(entry["id"])
    if graded:
        return "the submission", sorted(graded)
    if cited:
        return "the printed problem", sorted(cited)
    # No conjecture row is not the same as no record. A submission whose
    # *construction* is checked, rather than whose claim is transcribed, lands on
    # a registry artifact row instead -- which is where MAIS issue #6 is, and why
    # a sweep of `conjectures.yaml` alone reports it as unrecorded when it is not.
    artifacts = sorted(
        result["id"]
        for result in registry["results"]
        if key in result.get("original_source_refs", [])
    )
    if artifacts:
        return "an artifact row, not a graded claim", artifacts
    return "nothing", []


def render_mais_solutions(registry: dict, conjectures: dict) -> str:
    """Submitted solutions to MAIS open problems, and what checking them found.

    These are other people's mathematics. The page exists because the work is
    otherwise invisible: a submission whose construction the atlas machine-checks
    shows up on the public page as an atlas result, and the person who filed it
    does not show up at all.

    Three columns say three different things, and the point of the layout is that
    they cannot be collapsed. `Verdict` is whether the mathematics checks.
    `Grade answers to` is which artifact a ledger row transcribes. `Rows` is where
    the ledger records it. A submission can be fully proved and still be graded
    against the printed problem rather than against itself.
    """
    sources = registry["source_catalog"]
    entries = [
        (key, value, value["mais_solution"])
        for key, value in sources.items()
        if value.get("mais_solution")
    ]

    def issue_number(key: str) -> int:
        return int(key.split("-")[2])

    entries.sort(key=lambda row: issue_number(row[0]))
    counts: dict[str, int] = {}
    for _, _, block in entries:
        counts[block["verdict"]] = counts.get(block["verdict"], 0) + 1

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# MAIS submitted solutions, and what checking them found",
        "",
        "Solutions other people filed against the "
        "[MAIS](https://github.com/Math-for-AI-Safety/MAIS) open-problems agenda, which "
        f"this repository transcribed and checked. **{len(entries)}** are recorded: "
        + ", ".join(
            f"**{counts[verdict]}** `{verdict}`"
            for verdict in MAIS_VERDICTS
            if verdict in counts
        )
        + ".",
        "",
        "This is other people's mathematics. Checking it is not co-authorship, and",
        "a verdict here is a machine check against a pinned artifact -- never peer",
        "review, and never a statement that a submission is accepted upstream.",
        "Issue bodies are editable in place, so every row rests on a recorded body",
        "hash and an edit invalidates it.",
        "",
        "## Reading the columns",
        "",
        "**Verdict** is whether the mathematics checks:",
        "",
    ]
    lines += [f"- `{verdict}` — {gloss}" for verdict, gloss in MAIS_VERDICTS.items()]
    lines += [
        "",
        "**Grade answers to** is a different question: which artifact the ledger row",
        "*transcribes*. A row names one graded source, because one fidelity grade",
        "cannot answer to two artifacts of different genre at once. A row graded",
        "against the submission is a verdict on its own wording; a row graded against",
        "the printed problem is a verdict on print that cites the submission for a",
        "witness or an argument. **The two columns are independent** — issue #30 is",
        "graded against the agenda and its submitted claim is proved anyway.",
        "",
        "| Issue | Problem | Filed by | Verdict | Grade answers to | Rows |",
        "|---|---|---|---|---|---|",
    ]
    for key, source, block in entries:
        number = issue_number(key)
        locator = source.get("locator")
        issue = f"[#{number}]({locator})" if locator else f"#{number}"
        target, rows = mais_grade_target(key, conjectures, registry)
        row_text = ", ".join(f"`{row}`" for row in rows) or "—"
        lines.append(
            f"| {issue} | {block['problem']} | {block.get('filed_by') or '—'} "
            f"| `{block['verdict']}` | {target} | {row_text} |"
        )
    lines.append("")
    for key, source, block in entries:
        number = issue_number(key)
        locator = source.get("locator")
        heading = f"## MAIS issue #{number} — {block['problem']}"
        lines += [
            heading,
            "",
            f"- **Locator:** <{locator}>" if locator else "- **Locator:** —",
            f"- **Verdict:** `{block['verdict']}`",
        ]
        if block.get("candidate_lean"):
            lines.append(
                f"- **The submission, transcribed:** `{block['candidate_lean']}`"
            )
        if source.get("content_sha256"):
            lines.append(f"- **Body sha256:** `{source['content_sha256']}`")
        lines += [
            "",
            f"**Submitted.** {block['submitted']}",
            "",
            f"**Checked.** {block['checked']}",
            "",
        ]
    return "\n".join(lines)


def render_landscape_index(registry: dict) -> str:
    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Landscape Index",
        "",
        "First-class atlas formalizations and public Lean surface recorded in",
        "[`registry.yaml`](../../registry.yaml) — results the workbench develops,",
        "reproduces, or exposes on its own account. Statement-match grades are",
        "reported per catalogued source and are not affected by entries here.",
        "Narrative provenance remains in [`external-formalizations.md`](../provenance/external-formalizations.md).",
        "How these results stand to one another, and which are characterizations rather",
        "than point impossibilities, is in [`relations.md`](relations.md).",
        "",
        "| ID | Name | Framework | Atlas / source declarations | Root import | Reproduction |",
        "|---|---|---|---|---|---|",
    ]
    for entry in artifact_rows(registry):
        atlas_declarations = code_list(
            sorted(
                {
                    declaration["atlas_declaration"]
                    for declaration in (entry.get("lean_artifact") or {}).get("declarations", [])
                }
            )
        )
        for record in entry["formalizations"]:
            declarations = atlas_declarations or code_list(record_declarations(record)) or "—"
            root = "yes" if entry.get("root_import") else "no"
            repro = record.get("build_command") or "—"
            if repro != "—":
                repro = _inline_code(repro)
            lines.append(
                f"| {entry['id']} | {entry['name']} | {record['framework']} | "
                f"{declarations} | {root} | {repro} |"
            )
    lines.append("")
    return "\n".join(lines)


RELATION_KIND_GLOSS = {
    "BUILDS_ON": "the source row's Lean proofs call the target row's declarations",
    "INSTANTIATES": "the source row is the target's general statement at a specific model",
    "REFINES": "the source row gives a sharper form of the target's statement",
    "BOUNDARY_PARTNER": "one rules something out, the other constructs something nearby; "
    "the note states the model delta",
}

STATABILITY_GLOSS = {
    "EXTERNAL_ONLY": "a formalization exists and is reproduced outside the atlas; no atlas Lean is owed",
    "TRIAGED_DISTINCT": "candidates were examined and found distinct, so a fresh formalization is owed",
    "CANDIDATE_LEAD": "an artifact is identified and not yet adjudicated — a reading task, not a proving task",
    "BLOCKED_ON_PRIMITIVE": "a named primitive is missing; the `missing` list is the work order",
    "UNTRIAGED": "nobody has compared the source to the tree",
}

ESCAPE_AXIS_GLOSS = {
    "RESTRICT_CLASS": "narrow the quantified class until the obstruction's witness is no longer in it",
    "ADD_INFORMATION": "give the observer, regulator or learner a more informative input",
    "RELAX_EXACTNESS": "accept an approximation where the result demands exact recovery",
    "MOVE_TO_PRIOR": "replace worst-case over a class by an average over a prior",
    "ADD_RESOURCE": "raise a bounded resource the statement holds fixed — capacity, budget, queries, time",
    "WEAKEN_UNIFORMITY": "ask for the conclusion per instance rather than uniformly over the class",
}

ESCAPE_ROUTE_STATUS_GLOSS = {
    "FORMALIZED": "a declaration in this tree proves the weakened statement; the route is checked",
    "STATED": "the atlas says precisely what the weakening is, and proves nothing about it",
    "NAMED_ONLY": "named as a direction in prose; neither stated precisely nor proved",
}

RESULT_SHAPE_GLOSS = {
    "CHARACTERIZATION": "necessary and sufficient — says what *is* achievable as well as what is not",
    "BOUND": "an inequality, so it degrades rather than switching off",
    "ACHIEVABILITY": "a construction attaining something",
    "POINT_IMPOSSIBILITY": "rules out one extreme configuration",
    "INFRASTRUCTURE": "definitions and transfer lemmas, no standalone claim",
}


def _blueprint_entries(registry: dict) -> list[dict]:
    """One entry per concept: the claim, what realizes it, and what stands in the way.

    A *concept* here is a ledger row that asserts something — a row with an
    `informal_claim`. Artifact rows are deliberately excluded: they record a
    formalization standing on its own account, so they have a declaration and no
    sentence for it to realize, which is the wrong shape for this index.
    """
    locations = declaration_locations()
    entries = []
    for result in registry["results"]:
        claim = result.get("informal_claim")
        if not claim:
            continue
        declarations = [
            record["atlas_declaration"]
            for record in (result.get("lean_artifact") or {}).get("declarations", [])
            if record.get("atlas_declaration")
        ]
        modules = sorted(
            {
                record["module"]
                for record in result.get("formalizations") or []
                if isinstance(record.get("module"), str)
                and record["module"].startswith("AISafetyAtlas")
            }
        )
        statability = result.get("statability") or {}
        entries.append(
            {
                "id": result["id"],
                "name": result["name"],
                "claim": claim,
                "tags": result.get("tags", []),
                "declarations": [
                    {"name": name, "location": locations.get(name)} for name in declarations
                ],
                "modules": modules,
                "realized": bool(declarations or modules),
                "statability": statability.get("verdict"),
                "missing": statability.get("missing", []),
                "escape_routes": [
                    {"axis": route["axis"], "status": route["status"]}
                    for route in result.get("escape_routes") or []
                ],
            }
        )
    return sorted(entries, key=lambda e: e["id"])


def render_blueprint(registry: dict) -> str:
    """The comprehension layer: informal claim <-> declaration, both directions.

    Every other generated view in this repository names *declarations*. A reader
    who has a Lean name and wants the sentence it realizes, or who has a claim
    and wants to know whether anything realizes it, had nowhere to look.

    Deliberately narrow. This does not model a concept graph, and it is not a
    `leanblueprint`: it is the two-way index that the rows already contain and
    nothing exposed. Rows with no Lean appear here as first-class entries with
    their statability verdict, because a claim nothing realizes is exactly what
    a reader most often needs to find.
    """
    entries = _blueprint_entries(registry)
    realized = [entry for entry in entries if entry["realized"]]
    unrealized = [entry for entry in entries if not entry["realized"]]

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Blueprint: claims and what realizes them",
        "",
        "Every other generated view here names **declarations**. This one names **claims**,",
        "and links each to the Lean that realizes it — in both directions, so a reader",
        "holding a theorem name can find the sentence it was written for.",
        "",
        f"**{len(realized)}** of **{len(entries)}** claim rows are realized by atlas Lean; "
        f"**{len(unrealized)}** are not and say why in "
        "[`uncovered-rows.md`](uncovered-rows.md).",
        "",
        "The machine-readable form is [`blueprint.json`](../agent/blueprint.json), which",
        "carries the reverse index — declaration name to claim — and the file and line of",
        "every declaration. Parsing the table below is not an API.",
        "",
        "**What this is not.** It is not a concept graph and not a `leanblueprint`: no",
        "concept has a definition here independent of the row that states it, and nothing",
        "is claimed about how two claims relate — that is",
        "[`relations.md`](relations.md)'s question. It is the two-way index the rows",
        "already contained and nothing exposed.",
        "",
        "## Claims with Lean",
        "",
        "| Claim | Realized by | Escape routes |",
        "|---|---|---|",
    ]
    for entry in realized:
        names = entry["declarations"] or [{"name": module} for module in entry["modules"]]
        shown = ", ".join(f"`{item['name']}`" for item in names[:4])
        if len(names) > 4:
            shown += f" (+{len(names) - 4})"
        routes = (
            ", ".join(f"`{route['axis']}`" for route in entry["escape_routes"]) or "—"
        )
        lines.append(
            f"| **{entry['id']}** — {_md_cell(entry['name'])}<br>{_md_cell(entry['claim'])} "
            f"| {shown} | {routes} |"
        )

    lines += [
        "",
        "## Claims with no Lean",
        "",
        "A claim nothing realizes is the entry a reader most often needs, and the one an",
        "index built from declarations can never show. The verdict says what was checked.",
        "",
        "| Claim | Verdict | Missing |",
        "|---|---|---|",
    ]
    for entry in unrealized:
        missing = ", ".join(f"`{item}`" for item in entry["missing"]) or "—"
        verdict = f"`{entry['statability']}`" if entry["statability"] else "—"
        lines.append(
            f"| **{entry['id']}** — {_md_cell(entry['name'])}<br>{_md_cell(entry['claim'])} "
            f"| {verdict} | {missing} |"
        )
    lines.append("")
    return "\n".join(lines) + "\n"


def render_blueprint_json(registry: dict) -> str:
    """`blueprint.json` — the two-way index, for a program rather than a reader."""
    entries = _blueprint_entries(registry)
    reverse: dict[str, str] = {}
    for entry in entries:
        for declaration in entry["declarations"]:
            reverse[declaration["name"]] = entry["id"]
    payload = {
        "schema_version": 1,
        "generated_by": "scripts/generate_registry_views.py",
        "note": (
            "Claims and what realizes them, both directions. `claims` is keyed by "
            "ledger id and carries the informal sentence, the atlas declarations "
            "realizing it with their file and line, and -- when nothing realizes "
            "it -- the statability verdict saying what was checked. "
            "`declaration_to_claim` is the reverse index: given a Lean name, the "
            "claim it was written for. A declaration absent from that index is not "
            "unclaimed mathematics; most atlas declarations are supporting lemmas "
            "and only the ones a ledger row names appear here."
        ),
        "claim_count": len(entries),
        "realized_count": sum(1 for entry in entries if entry["realized"]),
        "claims": {entry["id"]: entry for entry in entries},
        "declaration_to_claim": dict(sorted(reverse.items())),
    }
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


def render_statability(registry: dict) -> str:
    """Why each uncovered row is uncovered — the map read as a work order.

    The ledger has always recorded *that* a row carries no atlas Lean. A count
    is not a queue: "query the map before proposing work" needs the map to
    answer, and until this view existed it could only answer *how many*.

    `UNTRIAGED` is deliberately a verdict rather than an absence. It is the
    honest answer for most rows, and printing it is what stops "nobody has
    looked" from being indistinguishable from "somebody looked, and this is
    what they found".
    """
    results = registry["results"]
    rows = [entry for entry in results if entry.get("statability")]
    by_verdict = Counter(entry["statability"]["verdict"] for entry in rows)
    order = [
        "BLOCKED_ON_PRIMITIVE",
        "TRIAGED_DISTINCT",
        "CANDIDATE_LEAD",
        "UNTRIAGED",
        "EXTERNAL_ONLY",
    ]

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Uncovered rows, and why",
        "",
        "Every ledger row that carries no atlas Lean, with the reason recorded rather than",
        "left for a reader to infer. **Every such row must carry a verdict** — "
        "`scripts/validate_registry.py` fails without one, so this page cannot quietly",
        "develop holes as the ledger grows.",
        "",
        f"**{len(rows)}** rows carry no atlas Lean, out of **{len(results)}**. "
        + ", ".join(f"**{by_verdict.get(v, 0)}** {v}" for v in order if by_verdict.get(v))
        + ".",
        "",
        "Two things this page is not. It is **not a backlog**: `EXTERNAL_ONLY` rows are",
        "finished work, and reproducing them in Lean would be duplication under",
        "[`lean-parsimony.md`](../agent/policy/lean-parsimony.md) rather than coverage. And",
        "an `UNTRIAGED` verdict is **not** a claim that a result is hard, easy, or blocked —",
        "only that nobody has read the source against the tree.",
        "",
        "## Verdicts",
        "",
        "| Verdict | Meaning |",
        "|---|---|",
    ]
    for verdict in order:
        lines.append(f"| `{verdict}` | {STATABILITY_GLOSS[verdict]} |")

    lines += [
        "",
        "## The queue",
        "",
        "In the order worth working: what is blocked, what is owed a proof, what is owed a",
        "read, and what is owed a look.",
        "",
        "| Row | Verdict | Missing | What was checked |",
        "|---|---|---|---|",
    ]
    for verdict in order:
        for entry in sorted(rows, key=lambda e: e["id"]):
            record = entry["statability"]
            if record["verdict"] != verdict:
                continue
            missing = record.get("missing")
            missing_cell = ", ".join(f"`{item}`" for item in missing) if missing else "—"
            lines.append(
                f"| {entry['id']} — {_md_cell(entry['name'])} | `{verdict}` | "
                f"{missing_cell} | {_md_cell(record['note'])} |"
            )

    lines += [
        "",
        "## Blocking primitives recorded elsewhere",
        "",
        "No row on this page is `BLOCKED_ON_PRIMITIVE` today, and that is a fact about",
        "where the blocks fall rather than a claim that nothing is blocked. The two the",
        "tree does record both sit on rows that already carry Lean, so they are partial-",
        "coverage blocks and not reasons a row is empty:",
        "",
        "| What is blocked | Missing primitive | Recorded in |",
        "|---|---|---|",
        "| Armstrong's Proposition 10 (`BY-011`), and MAIS-O1 / MAIS-O16 against "
        "`AISafetyAtlas.Logic.loeb` | resource-bounded complexity — proof-length metrics, "
        "arithmetized bounded provability, expansion certificates | "
        "[`v0.7` release notes](../releases/v0.7.md), and the "
        "`mais-open-problems-2026` source entry |",
        "| A second consumer for the measure-theoretic `Control` layer | a probability "
        "measure on `Wireheading`'s environment class with finite-range observables | "
        "the blocked-consumer table in `AISafetyAtlas/Control.lean` |",
        "",
        "Both are the shape a `BLOCKED_ON_PRIMITIVE` verdict is for: a named absence with",
        "a named consumer waiting on it. A row here earning that verdict is an improvement",
        "on `UNTRIAGED`, because it converts a gap in reading into a gap in vocabulary.",
        "",
    ]
    return "\n".join(lines) + "\n"


def render_escape_routes(registry: dict) -> str:
    """What you weaken to get out from under each obstruction.

    An impossibility on its own does not help anyone build. The routes out are
    the part a designer reads, and until this view existed they lived in module
    docstrings where nothing could check them and no consumer could find them.

    The status column is the point. A route the tree *proves* reopens and a
    route someone named in a docstring are different claims, and one table that
    did not separate them would be a worse artifact than no table.
    """
    results = registry["results"]
    routed = [entry for entry in results if entry.get("escape_routes")]
    routes = [(entry, route) for entry in routed for route in entry["escape_routes"]]
    by_status = Counter(route["status"] for _, route in routes)

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Escape routes",
        "",
        "Every obstruction in this ledger rules something out. This page records, for the",
        "rows where anyone has decided it, **what you weaken to get out from under it** —",
        "and how much of that weakening the atlas actually establishes.",
        "",
        f"Coverage: **{len(routes)} routes** across **{len(routed)} rows**, out of "
        f"**{len(results)}** results. "
        + ", ".join(
            f"**{by_status.get(status, 0)}** {status}"
            for status in ("FORMALIZED", "STATED", "NAMED_ONLY")
        )
        + ".",
        "",
        "**A row with no route here is not a claim that its result is inescapable.** It is",
        "a claim that nobody has decided the routes, exactly as an untyped row in",
        "[`relations.md`](relations.md) is read. This view is a pilot; it was seeded by",
        "lifting the routes the tree already asserted in prose, not by inventing new ones.",
        "",
        "## Why the status column carries the weight",
        "",
        "An escape route is a claim about what happens when a hypothesis is dropped, and",
        "the build checks no such claim: a module compiles whether the route out is real,",
        "vacuous, or backwards. So the three statuses are graded apart, and only the first",
        "names a theorem.",
        "",
        "| Status | Meaning |",
        "|---|---|",
    ]
    for status in ("FORMALIZED", "STATED", "NAMED_ONLY"):
        lines.append(f"| `{status}` | {ESCAPE_ROUTE_STATUS_GLOSS[status]} |")

    lines += [
        "",
        "## Axes",
        "",
        "| Axis | What it weakens |",
        "|---|---|",
    ]
    for axis, gloss in sorted(ESCAPE_AXIS_GLOSS.items()):
        lines.append(f"| `{axis}` | {gloss} |")

    lines += [
        "",
        "## Routes",
        "",
        "| Result | Axis | Status | Proved by | What survives, and what it costs |",
        "|---|---|---|---|---|",
    ]
    for entry in sorted(routed, key=lambda e: e["id"]):
        for route in sorted(entry["escape_routes"], key=lambda r: r["axis"]):
            lean = route.get("lean")
            proved = f"`{lean}`" if lean else "—"
            target = route.get("target")
            if target:
                proved = f"{proved} · {target}" if lean else target
            lines.append(
                f"| {entry['id']} — {_md_cell(entry['name'])} | `{route['axis']}` | "
                f"`{route['status']}` | {proved} | {_md_cell(route['note'])} |"
            )

    lines += [
        "",
        "## How to add one",
        "",
        "Add an `escape_routes` entry to the row in [`registry.yaml`](../../registry.yaml):",
        "an `axis` from the vocabulary, a `status`, and a `note` saying what survives the",
        "weakening **and what it costs**. `lean` is required exactly when the status is",
        "`FORMALIZED`, and is resolved against the elaborated declaration index, so a route",
        "naming a renamed theorem fails the gate rather than reading as verified.",
        "",
        "Grading a route `FORMALIZED` because a nearby theorem exists is the failure this",
        "field is most exposed to. `BY-004` is the worked example of refusing it: Ashby's",
        "bound is an inequality, so *more capacity* is plainly the direction out, and the",
        "route is still `NAMED_ONLY` — because the declaration that would prove it states",
        "in its own docstring that it is a necessary condition only and constructs no",
        "regulator.",
        "",
    ]
    return "\n".join(lines) + "\n"


def render_relations(registry: dict) -> str:
    """Typed edges and statement shapes — the ledger read as a graph.

    Deliberately a pilot. `related_result_ids` records adjacency for 19 rows;
    only the self-knowledge cluster has been typed so far, because deciding
    whether an edge is a code dependency, an instantiation, a sharpening, or a
    boundary pair is judgement, and judgement backfilled in bulk is guesswork.
    A row with no typed edge is not an assertion that it has none.
    """
    results = registry["results"]
    by_id = {entry["id"]: entry for entry in results}
    shaped = [entry for entry in results if entry.get("result_shape")]
    typed = [entry for entry in results if entry.get("relations")]
    edge_count = sum(len(entry["relations"]) for entry in typed)
    untyped_rows = sum(1 for entry in results if entry.get("related_result_ids"))

    lines = [
        "<!-- Generated by scripts/generate_registry_views.py; do not edit directly. -->",
        "# Relations and statement shapes",
        "",
        "The ledger as a graph. `related_result_ids` in "
        "[`registry.yaml`](../../registry.yaml) records *that* two results are related;",
        "`relations` records *how*, and `result_shape` records what kind of statement a",
        "row makes at all.",
        "",
        f"Coverage: **{edge_count} typed edges** across **{len(typed)} rows**, and "
        f"**{len(shaped)} rows** carry a shape, out of **{len(results)}** results "
        f"({untyped_rows} of which record untyped adjacency).",
        "This is a pilot scoped to the self-knowledge cluster. An untyped row is not a",
        "claim that the row has no relations — it is a claim that nobody has decided them.",
        "",
        "## Why shape matters",
        "",
        "A point impossibility rules out one corner of a design space and says little",
        "about the rest. A characterization says what *is* achievable as well as what is",
        "not. Recording which is which makes the difference visible without reading each",
        "row's prose.",
        "",
        "| Shape | Meaning | Rows |",
        "|---|---|---|",
    ]
    for shape, gloss in sorted(RESULT_SHAPE_GLOSS.items()):
        rows = [entry["id"] for entry in shaped if entry["result_shape"] == shape]
        lines.append(f"| `{shape}` | {gloss} | {', '.join(sorted(rows)) or '—'} |")

    lines += [
        "",
        "## Edge kinds",
        "",
        "| Kind | Meaning |",
        "|---|---|",
    ]
    for kind, gloss in sorted(RELATION_KIND_GLOSS.items()):
        lines.append(f"| `{kind}` | {gloss} |")

    lines += [
        "",
        "## Typed edges",
        "",
        "| From | Kind | To | Why |",
        "|---|---|---|---|",
    ]
    for entry in sorted(typed, key=lambda e: e["id"]):
        for edge in sorted(entry["relations"], key=lambda e: (e["kind"], e["target"])):
            target = edge["target"]
            name = by_id[target]["name"]
            note = _md_cell(edge.get("note") or "—")
            lines.append(
                f"| {entry['id']} | `{edge['kind']}` | {target} — {_md_cell(name)} | {note} |"
            )

    lines += [
        "",
        "## Boundary pairs",
        "",
        "The pairs worth reading together: an impossibility and a nearby construction.",
        "These are **not** formal dualities — the two sides rarely share a model, which is",
        "why every such edge is required to carry the delta.",
        "",
    ]
    pairs = [
        (entry, edge)
        for entry in typed
        for edge in entry["relations"]
        if edge["kind"] == "BOUNDARY_PARTNER"
    ]
    if not pairs:
        lines.append("None recorded.")
    for entry, edge in sorted(pairs, key=lambda p: (p[0]["id"], p[1]["target"])):
        other = by_id[edge["target"]]
        lines += [
            f"### {entry['id']} ↔ {other['id']}",
            "",
            f"- **{entry['id']}** ({entry.get('result_shape', 'unshaped')}) — {entry['name']}",
            f"- **{other['id']}** ({other.get('result_shape', 'unshaped')}) — {other['name']}",
            "",
            edge["note"],
            "",
        ]
    return "\n".join(lines).rstrip() + "\n"


def render_state_snapshot(registry: dict, conjectures: dict) -> str:
    """Generated block embedded in STATE.md so hand counts cannot drift (R7-1).

    Every line says which population it counts. An earlier version computed
    declaration types and Lean-bearing rows over claim rows alone while calling
    them "registry", so STATE reported 13 rows and 12 wrappers against the
    status page's 22 and 14 — two generated files, one ledger, one run, and no
    way for a reader to tell which was wrong.
    """
    results = claim_rows(registry)
    covered = sum(
        has_reproduced_relationship(result, COVERAGE_RELATIONSHIPS) for result in results
    )
    related_only = sum(
        not has_reproduced_relationship(result, COVERAGE_RELATIONSHIPS)
        and has_reproduced_relationship(result, {"RELATED"})
        for result in results
    )
    artifacts = [
        declaration
        for result in results
        if result["lean_artifact"] is not None
        for declaration in result["lean_artifact"]["declarations"]
    ]
    lean_rows = sum(result["lean_artifact"] is not None for result in results)
    bridges = sum(a["type"] == "BRIDGE" for a in artifacts)
    wrappers = sum(a["type"] == "WRAPPER" for a in artifacts)
    # Only REVIEWED is a reviewed bridge. STATEMENT_REVIEWED accepts the encoded
    # statement and withholds the AI-system interpretation, so counting it here
    # would report an interpretation nobody signed.
    reviewed = sum(result.get("ai_interpretation_status") == "REVIEWED" for result in results)
    statement_reviewed = sum(
        result.get("ai_interpretation_status") == "STATEMENT_REVIEWED" for result in results
    )
    candidates = sum(
        len(result.get("candidate_formalizations") or []) for result in results
    )
    landscape_entries = artifact_rows(registry)
    landscape_root = sum(bool(e.get("root_import")) for e in landscape_entries)
    all_lean_rows = sum(
        result["lean_artifact"] is not None for result in registry["results"]
    )
    bridge_total, bridge_reviewed, bridge_statement = bridge_review_counts(registry)
    lines = [
        STATE_START,
        "<!-- Generated by scripts/generate_registry_views.py; do not edit by hand. -->",
        f"- Declarations recorded in the registry: **{len(all_declarations(registry))}**"
        f" (claim-row WRAPPER **{wrappers}** / BRIDGE **{bridges}**).",
        f"- Results stating a source claim: **{len(results)}**;"
        f" recording a formalization only: **{len(landscape_entries)}**"
        f" (**{landscape_root}** on the public root import).",
        f"- AI-system bridges (`BRIDGE` declarations): **{bridge_total}**:"
        f" **{bridge_reviewed}** interpretation-reviewed, **{bridge_statement}**"
        " statement-reviewed only. Source-claim rows with a reviewed AI"
        f" interpretation: **{reviewed}**; statement-reviewed only:"
        f" **{statement_reviewed}** (a row-level flag, a different unit).",
        # "0 of 0" reads as a failure state rather than an unused mechanism.
        (
            f"- Open conjectures: **{open_conjectures(conjectures)}**"
            f" of **{conjecture_rows(conjectures)}** recorded; the ledger also"
            f" holds **{rows_of_kind(conjectures, 'target')}** determine-problem"
            " targets. Problems the atlas cannot state carry no row at all and"
            " are recorded against their source directory, so this line does not"
            " count them; a resolved row states which printed clause it covers,"
            " and one of them (CONJ-003) is true only because its class is empty."
            if conjectures["conjectures"]
            else "- Open conjectures: **0**; none recorded yet."
        ),
        f"- Claim results with statement-match (`EXACT`/`EQUIVALENT`):"
        f" **{covered}**; with `RELATED`-only formalization: **{related_only}**."
        " Counts are claim rows, not records: an artifact row's grade is on the"
        " row and never in this number.",
        f"- Rows carrying atlas Lean: **{all_lean_rows}**"
        f" (**{lean_rows}** of them claim rows);"
        f" catalogued candidate leads: **{candidates}**.",
        STATE_END,
    ]
    return "\n".join(lines)


def _read_version(path: Path, pattern: str) -> str:
    match = re.search(pattern, path.read_text(encoding="utf-8"))
    if not match:
        raise ValueError(f"could not read version from {path.relative_to(ROOT)}")
    return match.group(1)


def package_version() -> str:
    """Package version from lakefile.toml, cross-checked against CITATION.cff."""
    lake = _read_version(LAKEFILE, r'(?m)^\s*version\s*=\s*"([^"]+)"')
    citation = _read_version(CITATION, r'(?m)^\s*version\s*:\s*"?([^"\s]+)"?')
    if lake != citation:
        raise ValueError(
            f"version mismatch: lakefile.toml {lake!r} != CITATION.cff {citation!r}"
        )
    return lake


def latest_release_doc() -> str | None:
    """Highest vX.Y release note under docs/releases (committed source of truth)."""
    versions = [
        m.group(1)
        for path in RELEASES_DIR.glob("v*.md")
        if (m := re.fullmatch(r"v(\d+(?:\.\d+)*)", path.stem))
    ]
    if not versions:
        return None
    return max(versions, key=lambda v: tuple(int(p) for p in v.split(".")))


def render_release_status() -> str:
    """Release/version block for STATE.md, derived only from committed sources.

    Deliberately does not embed a git tag: the agent-gate checkout does not fetch
    tags, and a release commit predates its own tag, so a tag value cannot round-trip
    through the pre-merge --check. The canonical published set is named, not copied.
    """
    version = package_version()
    latest = latest_release_doc()
    release_line = (
        f"[`docs/releases/v{latest}.md`](docs/releases/v{latest}.md)"
        if latest is not None
        else "none recorded"
    )
    lines = [
        RELEASE_START,
        "<!-- Generated by scripts/generate_registry_views.py; do not edit by hand. -->",
        f"- Package version: **`{version}`** "
        "(`lakefile.toml`, cross-checked against `CITATION.cff`).",
        f"- Latest recorded release note: {release_line}.",
        "- Published releases are the repository's git tags / GitHub Releases —"
        " that list, not this file, is the canonical published set.",
        RELEASE_END,
    ]
    return "\n".join(lines)


def _splice(text: str, start_marker: str, end_marker: str, generated: str) -> str:
    start = text.find(start_marker)
    end = text.find(end_marker)
    if start < 0 or end < start:
        raise ValueError(
            "STATE.md generated markers are missing or out of order; "
            f"expected {start_marker!r} … {end_marker!r}"
        )
    end += len(end_marker)
    return text[:start] + generated + text[end:]


SOURCE_BASE = "https://github.com/mbrcic/ai-safety-formalization-atlas/blob/main"
# Rows with no source claim. Labelled rather than left blank, because an empty
# byline reads as missing data. Not highlighted: these modules' own docstrings
# say the mathematics is standard, and dressing packaging as discovery is the
# failure this ledger exists to prevent.
OWN_WORK_ATTRIBUTION = "Workbench infrastructure"
# The leading character is any Lean identifier start, not any ASCII one. An
# `[A-Za-z_]` anchor silently dropped every declaration named with a Greek
# letter — `Δ`, `Δ_add`, `Δmix_congr` — from the index, which is a lookup that
# fails open: the name resolves to nothing and the reader falls back to grep.
_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+|private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+"
    r"((?!\d)[\w'!?₀-₉]+(?:\.(?!\d)[\w'!?₀-₉]+)*)"
)
_NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][\w.']*)")
# `section` has to be tracked even though it contributes nothing to a name:
# its `end` is indistinguishable from a namespace's, so a scope stack that
# ignores `section` pops the enclosing namespace at the section's end and every
# later declaration resolves under a truncated prefix. Four ledger declarations
# were unreachable under their real names that way — `Preference.ReasonableLanguage`'s
# two propositions and two `Inference` figures. The public page never asked for
# those four, so nothing rendered wrong and nothing failed; the defect surfaced
# only once the agent index started resolving every declaration and reported them.
_SECTION_RE = re.compile(r"^\s*section(?:\s+[A-Za-z_][\w.']*)?\s*$")
_END_RE = re.compile(r"^\s*end(?:\s+[A-Za-z_][\w.']*)?\s*$")


def declaration_locations() -> dict[str, tuple[str, int]]:
    """Map every atlas declaration to the repository-relative file and line it is defined at.

    Resolved by reading the Lean sources rather than guessing a path from the
    namespace: `AISafetyAtlas.Knowledge.Knowable` could live in `Knowledge.lean`
    or `Knowledge/Knowable.lean`, and only the file knows which.
    """
    index: dict[str, tuple[str, int]] = {}
    for path in sorted((ROOT / "AISafetyAtlas").rglob("*.lean")) + [
        ROOT / "AISafetyAtlas.lean"
    ]:
        relative = path.relative_to(ROOT).as_posix()
        # (name, contributes_to_the_namespace_path); sections carry `None`.
        stack: list[tuple[str | None, bool]] = []
        for number, line in enumerate(
            path.read_text(encoding="utf-8").splitlines(), start=1
        ):
            opened = _NS_RE.match(line)
            if opened:
                stack.append((opened.group(1), True))
                continue
            if _SECTION_RE.match(line):
                stack.append((None, False))
                continue
            if _END_RE.match(line) and stack:
                stack.pop()
                continue
            declared = _DECL_RE.match(line)
            if declared:
                prefix = [name for name, scoping in stack if scoping and name]
                name = ".".join(prefix + [declared.group(1)])
                index.setdefault(name, (relative, number))
    return index


def declaration_sources() -> dict[str, str]:
    """Map every atlas declaration to a permalink at its definition."""
    return {
        name: f"{SOURCE_BASE}/{relative}#L{number}"
        for name, (relative, number) in declaration_locations().items()
    }


def result_source_link(result: dict, sources: dict[str, str]) -> str | None:
    """Where to send a reader who wants to check the claim themselves."""
    artifact = result.get("lean_artifact")
    if artifact:
        for declaration in artifact["declarations"]:
            link = sources.get(declaration["atlas_declaration"])
            if link:
                return link
    for formalization in result.get("formalizations") or []:
        repository = formalization.get("repository")
        if repository and "mbrcic/ai-safety-formalization-atlas" not in repository:
            return repository
    # A claim row whose formalization is in-tree but which contributes no
    # artifact row still has declarations a reader can open; without this the
    # row renders unlinked, which is worse than sending them to the first one.
    for formalization in result.get("formalizations") or []:
        for declaration in formalization.get("declarations") or []:
            link = sources.get(declaration)
            if link:
                return link
    return None


def render_site_results(registry: dict) -> str:
    """The results table on the public page, grouped by `public.group`.

    Hand-editing the page between the markers is a gate failure, which is the
    point: the descriptions live on the rows they describe, so a row that
    changes cannot leave a stale sentence on the front page.
    """
    sources = declaration_sources()
    entries: dict[str, list[tuple[str, str, str, str | None, str | None]]] = {
        group: [] for group in PUBLIC_GROUPS
    }
    for result in registry["results"]:
        public = result.get("public")
        if not public:
            continue
        entries[public["group"]].append(
            (
                public.get("title") or result["name"],
                public["summary"],
                public["use"],
                result_source_link(result, sources),
                public.get("attribution"),
            )
        )

    lines = [
        SITE_RESULTS_START,
        "<!-- Generated by scripts/generate_registry_views.py; do not edit by hand. -->",
    ]
    for group in PUBLIC_GROUPS:
        rows = entries[group]
        if not rows:
            continue
        lines.append(f"  <h3>{group}</h3>")
        lines.append('  <div class="scroll"><table><tbody>')
        for name, summary, use, link, credit in sorted(rows, key=lambda row: row[0]):
            # Ledger prose is data, not markup. It carries `&`, `<`, and quotes
            # in ordinary mathematical writing, and an unescaped `<` silently
            # eats the rest of a row. Escaping here also means a registry note
            # can never inject markup into the published page.
            name_h = html.escape(name)
            summary_h = html.escape(summary)
            use_h = html.escape(use)
            title = (
                f'<a href="{html.escape(link, quote=True)}">{name_h}</a>'
                if link
                else name_h
            )
            # Credit sits under the name, not inside the sentence: it is whose
            # result this is, which is a different fact from what the result says.
            byline = (
                f'<div class="attrib">{html.escape(credit)}</div>' if credit else ""
            )
            lines.append(
                f'    <tr><td class="rname">{title}{byline}</td>'
                f'<td class="rwhat">{summary_h} <b>Use:</b> {use_h}</td></tr>'
            )
        lines.append("  </tbody></table></div>")
    lines.append(SITE_RESULTS_END)
    return "\n".join(lines)


def render_site_mais(registry: dict, conjectures: dict) -> str:
    """The submitted-solutions table on the public page.

    This publishes verdicts on mathematics other people wrote, under their own
    handles, so it is the one generated block on the page where being wrong costs
    someone else something. Three rules follow. The verdict word is printed
    verbatim from the closed ledger vocabulary rather than paraphrased into
    "verified", which would flatten `PARTIAL` and `CONDITIONAL` into a claim no
    row makes. What was submitted is printed beside what was checked, so a reader
    can see the gap where there is one. And every string is escaped, because
    ledger prose carries `<` and `&` in ordinary mathematical writing and this
    text is not ours to reword.

    The handles come from the ledger's own citations. They are here because the
    contribution is already on this page without them: the issue-#6 construction
    is published as an atlas result, credited to no one.
    """
    sources = registry["source_catalog"]
    entries = [
        (key, value, value["mais_solution"])
        for key, value in sources.items()
        if value.get("mais_solution")
    ]
    entries.sort(key=lambda row: int(row[0].split("-")[2]))

    lines = [
        SITE_MAIS_START,
        "<!-- Generated by scripts/generate_registry_views.py; do not edit by hand. -->",
        '  <div class="scroll"><table>',
        "    <thead><tr><th>Problem</th><th>Verdict</th>"
        "<th>What was submitted, and what checking it found</th></tr></thead>",
        "    <tbody>",
    ]
    for key, source, block in entries:
        number = int(key.split("-")[2])
        locator = source.get("locator")
        problem = html.escape(block["problem"])
        name = (
            f'<a href="{html.escape(locator, quote=True)}">{problem}</a>'
            if locator
            else problem
        )
        who = f"issue #{number}"
        if block.get("filed_by"):
            who += f" \u00b7 {html.escape(block['filed_by'])}"
        lines.append(
            f'      <tr><td class="rname">{name}'
            f'<div class="attrib">{who}</div></td>'
            f'<td class="rname"><code>{html.escape(block["verdict"])}</code></td>'
            f'<td class="rwhat">{html.escape(block["submitted"])} '
            f'<b>Checked:</b> {html.escape(block["checked"])}</td></tr>'
        )
    lines += ["    </tbody>", "  </table></div>", SITE_MAIS_END]
    return "\n".join(lines)


def render_site(site: str, registry: dict, conjectures: dict) -> str:
    site = _splice(
        site, SITE_RESULTS_START, SITE_RESULTS_END, render_site_results(registry)
    )
    return _splice(
        site,
        SITE_MAIS_START,
        SITE_MAIS_END,
        render_site_mais(registry, conjectures),
    )


def render_state(state: str, registry: dict, conjectures: dict) -> str:
    state = _splice(
        state,
        STATE_START,
        STATE_END,
        render_state_snapshot(registry, conjectures),
    )
    state = _splice(state, RELEASE_START, RELEASE_END, render_release_status())
    return state


def render_readme(readme: str, registry: dict, conjectures: dict) -> str:
    results = claim_rows(registry)
    covered = sum(
        has_reproduced_relationship(result, COVERAGE_RELATIONSHIPS)
        for result in results
    )
    related_only = sum(
        not has_reproduced_relationship(result, COVERAGE_RELATIONSHIPS)
        and has_reproduced_relationship(result, {"RELATED"})
        for result in results
    )
    artifacts = [
        declaration
        for result in results
        if result["lean_artifact"] is not None
        for declaration in result["lean_artifact"]["declarations"]
    ]
    # See the note in the STATE snapshot builder: STATEMENT_REVIEWED is not a
    # reviewed bridge.
    reviewed = sum(result.get("ai_interpretation_status") == "REVIEWED" for result in results)
    statement_reviewed = sum(
        result.get("ai_interpretation_status") == "STATEMENT_REVIEWED" for result in results
    )
    landscape_entries = artifact_rows(registry)
    landscape_root = sum(bool(e.get("root_import")) for e in landscape_entries)
    bridge_total, bridge_reviewed, bridge_statement = bridge_review_counts(registry)
    # Absolute workbench capital. No denominators: a denominator reads as a
    # completion target, and no single source defines what this workbench owes.
    generated = "\n".join(
        [
            README_START,
            "| Metric | Current |",
            "|---|---:|",
            f"| Declarations recorded in the registry | **{len(all_declarations(registry))}** |",
            f"| Results stating a source claim | **{len(results)}** |",
            f"| Results recording a formalization only | "
            f"**{len(landscape_entries)}** ({landscape_root} on root import) |",
            f"| AI-system bridges (`BRIDGE` declarations) | **{bridge_total}**:"
            f" {bridge_reviewed} interpretation-reviewed,"
            f" {bridge_statement} statement-reviewed only |",
            f"| Source-claim rows with a reviewed AI interpretation | **{reviewed}**"
            f" (+{statement_reviewed} statement-reviewed only) |",
            f"| Open conjectures | **{open_conjectures(conjectures)}** |",
            f"| Claim results with statement-match | **{covered}** |",
            f"| Claim results with `RELATED`-only formalization | **{related_only}** |",
            "",
            "`EXACT`/`EQUIVALENT` = conservative citation grade (completely",
            "formalization-covered source statements). `RELATED` = value-based scoped",
            "formalization, with documented deltas; it does **not by itself** mean",
            "unfinished, but postponed until justified (paper residuals stay in",
            "provenance). The two grade rows count **claim results**, not",
            "formalization records: one result may carry several, and an artifact",
            "row's own grade is never in these numbers. Detail:",
            "[formalization status](docs/status/formalization-status.md);",
            "[by mathematical area](docs/status/by-area.md);",
            "per-source reports under [`docs/status/sources/`](docs/status/sources/).",
            README_END,
        ]
    )
    start = readme.find(README_START)
    end = readme.find(README_END)
    if start < 0 or end < start:
        raise ValueError("README generated-scope markers are missing or out of order")
    end += len(README_END)
    readme = readme[:start] + generated + readme[end:]
    # Same file, same pass: two update() calls on one path would each start from
    # a different snapshot and the later write would revert the earlier splice.
    return _splice(readme, ROUTING_START, ROUTING_END, render_routing())


def render_lean(registry: dict) -> str:
    artifact_declarations = [
        declaration["atlas_declaration"]
        for result in registry["results"]
        if result["lean_artifact"] is not None
        for declaration in result["lean_artifact"]["declarations"]
    ]
    declarations = unique(artifact_declarations)
    lines = ["module", "", "import AISafetyAtlas"]
    # A facade deliberately kept off the root import still publishes
    # declarations, and `#check` on a name the harness never imported fails as
    # an unknown identifier rather than as the missing import it is. The import
    # is emitted only when a declaration actually comes from that facade, so the
    # list cannot outlive the row that needs it.
    lines.extend(
        f"import {module}"
        for module in OFF_ROOT_FACADES
        if any(declaration.startswith(module + ".") for declaration in declarations)
    )
    lines.extend(
        [
            "",
            "/-! Generated by `scripts/generate_registry_views.py`; do not edit directly. -/",
            "",
        ]
    )
    lines.extend(f"#check {declaration}" for declaration in declarations)
    lines.append("")
    return "\n".join(lines)


def compact_formalization(record: dict) -> dict:
    """Agent-facing formalization fields with one normalized declaration list."""
    return {
        "framework": record.get("framework"),
        "relationship": record.get("relationship"),
        "reproduced": record.get("reproduced"),
        "declarations": record_declarations(record),
        "module": record.get("module"),
        "repository": record.get("repository"),
        "version": record.get("version"),
    }


def declaration_entry(
    declaration: dict, locations: dict[str, tuple[str, int]]
) -> dict:
    """One declaration, with where to open it when the source is in this tree.

    `file`/`line` are omitted rather than nulled when the name does not resolve —
    vendored and external declarations have no in-tree definition site, and an
    entry that is present but empty reads as a broken lookup.
    """
    name = declaration["atlas_declaration"]
    entry: dict = {"atlas_declaration": name, "type": declaration["type"]}
    located = locations.get(name)
    if located is not None:
        entry["file"], entry["line"] = located
    return entry


def compact_result(result: dict, locations: dict[str, tuple[str, int]] | None = None) -> dict:
    """Compact survey row for agent lookup without loading full registry.yaml.

    Each declaration carries the file and line it is defined at, so a reader can
    open it directly. Without them the name alone forces a repository-wide search
    per lookup, which is the cost this index exists to avoid.
    """
    locations = locations if locations is not None else {}
    lean = result.get("lean_artifact")
    lean_out = None
    if lean is not None:
        lean_out = {
            "declarations": [
                declaration_entry(declaration, locations)
                for declaration in lean.get("declarations") or []
            ]
        }
    return {
        "id": result["id"],
        "name": result["name"],
        "ai_interpretation_status": result.get("ai_interpretation_status"),
        "informal_claim": result.get("informal_claim"),
        "formalizations": [
            compact_formalization(record)
            for record in result.get("formalizations") or []
        ],
        "lean_artifact": lean_out,
        "candidate_count": len(result.get("candidate_formalizations") or []),
    }


def render_agent_by_id(registry: dict) -> str:
    """Compact BY-### / CLM-* / LAND-* index for agents (token-cheap vs full registry)."""
    locations = declaration_locations()
    payload = {
        "schema_version": 1,
        "generated_by": "scripts/generate_registry_views.py",
        "note": (
            "Compact agent lookup over the single results ledger. Prefer this over "
            "registry.yaml; open the full YAML only for one id when notes or "
            "candidate-formalization detail is required. A row with an informal "
            "claim states something a source asserted; a row without one records a "
            "formalization standing on its own account. Each atlas declaration "
            "carries the file and line it is defined at, so opening one needs no "
            "repository search."
        ),
        "claim_count": len(claim_rows(registry)),
        "artifact_count": len(artifact_rows(registry)),
        "results_by_id": {
            result["id"]: compact_result(result, locations)
            for result in registry["results"]
        },
    }
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


def compact_search_result(record: dict) -> dict:
    """Keep queries and non-zero corpus hits only (drop empty zero matrices)."""
    hits: dict[str, dict] = {}
    for corpus, hit in (record.get("candidate_hits") or {}).items():
        count = int(hit.get("hit_count") or 0)
        if count <= 0:
            continue
        paths = list(hit.get("paths") or [])[:SEARCH_SUMMARY_MAX_PATHS]
        hits[corpus] = {
            "hit_count": count,
            "matched_queries": list(hit.get("matched_queries") or []),
            "paths": paths,
        }
    return {
        "queries": list(record.get("queries") or []),
        "hits": hits,
        "total_hit_count": sum(item["hit_count"] for item in hits.values()),
    }


def render_agent_search_summary(search_evidence: dict) -> str:
    """Token-cheap discovery summary; prefer over formalization-search.json."""
    results = search_evidence.get("results") or {}
    compact_results = {
        result_id: compact_search_result(record)
        for result_id, record in results.items()
    }
    with_hits = sum(
        1 for record in compact_results.values() if record["total_hit_count"] > 0
    )
    payload = {
        "schema_version": 1,
        "generated_by": "scripts/generate_registry_views.py",
        "note": (
            "Compact discovery summary. Prefer this over "
            "docs/provenance/formalization-search.json. Full path lists and "
            "per-query zero counts live only in the full evidence file."
        ),
        "searched_on": search_evidence.get("searched_on"),
        "corpora": list((search_evidence.get("corpora") or {}).keys()),
        "result_count": len(compact_results),
        "results_with_hits": with_hits,
        "results": compact_results,
    }
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


def update(path: Path, expected: str, check: bool) -> bool:
    actual = path.read_text(encoding="utf-8") if path.exists() else None
    if actual == expected:
        return False
    if check:
        print(
            f"generated file is out of date: {path.relative_to(ROOT)}",
            file=sys.stderr,
        )
        return True
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(expected, encoding="utf-8", newline="\n")
    print(f"updated {path.relative_to(ROOT)}")
    return False


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--check",
        action="store_true",
        help="fail instead of writing when generated files are stale",
    )
    args = parser.parse_args()

    registry = json.loads(REGISTRY.read_text(encoding="utf-8"))
    conjectures = json.loads(CONJECTURES.read_text(encoding="utf-8"))
    tasks = json.loads(TASKS.read_text(encoding="utf-8"))
    search_evidence = json.loads(SEARCH_EVIDENCE.read_text(encoding="utf-8"))
    source_review = json.loads(SOURCE_REVIEW.read_text(encoding="utf-8"))
    source_review_dispositions = json.loads(
        SOURCE_REVIEW_DISPOSITIONS.read_text(encoding="utf-8")
    )
    readme = README.read_text(encoding="utf-8")
    state = STATE.read_text(encoding="utf-8")
    site = SITE_PAGE.read_text(encoding="utf-8")

    stale = False
    stale |= update(
        SITE_PAGE, render_site(site, registry, conjectures), args.check
    )
    stale |= update(STATUS, render_status(registry, search_evidence), args.check)
    stale |= update(BY_AREA, render_by_area(registry), args.check)
    stale |= update(
        AGENT_INDEX,
        _splice(
            AGENT_INDEX.read_text(encoding="utf-8"),
            ROUTING_START,
            ROUTING_END,
            render_routing(),
        ),
        args.check,
    )
    stale |= update(CONTRIBUTOR_TASKS, render_contributor_tasks(tasks), args.check)
    stale |= update(
        CONJECTURE_CHECKS, render_conjecture_checks(conjectures), args.check
    )
    stale |= update(
        SURVEY_SOURCE_REPORT, render_survey_source_report(registry), args.check
    )
    stale |= update(
        SOURCE_CATALOG_REPORT,
        render_source_catalog(registry, source_review, conjectures),
        args.check,
    )
    stale |= update(
        SOURCE_REVIEW_REPORT,
        render_source_review(
            registry, source_review, source_review_dispositions
        ),
        args.check,
    )
    stale |= update(
        MAIS_SOURCE_REPORT,
        render_mais_source_report(registry, conjectures),
        args.check,
    )
    # The source index discovers report files from this directory. Generate
    # reports first so a newly added report is listed in the same run rather
    # than appearing only after a second regeneration.
    stale |= update(SOURCE_INDEX, render_source_index(registry), args.check)
    stale |= update(LANDSCAPE_INDEX, render_landscape_index(registry), args.check)
    stale |= update(RELATIONS, render_relations(registry), args.check)
    stale |= update(ESCAPE_ROUTES, render_escape_routes(registry), args.check)
    stale |= update(STATABILITY, render_statability(registry), args.check)
    stale |= update(BLUEPRINT, render_blueprint(registry), args.check)
    stale |= update(BLUEPRINT_JSON, render_blueprint_json(registry), args.check)
    stale |= update(APPLICATIONS, render_applications(registry), args.check)
    stale |= update(
        MAIS_SOLUTIONS, render_mais_solutions(registry, conjectures), args.check
    )
    stale |= update(
        AGENT_BY_ID, render_agent_by_id(registry), args.check
    )
    stale |= update(
        AGENT_SEARCH_SUMMARY,
        render_agent_search_summary(search_evidence),
        args.check,
    )
    stale |= update(
        README, render_readme(readme, registry, conjectures), args.check
    )
    stale |= update(LEAN_CHECKS, render_lean(registry), args.check)
    stale |= update(
        STATE, render_state(state, registry, conjectures), args.check
    )
    if stale:
        raise SystemExit(1)


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    # The documented workflow is edit-ledger, regenerate, gate — so this script
    # is the first thing a malformed ledger meets, before any validator has had
    # a chance to say what is wrong with it. A traceback here reports that the
    # generator broke; the validator reports which field did.
    try:
        main()
    except (AttributeError, TypeError, KeyError, IndexError) as error:
        print(
            f"generate_registry_views: the ledger is malformed ({error!r}).\n"
            "Run `python3 scripts/validate_registry.py` for the field and the "
            "reason.",
            file=sys.stderr,
        )
        raise SystemExit(1) from None

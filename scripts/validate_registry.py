#!/usr/bin/env python3
"""Validate the JSON-compatible YAML survey registry without third-party packages."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
from typing import Any, NoReturn, cast
from urllib.parse import urlsplit

from validate_current_state import lean_code_without_comments_or_strings


ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "registry.yaml"
SEARCH_EVIDENCE = ROOT / "docs/provenance/formalization-search.json"
DECLARATION_INDEX = ROOT / "docs/status/declaration-index.json"
PROJECT_REPOSITORY = "https://github.com/mbrcic/ai-safety-formalization-atlas"
IN_TREE_VERSION = "IN_TREE"
REVISION_SHAPE = re.compile(r"\b[0-9a-f]{40}\b")
_PINNED_ENVIRONMENT: tuple[str, frozenset[str]] | None = None


def pinned_environment() -> tuple[str, frozenset[str]]:
    """The toolchain and dependency revisions this checkout actually builds at.

    Read once from `lean-toolchain` and `lake-manifest.json`, which are the
    copies Lake itself uses, so neither can drift from what a build does.
    """
    global _PINNED_ENVIRONMENT
    if _PINNED_ENVIRONMENT is None:
        toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
        revisions = {
            package["rev"]
            for package in manifest.get("packages", [])
            if isinstance(package.get("rev"), str)
        }
        _PINNED_ENVIRONMENT = (toolchain, frozenset(revisions))
    return _PINNED_ENVIRONMENT


def fail(message: str) -> NoReturn:
    print(f"registry error: {message}", file=sys.stderr)
    raise SystemExit(1)


def require_mapping(value: object, message: str) -> dict[str, Any]:
    """Return `value` as a mapping, or fail with a reason a contributor can act on.

    A ledger is edited by hand, so wrong shapes arrive routinely. Reaching
    `.get` or `sorted` on one produced an AttributeError or TypeError — a
    traceback in CI says only that the validator broke, not that the data did.
    """
    if not isinstance(value, dict):
        fail(message)
    # A JSON object is `dict[str, Any]`; `isinstance` can only narrow to
    # `dict[Unknown, Unknown]`, whose key type defeats every later subscript.
    return cast("dict[str, Any]", value)


def require_text(value: object, message: str) -> str:
    """Return `value` as a non-empty string, or fail. Whitespace is not content."""
    if not isinstance(value, str) or not value.strip():
        fail(message)
    return value


def require_text_list(value: object, message: str) -> list[str]:
    """Return a list of non-empty strings, or fail without leaking a traceback."""
    if not isinstance(value, list) or any(
        not isinstance(item, str) or not item.strip() for item in value
    ):
        fail(message)
    return cast("list[str]", value)


def declaration_name(value: object, message: str) -> str:
    name = require_text(value, message)
    if any(character.isspace() for character in name) or any(
        delimiter in name for delimiter in (";", ",")
    ):
        fail(
            f"{message}; declaration names must be one identifier per list entry"
        )
    return name


def declaration_names(value: object, message: str) -> list[str]:
    """Validate declaration-name containers and reject packed prose.

    A semicolon-separated blob defeats per-declaration provenance and makes
    generated views unable to link or check individual names.  Keep the
    delimiter out of the data model instead of trying to split arbitrary prose
    in the validator.
    """
    names = require_text_list(value, message)
    if not names:
        fail(message)
    if any(
        any(character.isspace() for character in name)
        or any(delimiter in name for delimiter in (";", ","))
        for name in names
    ):
        fail(f"{message}; declaration names must be one identifier per list entry")
    return names


def valid_http_url(value: object) -> bool:
    if not isinstance(value, str) or any(character.isspace() for character in value):
        return False
    parsed = urlsplit(value)
    return parsed.scheme in {"http", "https"} and bool(parsed.netloc)


# A `lake build` target shaped like a Lean module: dotted, every segment
# starting with a capital. Deliberately narrow, so prose inside a recorded
# command is not mistaken for a target.
LEAN_MODULE_SHAPE = re.compile(r"^[A-Z][A-Za-z0-9_']*(?:\.[A-Z][A-Za-z0-9_']*)+$")


def exact_file(root: Path, relative: Path) -> bool:
    """Whether ``relative`` is a file below ``root`` with exact path spelling.

    Lean module names are case-sensitive even when a contributor's filesystem is
    not.  ``Path.is_file()`` alone treats ``Aisafetyatlas`` as
    ``AISafetyAtlas`` on default macOS volumes, turning a broken build target
    into a passing validator result.
    """
    current = root
    for component in relative.parts:
        try:
            names = {entry.name for entry in current.iterdir()}
        except OSError:
            return False
        if component not in names:
            return False
        current /= component
    return current.is_file()


def lean_module_exists(module: str) -> bool:
    """Whether a dotted module name resolves, in this tree or a Lake package."""
    rel = Path(module.replace(".", "/") + ".lean")
    if exact_file(ROOT, rel):
        return True
    packages = ROOT / ".lake" / "packages"
    if packages.is_dir():
        for package in packages.iterdir():
            if exact_file(package, rel):
                return True
    return False


def lean_module_name(path: Path) -> str:
    """Return the dotted Lean module name for a repository-relative source."""
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def lean_import_header(source: str) -> str:
    """Return the leading region of a Lean file that can contain imports.

    Lean requires every `import` to precede the first command, so the import
    graph is determined by a few hundred bytes at the top of each file. Masking
    comments and strings across the whole file to find them cost 0.35s per
    validator run — over a hundred runs in one gate pass, on a tree whose
    largest vendored file is 141 KB and entirely irrelevant to its own imports.

    Scanning stops at the first line that is neither blank, a comment, `module`,
    `prelude`, `set_option`, nor an import. Block comments are tracked so a
    `/-! … -/` header does not end the scan early.
    """
    lines: list[str] = []
    depth = 0
    for line in source.splitlines():
        stripped = line.strip()
        if depth:
            lines.append(line)
            depth += stripped.count("/-") - stripped.count("-/")
            continue
        if stripped.startswith("/-"):
            lines.append(line)
            depth += stripped.count("/-") - stripped.count("-/")
            continue
        if (
            not stripped
            or stripped.startswith("--")
            or stripped.startswith("module")
            or stripped.startswith("prelude")
            or stripped.startswith("set_option")
            or stripped.startswith("import")
            or stripped.startswith("public import")
        ):
            lines.append(line)
            continue
        break
    return "\n".join(lines)


def read_lean_header(path: Path, chunk: int = 16384) -> str:
    """Read only as much of a Lean file as its import header can occupy.

    Complements `lean_import_header`: that bounds the scan, this bounds the I/O.
    If the header consumes the whole chunk the file is re-read in full, so a very
    long docstring cannot silently truncate the import graph.
    """
    with path.open("r", encoding="utf-8") as handle:
        head = handle.read(chunk)
        if len(head) < chunk:
            return head
    # The chunk can end inside a line. Only whole lines say whether the header is over.
    whole_lines = head[: head.rfind("\n") + 1].rstrip()
    if len(lean_import_header(whole_lines)) < len(whole_lines):
        return head
    return path.read_text(encoding="utf-8")


# Matched per line, not with `re.M` over the whole header. Under `re.M` the
# leading `^\s*` can consume newlines, so the engine rescans blank runs for every
# starting position: 0.37 s across the tree against 0.002 s here, and this is
# called once per Lean file on every validator run.
IMPORT_LINE = re.compile(r"\s*(?:public\s+)?import\s+(.+)$")


def local_imports(source: str, local_modules: set[str]) -> set[str]:
    """Read local imports without treating external packages as atlas modules."""
    source = lean_code_without_comments_or_strings(lean_import_header(source))
    imports: set[str] = set()
    for line in source.splitlines():
        if "import" not in line:
            continue
        match = IMPORT_LINE.match(line)
        if match:
            imports.update(
                token for token in match.group(1).split() if token in local_modules
            )
    return imports


def root_import_closure() -> tuple[set[str], set[str]]:
    """Compute the actual local module closure of the public root facade.

    The result-level ``root_import`` flag is published metadata, so it must be
    checked against the same import graph that determines whether a declaration
    is reachable from ``AISafetyAtlas``. Direct-import membership is not enough:
    a facade may re-export a nested module through an intermediate import.
    """
    sources = {
        lean_module_name(path): path
        for path in (ROOT / "AISafetyAtlas").rglob("*.lean")
    }
    root = ROOT / "AISafetyAtlas.lean"
    sources["AISafetyAtlas"] = root
    modules = set(sources)
    graph = {
        module: local_imports(read_lean_header(path), modules)
        for module, path in sources.items()
    }
    closure: set[str] = set()
    pending = list(graph["AISafetyAtlas"])
    while pending:
        module = pending.pop()
        if module in closure:
            continue
        closure.add(module)
        pending.extend(graph.get(module, set()) - closure)
    return modules, closure


def normalize_module_name(value: str) -> str:
    """Accept the historical slash/``.lean`` spelling as a module name."""
    return value.removesuffix(".lean").replace("/", ".")


MAIS_VERDICTS = {"CHECKED", "PARTIAL", "CONDITIONAL", "STATED_ONLY"}
MAIS_SOLUTION_FIELDS = {
    "problem",
    "filed_by",
    "verdict",
    "submitted",
    "checked",
    "candidate_lean",
}
SOURCE_ROLES = {"directory", "work"}
SCOPE_DELTA_FIELDS = {"summary", "evidence"}
NOVELTY_CHECK_ID = re.compile(r"NC-\d{3}")
NOVELTY_CHECK_FIELDS = {
    "id",
    "claim",
    "asserted_in",
    "searched_on",
    "searched_by",
    "corpora",
    "method",
    "found",
    "scope_limits",
}
NOVELTY_FOLLOWUP_FIELDS = {
    "corpus",
    "framework",
    "repository",
    "version",
    "scope",
    "searched_on",
    "searched_by",
    "queries",
    "candidate_hits",
    "review",
    "scope_limits",
}
GIT_REVISION = re.compile(r"[0-9a-f]{40}")
GRADED_RELATIONSHIPS = {"EXACT", "EQUIVALENT", "RELATED"}
ISO_DATE = re.compile(r"\d{4}-\d{2}-\d{2}")
BRIDGE_STATUS_VALUES = {"HUMAN_REVIEW", "STATEMENT_REVIEWED", "REVIEWED"}
# Typed edges between results, and the shape of statement a row makes.
# Deliberately small: four kinds and five shapes are what the current ledger
# actually needs, and a taxonomy nobody has to use is a taxonomy nobody checks.
RELATION_KIND_VALUES = {"BOUNDARY_PARTNER", "BUILDS_ON", "INSTANTIATES", "REFINES"}

# How an obstruction is escaped: which hypothesis you weaken to get out from
# under it. An impossibility alone does not help anyone build, and the routes
# out are the part a designer actually reads. These are deliberately *not*
# `relation_kind` values: a relation is an edge between two ledger rows, and
# most escape routes point at no row at all — "relax exactness" is a direction,
# not a result someone has written down here.
ESCAPE_AXIS_VALUES = {
    "RESTRICT_CLASS",
    "ADD_INFORMATION",
    "RELAX_EXACTNESS",
    "MOVE_TO_PRIOR",
    "ADD_RESOURCE",
    "WEAKEN_UNIFORMITY",
}

# How much of the route is actually established here. The three are ordered and
# the distinction is the whole point of the field: a route the tree *proves*
# reopens and a route someone *named in a docstring* are different claims, and
# recording them at one status would be the overclaim this ledger exists to
# prevent.
ESCAPE_ROUTE_STATUS_VALUES = {"FORMALIZED", "STATED", "NAMED_ONLY"}

# Why a row carries no atlas Lean. The ledger has always recorded *that* a row
# is uncovered; the count alone is a map with no work order on it, and "query
# the map before proposing work" needs the map to answer. These verdicts are
# evidence-bearing: each says what was checked, so an untriaged row is visibly
# untriaged rather than indistinguishable from one somebody decided about.
STATABILITY_VALUES = {
    "EXTERNAL_ONLY",
    "TRIAGED_DISTINCT",
    "CANDIDATE_LEAD",
    "BLOCKED_ON_PRIMITIVE",
    "UNTRIAGED",
}
RESULT_SHAPE_VALUES = {
    "ACHIEVABILITY",
    "BOUND",
    "CHARACTERIZATION",
    "INFRASTRUCTURE",
    "POINT_IMPOSSIBILITY",
}
# The public page renders `public` verbatim, so these are the rows' own words
# about themselves rather than a separate marketing copy that can drift.
# Kept in step with PUBLIC_GROUPS in generate_registry_views.py.
PUBLIC_FIELDS = {"group", "summary", "use"}
PUBLIC_OPTIONAL_FIELDS = {"title", "attribution"}
PUBLIC_GROUP_VALUES = {
    "Limits of verification",
    "Limits of self-knowledge and reflection",
    "What an observer can recover",
    "Limits of control and regulation",
    "Learning and generalization",
    "Preferences, rewards and incentives",
    "Aggregation and multi-agent structure",
    "Composition and interpretability",
    "Assembled from other proof assistants",
}
BRIDGE_REVIEW_DIR = "docs/interpretation-reviews/"
BRIDGE_REVIEW_FIELDS = {
    "reviewer",
    "date",
    "statement_reviewed",
    "interpretation_reviewed",
    "evidence",
}
CANDIDATE_LEAD_FIELDS = {
    "repository",
    "revision",
    "framework",
    "license",
    "declaration",
    "inspection_state",
    "relationship_review",
    "notes",
}
CANDIDATE_INSPECTION_STATES = {"UNVERIFIED", "SOURCE_INSPECTED", "REPRODUCED"}
CANDIDATE_REVIEW_STATES = {
    "PENDING",
    "EXACT",
    "EQUIVALENT",
    "RELATED",
    "DISTINCT",
    "UNCLEAR",
}


def validate_review_record(label: str, status: str, review, *, field: str) -> None:
    """Enforce the review lifecycle: HUMAN_REVIEW carries no evidence; any graduated
    status supplies a complete, consistent record.

    Used at two scopes. A claim row's `interpretation_review` is about that row's
    `informal_claim`. A `BRIDGE` declaration's `review` is about *that
    declaration*, which is the unit a human actually reviews: a row may own four
    bridges saying four different things, so one label on the row cannot say which
    of them a reviewer signed.
    """
    if status == "HUMAN_REVIEW":
        if review is not None:
            fail(f"{label} is HUMAN_REVIEW and must not carry a {field} record")
        return
    review = require_mapping(
        review, f"{label} review status {status} requires a {field} record"
    )
    missing = BRIDGE_REVIEW_FIELDS - review.keys()
    if missing:
        fail(f"{label} {field} missing fields: {sorted(missing)}")
    if not isinstance(review["statement_reviewed"], bool) or not isinstance(
        review["interpretation_reviewed"], bool
    ):
        fail(f"{label} {field} review flags must be booleans")
    for name in ("reviewer", "date", "evidence"):
        require_text(
            review.get(name),
            f"{label} {field} must record {name} as a non-empty string",
        )
    # A review is dated evidence. An unparseable date is a review nobody can
    # place against the statement it reviewed.
    if not ISO_DATE.fullmatch(review["date"]):
        fail(f"{label} {field} date must be an ISO date: {review['date']!r}")
    if not review["statement_reviewed"]:
        fail(f"{label} graduated review status requires statement_reviewed to be true")
    if status == "REVIEWED" and not review["interpretation_reviewed"]:
        fail(f"{label} REVIEWED requires interpretation_reviewed to be true")
    if status == "STATEMENT_REVIEWED" and review["interpretation_reviewed"]:
        fail(f"{label} STATEMENT_REVIEWED must not claim interpretation_reviewed; use REVIEWED")
    # A label nobody can chase is not a review. The evidence has to be a file
    # that exists, under the directory reviews live in.
    evidence = review["evidence"]
    if not evidence.startswith(BRIDGE_REVIEW_DIR):
        fail(f"{label} {field} evidence must live under {BRIDGE_REVIEW_DIR}: {evidence!r}")
    if not (ROOT / evidence).is_file():
        fail(f"{label} {field} evidence does not exist: {evidence!r}")


def validate_interpretation_review(result_id: str, result: dict) -> None:
    """A claim row's own AI reading. Bridge declarations carry their own label."""
    validate_review_record(
        result_id,
        result["ai_interpretation_status"],
        result.get("interpretation_review"),
        field="interpretation_review",
    )

def validate_candidate_formalizations(result_id: str, result: dict) -> None:
    """Structured non-coverage leads: manually discovered formalizations that are
    not yet accepted as coverage. They never substitute for a `formalizations` entry."""
    leads = result.get("candidate_formalizations", [])
    if not isinstance(leads, list):
        fail(f"{result_id} candidate_formalizations must be a list")
    for index, lead in enumerate(leads):
        lead = require_mapping(
            lead, f"{result_id} candidate_formalizations[{index}] must be an object"
        )
        missing = CANDIDATE_LEAD_FIELDS - lead.keys()
        if missing:
            fail(f"{result_id} candidate lead {index} missing fields: {sorted(missing)}")
        if not valid_http_url(lead["repository"]):
            fail(f"{result_id} candidate lead {index} has an invalid repository URL")
        # `if not lead.get(...)` accepted any truthy value, so a list read as a
        # recorded revision. A lead is provenance; provenance is text.
        for field in ("revision", "declaration", "notes"):
            require_text(
                lead.get(field),
                f"{result_id} candidate lead {index} must record {field} as "
                "a non-empty string",
            )
        if (
            not isinstance(lead["inspection_state"], str)
            or lead["inspection_state"] not in CANDIDATE_INSPECTION_STATES
        ):
            fail(f"{result_id} candidate lead {index} has unknown inspection_state {lead['inspection_state']!r}")
        if (
            not isinstance(lead["relationship_review"], str)
            or lead["relationship_review"] not in CANDIDATE_REVIEW_STATES
        ):
            fail(f"{result_id} candidate lead {index} has unknown relationship_review {lead['relationship_review']!r}")


def main() -> None:
    try:
        data = json.loads(REGISTRY.read_text(encoding="utf-8"))
        search_evidence = json.loads(SEARCH_EVIDENCE.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        fail(str(error))

    # The elaborated public surface, used to resolve escape-route pointers. The
    # index is generated from Lean rather than from source text
    # (`generate_declaration_index.py`), so a route that names a renamed theorem
    # fails here instead of reading as verified. Absence is tolerated: the index
    # is a build product, and `check_cited_declarations` is the check that
    # insists on it being present and current.
    atlas_declaration_names: set[str] = set()
    if DECLARATION_INDEX.exists():
        try:
            index = json.loads(DECLARATION_INDEX.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as error:
            fail(f"docs/status/declaration-index.json is unreadable: {error}")
        atlas_declaration_names = {
            entry["name"]
            for entry in index.get("declarations", [])
            if isinstance(entry, dict) and isinstance(entry.get("name"), str)
        }

    data = require_mapping(data, "registry.yaml must contain an object")
    survey = require_mapping(data.get("survey", {}), "survey must be an object")
    results = data.get("results")
    sources = data.get("source_catalog")
    vocabulary = require_mapping(
        data.get("vocabulary", {}), "vocabulary must be an object"
    )
    search_evidence = require_mapping(
        search_evidence, "formalization-search.json must contain an object"
    )

    if data.get("schema_version") != 3:
        fail("registry.yaml must use schema version 3")

    if not isinstance(results, list):
        fail("results must be a list")
    sources = require_mapping(sources, "source_catalog must be an object")

    # One ledger, two kinds of row. A claim row states something a source
    # asserted; an artifact row records a formalization that stands on its own.
    # Closure is a property of the catalogued source, not of the file: the BY
    # block stays contiguous and complete, and everything else is open.
    expected_count = survey.get("expected_result_count")
    if not isinstance(expected_count, int) or expected_count < 1:
        fail("survey.expected_result_count must be a positive integer")
    actual_ids: list[str] = []
    for index, result in enumerate(results):
        result = require_mapping(result, f"result {index} must be an object")
        actual_ids.append(
            require_text(result.get("id"), f"result {index} id must be a non-empty string")
        )
    if len(set(actual_ids)) != len(actual_ids):
        fail("result IDs must be unique")
    survey_ids = [i for i in actual_ids if i and i.startswith("BY-")]
    expected_ids = [f"BY-{number:03d}" for number in range(1, expected_count + 1)]
    if survey_ids != expected_ids:
        fail(
            f"survey rows must be contiguous BY-001..BY-{expected_count:03d} in order; "
            "the catalogued survey is closed"
        )
    # Three prefixes, and the prefix says what the row is, not where it came
    # from. `BY-###` is the closed survey block. `CLM-*` is a claim from any
    # other source — without it, a claim from AISI or MAIS had to borrow the
    # LAND- namespace, which the documentation reserves for artifacts, so a
    # ledger described as source-neutral could only admit a new source by
    # contradicting its own vocabulary. `LAND-*` is a formalization standing on
    # its own account.
    bad = [
        i
        for i in actual_ids
        if not re.fullmatch(r"(BY-\d{3}|CLM-[A-Z0-9-]+|LAND-[A-Z0-9-]+)", i or "")
    ]
    if bad:
        fail(f"result ids must be BY-###, CLM-*, or LAND-*: {bad}")

    relationship_values = set(
        require_text_list(
            vocabulary.get("relationship"),
            "relationship vocabulary must be a list of non-empty strings",
        )
    )
    artifact_values = set(
        require_text_list(
            vocabulary.get("lean_artifact_type"),
            "lean_artifact_type vocabulary must be a list of non-empty strings",
        )
    )
    license_values = set(
        require_text_list(
            vocabulary.get("spdx_license"),
            "spdx_license vocabulary must be a list of non-empty strings",
        )
    )
    bridge_status_values = set(
        require_text_list(
            vocabulary.get("ai_interpretation_status"),
            "ai_interpretation_status vocabulary must be a list of non-empty strings",
        )
    )
    if bridge_status_values != BRIDGE_STATUS_VALUES:
        fail(
            "ai_interpretation_status vocabulary must contain exactly "
            "HUMAN_REVIEW, STATEMENT_REVIEWED, and REVIEWED"
        )
    if not license_values:
        fail("spdx_license vocabulary must not be empty")

    # How one result stands to another, and what shape of statement it is.
    # Both are controlled for the same reason `tag` is: an unchecked kind makes
    # the generated relation view a place where anyone can assert any structure.
    # `relationship` is deliberately *not* reused here — that field grades a
    # statement against its source, which is a different axis entirely.
    relation_kind_values = set(
        require_text_list(
            vocabulary.get("relation_kind"),
            "relation_kind vocabulary must be a list of non-empty strings",
        )
    )
    if relation_kind_values != RELATION_KIND_VALUES:
        fail(
            "relation_kind vocabulary must contain exactly "
            "BOUNDARY_PARTNER, BUILDS_ON, INSTANTIATES, and REFINES"
        )
    # The escape-route vocabularies. Controlled for the same reason as
    # `relation_kind`: an open axis list turns the generated escape-route view
    # into a place where anyone can assert any way out.
    escape_axis_values = set(
        require_text_list(
            vocabulary.get("escape_axis"),
            "escape_axis vocabulary must be a list of non-empty strings",
        )
    )
    if escape_axis_values != ESCAPE_AXIS_VALUES:
        fail(
            "escape_axis vocabulary must contain exactly "
            + ", ".join(sorted(ESCAPE_AXIS_VALUES))
        )
    escape_status_values = set(
        require_text_list(
            vocabulary.get("escape_route_status"),
            "escape_route_status vocabulary must be a list of non-empty strings",
        )
    )
    if escape_status_values != ESCAPE_ROUTE_STATUS_VALUES:
        fail(
            "escape_route_status vocabulary must contain exactly FORMALIZED, "
            "STATED, and NAMED_ONLY"
        )
    statability_values = set(
        require_text_list(
            vocabulary.get("statability"),
            "statability vocabulary must be a list of non-empty strings",
        )
    )
    if statability_values != STATABILITY_VALUES:
        fail(
            "statability vocabulary must contain exactly "
            + ", ".join(sorted(STATABILITY_VALUES))
        )
    result_shape_values = set(
        require_text_list(
            vocabulary.get("result_shape"),
            "result_shape vocabulary must be a list of non-empty strings",
        )
    )
    if result_shape_values != RESULT_SHAPE_VALUES:
        fail(
            "result_shape vocabulary must contain exactly ACHIEVABILITY, BOUND, "
            "CHARACTERIZATION, INFRASTRUCTURE, and POINT_IMPOSSIBILITY"
        )

    # Mathematical area, the axis a contributor navigates by. A controlled
    # vocabulary rather than free text: an unchecked tag fragments the by-area
    # view silently, and a view nobody can trust is a view nobody reads.
    tag_values = vocabulary.get("tag")
    tag_values = require_text_list(
        vocabulary.get("tag"),
        "tag vocabulary must be a non-empty list of non-empty strings",
    )
    if not tag_values:
        fail("tag vocabulary must be a non-empty list")
    if sorted(tag_values) != list(tag_values):
        fail("tag vocabulary must be sorted")
    if len(set(tag_values)) != len(tag_values):
        fail("tag vocabulary must not repeat a tag")
    tag_values = set(tag_values)

    universal_result_fields = {"id", "name", "tags", "notes", "formalizations", "lean_artifact"}
    # What any claim row owes, whatever source it came from.
    required_claim_fields = {
        "id",
        "name",
        "informal_claim",
        "original_source_refs",
        "tags",
        "formalizations",
        "lean_artifact",
        "ai_safety_relevance",
        "ai_interpretation_status",
        "notes",
    }
    # ...and what only a survey row owes. `paper_reference` restates the
    # survey's own bibliography column and `survey_proof_assessment` records how
    # that survey argued its row — neither is a question another source's claim
    # can answer. Requiring them of every claim meant a real AISI or MAIS entry
    # could only be admitted by inventing survey vocabulary for it, which is the
    # opposite of the source-neutral ledger the views already claim to render.
    survey_only_result_fields = {
        "paper_reference",
        "survey_proof_assessment",
        "formal_library_search",
    }
    required_formalization_fields = {
        "framework",
        "repository",
        "version",
        "reproduced",
        "license",
    }
    claim_formalization_fields = required_formalization_fields | {
        "module",
        "relationship",
    }
    required_artifact_declaration_fields = {
        "atlas_declaration",
        "type",
        "source_declarations",
    }

    formalization_count = 0
    claim_formalization_count = 0
    reproduced_external_count = 0
    lean_row_count = 0
    lean_declaration_names: set[str] = set()
    declaration_owner: dict[str, str] = {}
    formalization_keys: set[tuple[str, ...]] = set()
    expected_search_corpora = {
        "mathlib",
        "isabelle-afp",
        "rocq-undecidability",
        "hol4",
        "hol-light",
        "agda-stdlib",
    }
    if search_evidence.get("schema_version") != 3:
        fail("formalization-search.json must use schema version 3")
    evidence_corpora = require_mapping(
        search_evidence.get("corpora", {}),
        "formalization-search.json corpora must be an object",
    )
    if set(evidence_corpora) != expected_search_corpora:
        fail("formalization-search.json corpus set does not match registry policy")
    # The six-corpus sweep is one profile — a completeness artifact for one
    # catalogued source — not a standing obligation every new row inherits.
    if search_evidence.get("profile") != "baseline-catalogue":
        fail(
            "formalization-search.json must declare profile 'baseline-catalogue'; "
            "the sweep is scoped to one catalogued source, not to the workbench"
        )
    for field in ("profile_obligation", "novelty_check_obligation"):
        if not isinstance(search_evidence.get(field), str) or not search_evidence[field].strip():
            fail(f"formalization-search.json must state {field}")
    evidence_results = search_evidence.get("results")
    if not isinstance(evidence_results, dict) or set(evidence_results) != set(expected_ids):
        fail(
            "formalization-search.json must cover exactly the catalogued survey rows; "
            "the baseline-catalogue profile is scoped to that source, not to the ledger"
        )

    # A claim that something does not exist is the one claim a reader cannot
    # check for themselves, so it carries what was searched, where, when, and
    # what the search did not cover. Recording one is optional; recording one
    # incompletely is not.
    # A declaration name is verified by the generated
    # AISafetyAtlas/Examples/Registry.lean, which #checks every atlas
    # declaration in the ledger, and by the Lean build, which elaborates it.
    # The result-level root_import flag is checked later against the actual
    # module import closure.

    corpus_records = search_evidence.get("corpora")
    if not isinstance(corpus_records, dict):
        corpus_records = {}
    novelty_checks = search_evidence.get("novelty_checks")
    if not isinstance(novelty_checks, list):
        fail("formalization-search.json must carry a novelty_checks list")
    seen_checks: set[str] = set()
    for index, check in enumerate(novelty_checks):
        check = require_mapping(check, f"novelty check {index} must be an object")
        missing = NOVELTY_CHECK_FIELDS - check.keys()
        if missing:
            fail(f"novelty check {index} missing fields: {sorted(missing)}")
        cid = check["id"]
        if not isinstance(cid, str) or not NOVELTY_CHECK_ID.fullmatch(cid):
            fail(f"novelty check id must match NC-###: {cid!r}")
        if cid in seen_checks:
            fail(f"duplicate novelty check id {cid}")
        seen_checks.add(cid)
        for field in ("claim", "method", "found", "scope_limits", "searched_by"):
            if not isinstance(check[field], str) or not check[field].strip():
                fail(f"{cid} must record a non-empty {field}")
        searched_on = require_text(
            check.get("searched_on"), f"{cid} must record searched_on as an ISO date"
        )
        if not ISO_DATE.fullmatch(searched_on):
            fail(f"{cid} has an invalid searched_on date {check['searched_on']!r}")
        asserted_in = require_text_list(
            check.get("asserted_in"),
            f"{cid} asserted_in must be a list of non-empty strings",
        )
        # Each entry is "<path>, <where in it>". The path half has to resolve:
        # a novelty record is the evidence behind an absence claim, and one
        # pointing at a file that is not in the tree is evidence of nothing.
        # NC-011 named `docs/provenance/o70-frontier-manifest.md` for months
        # while the file was `frontier-manifest.md`, and nothing noticed.
        for entry in asserted_in:
            target = ROOT / entry.split(",")[0].strip()
            if not target.exists():
                fail(
                    f"{cid} asserted_in names {entry.split(',')[0].strip()!r}, "
                    f"which is not in the tree"
                )
        corpora = require_text_list(
            check.get("corpora"),
            f"{cid} corpora must be a list of non-empty strings",
        )
        if not corpora:
            fail(f"{cid} must name at least one searched corpus")
        followups = check.get("followup_searches", [])
        if not isinstance(followups, list):
            fail(f"{cid} followup_searches must be a list")
        followup_corpora: set[str] = set()
        for followup_index, raw_followup in enumerate(followups):
            label = f"{cid} follow-up {followup_index}"
            followup = require_mapping(raw_followup, f"{label} must be an object")
            missing_followup = NOVELTY_FOLLOWUP_FIELDS - followup.keys()
            if missing_followup:
                fail(f"{label} missing fields: {sorted(missing_followup)}")
            corpus = require_text(
                followup.get("corpus"), f"{label} must name a corpus"
            )
            if corpus in followup_corpora:
                fail(f"{cid} has duplicate follow-up corpus {corpus}")
            followup_corpora.add(corpus)
            for field in (
                "framework",
                "scope",
                "searched_by",
                "review",
                "scope_limits",
            ):
                require_text(
                    followup.get(field), f"{cid}/{corpus} must record {field}"
                )
            if not valid_http_url(followup.get("repository")):
                fail(f"{cid}/{corpus} must record an HTTP(S) repository URL")
            version = require_text(
                followup.get("version"), f"{cid}/{corpus} must record a revision"
            )
            if not GIT_REVISION.fullmatch(version):
                # A corpus that is not distributed as a Git repository -- the
                # Isabelle AFP ships dated release archives -- pins by the
                # digest its own corpora record already carries. That is not a
                # weaker pin than a revision: the digest is recomputed on
                # download and compared, where a revision is only read. What is
                # refused is a follow-up that pins by neither, so the version
                # must be the corpora record's own and that record must carry a
                # digest, and the follow-up must say how it was pinned.
                baseline = corpus_records.get(corpus)
                if (
                    not isinstance(baseline, dict)
                    or "archive_sha256" not in baseline
                    or version != str(baseline.get("version"))
                ):
                    fail(f"{cid}/{corpus} must pin a 40-character Git revision")
                require_text(
                    followup.get("pinned_by"),
                    f"{cid}/{corpus} pins by archive digest and must record "
                    "pinned_by",
                )
            followup_date = require_text(
                followup.get("searched_on"),
                f"{cid}/{corpus} must record searched_on as an ISO date",
            )
            if not ISO_DATE.fullmatch(followup_date):
                fail(f"{cid}/{corpus} has an invalid searched_on date")
            queries = require_text_list(
                followup.get("queries"),
                f"{cid}/{corpus} queries must be a list of non-empty strings",
            )
            if not queries:
                fail(f"{cid}/{corpus} must record at least one query")
            hit = require_mapping(
                followup.get("candidate_hits"),
                f"{cid}/{corpus} candidate_hits must be an object",
            )
            hit_count = hit.get("hit_count")
            counts = hit.get("query_hit_counts")
            paths = hit.get("paths")
            if type(hit_count) is not int or hit_count < 0:
                fail(f"{cid}/{corpus} has invalid hit evidence")
            if not isinstance(counts, dict) or list(counts) != queries:
                fail(f"{cid}/{corpus} lacks ordered per-query hit counts")
            if any(
                type(counts[query]) is not int or counts[query] < 0
                for query in queries
            ):
                fail(f"{cid}/{corpus} query hit counts must be non-negative integers")
            expected_matches = [query for query in queries if counts[query] > 0]
            if hit.get("matched_queries") != expected_matches:
                fail(f"{cid}/{corpus} matched-query summary is inconsistent")
            if not isinstance(paths, list) or any(
                not isinstance(path, str) or not path.strip() for path in paths
            ):
                fail(f"{cid}/{corpus} hit paths must be non-empty strings")
            if hit_count < len(paths) or len(paths) > 12:
                fail(f"{cid}/{corpus} path sample is inconsistent")
        if not followup_corpora.issubset(corpora):
            missing_corpora = sorted(followup_corpora - set(corpora))
            fail(f"{cid} follow-up corpora missing from corpora: {missing_corpora}")
        pinned_corpora = set(search_evidence["corpora"]) | followup_corpora
        unknown = sorted(set(corpora) - pinned_corpora)
        if unknown:
            fail(f"{cid} names corpora with no pinned revision on record: {unknown}")

    for source_id, source in sources.items():
        require_mapping(source, f"{source_id} must be an object")
        # A list citation passed the old truthiness test and then crashed the
        # generator, which calls `.split()` on it to shorten the reference.
        require_text(
            source.get("citation"), f"{source_id} must contain a citation"
        )
        locator = source.get("locator")
        if locator is not None and not valid_http_url(locator):
            fail(f"{source_id} has an invalid locator URL")
        role = require_text(
            source.get("role"),
            f"{source_id} role must be a non-empty string",
        )
        if role not in SOURCE_ROLES:
            fail(
                f"{source_id} has unknown role {role!r}; "
                f"expected one of {sorted(SOURCE_ROLES)}"
            )
        # A directory is a curated map that hands work to others; it enumerates
        # pointers and has no statement of its own. A work is a single result
        # with a statement and a proof — the only thing a grade can compare to.
        # A living directory (a web page, not a DOI-fixed publication) is
        # rewritten without notice, so what we read must carry a snapshot date.
        living = role == "directory" and (locator is None or "doi.org" not in locator)
        retrieved = source.get("retrieved")
        if living and (
            not isinstance(retrieved, str) or not ISO_DATE.fullmatch(retrieved)
        ):
            fail(
                f"{source_id} is a living directory and must record a `retrieved` "
                "ISO date; a curated list is rewritten and its snapshot must be dated"
            )
        if retrieved is not None and not ISO_DATE.fullmatch(str(retrieved)):
            fail(f"{source_id} has an invalid `retrieved` date {retrieved!r}")

        # A `mais_solution` block is a public verdict on someone else's
        # mathematics, so every field it needs to be read correctly is required
        # rather than optional. `verdict` is a closed vocabulary because the
        # whole point of the view is that "the mathematics checks" and "the
        # ledger grades this artifact" are different facts; a free-text verdict
        # would let them blur back together. A body hash is required because an
        # issue body is editable in place, so a verdict with no hash names no
        # fixed artifact.
        solution = source.get("mais_solution")
        if solution is not None:
            solution = require_mapping(
                solution, f"{source_id} mais_solution must be an object"
            )
            unknown_fields = set(solution) - MAIS_SOLUTION_FIELDS
            if unknown_fields:
                fail(
                    f"{source_id} mais_solution has unknown fields: "
                    f"{sorted(unknown_fields)}"
                )
            for field in ("problem", "verdict", "submitted", "checked"):
                require_text(
                    solution.get(field),
                    f"{source_id} mais_solution must record a non-empty {field}",
                )
            if solution["verdict"] not in MAIS_VERDICTS:
                fail(
                    f"{source_id} has unknown mais_solution verdict "
                    f"{solution['verdict']!r}; expected one of "
                    f"{sorted(MAIS_VERDICTS)}"
                )
            for field in ("filed_by", "candidate_lean"):
                if field in solution:
                    require_text(
                        solution.get(field),
                        f"{source_id} mais_solution {field} must be non-empty "
                        "when present",
                    )
            if not source.get("content_sha256"):
                fail(
                    f"{source_id} carries a mais_solution verdict and must record "
                    "content_sha256; an issue body is editable in place, so a "
                    "verdict with no hash names no fixed artifact"
                )

    directories = {
        source_id
        for source_id, source in sources.items()
        if source.get("role") == "directory"
    }

    local_modules, root_closure = root_import_closure()

    for result in results:
        result_id = result.get("id", "<missing>")
        is_claim = "informal_claim" in result
        is_survey_row = result_id in set(expected_ids)
        # Namespace first: which prefix a row uses decides which fields it owes,
        # so reporting a field mismatch before the prefix is wrong would name the
        # symptom and hide the cause.
        if is_claim:
            if not result_id.startswith(("BY-", "CLM-")):
                fail(
                    f"{result_id} states a claim, so its id must be BY-### (the "
                    "closed survey block) or CLM-*; LAND- is for formalizations "
                    "that stand on their own account"
                )
        elif not result_id.startswith("LAND-"):
            fail(f"{result_id} has no informal_claim but does not use the LAND- prefix")

        needed = required_claim_fields if is_claim else universal_result_fields
        if is_survey_row:
            needed = needed | survey_only_result_fields
        elif survey_only_result_fields & result.keys():
            present = sorted(survey_only_result_fields & result.keys())
            fail(
                f"{result_id} carries survey-only fields {present}; those record "
                "how the Brcic–Yampolskiy survey presented its own rows and mean "
                "nothing on another source's claim"
            )
        missing = needed - result.keys()
        if missing:
            fail(f"{result_id} missing fields: {sorted(missing)}")
        if not isinstance(result["name"], str) or not result["name"].strip():
            fail(f"{result_id} must have a name")
        if not isinstance(result["notes"], str) or not result["notes"].strip():
            fail(f"{result_id} must have non-empty notes")
        if is_claim and (
            not isinstance(result["informal_claim"], str)
            or not result["informal_claim"].strip()
        ):
            fail(f"{result_id} must have an informal claim")
        if not is_claim:
            stray = {"ai_interpretation_status", "interpretation_review", "candidate_formalizations"} & result.keys()
            if stray:
                fail(
                    f"{result_id} is an artifact row and must not carry claim fields: "
                    f"{sorted(stray)}"
                )
        if "root_import" in result and not isinstance(result["root_import"], bool):
            fail(f"{result_id} root_import must be boolean")
        if result.get("root_import") and result["lean_artifact"] is None:
            fail(f"{result_id} root_import requires an atlas declaration")
        if (
            is_claim
            and (
                not isinstance(result["ai_interpretation_status"], str)
                or result["ai_interpretation_status"] not in bridge_status_values
            )
        ):
            fail(f"{result_id} has unknown ai_interpretation_status {result['ai_interpretation_status']!r}")
        tags = result["tags"]
        if not isinstance(tags, list) or not tags:
            fail(f"{result_id} must carry at least one tag")
        if any(not isinstance(tag, str) or not tag.strip() for tag in tags):
            fail(f"{result_id} tags must be non-empty strings")
        unknown_tags = [tag for tag in tags if tag not in tag_values]
        if unknown_tags:
            fail(f"{result_id} has tags outside the vocabulary: {sorted(unknown_tags)}")
        if len(set(tags)) != len(tags):
            fail(f"{result_id} repeats a tag")
        if is_claim:
            validate_interpretation_review(result_id, result)
        if is_claim:
            validate_candidate_formalizations(result_id, result)

        source_refs = result.get("original_source_refs", [])
        if not isinstance(source_refs, list) or not all(
            isinstance(source_id, str) and source_id for source_id in source_refs
        ):
            fail(f"{result_id} original_source_refs must be a list of non-empty strings")
        if result_id.startswith("CLM-") and not source_refs:
            fail(
                f"{result_id} claim rows must name at least one original source; "
                "CLM-* is reserved for claims with recorded provenance"
            )
        related_ids = result.get("related_result_ids", [])
        if not isinstance(related_ids, list) or not all(
            isinstance(related, str) and related for related in related_ids
        ):
            fail(f"{result_id} related_result_ids must be a list of non-empty strings")
        for source_id in source_refs:
            if source_id not in sources:
                fail(f"{result_id} references missing source {source_id}")
        for related in related_ids:
            if related not in {r["id"] for r in results}:
                fail(f"{result_id} related_result_ids names unknown result {related}")

        # `relations` types the adjacency `related_result_ids` already records.
        # It does not replace it: every typed edge must also appear untyped, so
        # the two can never drift into disagreeing accounts of the same link.
        # Typing is opt-in per row, because an edge whose kind nobody has
        # decided is worse than an edge that only says "see also".
        shape = result.get("result_shape")
        if shape is not None and shape not in result_shape_values:
            fail(f"{result_id} result_shape {shape!r} is outside the vocabulary")
        # `public` is rendered verbatim on the front page. Requiring it on every
        # row that carries Lean or a reproduced build is what stops the page and
        # the ledger drifting: a new result cannot ship without saying, on the
        # row itself, what it is and what it is for.
        public = result.get("public")
        if public is not None:
            public = require_mapping(public, f"{result_id} public must be an object")
            missing = PUBLIC_FIELDS - set(public)
            if missing:
                fail(f"{result_id} public is missing {sorted(missing)}")
            extra = set(public) - PUBLIC_FIELDS - PUBLIC_OPTIONAL_FIELDS
            if extra:
                fail(f"{result_id} public has unknown fields {sorted(extra)}")
            for optional in ("title", "attribution"):
                value = public.get(optional)
                if value is not None and (not isinstance(value, str) or not value.strip()):
                    fail(
                        f"{result_id} public {optional} must be a non-empty string "
                        "when present; omit the field rather than leaving it blank"
                    )
            if public.get("group") not in PUBLIC_GROUP_VALUES:
                fail(
                    f"{result_id} public group {public.get('group')!r} is outside "
                    "the vocabulary; add it to PUBLIC_GROUPS in "
                    "generate_registry_views.py first, so it has a place on the page"
                )
            for field in ("summary", "use"):
                value = public.get(field)
                if not isinstance(value, str) or not value.strip():
                    fail(f"{result_id} public {field} must be a non-empty string")
        elif result.get("lean_artifact") is not None or any(
            formalization.get("reproduced")
            for formalization in (result.get("formalizations") or [])
        ):
            fail(
                f"{result_id} carries Lean or a reproduced build but has no public "
                "summary; the front page is generated from these, so a result "
                "without one would be published as a silent omission"
            )
        relations = result.get("relations")
        if relations is not None:
            if not isinstance(relations, list):
                fail(f"{result_id} relations must be a list")
            seen_edges: set[tuple[str, str]] = set()
            for edge in relations:
                edge = require_mapping(edge, f"{result_id} relations entries must be objects")
                extra = set(edge) - {"target", "kind", "note"}
                if extra:
                    fail(f"{result_id} relation has unknown fields {sorted(extra)}")
                target = edge.get("target")
                kind = edge.get("kind")
                if not isinstance(target, str) or not target:
                    fail(f"{result_id} relation target must be a non-empty string")
                if kind not in relation_kind_values:
                    fail(f"{result_id} relation kind {kind!r} is outside the vocabulary")
                if target == result_id:
                    fail(f"{result_id} relation points at itself")
                if target not in {r["id"] for r in results}:
                    fail(f"{result_id} relation names unknown result {target}")
                if target not in related_ids:
                    fail(
                        f"{result_id} relation to {target} is not in related_result_ids; "
                        "typed edges refine the untyped adjacency rather than replacing it"
                    )
                if (target, kind) in seen_edges:
                    fail(f"{result_id} repeats relation {kind} -> {target}")
                seen_edges.add((target, kind))
                note = edge.get("note")
                if note is not None and (not isinstance(note, str) or not note.strip()):
                    fail(f"{result_id} relation note must be a non-empty string when present")
                # A boundary pair spans two different models by construction —
                # an impossibility here, a construction there. Without the delta
                # written down the edge reads as a formal duality it is not.
                if kind == "BOUNDARY_PARTNER" and not (isinstance(note, str) and note.strip()):
                    fail(
                        f"{result_id} BOUNDARY_PARTNER relation to {target} must carry a note "
                        "stating the model delta between the two results"
                    )
                # "Builds on" is a claim about code. If either side has no Lean,
                # the edge is a conceptual one and belongs to another kind.
                if kind == "BUILDS_ON":
                    target_row = next(r for r in results if r["id"] == target)
                    if not target_row.get("lean_artifact") or not result.get("lean_artifact"):
                        fail(
                            f"{result_id} BUILDS_ON relation to {target} needs a Lean artifact on "
                            "both rows; without one the dependency is conceptual, not mechanical"
                        )
        # Why this row carries no atlas Lean. Only meaningful on a row that
        # carries none: on a covered row the question does not arise, and a
        # verdict there would be a stale claim waiting to happen.
        statability = result.get("statability")
        if statability is not None:
            statability = require_mapping(
                statability, f"{result_id} statability must be an object"
            )
            extra = set(statability) - {"verdict", "note", "missing"}
            if extra:
                fail(f"{result_id} statability has unknown fields {sorted(extra)}")
            verdict = statability.get("verdict")
            if verdict not in statability_values:
                fail(f"{result_id} statability verdict {verdict!r} is outside the vocabulary")
            require_text(
                statability.get("note"),
                f"{result_id} statability must carry a non-empty note saying what "
                "was checked; a verdict with no evidence is the thing this field exists to stop",
            )
            missing = statability.get("missing")
            if verdict == "BLOCKED_ON_PRIMITIVE":
                require_text_list(
                    missing,
                    f"{result_id} statability is BLOCKED_ON_PRIMITIVE and must name "
                    "the missing primitives; the whole value of the verdict is that list",
                )
            elif missing is not None:
                fail(
                    f"{result_id} statability names missing primitives but is "
                    f"{verdict}, not BLOCKED_ON_PRIMITIVE"
                )
            if result.get("lean_artifact") or any(
                isinstance(record.get("module"), str)
                and record["module"].startswith("AISafetyAtlas")
                for record in result.get("formalizations") or []
            ):
                fail(
                    f"{result_id} carries atlas Lean, so a statability verdict on it "
                    "would answer a question that no longer arises"
                )

        # Escape routes: what you weaken to get out from under the obstruction.
        # Optional everywhere. A row without one is not a claim that the result
        # is inescapable — it is a claim that nobody has decided the routes,
        # exactly as an untyped `relations` row is read.
        escape_routes = result.get("escape_routes")
        if escape_routes is not None:
            if not isinstance(escape_routes, list) or not escape_routes:
                fail(
                    f"{result_id} escape_routes must be a non-empty list when "
                    "present; drop the field rather than record an empty one"
                )
            seen_routes: set[tuple[str, str]] = set()
            for route in escape_routes:
                route = require_mapping(
                    route, f"{result_id} escape_routes entries must be objects"
                )
                extra = set(route) - {"axis", "status", "note", "lean", "target"}
                if extra:
                    fail(f"{result_id} escape route has unknown fields {sorted(extra)}")
                axis = route.get("axis")
                status = route.get("status")
                if axis not in escape_axis_values:
                    fail(f"{result_id} escape route axis {axis!r} is outside the vocabulary")
                if status not in escape_status_values:
                    fail(f"{result_id} escape route status {status!r} is outside the vocabulary")
                # The note carries what survives and what it costs. Without it
                # an axis label is a gesture at a direction, not a route.
                require_text(
                    route.get("note"),
                    f"{result_id} escape route {axis} must carry a non-empty note "
                    "saying what survives the weakening and what it costs",
                )
                lean = route.get("lean")
                if status == "FORMALIZED":
                    lean = require_text(
                        lean,
                        f"{result_id} escape route {axis} is FORMALIZED and must name "
                        "the declaration that proves the weakened statement",
                    )
                    if atlas_declaration_names and lean not in atlas_declaration_names:
                        fail(
                            f"{result_id} escape route {axis} names {lean!r}, which is "
                            "not an atlas declaration in docs/status/declaration-index.json"
                        )
                elif lean is not None:
                    fail(
                        f"{result_id} escape route {axis} is {status} but names Lean; a "
                        "declaration means the route is FORMALIZED, and if that "
                        "declaration does not prove the weakened statement the route "
                        "is not formalized by it"
                    )
                target = route.get("target")
                if target is not None:
                    if not isinstance(target, str) or not target:
                        fail(f"{result_id} escape route target must be a non-empty string")
                    if target == result_id:
                        fail(f"{result_id} escape route points at itself")
                    if target not in {r["id"] for r in results}:
                        fail(f"{result_id} escape route names unknown result {target}")
                    if target not in related_ids:
                        fail(
                            f"{result_id} escape route to {target} is not in "
                            "related_result_ids; a route naming another row is an "
                            "adjacency and must be recorded as one"
                        )
                key = (axis, target or lean or "")
                if key in seen_routes:
                    fail(f"{result_id} repeats escape route {axis}")
                seen_routes.add(key)

        if not isinstance(result["formalizations"], list):
            fail(f"{result_id} formalizations must be a list")
        for record in result["formalizations"]:
            if not isinstance(record, dict):
                fail(f"{result_id} formalization records must be objects")
        if not is_claim and not result["formalizations"]:
            fail(
                f"{result_id} records no claim, so it must record at least one "
                "formalization — otherwise it asserts nothing at all"
            )

        if result_id in expected_ids:
            search = require_mapping(
                result.get("formal_library_search"),
                f"{result_id} formal_library_search must be an object",
            )
            searched_corpora = require_text_list(
                search.get("searched_corpora"),
                f"{result_id} searched_corpora must be a list of non-empty strings",
            )
            if set(searched_corpora) != expected_search_corpora:
                fail(f"{result_id} does not cover all required formal-library corpora")
            queries = require_text_list(
                search.get("query_terms"),
                f"{result_id} query_terms must be a non-empty list of non-empty strings",
            )
            if not queries:
                fail(f"{result_id} has no formal-library search terms")
            if search.get("evidence_file") != "docs/provenance/formalization-search.json":
                fail(f"{result_id} points to unexpected search evidence")

            result_evidence = require_mapping(
                evidence_results[result_id],
                f"{result_id} search evidence must be an object",
            )
            if result_evidence.get("queries") != queries:
                fail(f"{result_id} query terms have drifted from search evidence")
            candidate_hits = result_evidence.get("candidate_hits")
            if not isinstance(candidate_hits, dict) or set(candidate_hits) != expected_search_corpora:
                fail(f"{result_id} search evidence has an invalid corpus set")
            for corpus, raw_hit in candidate_hits.items():
                hit = require_mapping(
                    raw_hit, f"{result_id}/{corpus} hit evidence must be an object"
                )
                candidate_hits[corpus] = hit
                hit_count = hit.get("hit_count")
                if type(hit_count) is not int or hit_count < 0:
                    fail(f"{result_id}/{corpus} has invalid hit evidence")
            candidate_corpora = {
                corpus
                for corpus, hit in candidate_hits.items()
                if hit.get("hit_count", 0)
            }
            candidate_corpora_declared = require_text_list(
                search.get("candidate_corpora"),
                f"{result_id} candidate_corpora must be a list of non-empty strings",
            )
            if set(candidate_corpora_declared) != candidate_corpora:
                fail(f"{result_id} candidate corpora have drifted from search evidence")
            for corpus, hit in candidate_hits.items():
                counts = hit.get("query_hit_counts")
                if not isinstance(counts, dict) or list(counts) != queries:
                    fail(f"{result_id}/{corpus} lacks ordered per-query hit counts")
                if any(type(counts[query]) is not int or counts[query] < 0 for query in queries):
                    fail(
                        f"{result_id}/{corpus} query hit counts must be non-negative integers"
                    )
                expected_matches = [query for query in queries if counts[query] > 0]
                if hit.get("matched_queries") != expected_matches:
                    fail(f"{result_id}/{corpus} matched-query summary is inconsistent")
                paths = hit.get("paths")
                hit_count = hit.get("hit_count")
                if not isinstance(paths, list) or type(hit_count) is not int or hit_count < 0:
                    fail(f"{result_id}/{corpus} has invalid hit evidence")
                if any(not isinstance(path, str) or not path.strip() for path in paths):
                    fail(f"{result_id}/{corpus} hit paths must be non-empty strings")
                if hit_count < len(paths) or len(paths) > 12:
                    fail(f"{result_id}/{corpus} path sample is inconsistent")


        # `RELATED` is scoped capital, not a failed match — but a reader meeting
        # it on the public API, or on a row whose bridge has been reviewed, is
        # entitled to know what it does not cover. Internal helper material that
        # nothing public exposes stays lighter: the trigger is reach, not grade.
        raw_artifact = result.get("lean_artifact")
        if raw_artifact is not None and not isinstance(raw_artifact, dict):
            fail(f"{result_id} lean_artifact must be an object or null")
        artifact = raw_artifact or {}
        raw_declarations = artifact.get("declarations", [])
        declaration_types: set[str] = set()
        if isinstance(raw_declarations, list):
            declaration_types = {
                d.get("type")
                for d in raw_declarations
                if isinstance(d, dict) and isinstance(d.get("type"), str)
            }
        interpretation_affecting = (
            result.get("ai_interpretation_status", "HUMAN_REVIEW") != "HUMAN_REVIEW"
            or "BRIDGE" in declaration_types
        )
        for record in result.get("formalizations") or []:
            # The trigger is reach, not citation. An earlier version also
            # required a non-empty `original_source_refs`, which quietly exempted
            # exactly the rows least able to justify a grade: LAND-GOAL-001 was
            # RELATED, on the public root import, and carried no scope_delta.
            if record.get("relationship") != "RELATED":
                continue
            module = normalize_module_name(
                record.get("atlas_module") or record.get("module") or ""
            )
            public = any(
                module == name or module.startswith(name + ".")
                for name in root_closure
            )
            delta = record.get("scope_delta")
            if not (public or interpretation_affecting):
                continue
            declaration = record.get(
                "declaration", record.get("declarations", "<unnamed>")
            )
            if not isinstance(delta, dict):
                fail(
                    f"{result_id} RELATED record {declaration} is public or "
                    "interpretation-affecting and must carry a scope_delta"
                )
            missing = SCOPE_DELTA_FIELDS - delta.keys()
            if missing:
                fail(f"{result_id} scope_delta missing fields: {sorted(missing)}")
            require_text(
                delta.get("summary"),
                f"{result_id} scope_delta summary must be a non-empty string",
            )
            raw_evidence = require_text(
                delta.get("evidence"),
                f"{result_id} scope_delta evidence must be a non-empty string",
            )
            if raw_evidence.startswith("/") or ".." in Path(raw_evidence).parts:
                fail(
                    f"{result_id} scope_delta evidence must be a repository-relative "
                    f"path inside the tree: {raw_evidence}"
                )
            evidence = ROOT / raw_evidence
            if not evidence.is_file():
                fail(
                    f"{result_id} scope_delta evidence does not exist: "
                    f"{delta['evidence']}"
                )

        # A directory may be cited as provenance — recording where a claim came
        # from is honest. It may not be the thing a grade compares against: a
        # statement-match grade relates two statements, and a curated list has
        # none. A graded row must therefore name at least one work source.
        graded = any(
            isinstance(record, dict)
            and isinstance(record.get("relationship"), str)
            and record.get("relationship") in GRADED_RELATIONSHIPS
            for record in (result.get("formalizations") or [])
        )
        if graded:
            # Citing nothing is not weaker than citing a directory — it is the
            # same failure with less to inspect. Both leave a grade with no
            # second statement to be a grade *of*. Guarding this on `refs and`
            # exempted precisely the rows that cited nothing.
            if not source_refs:
                fail(
                    f"{result_id} carries a statement-match grade but names no work "
                    "source; a grade relates two statements, and this row records "
                    "only one"
                )
            if not any(source_id not in directories for source_id in source_refs):
                fail(
                    f"{result_id} carries a statement-match grade but cites only "
                    "directory sources; grade against the work that states the "
                    "theorem, not the list that points at it"
                )

        artifact = result["lean_artifact"]
        if artifact is not None:
            declarations = artifact.get("declarations")
            if not isinstance(declarations, list) or not declarations:
                fail(f"{result_id} Lean artifact lacks atlas declarations")
            row_declaration_names: set[str] = set()
            for declaration in declarations:
                declaration = require_mapping(
                    declaration,
                    f"{result_id} Lean artifact declarations must be objects",
                )
                missing = required_artifact_declaration_fields - declaration.keys()
                if missing:
                    fail(
                        f"{result_id} Lean artifact declaration missing fields: "
                        f"{sorted(missing)}"
                    )
                if (
                    not isinstance(declaration["type"], str)
                    or declaration["type"] not in artifact_values
                ):
                    fail(f"{result_id} has unknown Lean artifact type")
                declaration_name(
                    declaration["atlas_declaration"],
                    f"{result_id} has an unnamed Lean artifact declaration",
                )
                # One declaration, one owning row. A declaration named by two
                # rows has no answer to "which result does this prove?", and
                # every consumer that maps declaration -> result silently picks
                # by iteration order. The pre-merge validator enforced this
                # globally; scoping it to a single row was a regression.
                if declaration["atlas_declaration"] in row_declaration_names:
                    fail(
                        f"duplicate Lean artifact declaration within {result_id}: "
                        f"{declaration['atlas_declaration']}"
                    )
                owner = declaration_owner.get(declaration["atlas_declaration"])
                if owner is not None:
                    fail(
                        f"duplicate Lean artifact declaration: "
                        f"{declaration['atlas_declaration']} is owned by {owner} "
                        f"and claimed again by {result_id}"
                    )
                declaration_owner[declaration["atlas_declaration"]] = result_id
                row_declaration_names.add(declaration["atlas_declaration"])
                lean_declaration_names.add(declaration["atlas_declaration"])
                if not isinstance(declaration["source_declarations"], list):
                    fail(
                        f"{result_id} Lean artifact declaration source_declarations "
                        "must be a list"
                    )
                if declaration["source_declarations"]:
                    declaration_names(
                        declaration["source_declarations"],
                        f"{result_id} Lean artifact declaration "
                        "source_declarations must contain non-empty names",
                    )
                if declaration["type"] != "NEW_PROOF" and not declaration["source_declarations"]:
                    fail(f"{result_id} Lean artifact declaration lacks sources")
                # A BRIDGE is the layer that carries an AI reading, and the layer
                # a reader is most likely to over-interpret. It must say in one
                # line what it applies, to which model, and what it reduces
                # through — otherwise the AI-facing surface can grow unlabelled
                # under a row named after a classical theorem, which is how the
                # alignment-undecidability result ended up visible only as
                # "Rice's theorem".
                if declaration["type"] == "BRIDGE":
                    require_text(
                        declaration.get("application"),
                        f"{result_id} BRIDGE declaration "
                        f"{declaration['atlas_declaration']} must record an "
                        "`application` line",
                    )
                    # The review label lives HERE and not on the row. A row is
                    # too wide a unit to carry one: `LAND-SOV-AUTH-001` owns four
                    # bridges about shutdown channels, attestations and
                    # delegation, and a single status on the row cannot say which
                    # of the four a human signed. One bridge, one label.
                    bridge_label = (
                        f"{result_id} BRIDGE {declaration['atlas_declaration']}"
                    )
                    review_status = declaration.get("review_status")
                    if (
                        not isinstance(review_status, str)
                        or review_status not in bridge_status_values
                    ):
                        fail(
                            f"{bridge_label} must carry a review_status in "
                            f"{sorted(bridge_status_values)}"
                        )
                    validate_review_record(
                        bridge_label,
                        review_status,
                        declaration.get("review"),
                        field="review",
                    )
                else:
                    stray = {"review_status", "review"} & declaration.keys()
                    if stray:
                        fail(
                            f"{result_id} declaration "
                            f"{declaration['atlas_declaration']} is {declaration['type']} "
                            f"and must not carry bridge review fields: {sorted(stray)}"
                        )
                if declaration["type"] != "BRIDGE" and "application" in declaration:
                    require_text(
                        declaration["application"],
                        f"{result_id} declaration {declaration['atlas_declaration']} "
                        "has an empty application line",
                    )
            lean_row_count += 1

        for record in result["formalizations"]:
            required = (
                claim_formalization_fields if is_claim else required_formalization_fields
            )
            missing = required - record.keys()
            if missing:
                fail(f"{result_id} formalization missing fields: {sorted(missing)}")
            if not isinstance(record["framework"], str) or not record["framework"].strip():
                fail(f"{result_id} formalization framework must be a non-empty string")
            if not isinstance(record["version"], str) or not record["version"].strip():
                fail(f"{result_id} formalization version must be a non-empty string")
            for optional_field in ("module", "atlas_module"):
                if optional_field in record and (
                    not isinstance(record[optional_field], str)
                    or not record[optional_field].strip()
                ):
                    fail(
                        f"{result_id} formalization {optional_field} must be a "
                        "non-empty string when present"
                    )
            if "modules" in record:
                modules = record["modules"]
                if (
                    not isinstance(modules, list)
                    or not modules
                    or any(
                        not isinstance(module, str) or not module.strip()
                        for module in modules
                    )
                ):
                    fail(
                        f"{result_id} formalization modules must be a non-empty list "
                        "of non-empty strings"
                    )
                if "module" in record:
                    fail(f"{result_id} formalization must use module or modules, not both")
            has_declaration = "declaration" in record
            has_declarations = "declarations" in record
            if has_declaration and has_declarations:
                fail(
                    f"{result_id} formalization must use declaration or declarations, "
                    "not both"
                )
            if is_claim and not (has_declaration or has_declarations):
                fail(
                    f"{result_id} formalization must record declaration or declarations"
                )
            if has_declaration:
                record_declarations = declaration_names(
                    [record["declaration"]],
                    f"{result_id} formalization declaration must be a non-empty name",
                )
            elif has_declarations:
                record_declarations = declaration_names(
                    record["declarations"],
                    f"{result_id} formalization declarations must be a non-empty list "
                    "of names",
                )
            else:
                record_declarations = []
            if "upstream_module" in record:
                fail(
                    f"{result_id} uses deprecated upstream_module; use module for "
                    "the referenced repository and atlas_module for the local atlas"
                )
            if "atlas_module" in record:
                atlas_module = normalize_module_name(record["atlas_module"])
                if atlas_module not in local_modules:
                    fail(
                        f"{result_id} atlas_module does not name a local Lean module: "
                        f"{record['atlas_module']}"
                    )
            if "relationship" in record and not isinstance(record["relationship"], str):
                fail(f"{result_id} formalization relationship must be a string")
            if "relationship" in record and record["relationship"] not in relationship_values:
                fail(f"{result_id} has unknown relationship")
            if (
                not isinstance(record["license"], str)
                or record["license"] not in license_values
            ):
                fail(f"{result_id} has an unknown SPDX license identifier")
            if not valid_http_url(record["repository"]):
                fail(f"{result_id} formalization has an invalid repository URL")
            if not isinstance(record["reproduced"], bool):
                fail(f"{result_id} formalization reproduced flag must be boolean")
            if is_claim and (
                not record.get("version")
                or not record.get("module")
                or not record_declarations
            ):
                fail(f"{result_id} formalization has incomplete provenance")
            if record["repository"] == PROJECT_REPOSITORY:
                if not record.get("module") or not record_declarations:
                    fail(
                        f"{result_id} in-repository formalization must record "
                        "module and declaration"
                    )
                if record["version"] != IN_TREE_VERSION:
                    fail(
                        f"{result_id} in-repository formalization must use "
                        f"version {IN_TREE_VERSION}, not a self-referential commit"
                    )
                if record["framework"] != "Lean":
                    fail(f"{result_id} in-repository formalization must use Lean")
                module_path = ROOT / (record["module"].replace(".", "/") + ".lean")
                if not module_path.is_file():
                    fail(
                        f"{result_id} in-repository formalization module is missing: "
                        f"{record['module']}"
                    )
                if record["module"] not in record.get("build_command", ""):
                    fail(
                        f"{result_id} in-repository reproduction command does not "
                        "build its recorded module"
                    )
            elif record["version"] == IN_TREE_VERSION:
                fail(f"{result_id} external formalization cannot use {IN_TREE_VERSION}")
            if (
                not is_claim
                and artifact is not None
                and record["framework"] == "Lean"
                and record["repository"] != PROJECT_REPOSITORY
                and "atlas_module" not in record
            ):
                fail(
                    f"{result_id} external Lean artifact must record atlas_module "
                    "separately from the referenced repository module"
                )
            formalization_key = (
                result_id,
                str(record["framework"]),
                str(record["repository"]),
                str(record["version"]),
                str(record.get("module", "")),
                str(record.get("modules", "")),
                str(record_declarations),
            )
            if formalization_key in formalization_keys:
                fail(f"{result_id} contains a duplicate formalization record")
            formalization_keys.add(formalization_key)
            if record["reproduced"]:
                environment = record.get("build_environment")
                command = record.get("build_command")
                if not isinstance(environment, str) or not environment.strip():
                    fail(
                        f"{result_id} reproduced formalization build_environment "
                        "must be a non-empty string"
                    )
                if not isinstance(command, str) or not command.strip():
                    fail(
                        f"{result_id} reproduced formalization build_command "
                        "must be a non-empty string"
                    )
                # The gate does not execute these commands — Isabelle, Docker,
                # and upstream-toolchain builds are out of scope for a check a
                # contributor runs on every edit, and methodology.md states that
                # trust boundary. What the gate *can* refuse is a reproduction
                # claim backed by a command that reproduces nothing: only the
                # script path and `lake build` were ever checked, so
                # `build_command: "echo done"` on an external record recorded a
                # reproduction the ledger had no way to doubt.
                tokens = command.split()
                if not tokens:
                    fail(f"{result_id} reproduction command must not be empty")
                # A record built by `lake build` — or by a reproduction script's
                # `--in-tree` lane — is a claim about *this* checkout, so the
                # environment it names can be checked rather than trusted. Across
                # the v4.33.0 migration 101 of these named a toolchain the
                # repository no longer used, and nothing noticed. External lanes
                # are exempt on purpose: they build other projects at other
                # projects' pins, which is the whole point of keeping them.
                if tokens[:2] == ["lake", "build"] or "--in-tree" in tokens:
                    toolchain, pinned_revisions = pinned_environment()
                    if toolchain not in environment:
                        fail(
                            f"{result_id} is built in this tree by {command!r} but its "
                            f"build_environment does not name the pinned toolchain "
                            f"{toolchain!r}: {environment!r}"
                        )
                    unpinned = sorted(
                        set(REVISION_SHAPE.findall(environment)) - pinned_revisions
                    )
                    if unpinned:
                        fail(
                            f"{result_id} is built in this tree but its build_environment "
                            f"names revisions that lake-manifest.json does not pin: "
                            f"{', '.join(unpinned)}"
                        )
                command_path = tokens[0]
                script_path = Path(command_path)
                if (
                    script_path.parent == Path("scripts")
                    and script_path.name.startswith("reproduce_")
                    and script_path.suffix == ".sh"
                ):
                    script = (ROOT / script_path).resolve()
                    root = ROOT.resolve()
                    if root not in script.parents or not script.is_file() or not os.access(script, os.X_OK):
                        fail(
                            f"{result_id} reproduction command references a missing "
                            "or nonexecutable script"
                        )
                elif tokens[:2] == ["lake", "build"]:
                    # Recorded commands carry shell punctuation and prose:
                    # `lake build AISafetyAtlas; python3 …` and
                    # `lake build AISafetyAtlas (vendored axiom-free trilemma)`.
                    # `+Mod` and `Mod:target` are lake's own target syntax, so a
                    # decoration must be stripped before a name is resolved —
                    # otherwise `+AISafetyAtlas.Nonexistent` reads as foreign.
                    targets = [
                        token
                        for raw in tokens[2:]
                        if (token := raw.strip("();,").lstrip("+@").split(":")[0])
                    ]
                    built = [t for t in targets if lean_module_exists(t)]
                    if not built:
                        fail(
                            f"{result_id} reproduction command builds no module that "
                            f"exists in this tree: {command!r}"
                        )
                    # One real target used to be enough, so a command could pair a
                    # module that exists with one that does not and still pass —
                    # `lake build A B` errors outright when `B` is missing, which
                    # is a reproduction command that reproduces nothing. Every
                    # token *shaped* like a Lean module must resolve, in this tree
                    # or in a Lake package: restricting the check to names literally
                    # starting `AISafetyAtlas` let `Mathlib.Totally.Fictional` and
                    # the case typo `Aisafetyatlas.…` through, and both make lake
                    # error just the same.
                    missing = [
                        t for t in targets if LEAN_MODULE_SHAPE.match(t) and t not in built
                    ]
                    if missing:
                        fail(
                            f"{result_id} reproduction command names modules that do not "
                            f"exist, so the command errors: {', '.join(missing)}"
                        )
                else:
                    fail(
                        f"{result_id} claims reproduction with a command that is "
                        f"neither a scripts/reproduce_*.sh entry point nor a "
                        f"`lake build`: {command!r}"
                    )
            else:
                for evidence_field in ("build_environment", "build_command"):
                    if evidence_field in record and not isinstance(
                        record[evidence_field], str
                    ):
                        fail(
                            f"{result_id} formalization {evidence_field} must be a "
                            "string when present"
                        )
            formalization_count += 1
            if is_claim:
                claim_formalization_count += 1
            if record["framework"] != "Lean" and record["reproduced"]:
                reproduced_external_count += 1

        if "root_import" in result and result["lean_artifact"] is not None:
            atlas_modules = set()
            for record in result["formalizations"]:
                if record.get("repository") == PROJECT_REPOSITORY and record.get("module"):
                    atlas_modules.add(normalize_module_name(record["module"]))
                elif record.get("atlas_module"):
                    atlas_modules.add(normalize_module_name(record["atlas_module"]))
            if not atlas_modules:
                fail(f"{result_id} root_import requires a recorded atlas module")
            expected_root_import = any(module in root_closure for module in atlas_modules)
            if result["root_import"] != expected_root_import:
                fail(
                    f"{result_id} root_import={result['root_import']} disagrees with "
                    f"the public root import closure ({expected_root_import})"
                )

    # Every uncovered row says why. Run last, once every row's own shape has
    # been checked: a malformed row should be reported as malformed rather than
    # as missing a verdict it could not sensibly carry yet.
    #
    # The map of what is missing is load-bearing, and a count with no verdicts
    # on it is a map nobody can work from. `UNTRIAGED` is a legitimate answer
    # and costs one line; having no answer is not, because it makes "nobody has
    # looked" indistinguishable from "somebody looked, and this is why".
    for result in results:
        if result.get("statability") is not None:
            continue
        if result.get("lean_artifact"):
            continue
        if any(
            isinstance(record.get("module"), str)
            and record["module"].startswith("AISafetyAtlas")
            for record in result.get("formalizations") or []
        ):
            continue
        fail(
            f"{result['id']} carries no atlas Lean and no statability verdict; "
            "record why -- UNTRIAGED is a valid verdict and says nobody has "
            "compared the source to the tree yet"
        )

    claims = sum(1 for r in results if "informal_claim" in r)
    print(
        "registry ok: "
        f"{len(results)} results ({claims} claims + {len(results) - claims} artifacts), "
        f"{len(sources)} sources, "
        f"{formalization_count} formalization records ({claim_formalization_count} on claim rows), "
        f"{lean_row_count} rows with atlas Lean, "
        f"{len(lean_declaration_names)} unique atlas declarations, "
        f"{reproduced_external_count} reproduced external records, "
        f"{len(expected_ids)} synchronized six-corpus searches"
    )


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    main()

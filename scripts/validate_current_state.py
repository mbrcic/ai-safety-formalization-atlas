#!/usr/bin/env python3
"""Validate timeless repository invariants for ordinary development and CI."""

from __future__ import annotations

import os
from pathlib import Path
import re
import sys
from typing import NoReturn


ROOT = Path(__file__).resolve().parents[1]
LEAN_ROOT = ROOT / "AISafetyAtlas.lean"
LEAN_BUILD_TARGETS = ROOT / "scripts/lean_build_targets.txt"
EXECUTABLE_ROOT = ROOT / "Main.lean"
FORBIDDEN_LEAN_TOKEN = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by)\b"
)
# Matched per line, not with `re.M` over the whole header. Under `re.M` the
# leading `^\s*` can consume newlines, so the engine rescans blank runs for every
# starting position: 0.37 s across the tree against 0.002 s here, and this is
# called once per Lean file on every validator run.
IMPORT_LINE = re.compile(r"\s*(?:public\s+)?import\s+(.+)$")
LOCAL_MODULE = re.compile(r"^AISafetyAtlas(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")


def fail(message: str) -> NoReturn:
    print(f"current-state validation error: {message}", file=sys.stderr)
    raise SystemExit(1)


def require(condition: object, message: str) -> None:
    if not condition:
        fail(message)


def read_version(path: Path, pattern: str, label: str) -> str:
    match = re.search(pattern, path.read_text(encoding="utf-8"))
    if match is None:
        fail(f"could not read version from {label}")
    return match.group(1)


# The three sequences that can start a comment or a string. Everything between
# them is ordinary code and can be copied in one slice instead of one character
# at a time, which is what this scanner used to do: on the 424 Lean files it is
# called over it made 6.3 million `startswith` calls and was roughly half the
# runtime of `test_validators`, and it is imported by `report_consumers.py` too.
_INTERESTING = re.compile(r'--|/-|-/|"')
_NOT_NEWLINE = re.compile(r"[^\n]")


def _blank(chunk: str) -> str:
    """The chunk with every character replaced by a space, newlines preserved.

    Masking has to keep both the length and the line structure: callers report
    line numbers against the masked text and match tokens by position.
    """
    return _NOT_NEWLINE.sub(" ", chunk)


def lean_code_without_comments_or_strings(source: str) -> str:
    """Mask Lean comments and strings while preserving token boundaries."""
    masked: list[str] = []
    index = 0
    block_comment_depth = 0
    length = len(source)

    while index < length:
        if block_comment_depth:
            nested = source.find("/-", index)
            closing = source.find("-/", index)
            if closing == -1 and nested == -1:
                masked.append(_blank(source[index:]))
                break
            if nested != -1 and (closing == -1 or nested < closing):
                masked.append(_blank(source[index:nested]))
                masked.append("  ")
                block_comment_depth += 1
                index = nested + 2
            else:
                masked.append(_blank(source[index:closing]))
                masked.append("  ")
                block_comment_depth -= 1
                index = closing + 2
            continue

        if source.startswith("--", index):
            line_end = source.find("\n", index)
            if line_end == -1:
                masked.append(" " * (length - index))
                break
            masked.append(" " * (line_end - index))
            masked.append("\n")
            index = line_end + 1
            continue

        if source.startswith("/-", index):
            masked.append("  ")
            block_comment_depth = 1
            index += 2
            continue

        if source[index] == '"':
            masked.append(" ")
            index += 1
            while index < length:
                character = source[index]
                if character == "\\" and index + 1 < length:
                    masked.append("  ")
                    index += 2
                elif character == '"':
                    masked.append(" ")
                    index += 1
                    break
                else:
                    masked.append("\n" if character == "\n" else " ")
                    index += 1
            continue

        # Ordinary code: copy through to the next thing that could start a
        # comment or a string, rather than one character per loop.
        match = _INTERESTING.search(source, index + 1)
        stop = match.start() if match else length
        masked.append(source[index:stop])
        index = stop

    return "".join(masked)


def forbidden_lean_tokens(source: str) -> list[str]:
    code = lean_code_without_comments_or_strings(source)
    return [match.group(1) for match in FORBIDDEN_LEAN_TOKEN.finditer(code)]


def lean_module_name(path: Path) -> str:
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


def local_imports(source: str, local_modules: set[str]) -> set[str]:
    code = lean_code_without_comments_or_strings(lean_import_header(source))
    imports: set[str] = set()
    for line in code.splitlines():
        if "import" not in line:
            continue
        match = IMPORT_LINE.match(line)
        if match:
            imports.update(
                token for token in match.group(1).split() if token in local_modules
            )
    return imports


def dependency_closure(root: str, graph: dict[str, set[str]]) -> set[str]:
    closure: set[str] = set()
    pending = [root]
    while pending:
        module = pending.pop()
        if module in closure:
            continue
        closure.add(module)
        pending.extend(graph.get(module, set()) - closure)
    return closure


def explicit_lean_build_targets() -> list[str]:
    return [
        line.strip()
        for line in LEAN_BUILD_TARGETS.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]


def validate_gate_witnesses() -> None:
    """Keep published theorem gates paired with compiled concrete witnesses."""
    witness_files = {
        "AISafetyAtlas/Examples/NonVacuity.lean": [
            r"example\s*:\s*AISafetyAtlas\.Verification\.Nontrivial\b",
            r"example\s*:\s*AISafetyAtlas\.Verification\.AgentBehavior\.SpecNontrivial\b",
            r"example\s*:\s*AISafetyAtlas\.Explainability\.RashomonProperty\b",
        ],
        "AISafetyAtlas/Examples/WorkbenchConsumers.lean": [
            r"example\s*:\s*HalfMaximalRegretBound\b",
        ],
        "AISafetyAtlas/Examples/SixTargets.lean": [
            r"example\s*:\s*Algorithm\s+Unit\s+Unit\s+1\b",
        ],
    }
    targets = set(explicit_lean_build_targets())
    target_requirements = {
        "AISafetyAtlas.Examples.NonVacuity",
        "AISafetyAtlas.Examples.WorkbenchConsumers",
        "AISafetyAtlas.Examples.SixTargets",
    }
    require(
        target_requirements <= targets,
        "gate-witness modules are not explicit Lean build targets",
    )
    for relative_path, patterns in witness_files.items():
        path = ROOT / relative_path
        require(path.is_file(), f"missing gate-witness file: {relative_path}")
        source = lean_code_without_comments_or_strings(
            path.read_text(encoding="utf-8")
        )
        for pattern in patterns:
            require(
                re.search(pattern, source) is not None,
                f"missing compiled gate witness in {relative_path}: {pattern}",
            )


def validate_scanner_examples() -> None:
    forbidden_examples = [
        "theorem x : True := by sorry",
        "theorem x : True := by\n  exact sorry",
        "theorem x : True := by\n  have h : True := by sorry\n  exact h",
        "private axiom hidden : False",
        "theorem x : True := by admit",
        "theorem x : True := sorryAx True true",
        "example : 1 = 1 := by native_decide",
        "@[implemented_by runtimeValue] opaque proofValue : True",
    ]
    allowed_examples = [
        "-- sorry, sorryAx, native_decide, and axiom are documentation here",
        "/- outer /- nested axiom -/ sorryAx implemented_by -/ "
        "theorem x : True := by trivial",
        'def message := "sorry and native_decide are text, not proofs"',
    ]
    require(
        all(forbidden_lean_tokens(example) for example in forbidden_examples),
        "incomplete-proof scanner does not reject all adversarial examples",
    )
    require(
        not any(forbidden_lean_tokens(example) for example in allowed_examples),
        "incomplete-proof scanner rejects comments or strings",
    )
    require(
        dependency_closure("Atlas", {"Atlas": {"Public"}, "Public": {"Core"}})
        == {"Atlas", "Public", "Core"},
        "Lean import-closure traversal failed its self-test",
    )


def validate_lean_build_closure(lean_files: list[Path]) -> None:
    modules = {lean_module_name(path): path for path in lean_files}
    require("AISafetyAtlas" in modules, "public Lean root module is missing")

    graph = {
        module: local_imports(path.read_text(encoding="utf-8"), set(modules))
        for module, path in modules.items()
    }
    root_closure = dependency_closure("AISafetyAtlas", graph)
    targets = explicit_lean_build_targets()
    require(bool(targets), "Lean build-target manifest is empty")
    require(len(targets) == len(set(targets)), "Lean build-target manifest has duplicates")
    require(
        all(LOCAL_MODULE.fullmatch(target) for target in targets),
        "Lean build-target manifest contains an invalid module name",
    )
    unknown_targets = sorted(set(targets) - set(modules))
    require(not unknown_targets, f"Lean build-target manifest names missing modules: {unknown_targets}")

    # `lake build` on a target compiles everything that target imports, so the
    # closure is taken over the targets exactly as it is over the root. Without
    # it the manifest would have to name every module of a vendored subtree by
    # hand, and rot the moment the subtree gained a file.
    target_closure: set[str] = set()
    for target in targets:
        target_closure |= dependency_closure(target, graph)

    uncovered = sorted(set(modules) - root_closure - target_closure)
    require(
        not uncovered,
        "Lean modules are neither reachable from AISafetyAtlas nor from an "
        f"explicit CI build target: {uncovered}",
    )

    workflow = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    require(
        "xargs lake build < scripts/lean_build_targets.txt" in workflow,
        "CI does not consume the checked Lean build-target manifest",
    )
    # The executable is not in that manifest — it is not an `AISafetyAtlas.*`
    # module — so its compile has to be asserted separately or it silently stops
    # being built.
    require(
        "scripts/check_atlas_check.sh" in workflow,
        "CI does not build and check the atlas-check executable",
    )


def main() -> None:
    validate_scanner_examples()
    validate_gate_witnesses()

    required_files = [
        "README.md",
        "CONTRIBUTING.md",
        "CITATION.cff",
        "SECURITY.md",
        "LICENSE",
        "STATE.md",
        "registry.yaml",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "AISafetyAtlas.lean",
        "AISafetyAtlas/Computability.lean",
        "AISafetyAtlas/Logic.lean",
        "AISafetyAtlas/Upstream/Attribution/Trilemma.lean",
        "AISafetyAtlas/Explainability.lean",
        "AISafetyAtlas/SocialChoice.lean",
        "AISafetyAtlas/SocialChoice/Utility.lean",
        "AISafetyAtlas/Verification.lean",
        "AISafetyAtlas/Examples/PublicAPI.lean",
        "AISafetyAtlas/Examples/Registry.lean",
        "AISafetyAtlas/Examples/Verification/Robot.lean",
        "AISafetyAtlas/Examples/NonVacuity.lean",
        "AISafetyAtlas/Examples/WorkbenchConsumers.lean",
        "AISafetyAtlas/Verification/Robot.lean",
        "AISafetyAtlas/Upstream/Arrow.lean",
        "AISafetyAtlas/Examples/HaltingExample.lean",
        "docs/README.md",
        "docs/guide/methodology.md",
        "docs/guide/open-work.md",
        "docs/guide/logic-incompleteness.md",
        "docs/guide/contributor-tasks.md",
        "docs/guide/robot-verification-model.md",
        "docs/guide/related-literature.md",
        "docs/status/formalization-status.md",
        "docs/status/sources/brcic-yampolskiy-2023.md",
        "docs/status/landscape-index.md",
        "docs/agent/INDEX.md",
        "docs/agent/by-id.json",
        "docs/agent/search-summary.json",
        "docs/provenance/external-formalizations.md",
        "docs/provenance/formalization-search.json",
        "docs/provenance/formalization-search.md",
        "docs/interpretation-reviews/ct3-robot-review-package.md",
        "docs/interpretation-reviews/review-by-012-agentbehavior.md",
        "docs/releases/v0.1.md",
        "docs/releases/v0.2.md",
        "scripts/check_docs_paths.py",
        "scripts/agent_gate.sh",
        "scripts/generate_registry_views.py",
        "scripts/check_print_axioms.py",
        "scripts/lean_build_targets.txt",
        "scripts/update_formalization_search.py",
        "scripts/reproduce_isabelle.sh",
        "scripts/reproduce_vnm.sh",
        "scripts/reproduce_chaitin.sh",
        "scripts/reproduce_foundation.sh",
        "AISafetyAtlas/Logic.lean",
        "AISafetyAtlas/Verification/AgentBehavior.lean",
        "AISafetyAtlas/Upstream/Attribution/Trilemma.lean",
        "AISafetyAtlas/Upstream/LICENSE-NOTICE",
        "AISafetyAtlas/Upstream/LICENSE",
        "AISafetyAtlas/Upstream/KolmogorovMathlib/LICENSE",
        "AISafetyAtlas/Upstream/Attribution/LICENSE",
        # The MIT notice for the vendored Gibbard-Satterthwaite proof. Apache-2.0
        # is satisfied by the root LICENSE plus retained headers; MIT requires the
        # notice itself to travel with the copy, and `vendor/SocialChoiceLean/` is
        # a provenance mirror nothing imports — exactly the shape a parsimony pass
        # prunes. LICENSE-NOTICE cites both of these by path.
        "vendor/SocialChoiceLean/LICENSE",
        "vendor/SocialChoiceLean/PROVENANCE.md",
        # Apache-2.0 section 4(d): the NOTICE travels with the copied files.
        "vendor/Causalean/LICENSE",
        "vendor/Causalean/NOTICE",
        "vendor/Causalean/PROVENANCE.md",
        "vendor/ELU/LICENSE",
        "vendor/ELU/PROVENANCE.md",
        "vendor/shims.json",
        "AISafetyAtlas/Explainability.lean",
        "AISafetyAtlas/Upstream/KolmogorovMathlib/README.md",
        ".github/CODEOWNERS",
        ".github/ISSUE_TEMPLATE/config.yml",
        ".github/ISSUE_TEMPLATE/formalization-proposal.yml",
        ".github/ISSUE_TEMPLATE/problem-report.yml",
        ".github/pull_request_template.md",
        ".github/workflows/ci.yml",
    ]
    missing = [path for path in required_files if not (ROOT / path).is_file()]
    require(not missing, f"missing required files: {missing}")

    license_text = (ROOT / "LICENSE").read_text(encoding="utf-8")
    require(
        "Apache License" in license_text and "Version 2.0" in license_text,
        "LICENSE is not Apache-2.0",
    )
    # Existence alone let a licence file be emptied, or replaced with "All
    # rights reserved", and still pass.
    for relative_path, marker in (
        ("AISafetyAtlas/Upstream/LICENSE", "Apache License"),
        ("AISafetyAtlas/Upstream/KolmogorovMathlib/LICENSE", "Apache License"),
        ("AISafetyAtlas/Upstream/Attribution/LICENSE", "Apache License"),
        ("vendor/SocialChoiceLean/LICENSE", "MIT License"),
        ("vendor/Causalean/LICENSE", "Apache License"),
        ("vendor/Causalean/NOTICE", "Jiyuan Tan"),
        ("vendor/ELU/LICENSE", "Apache License"),
    ):
        require(
            marker in (ROOT / relative_path).read_text(encoding="utf-8"),
            f"{relative_path} does not carry its {marker} text",
        )

    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    normalized_readme = " ".join(readme.lower().split())
    require(
        "does not by itself establish" in normalized_readme,
        "mandatory machine-checking disclaimer is missing",
    )

    lean_files = list((ROOT / "AISafetyAtlas").rglob("*.lean"))
    lean_files.append(LEAN_ROOT)
    validate_lean_build_closure(lean_files)
    # The build-closure check above is about `AISafetyAtlas.*` modules and their
    # import graph, which `Main.lean` is deliberately outside of — the executable
    # is not a library module and nothing imports it. The trust scan is not about
    # that graph: it is about what ships in this repository's Lean, and an
    # executable that reports verdicts is exactly where a `sorry` or a
    # `native_decide` would matter and go unnoticed.
    scanned = lean_files + [EXECUTABLE_ROOT]
    offenders = {}
    for path in scanned:
        tokens = forbidden_lean_tokens(path.read_text(encoding="utf-8"))
        if tokens:
            offenders[str(path.relative_to(ROOT))] = tokens
    require(
        not offenders,
        f"released Lean files contain incomplete proof tokens: {offenders}",
    )

    executable_scripts = [
        "scripts/reproduce_isabelle.sh",
        "scripts/reproduce_vnm.sh",
        "scripts/reproduce_chaitin.sh",
        "scripts/reproduce_foundation.sh",
    ]
    nonexecutable = [
        path for path in executable_scripts if not os.access(ROOT / path, os.X_OK)
    ]
    require(not nonexecutable, f"reproduction scripts are not executable: {nonexecutable}")

    # R7-1: STATE.md must embed the generated registry snapshot markers.
    state_text = (ROOT / "STATE.md").read_text(encoding="utf-8")
    require(
        "<!-- BEGIN GENERATED REGISTRY SNAPSHOT -->" in state_text
        and "<!-- END GENERATED REGISTRY SNAPSHOT -->" in state_text,
        "STATE.md must contain generated registry snapshot markers",
    )
    require(
        "<!-- BEGIN GENERATED RELEASE STATUS -->" in state_text
        and "<!-- END GENERATED RELEASE STATUS -->" in state_text,
        "STATE.md must contain generated release-status markers",
    )
    # Release/version coherence: lakefile, CITATION, and the matching release note
    # must agree. Deterministic and offline, so version identifiers cannot drift
    # apart the way the hand-maintained v0.2/v0.3 publication prose once did.
    lake_version = read_version(
        ROOT / "lakefile.toml", r'(?m)^\s*version\s*=\s*"([^"]+)"', "lakefile.toml"
    )
    citation_version = read_version(
        ROOT / "CITATION.cff", r'(?m)^\s*version\s*:\s*"?([^"\s]+)"?', "CITATION.cff"
    )
    require(
        lake_version == citation_version,
        "package version mismatch: "
        f"lakefile.toml {lake_version!r} != CITATION.cff {citation_version!r}",
    )
    # Release notes follow the major.minor convention (for example v0.4); the
    # package version carries a patch component (for example 0.4.0). Match on
    # the series.
    minor_series = ".".join(lake_version.split(".")[:2])
    release_note = ROOT / f"docs/releases/v{minor_series}.md"
    require(
        release_note.is_file(),
        f"missing release note docs/releases/v{minor_series}.md "
        f"for package version {lake_version}",
    )
    # The publication line belongs to the release PR, not to a follow-up commit:
    # v0.5.1 and v0.6 both carry theirs in their own squash, and their tags sit
    # on it. A `_pending_` placeholder that reaches `main` makes the tagged tree
    # say the tag does not exist, so it fails here rather than in review.
    require(
        "_pending_" not in release_note.read_text(encoding="utf-8"),
        f"docs/releases/v{minor_series}.md still has a `_pending_` placeholder "
        f"while the package version is {lake_version}. Fill in the publication "
        "line in the release pull request itself; the tag goes on that commit.",
    )
    print(
        "current state ok: required public files, Apache-2.0, disclaimer, "
        "complete Lean build closure, executable reproduction scripts, "
        "STATE snapshot + release-status markers, version/release coherence, "
        "no pending publication placeholder, and strict-trust Lean sources"
    )


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    main()

"""`check_vendor_shims.py` reports a Mathlib replacement, and fails closed.

The lookup cases use module probes only, which are looked up in the pinned
Mathlib source tree. They carry the `lean` marker because only the Lean CI job
has that tree. The declaration probe is exercised by the check itself on the
real registry. The other cases need no Mathlib.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "check_vendor_shims.py"
GRAPH = [
    "vendor/Causalean/Causalean/Graph/DAG.lean",
    "vendor/Causalean/Causalean/Graph/DSep/BayesBall.lean",
    "vendor/Causalean/Causalean/Graph/DSep/ActivePath.lean",
    "vendor/Causalean/Causalean/Graph/DSep/Separation.lean",
]
VILLE = ["vendor/Causalean/Causalean/Experimentation/Sequential/Ville.lean"]
PRESENT = "Mathlib.Probability.Martingale.OptionalStopping"
ABSENT = "Mathlib.Probability.Martingale.NoSuchModuleHere"
NOTE = "copied from https://github.com/Jiyuan-Tan/CausalSmith"

without_mathlib = pytest.mark.skipif(
    not (ROOT / ".lake" / "packages" / "mathlib" / "Mathlib").is_dir(),
    reason="needs the pinned Mathlib checkout",
)


def run(tmp_path: Path, entries: list[dict], *options: str) -> subprocess.CompletedProcess[str]:
    registry = tmp_path / "shims.json"
    registry.write_text(
        json.dumps({"schema_version": 1, "trees": ["vendor/Causalean"], "entries": entries}),
        encoding="utf-8",
        newline="\n",
    )
    return subprocess.run(
        [sys.executable, str(SCRIPT), "--registry", str(registry), *options],
        cwd=ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )


def entry(sources: list[str], module: str, **extra: object) -> dict:
    return {"sources": sources, "modules": [module], "note": NOTE, **extra}


@pytest.mark.lean
@without_mathlib
def test_no_replacement_passes(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH, ABSENT), entry(VILLE, ABSENT)])
    assert proc.returncode == 0, proc.stderr
    assert "check_vendor_shims ok" in proc.stdout


@pytest.mark.lean
@without_mathlib
def test_exact_replacement_fails_with_3(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH, ABSENT), entry(VILLE, PRESENT)])
    assert proc.returncode == 3
    assert PRESENT in proc.stderr


@pytest.mark.lean
@without_mathlib
def test_speculative_replacement_only_warns(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH, ABSENT), entry(VILLE, PRESENT, speculative=True)])
    assert proc.returncode == 0, proc.stderr
    assert "warning" in proc.stdout and PRESENT in proc.stdout


@pytest.mark.lean
@without_mathlib
def test_keyword_match_only_warns(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH, ABSENT), entry(VILLE, ABSENT, keywords=[r"\bmaximal_ineq\b"])])
    assert proc.returncode == 0, proc.stderr
    assert "maximal_ineq" in proc.stdout


def test_uncovered_vendored_file_fails(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH[:-1], ABSENT), entry(VILLE, ABSENT)])
    assert proc.returncode == 2
    assert "in no entry" in proc.stderr


def test_note_without_url_fails(tmp_path: Path) -> None:
    bad = entry(VILLE, ABSENT)
    bad["note"] = "copied from somewhere"
    proc = run(tmp_path, [entry(GRAPH, ABSENT), bad])
    assert proc.returncode == 2
    assert "URL" in proc.stderr


def test_entry_without_probe_fails(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH, ABSENT), {"sources": VILLE, "note": NOTE}])
    assert proc.returncode == 2
    assert "at least one declaration or module" in proc.stderr


def test_registry_only_looks_nothing_up(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH, PRESENT), entry(VILLE, ABSENT)], "--registry-only")
    assert proc.returncode == 0, proc.stderr
    assert "Mathlib NOT searched" in proc.stdout


def test_registry_only_still_checks_the_registry(tmp_path: Path) -> None:
    proc = run(tmp_path, [entry(GRAPH, ABSENT)], "--registry-only")
    assert proc.returncode == 2
    assert "Ville.lean" in proc.stderr

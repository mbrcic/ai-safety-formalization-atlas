"""Module names derived from source paths must be dotted on every platform.

`check_print_axioms.py` and `check_audit_coverage.py` turn source paths into
module names for the `import` lines of their Lean harnesses, and
`check_audit_coverage.py` compares those names with the module names the
elaborated environment reports. Both run only after a Lean build, so before
#94 nothing exercised them on Windows, where `str(path)` joins with a
backslash: every nested name kept its separators, the harness imports were
not module names, and no module matched what Lean reports.
"""

from __future__ import annotations

import importlib.util
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

DOTTED = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")


def _load(name: str):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


audit = _load("check_print_axioms")
coverage = _load("check_audit_coverage")


def _assert_modules(names, where: str) -> None:
    names = list(names)
    assert names, f"{where} is empty; the check is vacuous"
    assert any("." in name for name in names), f"{where} has no nested module"
    bad = [name for name in names if not DOTTED.match(name)]
    assert not bad, f"{where} has names that are not dotted modules: {bad[:5]}"
    missing = [n for n in names if not (ROOT / (n.replace(".", "/") + ".lean")).is_file()]
    assert not missing, f"{where} names modules with no source: {missing[:5]}"


def test_consumer_modules_are_dotted() -> None:
    _assert_modules(audit.CONSUMER_MODULES, "check_print_axioms.CONSUMER_MODULES")


def test_audit_coverage_facade_modules_are_dotted() -> None:
    _assert_modules(coverage.facade_modules(), "check_audit_coverage.facade_modules()")


def _imports(source: str) -> list[str]:
    return [line.removeprefix("import ") for line in source.splitlines() if line.startswith("import ")]


def test_axiom_harness_imports_dotted_modules() -> None:
    _assert_modules(_imports(audit.harness_source()), "the #print axioms harness imports")


def test_coverage_harness_imports_dotted_modules() -> None:
    imports = [m for m in _imports(coverage.harness_source()) if m != "Lean"]
    _assert_modules(imports, "the audit-coverage harness imports")


def test_print_axioms_targets_are_declaration_names() -> None:
    """What reaches `#print axioms` is a declaration name, never a path."""
    lines = [line for line in audit.harness_source().splitlines() if line.startswith("#print axioms ")]
    assert lines, "the harness prints no axioms; the check is vacuous"
    bad = [line for line in lines if "/" in line or "\\" in line]
    assert not bad, bad[:5]

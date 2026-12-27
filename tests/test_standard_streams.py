"""A script in ``scripts/`` prints UTF-8 with no help from the environment.

``agent_gate.sh`` and ``conftest.py`` set ``PYTHONIOENCODING``, which hides the
fault this file is about: a script run by hand on Windows, with its output
piped, died in ``print()`` on the first character its code page lacks (issue
#84). So the children here run without that variable, or with it naming the
Windows code page, which reproduces the fault on every platform.
"""

from __future__ import annotations

import ast
import os
from pathlib import Path
import subprocess
import sys

import pytest


ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"
HELPER = "utf8_streams"
CALL = "use_utf8_streams"


def _is_main_guard(node: ast.stmt) -> bool:
    return isinstance(node, ast.If) and ast.unparse(node.test) == "__name__ == '__main__'"


def sets_streams_first(source: str) -> bool:
    """Whether running ``source`` sets the streams before it does anything else.

    With a ``__main__`` guard, the guard's body must import the helper and call
    it before any other statement. Without one, the module body is what runs, and
    only its docstring and imports may come first.
    """
    body = ast.parse(source).body
    guard = next((node for node in body if _is_main_guard(node)), None)
    for node in guard.body if isinstance(guard, ast.If) else body:
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            continue
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
            continue
        return ast.unparse(node) == f"{CALL}()"
    return False


def _scripts() -> list[str]:
    return sorted(p.name for p in SCRIPTS.glob("*.py") if p.stem != HELPER)


def _run(arguments: list[str], code_page: str | None) -> subprocess.CompletedProcess[bytes]:
    env = {
        name: value
        for name, value in os.environ.items()
        if name not in ("PYTHONIOENCODING", "PYTHONUTF8")
    }
    if code_page is not None:
        env["PYTHONIOENCODING"] = code_page
    return subprocess.run(
        [sys.executable, *arguments], cwd=ROOT, env=env, capture_output=True, check=False
    )


def test_every_script_sets_its_streams_first() -> None:
    offenders = [
        name
        for name in _scripts()
        if not sets_streams_first((SCRIPTS / name).read_text(encoding="utf-8"))
    ]
    assert not offenders, (
        f"start the __main__ block with `from {HELPER} import {CALL}` and `{CALL}()`: "
        + ", ".join(offenders)
    )


@pytest.mark.parametrize(
    "source",
    [
        "print('x')",
        "if __name__ == '__main__':\n    main()",
        f"if __name__ == '__main__':\n    main()\n    {CALL}()",
        f"{CALL}()\nif __name__ == '__main__':\n    main()",
        f"import sys\nprint('x')\n{CALL}()",
    ],
)
def test_the_detector_rejects(source: str) -> None:
    assert not sets_streams_first(source), source


@pytest.mark.parametrize(
    "source",
    [
        f"if __name__ == '__main__':\n    from {HELPER} import {CALL}\n\n    {CALL}()\n    main()",
        f"'''Doc.'''\nfrom {HELPER} import {CALL}\n\n{CALL}()\nprint('x')",
    ],
)
def test_the_detector_accepts(source: str) -> None:
    assert sets_streams_first(source), source


@pytest.mark.parametrize("code_page", [None, "cp1252"])
def test_the_helper_makes_both_streams_utf8(code_page: str | None) -> None:
    text = "\u2115 \u2192 \u03b4 \u2264"
    done = _run(
        [
            "-c",
            f"import sys; sys.path.insert(0, 'scripts')\n"
            f"from {HELPER} import {CALL}\n{CALL}()\n"
            f"print({text!a})\nprint({text!a} + '\\udc80', file=sys.stderr)",
        ],
        code_page,
    )
    assert done.returncode == 0, done.stderr
    assert done.stdout.decode("utf-8").strip() == text
    # A lone surrogate has no UTF-8 form; stderr escapes it and does not raise.
    assert done.stderr.decode("utf-8").strip() == text + "\\udc80"


@pytest.mark.parametrize("code_page", [None, "cp1252"])
@pytest.mark.parametrize(
    "name",
    [
        name
        for name in _scripts()
        if "import argparse" in (SCRIPTS / name).read_text(encoding="utf-8")
    ],
)
def test_help_is_utf8(name: str, code_page: str | None) -> None:
    """``--help`` prints the script's own prose, arrows and dashes included."""
    done = _run([f"scripts/{name}", "--help"], code_page)
    assert done.returncode == 0, done.stderr.decode("utf-8", "replace")
    assert done.stdout.decode("utf-8").strip()

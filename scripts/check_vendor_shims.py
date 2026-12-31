#!/usr/bin/env python3
"""Check the registry of vendored code that waits for a Mathlib replacement.

``vendor/shims.json`` lists, for each tree named in ``trees``, every Lean file of
that tree, what it is, where it came from, and what Mathlib would have to gain for
the copy to be replaced. The form follows Tau Ceti's ``mathlib-shims.json``.

Each entry has

* ``sources``: paths of vendored ``.lean`` files, each under one of ``trees``.
  Every ``.lean`` file of a listed tree must be in exactly one entry.
* ``declarations``: fully qualified names, looked up in the environment of the
  pinned Mathlib with ``import Mathlib``.
* ``modules``: ``Mathlib.*`` module names, looked up in the pinned Mathlib source
  tree. An entry needs at least one declaration or module.
* ``keywords`` (optional): regular expressions searched in the text of the pinned
  Mathlib. A match is only ever a warning: it asks someone to look.
* ``note``: what the files are, the upstream project, author, licence and
  revision, with a URL.
* ``speculative`` (optional, default false): the names and paths are guesses. A
  match is a warning, not a failure.

``--registry-only`` checks the registry against the vendored files and makes no
lookup. It is for a checkout without Mathlib, such as the cheap CI job; the Lean
CI job runs the full check. Without the flag a missing Mathlib is an error.

Exit codes, as in Tau Ceti: 0 when the registry is valid and no exact
replacement exists; 2 when the registry is malformed or a lookup could not be
made; 3 when a declaration or module of a non-speculative entry exists in the
pinned Mathlib, so that the copy should move onto it. The lookup fails closed: if
Lean does not answer for every name, the check fails.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REGISTRY = ROOT / "vendor" / "shims.json"
MATHLIB = ROOT / ".lake" / "packages" / "mathlib"
MARK = "SHIMPROBE\t"


def fail(message: str) -> None:
    print(f"check_vendor_shims: {message}", file=sys.stderr)
    raise SystemExit(2)


def strings(entry: dict, key: str, where: str, required: bool = False) -> list[str]:
    value = entry.get(key, [])
    if not isinstance(value, list) or not all(isinstance(v, str) and v for v in value):
        fail(f"{where}: {key} must be a list of non-empty strings")
    if required and not value:
        fail(f"{where}: {key} must not be empty")
    return value


def load(registry: Path) -> tuple[list[str], list[dict]]:
    try:
        data = json.loads(registry.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        fail(f"cannot read {registry}: {exc}")
    if data.get("schema_version") != 1:
        fail("schema_version must be 1")
    allowed = {"schema_version", "trees", "entries"}
    if set(data) - allowed:
        fail(f"unknown top-level keys {sorted(set(data) - allowed)}")
    trees = strings(data, "trees", "registry", required=True)
    entries = data.get("entries")
    if not isinstance(entries, list) or not entries:
        fail("entries must be a non-empty list")
    return trees, entries


def check_entries(trees: list[str], entries: list[dict]) -> None:
    keys = {"sources", "declarations", "modules", "keywords", "note", "speculative"}
    seen: dict[str, int] = {}
    for i, entry in enumerate(entries):
        where = f"entry {i}"
        if not isinstance(entry, dict):
            fail(f"{where} must be an object")
        if set(entry) - keys:
            fail(f"{where}: unknown keys {sorted(set(entry) - keys)}")
        for source in strings(entry, "sources", where, required=True):
            if source in seen:
                fail(f"{source} is in entries {seen[source]} and {i}")
            seen[source] = i
            if not source.endswith(".lean") or not (ROOT / source).is_file():
                fail(f"{where}: {source} is not a Lean file of the repository")
            if not any(source.startswith(tree.rstrip("/") + "/") for tree in trees):
                fail(f"{where}: {source} is under no tree of the registry")
        declarations = strings(entry, "declarations", where)
        modules = strings(entry, "modules", where)
        if not declarations and not modules:
            fail(f"{where}: needs at least one declaration or module")
        for module in modules:
            if not module.startswith("Mathlib."):
                fail(f"{where}: {module} is not a Mathlib module")
        for pattern in strings(entry, "keywords", where):
            try:
                re.compile(pattern)
            except re.error as exc:
                fail(f"{where}: keyword {pattern!r} is not a regular expression: {exc}")
        note = entry.get("note")
        if not isinstance(note, str) or "https://" not in note:
            fail(f"{where}: note must name the upstream with a URL")
        if not isinstance(entry.get("speculative", False), bool):
            fail(f"{where}: speculative must be true or false")
    for tree in trees:
        base = ROOT / tree
        if not base.is_dir():
            fail(f"tree {tree} does not exist")
        for path in sorted(base.rglob("*.lean")):
            relative = path.relative_to(ROOT).as_posix()
            if relative not in seen:
                fail(f"{relative} is vendored under {tree} but in no entry")


def probe_declarations(names: list[str]) -> dict[str, bool]:
    if not names:
        return {}
    for name in names:
        if not re.fullmatch(r"[^\s\"\\]+", name):
            fail(f"declaration {name!r} is not a plain name")
    listed = ", ".join(f'"{name}"' for name in names)
    source = "\n".join(
        [
            "import Mathlib",
            "open Lean Elab Command in",
            "run_cmd do",
            "  let env ← getEnv",
            f"  for s in [{listed}] do",
            f'    logInfo m!"{MARK}{{s}}\\t{{env.contains s.toName}}"',
            "",
        ]
    )
    with tempfile.TemporaryDirectory(prefix="atlas-shims-") as tmp:
        harness = Path(tmp) / "ShimProbe.lean"
        harness.write_text(source, encoding="utf-8", newline="\n")
        proc = subprocess.run(
            ["lake", "env", "lean", str(harness)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8",
        )
    blob = (proc.stdout or "") + "\n" + (proc.stderr or "")
    found: dict[str, bool] = {}
    for line in blob.splitlines():
        if MARK in line:
            name, _, value = line.split(MARK, 1)[1].partition("\t")
            found[name] = value.strip() == "true"
    if proc.returncode != 0 or set(found) != set(names):
        print(blob, file=sys.stderr)
        fail(f"Lean did not answer for every declaration (exit {proc.returncode})")
    return found


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--registry", type=Path, default=REGISTRY, help="registry to check (tests use this)")
    parser.add_argument("--registry-only", action="store_true", help="check the registry, look nothing up in Mathlib")
    args = parser.parse_args()
    trees, entries = load(args.registry)
    check_entries(trees, entries)
    if args.registry_only:
        files = sum(len(e["sources"]) for e in entries)
        print(f"check_vendor_shims registry ok: {files} vendored files in {len(entries)} entries; Mathlib NOT searched")
        return
    if not (MATHLIB / "Mathlib").is_dir():
        fail(f"no pinned Mathlib at {MATHLIB.relative_to(ROOT)}; run `lake exe cache get`")

    names = sorted({n for e in entries for n in e.get("declarations", [])})
    present = probe_declarations(names)
    mathlib_text: list[tuple[str, str]] | None = None

    blocking: list[str] = []
    warnings: list[str] = []
    for i, entry in enumerate(entries):
        label = entry["sources"][0] if len(entry["sources"]) == 1 else f"entry {i} ({len(entry['sources'])} files)"
        hits = [n for n in entry.get("declarations", []) if present.get(n)]
        hits += [
            m for m in entry.get("modules", [])
            if (MATHLIB / (m.replace(".", "/") + ".lean")).is_file()
        ]
        for hit in hits:
            line = f"{label}: Mathlib now has {hit}"
            (warnings if entry.get("speculative", False) else blocking).append(line)
        patterns = entry.get("keywords", [])
        if patterns:
            if mathlib_text is None:
                mathlib_text = [
                    (p.relative_to(MATHLIB).as_posix(), p.read_text(encoding="utf-8", errors="replace"))
                    for p in sorted((MATHLIB / "Mathlib").rglob("*.lean"))
                ]
            for pattern in patterns:
                rx = re.compile(pattern)
                files = [path for path, text in mathlib_text if rx.search(text)]
                if files:
                    shown = ", ".join(files[:3]) + (" ..." if len(files) > 3 else "")
                    warnings.append(f"{label}: Mathlib text matches {pattern!r} in {shown}; look whether it replaces the copy")

    for line in warnings:
        print(f"check_vendor_shims: warning: {line}")
    files = sum(len(e["sources"]) for e in entries)
    if blocking:
        for line in blocking:
            print(f"check_vendor_shims: {line}", file=sys.stderr)
        print(
            "check_vendor_shims: move the copy onto Mathlib's version, then update vendor/shims.json",
            file=sys.stderr,
        )
        raise SystemExit(3)
    print(
        f"check_vendor_shims ok: {files} vendored files in {len(entries)} entries, "
        f"{len(names)} declarations looked up, no replacement in the pinned Mathlib"
        + (f", {len(warnings)} warnings" if warnings else "")
    )


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    main()

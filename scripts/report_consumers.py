#!/usr/bin/env python3
"""Report which atlas declarations something else actually depends on.

A result earns its place by making something else easier to state or prove. This
report says, per shipped declaration, whether anything does: nothing at all, an
`Examples/` use-site only, or a module that is itself doing mathematics.

That third tier is the one worth reading. `Examples/PublicAPI.lean` exercises
every declaration on the public root import as policy, so "has some consumer" is
true by construction and measures the policy rather than the work. "Consumed
outside `Examples/`" is not.

This is a **work queue, not a scoreboard**, and deliberately feeds no generated
view. An `Examples/`-only declaration is a candidate for the treatment CT-4 gave
`Verification.rice` and CT-16 gave the bounded portfolio target: give it a real
downstream consumer, or retire it. Either outcome is progress; the count itself
is not a target.

Accuracy, and the bias is deliberately conservative. A declaration counts as
used in a module when that module can see a definition site through the local
import graph *and* names it in code with comments and string literals masked.
Known limits:

* Matching accepts any dotted *suffix* of a declaration's own name, so all three
  ways Lean lets a consumer write it count: `foo`, `Knowledge.foo`, and
  `AISafetyAtlas.Knowledge.foo`. `Other.foo` does not — it is a different `foo`.
* Definition sites are still found by leaf name, so two declarations sharing one
  (`Computability.rice` and its `Verification.rice` alias) treat each other's
  module as a definition site, and real use between them is invisible.
* `open`, dot-notation, and shadowing are not resolved the way the elaborator
  resolves them.

Both limits push the load-bearing count down rather than up, which is the right
direction for a queue: it will not tell you something is used when it is not.
Read it as an indicator, not a proof.

Usage:
    python3 scripts/report_consumers.py
    python3 scripts/report_consumers.py --queue    # only the work queue
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from validate_current_state import (  # noqa: E402
    dependency_closure,
    lean_code_without_comments_or_strings,
    lean_module_name,
    local_imports,
)

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "registry.yaml"
DECLARATION_INDEX = ROOT / "docs/status/declaration-index.json"
LEAN_DIR = ROOT / "AISafetyAtlas"
EXAMPLES_PREFIX = "AISafetyAtlas.Examples"


def load_declarations() -> dict[str, str]:
    """Every atlas declaration in the registry ledger, mapped to its owning ID.

    `validate_registry.py` enforces one owner per declaration. Assigning here
    rather than overwriting keeps that guarantee visible: if the invariant ever
    breaks, this raises instead of silently attributing the declaration to
    whichever row happened to be serialized last.
    """
    registry = json.loads(REGISTRY.read_text(encoding="utf-8"))
    declarations: dict[str, str] = {}
    for result in registry["results"]:
        artifact = result["lean_artifact"]
        if artifact is None:
            continue
        for declaration in artifact["declarations"]:
            name = declaration["atlas_declaration"]
            owner = declarations.setdefault(name, result["id"])
            if owner != result["id"]:
                raise SystemExit(
                    f"report_consumers: {name} is claimed by both {owner} and "
                    f"{result['id']}; run scripts/validate_registry.py"
                )
    return declarations


def lean_sources() -> dict[str, tuple[Path, str]]:
    # The root facade lives beside the directory, not inside it. Omitting it
    # severs the import graph: every Examples/ module reaches the atlas through
    # `import AISafetyAtlas`, so without the root nothing is visible from
    # anywhere and every declaration looks unused.
    paths = [ROOT / "AISafetyAtlas.lean", *sorted(LEAN_DIR.rglob("*.lean"))]
    return {
        lean_module_name(path): (path, lean_code_without_comments_or_strings(
            path.read_text(encoding="utf-8")
        ))
        for path in paths
    }


def visibility(sources: dict[str, tuple[Path, str]]) -> dict[str, set[str]]:
    """module -> every local module it can see through the import graph."""
    modules = set(sources)
    graph = {
        module: local_imports(code, modules) for module, (_, code) in sources.items()
    }
    return {module: dependency_closure(module, graph) for module in modules}


DEFINITION = "(?:theorem|lemma|def|abbrev|instance|structure|inductive)"


def definition_index(sources: dict[str, tuple[Path, str]]) -> dict[str, set[str]]:
    """leaf -> modules that *define* it, built in one pass over the tree.

    A declaration's namespace is not its module: `Preference.OverrideModel.foo`
    is proved in `Preference/Override.lean` and re-exported by the `Preference`
    facade. Deriving the home from the namespace makes the module that proves a
    theorem look like a module that consumes it, which inverts the whole report.

    One scan per module replaces one scan per (declaration, module) pair. The
    pattern is the same one this function used to compile per leaf, with the
    leaf itself turned into a capture group.
    """
    pattern = re.compile(
        rf"(?m)^\s*(?:public\s+|private\s+|protected\s+|noncomputable\s+)*"
        rf"{DEFINITION}\s+([\w'.]+)"
    )
    index: dict[str, set[str]] = {}
    for module, (_, code) in sources.items():
        for match in pattern.finditer(code):
            index.setdefault(match.group(1), set()).add(module)
    return index


def qualified_forms(declaration: str) -> list[str]:
    """Every dotted suffix of `declaration`, longest first.

    Lean lets a consumer name a declaration three ways, and all three are uses:
    fully (`AISafetyAtlas.Knowledge.foo`), relative to an enclosing namespace
    (`Knowledge.foo`), or bare (`foo`). Matching only the leaf missed the middle
    form — the idiomatic one — because a dot precedes it; matching only the full
    name missed it too. Every declaration reached that way was reported unused.

    Suffixes, not substrings: `Other.foo` is a different `foo`, not a use of
    this one, and must not count.
    """
    parts = declaration.split(".")
    return [".".join(parts[index:]) for index in range(len(parts))]


def mention_index(sources: dict[str, tuple[Path, str]]) -> dict[str, set[str]]:
    """module -> every name a use in it could be naming.

    Equivalent to searching each module for each declaration, and the reason it
    is equivalent is worth stating. The old pattern required a match to start
    where no identifier character or dot precedes it — that is, at the start of
    a maximal `[A-Za-z0-9_'.]` run — and to end where no identifier character
    follows, which a dot satisfies. So the strings that could match inside a run
    are exactly that run's prefixes at dot boundaries: `A`, `A.B`, `A.B.c` for
    `A.B.c.d`. Collecting those once per module turns 56,000 regex searches over
    the whole tree into one pass and a set lookup.
    """
    # `\w` under Unicode, because Lean identifiers are not ASCII: three
    # declarations here are named with a Greek delta, and an ASCII-only token
    # class dropped them out of the index entirely.
    token = re.compile(r"[\w'.]+")
    index: dict[str, set[str]] = {}
    for module, (_, code) in sources.items():
        names: set[str] = set()
        for run in token.findall(code):
            parts = run.split(".")
            for stop in range(1, len(parts) + 1):
                names.add(".".join(parts[:stop]))
        index[module] = names
    return index


def consumers(
    declaration: str,
    definitions: dict[str, set[str]],
    mentions: dict[str, set[str]],
    sources: dict[str, tuple[Path, str]],
    visible: dict[str, set[str]],
    drop_bare_leaf: bool = False,
) -> list[str]:
    """Modules that can see `declaration` and name it without defining it.

    `drop_bare_leaf` refuses the one-component form. Use it when the leaf is
    carried by more than one declaration in the tree, where a bare mention is
    evidence for all of them and therefore for none: `cw.sameObservation` is
    `CollisionWitness`'s field, not
    `Knowledge.IndistinguishabilityWitness.sameObservation`. A qualified
    mention still counts, so `Knowledge.Knowable.mono` is not lost along with
    it.
    """
    leaf = declaration.rsplit(".", 1)[1]
    homes = definitions.get(leaf, set())
    if not homes:
        # Re-exported alias with no local definition site: fall back to the
        # longest module prefix of the declaration's own name.
        fallback = max(
            (m for m in sources if declaration.startswith(m + ".")),
            key=len,
            default="",
        )
        homes = {fallback} if fallback else set()
    forms = set(qualified_forms(declaration))
    if drop_bare_leaf:
        forms.discard(leaf)
    found = []
    for module in sources:
        if module in homes:
            continue
        if not homes & visible.get(module, set()):
            continue
        if forms & mentions[module]:
            found.append(module)
    return sorted(found)


def indexed_names(prefix: str) -> list[str]:
    """Every public declaration under `prefix`, from the elaborated index.

    The index is a build product and records the *imported interface*, so this
    is the honest denominator for "which of the kernel's laws does anything
    use": a declaration absent here cannot be named by a consumer anyway. An
    unreadable or missing index is an error rather than an empty answer,
    because an empty answer from a completeness report is a lie.
    """
    if not DECLARATION_INDEX.exists():
        raise SystemExit(
            "report_consumers --hub needs docs/status/declaration-index.json; "
            "run scripts/generate_declaration_index.py --write after a build"
        )
    index = json.loads(DECLARATION_INDEX.read_text(encoding="utf-8"))
    return sorted(
        entry["name"]
        for entry in index.get("declarations", [])
        if isinstance(entry, dict)
        and isinstance(entry.get("name"), str)
        and entry.get("kind") != "module"
        and entry["name"].startswith(prefix)
    )


def ambiguous_leaves() -> set[str]:
    """Leaf names carried by more than one declaration anywhere in the tree.

    The source matcher resolves a use by dotted *suffix*, so a bare
    `cw.sameObservation` is evidence for every declaration whose leaf is
    `sameObservation`. `Knowledge.IndistinguishabilityWitness.sameObservation`
    and `Oversight.JointObservation.CollisionWitness.sameObservation` are the
    live pair: reading the second as a use of the first put three Oversight
    modules on the kernel's consumer list for naming their own field.

    A bare mention of a shared leaf is therefore evidence for every declaration
    carrying it, and so for none. Hub mode does not drop those declarations --
    that lost `Knowable.mono`, a real edge -- it requires a *qualified* mention
    of them instead. The count is printed, because a completeness report that
    quietly narrows part of its domain is the defect this rewrite exists to fix.
    """
    index = json.loads(DECLARATION_INDEX.read_text(encoding="utf-8"))
    seen: dict[str, int] = {}
    for entry in index.get("declarations", []):
        if not isinstance(entry, dict) or entry.get("kind") == "module":
            continue
        name = entry.get("name")
        if isinstance(name, str):
            leaf = name.rsplit(".", 1)[-1]
            seen[leaf] = seen.get(leaf, 0) + 1
    return {leaf for leaf, count in seen.items() if count > 1}


def hub_edges(
    prefix: str,
    definitions: dict[str, set[str]],
    mentions: dict[str, set[str]],
    sources: dict[str, tuple[Path, str]],
    visible: dict[str, set[str]],
) -> tuple[dict[str, set[str]], int, int]:
    """Modules outside `prefix` and outside `Examples/`, to what they name.

    A module *inside* the prefix is the prefix module itself or a submodule of
    it -- tested as such rather than by string overlap, so passing a different
    prefix does not silently exclude a same-named neighbour.

    Returns the edges, how many declarations were scanned, and how many were
    skipped as unattributable.
    """
    inside_root = prefix.rstrip(".")
    ambiguous = ambiguous_leaves()
    edges: dict[str, set[str]] = {}
    scanned = 0
    narrowed = 0
    for declaration in indexed_names(prefix):
        bare_is_ambiguous = declaration.rsplit(".", 1)[-1] in ambiguous
        narrowed += bare_is_ambiguous
        scanned += 1
        for module in consumers(
            declaration, definitions, mentions, sources, visible,
            drop_bare_leaf=bare_is_ambiguous,
        ):
            if module == inside_root or module.startswith(prefix):
                continue
            if module.startswith(EXAMPLES_PREFIX):
                continue
            edges.setdefault(module, set()).add(declaration)
    return edges, scanned, narrowed


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--json",
        metavar="PATH",
        help="write the report as JSON to PATH (the generated view agents read)",
    )
    parser.add_argument(
        "--queue",
        action="store_true",
        help="print only the declarations with no consumer doing mathematics",
    )
    parser.add_argument(
        "--hub",
        metavar="PREFIX",
        nargs="?",
        const="AISafetyAtlas.Knowledge.",
        help="print which module outside PREFIX consumes each of its declarations. "
             "PREFIX is optional and defaults to the knowability kernel; give it "
             "with a trailing dot, as AISafetyAtlas.Control.",
    )
    args = parser.parse_args()

    declarations = load_declarations()
    sources = lean_sources()
    visible = visibility(sources)
    definitions = definition_index(sources)
    mentions = mention_index(sources)

    load_bearing: list[tuple[str, str, list[str]]] = []
    examples_only: list[tuple[str, str, list[str]]] = []
    unused: list[tuple[str, str]] = []

    for declaration, origin in sorted(declarations.items()):
        found = consumers(declaration, definitions, mentions, sources, visible)
        if not found:
            unused.append((declaration, origin))
        elif all(module.startswith(EXAMPLES_PREFIX) for module in found):
            examples_only.append((declaration, origin, found))
        else:
            load_bearing.append((declaration, origin, found))

    if args.hub:
        # Which domains reach a shared kernel, and through which of its laws.
        # This answers "does the hub generalize" mechanically; what each
        # instance takes as observation and as property is a semantic fact and
        # lives in docs/guide/knowledge-model.md instead.
        #
        # The names come from the **elaborated declaration index**, not from the
        # ledger. Reading the ledger here was a real defect and not a
        # simplification: `lean_artifact.declarations` is a curated subset, so
        # `Oversight.JointObservation.Residual`'s use of
        # `knowable_iff_worstAmbiguity_le_one` was invisible -- that theorem is
        # in LAND-AMBIG-001's formalization record but not in its artifact list.
        # 73 of the kernel's 128 public declarations were unreachable this way,
        # while the guide claimed the report was complete.
        print(f"consumers of {args.hub}* outside it and outside Examples/:")
        edges, scanned, narrowed = hub_edges(
            args.hub, definitions, mentions, sources, visible
        )
        for module in sorted(edges):
            print(f"  {module}")
            for declaration in sorted(edges[module]):
                print(f"      {declaration}")
        print(f"{len(edges)} consuming module(s)")
        print(
            f"{scanned} declaration(s) scanned; {narrowed} required a qualified "
            "mention because their leaf name is shared with another declaration"
        )
        return

    if args.json:
        # The whole point of this file is that reading it costs a few kilobytes
        # while recomputing it costs minutes: the scan is quadratic in the
        # corpus. Keys are fully qualified so a consumer can look one up
        # without knowing which module defines it.
        payload = {
            "generated_by": "scripts/report_consumers.py --json",
            "counts": {
                "declarations": len(declarations),
                "load_bearing": len(load_bearing),
                "examples_only": len(examples_only),
                "no_consumer": len(unused),
            },
            "declarations": {},
            "work_queue": [],
        }
        for declaration, origin, found in load_bearing:
            payload["declarations"][declaration] = {
                "origin": origin, "tier": "load-bearing", "consumers": found,
            }
        for declaration, origin, found in examples_only:
            payload["declarations"][declaration] = {
                "origin": origin, "tier": "examples-only", "consumers": found,
            }
            payload["work_queue"].append(declaration)
        for declaration, origin in unused:
            payload["declarations"][declaration] = {
                "origin": origin, "tier": "no-consumer", "consumers": [],
            }
            payload["work_queue"].append(declaration)
        out = Path(args.json)
        out.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        print(f"wrote {out} — {len(payload['declarations'])} declarations, "
              f"{len(payload['work_queue'])} in the work queue")
        return

    if not args.queue:
        print(f"atlas declarations: {len(declarations)}")
        print(f"  consumed outside Examples/ : {len(load_bearing)}")
        print(f"  Examples/ use-site only    : {len(examples_only)}")
        print(f"  no consumer found          : {len(unused)}")
        print()

    print("Work queue — give it a downstream consumer, or retire it:")
    if not examples_only and not unused:
        print("  (empty)")
    for declaration, origin, _ in examples_only:
        print(f"  [{origin}] {declaration}  (Examples/ only)")
    for declaration, origin in unused:
        print(f"  [{origin}] {declaration}  (no consumer found)")

    if not args.queue and load_bearing:
        print()
        print("Load-bearing — something outside Examples/ depends on these:")
        for declaration, origin, found in load_bearing:
            short = ", ".join(m.replace("AISafetyAtlas.", "") for m in found[:3])
            more = f" (+{len(found) - 3})" if len(found) > 3 else ""
            print(f"  [{origin}] {declaration}\n      <- {short}{more}")


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    main()

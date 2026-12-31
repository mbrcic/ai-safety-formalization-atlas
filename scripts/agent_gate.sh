#!/usr/bin/env bash
# Cheap agent validation gate: schema + generated views + path checks.
# Does not run lake build or axiom scans (use full AGENTS.md gate for that).
set -euo pipefail

quiet=0
lean_only=0
for arg in "$@"; do
  case "$arg" in
    --quiet) quiet=1 ;;
    --fast|--lean) lean_only=1 ;;
    *) echo "usage: $0 [--quiet] [--fast]   (--lean: old name for --fast)" >&2; exit 2 ;;
  esac
done

# Agents often run the cheap gate repeatedly while iterating.  Preserve the
# full diagnostic stream on failure, but make successful probes cheap in the
# context window when explicitly requested.
if [ "$quiet" = 1 ]; then
  gate_log="$(mktemp)"
  trap 'rm -f "$gate_log"' EXIT
  # Under Bash 3.2 with `set -u`, expanding an empty array is an
  # unbound-variable error. Keep the recursive command nonempty instead.
  if [ "$lean_only" = 1 ]; then
    quiet_command=("$0" --fast)
  else
    quiet_command=("$0")
  fi
  if "${quiet_command[@]}" >"$gate_log" 2>&1; then
    if [ "$lean_only" = 1 ]; then
      echo "agent_gate: ok (quiet, --fast; Python self-tests NOT run)"
    else
      echo "agent_gate: ok (quiet; full checks passed)"
    fi
    exit 0
  fi
  cat "$gate_log"
  exit 1
fi

# --fast (--lean is the old name, still accepted) skips the five steps that
# exercise the validator scripts themselves.
#
# Those five are NOT independent of repository content, and the lane must not be
# justified that way.  test_validators copies registry.yaml, conjectures.yaml,
# tasks.yaml, formalization-search.json, AISafetyAtlas.lean, the whole
# AISafetyAtlas/ tree and several docs/ trees into a temporary tree and runs the
# validators against them; test_source_neutral_views reads the live registry;
# the a1-a3 harness reads a reproduction script and provenance documents; and
# tests/ reaches declaration locations and repository Markdown.
#
# The lane is justified by *when* it is used: it is the retry after a failure
# inside one edit cycle, and the full gate is owed before the commit regardless
# -- non-negotiable if scripts/, tests/ or a ledger schema was touched.  A green
# --fast is not a green change.
#
# Run times vary by roughly threefold between runs, so no figure is quoted here:
# measure, do not inherit a number.
# Everything that reads the tree, the ledgers, or the generated views still
# runs.  See AGENTS.md "Validation" for when the full gate is mandatory.

# The floor is Python 3.12; tests/test_python_floor.py says why. Checked once,
# here, because the failure it replaces was an AttributeError raised from inside
# whichever validator happened to run first -- which reads as a bug in that
# validator.
if ! python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 12) else 1)'; then
  echo "error: the validators need Python 3.12 or newer; python3 is $(python3 -V 2>&1)" >&2
  exit 1
fi

# The validators print mathematics (an arrow, a subscript) and read each other's
# output through pipes. Python encodes its standard streams with the platform's
# default, which on Windows is a legacy code page that has no arrow, so a
# validator there died in print() with UnicodeEncodeError (issue #84). Each script
# now sets its own streams (tests/test_standard_streams.py); this does the same
# for the other Python programs run here, pytest among them. It pins the streams,
# and only the streams: every file is opened with an explicit
# encoding at its call site, which tests/test_text_io_explicit.py enforces. On a
# UTF-8 locale it changes nothing.
export PYTHONIOENCODING=utf-8

skip_self_tests() { [ "$lean_only" = 1 ]; }

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "==> validate_registry"
python3 scripts/validate_registry.py

echo "==> validate_source_review"
python3 scripts/validate_source_review.py

echo "==> validate_conjectures"
python3 scripts/validate_conjectures.py

echo "==> validate_intake"
python3 scripts/validate_intake.py

echo "==> validate_tasks"
python3 scripts/validate_tasks.py

if skip_self_tests; then
  echo "==> test_validators, test_source_neutral_views, test_a1_a3_pattern_a_harness (skipped: --fast)"
else
  echo "==> test_validators"
  python3 scripts/test_validators.py

  echo "==> test_source_neutral_views"
  python3 scripts/test_source_neutral_views.py

  echo "==> test_a1_a3_pattern_a_harness"
  python3 scripts/test_a1_a3_pattern_a_harness.py
fi

echo "==> generate_registry_views --check"
python3 scripts/generate_registry_views.py --check

echo "==> validate_current_state"
python3 scripts/validate_current_state.py

echo "==> check_wolpert_status_table"
python3 scripts/check_wolpert_status_table.py

echo "==> check_wolpert_2018_status_table"
python3 scripts/check_wolpert_2018_status_table.py

echo "==> generate_dependency_graph --check"
python3 scripts/generate_dependency_graph.py --check

echo "==> check_public_api"
python3 scripts/check_public_api.py

echo "==> check_examples_layout"
python3 scripts/check_examples_layout.py

echo "==> check_example_coverage"
python3 scripts/check_example_coverage.py

echo "==> check_coverage_audit"
python3 scripts/check_coverage_audit.py

# Vendored files that wait for a Mathlib replacement: every file of a listed
# tree is registered with its attribution, and an exact replacement in the
# pinned Mathlib fails the gate (exit 3). Imports all of Mathlib once. Without a
# Mathlib checkout only the registry is checked, and the output says so; CI's
# cheap job has no toolchain, and its Lean job runs the full check.
echo "==> check_vendor_shims"
if [ -d .lake/packages/mathlib/Mathlib ]; then
  python3 scripts/check_vendor_shims.py
else
  python3 scripts/check_vendor_shims.py --registry-only
fi

# Witness debt, pinned so it cannot drift back up. Two numbers, because
# "grounded" is weaker than "applied": the first counts a registry citation as
# grounding and a citation instantiates nothing, so the second is the vacuity
# figure. Lower either pin when the debt falls; raising one is a decision to
# state out loud, not a way to make the gate quiet.
echo "==> check_witness_debt"
# Raised 8 -> 11 and 314 -> 317 on 2026-09-16 for the OversightBudget debt, and
# LOWERED to 3 and 299 on 2026-09-21 when that debt was paid, then to 251 the
# same day as the silent-vacuity queue was worked through Sovereignty, Ashby's
# counting law, the control-loss cluster and Wolpert's devices. The second is the ratchet
# that matters and it only goes down:
# AISafetyAtlas.Examples.Control.OversightBudget carries both corollaries at fair
# coins, where every entropy is positive, the blind-channel bound is attained and
# the duplication bound's slack is named by oneReading_entropyReduction_eq; and
# frozen_outcome_bound grounds Ashby's regulation bound at a chain whose rate is
# zero and whose initial state is not, with frozen_bound_needs_initial proving
# the same inequality false once H[X0] is dropped.
# The 3 that remain are not work: 2 are the provably vacuous Causal.O24Solution
# pair recorded in docs/status/witness-vacuity.json, with the third downstream of
# one of them. Lower either pin when the debt falls; raising one is a decision to
# state out loud, not a way to make the gate quiet.
python3 scripts/check_witness_debt.py --max-ungrounded 3 --max-unapplied 31

# A module named in no ledger is not distinguishable from one that needs no
# ledger row unless somebody writes the reason down. Fourteen modules of the
# 2026-09-10 merge sat in that state and the gate passed *because* their rows
# were absent.
echo "==> check_module_graded"
python3 scripts/check_module_graded.py

# Advisory: reports Wider/Beyond rows with no worked witness. Never blocks —
# it produces a worklist, and most unwitnessed rows are fine.
#
# Truncated with `awk`, never `head`. This script runs under `pipefail`, and
# `head` closes the pipe as soon as it has its lines: the writer then takes
# SIGPIPE, Python turns that into a BrokenPipeError, and an *advisory* check
# fails the whole gate for having had too much to say. `awk` reads its input to
# the end, so the truncation stays a display choice. `check_scope_witnesses`
# already prints 44 lines and grows with the registry, so this is the live case.
echo "==> check_statement_freeze (advisory)"
python3 scripts/check_statement_freeze.py | awk 'NR <= 20'

echo "==> check_scope_witnesses (advisory)"
python3 scripts/check_scope_witnesses.py | awk 'NR <= 1'

# Advisory for the same reason, and the complementary axis: `check_scope_witnesses`
# asks whether a widening is exhibited, this asks whether a narrowing has been
# adjudicated. The audit's counting section names this check as owed and missing.
echo "==> check_scope_owed (advisory)"
python3 scripts/check_scope_owed.py | awk 'NR <= 1'

# Advisory: says what a branch did to statements as opposed to proofs. On a
# feature branch new theorems are the point, so this never blocks; run it with
# --fail-on-drift for a toolchain migration, where the answer should be none.
# Skipped when origin/main is not fetched, as in a shallow CI checkout.
echo "==> check_statement_drift (advisory)"
if git rev-parse --verify --quiet origin/main >/dev/null; then
  # Both summary lines matter: an adjudication is a declaration the tool cannot
  # classify, and printing only the first line would hide whichever came second.
  python3 scripts/check_statement_drift.py --ref origin/main \
    | grep -E "^(adjudicate|statement drift)" || true
else
  echo "check_statement_drift skipped: origin/main is not available in this checkout"
fi

# The silent elaboration changes a migration records rest on substitution-class
# verdicts, and a verdict is only worth what still holds it up: a class widened,
# a dump edited, or a regression in the classifier would leave the recorded
# "every silent change is accounted for" true of nothing. Reading the committed
# dumps needs no toolchain and takes a second, so the accounting is checked here
# and not only in CI. The awk filter reads its input to the end -- `head` would
# SIGPIPE the writer and, under pipefail, fail the gate for succeeding too
# loudly -- and pipefail keeps the checker's own exit status.
echo "==> check_elaboration_drift --classify"
python3 scripts/check_elaboration_drift.py --classify \
  docs/status/elab-baseline-v4310.json docs/status/elab-baseline-v4330.json \
  | awk '/^elaboration classes:/ || /silent change\(s\)/ || /^check_elaboration_drift:/'

echo "==> generate_non_claims --check"
python3 scripts/generate_non_claims.py --check

echo "==> check_docstring_identifiers"
python3 scripts/check_docstring_identifiers.py

# check_conjecture_grade_prose is the one gate script that reads a ledger through
# the real YAML parser rather than the hand-rolled one, so PyYAML is a genuine
# dependency of this step and of no other. Skipped with a notice like pytest and
# ty below, rather than crashing with a traceback: a contributor who was told the
# validators need no install should not meet a ModuleNotFoundError here.
if python3 -c "import yaml" >/dev/null 2>&1; then
  echo "==> check_conjecture_grade_prose"
  python3 scripts/check_conjecture_grade_prose.py
else
  echo "==> check_conjecture_grade_prose"
  echo "PyYAML not installed; skipping conjecture prose check (CI runs it)"
fi

echo "==> check_cited_declarations"
python3 scripts/check_cited_declarations.py

# `generate_declaration_index.py --check` is deliberately NOT here either, for
# the same reason and with a fresher scar. The declaration index is the
# elaborated environment eight checks in this gate resolve names against, and it
# was found twenty commits stale while this gate reported green -- so it was
# added here, first, to close that. It elaborates through `lake`, which this
# gate's CI job does not install, and the very next push met
# `FileNotFoundError: 'lake'` in twelve seconds. CI regenerates the index in the
# Lean job and asserts the committed copy is current with `git diff
# --exit-code`, which is the enforcement; a local run that wants the same answer
# runs the generator, not this script.
#
# The residual hazard is real and is not closed by this file: a local
# `agent_gate.sh` can still be green against a stale index. That is the same
# trade the intake check makes below, and it is recorded rather than papered.

# `check_intake_statements.py` is deliberately NOT here. It elaborates the
# deposited statements through `lake env lean`, and this gate's contract is the
# first line of this file: schema, generated views and path checks, no build.
# It sat here for one commit on the reasoning that an empty lane costs nothing,
# which was true and irrelevant: the CI job that runs this gate installs pytest
# and nothing else, so the *first* real intake submission would have met a
# missing `lake` rather than a verdict. It runs in the Lean job instead, beside
# `check_print_axioms.py`, which is the established home for a check that needs
# the build.

echo "==> check_docs_paths"
python3 scripts/check_docs_paths.py

# Shape-level regressions (malformed containers, wrong metadata types). Kept in
# pytest because they are parameterised and pytest is not a dependency of the
# repository — a contributor without it still gets every check above, and CI
# installs it so the suite is not optional there.
if skip_self_tests; then
  echo "==> pytest tests/ (skipped: --fast)"
elif python3 -c "import pytest" >/dev/null 2>&1; then
  echo "==> pytest tests/"
  python3 -m pytest tests/ -q --no-header -p no:cacheprovider
else
  echo "==> pytest tests/"
  echo "pytest not installed; skipping tests/ (CI runs it)"
fi

# Type checking is not decoration here: it found a `match.lastindex >= 3`
# comparison against a value the standard library types as `int | None`, and two
# `.group()` calls guarded by a helper that narrows nothing.
if skip_self_tests; then
  echo "==> ty check (skipped: --fast)"
elif command -v ty >/dev/null 2>&1; then
  echo "==> ty check"
  ty check scripts/ tests/
else
  echo "==> ty check"
  echo "ty not installed; skipping type check (CI runs it)"
fi

# Blocking. The advisory drift checks above
# never block, because a feature branch is supposed to add statements; a
# toolchain bump is not, and the flag written for that case was never wired to
# anything. This decides which situation it is from lean-toolchain rather than
# from intent, and passes untouched on an ordinary branch.
#
# It runs LAST, and that placement is load-bearing. It used to sit in the middle,
# and because this script runs under `set -e`, a migration awaiting a human
# verdict aborted the gate before six later stages ever executed --
# check_elaboration_drift, generate_non_claims, check_docstring_identifiers,
# check_conjecture_grade_prose, check_cited_declarations, check_docs_paths,
# pytest and ty. Four of those were red for the whole time the migration sat
# unadjudicated, and every report of "green except the migration item" was made
# over a gate that had stopped early. A stage that blocks pending a human
# decision must not stand in front of stages that do not.
echo "==> check_migration_adjudicated"
python3 scripts/check_migration_adjudicated.py

# Blocking, and last for the same reason check_migration_adjudicated is late:
# it fails pending human work -- an unconditional stress package for every
# frontier -- and a stage that waits on a person must not stand in front of
# stages that do not. Passing it does not establish that a frontier is
# satisfiable. Every check above still runs and still reports before this one
# can abort the script.
#
# It is not advisory, and the reason is this: a frontier that is
# false rather than unproved makes every theorem standing on it *unapplicable*
# rather than conditional, and does so invisibly -- the freeze, the axiom audit,
# the scope grading, the worked examples and the kernel all stayed green over
# one. An advisory line in a 40-stage log is exactly the surface that missed it.
#
# Its output is one line per frontier naming what backs it, so a passing run is
# itself the record of the evidence package.
echo "==> check_frontier_evidence"
python3 scripts/check_frontier_evidence.py

if skip_self_tests; then
  echo "agent_gate: ok (--lean; Python self-tests NOT run, lake build not run)"
  echo "  Run without --lean before committing: the skipped steps are the only"
  echo "  checks on the validator scripts themselves, and CI runs them."
else
  echo "agent_gate: ok (cheap validators only; lake build not run)"
fi

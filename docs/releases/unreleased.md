# Unreleased: since `v0.10.1`

Draft of the next release note.

The release note for `v0.10.1` is [`v0.10.1.md`](v0.10.1.md).

## What changed since v0.10.1

- **Text I/O names its encoding and newline** (#86, closes #85, fixes the
  encoding failures of #84). Every text-mode file call in `scripts/` and `tests/`
  passes `encoding="utf-8"`, every write also passes `newline="\n"`, and every
  `text=True` subprocess call passes `encoding=`. `.gitattributes` sets
  `* text=auto eol=lf`; `agent_gate.sh` and `tests/conftest.py` set
  `PYTHONIOENCODING=utf-8`. `tests/test_text_io_explicit.py` holds every call site
  to these rules. On Windows the validators and the gate's checks now run without
  `PYTHONUTF8=1`; the platform test failures that remain are tracked in #91.
  By MaxwellCalkin. trencinodin-stack independently fixed the same two issues in
  #88 and #89, which were closed only because #86 had covered the same call sites
  first.

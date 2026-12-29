"""Make a script's standard streams UTF-8, whatever the platform's default is.

The scripts here print mathematics (an arrow, a subscript, a Lean name). Python
encodes redirected output with the platform's default, which on Windows is a
legacy code page: a character that page lacks raises ``UnicodeEncodeError`` in
``print()``, and one it has is written as bytes that are not UTF-8 (issue #84).

Each script calls ``use_utf8_streams`` first when it is run, and not when it is
imported, so importing a script never changes the importer's streams.
``tests/test_standard_streams.py`` holds every script to that.
"""

from __future__ import annotations

import io
import sys


def use_utf8_streams() -> None:
    """Encode stdout and stderr as UTF-8, keeping each one's error handler."""
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            # Naming an encoding alone would reset the handler to "strict", and
            # stderr's "backslashreplace" is what lets it report any error.
            stream.reconfigure(encoding="utf-8", errors=stream.errors)

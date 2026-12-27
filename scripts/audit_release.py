#!/usr/bin/env python3
"""Compatibility entry point for the immutable v0.1 release audit."""

from audit_release_v0_1 import main


if __name__ == "__main__":
    from utf8_streams import use_utf8_streams

    use_utf8_streams()
    main()

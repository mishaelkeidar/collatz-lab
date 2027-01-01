#!/usr/bin/env python3
"""Backward-compatible entry point for the canonical Collatz implementation.

Keep this module so existing imports, scripts, and CLI invocations continue
working while callers migrate to core.mathematics.collatz.
"""

from pathlib import Path
import sys

# Some legacy scripts add only the src directory to sys.path before importing
# this module. Ensure the repository root is also importable so the new core
# package resolves consistently from every supported entry point.
_REPOSITORY_ROOT = str(Path(__file__).resolve().parents[1])
if _REPOSITORY_ROOT not in sys.path:
    sys.path.insert(0, _REPOSITORY_ROOT)

from core.mathematics.collatz import (  # noqa: E402, F401
    check_range,
    collatz_sequence,
    main,
    steps_to_one,
)


if __name__ == "__main__":
    sys.exit(main())

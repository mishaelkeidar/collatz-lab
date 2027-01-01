#!/usr/bin/env python3
"""Backward-compatible entry point for the canonical Collatz implementation.

Keep this module so existing imports, scripts, and CLI invocations continue
working while callers migrate to core.mathematics.collatz.
"""

import sys

from core.mathematics.collatz import (  # noqa: F401
    check_range,
    collatz_sequence,
    main,
    steps_to_one,
)


if __name__ == "__main__":
    sys.exit(main())

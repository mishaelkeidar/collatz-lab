#!/usr/bin/env python3
"""Backward-compatible import and CLI shim for core.mathematics.cycle_check."""

from pathlib import Path
import sys

_REPOSITORY_ROOT = str(Path(__file__).resolve().parents[1])
if _REPOSITORY_ROOT not in sys.path:
    sys.path.insert(0, _REPOSITORY_ROOT)

from core.mathematics.cycle_check import compositions, find_cycles, main, v2

__all__ = ["compositions", "find_cycles", "main", "v2"]


if __name__ == "__main__":
    main()

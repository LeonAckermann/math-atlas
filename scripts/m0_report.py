#!/usr/bin/env python3
"""Compatibility entry point: the extraction report is now scripts/raw_report.py (atlas-raw/1, M0 and
M1 checks). Kept so existing callers (ci.yml's --help smoke test, PLAN.md §14) keep working."""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from raw_report import main  # noqa: E402

if __name__ == "__main__":
    sys.exit(main())

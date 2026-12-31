#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LAKE_ARTIFACT_CACHE=true
export MATHLIB_NO_CACHE_ON_UPDATE=1
# A minimal cache call materializes the exact dependencies pinned in
# the existing Lake manifest without updating them.
lake exe cache get Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
lake cache get --package=TauCeti --mappings-only --rev=cfcbe3fbcc2f79cbc65825f61a23f7f969c61212
python3 liu-v3-audit/cache-targets.py Functoriality.LiuV3.Audit > liu-v3-audit/cache-targets.txt
lake exe cache get $(cat liu-v3-audit/cache-targets.txt)

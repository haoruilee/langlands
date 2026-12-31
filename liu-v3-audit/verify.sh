#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LAKE_ARTIFACT_CACHE=true
test "$(git rev-parse HEAD)" = f87adee19535a35624028a8eb037f29617cfff54
test "$(cat lean-toolchain)" = leanprover/lean4:v4.38.0-rc2
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 3b556f815b813d7d43e156c4ffc2c07abb413ce0
test "$(git -C .lake/packages/TauCeti rev-parse HEAD)" = cfcbe3fbcc2f79cbc65825f61a23f7f969c61212
# Upstream sources and dependencies must be unmodified; only the overlay may be added.
git diff --quiet HEAD
git -C .lake/packages/mathlib diff --quiet HEAD
git -C .lake/packages/TauCeti diff --quiet HEAD
# Build only audited modules; the upstream project has unrelated incomplete results.
lake build Functoriality.LiuV3.Audit
lake env lean --trust=0 Functoriality/LiuV3/Audit.lean | tee liu-v3-audit/axioms-aggregate.log
python3 liu-v3-audit/audit.py liu-v3-audit/axioms-aggregate.log

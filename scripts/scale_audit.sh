#!/usr/bin/env bash
# Scale audit of the condensed RH proof (condensed-rh, pinned in lake-manifest.json).
#
# Builds a private copy of the condensed proof in which the hierarchy of scales
# `1000 * logX ≤ logX₁` (`New.Data.logX_le_logX₁`) is weakened to `K * logX ≤ logX₁`, and lists the
# declarations whose proofs fail. With PATCH49=1 (the default) the exponent 999 of the twist errors
# (`New.Selmer.isNegligible_twistError`) is also lowered to 49, as justified in Hook-RH by
# `HookRH.ExplicitExponents.isNegligible_twistError_49`. Nothing upstream is modified: the copy lives
# in a temporary directory and reuses the existing builds of the dependencies.
#
# With GAP=1 the half-gap `halfGap = r^8` is also lowered to `r^6 * m^9`, and the discrete-series
# threshold `r^7` (FillingData, DeepLevelVanishing) to `r^6 * m^8`; use K = 1000 to vary the gap alone.
#
# Usage: scripts/scale_audit.sh K [WORKDIR]      (run from the root of Hook-RH, after `lake build`)
# Results reported in the paper (§4.5), checked at condensed-rh c5a6c91 and at 1bdf7c8: K = 290 builds the whole proof, including `Main`; K = 280
# fails only in `New.Spanning.Bessel.FillingData`; K = 175 also fails in
# `New.UpperBound.Kernels.DefiniteKernelSize`; K = 200 passes the latter. GAP=1 with K = 1000 builds
# the whole proof with `halfGap = r^6 * m^9`.
set -euo pipefail
K=${1:?usage: scale_audit.sh K [WORKDIR]}
ROOT=$(pwd)
W=${2:-$(mktemp -d)}
GRH=$ROOT/.lake/packages/GRH
mkdir -p "$W/.lake/packages"
cp -r "$GRH/src" "$GRH/lakefile.toml" "$GRH/lake-manifest.json" "$GRH/lean-toolchain" "$GRH/Challenge.lean" "$GRH/scripts" "$W/"
for d in "$ROOT"/.lake/packages/*; do n=$(basename "$d"); [ "$n" != GRH ] && ln -sfn "$d" "$W/.lake/packages/$n"; done
cp -r "$GRH/.lake/build" "$W/.lake/" 2>/dev/null || true
cd "$W"
grep -rl "1000 \* logX ≤ logX₁\|1000 \* D.logX ≤ D.logX₁" src | xargs sed -i \
  "s/1000 \* logX ≤ logX₁/$K * logX ≤ logX₁/; s/1000 \* D\.logX ≤ D\.logX₁/$K * D.logX ≤ D.logX₁/g"
if [ "${PATCH49:-1}" = 1 ]; then
  F=src/New/Congruences/FitTwistsExist.lean
  sed -i 's/D.IsNegligible 999 fun l/D.IsNegligible 49 fun l/; s/_ ≤ D.x ^ 999 := D.le_of_hasLogBound/_ ≤ D.x ^ 49 := D.le_of_hasLogBound/; s/(1 + 2 \* D.t) \* D.x ^ 999/(1 + 2 * D.t) * D.x ^ 49/' "$F"
fi
if [ "${GAP:-0}" = 1 ]; then
  sed -i "s/^def halfGap : ℕ := D.r ^ 8/def halfGap : ℕ := D.r ^ 6 * D.m ^ 9/" src/New/Reduction/Data/AdmissibleData.lean
  sed -i "s/D.halfGap (40 \* D.logX + (if u then 25 else 0))/D.halfGap (34.5 * D.logX + (if u then 46 else 0))/; s/D.gap (40 \* D.logX + (if u then 27 else 0))/D.gap (34.5 * D.logX + (if u then 48 else 0))/" src/New/Reduction/Data/Magnitudes.lean
  sed -i 's/D\.r \^ 7/D.r ^ 6 * D.m ^ 8/g' src/New/Spanning/Bessel/FillingData.lean src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean
fi
if lake build New Main > build.log 2>&1; then
  echo "K=$K: the whole condensed proof builds (log: $W/build.log)"
else
  echo "K=$K: failures (log: $W/build.log)"
  grep -E "^✖|^error: src" build.log || true
fi

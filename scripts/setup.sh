#!/usr/bin/env bash
# Set up a machine to build Hook-RH and its paper. Idempotent; run from anywhere.
#
#   bash scripts/setup.sh
#
# 1. installs elan (the Lean toolchain manager) if it is missing; `lean-toolchain` picks the version;
# 2. fetches Mathlib's prebuilt cache (`mathlib/cache`: the GRH formalisation's own `cache` only runs
#    inside its repository) and builds the library (the GRH formalisation and Tau Ceti are
#    fetched by Lake at the commits pinned in `lake-manifest.json`; only the few modules Hook-RH
#    imports are compiled);
# 3. installs the TeX packages that compile `paper/fock_hook_identity.tex` with XeLaTeX or LuaLaTeX
#    (skipped where apt-get is unavailable, or with HOOK_RH_SKIP_TEX=1).
set -euo pipefail
cd "$(dirname "$0")/.."

if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"

lake exe mathlib/cache get
lake build

if [ "${HOOK_RH_SKIP_TEX:-0}" != 1 ] && command -v apt-get >/dev/null 2>&1; then
  TEX="texlive-luatex texlive-xetex texlive-latex-recommended texlive-latex-extra \
    texlive-fonts-recommended fonts-dejavu-core latexmk"
  apt-get install -y --no-install-recommends $TEX \
    || { apt-get update -qq && apt-get install -y --no-install-recommends $TEX; }
fi

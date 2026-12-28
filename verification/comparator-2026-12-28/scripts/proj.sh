#!/bin/bash
set -euxo pipefail
. $HOME/tb-comparator/env.sh
cd $TB
git clone -q --branch v1.0 https://github.com/MattGaiser/thin-basis-order-two proj
cd proj
git log -1 --format='proj %H %ci'
cat >> lakefile.lean <<'L'

-- Added locally for comparator: expose the unmodified trusted statement files as modules.
lean_lib Statement where
  srcDir := "reference"

lean_lib Corollary where
  srcDir := "reference"
L
lake exe cache get
git status --short; git diff
git diff > $TB/logs/proj-lakefile.patch
ls .lake/build 2>/dev/null || echo "no project build artifacts yet"

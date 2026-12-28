#!/bin/bash
set -euxo pipefail
. $HOME/tb-comparator/env.sh
cd $TB/src/comparator
python3 -I $TB/compat.py Main.lean
lake build comparator; cp .lake/build/bin/comparator $T/bin/comparator-master
git diff > $TB/logs/comparator-master-compat.patch; cat $TB/logs/comparator-master-compat.patch
cd $TB/src
git clone -q --branch v4.33.0 https://github.com/leanprover/comparator comparator-v4.33.0
cd comparator-v4.33.0
git log -1 --format='comparator-release %H %ci'
echo leanprover/lean4:v4.33.1 > lean-toolchain
lake build comparator; cp .lake/build/bin/comparator $T/bin/comparator-v4.33.0; git status --short
# sandbox must really confine writes (--best-effort can silently degrade)
mkdir -p $TB/sbtest/ro $TB/sbtest/rw
if landrun --best-effort --ro / --rw /dev -ldd -add-exec -- /usr/bin/touch $TB/sbtest/ro/x; then echo SANDBOX-INEFFECTIVE; exit 1; else echo sandbox-blocks-write-ok; fi
landrun --best-effort --ro / --rw /dev --rwx $TB/sbtest/rw -ldd -add-exec -- /usr/bin/touch $TB/sbtest/rw/y && echo sandbox-allows-rw-ok
if landrun --best-effort --ro / --rw /dev -ldd -add-exec -- /usr/bin/curl -sS -m 10 https://github.com -o /dev/null; then echo NET-OPEN; else echo sandbox-blocks-net-ok; fi
# upstream test suites with the real landrun and nanoda on PATH
for d in comparator-v4.33.0 comparator; do
  cp -r $TB/src/$d $TB/dl/test-$d
  (cd $TB/dl/test-$d && COMPARATOR_LANDRUN=$T/bin/landrun COMPARATOR_LEAN4EXPORT=$T/bin/lean4export lean --run runtests.lean > $TB/logs/runtests-$d.log 2>&1) && echo "runtests $d OK" || echo "runtests $d FAILED"
done

#!/bin/bash
set -euxo pipefail
. $HOME/tb-comparator/env.sh
# proj_trick (issue 68) on the 4.33 release binary, to confirm the failure comes from the 4.33 toolchain and not from our patch
cd $TB/dl/test-comparator-v4.33.0
cp -r $TB/src/comparator/tests/projects/proj_trick $TB/dl/pt433; cp lean-toolchain $TB/dl/pt433/
printf 'name = "pt"\nversion = "0.1.0"\n[[lean_lib]]\nname = "Solution"\n[[lean_lib]]\nname = "Challenge"\n' > $TB/dl/pt433/lakefile.toml
(cd $TB/dl/pt433 && COMPARATOR_LANDRUN=$T/bin/landrun COMPARATOR_LEAN4EXPORT=$T/bin/lean4export lake env $T/bin/comparator-v4.33.0 config.json) && echo "proj_trick: v4.33.0 release ACCEPTS (known gap)" || echo "proj_trick: v4.33.0 release rejects"
# unmodified upstream master, its own toolchain (Lean 4.35.0)
cd $TB/src
git clone -q https://github.com/leanprover/comparator comparator-upstream
cd comparator-upstream
git log -1 --format='comparator-upstream %H %ci'; cat lean-toolchain
lake build comparator lean4export; git status --short
cp .lake/build/bin/comparator $T/bin/comparator-upstream
cp -r $TB/src/comparator-upstream $TB/dl/test-upstream
cd $TB/dl/test-upstream
COMPARATOR_LANDRUN=$T/bin/landrun COMPARATOR_LEAN4EXPORT=$TB/src/comparator-upstream/.lake/packages/lean4export/.lake/build/bin/lean4export lean --run runtests.lean > $TB/logs/runtests-comparator-upstream.log 2>&1 && echo "runtests upstream OK" || echo "runtests upstream FAILED"
tail -30 $TB/logs/runtests-comparator-upstream.log
# does the systemd-run wrapper really block AF_UNIX?
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pipe --wait -q python3 -c 'import socket; socket.socket(socket.AF_UNIX)' && echo "AF_UNIX NOT blocked" || echo "AF_UNIX blocked"
systemd-run --user --pipe --wait -q python3 -c 'import socket; socket.socket(socket.AF_UNIX); print("control ok")'

#!/bin/bash
set -uo pipefail
. $HOME/tb-comparator/env.sh
TC=$ELAN_HOME/toolchains/leanprover--lean4---v4.33.1/bin
P=$T/bin:$TC:/usr/bin:/bin
cd $TB/proj
for judge in v4.33.0 upstream; do
 for thm in thin finite; do
  log=$TB/logs/run-comparator-$judge-$thm.log
  rm -rf .lake/build
  {
    echo "== $(date -u +%FT%TZ) judge=comparator-$judge config=config-$thm.json"
    cat $TB/config-$thm.json
    echo "== project HEAD $(git rev-parse HEAD); status:"; git status --short
    sha256sum reference/*.lean Basis/Main.lean lakefile.lean lake-manifest.json lean-toolchain
    sha256sum $T/bin/comparator-$judge $T/bin/lean4export $T/bin/nanoda_bin $T/bin/landrun
    ls .lake/build 2>/dev/null || echo "no project build artifacts before run"
    PATH=$P lean --version
    echo "== command: systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pipe --wait ... lake env comparator-$judge config-$thm.json"
    systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pipe --wait \
      -E PATH="$P" -E COMPARATOR_LANDRUN=$T/bin/landrun -E COMPARATOR_LEAN4EXPORT=$T/bin/lean4export -E COMPARATOR_NANODA=$T/bin/nanoda_bin \
      --working-directory $TB/proj -- bash -c "lake env $T/bin/comparator-$judge $TB/config-$thm.json"
    echo "== EXIT $? at $(date -u +%FT%TZ)"
  } > $log 2>&1
  echo "$judge $thm: $(tail -1 $log)"
  df -h $HOME | tail -1
 done
done
echo ALLDONE

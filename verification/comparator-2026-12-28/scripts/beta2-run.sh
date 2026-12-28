#!/bin/bash
set -uo pipefail
. $HOME/tb-comparator/env.sh
P=$T/bin:$ELAN_HOME/toolchains/leanprover--lean4---v4.33.1/bin:/usr/bin:/bin
cd $TB/proj
run() { # judge config log
  log=$TB/logs/$3
  {
    echo "== $(date -u +%FT%TZ) judge=comparator-$1 config=$2"
    cat $TB/$2
    echo "== project HEAD $(git rev-parse HEAD); status:"; git status --short
    sha256sum reference/*.lean Basis/Beta2.lean Basis/Stohr.lean Basis/Main.lean lakefile.lean lake-manifest.json lean-toolchain
    sha256sum $T/bin/comparator-$1 $T/bin/lean4export $T/bin/nanoda_bin $T/bin/landrun
    ls .lake/build 2>/dev/null >/dev/null && echo "project build artifacts present before run" || echo "no project build artifacts before run"
    PATH=$P lean --version
    systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pipe --wait \
      -E PATH="$P" -E COMPARATOR_LANDRUN=$T/bin/landrun -E COMPARATOR_LEAN4EXPORT=$T/bin/lean4export -E COMPARATOR_NANODA=$T/bin/nanoda_bin \
      --working-directory $TB/proj -- bash -c "lake env $T/bin/comparator-$1 $TB/$2"
    echo "== EXIT $? at $(date -u +%FT%TZ)"
  } > $log 2>&1
  echo "$3: $(tail -1 $log)"
  df -h $HOME | tail -1
}
for judge in upstream v4.33.0; do
  rm -rf .lake/build
  run $judge beta2-config.json beta2-run-comparator-$judge.log
done
# negative control: tampered copy of the challenge (only limsupRatio's body differs) must be rejected
mkdir -p negctl
sed 's/Set\.Icc 1 X/Set.Icc 0 X/' reference/Beta2Statement.lean > negctl/Beta2Tampered.lean
printf '\nlean_lib Beta2Tampered where\n  srcDir := "negctl"\n' >> lakefile.lean
diff reference/Beta2Statement.lean negctl/Beta2Tampered.lean
for judge in upstream v4.33.0; do
  run $judge beta2-config-negctl.json beta2-negctl-comparator-$judge.log
done
echo ALLDONE

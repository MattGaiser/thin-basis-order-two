#!/bin/bash
set -euxo pipefail
. $HOME/tb-comparator/env.sh
cd $TB/src
git clone -q https://github.com/Zouuup/landrun && (cd landrun && git log -1 --format='landrun %H %ci' && CGO_ENABLED=0 go build -o $T/bin/landrun cmd/landrun/main.go)
git clone -q https://github.com/ammkrn/nanoda_lib && (cd nanoda_lib && git log -1 --format='nanoda %H %ci' && CC=$T/bin/zcc CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=$T/bin/zcc cargo build --release && cp target/release/nanoda_bin $T/bin/)
git clone -q https://github.com/leanprover/lean4export && (cd lean4export && git checkout -q v4.33.0 && echo leanprover/lean4:v4.33.1 > lean-toolchain && git log -1 --format='lean4export %H %ci' && lake build && cp .lake/build/bin/lean4export $T/bin/ && git status --short)
git clone -q https://github.com/leanprover/comparator && (cd comparator && git log -1 --format='comparator %H %ci'
  echo leanprover/lean4:v4.33.1 > lean-toolchain
  sed -i 's/rev = "master"/rev = "15f6055e299ad5b89345e533cc2192f4cc00f659"/' lakefile.toml
  sed -i 's/"rev": "5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe"/"rev": "15f6055e299ad5b89345e533cc2192f4cc00f659"/; s/"inputRev": "master"/"inputRev": "15f6055e299ad5b89345e533cc2192f4cc00f659"/' lake-manifest.json
  lake build comparator lean4export; cp .lake/build/bin/comparator $T/bin/; git diff; git -C .lake/packages/lean4export log -1 --format='comparator-dep lean4export %H')
ls -la $T/bin; $T/bin/landrun --version

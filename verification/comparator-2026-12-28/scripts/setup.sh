#!/bin/bash
set -euxo pipefail
. $HOME/tb-comparator/env.sh
mkdir -p $T/bin $TB/logs $TB/dl $TB/src
cd $TB/dl
# Go (checksum from go.dev)
curl -fsSL 'https://go.dev/dl/?mode=json' > go.json
read GOF GOSHA < <(python3 -I -c 'import json;r=json.load(open("go.json"))[0];f=[x for x in r["files"] if x["os"]=="linux" and x["arch"]=="amd64" and x["kind"]=="archive"][0];print(f["filename"],f["sha256"])')
curl -fsSLO https://go.dev/dl/$GOF
echo "$GOSHA  $GOF" | sha256sum -c
tar -C $T -xzf $GOF
go version
# zig, used only as the C linker for Rust (no system gcc / libc-dev on this VM)
curl -fsSL https://ziglang.org/download/index.json > zig.json
read ZU ZSHA < <(python3 -I -c 'import json,re;j=json.load(open("zig.json"));v=max((k for k in j if re.fullmatch(r"\d+\.\d+\.\d+",k)),key=lambda s:tuple(map(int,s.split("."))));a=j[v]["x86_64-linux"];print(a["tarball"],a["shasum"])')
curl -fsSL $ZU -o zig.tar.xz
echo "$ZSHA  zig.tar.xz" | sha256sum -c
mkdir -p $T/zig && tar -C $T/zig --strip-components=1 -xJf zig.tar.xz
$T/zig/zig version
cat > $T/bin/zcc <<'Z'
#!/bin/bash
# cc shim for rustc: drop rust's --target=x86_64-unknown-linux-gnu, which zig does not parse
args=()
for a in "$@"; do case "$a" in --target=*) ;; *) args+=("$a");; esac; done
exec "$HOME/tb-comparator/tools/zig/zig" cc -target x86_64-linux-gnu "${args[@]}"
Z
chmod +x $T/bin/zcc
# Rust
curl -fsSL https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init -o rustup-init
curl -fsSL https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init.sha256 | awk '{print $1"  rustup-init"}' | sha256sum -c
chmod +x rustup-init && ./rustup-init -y --no-modify-path --profile minimal --default-toolchain stable
# fresh private elan + Lean 4.33.1
curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
sh elan-init.sh -y --no-modify-path --default-toolchain leanprover/lean4:v4.33.1
lean --version

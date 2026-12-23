#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
mkdir -p inputs
cd inputs
exec > >(tee replay.log) 2>&1
base=https://zenodo.org/records/25551320/files
fetch() {
    if [[ ! -f "$1" ]]; then
        curl --retry 3 --retry-delay 8 --max-time 200 -fsSL "$base/$1" -o "$1.partial"
        mv "$1.partial" "$1"
    fi
}
fetch programs.zip
echo '95af648588d2d4bff28b7ff8d450c3daae638ccda169e134f58bb9df195620e1  programs.zip' | sha256sum -c -
unzip -oq programs.zip
fetch SHA256SUMS.txt
echo 'be85a2e26ce2592a697a60b09eae5b75  SHA256SUMS.txt' | md5sum -c -
mkdir -p certificates
for i in {1..8}; do
    file="certificates_$i.tar.xz"
    fetch "$file"
    grep -F " $file" SHA256SUMS.txt | sha256sum -c -
    tar -xJf "$file" --no-same-owner --no-same-permissions
done
# The per-file hashes are inside the separately pinned programs.zip.
sha256sum --strict -c programs/certificates_SHA256SUMS.txt > hashes.log
test "$(grep -c ': OK$' hashes.log)" = 488
test "$(find certificates -type f -name '*.bin' | wc -l)" = 488
sha256sum programs.zip certificates_*.tar.xz programs/certificates_SHA256SUMS.txt
g++ --version
python3 --version
cd programs/ballcheck
g++ -std=c++20 -O2 -ffp-contract=off -o ballcheck ballcheck.cpp
python3 run_ballcheck.py ../../certificates 4 | tee ../../ballcheck.log
grep -q '^leaves in total: 888653,' ../../ballcheck.log
grep -qx 'RESULT: everything was accepted' ../../ballcheck.log
file=../../certificates/c1_AB_000.bin
check() { ./ballcheck tree trig.bin consts.txt "$1" "$2" AB 0 "$3"; }
check 471 1000 "$file"
head -c -1 "$file" > truncated.bin
reject() {
    local code=0
    check "$@" > negative.log || code=$?
    cat negative.log
    test "$code" = 1
    grep -q '^REJECT ' negative.log
}
reject 471 1000 truncated.bin
reject 4712 10000 "$file"
echo 'PASS: full ballcheck replay and two negative controls. No theorem-prover claim.'

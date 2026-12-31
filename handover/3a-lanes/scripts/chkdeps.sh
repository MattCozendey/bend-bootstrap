set -u
run=$(cat .cache/merge/path); cd "$run"; export CHK_TIMEOUT=900
for f in $(grep -rlE "pack\.bend|Spirv/Build/|\.\./impl\.bend as Sb|Build/impl\.bend as (Sb|C)" --include=*.bend src/Targets/Spirv src/Session src/Joining src/Shared/proofs | grep -v "/tests/\|group.bend\|solver_contract" | sort -u); do echo "== $f"; timeout 900 bash tools/bend-synth/chk.sh $f 2>&1 | grep "DONE\|FAIL\|expected\|observed\|TIMEOUT"; done

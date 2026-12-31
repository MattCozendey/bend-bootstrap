set -eu
run=$(cat .cache/merge/path); real=$(readlink -f "$run/bend")
rm "$run/bend"; mkdir -p "$run/bend/bench/runtime"
for f in "$real"/* "$real"/.[a-z]*; do [ "$(basename "$f")" = bench ] || ln -s "$f" "$run/bend/"; done
for f in "$real"/bench/*; do [ "$(basename "$f")" = runtime ] || ln -s "$f" "$run/bend/bench/"; done
cp -rL "$real/bench/runtime/tree-bitonic" "$run/bend/bench/runtime/"
ls -la "$run/bend" | head -8

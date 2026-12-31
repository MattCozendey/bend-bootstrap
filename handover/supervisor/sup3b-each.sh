# sup3b-each.sh NAME...: the book of each proof file alone, compile only
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
for f in "$@"; do
  printf 'import Base\nimport ./Targets/Pair/Model/proofs/%s.bend as R\nimport ./Targets/shared/proofs/reach.bend as Fill\n\ndef main() -> Nat:\n  0n\n' $f > src/zz_$f.bend
  echo "$f: $(UNCHECKED=1 bun tools/compile.ts src/zz_$f.bend .cache/merge/zz_$f.bendtt 2>&1 | tail -3 | cut -c1-400)"; rm src/zz_$f.bend
done

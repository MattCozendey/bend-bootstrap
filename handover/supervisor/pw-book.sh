# writes the book of each file with our own front end, as a small root of its own. usage: pw-book.sh FILE ... (below src/)
# FILL: files that fill the open laws which the file imports
source REPOS/bend-bootstrap/.cache/merge/${SYNC:-pw-sync.sh}
set +e; mkdir -p work
for f in "$@"; do
  { echo 'import Base'; k=0; for g in ${FILL:-Targets/shared/proofs/reach.bend} "$f"; do echo "import ./$g as Z$k"; k=$((k+1)); done; } > src/zz_root.bend
  FRONT=${DIAG:-bin/front.wasm} UNCHECKED=1 timeout 600 bun tools/compile.ts src/zz_root.bend work/pw.bendtt > work/pw.txt 2>&1; r=$?
  echo "$f: exit $r, $(stat -c %s work/pw.bendtt 2>/dev/null || echo no) bytes. $(tail -1 work/pw.txt | cut -c1-300)"; rm -f work/pw.bendtt
done; rm -f src/zz_root.bend

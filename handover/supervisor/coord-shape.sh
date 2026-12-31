source REPOS/bend-bootstrap/.cache/merge/coord-sync.sh
set +e; mkdir -p work/shape; cp REPOS/bend-bootstrap/.cache/merge/coord-scratch/shape/*.bend work/shape/
UNCHECKED=1 timeout 300 bun tools/compile.ts work/shape/main.bend work/shape/own.bendtt 2>&1 | tail -5; cat work/shape/own.bendtt | tail -30 | cut -c1-400
echo ==== bend -o; bun run bend work/shape/main.bend -o work/shape/o.bendtt 2>&1 | tail -8 | cut -c1-600; tail -12 work/shape/o.bendtt | cut -c1-600

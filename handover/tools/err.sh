cd "$(git rev-parse --show-toplevel)"; F=.cache/ask/shk-$1/src/Targets/Spirv/Build/proofs/$1.bend
bash handover/tools/t.sh $1 40 | grep -v "^  refused"
UNCHECKED=1 bun tools/compile.ts .cache/ask/shk-$1/root.bend /tmp/x.bendtt 2>&1 | tail -2 | cut -c1-300 > /tmp/e.txt
L=$(grep -oE "$1.bend:[0-9]+" /tmp/e.txt | cut -d: -f2); [ -n "$L" ] && sed -n "$((L-1)),$((L+1))p" $F | cut -c1-300; true

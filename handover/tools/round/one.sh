f=$2; n=$(echo ${f%.bend} | sed "s,src/,,;s,/,-,g"); S=${WORK:-/tmp/round}; A=$PWD/.cache/lv; mkdir -p $A; bun handover/tools/shake.ts $PWD $A/s-$n $f > $A/$n.sh 2>&1; rm -f $A/$n.bendtt
FRONT=${WORK:-/tmp/round}/frsrc/front_name.wasm UNCHECKED=1 timeout 500 bun tools/compile.ts $A/s-$n/root.bend $A/$n.bendtt > $A/$n.err 2>&1; r=$?
if [ -s $A/$n.bendtt ]; then echo "ok $n"; else echo "BAD $n $r $(grep -m1 -i error $A/$n.err | cut -c1-300)"; fi >> $S/lv.out; rm -rf $A/$n.bendtt $A/s-$n

set -u
run=$(cat .cache/merge/path); mkdir -p $run/.cache/lanes/lit; cp .cache/lanes/lit/*.bend $run/.cache/lanes/lit/; here=$PWD; cd $run
bun tools/bend-synth/preflight.ts .cache/lanes/lit/eq.bend .cache/lanes/lit/lall.bend
for m in 1 1500 all; do t=$SECONDS; UNCHECKED=1 timeout 600 bun tools/compile.ts .cache/lanes/lit/l$m.bend .cache/lanes/lit/l$m.wasm 2>&1 | tail -2; echo "l$m $(stat -c %s .cache/lanes/lit/l$m.wasm) bytes $((SECONDS-t)) s"; cp .cache/lanes/lit/l$m.wasm $here/.cache/lanes/lit/; done
export CHK_TIMEOUT=600; time timeout 700 bash tools/bend-synth/chk.sh .cache/lanes/lit/eq.bend same 2>&1 | tail -6 | cut -c1-300

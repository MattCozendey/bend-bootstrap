set -u
run=$(cat .cache/merge/path); cp .cache/lanes/lit/*.bend $run/.cache/lanes/lit/; here=$PWD; cd $run
bun tools/bend-synth/preflight.ts .cache/lanes/lit/pone.bend .cache/lanes/lit/pgroup.bend .cache/lanes/lit/qone.bend
for m in pone pgroup; do t=$SECONDS; UNCHECKED=1 timeout 600 bun tools/compile.ts .cache/lanes/lit/$m.bend .cache/lanes/lit/$m.wasm 2>&1 | tail -2; echo "$m $(stat -c %s .cache/lanes/lit/$m.wasm) bytes $((SECONDS-t)) s"; cp .cache/lanes/lit/$m.wasm $here/.cache/lanes/lit/; done
export CHK_TIMEOUT=600; timeout 700 bash tools/bend-synth/chk.sh .cache/lanes/lit/qone.bend same 2>&1 | tail -4 | cut -c1-300

set -u
run=$(cat .cache/merge/path); cp .cache/lanes/lit/*.bend $run/.cache/lanes/lit/; here=$PWD; cd $run
for m in l1 l1500 pone pgroup; do UNCHECKED=1 timeout 300 bun tools/compile.ts .cache/lanes/lit/$m.bend .cache/lanes/lit/$m.book 2>&1 | tail -1; echo "$m $(stat -c %s .cache/lanes/lit/$m.book) bytes of book"; done
cp .cache/lanes/lit/l1500.book $here/.cache/lanes/lit/

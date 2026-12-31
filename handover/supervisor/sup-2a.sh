#!/bin/bash
# my clean check of the join of track 2a (96d1735d)
set -uo pipefail
repo=REPOS/bend-bootstrap; run=$(mktemp -d /var/tmp/sup2a.XXXX); trap 'rm -rf "$run"' EXIT
git --git-dir=$repo/.git archive 96d1735d -- src tools bin package.json tsconfig.json bun.lock | tar -x -C $run; ln -s $repo/bend $run/bend; ln -s $repo/node_modules $run/node_modules; cd $run
for f in src/Compiler/Native/calls.bend src/Compiler/Native/proofs/calls.bend src/Targets/shared/reach.bend src/Targets/shared/proofs/reach.bend src/Compiler/Runtime/proofs/gc_pause.bend src/Compiler/Runtime/proofs/gc_lanes.bend; do
  echo "== $f"; bash tools/bend-synth/chk.sh $f 2>&1 | tail -3
done
bash tools/bend-synth/remaining.sh 2>&1 | tail -8

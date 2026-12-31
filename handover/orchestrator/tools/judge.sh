#!/bin/bash
# judge.sh NAME : our solver over the book out/NAME.bendtt that whole.sh wrote. It waits for 7 GB of free memory first
cd ${WT:-REPO}; B=SCRATCH/out/$1; t0=$SECONDS
for i in $(seq 1 180); do [ $(free -m | awk '/^Mem/{print $7}') -gt ${NEED:-11500} ] && break; sleep 5; done
FRESH=1 THREADS=${TH:-2} bun src/Solver/scripts/host.ts bin/solver.wasm $B.bendtt $B.bytes $B.log > $B.said 2>&1; c=$?
grep -E 'NOT FOUND|the solver finds|rror' $B.said | head -60; grep -q 'the solver finds' $B.said || echo "NO VERDICT, exit $c"; echo "solver $((SECONDS-t0)) s"

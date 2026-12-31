#!/bin/bash
# q.sh NAME.. : ask, short names
for f in "$@"; do ( o=$(SCRATCH/ask.sh $f 30 | sed 's/src_2f_Targets_2f_Pair_2f_proofs_2f_link_2f_//g;s/_3a_/:/g;s/_2f_/\//g' | cut -c1-${W:-1200}); echo "== $f
$o" ) & done; wait

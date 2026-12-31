# ju.sh USE.bend [LINES]: judges a use file that stands in handover/facts: copied into proofs/, and away again
P=src/Targets/Pair/proofs; n=zz_$(basename $1 .bend); cp $1 $P/$n.bend; bash handover/tools/ask2.sh Targets/Pair/proofs/$n ${2:-40} | cut -c1-900; rm -f $P/$n.bend

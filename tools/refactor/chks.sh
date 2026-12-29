#!/bin/bash
# check many files at once; prints only what fails. usage: chks.sh OUT FILE...
cd /mnt/c/Users/mathe/source/repos/bend-bootstrap; O=$1; shift; rm -rf $O; mkdir -p $O
for f in "$@"; do (CHK_TIMEOUT=${T:-300} tools/bend-synth/chk.sh $f > $O/$(echo $f | tr / _).log 2>&1) & done; wait
for f in "$@"; do l=$O/$(echo $f | tr / _).log; echo "$(grep -oE 'DONE.*' $l || (echo 'NO RESULT:'; tail -3 $l | cut -c1-300)) $f"; grep -A9 '==== FAIL' $l | cut -c1-${W:-420} | head -${N:-24}; done

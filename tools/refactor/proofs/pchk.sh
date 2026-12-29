#!/bin/bash
# check files at once; print DONE and failures
cd /mnt/c/Users/mathe/source/repos/bend-bootstrap; O=$(mktemp -d)
for f in "$@"; do (CHK_TIMEOUT=${T:-240} tools/bend-synth/chk.sh $f > $O/$(echo $f | tr / _).log 2>&1) & done; wait
for f in "$@"; do l=$O/$(echo $f | tr / _).log; echo "$(grep -oE 'DONE.*' $l | head -1 || true) $f"; grep -q DONE $l || tail -4 $l | cut -c1-400; grep -E '^SLOW' $l; grep -A${A:-9} '==== FAIL' $l | grep -v ^CHECK | cut -c1-${W:-420} | head -${N:-20}; done

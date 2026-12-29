#!/bin/bash
# the check time of one file: the baseline against now, one after the other
B=$HOME/bend-base-44b0df73; R=/mnt/c/Users/mathe/source/repos/bend-bootstrap
[ -e $B/node_modules ] || ln -s $R/node_modules $B/node_modules; [ -e $B/bend/bend2 ] || { rmdir $B/bend 2>/dev/null; ln -s $R/bend $B/bend; }
(cd $B && CHK_TIMEOUT=50 tools/bend-synth/chk.sh $1 2>&1 | grep -E '^DONE' | head -1 | sed "s/^/base /") & (cd $R && CHK_TIMEOUT=50 tools/bend-synth/chk.sh ${2:-$1} 2>&1 | grep -E '^DONE' | head -1 | sed "s/^/now  /") & wait

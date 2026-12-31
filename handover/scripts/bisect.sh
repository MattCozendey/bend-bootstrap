#!/bin/bash
# bisect.sh FILE: the first def after which the file is refused as a program
S=SCRATCH; cd WORKTREE/src/Targets/Pair/proofs/link
mapfile -t ds < <(grep -oE '^(def|type) [A-Za-z0-9_.]+' $1.bend | cut -d' ' -f2)
lo=0; hi=$((${#ds[@]}-1))
while [ $lo -lt $hi ]; do m=$(((lo+hi)/2)); python3 - $1 "${ds[$m]}" <<'P'
import sys,re
t=open(sys.argv[1]+'.bend').read(); i=re.search(r'^(def|type) '+re.escape(sys.argv[2])+r'\b(?=[(< ])',t,re.M).start(); j=t.find('\n\n',i); open('zz_bis.bend','w').write(t[:j]+'\n')
P
if $S/try.sh zz_bis 2>&1 | grep -q "Error"; then hi=$m; else lo=$((m+1)); fi; done
rm -f zz_bis.bend $S/zz_bis*; echo "first bad: ${ds[$lo]}"

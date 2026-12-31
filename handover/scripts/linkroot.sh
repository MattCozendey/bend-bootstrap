#!/bin/bash
# linkroot.sh: all files of proofs/link in one reduced book
cd WORKTREE; python3 - <<'P'
import os,re,glob
P='src/Targets/Pair/proofs/link/'
fs=sorted(f for f in glob.glob(P+'*.bend') if 'zz_root' not in f and 'pair_role' not in f and 'pair_step' not in f and 'told_pair' not in f and 'told_mid' not in f and 'told_stand' not in f); used=set()
for f in fs:
  for m in re.finditer(r'^import \./(\S+)',open(f).read(),re.M): used.add(m.group(1))
tops=[os.path.basename(f) for f in fs if os.path.basename(f) not in used]; print(len(fs),'files',tops)
open(P+'zz_root.bend','w').write('import Base\n'+''.join(f'import ./{t} as Z{i}\n' for i,t in enumerate(tops))+'\ndef root() -> Unit:\n  Unit{}\n')
P
DIR= timeout 580 SCRATCH/ask.sh zz_root 8; rm -f src/Targets/Pair/proofs/link/zz_root.bend

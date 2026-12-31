import re
from l5 import QS
o='''# The side of a role that ended
# =============================
#
# Written by mkdie.py: what each question gets of it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I

def dead(s: L.Side) -> {L.Side.is_dead(L.Side.end(s)) == True{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
'''
pat="    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:\n      {==}\n"
def body(n,s):
    q=QS[n]; k=len(set(re.findall(r'\{(\d)\}',q))); a=['k','j'][:k]
    return re.sub(r'\bs\b(?!\.)',s,q.format(*a).split('=> ',1)[1]),''.join(', -'+x+': U32' for x in a)
for n in ('Ce','Ha','Ky','Aws','Nr','Fs','Qa','Qs','Qc','Nm','Wak','Wu','Wd','Rn'):
    b,p=body(n,'L.Side.end(s)')
    o+=f"\ndef none.{n}(s: L.Side{p}) -> {{{b} == False{{}} : Bool}}:\n  match s:\n{pat}"
for n in ('Tk','Wk'):
    b,p=body(n,'L.Side.end(s)'); b2,_=body(n,'s')
    o+=f"\ndef keep.{n}(s: L.Side{p}) -> {{{b} == {b2} : Bool}}:\n  match s:\n{pat}"
open('WORKTREE/src/Targets/Pair/proofs/link/end_side.bend','w').write(o)

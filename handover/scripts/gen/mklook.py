import re
from l5 import QS
p='WORKTREE/src/Targets/Pair/proofs/link/look.bend'
t=open(p).read().split("\n# Each question\n")[0].rstrip()+"\n\n# Each question\n# -------------\n"
for n,q in QS.items():
    k=len(set(re.findall(r'\{(\d)\}',q))); a=['k','j'][:k]; b=q.format(*a).split('=> ',1)[1]
    f=lambda s:re.sub(r'\bs\b(?!\.)',s,b)
    t+=f"\ndef see.{n}(s: L.Side{''.join(', -'+x+': U32' for x in a)}) -> {{{f('s')} == {f('bare(s)')} : Bool}}:\n  match s:\n    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, _, _}}:\n      {{==}}\n"
t=t.replace("import ../../link.bend as L\n","import ../../role.bend as Ro\nimport ../../link.bend as L\n",1) if 'role.bend' not in t else t
open(p,'w').write(t)

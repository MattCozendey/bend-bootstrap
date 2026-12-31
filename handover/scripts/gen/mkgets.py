# gets.bend again after a change of the clauses: keeps its head, writes the clauses new
from dsl import *
p='WORKTREE/src/Targets/Pair/proofs/link/gets.bend'
s=open(p).read(); m='# The clauses\n# -----------\n'; o=s[:s.index(m)]+m
A="-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32"
for i,(n,_,_) in enumerate(CL):
    c=f"I.is.{n}(l, d, g, x, v, c, k, r)"; pat='Tuple{y, _}'
    for _ in range(i): pat=f"Tuple{{_, {pat}}}"
    o+=f"\ndef {n}.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{{v, c, k, r}})) -> {{{c} == True{{}} : Bool}}:\n  match h:\n    case {pat}:\n      y\n"
    o+=f"\ndef {n}({A}) -> {{{c} == True{{}} : Bool}}:\n  {n}.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))\n"
print('same' if o==s else 'changed'); open(p,'w').write(o)

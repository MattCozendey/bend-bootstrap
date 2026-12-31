# from the root of the repo: python3 handover/scripts/gen/ons.py "Gr.edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)))"
import re
P='./src/Targets/Pair/proofs/link/'
base='''# A full supply stays full, as a property that each step keeps
# ===========================================================
#
# On of grows.bend, from a link v at the start of the step. Written by ons.py out of the files falls_*.bend, with this in the place of falls.bend.

import Base
import ../../role.bend as Ro
import ../../link.bend as L
import ./supply.bend as Su
import ./grows.bend as Gr

def right(-v: L.Link, -l: L.Link, -m: L.Link, a: Gr.On(v, m)) -> Gr.On(v, m):
  a

def down(+v: L.Link, +l: L.Link, +m: L.Link, h: Gr.On(v, l), d: Gr.On(l, m)) -> Gr.On(v, m):
  Gr.then(v, l, m, h, d)

'''
def d(n,args,call,expr): 
  return f"def {n}(+v: L.Link, {args}, h: Gr.On(v, l)) -> Gr.On(v, {expr}):\n  Gr.then(v, l, {expr}, h, Gr.{call})\n\n"
base+=d("set","+l: L.Link, +w: L.Who, +s: L.Side","set(l, w, s)","L.Link.set(l, w, s)")
base+=d("answer","+l: L.Link, +c: U32, +a: L.Answer","answer(l, c, a)","L.Link.answer(l, c, a)")
for n in ("tidy","free","close","over"): base+=d(n,"+l: L.Link, +c: U32",f"{n}(l, c)",f"L.Link.{n}(l, c)")
base+=d("ended","+l: L.Link, +c: U32, +a: L.Answer","ended(l, c, a)","L.Link.ended(l, c, a)")
base+=d("stop_all","+l: L.Link, +cs: L.Us()","stop_all(l, cs)","L.Link.stop_all(l, cs)")
for n in ("close_all","lose_all"): base+=f"def {n}(cs: L.Us(), +v: L.Link, +l: L.Link, h: Gr.On(v, l)) -> Gr.On(v, L.Link.{n}(cs, l)):\n  Gr.then(v, l, L.Link.{n}(cs, l), h, Gr.{n}(cs, l))\n\n"
base=base.replace("def close_all(cs","def close_all(+cs").replace("def lose_all(cs","def lose_all(+cs")
base+='''def away(w: L.Who, root: Maybe<&2, U32>, +l: L.Link, +c: U32) -> Gr.On(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      AWAY
    case L.Who.out{} None{}:
      Gr.self(l)
    case L.Who.one{} _:
      Gr.self(l)
    case L.Who.two{} _:
      Gr.self(l)

def bury(x: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> Gr.On(l, L.Link.bury(x, l, n)):
  match x l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      Su.since.self(names)
    case None{} L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      Su.since.self(names)

'''
O='L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}'
for n,a,c in (("gone_too","l: L.Link, -ns: L.Us()","gone_too(l, ns)"),("ask_said","l: L.Link","ask_said(l)")):
  base+=f"def {n}({a}) -> Gr.On(l, L.Link.{c}):\n  match l:\n    case {O}:\n      Su.since.self(names)\n\n"
base+='''def Loose.link(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}:
      l

def next_loose(l: L.Link) -> Gr.On(l, Loose.link(L.Link.next_loose(l))):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, Nil{}, _}:
      Su.since.self(names)
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      Su.since.self(names)
'''
AWAY="AWAYX"
def conv(s):
  s=s.replace("Ma.Calls()","L.Link").replace("F.Falls(","Gr.On(")
  s=s.replace("Le0.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, L.Call.with_runs(x, L.Runs.at{w}), Le0.runs.less(x, L.Runs.at{w}, Le0.new.less(x, w, e)))","Gr.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w}))")
  s=s.replace("Le0.away(","F.away(").replace(", L.Who.one{}))\n","))\n") if False else s.replace("Le0.away(","F.away(")
  s=s.replace("Ln.gone_too.same(l, L.Say.body(s), L.Who.one{})","F.gone_too(l, L.Say.body(s))").replace("Ln.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, L.Who.one{})","F.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)")
  s=s.replace("Ln.said.same(l, L.Who.one{})","F.ask_said(l)").replace("Ln.shapes.same(l, t, L.Who.one{})","Gr.with_shapes(l, t)").replace("Ls.next_loose(l, L.Who.one{})","F.next_loose(l)").replace("Ls.Loose.link","F.Loose.link")
  s=s.replace("F.by(","F.down(")
  s=s.replace("{L.Runs.is_new(L.Call.runs(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none())), w) == True{} : Bool}","{L.Runs.is_new(L.Call.runs(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none())), w) == True{} : Bool}").replace("%Equal.sym(L.Link, L.Link.calls(viewed","%Equal.sym(L.Dict(L.Call), L.Link.calls(viewed")
  s=re.sub(r"import \./(marks|lessens|looks_new|looks_step|sizes|turns)\.bend as \w+\n","",s)
  return s.replace("import ./falls.bend as F","import ./grows.bend as Gr\nimport ./ons.bend as F").replace("import ./falls_row.bend as R","import ./ons_row.bend as R")
r=conv(open(P+'falls_row.bend').read()); t=conv(open(P+'falls_step.bend').read())
t=t[:t.index("# The number\n")].rstrip()+"\n"
r=r[r.index("import Base"):]; t=t[t.index("import Base"):]
r="# A full supply stays full while a row is made, and in the message\n# ===============================================================\n\n"+r
t="# A full supply stays full in the other steps\n# ===========================================\n\n"+t
open('/dev/null','w').write(base)
import sys
open(P+'ons.bend','w').write(base.replace("AWAY\n",sys.argv[1]+"\n").rstrip()+"\n")
open(P+'ons_row.bend','w').write(r); open(P+'ons_step.bend','w').write(t)

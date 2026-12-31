# mkrows.py: writes rows.bend: what stays while the row of a side is made
from talkhead import *
FS=[('r','Ro.Run'),('main','Bool'),('t','Ro.Talk'),('l0','L.Link'),('w','L.Who'),('d','I.Items()'),('g','I.Ranks()'),('h','I.Ranks()'),('a','I.Ranks()'),('ns','Bo.Names'),('names','L.Supply'),('b','L.Dict(T.Bytes())')]
def one(f):
    n=f[0]
    return f"def Fix.{n}(f: Fix) -> {f[1]}:\n  match f:\n    case Fix{{{', '.join('x' if g[0]==n else '_' for g in FS)}}}:\n      x\n"
CS=['view','keys','wait','awaits','drops','user','runs','is_dead']
def side(**k): return 'Tc.CalmSide{'+', '.join(k.get(c,c) for c in CS)+'}'
SP='L.Side{'+', '.join(['_']*14)+'}'
NO='nothing()'
def aside(w):
    s=dict(one='less(one)',two='less(two)',out='less(out)'); s[w]=NO
    return f"    case Tc.Calm{{main, cap, slots, _, {', '.join('_' if x==w else x for x in ('one','two','out'))}, places, ask, asked, _}} L.Who.{w}{{}}:\n      Tc.Calm{{main, cap, slots, Tr.Tree.none{{}}, {s['one']}, {s['two']}, {s['out']}, places, ask, asked, Nil{{}}}}\n"
CSL='Tc.CalmSide'
MS='Maybe<&2, L.Shape>'
t=f'''# What stays while the row of a side is made
# ==========================================
#
# Written by mkrows.py. A row is made command by command. After each one the link is fine, the other sides see nothing of it, and the blocks mean the same.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/path.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./traces.bend as Tc
import ./rest.bend as Re
import ./stops.bend as St
import ./ends.bend as En
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./talks.bend as Ta
import ./talk_steps.bend as Ts

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# what a row does not change. r: the run, main: whether w is main, t: the talk of w before the row, l0: the link before it, w: the side, d: the item of each node,
# g: the order of the calls, h: the size of each body, a: the order of the nodes, ns: the names of the program, names, b: the heap
type Fix is Data:
  Fix{{{', '.join(f'{n}: {t_}' for n,t_ in FS)}}}

{chr(10).join(map(one,FS))}
def turn(over: Bool, w: L.Who) -> Maybe<&2, L.Who>:
  match over:
    case True{{}}:
      Some{{w}}
    case False{{}}:
      None{{}}

# over: whether the row ends the wait of w. row: what is still to be looked at
def mid(+f: Fix, over: Bool, row: I.Row) -> St.Mid:
  St.Mid{{Fix.d(f), Fix.g(f), Re.Held{{Fix.h(f), Nil{{}}}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, turn(over, Fix.w(f)), I.Due{{None{{}}, Some{{row}}}}}}

def mean(+f: Fix) -> Bl.Mean:
  Bl.Mean{{Fix.d(f), Fix.b(f), Fix.a(f), Fix.ns(f)}}

# What the other sides keep
# -------------------------

def nothing() -> {CSL}:
  Tc.CalmSide{{L.View{{Tr.Tree.none{{}}, Tr.Tree.none{{}}, L.Supply.new()}}, Tr.Tree.none{{}}, L.Wait.none{{}}, Tr.Tree.none{{}}, Nil{{}}, None{{}}, False{{}}, False{{}}}}

def less(s: {CSL}) -> {CSL}:
  match s:
    case Tc.CalmSide{{view, keys, wait, awaits, _, user, runs, is_dead}}:
      {side(drops='Nil{}')}

def aside(c: Tc.Calm, w: L.Who) -> Tc.Calm:
  match c w:
{''.join(map(aside,WS:=('one','two','out')))}
# a call that is open was open
def Older(-l: L.Link, -m: L.Link) -> Data:
  Ev.Every(k => Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)))

def Quiet(-l: L.Link, -m: L.Link, -w: L.Who) -> Data:
  K.P2({{aside(Tc.calm(m), w) == aside(Tc.calm(l), w) : Tc.Calm}}, Older(l, m))

# w lives, and does not run now
def Awake(-l: L.Link, -w: L.Who) -> Data:
  {{L.Side.is_idle(L.Link.side(l, w)) == True{{}} : Bool}}

# the link in the middle of the row
def Keeps(+f: Fix, +l: L.Link, +over: Bool, +row: I.Row) -> Data:
  K.P2(St.Fine(l, mid(f, over, row), Nil{{}}, 0n, 0n), K.P2(Ta.Others(Fix.d(f), Fix.l0(f), l, Fix.w(f)), K.P2(Bl.Blocks(l, mean(f)), K.P2(Quiet(Fix.l0(f), l, Fix.w(f)), Awake(l, Fix.w(f))))))

# Older
# -----

type Trio is Data:
  Trio{{l: L.Link, m: L.Link, n: L.Link, cut: L.Us()}}

def older.know(q: Trio) -> Data:
  match q:
    case Trio{{l, m, n, _}}:
      K.P2(Older(l, m), Older(m, n))

def older.goal(q: Trio, k: U32) -> Data:
  match q:
    case Trio{{l, _, n, _}}:
      Tc.Few(Tc.Opn, Tc.opn(n, k), Tc.opn(l, k))

def older.each(+q: Trio, +h: older.know(q), +k: U32) -> older.goal(q, k):
  match q h:
    case Trio{{+l, +m, +n, _}} Tuple{{+a, +b}}:
      Tc.few.then(Tc.Opn, Tc.opn(n, k), Tc.opn(m, k), Tc.opn(l, k), Ev.out(j => Tc.Few(Tc.Opn, Tc.opn(n, j), Tc.opn(m, j)), b, k), Ev.out(j => Tc.Few(Tc.Opn, Tc.opn(m, j), Tc.opn(l, j)), a, k))

def older.then(+l: L.Link, +m: L.Link, +n: L.Link, +a: Older(l, m), +b: Older(m, n)) -> Older(l, n):
  Ev.in(~Trio, ~older.know, ~older.goal, ~older.each, Trio{{l, m, n, Nil{{}}}}, Tuple{{a, b}})

def few.pick(b: Bool, a: Maybe<&2, Tc.Opn>) -> Tc.Few(Tc.Opn, Tb.pick(Tc.Opn, b, None{{}}, a), a):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Tc.few.same(Tc.Opn, a)

def cut.know(q: Trio) -> Data:
  match q:
    case Trio{{l, m, _, cut}}:
      Ev.Every(k => {{Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{{}}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}})

def cut.goal(q: Trio, k: U32) -> Data:
  match q:
    case Trio{{l, m, _, _}}:
      Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k))

def cut.each(+q: Trio, +h: cut.know(q), +k: U32) -> cut.goal(q, k):
  match q:
    case Trio{{+l, +m, _, +cut}}:
      %Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has(cut, k), None{{}}, Tc.opn(l, k)), Ev.out(j => {{Tc.opn(m, j) == Tb.pick(Tc.Opn, I.has(cut, j), None{{}}, Tc.opn(l, j)) : Maybe<&2, Tc.Opn>}}, h, k)) : Tc.Few(Tc.Opn, _, Tc.opn(l, k))
      few.pick(I.has(cut, k), Tc.opn(l, k))

def older.cut(+l: L.Link, +m: L.Link, +cut: L.Us(), +h: Ev.Every(k => {{Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{{}}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}})) -> Older(l, m):
  Ev.in(~Trio, ~cut.know, ~cut.goal, ~cut.each, Trio{{l, m, m, cut}}, h)

type Turned is Data:
  Turned{{b: Bool, l: L.Link, m: L.Link, cut: L.Us(), done: L.Us()}}

def opn.know(q: Turned) -> Data:
  match q:
    case Turned{{+b, l, m, cut, done}}:
      Ev.Every(k => Tc.Turn.on(b, l, m, cut, done, k))

def opn.goal(q: Turned, k: U32) -> Data:
  match q:
    case Turned{{_, l, m, cut, _}}:
      {{Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{{}}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}}

def opn.of(-b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.on(b, l, m, cut, done, k)) -> {{Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{{}}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}}:
  match h:
    case Tuple{{e, _}}:
      e

def opn.each(+q: Turned, +h: opn.know(q), +k: U32) -> opn.goal(q, k):
  match q:
    case Turned{{+b, +l, +m, +cut, +done}}:
      opn.of(b, l, m, cut, done, k, Ev.out(j => Tc.Turn.on(b, l, m, cut, done, j), h, k))

def older.turn(+b: Bool, +l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), t: Tc.Turns(b, l, m, cut, done)) -> Older(l, m):
  match t:
    case Tuple{{_, +e}}:
      older.cut(l, m, cut, Ev.in(~Turned, ~opn.know, ~opn.goal, ~opn.each, Turned{{b, l, m, cut, done}}, e))

def calls.know(q: Trio) -> Data:
  match q:
    case Trio{{l, m, _, _}}:
      {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}

def calls.each(+q: Trio, +h: calls.know(q), +k: U32) -> cut.goal(q, k):
  match q:
    case Trio{{+l, +m, _, _}}:
      Tc.few.eq(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k), Tc.ask.to(Tc.Opn, l, m, k, Tc.Call.opn, h))

def older.calls(+l: L.Link, +m: L.Link, +e: {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}) -> Older(l, m):
  Ev.in(~Trio, ~calls.know, ~cut.goal, ~calls.each, Trio{{l, m, m, Nil{{}}}}, e)

# Quiet
# -----

def quiet.then(+l: L.Link, +m: L.Link, +n: L.Link, -w: L.Who, a: Quiet(l, m, w), b: Quiet(m, n, w)) -> Quiet(l, n, w):
  match a b:
    case Tuple{{e, +o}} Tuple{{f, +p}}:
      Tuple{{Equal.trans(Tc.Calm, aside(Tc.calm(n), w), aside(Tc.calm(m), w), aside(Tc.calm(l), w), f, e), older.then(l, m, n, o, p)}}

def turn.calm(-b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Tc.Turns(b, l, m, cut, done)) -> {{Tc.calm(m) == Tc.calm(l) : Tc.Calm}}:
  match t:
    case Tuple{{e, _}}:
      e

def quiet.turn(+b: Bool, +l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), +w: L.Who, +t: Tc.Turns(b, l, m, cut, done)) -> Quiet(l, m, w):
  Tuple{{Equal.cong(Tc.Calm, Tc.Calm, z => aside(z, w), Tc.calm(m), Tc.calm(l), turn.calm(b, l, m, cut, done, t)), older.turn(b, l, m, cut, done, t)}}

def set.aside(l: L.Link, w: L.Who, -s: L.Side) -> {{aside(Tc.calm(L.Link.set(l, w, s)), w) == aside(Tc.calm(l), w) : Tc.Calm}}:
  match l w:
''' + ''.join(f"    case L.Link{{{', '.join(['_']*14)}}} L.Who.{w}{{}}:\n      {{==}}\n" for w in WS) + f'''
# only the side w changes
def quiet.set(+l: L.Link, +w: L.Who, +s: L.Side) -> Quiet(l, L.Link.set(l, w, s), w):
  Tuple{{set.aside(l, w, s), older.calls(l, L.Link.set(l, w, s), At.set.calls(l, w, s))}}

# Blocks
# ------

def bones.at(w: Pt.Path, t: L.Dict(L.Shape)) -> {{Tc.bone(Unit{{}}, Tp.at({MS}, w, t, None{{}})) == Tp.at({MS}, w, Tc.bones(t), None{{}}) : {MS}}}:
  match w t:
    case Pt.Path.here{{}} Tr.Tree.none{{}}:
      {{==}}
    case Pt.Path.lo{{_}} Tr.Tree.none{{}}:
      {{==}}
    case Pt.Path.hi{{_}} Tr.Tree.none{{}}:
      {{==}}
    case Pt.Path.here{{}} Tr.Tree.node{{_, _, _}}:
      {{==}}
    case Pt.Path.lo{{r}} Tr.Tree.node{{_, lo, _}}:
      bones.at(r, lo)
    case Pt.Path.hi{{r}} Tr.Tree.node{{_, _, hi}}:
      bones.at(r, hi)

def bones.get(+t: L.Dict(L.Shape), +k: U32) -> {{Tc.bone(Unit{{}}, Tr.Tree.get(~L.Shape, t, k)) == Tr.Tree.get(~L.Shape, Tc.bones(t), k) : {MS}}}:
  +w = Tp.way(Nu.n33(), k)
  %Equal.sym({MS}, Tr.Tree.at(~{MS}, ~None{{}}, Tc.bones(t), k), Tp.at({MS}, w, Tc.bones(t), None{{}}), Tp.at.of(~{MS}, ~None{{}}, Tc.bones(t), k)) : {{Tc.bone(Unit{{}}, Tr.Tree.get(~L.Shape, t, k)) == _ : {MS}}}
  %Equal.sym({MS}, Tr.Tree.at(~{MS}, ~None{{}}, t, k), Tp.at({MS}, w, t, None{{}}), Tp.at.of(~{MS}, ~None{{}}, t, k)) : {{Tc.bone(Unit{{}}, _) == Tp.at({MS}, w, Tc.bones(t), None{{}}) : {MS}}}
  bones.at(w, t)

def same.know(q: Trio) -> Data:
  match q:
    case Trio{{l, m, _, _}}:
      {{Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}}

def same.goal(q: Trio, n: U32) -> Data:
  match q:
    case Trio{{l, m, _, _}}:
      Tc.Few(L.Shape, Tc.bone(Unit{{}}, I.shape(m, n)), Tc.bone(Unit{{}}, I.shape(l, n)))

def same.each(+q: Trio, +h: same.know(q), +n: U32) -> same.goal(q, n):
  match q:
    case Trio{{+l, +m, _, _}}:
      Tc.few.eq(L.Shape, Tc.bone(Unit{{}}, I.shape(m, n)), Tc.bone(Unit{{}}, I.shape(l, n)), (%Equal.sym({MS}, Tc.bone(Unit{{}}, I.shape(m, n)), Tr.Tree.get(~L.Shape, Tc.bones(L.Link.shapes(m)), n), bones.get(L.Link.shapes(m), n)) : {{_ == Tc.bone(Unit{{}}, I.shape(l, n)) : {MS}}};
        %Equal.sym({MS}, Tc.bone(Unit{{}}, I.shape(l, n)), Tr.Tree.get(~L.Shape, Tc.bones(L.Link.shapes(l)), n), bones.get(L.Link.shapes(l), n)) : {{Tr.Tree.get(~L.Shape, Tc.bones(L.Link.shapes(m)), n) == _ : {MS}}};
        Equal.cong(L.Dict(L.Shape), {MS}, z => Tr.Tree.get(~L.Shape, z, n), Tc.bones(L.Link.shapes(m)), Tc.bones(L.Link.shapes(l)), h)))

def fewer.bones(+l: L.Link, +m: L.Link, +e: {{Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}}) -> Rn.Fewer(l, m):
  Ev.in(~Trio, ~same.know, ~same.goal, ~same.each, Trio{{l, m, m, Nil{{}}}}, e)

def fewer.calm(+l: L.Link, +m: L.Link, e: {{Tc.calm(m) == Tc.calm(l) : Tc.Calm}}) -> Rn.Fewer(l, m):
  fewer.bones(l, m, (%Tc.calm.shapes(m) : {{_ == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}}; %Tc.calm.shapes(l) : {{Tc.Calm.shapes(Tc.calm(m)) == _ : L.Dict(L.Shape)}}; Equal.cong(Tc.Calm, L.Dict(L.Shape), z => Tc.Calm.shapes(z), Tc.calm(m), Tc.calm(l), e)))

# w stays awake
# -------------

def Calm.idle(s: {CSL}) -> Bool:
  match s:
    case Tc.CalmSide{{_, _, _, _, _, _, False{{}}, False{{}}}}:
      True{{}}
    case _:
      False{{}}

def idle.is(s: L.Side) -> {{Calm.idle(Tc.calm.side(s)) == L.Side.is_idle(s) : Bool}}:
  match s:
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, False{{}}, False{{}}}}:
      {{==}}
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, False{{}}, True{{}}}}:
      {{==}}
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, True{{}}, _}}:
      {{==}}

def awake.side(+l: L.Link, +m: L.Link, +w: L.Who, e: {{Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : {CSL}}}, h: Awake(l, w)) -> Awake(m, w):
  %idle.is(L.Link.side(m, w)) : So(_)
  %Equal.sym({CSL}, Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(l, w)), e) : So(Calm.idle(_))
  %Equal.sym(Bool, Calm.idle(Tc.calm.side(L.Link.side(l, w))), L.Side.is_idle(L.Link.side(l, w)), idle.is(L.Link.side(l, w))) : So(_)
  h

def lives.is(s: L.Side, h: So(L.Side.is_idle(s))) -> K.P2(So(Bool.not(L.Side.is_dead(s))), So(Bool.not(L.Side.runs(s)))):
  match s h:
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, False{{}}, False{{}}}} _:
      Tuple{{{{==}}, {{==}}}}
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, False{{}}, True{{}}}} e:
      K.ff(K.P2(So(False{{}}), So(True{{}})), e)
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, True{{}}, +x}} e:
      K.ff(K.P2(So(Bool.not(x)), So(False{{}})), e)

# After a step
# ------------

def keeps.of(+f: Fix, +l: L.Link, +m: L.Link, +over: Bool, +row: I.Row, +o2: Bool, +row2: I.Row, k: Keeps(f, l, over, row), fm: St.Fine(m, mid(f, o2, row2), Nil{{}}, 0n, 0n), o: Ta.Others(Fix.d(f), l, m, Fix.w(f)), +b: Rn.Fewer(l, m), q: Quiet(l, m, Fix.w(f)), aw: Awake(m, Fix.w(f))) -> Keeps(f, m, o2, row2):
  match k:
    case Tuple{{_, Tuple{{o0, Tuple{{+b0, Tuple{{q0, _}}}}}}}}:
      Tuple{{fm, Tuple{{Ts.others.then(Fix.d(f), Fix.l0(f), l, m, Fix.w(f), o0, o), Tuple{{Bl.fewer(l, m, mean(f), b, b0), Tuple{{quiet.then(Fix.l0(f), l, m, Fix.w(f), q0, q), aw}}}}}}}}

def keeps.fine(+f: Fix, +l: L.Link, +over: Bool, +row: I.Row, k: Keeps(f, l, over, row)) -> St.Fine(l, mid(f, over, row), Nil{{}}, 0n, 0n):
  match k:
    case Tuple{{fm, _}}:
      fm

def keeps.blocks(+f: Fix, +l: L.Link, +over: Bool, +row: I.Row, k: Keeps(f, l, over, row)) -> Bl.Blocks(l, mean(f)):
  match k:
    case Tuple{{_, Tuple{{_, Tuple{{b, _}}}}}}:
      b

def keeps.awake(+f: Fix, +l: L.Link, +over: Bool, +row: I.Row, k: Keeps(f, l, over, row)) -> Awake(l, Fix.w(f)):
  match k:
    case Tuple{{_, Tuple{{_, Tuple{{_, Tuple{{_, a}}}}}}}}:
      a

# LAW: after a step that only ends calls
def keeps.turn(+f: Fix, +l: L.Link, +m: L.Link, +over: Bool, +row: I.Row, +o2: Bool, +row2: I.Row, +cut: L.Us(), +done: L.Us(), +k: Keeps(f, l, over, row), fm: St.Fine(m, mid(f, o2, row2), Nil{{}}, 0n, 0n), +t: Tc.Turn(l, m, cut, done), o: Ta.Others(Fix.d(f), l, m, Fix.w(f))) -> Keeps(f, m, o2, row2):
  keeps.of(f, l, m, over, row, o2, row2, k, fm, o, fewer.calm(l, m, turn.calm(False{{}}, l, m, cut, done, t)), quiet.turn(False{{}}, l, m, cut, done, Fix.w(f), t),
    awake.side(l, m, Fix.w(f), En.side.turn(l, m, cut, done, Fix.w(f), t), keeps.awake(f, l, over, row, k)))

# LAW: the same link, with another row
def keeps.row(+f: Fix, +l: L.Link, +over: Bool, +row: I.Row, +o2: Bool, +row2: I.Row, k: Keeps(f, l, over, row), fm: St.Spots(l, mid(f, o2, row2), Nil{{}})) -> Keeps(f, l, o2, row2):
  match k:
    case Tuple{{Tuple{{_, r}}, rest}}:
      Tuple{{Tuple{{fm, r}}, rest}}
'''
t=t.replace("import ./traces.bend as Tc","import ./tables.bend as Tb\nimport ./traces.bend as Tc")
open(B0+'rows.bend','w').write(t)

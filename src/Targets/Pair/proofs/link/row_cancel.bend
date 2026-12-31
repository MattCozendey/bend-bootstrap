# A role hears that nobody needs a call
# =====================================
#
# Written by mkcancel.py. The role gives the call up, and with it all that it offered for it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./rows.bend as R
import ./line.bend as Ln
import ./direct.bend as Dc

import ../../../../Shared/proofs/numop.bend as Q
import ./keys.bend as Ks
import ./hears.bend as He
import ./tables.bend as Tb
import ./over.bend as Ov
import ./ended.bend as En
import ./sees.bend as Se
import ./needs.bend as Nd
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./talk_over.bend as To
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the call c is not to be given up by w
def Kept(-l: L.Link, -c: U32, -w: L.Who) -> Data:
  {Bool.not(I.c.stop(l, c, w)) == True{} : Bool}

def Next(+x: L.Line, +z: L.Line, -c: U32, +w: L.Who) -> Data:
  K.P2(Kept(L.Line.link(z), c, w), Ra.Grows(x, z, w))

# It needs no answer
# ------------------

def nothing(m: Maybe<&2, U32>) -> {I.there(U32, m, (+r) => I.has(Nil{}, r)) == False{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def freed.no(+l: L.Link, +c: U32, +x: L.Call, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, -y: I.X, -e: Unit) -> {I.of(l, c, z => I.there(U32, L.Call.root(z), (+r) => I.has(Nil{}, r))) == False{} : Bool}:
  Equal.trans(Bool, I.of(l, c, z => I.there(U32, L.Call.root(z), (+r) => I.has(Nil{}, r))), I.there(U32, L.Call.root(x), (+r) => I.has(Nil{}, r)), False{}, At.of.at(l, c, x, z => I.there(U32, L.Call.root(z), (+r) => I.has(Nil{}, r)), hx), nothing(L.Call.root(x)))

def not.both(a: Bool, -b: Bool, -c: Bool, h: So(Tt.so(a, b || (False{} || c))), hb: {b == False{} : Bool}, hc: {c == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, (%hb : So(_ || (False{} || False{})); %hc : So(b || (False{} || _)); h))

def quiet(+f: R.Fix, +l: L.Link, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +old: St.Spots(l, R.mid(f, True{}, row), Nil{})) -> Nd.No(l, c):
  Nd.wants.is(I.call(l, c), not.both(I.c.open(l, c) && I.c.silent(l, c), I.c.goes(l, c), I.x.freed(l, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, c), Ge.goes(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, 0, 0),
    Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}, y => I.Runs.goes(L.Call.runs(y)), False{}, hx, {==}), freed.no(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}, hx, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, Unit{})))

def or.mid(a: Bool, b: Bool, -c: Bool, h: So(b)) -> So(a || (b || c)):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      K.ff(So(c), h)

# What it offered for the call
# ----------------------------

type Pt is Data:
  Pt{f: R.Fix, l: L.Link, row: I.Row, c: U32, x: L.Call}

def part.know(q: Pt) -> Data:
  match q:
    case Pt{+f, +l, +row, +c, +x}:
      K.P2(St.Spots(l, R.mid(f, True{}, row), Nil{}), K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, Ks.Fit(Unit, L.Call.parts(x))))

def part.goal(q: Pt, +k: U32) -> Data:
  match q:
    case Pt{_, +l, _, +c, +x}:
      {I.has(List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, L.Call.parts(x))), Nil{}), k) == Se.is_part(Tc.opn(l, k), c) : Bool}

def both.eq(a: Bool, b: Bool, h: So(Tt.so(a, b)), g: So(Tt.so(b, a))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, g)

def part.see(m: Maybe<&2, L.Call>, -c: U32) -> {Se.is_part(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), c) == I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => I.is_at(L.Call.under(x), c)) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}

def or.no(a: Bool) -> {a || False{} == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def part.each(+q: Pt, +h: part.know(q), +k: U32) -> part.goal(q, k):
  match q h:
    case Pt{+f, +l, +row, +c, +x} Tuple{+old, Tuple{+hx, +hf}}:
      +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
      +e1 = {Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.has(Fr.undone(ks), k) || False{}, I.has(ks, k), At.in.append(Fr.undone(ks), Nil{}, k), Equal.trans(Bool, I.has(Fr.undone(ks), k) || False{}, I.has(Fr.undone(ks), k), I.has(ks, k), or.no(I.has(Fr.undone(ks), k)), Fr.undone.has(ks, k))) : {I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k) == I.has(ks, k) : Bool}}
      +e2 = {Equal.trans(Bool, I.has(ks, k), L.Dict.has(~Unit, L.Call.parts(x), k), I.c.part(l, c, k), Ks.keys(~Unit, L.Call.parts(x), k, hf), Equal.sym(Bool, I.c.part(l, c, k), L.Dict.has(~Unit, L.Call.parts(x), k), At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx))) : {I.has(ks, k) == I.c.part(l, c, k) : Bool}}
      Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.c.part(l, c, k), Se.is_part(Tc.opn(l, k), c), Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.has(ks, k), I.c.part(l, c, k), e1, e2),
        Equal.trans(Bool, I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Se.is_part(Tc.opn(l, k), c), both.eq(I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Ge.parts(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, old, L.Who.one{}, c, k, 0), Dc.direct.lists(l, R.Fix.d(f), R.Fix.g(f), k, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}, old, L.Who.one{}, 0, c, 0)),
          Equal.sym(Bool, Se.is_part(Tc.opn(l, k), c), I.c.open(l, k) && I.c.under(l, k, c), part.see(I.call(l, k), c))))

# Whether the wait stays over
# ---------------------------

def stopped.wait(u: Ro.Talk, -c: U32) -> {W.wait(Sa.stopped(u, c)) == W.wait(u) : Ro.Wait}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def stopped.open(u: Ro.Talk, -c: U32) -> {W.open(Sa.stopped(u, c)) == Ro.Opens.without(W.open(u), c) : Ro.Table(Ro.Open)}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

type Pn is Data:
  Pn{f: R.Fix, l: L.Link, m: L.Link, row: I.Row, c: U32, node: U32, root: Maybe<&2, U32>, cut: L.Us()}

def talk.know(q: Pn) -> Data:
  match q:
    case Pn{+f, +l, +m, +row, +c, +node, +root, +cut}:
      K.P2(St.Spots(l, R.mid(f, True{}, row), Nil{}), K.P2(St.Spots(m, R.mid(f, True{}, row), Nil{}), K.P2(Se.Parts(l, cut, c), K.P2({Tc.has(l, c) == Some{Tc.Has{node, R.Fix.w(f), root}} : Maybe<&2, Tc.Has>}, Tc.Turn(l, m, cut, [c])))))

def talk.goal(q: Pn, +k: U32) -> Data:
  match q:
    case Pn{+f, +l, +m, _, +c, _, _, _}:
      {Ta.role4(R.Fix.d(f), m, R.Fix.w(f), k) == Rt.stopped4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), c, U32.is_eq(c, k)) : Ta.Four}

def talk.each(+q: Pn, +h: talk.know(q), +k: U32) -> talk.goal(q, k):
  match q h:
    case Pn{+f, +l, +m, +row, +c, +node, +root, +cut} Tuple{+hl, Tuple{+hm, Tuple{+hp, Tuple{+hc, +t}}}}:
      %or.no(U32.is_eq(c, k)) : {Ta.role4(R.Fix.d(f), m, R.Fix.w(f), k) == Rt.stopped4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), c, _) : Ta.Four}
      To.own.over(False{}, R.Fix.d(f), l, m, R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, cut, c, node, R.Fix.w(f), root, k, hl, hm, hp, t)

# LAW: after the call c is over
def gone(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +rev: List<&2, L.Put>, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +k: R.Keeps(f, l, True{}, row), +ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u), +hr: So(Ro.Wait.is_over(W.wait(u), W.open(u)))) -> K.P2(Ln.Facts(f, L.Link.tidy(L.Link.over(l, c), c), True{}, Con{L.Put.stop{c}, rev}, row, Sa.stopped(u, c)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])):
  +m = {L.Link.tidy(L.Link.over(l, c), c) : L.Link}
  +fl = {R.keeps.fine(f, l, True{}, row, k) : St.Fine(l, R.mid(f, True{}, row), Nil{}, 0n, 0n)}
  +old = {Fr.fine.spots(l, R.mid(f, True{}, row), Nil{}, 0n, 0n, fl) : St.Spots(l, R.mid(f, True{}, row), Nil{})}
  +n = {Nd.over(l, c, c, quiet(f, l, row, c, node, w1, j, under, root, is_open, ans, parts, away, hx, old)) : Nd.No(L.Link.over(l, c), c)}
  +g = {(%Nd.answer(L.Link.over(l, c), c, n) : Fr.Then(l, L.Link.tidy(_, c), R.mid(f, True{}, row), Nil{}, 0n, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c]);
    En.ended.stop(l, R.mid(f, True{}, row), c, Nil{}, node, w1, j, under, root, is_open, R.Fix.w(f), ans, parts, away, L.Answer.local{}, 0n, hx, or.mid(I.s.runs(l, R.Fix.w(f)), I.x.over(I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, R.Fix.w(f)), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, R.Fix.w(f)))))), Rh.over.is(R.Fix.w(f), Nil{}, I.Due{None{}, Some{row}})), Unit{}, fl)) : Fr.Then(l, m, R.mid(f, True{}, row), Nil{}, 0n, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])}
  +fm = {Fr.then.fine(l, m, R.mid(f, True{}, row), Nil{}, 0n, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], g) : St.Fine(m, R.mid(f, True{}, row), Nil{}, 0n, 0n)}
  +t = {Fr.then.turn(l, m, R.mid(f, True{}, row), Nil{}, 0n, 0n, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], g) : Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])}
  +hm = {Fr.fine.spots(m, R.mid(f, True{}, row), Nil{}, 0n, 0n, fm) : St.Spots(m, R.mid(f, True{}, row), Nil{})}
  +hc = {Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}, Tc.Call.has, hx) : {Tc.has(l, c) == Some{Tc.Has{node, R.Fix.w(f), root}} : Maybe<&2, Tc.Has>}}
  +hp = {Ev.in(~Pt, ~part.know, ~part.goal, ~part.each, Pt{f, l, row, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}}, Tuple{old, Tuple{hx, Ov.fit.parts(parts, away, Rs.fits.of(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}, hx, Fr.fine.rest(l, R.mid(f, True{}, row), Nil{}, 0n, 0n, fl)))}}) : Se.Parts(l, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c)}
  Tuple{Tuple{R.keeps.turn(f, l, m, True{}, row, True{}, row, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], k, fm, t, To.others.over(False{}, R.Fix.d(f), l, m, R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(f)}, I.Due{None{}, Some{row}}}, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, node, R.Fix.w(f), root, Tuple{old, Tuple{hm, Tuple{hp, Tuple{hc, t}}}})),
    Tuple{Rt.stopped(R.Fix.d(f), l, m, R.Fix.w(f), u, c, ht, Ev.in(~Pn, ~talk.know, ~talk.goal, ~talk.each, Pn{f, l, m, row, c, node, root, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})}, Tuple{old, Tuple{hm, Tuple{hp, Tuple{hc, t}}}})),
      (%Equal.sym(Ro.Wait, W.wait(Sa.stopped(u, c)), W.wait(u), stopped.wait(u, c)) : So(Ro.Wait.is_over(_, W.open(Sa.stopped(u, c))));
        %Equal.sym(Ro.Table(Ro.Open), W.open(Sa.stopped(u, c)), Ro.Opens.without(W.open(u), c), stopped.open(u, c)) : So(Ro.Wait.is_over(W.wait(u), _));
        Wt.over.fewer(W.wait(u), W.open(u), Ro.Opens.without(W.open(u), c), Wt.fewer.without(W.open(u), c, Rh.once.open(u, Rh.talks.once(l, R.Fix.d(f), R.Fix.w(f), u, ht))), hr))}}, t}

# Only a helper runs calls
# ------------------------

# whether w is main
def Mains(+f: R.Fix) -> Data:
  {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) && L.Who.is_same(R.Fix.w(f), L.Who.one{}) : Bool}

def Calm.main(c: Tc.Calm) -> Bool:
  match c:
    case Tc.Calm{main, _, _, _, _, _, _, _, _, _, _}:
      main

def aside.main(l: L.Link, w: L.Who) -> {Calm.main(R.aside(Tc.calm(l), w)) == L.Link.main(l) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def main.keeps(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, k: R.Keeps(f, l, over, row)) -> {L.Link.main(l) == L.Link.main(R.Fix.l0(f)) : Bool}:
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{e, _}, _}}}}:
      %aside.main(l, R.Fix.w(f)) : {_ == L.Link.main(R.Fix.l0(f)) : Bool}
      %aside.main(R.Fix.l0(f), R.Fix.w(f)) : {Calm.main(R.aside(Tc.calm(l), R.Fix.w(f))) == _ : Bool}
      Equal.cong(Tc.Calm, Bool, z => Calm.main(z), R.aside(Tc.calm(l), R.Fix.w(f)), R.aside(Tc.calm(R.Fix.l0(f)), R.Fix.w(f)), e)

def runs.main(a: Bool, b: Bool, +c: Bool, h: So(Tt.so(a, Bool.not(c))), g: {b == True{} : Bool} -> So(c)) -> {a && b == False{} : Bool}:
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ff({True{} == False{} : Bool}, Wt.not.out(c, h, g({==})))

# p: whether w runs the call
def helper(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +c: U32, +hm: Mains(f), +k: R.Keeps(f, l, over, row), h: So(I.c.new(l, c, R.Fix.w(f)) || (I.c.at(l, c, R.Fix.w(f)) || I.c.stop(l, c, R.Fix.w(f))))) -> {R.Fix.main(f) == False{} : Bool}:
  Equal.trans(Bool, R.Fix.main(f), L.Link.main(R.Fix.l0(f)) && L.Who.is_same(R.Fix.w(f), L.Who.one{}), False{}, hm, (%main.keeps(f, l, over, row, k) : {_ && L.Who.is_same(R.Fix.w(f), L.Who.one{}) == False{} : Bool};
    runs.main(L.Link.main(l), L.Who.is_same(R.Fix.w(f), L.Who.one{}), I.c.new(l, c, L.Who.one{}) || (I.c.at(l, c, L.Who.one{}) || I.c.stop(l, c, L.Who.one{})), Ge.main(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, Fr.fine.spots(l, R.mid(f, over, row), Nil{}, 0n, 0n, R.keeps.fine(f, l, over, row, k)), L.Who.one{}, c, 0, 0),
      e => (%Se.who.is(R.Fix.w(f), L.Who.one{}, e) : So(I.c.new(l, c, _) || (I.c.at(l, c, _) || I.c.stop(l, c, _))); h))))

def or.third(a: Bool, b: Bool, -c: Bool, h: So(c)) -> So(a || (b || c)):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

# The command
# -----------

def work.is(+f: R.Fix, +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}) -> {I.role.work(R.Fix.d(f), l, R.Fix.w(f), c) == Some{o} : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}}, hx) : {I.by(L.Call, Pa.Offer, _, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), R.Fix.w(f)), I.offer(R.Fix.d(f), x), None{})) == Some{o} : Maybe<&2, Pa.Offer>}
  %Equal.sym(Bool, L.Who.is_same(R.Fix.w(f), R.Fix.w(f)), True{}, At.who.refl(R.Fix.w(f))) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Ro.Item.offer(I.item(R.Fix.d(f), node)), None{}) == Some{o} : Maybe<&2, Pa.Offer>}
  ho

def kept.has(m: Maybe<&2, L.Call>, +w: L.Who, h: {I.by(L.Call, Tc.Has, m, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}) -> So(Bool.not(I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w)))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}}:
      {==}
    case Some{L.Call{+n, _, _, _, +r, _, L.Runs.stop{+v}, _, _, _}}:
      K.none.some(Tc.Has, So(Bool.not(L.Who.is_same(v, w))), Tc.Has{n, v, r}, Equal.sym(Maybe<&2, Tc.Has>, Some{Tc.Has{n, v, r}}, None{}, h))

def kept.done(+l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, +w: L.Who, t: Tc.Turn(l, m, cut, [c])) -> Kept(m, c, w):
  kept.has(I.call(m, c), w, Equal.trans(Maybe<&2, Tc.Has>, Tc.has(m, c), Tb.pick(Tc.Has, I.has([c], c), None{}, Tc.has(l, c)), None{}, Se.turn.has(l, m, cut, [c], Se.looks(False{}, l, m, cut, [c], t), c),
    (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {Tb.pick(Tc.Has, _ || False{}, None{}, Tc.has(l, c)) == None{} : Maybe<&2, Tc.Has>}; {==})))

def stop.some(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hm: Mains(f), +o: Pa.Offer, +room2: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, x: Ln.Ok(f, L.Line{l, rev, room, True{}}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, True{}}, z, c, R.Fix.w(f)), f, Some{L.Line{L.Link.tidy(L.Link.over(l, c), c), Con{L.Put.stop{c}, rev}, room2, True{}}}, L.Line{l, rev, room, True{}}, row):
  match x:
    case Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, +fa}}}}}:
      +ht = {Ra.talks.of(f, l, True{}, rev, row, u, fa) : Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)}
      +r = {gone(f, l, row, u, c, node, w1, j, under, root, is_open, ans, parts, away, rev, hx, Ra.keeps.of(f, l, True{}, rev, row, u, fa), ht, Ra.ready.of(f, l, True{}, rev, row, u, fa)) : K.P2(Ln.Facts(f, L.Link.tidy(L.Link.over(l, c), c), True{}, Con{L.Put.stop{c}, rev}, row, Sa.stopped(u, c)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c]))}
      +t = {Ra.snd(Ln.Facts(f, L.Link.tidy(L.Link.over(l, c), c), True{}, Con{L.Put.stop{c}, rev}, row, Sa.stopped(u, c)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c]), r) : Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c])}
      Tuple{Tuple{Sa.stopped(u, c), Tuple{List.append(&2, Ro.Claim, cs, Nil{}), Tuple{Ra.ok.put(f, l, rev, u, cs, L.Put.stop{c}, Sa.stopped(u, c), Nil{}, e, (%Equal.sym(Bool, R.Fix.main(f), False{}, helper(f, l, True{}, row, c, hm, Ra.keeps.of(f, l, True{}, rev, row, u, fa), or.third(I.c.new(l, c, R.Fix.w(f)), I.c.at(l, c, R.Fix.w(f)), I.c.stop(l, c, R.Fix.w(f)), Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}, y => L.Runs.is_stop(L.Call.runs(y), R.Fix.w(f)), True{}, hx, At.who.refl(R.Fix.w(f)))))) : {Ro.Say.hear(Ro.Say.cancel{c}, _, R.Fix.ns(f), u) == Some{Ro.Heard{Sa.stopped(u, c), Nil{}}} : Maybe<&2, Ro.Heard>}; Sa.cancel(u, c, o, Equal.trans(Maybe<&2, Pa.Offer>, Ro.Table.get(~Pa.Offer, W.work(u), c), I.role.work(R.Fix.d(f), l, R.Fix.w(f), c), Some{o}, Rh.work.at(l, R.Fix.d(f), R.Fix.w(f), u, ht, c), work.is(f, l, c, node, w1, j, under, root, is_open, ans, parts, away, o, hx, ho))))), Tuple{He.hold.append(R.Fix.r(f), cs, Nil{}, hold, Unit{}), Tuple{Tk.turn(R.Fix.r(f), l, L.Link.tidy(L.Link.over(l, c), c), R.Fix.d(f), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c], t, tok), Ra.fst(Ln.Facts(f, L.Link.tidy(L.Link.over(l, c), c), True{}, Con{L.Put.stop{c}, rev}, row, Sa.stopped(u, c)), Tc.Turn(l, L.Link.tidy(L.Link.over(l, c), c), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), [c]), r)}}}}},
        Tuple{kept.done(l, L.Link.tidy(L.Link.over(l, c), c), List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c, R.Fix.w(f), t), Ra.grows.over(L.Line{l, rev, room, True{}}, L.Line{L.Link.tidy(L.Link.over(l, c), c), Con{L.Put.stop{c}, rev}, room2, True{}}, R.Fix.w(f), {==})}}

def stop.if(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hm: Mains(f), +o: Pa.Offer, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(f), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +e: {L.Line.is_empty(L.Line{l, rev, room, True{}}) || Nat.is_le(16n, room) == b : Bool}, x: Ln.Ok(f, L.Line{l, rev, room, True{}}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, True{}}, z, c, R.Fix.w(f)), f, L.Line.short.if(b, L.Line{l, rev, room, True{}}, False{}, z => L.Link.tidy(L.Link.over(z, c), c), L.Put.stop{c}), L.Line{l, rev, room, True{}}, row):
  match b:
    case True{}:
      stop.some(f, l, rev, room, row, c, node, w1, j, under, root, is_open, ans, parts, away, hm, o, Nat.sub(room, 16n), hx, ho, x)
    case False{}:
      Tuple{x, Ra.or.false(L.Line.is_empty(L.Line{l, rev, room, True{}}), Nat.is_le(16n, room), e)}

def skip(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +row: I.Row, +c: U32, h: Kept(l, c, R.Fix.w(f)), x: Ln.Ok(f, L.Line{l, rev, room, True{}}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, True{}}, z, c, R.Fix.w(f)), f, Some{L.Line{l, rev, room, True{}}}, L.Line{l, rev, room, True{}}, row):
  Tuple{x, Tuple{h, Ra.grows.same(L.Line{l, rev, room, True{}}, R.Fix.w(f))}}

def cancel.from(b: Bool, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +row: I.Row, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hm: Mains(f), +v: L.Who, +e: {L.Who.is_same(v, R.Fix.w(f)) == b : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}} : Maybe<&2, L.Call>}, x: Ln.Ok(f, L.Line{l, rev, room, True{}}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, True{}}, z, c, R.Fix.w(f)), f, L.Line.cancel(b, L.Line{l, rev, room, True{}}, c), L.Line{l, rev, room, True{}}, row):
  match b:
    case False{}:
      skip(f, l, rev, room, row, c, (%Equal.sym(Bool, I.c.stop(l, c, R.Fix.w(f)), False{}, Fr.at.is(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}, y => L.Runs.is_stop(L.Call.runs(y), R.Fix.w(f)), False{}, hx, e)) : So(Bool.not(_)); {==}), x)
    case True{}:
      +hy = {(%Se.who.is(v, R.Fix.w(f), e) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{_}, ans, parts, away}} : Maybe<&2, L.Call>}; hx) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}} : Maybe<&2, L.Call>}}
      Ra.with.spots(f, l, rev, room, True{}, row, x, Ra.Did(z => Next(L.Line{l, rev, room, True{}}, z, c, R.Fix.w(f)), f, L.Line.cancel(True{}, L.Line{l, rev, room, True{}}, c), L.Line{l, rev, room, True{}}, row), +old => y =>
        stop.if(L.Line.is_empty(L.Line{l, rev, room, True{}}) || Nat.is_le(16n, room), f, l, rev, room, row, c, node, w1, j, under, root, is_open, ans, parts, away, hm, Ra.offered(Ro.Item.offer(I.item(R.Fix.d(f), node))), hy, Ra.offer.of(Ro.Item.offer(I.item(R.Fix.d(f), node)), f, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(f)}, ans, parts, away}, hy, True{}, row, old, {==}), {==}, y))

# LAW: one call that nobody needs, or none
def cancel(m: Maybe<&2, L.Call>, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +row: I.Row, +c: U32, +hm: Mains(f), +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, x: Ln.Ok(f, L.Line{l, rev, room, True{}}, row)) -> Ra.Did(z => Next(L.Line{l, rev, room, True{}}, z, c, R.Fix.w(f)), f, L.Line.one.of(L.What.cancel{}, R.Fix.w(f), L.Line{l, rev, room, True{}}, c, St.read(m)), L.Line{l, rev, room, True{}}, row):
  match m:
    case None{}:
      skip(f, l, rev, room, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      skip(f, l, rev, room, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.new{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.at{+v}, +ans, +parts, +away}}:
      skip(f, l, rev, room, row, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.at{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), R.Fix.w(f))))); {==}), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.stop{+v}, +ans, +parts, +away}}:
      cancel.from(L.Who.is_same(v, R.Fix.w(f)), f, l, rev, room, row, c, node, w1, j, under, root, is_open, ans, parts, away, hm, v, {==}, hx, x)

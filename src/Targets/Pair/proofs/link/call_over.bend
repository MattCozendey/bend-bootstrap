# A call is over
# ==============
#
# The one who has a call says that it is over: with a value, or that the other side does it itself. The link after Link.ended, and what the others see.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./direct.bend as Dc
import ./sees.bend as Se
import ./sees_value.bend as Sv
import ./talk_value.bend as Tv
import ./talk_over.bend as To
import ./talk_rows.bend as Rt
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as Es
import ./ended.bend as Ed
import ./evict.bend as Ec
import ./says_evict.bend as Sv0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The link
# --------

# the parts of a call
def cut.of(m: Maybe<&2, L.Call>) -> L.Us():
  List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, L.Call.parts(St.read(m)))), Nil{})

# w runs, or waits for nothing by its name
def Quiet(+l: L.Link, +w: L.Who) -> Data:
  So(I.s.runs(l, w) || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w))))))

def quiet.mid(a: Bool, b: Bool, h: So(a || b)) -> So(a || (False{} || b)):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def Has.w(x: Tc.Has) -> L.Who:
  match x:
    case Tc.Has{_, w, _}:
      w

def who.of(+a: U32, +v: L.Who, +s: Maybe<&2, U32>, -n: U32, -w: L.Who, -r: Maybe<&2, U32>, h: {Some{Tc.Has{a, v, s}} == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}) -> {v == w : L.Who}:
  Equal.cong(Tc.Has, L.Who, z => Has.w(z), Tc.Has{a, v, s}, Tc.Has{n, w, r}, K.some.inj(Tc.Has, Tc.Has{a, v, s}, Tc.Has{n, w, r}, h))

def Over(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +a: L.Answer, m: Maybe<&2, L.Call>) -> Data:
  Fr.Thens(Ed.valued(a), l, L.Link.ended(l, c, a), Sv0.q0(d, g, h), Nil{}, 0n, 0n, cut.of(m), [c])

def over.at(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +a: L.Answer, -n: U32, -w: L.Who, -r: Maybe<&2, U32>, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, hc: {I.by(L.Call, Tc.Has, m, Tc.Call.has) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>},
  hq: Quiet(l, w), ga: Ed.Good(a, d, l), f: Sp.Stood(l, d, g, h)) -> Over(l, d, g, h, c, a, m):
  match m:
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+w0}, +ans, +parts, +away}}:
      Ed.ended.at(l, Sv0.q0(d, g, h), c, Nil{}, node, w1, t0, under, root, is_open, w0, ans, parts, away, a, 0n, hx, quiet.mid(I.s.runs(l, w0), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))), (%Equal.sym(L.Who, w0, w, who.of(node, w0, root, n, w, r, hc)) : Quiet(l, _); hq)), ga, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+w0}, +ans, +parts, +away}}:
      Ed.ended.stop(l, Sv0.q0(d, g, h), c, Nil{}, node, w1, t0, under, root, is_open, w0, ans, parts, away, a, 0n, hx, quiet.mid(I.s.runs(l, w0), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))), (%Equal.sym(L.Who, w0, w, who.of(node, w0, root, n, w, r, hc)) : Quiet(l, _); hq)), ga, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+w0}, +ans, +parts, +away}}:
      K.none.some(Tc.Has, Over(l, d, g, h, c, a, Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}}), Tc.Has{n, w, r}, hc)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      K.none.some(Tc.Has, Over(l, d, g, h, c, a, Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}}), Tc.Has{n, w, r}, hc)
    case None{}:
      K.none.some(Tc.Has, Over(l, d, g, h, c, a, None{}), Tc.Has{n, w, r}, hc)

def turned.of(a: L.Answer, +l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, t: Tc.Turns(Ed.valued(a), l, m, cut, [c])) -> Tv.Turned(l, m, cut, [c]):
  match a:
    case L.Answer.value{_}:
      t
    case L.Answer.none{}:
      Tc.turn.weak(True{}, l, m, cut, [c], t)
    case L.Answer.local{}:
      Tc.turn.weak(True{}, l, m, cut, [c], t)

# The parts of it
# ---------------

type Pt is Data:
  Pt{l: L.Link, d: I.Items(), g: I.Ranks(), c: U32, x: L.Call}

def part.know(q: Pt) -> Data:
  match q:
    case Pt{+l, d, g, +c, +x}:
      K.P2(Wi.Spots(l, d, g, Sp.none()), K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, Ks.Fit(Unit, L.Call.parts(x))))

def part.goal(q: Pt, +k: U32) -> Data:
  match q:
    case Pt{+l, _, _, +c, +x}:
      {I.has(cut.of(Some{x}), k) == Se.is_part(Tc.opn(l, k), c) : Bool}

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
    case Pt{+l, +d, +g, +c, +x} Tuple{+old, Tuple{+hx, +hf}}:
      +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
      +e1 = {Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.has(Fr.undone(ks), k) || False{}, I.has(ks, k), At.in.append(Fr.undone(ks), Nil{}, k), Equal.trans(Bool, I.has(Fr.undone(ks), k) || False{}, I.has(Fr.undone(ks), k), I.has(ks, k), or.no(I.has(Fr.undone(ks), k)), Fr.undone.has(ks, k))) : {I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k) == I.has(ks, k) : Bool}}
      +e2 = {Equal.trans(Bool, I.has(ks, k), L.Dict.has(~Unit, L.Call.parts(x), k), I.c.part(l, c, k), Ks.keys(~Unit, L.Call.parts(x), k, hf), Equal.sym(Bool, I.c.part(l, c, k), L.Dict.has(~Unit, L.Call.parts(x), k), At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx))) : {I.has(ks, k) == I.c.part(l, c, k) : Bool}}
      Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.c.part(l, c, k), Se.is_part(Tc.opn(l, k), c), Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{}), k), I.has(ks, k), I.c.part(l, c, k), e1, e2),
        Equal.trans(Bool, I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Se.is_part(Tc.opn(l, k), c), both.eq(I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Ge.parts(l, d, g, Sp.none(), old, L.Who.one{}, c, k, 0), Dc.direct.lists(l, d, g, k, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old, L.Who.one{}, 0, c, 0)),
          Equal.sym(Bool, Se.is_part(Tc.opn(l, k), c), I.c.open(l, k) && I.c.under(l, k, c), part.see(I.call(l, k), c))))

def fits.parts(x: L.Call, h: W.Fits.call(Some{x})) -> Ks.Fit(Unit, L.Call.parts(x)):
  match h:
    case Tuple{a, _}:
      a

def parts.of(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, -u: Tc.Has, hc: {I.by(L.Call, Tc.Has, m, Tc.Call.has) == Some{u} : Maybe<&2, Tc.Has>}, +f: Sp.Stood(l, d, g, h)) -> Se.Parts(l, cut.of(m), c):
  match m:
    case Some{+x}:
      Ev.in(~Pt, ~part.know, ~part.goal, ~part.each, Pt{l, d, g, c, x}, Tuple{Sp.spots(l, d, g, h, f), Tuple{hx, fits.parts(x, Rs.fits.of(l, Re.Held{h, Nil{}}, 0n, 0n, c, x, hx, Sb.rest.of(l, Sv0.q0(d, g, h), f)))}})
    case None{}:
      K.none.some(Tc.Has, Se.Parts(l, cut.of(None{}), c), u, hc)

# What stays
# ----------

def Calm.bones(c: Tc.Calm) -> L.Dict(L.Shape):
  match c:
    case Tc.Calm{_, _, _, b, _, _, _, _, _, _, _}:
      b

def bones.is(l: L.Link) -> {Calm.bones(Tc.calm(l)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def bones(+l: L.Link, +m: L.Link, e: {Tc.calm(m) == Tc.calm(l) : Tc.Calm}) -> {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  %bones.is(m) : {_ == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}
  %bones.is(l) : {Calm.bones(Tc.calm(m)) == _ : L.Dict(L.Shape)}
  Equal.cong(Tc.Calm, L.Dict(L.Shape), z => Calm.bones(z), Tc.calm(m), Tc.calm(l), e)

def Calm.idle(s: Tc.CalmSide) -> Bool:
  match s:
    case Tc.CalmSide{_, _, _, _, _, _, False{}, False{}}:
      True{}
    case _:
      False{}

def idle.is(s: L.Side) -> {Calm.idle(Tc.calm.side(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def awake(+l: L.Link, +m: L.Link, +w: L.Who, e: {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}, h: R.Awake(l, w)) -> R.Awake(m, w):
  %idle.is(L.Link.side(m, w)) : {_ == True{} : Bool}
  %Equal.sym(Tc.CalmSide, Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(l, w)), e) : {Calm.idle(_) == True{} : Bool}
  %Equal.sym(Bool, Calm.idle(Tc.calm.side(L.Link.side(l, w))), L.Side.is_idle(L.Link.side(l, w)), idle.is(L.Link.side(l, w))) : {_ == True{} : Bool}
  h

def calm.of(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Tv.Turned(l, m, cut, done)) -> {Tc.calm(m) == Tc.calm(l) : Tc.Calm}:
  match t:
    case Tuple{e, _}:
      e

type Oq is Data:
  Oq{l: L.Link, m: L.Link, cut: L.Us(), done: L.Us()}

def older.know(q: Oq) -> Data:
  match q:
    case Oq{l, m, cut, done}:
      Sv.Turns(l, m, cut, done)

def older.goal(q: Oq, +k: U32) -> Data:
  match q:
    case Oq{l, m, _, _}:
      Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k))

def few.pick(b: Bool, -a: Maybe<&2, Tc.Opn>, u: Maybe<&2, Tc.Opn>, e: {u == a : Maybe<&2, Tc.Opn>}) -> Tc.Few(Tc.Opn, Tb.pick(Tc.Opn, b, None{}, u), a):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Tc.few.eq(Tc.Opn, u, a, e)

def older.each(+q: Oq, +h: older.know(q), +k: U32) -> older.goal(q, k):
  match q:
    case Oq{+l, +m, +cut, +done}:
      %Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)), Sv.turn.opn(l, m, cut, done, h, k)) : Tc.Few(Tc.Opn, _, Tc.opn(l, k))
      few.pick(I.has(cut, k), Tc.opn(l, k), Tc.opn(l, k), {==})

def older(+l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), t: Tv.Turned(l, m, cut, done)) -> Ev.Every(k => Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k))):
  Ev.in(~Oq, ~older.know, ~older.goal, ~older.each, Oq{l, m, cut, done}, Tv.turned(l, m, cut, done, t))

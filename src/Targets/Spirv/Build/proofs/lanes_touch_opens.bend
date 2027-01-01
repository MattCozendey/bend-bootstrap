# The code of a turn up to its first pass
# =======================================
#
# LAW opens: what Pa.Start of ../../Machine/proofs/passes.bend touches, for any lane that takes part. Before Group.start of ./lanes_touch_first.bend come the width, the clock and where the slice is (./lanes_boots_opening.bend); of all own words, only the clock has changed then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/lets.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/width_touched.bend as Wit
import ../../Machine/proofs/begin_touched.bend as Be
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/flow_places.bend as Pl2
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_idle_lane.bend as I
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/search.bend as Se
import ./lanes_idle_words.bend as Wd
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/places.bend as Pl
import ./lanes_idle_ready.bend as Rd
import ./lanes_first.bend as Fi
import ../../Machine/proofs/cells.bend as Ce
import ../../Shader/proofs/code.bend as Cd
import ../../Machine/proofs/control.bend as Ct
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/flow_facts.bend as Fa
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/touch_steps.bend as St
import ../../Machine/proofs/board_zoned.bend as Bz
import ./lanes_boots_run.bend as Br
import ./lanes_boots_opening.bend as Og
import ./lanes_idle_touched.bend as It
import ./lanes_touch_first.bend as Tf
import ./lanes_touch_say.bend as Ts

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Zs(+n: Nat, +two: Nat, +l: Nat, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Zo.Zones():
  Bz.Zs(two, l, b, Gr.U(Wt.Wide(n)), code, arr, xs)

def Here(+n: Nat, +two: Nat, +l: Nat, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Data:
  St.Here(two, l, b, Gr.U(Wt.Wide(n)), code, arr, xs)

# The zones of the lane
# ---------------------

def owned(l: Nat, b: Bool) -> Yes(Pl2.Owned(l, b, 23n)):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

def clock(+n: Nat, +two: Nat, +l: Nat, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +t: Bool, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n))) -> Be.Clocked(Zs(n, two, l, b, code, arr, xs), l, two, t):
  +w = Gr.U(Wt.Wide(n))
  Dd.control(l, two, b, w, code, arr, xs, T.Touch{t, 0, P.At(l, two, 23n)}, Pl2.link(l, l, two, b, w, 1n+l, 23, t, P.At(l, two, 23n), f, o, Pl2.own(l, b, w, 23n, owned(l, b)), Pl2.may.own(l, t), P.own(l, two, 23n)))

def sides(+n: Nat, +two: Nat, +l: Nat, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), a: Here(n, two, l, b, code, arr, xs)) -> Og.Sides(Zs(n, two, l, b, code, arr, xs), l, two):
  match a:
    case Tuple{+f, Tuple{+o, +z}}:
      (z, ((clock(n, two, l, b, code, arr, xs, False{}, f, o), clock(n, two, l, b, code, arr, xs, True{}, f, o)),
        Dd.control(l, two, b, Gr.U(Wt.Wide(n)), code, arr, xs, T.Touch{False{}, 0, 2}, Ct.word(Ct.Control(two, b, Gr.U(Wt.Wide(n))), 0, 0n, 2n, l, False{}, 2, {==}, {==}))))

# The words behind the clock
# --------------------------

def fits.link(+two: Nat, +f30: Wd.Fits(two), +i: Nat, +h: Li.Le(1n+i, 128n)) -> Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))):
  Nu.fits.le(Nm.n32(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), Nu.fits.more(Nm.n30(), 2n, Nat.mul(64n, Sl.Slice.size(two)), f30))

# a word that is not the clock is the same
def same(l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +j: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +hj: Li.Le(1n+j, Nat.mul(64n, Sl.Slice.size(two))), +ne: {Nat.is_eq(j, Ck.Clock(two, l)) == False{} : Bool}, p: Ck.Put(bs, cs, two, l)) -> Ce.Kept(bs, cs, 0, Gr.U(j)):
  match l:
    case 0n:
      +m = Nat.mul(64n, Sl.Slice.size(two))
      Br.kept(bs, cs, two, j, fits.link(two, f30, 0n, {==}), Nu.fits.le(Nm.n32(), j, m, K.le.trans(j, 1n+j, m, K.le.succ(j, j, K.le.refl(j)), hj), Nu.fits.more(Nm.n30(), 2n, m, f30)), ne, p)
    case 1n+(+q):
      +m = Nat.mul(64n, Sl.Slice.size(two))
      Ck.kept(bs, cs, two, 1n+q, f30, It.some(q), lt, p, j, K.le.trans(j, m, Nat.add(m, 64n), K.le.trans(j, 1n+j, m, K.le.succ(j, j, K.le.refl(j)), hj), K.le.add(m, 64n)), ne)

def eq.add(a: Nat, +i: Nat, +j: Nat) -> {Nat.is_eq(Nat.add(a, i), Nat.add(a, j)) == Nat.is_eq(i, j) : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      eq.add(p, i, j)

def apart(+a: Nat, +r: Nat, +i: Nat, +j: Nat, +h: {Nat.is_eq(i, j) == False{} : Bool}) -> {Nat.is_eq(Nat.add(a, Nat.add(r, i)), Nat.add(a, Nat.add(r, j))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(Nat.add(a, Nat.add(r, i)), Nat.add(a, Nat.add(r, j))), Nat.is_eq(Nat.add(r, i), Nat.add(r, j)), False{}, eq.add(a, Nat.add(r, i), Nat.add(r, j)), Equal.trans(Bool, Nat.is_eq(Nat.add(r, i), Nat.add(r, j)), Nat.is_eq(i, j), False{}, eq.add(r, i, j), h))

def low.at(a: Nat, +q: Nat) -> {Nat.is_eq(2n, Nat.add(a, 3n+q)) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n++p:
      {==}

def low.ne(+a: Nat, +r: Nat) -> {Nat.is_eq(2n, Nat.add(a, Nat.add(Nat.add(128n, r), 23n))) == False{} : Bool}:
  K.p2.fst({Nat.is_eq(2n, Nat.add(a, Nat.add(Nat.add(128n, r), 23n))) == False{} : Bool}, Unit, (low.at(a, Nat.add(Nat.add(125n, r), 23n)), Unit{}))

def two.same(+l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +tn: U32, p: Ck.Put(bs, cs, two, l), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 2), Me.Read(bs, 0, 2), Some{tn}, K.p2.fst({Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>},
    same(l, bs, cs, two, 2n, f30, lt, K.le.trans(3n, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), {==}, Wd.slice.most(two)), low.ne(Nat.mul(l, Sl.Slice.size(two)), Nat.mul(32n, two)), p)), ht)

# an own word behind the clock
def own.same(+l: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), +ne: {Nat.is_eq(i, 23n) == False{} : Bool}, p: Ck.Put(bs, cs, two, l)) -> {Me.Read(cs, 0, U32.add(Ts.Bs(two, l), U32.add(Ts.Rl(two), Gr.U(i)))) == Me.Read(bs, 0, U32.add(Ts.Bs(two, l), U32.add(Ts.Rl(two), Gr.U(i)))) : Maybe<&2, U32>}:
  +j = Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))
  %Equal.sym(U32, U32.add(Ts.Bs(two, l), U32.add(Ts.Rl(two), Gr.U(i))), Gr.U(j), P.own(l, two, i)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, Gr.U(j)) == Me.Read(bs, 0, Gr.U(j)) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>},
    same(l, bs, cs, two, j, f30, lt, Ls.inside(l, two, Nat.add(Sl.Slice.links(two), i), lt, Wd.links.in(two, i, hi)), apart(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two), i, 23n, ne), p))

# a word of the first lane
def first.ne(l: Nat, +two: Nat, +i: Nat, +hi: Li.Le(1n+i, 128n), +ne: {Nat.is_eq(i, 23n) == False{} : Bool}) -> {Nat.is_eq(Nat.add(Sl.Slice.links(two), i), Ck.Clock(two, l)) == False{} : Bool}:
  match l:
    case 0n:
      apart(0n, Sl.Slice.links(two), i, 23n, ne)
    case 1n+(+q):
      +s = Sl.Slice.size(two)
      +j = Nat.add(Sl.Slice.links(two), i)
      +m = Nat.mul(1n+q, s)
      K.lt.ne(j, Ck.Clock(two, 1n+q), K.le.lt(j, Ck.Clock(two, 1n+q), K.le.trans(1n+j, s, Ck.Clock(two, 1n+q), Wd.links.in(two, i, hi), K.le.trans(s, m, Ck.Clock(two, 1n+q), K.le.add(s, Nat.mul(q, s)), K.le.add(m, Nat.add(Sl.Slice.links(two), 23n))))))

def first.same(+l: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), +ne: {Nat.is_eq(i, 23n) == False{} : Bool}, p: Ck.Put(bs, cs, two, l)) -> {Me.Read(cs, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))) == Me.Read(bs, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))) : Maybe<&2, U32>}:
  +j = Nat.add(Sl.Slice.links(two), i)
  K.p2.fst({Me.Read(cs, 0, Gr.U(j)) == Me.Read(bs, 0, Gr.U(j)) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>},
    same(l, bs, cs, two, j, f30, lt, K.le.trans(1n+j, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), Wd.links.in(two, i, hi), Wd.slice.most(two)), first.ne(l, two, i, hi, ne), p))

def One(b: Bool) -> Nat:
  Bool.pick(Nat, b, 51n, 50n)

def one.word(b: Bool) -> {U32.add(50, Me.Bit(b)) == Gr.U(One(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.low(b: Bool) -> Li.Le(1n+One(b), 128n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.ne(b: Bool) -> {Nat.is_eq(One(b), 23n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# where the first lane says the epoch
def first.at(+two: Nat, +l: Nat, +b: Bool) -> {Ts.First.at(Ts.Bs(two, l), Ts.Rl(two), b) == Gr.U(Nat.add(Sl.Slice.links(two), One(b))) : U32}:
  +s = Ts.Bs(two, l)
  +r = Ts.Rl(two)
  +c = U32.add(50, Me.Bit(b))
  Equal.trans(U32, U32.add(s, U32.add(r, U32.sub(c, s))), U32.add(r, U32.add(s, U32.sub(c, s))), Gr.U(Nat.add(Sl.Slice.links(two), One(b))), Gr.swap(r, s, U32.sub(c, s)),
    (%Gr.comm(U32.sub(c, s), s) : {U32.add(r, _) == Gr.U(Nat.add(Sl.Slice.links(two), One(b))) : U32};
     %Equal.sym(U32, U32.add(U32.sub(c, s), s), c, Gr.back(c, s)) : {U32.add(r, _) == Gr.U(Nat.add(Sl.Slice.links(two), One(b))) : U32};
     %Equal.sym(U32, c, Gr.U(One(b)), one.word(b)) : {U32.add(r, _) == Gr.U(Nat.add(Sl.Slice.links(two), One(b))) : U32};
     Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), One(b))), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(One(b))), Gr.nat(Sl.Slice.links(two), One(b)))))

def moved(+c: U32, +t: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Me.Read(cs, 0, c) == Me.Read(bs, 0, c) : Maybe<&2, U32>}, h: {Me.Read(cs, 0, c) == Some{t} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, c) == Some{t} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, c), Me.Read(cs, 0, c), Some{t}, Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, c), Me.Read(bs, 0, c), e), h)

def hears(+l: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +p: Ck.Put(bs, cs, two, l), h: Ts.Hears(two, l, b, cs)) -> Ts.Hears(two, l, b, bs):
  match h:
    case Inl{z}:
      Inl{z}
    case Inr{Tuple{+t, Tuple{+x, +y}}}:
      Inr{(t, (moved(U32.add(Ts.Bs(two, l), U32.add(Ts.Rl(two), 47)), t, bs, cs, own.same(l, 47n, bs, cs, two, f30, lt, {==}, {==}, p), x),
        moved(Ts.First.at(Ts.Bs(two, l), Ts.Rl(two), b), t, bs, cs, (%Equal.sym(U32, Ts.First.at(Ts.Bs(two, l), Ts.Rl(two), b), Gr.U(Nat.add(Sl.Slice.links(two), One(b))), first.at(two, l, b)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>};
          first.same(l, One(b), bs, cs, two, f30, lt, one.low(b), one.ne(b), p)), y)))}

# Which lane it is
# ----------------

def class.nat(k: Nat, +h: Yes(Nat.is_lt(k, 6n))) -> {k == U32.to_nat(Gr.U(k)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n++p:
      K.lt.zero({6n+p == U32.to_nat(Gr.U(6n+p)) : Nat}, p, h)

def class.of(+n: Nat, +p: Nat, +hw: Li.Le(2n+p, Wt.Wide(n)), +c: It.Classed(1n+p)) -> Sigma<&2, &2, Nat, +k => K.P2({U32.shln(1, k) == Bn.Highest(1n+p) : U32}, K.P2(Yes(Nat.is_lt(k, 6n)), Yes(U32.is_lt(U32.shln(1, k), Gr.U(Wt.Wide(n))))))>:
  match c:
    case Tuple{+hk, Tuple{+e1, _}}:
      +k = Bn.Class(1n+p)
      (k, ((%Equal.sym(Nat, k, U32.to_nat(Gr.U(k)), class.nat(k, hk)) : {U32.shln(1, _) == Bn.Highest(1n+p) : U32}; Equal.sym(U32, Bn.Highest(1n+p), U32.shln(1, U32.to_nat(Gr.U(k))), e1)), (hk, It.class.below(1n+p, Wt.Wide(n), hw, Wi.wide.le(n), c))))

def classed(l: Nat, +n: Nat, +hw: Li.Le(1n+l, Wt.Wide(n)), +lt: Li.Le(1n+l, 64n)) -> Tf.Classed(l, Gr.U(Wt.Wide(n)), Bn.Highest(l)):
  match l:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Rd.not.first(1n+p, It.some(p), lt), class.of(n, p, hw, It.classed(p, lt)))

# The whole code
# --------------

# what the board says behind the code
def Read.back(+two: Nat, +l: Nat, +b: Bool, +x: Me.St) -> Data:
  St.Vals([Fa.Fact{G.Bank(), Me.Bit(b)}, Fa.Fact{G.Base(), Gr.U(Nat.mul(l, Ct.Size(two)))}, Fa.Fact{G.Rel(), Gr.U(Co.Rel(two))}, Fa.Fact{Ma.Two(), Gr.U(two)}], Cd.St.vs(x))

def Own(+l: Nat) -> Fa.Facts():
  [Fa.Fact{G.Me(), Gr.U(l)}, Fa.Fact{Pr.Peer.parent_bit(), Bn.Highest(l)}]

def own.leaves() -> Yes(To.Code.leaves(Tf.Sl(G.Group.start()), St.Names(Own(0n)))):
  {==}

def vals(+two: Nat, +l: Nat, +b: Bool, +x: Me.St, h: Read.back(two, l, b, x), g: St.Vals(Own(l), Cd.St.vs(x))) -> St.Vals(Tf.F3(two, l, Bn.Highest(l), b), Cd.St.vs(x)):
  match h g:
    case Tuple{+a, Tuple{+c, Tuple{+d, Tuple{+e, _}}}} Tuple{+m, Tuple{+p, _}}:
      (a, (c, (d, (e, (m, (p, Unit{}))))))

def start.own(+two: Nat, +l: Nat, +tn: U32, +ws: Vs(), +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(l))) -> St.Vals(Own(l), Pe.Starts(two, l, tn, ws)):
  +us = {[L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}] : L.Sets()}
  (L.knows(us, ws, G.Me(), Gr.U(l), r, {==}, {==}), (L.knows(us, ws, Pr.Peer.parent_bit(), Bn.Highest(l), r, {==}, hb), Unit{}))

def start.base(+two: Nat, +l: Nat, +tn: U32, +ws: Vs(), +r: L.Room(ws)) -> St.Based(l, two, Pe.Starts(two, l, tn, ws)):
  +us = {[L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}] : L.Sets()}
  L.knows(us, ws, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))), r, {==}, {==})

# what the lane has to say, when it knows the epoch
def Owed(+n: Nat, +two: Nat, +l: Nat, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +bs: Mm.Buffers) -> Type:
  @+k: Ts.Hears(two, l, b, bs) -> Ts.Says(two, l, b, bs, Zs(n, two, l, b, code, arr, xs))

def put.size(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, p: Ck.Put(bs, cs, two, l)) -> {Wr.Size(cs, 1) == Wr.Size(bs, 1) : Maybe<&2, U32>}:
  match p:
    case Tuple{+y, +e}:
      Wr.size(bs, 0, Gr.U(Ck.Clock(two, l)), y, cs, 1, e)

def owed.same(+n: Nat, +two: Nat, +l: Nat, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +bs: Mm.Buffers, +cs: Mm.Buffers, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +p: Ck.Put(bs, cs, two, l), s: Owed(n, two, l, b, code, arr, xs, bs)) -> Owed(n, two, l, b, code, arr, xs, cs):
  +k => Ts.says.same(two, l, b, bs, cs, Zs(n, two, l, b, code, arr, xs), Inl{own.same(l, 104n, bs, cs, two, f30, lt, {==}, {==}, p)}, put.size(bs, cs, two, l, p), s(hears(l, b, bs, cs, two, f30, lt, p, k)))

def Touches(+n: Nat, +size: U32, +l: Nat, +bs: Mm.Buffers) -> T.Touches():
  T.Code.touches(Pa.Start(), Gr.U(l), 0, 0, Wt.Vars(n, size), bs)

def inner(+n: Nat, +two: Nat, +l: Nat, +tn: U32, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ws: Vs(), +cs: Mm.Buffers, +x: Me.St, +a: Here(n, two, l, b, code, arr, xs), +hx: Read.back(two, l, b, x), +hw: Li.Le(1n+l, Wt.Wide(n)), +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(l)), s: Owed(n, two, l, b, code, arr, xs, cs),
  +run: {St.Run(Tf.Sl(G.Group.start()), Gr.U(l), Pe.Starts(two, l, tn, ws), cs) == Some{x} : St.Mst()}) -> Zo.Inside(St.Of(Tf.Sl(G.Group.start()), Gr.U(l), Pe.Starts(two, l, tn, ws), cs), Zs(n, two, l, b, code, arr, xs)):
  +lt = {K.le.trans(1n+l, Wt.Wide(n), 64n, hw, Wi.wide.le(n)) : Li.Le(1n+l, 64n)}
  +hv = St.ran.forth(Own(l), Tf.Sl(G.Group.start()), Gr.U(l), Pe.Starts(two, l, tn, ws), cs, x, run, {==}, start.own(two, l, tn, ws, r, hb))
  Tf.start(two, l, Bn.Highest(l), b, Gr.U(Wt.Wide(n)), code, arr, xs, Gr.U(l), Pe.Starts(two, l, tn, ws), cs, x, a, vals(two, l, b, x, hx, hv), start.base(two, l, tn, ws, r), classed(l, n, hw, lt), Ts.echo.in(two, l, Bn.Highest(l), b, Gr.U(Wt.Wide(n)), code, arr, xs, Gr.U(l), cs, a, s), run)

def from.clock(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +bs: Mm.Buffers, +x: Me.St, +fn: I.Host(n, size, two, bs), +f30: Wd.Fits(two), +a: Here(n, two, l, b, code, arr, xs), +hx: Read.back(two, l, b, x), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  s: Owed(n, two, l, b, code, arr, xs, bs), +run: {St.Run(Pa.Start(), Gr.U(l), Wt.Vars(n, size), bs) == Some{x} : St.Mst()},
  +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(l)), +pu: Ck.Put(bs, cs, two, l), +rb: {Me.Code.run(Pe.Began(), Gr.U(l), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Zo.Inside(Touches(n, size, l, bs), Zs(n, two, l, b, code, arr, xs)):
  +zs = Zs(n, two, l, b, code, arr, xs)
  +lt = {K.le.trans(1n+l, Wt.Wide(n), 64n, hw, Wi.wide.le(n)) : Li.Le(1n+l, 64n)}
  +sl = I.small(l, lt)
  +s64 = Pl.mul(l, Sl.Slice.size(two), sl)
  +g3 = I.code.kept(bs, cs, two, l, pu, I.host.two(n, size, two, bs, fn))
  +t3 = two.same(l, bs, cs, two, f30, lt, tn, pu, ht)
  +e = {Pe.wide(n, size, two, l, tn, bs, cs, ws, hl, K.le.lt(l, Wt.Wide(n), hw), I.host(n, size, two, bs, fn), rb, s64, g3, t3) : {St.Run(Pa.Start(), Gr.U(l), Wt.Vars(n, size), bs) == St.Run(Tf.Sl(G.Group.start()), Gr.U(l), Pe.Starts(two, l, tn, ws), cs) : St.Mst()}}
  Og.begin(n, size, two, l, tn, ws, bs, cs, zs, hl, sl, s64, g3, t3, rb,
    inner(n, two, l, tn, b, code, arr, xs, ws, cs, x, a, hx, hw, r, hb, owed.same(n, two, l, b, code, arr, xs, bs, cs, f30, lt, pu, s),
      Equal.trans(St.Mst(), St.Run(Tf.Sl(G.Group.start()), Gr.U(l), Pe.Starts(two, l, tn, ws), cs), St.Run(Pa.Start(), Gr.U(l), Wt.Vars(n, size), bs), Some{x}, Equal.sym(St.Mst(), St.Run(Pa.Start(), Gr.U(l), Wt.Vars(n, size), bs), St.Run(Tf.Sl(G.Group.start()), Gr.U(l), Pe.Starts(two, l, tn, ws), cs), e), run)),
    fn, sides(n, two, l, b, code, arr, xs, a))

def clocked(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +bs: Mm.Buffers, +x: Me.St, +fn: I.Host(n, size, two, bs), +f30: Wd.Fits(two), +a: Here(n, two, l, b, code, arr, xs), +hx: Read.back(two, l, b, x), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  s: Owed(n, two, l, b, code, arr, xs, bs), +run: {St.Run(Pa.Start(), Gr.U(l), Wt.Vars(n, size), bs) == Some{x} : St.Mst()}, +y: U32, +pe: Pe.Peers(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y),
  c: Wr.Can(bs, 0, Gr.U(Ck.Clock(two, l)), Pe.found.y(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y, pe)))) -> Zo.Inside(Touches(n, size, l, bs), Zs(n, two, l, b, code, arr, xs)):
  match c:
    case Tuple{+cs, +w}:
      +ws = Pe.found.ws(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y, pe))
      +rb = Pe.found.run(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y, pe), cs, w)
      from.clock(n, size, two, l, tn, b, code, arr, xs, bs, x, fn, f30, a, hx, hw, hl, ht, s, run, ws, cs, Ro.room(Pe.Began(), Gr.U(l), 0, 0, Wt.Began(n, size), bs, ws, cs, {==}, rb), Pe.found.bit(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y, pe)), (Pe.found.y(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y, pe)), w), rb)

def peers(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +bs: Mm.Buffers, +x: Me.St, +fn: I.Host(n, size, two, bs), +f30: Wd.Fits(two), +a: Here(n, two, l, b, code, arr, xs), +hx: Read.back(two, l, b, x), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  s: Owed(n, two, l, b, code, arr, xs, bs), +run: {St.Run(Pa.Start(), Gr.U(l), Wt.Vars(n, size), bs) == Some{x} : St.Mst()}, y: Sigma<&2, &2, U32, y => Bt.Slot.is(bs, two, l, 23n, y)>, c: @+y: U32 -> Wr.Can(bs, 0, Gr.U(Ck.Clock(two, l)), y)) -> Zo.Inside(Touches(n, size, l, bs), Zs(n, two, l, b, code, arr, xs)):
  match y:
    case Tuple{+y, +hy}:
      +pe = {(K.le.lt(l, 64n, K.le.trans(1n+l, Wt.Wide(n), 64n, hw, Wi.wide.le(n))), ({==}, ({==}, (I.host.two(n, size, two, bs, fn), hy)))) : Pe.Peers(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y)}
      clocked(n, size, two, l, tn, b, code, arr, xs, bs, x, fn, f30, a, hx, hw, hl, ht, s, run, y, pe, c(Pe.found.y(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), y, pe))))

# LAW
def opens(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +bs: Mm.Buffers, +x: Me.St, +fn: I.Host(n, size, two, bs), +ft: Rd.Fit(bs, two, size), +a: Here(n, two, l, b, code, arr, xs), +hx: Read.back(two, l, b, x), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  s: Owed(n, two, l, b, code, arr, xs, bs), +run: {St.Run(Pa.Start(), Gr.U(l), Wt.Vars(n, size), bs) == Some{x} : St.Mst()}) -> Zo.Inside(Touches(n, size, l, bs), Zs(n, two, l, b, code, arr, xs)):
  +g = Rd.fit.fine(bs, two, size, ft)
  +hc = Ls.inside(l, two, Nat.add(Sl.Slice.links(two), 23n), K.le.trans(1n+l, Wt.Wide(n), 64n, hw, Wi.wide.le(n)), Wd.links.in(two, 23n, {==}))
  peers(n, size, two, l, tn, b, code, arr, xs, bs, x, fn, Rd.fit.fits(bs, two, size, ft), a, hx, hw, hl, ht, s, run, Fi.read(bs, two, size, Ck.Clock(two, l), g, hc), +y => Wr.can(bs, 0, Gr.U(Ck.Clock(two, l)), y, I.there(bs, two, size, Ck.Clock(two, l), g, hc)))

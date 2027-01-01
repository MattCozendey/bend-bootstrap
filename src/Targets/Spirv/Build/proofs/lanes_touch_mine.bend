# The memory of a lane is in its zones
# ====================================
#
# LEMMA keeps: the lanes before the lane l keep its space (S.Space), from the chain. LEMMA mine: the words of this space are in the zones of the lane l, for a deal that is made from the cells of the start (From of ./lanes_touch_cells.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as Cd
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_deal.bend as Ld
import ./lanes_pieces.bend as P
import ./lanes_rest.bend as Re
import ./lanes_rest_first.bend as Rf
import ./lanes_stay_deal.bend as De
import ./lanes_stay_kind.bend as Ki
import ./lanes_stay_places.bend as Pl
import ./lanes_stay_ways.bend as Wy
import ./lanes_null_chain.bend as Ch
import ./lanes_touch_cells.bend as Ce
import ./lanes_touch_own.bend as Ow

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Lanes() -> Data:
  List<&2, S.Lane>

# the lane m has the space s in the cells
def Has(c: Cells(), +m: Nat, +s: S.Space) -> Data:
  match c:
    case None{}:
      Empty
    case Some{+cs}:
      {S.Spaces.of(N.Cells.lanes(cs), m) == Some{s} : Maybe<&2, S.Space>}

# The lanes before
# ----------------

def less(+ss: Lanes(), +s2: Lanes(), +p: Nat, +m: Nat, +ne: {Nat.is_eq(m, p) == False{} : Bool}, +e: {P.Lanes.less(ss, p) == P.Lanes.less(s2, p) : Lanes()}) -> {S.Spaces.of(s2, m) == S.Spaces.of(ss, m) : Maybe<&2, S.Space>}:
  Equal.trans(Maybe<&2, S.Space>, S.Spaces.of(s2, m), S.Spaces.of(P.Lanes.less(s2, p), m), S.Spaces.of(ss, m), Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(P.Lanes.less(s2, p), m), S.Spaces.of(s2, m), Rf.of.less(s2, p, m, ne)),
    (%e : {S.Spaces.of(_, m) == S.Spaces.of(ss, m) : Maybe<&2, S.Space>}; Rf.of.less(ss, p, m, ne)))

def grown(+y: Rt.Layout, cs: S.Cells, c2: S.Cells, h: Wy.Grown(y, cs, c2)) -> {P.Lanes.less(N.Cells.lanes(cs), 0n) == P.Lanes.less(N.Cells.lanes(c2), 0n) : Lanes()}:
  match cs c2 h:
    case S.Cells{_, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{+e, _}}:
      e

def once(+h: L.Here, +u: Mm.Buffers, +cs: S.Cells, +c2: S.Cells, k: Gc.Alt(Wy.Once(h, u, cs, c2), Gc.And({L.Here.l(h) == 0n : Nat}, Gc.And(Wy.Grown(N.Prog.layout(Ki.Prog(h)), cs, c2), Ki.Grows(h, cs, c2))))) -> {P.Lanes.less(N.Cells.lanes(cs), L.Here.l(h)) == P.Lanes.less(N.Cells.lanes(c2), L.Here.l(h)) : Lanes()}:
  match k:
    case Inl{Tuple{+rs, Tuple{+gone, Tuple{+st, _}}}}:
      Rf.cells.less(N.Prog.layout(Ki.Prog(h)), L.Here.l(h), rs, gone, cs, c2, st)
    case Inr{Tuple{+z, Tuple{+g, _}}}:
      %Equal.sym(Nat, L.Here.l(h), 0n, z) : {P.Lanes.less(N.Cells.lanes(cs), _) == P.Lanes.less(N.Cells.lanes(c2), _) : Lanes()}
      grown(N.Prog.layout(Ki.Prog(h)), cs, c2, g)

# one lane moves: each other lane has its space after it, and had it before
def moved(w: Cells(), z: Cells(), +h: L.Here, +u: Mm.Buffers, +m: Nat, +s: S.Space, +ne: {Nat.is_eq(m, L.Here.l(h)) == False{} : Bool}, k: Wy.Moved(w, z, h, u), a: Has(w, m, s)) -> Has(z, m, s):
  match w z k a:
    case None{} _ _ a:
      Empty.absurd(Has(z, m, s), a)
    case Some{+cs} None{} k _:
      k
    case Some{+cs} Some{+c2} Tuple{k, _} +a:
      Equal.trans(Maybe<&2, S.Space>, S.Spaces.of(N.Cells.lanes(c2), m), S.Spaces.of(N.Cells.lanes(cs), m), Some{s}, less(N.Cells.lanes(cs), N.Cells.lanes(c2), L.Here.l(h), m, ne, once(h, u, cs, c2, k)), a)

def backs(w: Cells(), z: Cells(), +h: L.Here, +u: Mm.Buffers, +m: Nat, +s: S.Space, +ne: {Nat.is_eq(m, L.Here.l(h)) == False{} : Bool}, k: Wy.Moved(w, z, h, u), a: Has(z, m, s)) -> Gc.Alt(Has(w, m, s), {w == None{} : Cells()}):
  match w z k a:
    case None{} _ _ _:
      Inr{{==}}
    case Some{+cs} None{} k _:
      Empty.absurd(Gc.Alt(Has(Some{cs}, m, s), {Some{cs} == None{} : Cells()}), k)
    case Some{+cs} Some{+c2} Tuple{k, _} +a:
      Inl{Equal.trans(Maybe<&2, S.Space>, S.Spaces.of(N.Cells.lanes(cs), m), S.Spaces.of(N.Cells.lanes(c2), m), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(N.Cells.lanes(c2), m), S.Spaces.of(N.Cells.lanes(cs), m), less(N.Cells.lanes(cs), N.Cells.lanes(c2), L.Here.l(h), m, ne, once(h, u, cs, c2, k))), a)}

# there are no cells before, when there are none after one lane
def none.back(w: Cells(), z: Cells(), +h: L.Here, +u: Mm.Buffers, k: Wy.Moved(w, z, h, u), e: {z == None{} : Cells()}) -> {w == None{} : Cells()}:
  match w z k e:
    case None{} _ _ _:
      {==}
    case Some{+cs} None{} k _:
      Empty.absurd({Some{cs} == None{} : Cells()}, k)
    case Some{+cs} Some{+c2} _ e:
      K.none.some(S.Cells, {Some{cs} == None{} : Cells()}, c2, Equal.sym(Cells(), Some{c2}, None{}, e))

# the two steps of one lane
def Two(+h: L.Here, +w: Cells(), +v: Cells()) -> Data:
  Hp.Ex(Cells(), c => Hp.Ex(Mm.Buffers, u1 => Hp.Ex(Mm.Buffers, u2 => Gc.And(Wy.Moved(w, c, h, u1), Wy.Moved(c, v, h, u2)))))

def two(+h: L.Here, +w: Cells(), +v: Cells(), +b: S.All, +i: N.Far, +n: Mm.Buffers, d: Ch.Did(h, w, v, b, i, n)) -> Two(h, w, v):
  match d:
    case Tuple{+y, Tuple{+u, Tuple{+c, Tuple{Tuple{_, Tuple{_, +m1}}, Tuple{+p, Tuple{+z, Tuple{_, Tuple{Tuple{+m2, _}, _}}}}}}}}:
      (c, (N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), (Cd.St.bs(u), (m1, m2))))

def two.none(+h: L.Here, +w: Cells(), +v: Cells(), t: Two(h, w, v), +e: {v == None{} : Cells()}) -> {w == None{} : Cells()}:
  match t:
    case Tuple{+c, Tuple{+u1, Tuple{+u2, Tuple{+m1, +m2}}}}:
      none.back(w, c, h, u1, m1, none.back(c, v, h, u2, m2, e))

def two.back.if(+h: L.Here, +w: Cells(), +c: Cells(), +u1: Mm.Buffers, +m: Nat, +s: S.Space, +ne: {Nat.is_eq(m, L.Here.l(h)) == False{} : Bool}, +m1: Wy.Moved(w, c, h, u1), a: Gc.Alt(Has(c, m, s), {c == None{} : Cells()})) -> Gc.Alt(Has(w, m, s), {w == None{} : Cells()}):
  match a:
    case Inl{a}:
      backs(w, c, h, u1, m, s, ne, m1, a)
    case Inr{e}:
      Inr{none.back(w, c, h, u1, m1, e)}

def two.back(+h: L.Here, +w: Cells(), +v: Cells(), +m: Nat, +s: S.Space, +ne: {Nat.is_eq(m, L.Here.l(h)) == False{} : Bool}, t: Two(h, w, v), +a: Has(v, m, s)) -> Gc.Alt(Has(w, m, s), {w == None{} : Cells()}):
  match t:
    case Tuple{+c, Tuple{+u1, Tuple{+u2, Tuple{+m1, +m2}}}}:
      two.back.if(h, w, c, u1, m, s, ne, m1, backs(c, v, h, u2, m, s, ne, m2, a))

# The chain
# ---------

def chain.none(k: Nat, +h0: L.Here, +c0: Cells(), +h: L.Here, +w: Cells(), c: Ch.Chain(k, h0, c0, h, w), +e: {w == None{} : Cells()}) -> {c0 == None{} : Cells()}:
  match k c:
    case 0n Tuple{_, +d}:
      %d : {_ == None{} : Cells()}
      e
    case 1n++p Tuple{+g, Tuple{+v, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{Tuple{_, Tuple{_, +d}}, +c}}}}}}:
      chain.none(p, h0, c0, g, v, c, two.none(g, v, w, two(g, v, w, b, i, n, d), e))

def flip(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  Rf.eq.flip(a, b, h)

def keeps.if(-X: Data, +v: Cells(), +c0: Cells(), +m: Nat, +s: S.Space, a: Gc.Alt(Has(v, m, s), {v == None{} : Cells()}), on: @+a: Has(v, m, s) -> X, off: @+e: {v == None{} : Cells()} -> X) -> X:
  match a:
    case Inl{+a}:
      on(a)
    case Inr{+e}:
      off(e)

# LEMMA
def keeps(k: Nat, +h0: L.Here, +c0: Cells(), +h: L.Here, +w: Cells(), +m: Nat, +s: S.Space, +le: Gc.Le(k, m), c: Ch.Chain(k, h0, c0, h, w), +a: Has(w, m, s)) -> Gc.Alt(Has(c0, m, s), {c0 == None{} : Cells()}):
  match k c:
    case 0n Tuple{_, +d}:
      %d : Gc.Alt(Has(_, m, s), {_ == None{} : Cells()})
      Inl{a}
    case 1n++p Tuple{+g, Tuple{+v, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{Tuple{Tuple{_, +q}, Tuple{_, +d}}, +c}}}}}}:
      keeps.if(Gc.Alt(Has(c0, m, s), {c0 == None{} : Cells()}), v, c0, m, s, two.back(g, v, w, m, s, (%Equal.sym(Nat, L.Here.l(g), p, q) : {Nat.is_eq(m, _) == False{} : Bool}; flip(p, m, K.lt.ne(p, m, K.le.lt(p, m, le)))), two(g, v, w, b, i, n, d), a),
        +a => keeps(p, h0, c0, g, v, m, s, K.le.trans(p, 1n+p, m, K.le.succ(p, p, K.le.refl(p)), le), c, a), +e => Inr{chain.none(p, h0, c0, g, v, c, e)})

# The deal
# --------

def owned(cs: S.Cells, +y: Rt.Layout, +b: Bool, +x: Pl.Notes, +n: Nat, +p: U32, +k: U32, +c: U32, +l: Nat, +s: S.Space, +w: Nat, h: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, +i: S.In(S.Space.spans(y, s), w, 1n)) -> Ow.Owned(Pl.Places.cells(y, b, x, cs, n, p, k, c), l, w):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} +h:
      +ns = Pl.Noted(notes, x, b)
      Ow.front(Ld.Places(y, shown, ns, ss), Pl.Free(n, Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)))}, U32.to_nat(k), p, c), l, w,
        Inr{Ow.back(Ld.Whole(shown, 0n), Ld.And(ns, Ld.Lanes(ss, y)), l, w, Ow.back(ns, Ld.Lanes(ss, y), l, w, Ow.space(ss, y, l, s, w, h, i)))})

# LEMMA
def mine(c0: Cells(), +t: N.Turn, +w0: Nat, +a: S.All, +b0: Mm.Buffers, +ds: D.Deals(), +l: Nat, +s: S.Space, +w: Nat, +v: Bool, +j: U32, f: Ce.From(c0, t, w0, a, b0, ds), h: Has(c0, l, s), +i: S.In(S.Space.spans(Pl.Turn.y(t), s), w, 1n), +q: Ow.Half(j, w)) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{v, 1, j})):
  match c0 f h:
    case None{} _ h:
      Empty.absurd(Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{v, 1, j})), h)
    case Some{+cs} Tuple{+xs, Tuple{+sh, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{_, +e}}}}}}} +h:
      +sb = N.Started(M.Turn.two(t), b0)
      Ow.zones(t, De.Code(b0), De.Arrays(b0), xs, ds, l, w, v, j, sh, (%Equal.sym(Dd.Places(), xs, Pl.Places.on(t, a, cs, sb, p, k, c), e) : Ow.Owned(_, l, w);
        owned(cs, Pl.Turn.y(t), De.Bank(t), Pl.Late.notes(t, a, sb, p, k, c), Pl.Memory(sb), p, k, c, l, s, w, h, i)), q)

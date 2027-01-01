# Which words of control a turn reads
# ===================================
#
# In the buffers of a walk the first 16 words of control may have other numbers than in the slice of the lane, and so may the words behind the links (Lane.goes of lanes_now.bend). So a turn of the walk is one of the lane (./lanes_walk_turn.bend)
# only when it reads none of them. Reads.own says it: a turn reads in control the words from the registers on up to the links; and the answer of the host, the words 4 and 5, when one waits. What it writes is not asked.
# This is what ../../Machine/proofs/may_loose.bend leaves open. LEMMA own: with it, and with Cells.own for the other buffers, each word that the turn touches is the lane's own (All.own).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_walk_turn.bend as Wt

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# waits: whether an answer of the host waits
def Read.own(+two: Nat, +waits: Bool, +i: U32) -> Bool:
  Bool.or(Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))), Bool.and(waits, Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5))))

def Touch.reads(t: T.Touch, +two: Nat, +waits: Bool) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      Bool.or(Bool.not(U32.is_eq(b, 0)), Read.own(two, waits, i))
    case T.Touch{True{}, _, _}:
      True{}

def Reads.own(ts: T.Touches(), +two: Nat, +waits: Bool) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, rest}:
      Bool.and(Touch.reads(t, two, waits), Reads.own(rest, two, waits))

# The other buffers
# -----------------

def Cells.own(ts: T.Touches(), +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +w: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{_, +b, +i}, rest}:
      Gc.And(Gc.Alt({b == 0 : U32}, Wt.Own(l, y, ks, s, two, False{}, w, b, i)), Cells.own(rest, l, y, ks, s, two, w))

# Together
# --------

def or.of(a: Bool, +b: Bool, h: Yes(Bool.or(a, b))) -> Gc.Alt(Yes(a), Yes(b)):
  match a h:
    case True{} _:
      Inl{{==}}
    case False{} h:
      Inr{h}

def down(k: Nat, +q: Nat, m: Nat, h: Gc.Le(Nat.add(k, q), m)) -> Gc.Le(q, Nat.sub(m, k)):
  match k m h:
    case 0n +m h:
      %Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m)) : Gc.Le(q, _)
      h
    case 1n+j 0n h:
      K.ff(Gc.Le(q, 0n), h)
    case 1n+j 1n+m h:
      down(j, q, m, h)

def step(+p: Nat, +x: Nat, +e: {Nat.add(16n, p) == x : Nat}) -> Gc.Le(Nat.add(16n, 1n+p), 1n+x):
  %e : Gc.Le(Nat.add(16n, 1n+p), 1n+_)
  K.le.refl(Nat.add(17n, p))

def regs(+m: Nat, +i: U32, +lo: Gc.Le(16n, U32.to_nat(i)), hi: Gc.Le(1n+U32.to_nat(i), m)) -> Wt.Among(Nat.sub(m, 16n), 16n, i):
  +x = {U32.to_nat(i) : Nat}
  +p = {Nat.sub(x, 16n) : Nat}
  +e = {K.le.sub(16n, x, lo) : {Nat.add(16n, p) == x : Nat}}
  (p, (down(16n, 1n+p, m, K.le.trans(Nat.add(16n, 1n+p), 1n+x, m, step(p, x, e), hi)), Equal.trans(U32, i, Gr.U(x), Gr.U(Nat.add(16n, p)), Equal.sym(U32, Gr.U(x), i, Ar.as.nat(i)), Equal.cong(Nat, U32, z => Gr.U(z), x, Nat.add(16n, p), Equal.sym(Nat, Nat.add(16n, p), x, e)))))

def answer(+i: U32, h: Gc.Alt(Yes(U32.is_eq(i, 4)), Yes(U32.is_eq(i, 5)))) -> Wt.Among(3n, 3n, i):
  match h:
    case Inl{e}:
      (1n, ({==}, Q.eq.of(i, 4, e)))
    case Inr{e}:
      (2n, ({==}, Q.eq.of(i, 5, e)))

def control(+two: Nat, +waits: Bool, +i: U32, h: Gc.Alt(Yes(Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)))), Yes(Bool.and(waits, Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5)))))) -> Wt.Control(two, waits, i):
  match h:
    case Inl{+h}:
      +a = Nat.is_le(16n, U32.to_nat(i))
      +b = Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))
      Inl{regs(Sl.Slice.links(two), i, K.and.l(a, b, h), K.and.r(a, b, h))}
    case Inr{+h}:
      +b = Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5))
      Inr{Inl{(K.and.l(waits, b, h), answer(i, or.of(U32.is_eq(i, 4), U32.is_eq(i, 5), K.and.r(waits, b, h))))}}

# an answer that waits lets a turn read more
def wider(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +waits: Bool, +w: Mm.Buffers, +b: U32, +i: U32, h: Wt.Own(l, y, ks, s, two, False{}, w, b, i)) -> Wt.Own(l, y, ks, s, two, waits, w, b, i):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{e, Inl{g}}}}:
      Inr{Inl{(e, Inl{g})}}
    case Inr{Inl{Tuple{e, Inr{Inl{Tuple{f, _}}}}}}:
      K.ff(Wt.Own(l, y, ks, s, two, waits, w, b, i), f)
    case Inr{Inl{Tuple{e, Inr{Inr{g}}}}}:
      Inr{Inl{(e, Inr{Inr{g}})}}
    case Inr{Inr{g}}:
      Inr{Inr{g}}

def read(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +waits: Bool, +w: Mm.Buffers, +b: U32, +i: U32, r: Yes(Bool.or(Bool.not(U32.is_eq(b, 0)), Read.own(two, waits, i))), c: Gc.Alt({b == 0 : U32}, Wt.Own(l, y, ks, s, two, False{}, w, b, i))) -> Wt.Own(l, y, ks, s, two, waits, w, b, i):
  match c:
    case Inr{g}:
      wider(l, y, ks, s, two, waits, w, b, i, g)
    case Inl{+e}:
      Inr{Inl{(e, control(two, waits, i, or.of(Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))), Bool.and(waits, Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5))), (%e : Yes(Bool.or(Bool.not(U32.is_eq(_, 0)), Read.own(two, waits, i))); r))))}}

def written(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +waits: Bool, +w: Mm.Buffers, +b: U32, +i: U32, c: Gc.Alt({b == 0 : U32}, Wt.Own(l, y, ks, s, two, False{}, w, b, i))) -> Gc.Alt(Wt.Own(l, y, ks, s, two, waits, w, b, i), {b == 0 : U32}):
  match c:
    case Inl{e}:
      Inr{e}
    case Inr{g}:
      Inl{wider(l, y, ks, s, two, waits, w, b, i, g)}

# LEMMA
def own(ts: T.Touches(), +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +waits: Bool, +w: Mm.Buffers, +r: Yes(Reads.own(ts, two, waits)), c: Cells.own(ts, l, y, ks, s, two, w)) -> Wt.All.own(ts, l, y, ks, s, two, waits, w):
  match ts r c:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{False{}, +b, +i}, +rest} +r Tuple{a, c}:
      (read(l, y, ks, s, two, waits, w, b, i, K.and.l(Touch.reads(T.Touch{False{}, b, i}, two, waits), Reads.own(rest, two, waits), r), a), own(rest, l, y, ks, s, two, waits, w, K.and.r(Touch.reads(T.Touch{False{}, b, i}, two, waits), Reads.own(rest, two, waits), r), c))
    case Con{T.Touch{True{}, +b, +i}, +rest} +r Tuple{a, c}:
      (written(l, y, ks, s, two, waits, w, b, i, a), own(rest, l, y, ks, s, two, waits, w, r, c))

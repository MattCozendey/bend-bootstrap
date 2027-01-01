# The boards, for the first lane away from its place
# ==================================================
#
# What is written between the buffers bs at the start of the pass and us of the state (Wrote of ./lanes_away_words.bend) is in the first slice: so the boards of the other lanes are as they were.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_first.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_words.bend as Aw
import ./lanes_first_back.bend as Fb
import ./lanes_first_words.bend as Fw
import ./lanes_first_writes.bend as Fa
import ./lanes_owner_writes.bend as Lw

def Xs() -> Data:
  List<&2, U32>

# The written words are in the first slice
# ----------------------------------------

def Low(+two: Nat, +i: U32) -> Data:
  Hp.Ex(Nat, n => Gc.And(Gc.Le(1n+n, Sl.Slice.size(two)), {i == Gr.U(n) : U32}))

def low.link(+two: Nat, +i: U32, +d: Nat, +h: Gc.Le(1n+d, 128n), +e: {i == U32.add(U32.add(Lw.Rel(two), 0), Gr.U(d)) : U32}) -> Low(two, i):
  +e1 = {Equal.trans(U32, i, U32.add(U32.add(Lw.Rel(two), 0), Gr.U(d)), U32.add(Lw.Rel(two), Gr.U(d)), e, Equal.cong(U32, U32, z => U32.add(z, Gr.U(d)), U32.add(Lw.Rel(two), 0), Lw.Rel(two), Gr.zero(Lw.Rel(two)))) : {i == U32.add(Lw.Rel(two), Gr.U(d)) : U32}}
  (Nat.add(Sl.Slice.links(two), d), (Fi.link.lt(d, two, h), Equal.trans(U32, i, U32.add(Lw.Rel(two), Gr.U(d)), Gr.U(Nat.add(Sl.Slice.links(two), d)), e1, Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), d)), U32.add(Lw.Rel(two), Gr.U(d)), Gr.nat(Sl.Slice.links(two), d)))))

def low.word(+two: Nat, +i: U32, +d: Nat, +h: Gc.Le(1n+d, 128n), +e: {i == Gr.U(d) : U32}) -> Low(two, i):
  (d, (K.le.trans(1n+d, 1n+Nat.add(Sl.Slice.links(two), d), Sl.Slice.size(two), K.le.right(Sl.Slice.links(two), d), Fi.link.lt(d, two, h)), e))

def low(+two: Nat, +b: U32, +i: U32, h: Kw.At(Aw.Pl(), b, i, Aw.Ss(two))) -> Low(two, i):
  match h:
    case Inl{Tuple{_, Inl{e}}}:
      low.link(two, i, 20n, {==}, e)
    case Inl{Tuple{_, Inr{Inl{e}}}}:
      low.link(two, i, 21n, {==}, e)
    case Inl{Tuple{_, Inr{Inr{Inl{e}}}}}:
      low.link(two, i, 22n, {==}, e)
    case Inl{Tuple{_, Inr{Inr{Inr{Inl{e}}}}}}:
      low.link(two, i, 44n, {==}, e)
    case Inl{Tuple{_, Inr{Inr{Inr{Inr{Inl{e}}}}}}}:
      low.link(two, i, 45n, {==}, e)
    case Inl{Tuple{_, Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}:
      low.link(two, i, 103n, {==}, e)
    case Inl{Tuple{_, Inr{Inr{Inr{Inr{Inr{Inr{n}}}}}}}}:
      Empty.absurd(Low(two, i), n)
    case Inr{Inl{Tuple{_, Inl{e}}}}:
      low.word(two, i, 34n, {==}, e)
    case Inr{Inl{Tuple{_, Inr{Inl{e}}}}}:
      low.word(two, i, 38n, {==}, e)
    case Inr{Inl{Tuple{_, Inr{Inr{n}}}}}:
      Empty.absurd(Low(two, i), n)
    case Inr{Inr{n}}:
      Empty.absurd(Low(two, i), n)

# The words of the others
# -----------------------

def Addr(+two: Nat, +l: Nat, +p: Nat) -> U32:
  Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), p))

def apart.eq(+b: U32, +i: U32, +j: U32, +e: {U32.is_eq(j, i) == False{} : Bool}) -> {W.Apart(b, i, 0, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Bool.or(Bool.not(U32.is_eq(0, b)), Bool.not(_)) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(0, b)))

def apart(+two: Nat, +l: Nat, +p: Nat, +b: U32, +i: U32, +f: Fa.Fit(two), +h1: Gc.Le(1n, l), +h6: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: Low(two, i)) -> {W.Apart(b, i, 0, Addr(two, l, p)) == True{} : Bool}:
  match h:
    case (+n, (+hn, +e)):
      %Equal.sym(U32, i, Gr.U(n), e) : {W.Apart(b, _, 0, Addr(two, l, p)) == True{} : Bool}
      apart.eq(b, Gr.U(n), Addr(two, l, p), Fa.apart(two, l, n, p, f, h1, h6, hn, hp))

def words(ps: List<&2, Kw.Put>, +two: Nat, +l: Nat, +p: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +f: Fa.Fit(two), +h1: Gc.Le(1n, l), +h6: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), e: {Kw.Puts(ps, m) == Some{u} : Maybe<&2, Mm.Buffers>}, h: Kw.Puts.in(ps, Aw.Pl(), Aw.Ss(two))) -> Fw.Same(m, u, 0, Addr(two, l, p)):
  match ps h:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, m, u, e) : Fw.Same(m, _, 0, Addr(two, l, p))
      {==}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{q, +r}:
      Fw.same.of(Me.Write(m, b, i, x), b, i, x, rest, m, u, 0, Addr(two, l, p), {==}, apart(two, l, p, b, i, f, h1, h6, hp, low(two, b, i, q)), e, +z => g => words(rest, two, l, p, z, u, f, h1, h6, hp, g, r))

# LEMMA
def other(+two: Nat, +l: Nat, +p: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +f: Fa.Fit(two), +h1: Gc.Le(1n, l), +h6: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: Aw.Wrote(two, bs, us)) -> Fw.Same(bs, us, 0, Addr(two, l, p)):
  match h:
    case (+ps, (e, i)):
      words(ps, two, l, p, bs, us, f, h1, h6, hp, e, i)

# The boards
# ----------

def slot.first(+two: Nat, b: Bool, +bs: Mm.Buffers, +us: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +h: Aw.Wrote(two, bs, us), e: Bt.Slot.is(us, two, 0n, Bt.Place(b, 0n), x)) -> Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), x):
  match b:
    case True{}:
      Fb.to.slot(bs, two, 114n, 114, x, {==}, Aw.link(two, bs, us, 114, x, sm, {==}, h, Fb.from.slot(us, two, 114n, 114, x, {==}, e)))
    case False{}:
      Fb.to.slot(bs, two, 109n, 109, x, {==}, Aw.link(two, bs, us, 109, x, sm, {==}, h, Fb.from.slot(us, two, 109n, 109, x, {==}, e)))

def place(b: Bool) -> Gc.Le(1n+Bt.Place(b, 0n), 128n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LEMMA
def slot(+two: Nat, l: Nat, +b: Bool, +bs: Mm.Buffers, +us: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +f: Fa.Fit(two), +h6: Gc.Le(1n+l, 64n), +h: Aw.Wrote(two, bs, us), e: Bt.Slot.is(us, two, l, Bt.Place(b, 0n), x)) -> Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), x):
  match l:
    case 0n:
      slot.first(two, b, bs, us, x, sm, h, e)
    case 1n+(+k):
      +p = {Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)) : Nat}
      Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, Addr(two, 1n+k, p)), Me.Read(us, 0, Addr(two, 1n+k, p)), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(us, 0, Addr(two, 1n+k, p)), Me.Read(bs, 0, Addr(two, 1n+k, p)), other(two, 1n+k, p, bs, us, f, K.le.of_zero(k), h6, Fi.link.lt(Bt.Place(b, 0n), two, place(b)), h)), e)

# LEMMA
def shown(xs: Xs(), +l: Nat, +two: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +us: Mm.Buffers, +sm: Sw.Small(two), +f: Fa.Fit(two), +w: Aw.Wrote(two, bs, us), +hl: Gc.Le(Nat.add(List.length(&2, U32, xs), l), 64n), h: Bt.Shown(xs, l, us, two, b, e)) -> Bt.Shown(xs, l, bs, two, b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+v, Tuple{+a, +c}}, +more}:
      ((v, (slot(two, l, b, bs, us, v, sm, f, K.le.trans(1n+l, 1n+Nat.add(List.length(&2, U32, rest), l), 64n, K.le.right(List.length(&2, U32, rest), l), hl), w, a), c)),
        shown(rest, 1n+l, two, b, e, bs, us, sm, f, w, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, rest), 1n+l), 1n+Nat.add(List.length(&2, U32, rest), l), K.add.succ(List.length(&2, U32, rest), l)) : Gc.Le(_, 64n); hl), more))

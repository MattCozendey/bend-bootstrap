# The buffers with 0 in the word 1
# ================================
#
# One of ./lanes_ways.bend: the buffers of the lane, with 0 in the word 1 of control. The module of many lanes has another number there, and it reads that word only from the host. The model makes a step only when the word is 0. So what Native knows of the lane (Begins and Returns) is said of One. LEMMA at, word, size, zero, longer and likes: what One has in common with the buffers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/lane_floor.bend as Fl
import ../../Link/proofs/lane_start.bend as Ls
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_host.bend as Ho
import ./lanes_like.bend as L
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def No(+b: Bool) -> Data:
  {b == False{} : Bool}

# LEMMA
def at(+v: Mm.Buffers, +b: U32, h: No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Wy.One(v), b) == Mm.Buffers.at(v, b) : MB()}:
  Ho.put.at(v, 1, 0, b, h)

# LEMMA
def word(+v: Mm.Buffers, +i: U32, h: No(U32.is_eq(i, 1))) -> F.Word.same(v, Wy.One(v), i):
  Ho.put.other(v, 1, 0, i, h)

def word.back(+v: Mm.Buffers, +i: U32, h: No(U32.is_eq(i, 1))) -> F.Word.same(Wy.One(v), v, i):
  Equal.sym(Mu(), Me.Read(Wy.One(v), 0, i), Me.Read(v, 0, i), word(v, i, h))

def size.zero(d: MB(), +x: Word(32n)) -> {W.Size.of(Maybe.map(&2, Mm.Buffer, Mm.Buffer, b => Mm.Buffer.with_word(b, 1, x), d)) == W.Size.of(d) : Mu()}:
  match d:
    case None{}:
      {==}
    case Some{Mm.Buffer{_, _, _}}:
      {==}

# LEMMA
def size(+v: Mm.Buffers) -> F.Size.same(v, Wy.One(v), 0):
  %Equal.sym(MB(), Mm.Buffers.at(Wy.One(v), 0), Ho.Worded(1, 0, Mm.Buffers.at(v, 0)), Ho.put.zero(v, 1, 0)) : {W.Size.of(_) == W.Size.of(Mm.Buffers.at(v, 0)) : Mu()}
  size.zero(Mm.Buffers.at(v, 0), Me.Word.of(0))

def size.other(+v: Mm.Buffers, +b: U32, +h: No(U32.is_eq(b, 0))) -> F.Size.same(v, Wy.One(v), b):
  Equal.cong(MB(), Mu(), d => W.Size.of(d), Mm.Buffers.at(Wy.One(v), b), Mm.Buffers.at(v, b), at(v, b, h))

def has.at(+m: Mm.Buffers, +i: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, 0) == Some{d} : MB()}, {Me.Has(d, i) == True{} : Bool})>) -> Ho.Has(m, i):
  (+d, (+e, +y)) = h
  (d, (e, y))

def has.in(+m: Mm.Buffers, +i: U32, h: W.In(m, 0, i)) -> Ho.Has(m, i):
  (+n, (a, g)) = h
  has.at(m, i, W.in.of(Mm.Buffers.at(m, 0), i, n, a, g))

def slice(+top: Nat, +v: Mm.Buffers, h: Ls.Slice(top, v)) -> Ls.Slice(top, Wy.One(v)):
  (a, b) = h
  (Equal.trans(Mu(), W.Size(Wy.One(v), 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(Nat.double(top)))}, size(v), a), b)

# LEMMA
def zero(+top: Nat, +v: Mm.Buffers, h: Ls.Slice(top, v)) -> S.Control.is(Wy.One(v), 1, 0):
  (a, b) = h
  Ho.put.there(v, 1, 0, has.in(v, 1, Lo.big.in(v, 1, Fl.big(v, top, a, b), {==})))

def both(n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(Wy.One(v), b) == Mm.Buffers.at(v, b) : MB()}, h: S.Words.both(n, m, b, 0n, v, b, 0n)) -> S.Words.both(n, m, b, 0n, Wy.One(v), b, 0n):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      +k = {Gr.U(Nat.add(0n, p)) : U32}
      (Equal.trans(Mu(), Me.Read(m, b, k), Me.Read(v, b, k), Me.Read(Wy.One(v), b, k), x, Equal.sym(Mu(), Me.Read(Wy.One(v), b, k), Me.Read(v, b, k), Equal.cong(MB(), Mu(), d => W.Read.at(d, k), Mm.Buffers.at(Wy.One(v), b), Mm.Buffers.at(v, b), e))), both(p, m, v, b, e, r))

# LEMMA
def longer(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +e: No(U32.is_eq(b, 0)), h: N.Longer(m, v, b)) -> N.Longer(m, Wy.One(v), b):
  (+n, (s, x)) = h
  (n, (s, both(U32.to_nat(n), m, v, b, at(v, b, e), x)))

def free(b: Bool, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +e: {U32.is_eq(i, 1) == b : Bool}, h: L.Wd(L.Pt{m, v, asked, waits}, i)) -> L.Wd(L.Pt{m, Wy.One(v), asked, waits}, i):
  match b e h:
    case True{} e1 _:
      Inl{(%Equal.sym(U32, i, 1, Q.eq.of(i, 1, e1)) : {F.Free(_, asked, waits) == True{} : Bool}; {==})}
    case False{} _ Inl{f}:
      Inl{f}
    case False{} e1 Inr{s}:
      Inr{Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), Me.Read(Wy.One(v), 0, i), s, word.back(v, i, e1))}

# LEMMA
def likes(k: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, h: Sa.All(~L.Pt, ~L.Wd, L.Pt{m, v, asked, waits}, k)) -> Sa.All(~L.Pt, ~L.Wd, L.Pt{m, Wy.One(v), asked, waits}, k):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, r}:
      (free(U32.is_eq(Gr.U(p), 1), asked, waits, m, v, Gr.U(p), {==}, a), likes(p, asked, waits, m, v, r))

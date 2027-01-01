# The words that Leave reads and writes are there
# ===============================================
#
# A lane that leaves reads the frames of its entries and the record of the last one, and writes 24 words behind its cells (./lanes_leave.bend asks for all of them). The buffer 1 has q pages.
#
#   ones    LEMMA: the entries that the slice has, each with the two halves of its frame (Entries.at and Frames.at of ./lanes_leave.bend)
#   two     LEMMA: the two halves of a word are there
#   flags   LEMMA: the words 6, 7 and 8 of a record
#   frees   LEMMA: the words for the entries

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_words.bend as Pw
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_leave.bend as Lv

def Total(+q: Nat) -> Nat:
  Q.times2(13n, q)

# A word
# ------

def There(+v: Mm.Buffers, +a: Nat, +i: U32) -> Data:
  Hp.Ex(U32, x => S.Note.is(v, a, i, x))

def some(+v: Mm.Buffers, +j: U32, h: W.In(v, 1, j)) -> Hp.Ex(U32, x => {Me.Read(v, 1, j) == Some{x} : Maybe<&2, U32>}):
  (Pw.Val(Me.Read(v, 1, j)), Pw.read.some(v, 1, j, h))

# LEMMA
def two(+v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +a: Nat, +h: Gc.Le(1n+a, Total(q))) -> Lv.Free.at(v, a):
  +z = {Rf.buf.in.slot(v, 1, q, a, pg, fq, h) : K.P2(W.In(v, 1, Ls.At(a)), W.In(v, 1, U32.add(Ls.At(a), 1)))}
  ((%Equal.sym(U32, U32.add(Ls.At(a), 0), Ls.At(a), Gr.zero(Ls.At(a))) : Hp.Ex(U32, x => {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>}); some(v, Ls.At(a), K.p2.fst(W.In(v, 1, Ls.At(a)), W.In(v, 1, U32.add(Ls.At(a), 1)), z))),
    some(v, U32.add(Ls.At(a), 1), K.p2.snd(W.In(v, 1, Ls.At(a)), W.In(v, 1, U32.add(Ls.At(a), 1)), z)))

# The record
# ----------

def six(+id: Nat) -> {U32.add(Ls.At(3n+id), 0) == U32.add(Ls.At(id), 6) : U32}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(Ls.At(3n+id), 0) == U32.add(_, 6) : U32}
  %Equal.sym(U32, Ls.At(3n+id), Gr.U(Nat.double(3n+id)), Ls.at.u(3n+id)) : {U32.add(_, 0) == U32.add(Gr.U(Nat.double(id)), 6) : U32}
  Gr.eq([id], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}}}, Gr.G.k{0}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{6}}, {==})

def seven(+id: Nat) -> {U32.add(Ls.At(3n+id), 1) == U32.add(Ls.At(id), 7) : U32}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(Ls.At(3n+id), 1) == U32.add(_, 7) : U32}
  %Equal.sym(U32, Ls.At(3n+id), Gr.U(Nat.double(3n+id)), Ls.at.u(3n+id)) : {U32.add(_, 1) == U32.add(Gr.U(Nat.double(id)), 7) : U32}
  Gr.eq([id], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}}}, Gr.G.k{1}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{7}}, {==})

def eight(+id: Nat) -> {U32.add(Ls.At(4n+id), 0) == U32.add(Ls.At(id), 8) : U32}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(Ls.At(4n+id), 0) == U32.add(_, 8) : U32}
  %Equal.sym(U32, Ls.At(4n+id), Gr.U(Nat.double(4n+id)), Ls.at.u(4n+id)) : {U32.add(_, 0) == U32.add(Gr.U(Nat.double(id)), 8) : U32}
  Gr.eq([id], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}}}, Gr.G.k{0}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{8}}, {==})

def flags.of(+v: Mm.Buffers, +id: Nat, a: Lv.Free.at(v, 3n+id), b: Lv.Free.at(v, 4n+id)) -> Lv.Readable(v, id, 6, 7, 8):
  match a b:
    case Tuple{s, t} Tuple{e, _}:
      ((%six(id) : Hp.Ex(U32, x => {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>}); s), ((%seven(id) : Hp.Ex(U32, x => {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>}); t),
        (%eight(id) : Hp.Ex(U32, x => {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>}); e)))

# LEMMA
def flags(+v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +id: Nat, +h: Gc.Le(Nat.add(6n, id), Total(q))) -> Lv.Readable(v, id, 6, 7, 8):
  flags.of(v, id, two(v, q, fq, pg, 3n+id, K.le.trans(4n+id, 6n+id, Total(q), K.le.right(2n, 4n+id), h)), two(v, q, fq, pg, 4n+id, K.le.trans(5n+id, 6n+id, Total(q), K.le.right(1n, 5n+id), h)))

# The places of the entries
# -------------------------

def skip(+n: Nat, +a: Nat) -> {Nat.add(n, 2n+a) == 2n+Nat.add(n, a) : Nat}:
  Equal.trans(Nat, Nat.add(n, 2n+a), 1n+Nat.add(n, 1n+a), 2n+Nat.add(n, a), K.add.succ(n, 1n+a), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add.succ(n, a)))

# LEMMA
def frees(ws: Lv.Ones(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +a: Nat, +h: Gc.Le(Nat.add(Nat.double(List.length(&2, Lv.One, ws)), a), Total(q))) -> Lv.Frees.at(ws, v, a):
  match ws:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      +n = Nat.double(List.length(&2, Lv.One, rest))
      (two(v, q, fq, pg, a, K.le.trans(1n+a, 2n+Nat.add(n, a), Total(q), K.le.trans(a, Nat.add(n, a), 1n+Nat.add(n, a), K.le.right(n, a), K.le.right(1n, Nat.add(n, a))), h)),
        (two(v, q, fq, pg, 1n+a, K.le.trans(2n+a, 2n+Nat.add(n, a), Total(q), K.le.right(n, a), h)), frees(rest, v, q, fq, pg, 2n+a, (%Equal.sym(Nat, Nat.add(n, 2n+a), 2n+Nat.add(n, a), skip(n, a)) : Gc.Le(_, Total(q)); h))))

# The entries
# -----------

# as ws, but for the frames
def Like(ws: Lv.Ones(), us: Lv.Ones()) -> Data:
  match ws us:
    case Nil{} Nil{}:
      Unit
    case Con{Lv.One{_, _, r, p}, xs} Con{Lv.One{_, _, +s, +q}, ys}:
      Gc.And(Gc.And({r == s : U32}, {p == q : U32}), Like(xs, ys))
    case _ _:
      Empty

def Given(+ws: Lv.Ones(), +v: Mm.Buffers, +two: Nat, +i: Nat, +a: Nat) -> Data:
  Hp.Ex(Lv.Ones(), us => Gc.And(Gc.And(Like(ws, us), {List.length(&2, Lv.One, us) == List.length(&2, Lv.One, ws) : Nat}), Gc.And(Lv.Entries.at(us, v, two, i), Lv.Frames.at(us, v, a))))

def ones.one(+l0: U32, +h0: U32, +r: U32, +p: U32, +ws: Lv.Ones(), +v: Mm.Buffers, +two: Nat, +i: Nat, +a: Nat, f: Lv.Free.at(v, a), e: Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, i)), r), S.Link.is(v, two, Gr.U(Nat.add(65n, i)), p)), h: Given(ws, v, two, 2n+i, 1n+a)) -> Given(Con{Lv.One{l0, h0, r, p}, ws}, v, two, i, a):
  match f h:
    case Tuple{Tuple{+l, hl}, Tuple{+k, hk}} Tuple{+us, Tuple{Tuple{lk, n}, Tuple{en, fr}}}:
      (Con{Lv.One{l, k, r, p}, us}, (((({==}, {==}), lk), Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Lv.One, us), List.length(&2, Lv.One, ws), n)), ((e, en), ((hl, hk), fr))))

# LEMMA
def ones(ws: Lv.Ones(), +v: Mm.Buffers, +two0: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +i: Nat, +a: Nat, e: Lv.Entries.at(ws, v, two0, i), +h: Gc.Le(Nat.add(List.length(&2, Lv.One, ws), a), Total(q))) -> Given(ws, v, two0, i, a):
  match ws e:
    case Nil{} _:
      (Nil{}, ((Unit{}, {==}), (Unit{}, Unit{})))
    case Con{Lv.One{+l0, +h0, +r, +p}, +rest} Tuple{b, more}:
      +n = List.length(&2, Lv.One, rest)
      ones.one(l0, h0, r, p, rest, v, two0, i, a, two(v, q, fq, pg, a, K.le.trans(1n+a, 1n+Nat.add(n, a), Total(q), K.le.right(n, a), h)), b, ones(rest, v, two0, q, fq, pg, 2n+i, 1n+a, more, (%Equal.sym(Nat, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add.succ(n, a)) : Gc.Le(_, Total(q)); h)))

# What the host does between two turns leaves the words that a turn reads
# ======================================================================
#
# For First.law (./lanes_first_part_law.bend). Between two turns the host may put more memory (Move of ./lanes_part_grow.bend).
#
# LEMMA word: it leaves each word of control that a turn may read, but the count of the pages.
# LEMMA ref: an operand that the program may load has the same word behind it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_follow.bend as Fo
import ./lanes_hops_ends.bend as He
import ./lanes_now.bend as N
import ./lanes_part_grow.bend as Pg
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The number of a word
# --------------------

def to.at(+i: Nat, +f: Yes(Nm.fits(Nms.n31(), i))) -> {U32.to_nat(Ls.At(i)) == Nat.double(i) : Nat}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.to_nat(_) == Nat.double(i) : Nat}
  %Nm.u32.from(Nat.double(i)) : {U32.to_nat(_) == Nat.double(i) : Nat}
  U321.to.from(Nat.double(i), Q.fits.double(i, Nms.n31(), f))

def to.next(+i: Nat, +f: Yes(Nm.fits(Nms.n31(), i))) -> {U32.to_nat(U32.add(Ls.At(i), 1)) == 1n+Nat.double(i) : Nat}:
  %Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), Ls.at.next.u(i)) : {U32.to_nat(_) == 1n+Nat.double(i) : Nat}
  %Nm.u32.from(1n+Nat.double(i)) : {U32.to_nat(_) == 1n+Nat.double(i) : Nat}
  U321.to.from(1n+Nat.double(i), Q.fits.bit(True{}, i, Nms.n31(), f))

def at.six(+i: Nat, +f: Yes(Nm.fits(Nms.n31(), i)), +g: Gc.Le(6n, i)) -> Gc.Le(11n, U32.to_nat(Ls.At(i))):
  %Equal.sym(Nat, U32.to_nat(Ls.At(i)), Nat.double(i), to.at(i, f)) : Gc.Le(11n, _)
  Li.le([i], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}, Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{11n}, Li.E.d{Li.E.v{0n}}, (g, (g, Unit{})), {==})

def next.six(+i: Nat, +f: Yes(Nm.fits(Nms.n31(), i)), +g: Gc.Le(6n, i)) -> Gc.Le(11n, U32.to_nat(U32.add(Ls.At(i), 1))):
  %Equal.sym(Nat, U32.to_nat(U32.add(Ls.At(i), 1)), 1n+Nat.double(i), to.next(i, f)) : Gc.Le(11n, _)
  Li.le([i], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}, Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{11n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (g, (g, Unit{})), {==})

# A word of control
# -----------------

def mid35(+v: Mm.Buffers, +w: Mm.Buffers, h: Pg.Mid(v, w)) -> {Me.Read(w, 0, 35) == Me.Read(v, 0, 35) : Mu()}:
  (a, _) = h
  a

def mid36(+v: Mm.Buffers, +w: Mm.Buffers, h: Pg.Mid(v, w)) -> {Me.Read(w, 0, 36) == Me.Read(v, 0, 36) : Mu()}:
  (_, (a, _)) = h
  a

def mid37(+v: Mm.Buffers, +w: Mm.Buffers, h: Pg.Mid(v, w)) -> {Me.Read(w, 0, 37) == Me.Read(v, 0, 37) : Mu()}:
  (_, (_, a)) = h
  a

def mid(m: Nat, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +o: U32, +x: U32, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), +ne: {U32.is_eq(34, o) == False{} : Bool}, +e: {U32.from_nat(Nat.add(34n, m)) == o : U32}, +t: {Nat.add(34n, m) == U32.to_nat(o) : Nat}, +r: {Me.Read(v, 0, o) == Some{x} : Mu()}) -> {Me.Read(w, 0, o) == Some{x} : Mu()}:
  match m:
    case 0n:
      K.ff({Me.Read(w, 0, o) == Some{x} : Mu()}, Equal.sym(Bool, True{}, False{}, (%Equal.sym(U32, U32.from_nat(34n), o, e) : {U32.is_eq(34, _) == False{} : Bool}; ne)))
    case 1n:
      Equal.trans(Mu(), Me.Read(w, 0, o), Me.Read(v, 0, o), Some{x}, (%e : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu()}; mid35(v, w, Pg.keep.mid(two, v, w, Pg.puts.of(two, v, w, h)))), r)
    case 2n:
      Equal.trans(Mu(), Me.Read(w, 0, o), Me.Read(v, 0, o), Some{x}, (%e : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu()}; mid36(v, w, Pg.keep.mid(two, v, w, Pg.puts.of(two, v, w, h)))), r)
    case 3n:
      Equal.trans(Mu(), Me.Read(w, 0, o), Me.Read(v, 0, o), Some{x}, (%e : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu()}; mid37(v, w, Pg.keep.mid(two, v, w, Pg.puts.of(two, v, w, h)))), r)
    case 4n:
      Equal.trans(Mu(), Me.Read(w, 0, o), Me.Read(v, 0, o), Some{x}, (%e : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu()}; Pg.same38(v, w, Pg.arrays(two, v, w, h))), r)
    case 1n+1n+1n+1n+1n++q:
      Pg.keep.high(two, v, w, o, x, Pg.puts.of(two, v, w, h), s, (%t : Gc.Le(39n, _); K.le.add(39n, q)), r)

def not.less(l: Nat, w: Nat, h: {Nat.is_lt(l, w) == False{} : Bool}) -> Li.Le(w, l):
  match l w h:
    case +a 0n _:
      K.le.of_zero(a)
    case 0n 1n+(+c) h:
      K.ft(Li.Le(1n+c, 0n), h)
    case 1n+(+a) 1n+(+c) h:
      not.less(a, c, h)

def split(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +o: U32, +x: U32, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), +ne: {U32.is_eq(34, o) == False{} : Bool}, +r: {Me.Read(v, 0, o) == Some{x} : Mu()}, d: Li.D(34n, U32.to_nat(o))) -> {Me.Read(w, 0, o) == Some{x} : Mu()}:
  (+m, +t) = d
  mid(m, two, v, w, o, x, h, s, ne, (%Equal.sym(Nat, Nat.add(34n, m), U32.to_nat(o), t) : {U32.from_nat(_) == o : U32}; Na.from.to(o)), t, r)

def word.of(b: Bool, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +o: U32, +x: U32, +e: {Nat.is_lt(U32.to_nat(o), 34n) == b : Bool}, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), +g: Gc.Le(11n, U32.to_nat(o)), +ne: {U32.is_eq(34, o) == False{} : Bool}, +r: {Me.Read(v, 0, o) == Some{x} : Mu()}) -> {Me.Read(w, 0, o) == Some{x} : Mu()}:
  match b:
    case True{}:
      Pg.keep.low(two, v, w, o, x, Pg.puts.of(two, v, w, h), g, e, r)
    case False{}:
      split(two, v, w, o, x, h, s, ne, r, Li.d.of(34n, U32.to_nat(o), not.less(U32.to_nat(o), 34n, e)))

# LEMMA
def word(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +o: U32, +x: U32, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), +g: Gc.Le(11n, U32.to_nat(o)), +ne: {U32.is_eq(34, o) == False{} : Bool}, +r: {Me.Read(v, 0, o) == Some{x} : Mu()}) -> {Me.Read(w, 0, o) == Some{x} : Mu()}:
  word.of(Nat.is_lt(U32.to_nat(o), 34n), two, v, w, o, x, {==}, h, s, g, ne, r)

# The words that the program may load
# -----------------------------------

def not.of(a: Bool, h: Yes(Bool.not(a))) -> {a == False{} : Bool}:
  match a h:
    case False{} _:
      {==}
    case True{} h0:
      Equal.sym(Bool, False{}, True{}, h0)

def no.count(+t: U32, +i: U32, h: Yes(My.Reads.in(t, i))) -> {U32.is_eq(34, i) == False{} : Bool}:
  +a = {K.and.l(My.Reads(i), My.Under(t, i), h) : Yes(My.Reads(i))}
  +b = {K.and.r(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.and(Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.and(Bool.not(U32.is_eq(34, i)), Bool.not(U32.is_eq(38, i)))), a) : Yes(Bool.and(Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.and(Bool.not(U32.is_eq(34, i)), Bool.not(U32.is_eq(38, i)))))}
  +c = {K.and.r(Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.and(Bool.not(U32.is_eq(34, i)), Bool.not(U32.is_eq(38, i))), b) : Yes(Bool.and(Bool.not(U32.is_eq(34, i)), Bool.not(U32.is_eq(38, i))))}
  not.of(U32.is_eq(34, i), K.and.l(Bool.not(U32.is_eq(34, i)), Bool.not(U32.is_eq(38, i)), c))

def one(+t: U32, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), +i: Nat, +x: U32, +f: Yes(Nm.fits(Nms.n31(), i)), +g: Gc.Le(6n, i), +l: Yes(My.Loads.in(t, Ls.At(i))), r: {Me.Read(v, 0, Ls.At(i)) == Some{x} : Mu()}) -> {Me.Read(w, 0, Ls.At(i)) == Some{x} : Mu()}:
  word(two, v, w, Ls.At(i), x, h, s, at.six(i, f, g), no.count(t, Ls.At(i), K.and.l(My.Reads.in(t, Ls.At(i)), My.Reads.in(t, U32.add(Ls.At(i), 1)), l)), r)

# LEMMA
def slot(+t: U32, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), +i: Nat, +lo: U32, +hi: U32, +f: Yes(Nm.fits(Nms.n31(), i)), +g: Gc.Le(6n, i), +l: Yes(My.Loads.in(t, Ls.At(i))), r: W.Holds(v, 0, Ls.At(i), lo, hi)) -> W.Holds(w, 0, Ls.At(i), lo, hi):
  (a, b) = r
  (one(t, two, v, w, h, s, i, lo, f, g, l, a), word(two, v, w, U32.add(Ls.At(i), 1), hi, h, s, next.six(i, f, g), no.count(t, U32.add(Ls.At(i), 1), K.and.r(My.Reads.in(t, Ls.At(i)), My.Reads.in(t, U32.add(Ls.At(i), 1)), l)), b))

def value(+t: U32, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), r: Cd.Ref, +n: Lr.Nums, +lo: U32, +hi: U32, +fp: Nat, x: Ct.RefVal(t, r, n, lo, hi, v, fp)) -> Ct.RefVal(t, r, n, lo, hi, w, fp):
  match r x:
    case Cd.Ref.local{+j} Tuple{+f, Tuple{Tuple{+g, +l}, a}}:
      (f, ((g, l), slot(t, two, v, w, h, s, Nat.add(j, fp), lo, hi, f, g, l, a)))
    case Cd.Ref.const{_, _} x0:
      x0
    case Cd.Ref.cell{+j, +k} Tuple{+p, Tuple{+f, Tuple{Tuple{+g, +l}, Tuple{b, Tuple{a, c}}}}}:
      (p, (f, ((g, l), (b, (one(t, two, v, w, h, s, Nat.add(j, fp), p, f, g, l, a), He.long(v, w, Pg.long(two, v, w, Pg.puts.of(two, v, w, h)), U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi, c))))))
    case Cd.Ref.reg{+i} Tuple{+f, Tuple{Tuple{+g, +l}, a}}:
      (f, ((g, l), slot(t, two, v, w, h, s, U32.to_nat(i), lo, hi, f, g, l, a)))
    case Cd.Ref.any{} x0:
      x0

# LEMMA
def ref(+t: U32, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), +r: Cd.Ref, +n: Lr.Nums, +x: Nt.Wd, +fp: Nat, y: Ct.RefHolds(t, r, n, x, v, fp)) -> Ct.RefHolds(t, r, n, x, w, fp):
  (+lo, (+hi, (e, a))) = y
  (lo, (hi, (e, value(t, two, v, w, h, s, r, n, lo, hi, fp, a))))

# A helper that asks for pages: two steps of its walk
# ===================================================
#
# LEMMA steps: in the turn of ../../Machine/proofs/asks_turn.bend the lane leaves the words 4 and 5 of its slice 0. For its walk (lanes_now.bend) this is a turn of the machine, which asks (Turned), and an answer of the host, which gives
# nothing (Break.puts). Both come to the same place, one instruction further.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_twin.bend as Pt
import ../../Machine/proofs/sure.bend as Su
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/asks_turn.bend as At
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# Words
# -----

# what the machine writes, w, and what the lane writes, u. x and y: the request
type Both is Data:
  Both{x: U32, y: U32, a3: Mm.Buffers, a4: Mm.Buffers, w: Mm.Buffers, u5: Mm.Buffers, u: Mm.Buffers}

def Both.is(+v: Mm.Buffers, b: Both) -> Data:
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      Gc.And(Gc.And(At.Writes(v, 3, x, a3), Gc.And(At.Writes(a3, 4, y, a4), At.Writes(a4, 0, 4, w))), Gc.And(At.Writes(v, 4, 0, u5), At.Writes(u5, 5, 0, u)))

def Both.w(b: Both) -> Mm.Buffers:
  match b:
    case Both{_, _, _, _, w, _, _}:
      w

def Both.u(b: Both) -> Mm.Buffers:
  match b:
    case Both{_, _, _, _, _, _, u}:
      u

def far(+q: Nat, +y: Nat, +f: Pc.Fits(Nat.add(6n, q)), +fy: Pc.Fits(y), ne: {Nat.is_eq(Nat.add(6n, q), y) == False{} : Bool}) -> {W.Apart(0, Gr.U(y), 0, Gr.U(Nat.add(6n, q))) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Gr.U(Nat.add(6n, q)), Gr.U(y)), False{}, Su.other.word(Nat.add(6n, q), y, f, fy, ne)) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}
  {==}

# the word 6 + q is the same in both
def word(+v: Mm.Buffers, b: Both, +q: Nat, +f: Pc.Fits(Nat.add(6n, q)), h: Both.is(v, b)) -> {Me.Read(Both.w(b), 0, Gr.U(Nat.add(6n, q))) == Me.Read(Both.u(b), 0, Gr.U(Nat.add(6n, q))) : Mu()}:
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      ((+w3, (+w4, +w0)), (+z4, +z5)) = h
      +j = Gr.U(Nat.add(6n, q))
      +l = Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(a4, 0, j), Me.Read(v, 0, j), W.other(a4, 0, 0, 4, w, 0, j, w0, far(q, 0n, f, {==}, {==})),
        Equal.trans(Mu(), Me.Read(a4, 0, j), Me.Read(a3, 0, j), Me.Read(v, 0, j), W.other(a3, 0, 4, y, a4, 0, j, w4, far(q, 4n, f, {==}, {==})), W.other(v, 0, 3, x, a3, 0, j, w3, far(q, 3n, f, {==}, {==}))))
      +r = Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(u5, 0, j), Me.Read(v, 0, j), W.other(u5, 0, 5, 0, u, 0, j, z5, far(q, 5n, f, {==}, {==})), W.other(v, 0, 4, 0, u5, 0, j, z4, far(q, 4n, f, {==}, {==})))
      Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(v, 0, j), Me.Read(u, 0, j), l, Equal.sym(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, j), r))

def less(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> Li.Le(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      less(p, q, h)

# n of the m words from 6 + q on
def words(n: Nat, +m: Nat, +v: Mm.Buffers, +b: Both, +q: Nat, +f: Pc.Fits(Nat.add(Nat.add(6n, q), m)), +le: Li.Le(n, m), +h: Both.is(v, b)) -> S.Words.both(n, Both.w(b), 0, Nat.add(6n, q), Both.u(b), 0, Nat.add(6n, q)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (word(v, b, Nat.add(q, p), Pt.fits.at(m, Nat.add(6n, q), p, f, le), h), words(p, m, v, b, q, f, less(p, m, le), h))

def refl(a: Nat) -> Li.Le(a, a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      refl(p)

# The other buffers
# -----------------

def buffer.of(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, h: W.Changed(m, 0, i, x, m2)) -> {Mm.Buffers.at(m2, c) == Mm.Buffers.at(m, c) : MB()}:
  (+d, (_, (_, e))) = h
  %e : {Mm.Buffers.at(_, c) == Mm.Buffers.at(m, c) : MB()}
  W.with.other(m, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, n)

def buffer(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, h: At.Writes(m, i, x, m2)) -> {Mm.Buffers.at(m2, c) == Mm.Buffers.at(m, c) : MB()}:
  buffer.of(m, i, x, m2, c, n, W.changed(m, 0, i, x, m2, h))

def buffers(+v: Mm.Buffers, b: Both, +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, h: Both.is(v, b)) -> Gc.And({Mm.Buffers.at(Both.w(b), c) == Mm.Buffers.at(v, c) : MB()}, {Mm.Buffers.at(Both.u(b), c) == Mm.Buffers.at(v, c) : MB()}):
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      ((+w3, (+w4, +w0)), (+z4, +z5)) = h
      (Equal.trans(MB(), Mm.Buffers.at(w, c), Mm.Buffers.at(a4, c), Mm.Buffers.at(v, c), buffer(a4, 0, 4, w, c, n, w0),
        Equal.trans(MB(), Mm.Buffers.at(a4, c), Mm.Buffers.at(a3, c), Mm.Buffers.at(v, c), buffer(a3, 4, y, a4, c, n, w4), buffer(v, 3, x, a3, c, n, w3))),
        Equal.trans(MB(), Mm.Buffers.at(u, c), Mm.Buffers.at(u5, c), Mm.Buffers.at(v, c), buffer(u5, 5, 0, u, c, n, z5), buffer(v, 4, 0, u5, c, n, z4)))

def meet(+w: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, h: Gc.And({Mm.Buffers.at(w, c) == Mm.Buffers.at(v, c) : MB()}, {Mm.Buffers.at(u, c) == Mm.Buffers.at(v, c) : MB()})) -> {Mm.Buffers.at(w, c) == Mm.Buffers.at(u, c) : MB()}:
  (+a, +b) = h
  Equal.trans(MB(), Mm.Buffers.at(w, c), Mm.Buffers.at(v, c), Mm.Buffers.at(u, c), a, Equal.sym(MB(), Mm.Buffers.at(u, c), Mm.Buffers.at(v, c), b))

def alike(n: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +c: U32, +e: {Mm.Buffers.at(w, c) == Mm.Buffers.at(u, c) : MB()}) -> S.Words.both(n, w, c, 0n, u, c, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Equal.cong(MB(), Mu(), d => W.Read.at(d, Gr.U(p)), Mm.Buffers.at(w, c), Mm.Buffers.at(u, c), e), alike(p, w, u, c, e))

def longer(+w: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +n: U32, +s: {W.Size(v, c) == Some{n} : Mu()}, +h: Gc.And({Mm.Buffers.at(w, c) == Mm.Buffers.at(v, c) : MB()}, {Mm.Buffers.at(u, c) == Mm.Buffers.at(v, c) : MB()})) -> N.Longer(w, u, c):
  +e = K.p2.fst({Mm.Buffers.at(w, c) == Mm.Buffers.at(v, c) : MB()}, {Mm.Buffers.at(u, c) == Mm.Buffers.at(v, c) : MB()}, h)
  (n, (Equal.trans(Mu(), W.Size(w, c), W.Size(v, c), Some{n}, Equal.cong(MB(), Mu(), d => W.Size.of(d), Mm.Buffers.at(w, c), Mm.Buffers.at(v, c), e), s), alike(U32.to_nat(n), w, u, c, meet(w, u, v, c, h))))

# The answer
# ----------

def zero(+v: Mm.Buffers, b: Both, +z: S.Control.is(v, 0, 0), h: Both.is(v, b)) -> S.Control.is(Both.u(b), 0, 0):
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      (_, (+z4, +z5)) = h
      Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(u5, 0, 0), Some{0}, W.other(u5, 0, 5, 0, u, 0, 0, z5, {==}), Equal.trans(Mu(), Me.Read(u5, 0, 0), Me.Read(v, 0, 0), Some{0}, W.other(v, 0, 4, 0, u5, 0, 0, z4, {==}), z))

def four(+v: Mm.Buffers, b: Both, h: Both.is(v, b)) -> S.Control.is(Both.w(b), 0, 4):
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      ((_, (_, w0)), _) = h
      W.there(a4, 0, 0, 4, w, w0)

def size.of(+v: Mm.Buffers, +n: U32, h: N.Pages.are(v, 1, n)) -> {W.Size(v, 1) == Some{U32.mul(n, 16384)} : Mu()}:
  (_, e) = h
  e

def meet.back(+w: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, h: Gc.And({Mm.Buffers.at(w, c) == Mm.Buffers.at(v, c) : MB()}, {Mm.Buffers.at(u, c) == Mm.Buffers.at(v, c) : MB()})) -> {Mm.Buffers.at(u, c) == Mm.Buffers.at(w, c) : MB()}:
  (a, b) = h
  Equal.trans(MB(), Mm.Buffers.at(u, c), Mm.Buffers.at(v, c), Mm.Buffers.at(w, c), b, Equal.sym(MB(), Mm.Buffers.at(w, c), Mm.Buffers.at(v, c), a))

def are.at(+w: Mm.Buffers, +v: Mm.Buffers, +n: U32, e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : MB()}, h: N.Pages.are(v, 1, n)) -> N.Pages.are(w, 1, n):
  (l, s) = h
  (l, Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), Some{U32.mul(n, 16384)}, Equal.cong(MB(), Mu(), d => W.Size.of(d), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), e), s))

def refl.u(+n: U32) -> {U32.is_le(n, n) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(n, n), Nat.is_le(U32.to_nat(n), U32.to_nat(n)), True{}, Na.le.to(n, n), K.le.refl(U32.to_nat(n)))

# the memory is as it was
def known(+w: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +n: U32, +s: N.Pages.are(v, 1, n), h: Gc.And({Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : MB()}, {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : MB()})) -> N.Pages.known(w, u):
  (a, b) = h
  (n, (n, ((are.at(w, v, n, a, s), are.at(u, v, n, b, s)), (refl.u(n), Inl{{==}}))))

def five(+v: Mm.Buffers, b: Both, h: Both.is(v, b)) -> S.Control.is(Both.u(b), 5, 0):
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      (_, (_, z5)) = h
      W.there(u5, 0, 5, 0, u, z5)

def nothing(+v: Mm.Buffers, b: Both, h: Both.is(v, b)) -> S.Control.is(Both.u(b), 4, 0):
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      (_, (z4, z5)) = h
      Equal.trans(Mu(), Me.Read(u, 0, 4), Me.Read(u5, 0, 4), Some{0}, W.other(u5, 0, 5, 0, u, 0, 4, z5, {==}), W.there(v, 0, 4, 0, u5, z4))

def both.size(+v: Mm.Buffers, +i: U32, b: Both, h: Both.is(v, b)) -> N.Size.stays(Both.w(b), Both.u(b), i):
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      ((w3, (w4, w0)), (z4, z5)) = h
      +e1 = {Equal.trans(Mu(), W.Size(w, i), W.Size(a4, i), W.Size(v, i), W.size(a4, 0, 0, 4, w, i, w0), Equal.trans(Mu(), W.Size(a4, i), W.Size(a3, i), W.Size(v, i), W.size(a3, 0, 4, y, a4, i, w4), W.size(v, 0, 3, x, a3, i, w3))) : {W.Size(w, i) == W.Size(v, i) : Mu()}}
      Equal.trans(Mu(), W.Size(u, i), W.Size(v, i), W.Size(w, i), Equal.trans(Mu(), W.Size(u, i), W.Size(u5, i), W.Size(v, i), W.size(u5, 0, 5, 0, u, i, z5), W.size(v, 0, 4, 0, u5, i, z4)), Equal.sym(Mu(), W.Size(w, i), W.Size(v, i), e1))

# LEMMA. n1: how many pages the memory has, n2: the length of the arrays. The host gives nothing
def answer(+two: Nat, +v: Mm.Buffers, +b: Both, +n1: U32, +n2: U32, +fits: Pc.Fits(Sl.Slice.size(two)), +z: S.Control.is(v, 0, 0), +s1: N.Pages.are(v, 1, n1), +s2: {W.Size(v, 2) == Some{n2} : Mu()}, +h: Both.is(v, b)) -> N.Break.puts(Both.w(b), Both.u(b), two):
  +w = Both.w(b)
  +u = Both.u(b)
  +r = Nat.sub(Sl.Slice.size(two), 39n)
  ((zero(v, b, z, h), (words(23n, 23n, v, b, 5n, {==}, {==}, h), ((Inr{(five(v, b, h), Inr{(nothing(v, b, h), (meet.back(w, u, v, 1, buffers(v, b, 1, {==}, h)), meet.back(w, u, v, 2, buffers(v, b, 2, {==}, h))))})}, known(w, u, v, n1, s1, buffers(v, b, 1, {==}, h))), (Inr{four(v, b, h)}, (words(3n, 3n, v, b, 29n, {==}, {==}, h), (words(r, r, v, b, 33n, fits, refl(r), h),
    (Inl{Equal.sym(Mu(), Me.Read(w, 0, 34), Me.Read(u, 0, 34), word(v, b, 28n, {==}, h))}, (Inl{Equal.sym(Mu(), Me.Read(w, 0, 38), Me.Read(u, 0, 38), word(v, b, 32n, {==}, h))},
      (longer(w, u, v, 1, U32.mul(n1, 16384), size.of(v, n1, s1), buffers(v, b, 1, {==}, h)), (longer(w, u, v, 2, n2, s2, buffers(v, b, 2, {==}, h)), Equal.sym(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), meet(w, u, v, 3, buffers(v, b, 3, {==}, h))))))))))))), (Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nm.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(u, 2), Mm.Buffers.at(w, 2), meet.back(w, u, v, 2, buffers(v, b, 2, {==}, h))), both.size(v, 0, b, h)))

# the word 1 is the same in both
def one(+v: Mm.Buffers, b: Both, h: Both.is(v, b)) -> N.Word.stays(Both.w(b), Both.u(b), 1):
  match b:
    case Both{+x, +y, +a3, +a4, +w, +u5, +u}:
      ((+w3, (+w4, +w0)), (+z4, +z5)) = h
      +l = Equal.trans(Mu(), Me.Read(w, 0, 1), Me.Read(a4, 0, 1), Me.Read(v, 0, 1), W.other(a4, 0, 0, 4, w, 0, 1, w0, {==}),
        Equal.trans(Mu(), Me.Read(a4, 0, 1), Me.Read(a3, 0, 1), Me.Read(v, 0, 1), W.other(a3, 0, 4, y, a4, 0, 1, w4, {==}), W.other(v, 0, 3, x, a3, 0, 1, w3, {==})))
      +r = Equal.trans(Mu(), Me.Read(u, 0, 1), Me.Read(u5, 0, 1), Me.Read(v, 0, 1), W.other(u5, 0, 5, 0, u, 0, 1, z5, {==}), W.other(v, 0, 4, 0, u5, 0, 1, z4, {==}))
      Equal.trans(Mu(), Me.Read(u, 0, 1), Me.Read(v, 0, 1), Me.Read(w, 0, 1), r, Equal.sym(Mu(), Me.Read(w, 0, 1), Me.Read(v, 0, 1), l))

# the answer is the one that a helper gets (Served of lanes_now.bend, for each lane but the first one)
def served(+v: Mm.Buffers, +b: Both, +h: Both.is(v, b)) -> N.Served(1n, Both.w(b), Both.u(b)):
  +w = Both.w(b)
  +u = Both.u(b)
  ((one(v, b, h), five(v, b, h)), (Inr{(nothing(v, b, h), five(v, b, h))}, (Equal.sym(Mu(), Me.Read(w, 0, 34), Me.Read(u, 0, 34), word(v, b, 28n, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 38), Me.Read(u, 0, 38), word(v, b, 32n, {==}, h)), both.size(v, 2, b, h)))))

# Both ends are at the same place
# -------------------------------

# the machine at the instruction after the one of c
def Then(c: S.Cpu, +nx: U32) -> S.Cpu:
  match c:
    case S.Cpu{_, +fp, +alt, +sp, +acc}:
      S.Cpu{nx, fp, alt, sp, acc}

def keeps(+vs: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +ys: Gt.Vars(), +nx: U32, +le: U32, +j: U32, +x: U32, +k: Ts.Yes(Ts.Code.keeps(Ks.Turn.head(), j)), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +y: {Me.At(U32, ys, j, 0) == Me.At(U32, xs, j, 0) : Mu()},
  +p: {U32.is_eq(Ma.Pc(), j) == False{} : Bool}, +m: {U32.is_eq(Ma.Left(), j) == False{} : Bool}, +r: {U32.is_eq(Ma.Run(), j) == False{} : Bool}, a: S.Vars.has(vs, j, x)) -> S.Vars.has(At.Last(ys, nx, le), j, x):
  Equal.trans(Mu(), Me.At(U32, At.Last(ys, nx, le), j, 0), Me.At(U32, ys, j, 0), Some{x}, At.stays(ys, nx, le, j, p, m, r),
    Equal.trans(Mu(), Me.At(U32, ys, j, 0), Me.At(U32, xs, j, 0), Some{x}, y, Equal.trans(Mu(), Me.At(U32, xs, j, 0), Me.At(U32, vs, j, 0), Some{x}, Ts.stays(Ks.Turn.head(), 0, 0, j, vs, v, Me.St{xs, v}, k, h), a)))

def lane.at(+vs: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +nx: U32, +le: U32, c: S.Cpu, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), a: S.Vars.cpu(vs, c)) -> S.Vars.cpu(At.Last(xs, nx, le), Then(c, nx)):
  match c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      (+a1, (+a2, (+a3, (+a4, +a5)))) = a
      (At.next(xs, nx, le, pc, Equal.trans(Mu(), Me.At(U32, xs, Ma.Pc(), 0), Me.At(U32, vs, Ma.Pc(), 0), Some{pc}, Ts.stays(Ks.Turn.head(), 0, 0, Ma.Pc(), vs, v, Me.St{xs, v}, {==}, h), a1)),
        (keeps(vs, v, xs, xs, nx, le, Ma.Fp(), fp, {==}, h, {==}, {==}, {==}, {==}, a2), (keeps(vs, v, xs, xs, nx, le, Ma.Alt(), alt, {==}, h, {==}, {==}, {==}, {==}, a3),
          (keeps(vs, v, xs, xs, nx, le, Ma.Sp(), sp, {==}, h, {==}, {==}, {==}, {==}, a4), keeps(vs, v, xs, xs, nx, le, Ma.Acc(), acc, {==}, h, {==}, {==}, {==}, {==}, a5)))))

def machine.at(+vs: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +nx: U32, +le: U32, c: S.Cpu, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), a: S.Vars.cpu(vs, c)) -> S.Vars.cpu(At.Last(At.Stopped(xs), nx, le), Then(c, nx)):
  match c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      (+a1, (+a2, (+a3, (+a4, +a5)))) = a
      +ys = At.Stopped(xs)
      (At.next(ys, nx, le, pc, Equal.trans(Mu(), Me.At(U32, ys, Ma.Pc(), 0), Me.At(U32, xs, Ma.Pc(), 0), Some{pc}, Le.with.other(xs, Ma.Run(), Ma.Pc(), 0, 0, {==}),
          Equal.trans(Mu(), Me.At(U32, xs, Ma.Pc(), 0), Me.At(U32, vs, Ma.Pc(), 0), Some{pc}, Ts.stays(Ks.Turn.head(), 0, 0, Ma.Pc(), vs, v, Me.St{xs, v}, {==}, h), a1))),
        (keeps(vs, v, xs, ys, nx, le, Ma.Fp(), fp, {==}, h, Le.with.other(xs, Ma.Run(), Ma.Fp(), 0, 0, {==}), {==}, {==}, {==}, a2), (keeps(vs, v, xs, ys, nx, le, Ma.Alt(), alt, {==}, h, Le.with.other(xs, Ma.Run(), Ma.Alt(), 0, 0, {==}), {==}, {==}, {==}, a3),
          (keeps(vs, v, xs, ys, nx, le, Ma.Sp(), sp, {==}, h, Le.with.other(xs, Ma.Run(), Ma.Sp(), 0, 0, {==}), {==}, {==}, {==}, a4), keeps(vs, v, xs, ys, nx, le, Ma.Acc(), acc, {==}, h, Le.with.other(xs, Ma.Run(), Ma.Acc(), 0, 0, {==}), {==}, {==}, {==}, a5)))))

# The two steps
# -------------

def Asked(+v: Mm.Buffers, +x: U32, +y: U32) -> Data:
  Hp.Ex(Mm.Buffers, a3 => Hp.Ex(Mm.Buffers, a4 => Hp.Ex(Mm.Buffers, w => Hp.Ex(Mm.Buffers, u5 => Hp.Ex(Mm.Buffers, u => Both.is(v, Both{x, y, a3, a4, w, u5, u}))))))

def asked.u(+v: Mm.Buffers, +x: U32, +y: U32, +a3: Mm.Buffers, +a4: Mm.Buffers, +w: Mm.Buffers, +w3: At.Writes(v, 3, x, a3), +w4: At.Writes(a3, 4, y, a4), +w0: At.Writes(a4, 0, 4, w), +u5: Mm.Buffers, +z4: At.Writes(v, 4, 0, u5), h: W.Can(u5, 0, 5, 0)) -> Asked(v, x, y):
  (+u, z5) = h
  (a3, (a4, (w, (u5, (u, ((w3, (w4, w0)), (z4, z5)))))))

def asked.u5(+v: Mm.Buffers, +x: U32, +y: U32, +i5: W.In(v, 0, 5), +a3: Mm.Buffers, +a4: Mm.Buffers, +w: Mm.Buffers, +w3: At.Writes(v, 3, x, a3), +w4: At.Writes(a3, 4, y, a4), +w0: At.Writes(a4, 0, 4, w), h: W.Can(v, 0, 4, 0)) -> Asked(v, x, y):
  (+u5, +z4) = h
  asked.u(v, x, y, a3, a4, w, w3, w4, w0, u5, z4, W.can(u5, 0, 5, 0, W.in.move(v, u5, 0, 5, W.size(v, 0, 4, 0, u5, 0, z4), i5)))

def asked.w(+v: Mm.Buffers, +x: U32, +y: U32, +i4: W.In(v, 0, 4), +i5: W.In(v, 0, 5), +a3: Mm.Buffers, +a4: Mm.Buffers, +w3: At.Writes(v, 3, x, a3), +w4: At.Writes(a3, 4, y, a4), h: W.Can(a4, 0, 0, 4)) -> Asked(v, x, y):
  (+w, +w0) = h
  asked.u5(v, x, y, i5, a3, a4, w, w3, w4, w0, W.can(v, 0, 4, 0, i4))

def asked.a4(+v: Mm.Buffers, +x: U32, +y: U32, +i0: W.In(v, 0, 0), +i4: W.In(v, 0, 4), +i5: W.In(v, 0, 5), +a3: Mm.Buffers, +w3: At.Writes(v, 3, x, a3), h: W.Can(a3, 0, 4, y)) -> Asked(v, x, y):
  (+a4, +w4) = h
  asked.w(v, x, y, i4, i5, a3, a4, w3, w4, W.can(a4, 0, 0, 4, W.in.move(a3, a4, 0, 0, W.size(a3, 0, 4, y, a4, 0, w4), W.in.move(v, a3, 0, 0, W.size(v, 0, 3, x, a3, 0, w3), i0))))

def asked.a3(+v: Mm.Buffers, +x: U32, +y: U32, +i0: W.In(v, 0, 0), +i4: W.In(v, 0, 4), +i5: W.In(v, 0, 5), h: W.Can(v, 0, 3, x)) -> Asked(v, x, y):
  (+a3, +w3) = h
  asked.a4(v, x, y, i0, i4, i5, a3, w3, W.can(a3, 0, 4, y, W.in.move(v, a3, 0, 4, W.size(v, 0, 3, x, a3, 0, w3), i4)))

# the lane goes from vs and v to ls and u in one pass; the machine goes from there to ws and w, and asks; the host answers with u; and both are at the next instruction nx
def Steps(+two: Nat, +vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +c: S.Cpu) -> Data:
  Hp.Ex(Gt.Vars(), ls => Hp.Ex(Mm.Buffers, u => Hp.Ex(Gt.Vars(), ws => Hp.Ex(Mm.Buffers, w => Hp.Ex(U32, nx =>
    Gc.And(Gc.And(Gt.Runs(G.Group.pass(), 0, 0, Gt.Lane.vars(vs, more), v, Gt.Lane.vars(ls, more), u), S.Vars.cpu(ls, Then(c, nx))), Gc.And(Gc.And(N.Turned(two, vs, v, ws, w), S.Vars.cpu(ws, Then(c, nx))), Gc.And(N.Break.puts(w, u, two), N.Served(1n, w, u)))))))))

def steps.of(+two: Nat, +vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +c: S.Cpu, +l: U32, +n1: U32, +n2: U32, +nx: U32, +le: U32, +x: U32, +y: U32, +a3: Mm.Buffers, +a4: Mm.Buffers, +w: Mm.Buffers, +u5: Mm.Buffers, +u: Mm.Buffers, +full: Gt.Full(vs), +cp: S.Vars.cpu(vs, c),
  +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0), +stage: Gt.Own(more, G.Stage(), 0), +me: Gt.Own(more, G.Me(), l), +nz: {U32.is_ne(l, 0) == True{} : Bool}, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +a: At.Code.is(xs, v), +d: R.Is(Ma.V(Ma.PD()), xs, v, 4),
  +n: R.Is(Ma.V(Ma.Next()), xs, v, nx), +e: R.Is(Ma.V(Ma.Left()), xs, v, le), +hx: R.Is(Ma.X(), xs, v, x), +hy: R.Is(Ma.Y(), xs, v, y), +fits: Pc.Fits(Sl.Slice.size(two)), +z: S.Control.is(v, 0, 0), +mk: N.Turn.may(two, vs, v), +s1: N.Pages.are(v, 1, n1), +s2: {W.Size(v, 2) == Some{n2} : Mu()},
  +q: Both.is(v, Both{x, y, a3, a4, w, u5, u})) -> Steps(two, vs, more, v, c):
  ((+w3, (+w4, +w0)), (+z4, +z5)) = q
  (At.Last(xs, nx, le), (u, (At.Last(At.Stopped(xs), nx, le), (w, (nx, ((At.lane(vs, more, v, xs, u5, u, l, nx, le, full, goes, again, stage, me, nz, h, a, d, n, e, z4, z5), lane.at(vs, v, xs, nx, le, c, h, cp)),
    ((((z, mk), At.machine(vs, v, xs, x, y, a3, a4, w, nx, le, full, h, a, d, n, e, hx, hy, w3, w4, w0)), machine.at(vs, v, xs, nx, le, c, h, cp)), answer(two, v, Both{x, y, a3, a4, w, u5, u}, n1, n2, fits, z, s1, s2, ((w3, (w4, w0)), (z4, z5))), served(v, Both{x, y, a3, a4, w, u5, u}, ((w3, (w4, w0)), (z4, z5))))))))))

def Some.at(+xs: Gt.Vars(), +i: U32) -> Data:
  Sigma<&2, &2, U32, x => {Me.At(U32, xs, i, 0) == Some{x} : Mu()}>

def some.at(+xs: Gt.Vars(), +i: U32, +full: Gt.Full(xs), +h: {Gt.Has(Gt.First(), i, 0) == True{} : Bool}) -> Some.at(xs, i):
  Ts.some(xs, i, 0, (%Equal.sym(Gt.Vars(), Gt.Shape(xs), Gt.First(), full) : {Gt.Has(_, i, 0) == True{} : Bool}; h))

def steps.all(+two: Nat, +vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +c: S.Cpu, +l: U32, +n1: U32, +n2: U32, +full: Gt.Full(vs), +cp: S.Vars.cpu(vs, c),
  +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0), +stage: Gt.Own(more, G.Stage(), 0), +me: Gt.Own(more, G.Me(), l), +nz: {U32.is_ne(l, 0) == True{} : Bool}, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +a: At.Code.is(xs, v), +d: R.Is(Ma.V(Ma.PD()), xs, v, 4),
  +fits: Pc.Fits(Sl.Slice.size(two)), +z: S.Control.is(v, 0, 0), +mk: N.Turn.may(two, vs, v), +s1: N.Pages.are(v, 1, n1), +s2: {W.Size(v, 2) == Some{n2} : Mu()}, +x: U32, +y: U32, +hx: R.Is(Ma.X(), xs, v, x), +hy: R.Is(Ma.Y(), xs, v, y), n: Some.at(xs, Ma.Next()), e: Some.at(xs, Ma.Left()), q: Asked(v, x, y)) -> Steps(two, vs, more, v, c):
  (+nx, +n0) = n
  (+le, +e0) = e
  (+a3, (+a4, (+w, (+u5, (+u, +b))))) = q
  steps.of(two, vs, more, v, xs, c, l, n1, n2, nx, le, x, y, a3, a4, w, u5, u, full, cp, goes, again, stage, me, nz, h, a, d, n0, e0, hx, hy, fits, z, mk, s1, s2, b)

def steps.xy(+two: Nat, +vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +c: S.Cpu, +l: U32, +n1: U32, +n2: U32, +full: Gt.Full(vs), +fx: Gt.Full(xs), +cp: S.Vars.cpu(vs, c),
  +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0), +stage: Gt.Own(more, G.Stage(), 0), +me: Gt.Own(more, G.Me(), l), +nz: {U32.is_ne(l, 0) == True{} : Bool}, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +a: At.Code.is(xs, v), +d: R.Is(Ma.V(Ma.PD()), xs, v, 4),
  +fits: Pc.Fits(Sl.Slice.size(two)), +z: S.Control.is(v, 0, 0), +mk: N.Turn.may(two, vs, v), +s1: N.Pages.are(v, 1, n1), +s2: {W.Size(v, 2) == Some{n2} : Mu()}, +i0: W.In(v, 0, 0), +i3: W.In(v, 0, 3), +i4: W.In(v, 0, 4), +i5: W.In(v, 0, 5), x: Some.at(xs, Ma.XL()), y: Some.at(xs, Ma.YL())) -> Steps(two, vs, more, v, c):
  (+x0, +hx) = x
  (+y0, +hy) = y
  steps.all(two, vs, more, v, xs, c, l, n1, n2, full, cp, goes, again, stage, me, nz, h, a, d, fits, z, mk, s1, s2, x0, y0, hx, hy, some.at(xs, Ma.Next(), fx, {==}), some.at(xs, Ma.Left(), fx, {==}), asked.a3(v, x0, y0, i0, i4, i5, W.can(v, 0, 3, x0, i3)))

# LEMMA. The lane l > 0 is at c on its slice v, with the variables vs and more; after the head of the turn it has xs; the operation is `host` with the status 4. n1: how many pages the memory has, n2: the length of the arrays. mk: the instruction is not the one of a finished function
def steps(+two: Nat, +vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +c: S.Cpu, +l: U32, +n1: U32, +n2: U32, +full: Gt.Full(vs), +cp: S.Vars.cpu(vs, c),
  +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0), +stage: Gt.Own(more, G.Stage(), 0), +me: Gt.Own(more, G.Me(), l), +nz: {U32.is_ne(l, 0) == True{} : Bool}, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +a: At.Code.is(xs, v), +d: R.Is(Ma.V(Ma.PD()), xs, v, 4),
  +fits: Pc.Fits(Sl.Slice.size(two)), +z: S.Control.is(v, 0, 0), +mk: N.Turn.may(two, vs, v), +s1: N.Pages.are(v, 1, n1), +s2: {W.Size(v, 2) == Some{n2} : Mu()}, +i0: W.In(v, 0, 0), +i3: W.In(v, 0, 3), +i4: W.In(v, 0, 4), +i5: W.In(v, 0, 5)) -> Steps(two, vs, more, v, c):
  +fx = Gt.wide.full(Ks.Turn.head(), 0, 0, vs, v, xs, v, {==}, full, h)
  steps.xy(two, vs, more, v, xs, c, l, n1, n2, full, fx, cp, goes, again, stage, me, nz, h, a, d, fits, z, mk, s1, s2, i0, i3, i4, i5, some.at(xs, Ma.XL(), fx, {==}), some.at(xs, Ma.YL(), fx, {==}))

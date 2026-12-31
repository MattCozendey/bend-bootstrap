import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/writes.bend as Wr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_make_memory.bend as Mk
import ./lanes_make_numbers.bend as Mn
import ./lanes_main.bend as M
import ../../../../Shared/proofs/nat.bend as Na

# The words of a note are there
# =============================
#
# The memory (the buffer 1) has q whole pages of 16384 words, and all places of the state end before its last word (N.Cells.real of ./lanes_now.bend). So each word of a note can be read, also one of which the state says no value.

def Sized(+bs: Mm.Buffers, +q: Nat) -> Data:
  Gc.And({W.Size(bs, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {Nat.is_lt(q, Nm.n65536()) == True{} : Bool})

# one of the places
def one(ps: H.Spots(), +a: Nat, +n: Nat, +lo: Nat, +hi: Nat, h: Gc.Spots.has(ps, a, n), w: Ap.Within(ps, lo, hi)) -> Gc.Le(Nat.add(n, a), hi):
  match ps h w:
    case Nil{} h _:
      Empty.absurd(Gc.Le(Nat.add(n, a), hi), h)
    case Con{Gc.Spot{+b, +m}, _} Inl{Tuple{+e, +d}} Tuple{Tuple{_, +le}, _}:
      %e : Gc.Le(Nat.add(n, _), hi)
      %d : Gc.Le(Nat.add(_, b), hi)
      le
    case Con{_, +rest} Inr{h1} Tuple{_, w1}:
      one(rest, a, n, lo, hi, h1, w1)

def T14(+q: Nat) -> Nat:
  Mn.T(14n, q)

def f16(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> {Nu.fits(Nm.n16(), q) == True{} : Bool}:
  Wr.lt.fits.of(Nm.n16(), q, K.lt.le(q, Mn.T(16n, 1n), h))

def f30(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> {Nu.fits(Nm.n30(), T14(q)) == True{} : Bool}:
  Dou.fits.times2(14n, Nm.n16(), q, f16(q, h))

# a word of a note, by its number in the memory
def before(+id: Nat, +n: Nat, +i: Nat, +q: Nat, +le: Gc.Le(Nat.add(n, id), Mn.W(q)), +hi: Li.Le(1n+i, Nat.double(n))) -> Li.Le(1n+Nat.add(Nat.double(id), i), T14(q)):
  %Mn.twice.up(1n, 13n, q) : Li.Le(1n+Nat.add(Nat.double(id), i), _)
  +w = Mn.T(13n, q)
  +l2 = {(%Fm.mul.times2(13n, q) : Li.Le(Nat.add(n, id), _); le) : Li.Le(Nat.add(n, id), w)}
  +h = {Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{3n}} : Li.Two}
  Li.le([id, n, i, w], [h, h, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.d{Li.E.v{1n}}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{2n}}}, Li.E.d{Li.E.v{3n}}, (l2, (l2, (hi, Unit{}))), {==})

def at(+id: Nat, +i: Nat) -> {U32.add(Ls.At(id), Gr.U(i)) == Gr.U(Nat.add(Nat.double(id), i)) : U32}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(_, Gr.U(i)) == Gr.U(Nat.add(Nat.double(id), i)) : U32}
  Gr.add.nat(Nat.double(id), i)

# the size as a number of words
def size(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> {U32.mul(U32.from_nat(q), 16384) == Gr.U(T14(q)) : U32}:
  Fm.u32.mul.page(q, f16(q, h))

def there(+bs: Mm.Buffers, +id: Nat, +n: Nat, +i: Nat, +q: Nat, +le: Gc.Le(Nat.add(n, id), Mn.W(q)), +hi: Li.Le(1n+i, Nat.double(n)), z: Sized(bs, q)) -> W.In(bs, 1, U32.add(Ls.At(id), Gr.U(i))):
  match z:
    case Tuple{+e, +lt}:
      +j = {Nat.add(Nat.double(id), i) : Nat}
      +b = {before(id, n, i, q, le, hi) : Li.Le(1n+j, T14(q))}
      +f = {f30(q, lt) : {Nu.fits(Nm.n30(), T14(q)) == True{} : Bool}}
      +g = {Nu.fits.le(Nm.n30(), j, T14(q), K.le.trans(j, 1n+j, T14(q), K.le.right(1n, j), b), f) : {Nu.fits(Nm.n30(), j) == True{} : Bool}}
      %Equal.sym(U32, U32.add(Ls.At(id), Gr.U(i)), Gr.U(j), at(id, i)) : W.In(bs, 1, _)
      (U32.mul(U32.from_nat(q), 16384), (e, (%Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(T14(q)), size(q, lt)) : {Bool.and(U32.is_lt(Gr.U(j), 1073741824), U32.is_lt(Gr.U(j), _)) == True{} : Bool};
        K.and.i(U32.is_lt(Gr.U(j), 1073741824), U32.is_lt(Gr.U(j), Gr.U(T14(q))), Fm.lt.pow30(j, g), Sv.u.lt(j, T14(q), Nu.fits.more(Nm.n30(), 2n, j, g), Nu.fits.more(Nm.n30(), 2n, T14(q), f), K.le.lt(j, T14(q), b))))))

# The state
# ---------

def Has.word(+bs: Mm.Buffers, +id: Nat, +i: Nat) -> Data:
  Hp.Ex(U32, x => S.Note.is(bs, id, Gr.U(i), x))

def word(+bs: Mm.Buffers, +id: Nat, +i: Nat, r: Sigma<&2, &2, U32, x => {Me.Read(bs, 1, U32.add(Ls.At(id), Gr.U(i))) == Some{x} : Maybe<&2, U32>}>) -> Has.word(bs, id, i):
  r

# whole pages
def pages(+bs: Mm.Buffers, h: M.Whole(bs, 1)) -> Hp.Ex(Nat, q => Sized(bs, q)):
  (+n, (+e, (+lt, +eq))) = h
  +d = U32.div(n, 16384)
  (U32.to_nat(d), ((%Equal.sym(U32, U32.from_nat(U32.to_nat(d)), d, Na.from.to(d)) : {W.Size(bs, 1) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; %Equal.sym(U32, U32.mul(d, 16384), n, eq) : {W.Size(bs, 1) == Some{_} : Maybe<&2, U32>}; e), Q.lt.nat(d, 65536, lt)))

# all places end before the last word
def ends(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +q: Nat, z: Sized(bs, q), h: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss})) -> Ap.Within(notes, 0n, Mn.W(q)):
  match z h:
    case Tuple{+e, +lt} Tuple{_, Tuple{+n, Tuple{+en, +wi}}}:
      +s = U32.mul(U32.from_nat(q), 16384)
      +ps = {S.Spaces.spans(ss, y) : H.Spots()}
      +ns = {K.some.inj(U32, n, s, Equal.trans(Maybe<&2, U32>, Some{n}, W.Size(bs, 1), Some{s}, Equal.sym(Maybe<&2, U32>, W.Size(bs, 1), Some{n}, en), e)) : {n == s : U32}}
      +w1 = {(%Mk.half.size(q, lt) : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, _); %ns : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, U32.to_nat(U32.shrn(_, 1n))); wi) : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, Mn.W(q))}
      +w2 = Mk.within.split(shown, Ap.app(notes, ps), 0n, Mn.W(q), w1)
      K.p2.fst(Ap.Within(notes, 0n, Mn.W(q)), Ap.Within(ps, 0n, Mn.W(q)), Mk.within.split(notes, ps, 0n, Mn.W(q), K.p2.snd(Ap.Within(shown, 0n, Mn.W(q)), Ap.Within(Ap.app(notes, ps), 0n, Mn.W(q)), w2)))

def read.of(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +id: Nat, +n: Nat, +i: Nat, +h: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss}), +sp: Gc.Spots.has(notes, id, n), +hi: Li.Le(1n+i, Nat.double(n)), p: Hp.Ex(Nat, q => Sized(bs, q))) -> Has.word(bs, id, i):
  match p:
    case Tuple{+q, +z}:
      word(bs, id, i, Rf.read.in(bs, 1, U32.add(Ls.At(id), Gr.U(i)), there(bs, id, n, i, q, one(notes, id, n, 0n, Mn.W(q), sp, ends(y, m, shown, notes, ss, bs, q, z, h)), hi, z)))

# LEMMA. The word i of the note id, of n cells, can be read
def read(+y: Rt.Layout, cs: S.Cells, +bs: Mm.Buffers, +id: Nat, +n: Nat, +i: Nat, +h: N.Cells.real(y, bs, cs), +w: M.Whole(bs, 1), +sp: Gc.Spots.has(N.Cells.notes(cs), id, n), +hi: Li.Le(1n+i, Nat.double(n))) -> Has.word(bs, id, i):
  match cs h sp:
    case S.Cells{+m, +shown, +notes, +ss} +h +sp:
      read.of(y, m, shown, notes, ss, bs, id, n, i, h, sp, hi, pages(bs, w))

# where a record is, from its pointer
def fits8(+id: Nat, +n: Nat, +q: Nat, +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +le: Gc.Le(Nat.add(n, id), Mn.W(q)), +n1: Li.Le(1n, n)) -> Mn.Fits(Mn.T(3n, id)):
  +b = {before(id, n, 0n, q, le, K.le.trans(1n, n, Nat.double(n), n1, Ar.le.double(n))) : Li.Le(1n+Nat.add(Nat.double(id), 0n), T14(q))}
  +c = {(%K.add.zero(Nat.double(id)) : Li.Le(1n+_, T14(q)); b) : Li.Le(1n+Nat.double(id), T14(q))}
  +g = {Nu.fits.le(Nm.n30(), Nat.double(id), T14(q), K.le.trans(Nat.double(id), 1n+Nat.double(id), T14(q), K.le.right(1n, Nat.double(id)), c), f30(q, lt)) : {Nu.fits(Nm.n30(), Nat.double(id)) == True{} : Bool}}
  %Mn.twice.up(2n, 1n, id) : Mn.Fits(_)
  Dou.fits.times2(2n, Nm.n30(), Nat.double(id), g)

def rec(+id: Nat, +h: Mn.Fits(Mn.T(3n, id))) -> {O.Right(S.Bytes(id), 2n) == Ls.At(id) : U32}:
  %Equal.sym(U32, S.Bytes(id), Gr.U(Mn.T(3n, id)), Mn.bytes(id)) : {O.Right(_, 2n) == Ls.At(id) : U32}
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {O.Right(Gr.U(Mn.T(3n, id)), 2n) == _ : U32}
  Equal.trans(U32, O.Right(Gr.U(Mn.T(3n, id)), 2n), Gr.U(Q.halved(2n, Mn.T(3n, id))), Gr.U(Nat.double(id)), Mn.right(2n, Mn.T(3n, id), h),
    Equal.cong(Nat, U32, x => Gr.U(x), Q.halved(2n, Mn.T(3n, id)), Nat.double(id), Ar.half.twice(Nat.double(id))))

def record.of(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +id: Nat, +n: Nat, +h: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss}), +sp: Gc.Spots.has(notes, id, n), +n1: Li.Le(1n, n), p: Hp.Ex(Nat, q => Sized(bs, q))) -> {O.Right(S.Bytes(id), 2n) == Ls.At(id) : U32}:
  match p:
    case Tuple{+q, Tuple{+e, +lt}}:
      rec(id, fits8(id, n, q, lt, one(notes, id, n, 0n, Mn.W(q), sp, ends(y, m, shown, notes, ss, bs, q, (e, lt), h)), n1))

# LEMMA. Through its pointer
def record(+y: Rt.Layout, cs: S.Cells, +bs: Mm.Buffers, +id: Nat, +n: Nat, +h: N.Cells.real(y, bs, cs), +w: M.Whole(bs, 1), +sp: Gc.Spots.has(N.Cells.notes(cs), id, n), +n1: Li.Le(1n, n)) -> {O.Right(S.Bytes(id), 2n) == Ls.At(id) : U32}:
  match cs h sp:
    case S.Cells{+m, +shown, +notes, +ss} +h +sp:
      record.of(y, m, shown, notes, ss, bs, id, n, h, sp, n1, pages(bs, w))

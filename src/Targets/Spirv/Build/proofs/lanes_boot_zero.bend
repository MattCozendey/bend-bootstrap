# The start of the module leaves the words of the lanes at zero
# =============================================================
#
# The start writes only to the buffer of the control words (SameBuf2 of ../../Link/proofs/buffers.bend). So the first lane finds no frame that it watches.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/buffers.bend as Bf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as Wr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Link/proofs/state.bend as St
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as N
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/writes.bend as Wg
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/grow.bend as Gw
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nms

# Reads
# -----

def has.of(+j: U32, +sz: U32, +a: {U32.is_lt(j, 1073741824) == True{} : Bool}, +b: {U32.is_lt(j, sz) == True{} : Bool}) -> {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, sz)) == True{} : Bool}:
  K.and.i(U32.is_lt(j, 1073741824), U32.is_lt(j, sz), a, b)

def read.of(b: Maybe<&2, Mm.Buffer>, +j: U32, +sz: U32, +a: {U32.is_lt(j, 1073741824) == True{} : Bool}, +l: {U32.is_lt(j, sz) == True{} : Bool}, ew: {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, x => Bf.Buf.words(x), b) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>},
  es: {Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), b) == Some{sz} : Maybe<&2, U32>}) -> {Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, j)) == Some{0} : Maybe<&2, U32>}:
  match b ew es:
    case None{} e _:
      K.none.some(Tr.Tree<Word(32n)>, {None{} == Some{0} : Maybe<&2, U32>}, Tr.Tree.none{}, e)
    case Some{Mm.Buffer{+s2, +ws, +cs}} +e +f:
      +ew2 = {K.some.inj(Tr.Tree<Word(32n)>, ws, Tr.Tree.none{}, e) : {ws == Tr.Tree.none{} : Tr.Tree<Word(32n)>}}
      +es2 = {K.some.inj(U32, s2, sz, f) : {s2 == sz : U32}}
      %Equal.sym(Tr.Tree<Word(32n)>, ws, Tr.Tree.none{}, ew2) : {Me.Read.of(Mm.Buffer{s2, _, cs}, j) == Some{0} : Maybe<&2, U32>}
      %Equal.sym(U32, s2, sz, es2) : {Me.Read.of(Mm.Buffer{_, Tr.Tree.none{}, cs}, j) == Some{0} : Maybe<&2, U32>}
      %Equal.sym(Bool, Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, sz)), True{}, has.of(j, sz, a, l)) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(32n), Tr.Tree.get(Word(32n), Tr.Tree.none{}, j), Word.zero(32n))}}, None{}) == Some{0} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Tr.Tree.none{}, j), None{}, Tp.none(Word(32n), j)) : {Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}} == Some{0} : Maybe<&2, U32>}
      {==}

# a buffer that has no word written reads as zeros
def Clear(+m: Mm.Buffers, +sz: U32) -> Data:
  Gc.And({Bf.BufWords(m, 1) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}, {Wr.Size(m, 1) == Some{sz} : Maybe<&2, U32>})

def read(+m: Mm.Buffers, +sz: U32, h: Clear(m, sz), +j: U32, +a: {U32.is_lt(j, 1073741824) == True{} : Bool}, +l: {U32.is_lt(j, sz) == True{} : Bool}) -> {Me.Read(m, 1, j) == Some{0} : Maybe<&2, U32>}:
  (ew, es) = h
  read.of(Mm.Buffers.at(m, 1), j, sz, a, l, ew, es)

# The words
# ---------

# the words ws are blank or the number 0
def are_zero(ws: List<&2, Nt.Wd>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{Nt.Wd.num{0n}, rest}:
      are_zero(rest)
    case Con{Nt.Wd.raw{Nil{}}, rest}:
      are_zero(rest)
    case Con{_, _}:
      False{}

# the slot i < 1024 stays in the first 2048 words
def slot.lo(+i: Nat, +h: Li.Le(1n+i, Nms.n1024())) -> {U32.is_lt(St.At(i), 16384) == True{} : Bool}:
  +a : {U32.is_lt(St.At(i), 2048) == True{} : Bool} =
    (%Equal.sym(U32, St.At(i), Gr.U(Nat.double(i)), St.at.u(i)) : {U32.is_lt(_, 2048) == True{} : Bool};
     Nu.lt.yes(Nat.double(i), Nms.n2048(), Nu.small(Nms.n31(), Nat.double(i), {==}, N.fits.le(Nms.n31(), Nat.double(i), Nms.n2047(),
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(_, Nms.n2047());
        Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{Nms.n2047()}, (h, (h, Unit{})), {==})), {==})), {==},
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(1n+_, Nms.n2048());
        Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{Nms.n2048()}, (h, (h, Unit{})), {==}))))
  Q.lt.trans(St.At(i), 2048, 16384, a, {==})

def slot.hi(+i: Nat, +h: Li.Le(1n+i, Nms.n1024())) -> {U32.is_lt(U32.add(St.At(i), 1), 16384) == True{} : Bool}:
  +a : {U32.is_lt(U32.add(St.At(i), 1), 2048) == True{} : Bool} =
    (%Equal.sym(U32, U32.add(St.At(i), 1), Gr.U(1n+Nat.double(i)), St.at.next.u(i)) : {U32.is_lt(_, 2048) == True{} : Bool};
     Nu.lt.yes(1n+Nat.double(i), Nms.n2048(), Nu.small(Nms.n31(), 1n+Nat.double(i), {==}, N.fits.le(Nms.n31(), 1n+Nat.double(i), Nms.n2047(),
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(1n+_, Nms.n2047());
        Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{Nms.n2047()}, (h, (h, Unit{})), {==})), {==})), {==},
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(2n+_, Nms.n2048());
        Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{Nms.n2048()}, (h, (h, Unit{})), {==}))))
  Q.lt.trans(U32.add(St.At(i), 1), 2048, 16384, a, {==})

def holds(+m: Mm.Buffers, +sz: U32, +c: Clear(m, sz), +big: {U32.is_le(16384, sz) == True{} : Bool}, +i: Nat, +h: Li.Le(1n+i, Nms.n1024())) -> Wr.Holds(m, 1, St.At(i), 0, 0):
  (read(m, sz, c, St.At(i), Q.lt.trans(St.At(i), 16384, 1073741824, slot.lo(i, h), {==}), Q.lt.le.trans(St.At(i), 16384, sz, slot.lo(i, h), big)),
   read(m, sz, c, U32.add(St.At(i), 1), Q.lt.trans(U32.add(St.At(i), 1), 16384, 1073741824, slot.hi(i, h), {==}), Q.lt.le.trans(U32.add(St.At(i), 1), 16384, sz, slot.hi(i, h), big)))

# a page or more has the first 16384 words
def page(+q: Nat, +one: Li.Le(1n, q), +lt: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> {U32.is_le(16384, U32.mul(U32.from_nat(q), 16384)) == True{} : Bool}:
  Bt.u32.mul.page.le(1, U32.from_nat(q), Oi.u32.lt_not_le(U32.from_nat(q), 1, Equal.trans(Bool, U32.is_lt(U32.from_nat(q), 1), Nat.is_lt(q, 1n), False{}, Gw.u32.lt.nat(q, 1n, N.fits.more(Nms.n16(), 16n, q, Wg.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), lt))), {==}), Q.nle(1n, q, one))), Gw.page.small(q, lt))

def has.num(n: Re.Nums, +m: Mm.Buffers, +i: Nat, +h: Wr.Holds(m, 1, St.At(i), 0, 0)) -> St.Has(n, Nt.Wd.num{0n}, m, 1, i):
  match n:
    case Re.Nums{+p0, +l0, +k0}:
      (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def has.raw(+n: Re.Nums, +m: Mm.Buffers, +i: Nat, +h: Wr.Holds(m, 1, St.At(i), 0, 0)) -> St.Has(n, Nt.Wd.raw{Nil{}}, m, 1, i):
  (0, (0, (Unit{}, h)))

# LEMMA words: a clear buffer stands for words that are blank or 0
def words(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +sz: U32, +c: Clear(m, sz), +big: {U32.is_le(16384, sz) == True{} : Bool}, +i: Nat, +h: Li.Le(Nat.add(List.length(&2, Nt.Wd, ws), i), Nms.n1024()), z: {are_zero(ws) == True{} : Bool}) -> St.Words(ws, n, m, 1, i):
  match ws h z:
    case Nil{} _ _:
      Unit{}
    case Con{Nt.Wd.num{0n}, +rest} +h +z:
      +le = Li.le([List.length(&2, Nt.Wd, rest), i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{Nms.n1024()}, (h, Unit{}), {==})
      +nx = Li.le([List.length(&2, Nt.Wd, rest), i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n1024()}, (h, Unit{}), {==})
      (has.num(n, m, i, holds(m, sz, c, big, i, le)), words(rest, n, m, sz, c, big, 1n+i, nx, z))
    case Con{Nt.Wd.raw{Nil{}}, +rest} +h +z:
      +le = Li.le([List.length(&2, Nt.Wd, rest), i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{Nms.n1024()}, (h, Unit{}), {==})
      +nx = Li.le([List.length(&2, Nt.Wd, rest), i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{Nms.n1024()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n1024()}, (h, Unit{}), {==})
      (has.raw(n, m, i, holds(m, sz, c, big, i, le)), words(rest, n, m, sz, c, big, 1n+i, nx, z))

# The first memory of the lane
# ----------------------------

# the memory with 0 in the word w and in the word that is Watch.back below the start
def Mem0(+w: Nat) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Con{Nt.Wd.num{0n}, Nil{}}, Nt.Mem.put(Con{Nt.Wd.num{0n}, Nil{}}, Nil{}, w), Nat.add(Rl.Watch.back(), w))

# LEMMA inv: the machine that stands for the state without words stands for the state with the words ws
def inv(+n: Re.Nums, +top: Nat, +two: U32, +gs: List<&2, Nt.Wd>, +p: Nat, +max: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers, +ws: List<&2, Nt.Wd>, +one: {Nat.is_le(1n, p) == True{} : Bool}, +z: {are_zero(ws) == True{} : Bool}, +flat: {Nt.Mem.get(ws, Nt.Flat.at()) == Nt.Wd.raw{Nil{}} : Nt.Wd},
  +len: Li.Le(Nat.add(List.length(&2, Nt.Wd, ws), 0n), Nms.n1024()), +cl: {Bf.BufWords(m, 1) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}, h: Sp.Inv(n, top, two, Nt.State{Nil{}, gs, p, max, oks}, Nil{}, Nil{}, True{}, m)) ->
  Sp.Inv(n, top, two, Nt.State{ws, gs, p, max, oks}, Nil{}, Nil{}, True{}, m):
  (calm, (room, ((a, (_, (+c1, u))), rest))) = h
  (+q, (le, (lt, (sz, hold)))) = c1
  (calm, (room, ((a, (words(ws, n, m, U32.mul(U32.from_nat(q), 16384), (cl, sz), page(q, K.le.trans(1n, p, q, one, le), lt), 0n, len, z), (c1,
    (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, Nt.Flat.at()), Nt.Wd.raw{Nil{}}, flat) : St.Arrays(_, n, m); u)))), rest)))

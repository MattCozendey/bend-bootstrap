import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Vi
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/cells.bend as Ce
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_watch.bend as Wa
import ./lanes_host.bend as Ho
import ./lanes_sees.bend as Se
import ./lanes_here_flat.bend as Fl
import ./lanes_enter_control.bend as Ec1
import ./lanes_done_put.bend as Pt

# What a helper sees at the call that it takes
# ============================================
#
# A lane that takes an offer starts a call with no arrays, and no question of it is open (N.Call.at). Its slice says so in the words Clear. The arrays of a helper are in no buffer, and the words 1 and 5 of control are of the turns:
# so what it sees at the call is made up there. Made(y) is y with a page of zeros in the place of the arrays, and 0 in the two words.

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# one page, with no word written
def Zeros() -> Mm.Buffer:
  Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}

def Two() -> Pt.Puts():
  [Pt.Put{1, 0}, Pt.Put{5, 0}]

def Made(+y: Mm.Buffers) -> Mm.Buffers:
  Mm.Buffers.with(Pt.Do(Two(), y), 2, Zeros())

# the words of the slice of a helper that no turn writes: the high half of the register 28, the frame 0, and the counts of the pages
def Clear(+v: Mm.Buffers) -> Data:
  Gc.And(N.Highs.zero(v), Gc.And(Gc.And(S.Control.is(v, 64, 0), S.Control.is(v, 65, 0)), Gc.And(Gc.And(Gc.And(S.Control.is(v, 32, 0), S.Control.is(v, 33, 0)), Gc.And(S.Control.is(v, 34, 0), S.Control.is(v, 35, 0))),
    Gc.And(Gc.And(S.Control.is(v, 36, 0), S.Control.is(v, 37, 0)), Gc.And(S.Control.is(v, 38, 0), S.Control.is(v, 39, 0))))))

# The buffers
# -----------

def at(+y: Mm.Buffers, +b: U32, +h: {U32.is_eq(b, 0) == False{} : Bool}, +k: {U32.is_eq(b, 2) == False{} : Bool}) -> {Mm.Buffers.at(Made(y), b) == Mm.Buffers.at(y, b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Made(y), b), Mm.Buffers.at(Pt.Do(Two(), y), b), Mm.Buffers.at(y, b), W.with.other(Pt.Do(Two(), y), 2, Zeros(), b, k), Pt.do.at(Two(), y, b, h))

def zeros(+y: Mm.Buffers) -> {Mm.Buffers.at(Made(y), 2) == Some{Zeros()} : MB()}:
  W.with.same(Pt.Do(Two(), y), 2, Zeros())

def control(+y: Mm.Buffers) -> {Mm.Buffers.at(Made(y), 0) == Mm.Buffers.at(Pt.Do(Two(), y), 0) : MB()}:
  W.with.other(Pt.Do(Two(), y), 2, Zeros(), 0, {==})

# a word of control but for the two
def read(+y: Mm.Buffers, +j: U32, +o: Pt.Yes(Pt.Out(Two(), j))) -> {Me.Read(Made(y), 0, j) == Me.Read(y, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(Made(y), 0, j), Me.Read(Pt.Do(Two(), y), 0, j), Me.Read(y, 0, j), Pt.zero.read(Made(y), Pt.Do(Two(), y), j, control(y)), Pt.do.out(Two(), y, j, o))

def is.of(+y: Mm.Buffers, +j: U32, +x: U32, +o: Pt.Yes(Pt.Out(Two(), j)), h: S.Control.is(y, j, x)) -> S.Control.is(Made(y), j, x):
  Equal.trans(Mu(), Me.Read(Made(y), 0, j), Me.Read(y, 0, j), Some{x}, read(y, j, o), h)

# the two are 0
def one(+y: Mm.Buffers, +h: Ho.Has(y, 1)) -> S.Control.is(Made(y), 1, 0):
  Equal.trans(Mu(), Me.Read(Made(y), 0, 1), Me.Read(Pt.Do(Two(), y), 0, 1), Some{0}, Pt.zero.read(Made(y), Pt.Do(Two(), y), 1, control(y)), Pt.do.read(Two(), y, 1, h))

def five(+y: Mm.Buffers, +h: Ho.Has(y, 5)) -> S.Control.is(Made(y), 5, 0):
  Equal.trans(Mu(), Me.Read(Made(y), 0, 5), Me.Read(Pt.Do(Two(), y), 0, 5), Some{0}, Pt.zero.read(Made(y), Pt.Do(Two(), y), 5, control(y)), Pt.do.read(Two(), y, 5, h))

def size(+y: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(Made(y), b) == Mm.Buffers.at(y, b) : MB()}) -> {W.Size(Made(y), b) == W.Size(y, b) : Mu()}:
  Equal.cong(MB(), Mu(), z => W.Size.of(z), Mm.Buffers.at(Made(y), b), Mm.Buffers.at(y, b), e)

# The arrays
# ----------

def zero.at(+y: Mm.Buffers, +j: U32, +h: {W.Read.at(Some{Zeros()}, j) == Some{0} : Mu()}) -> {Me.Read(Made(y), 2, j) == Some{0} : Mu()}:
  %Equal.sym(MB(), Mm.Buffers.at(Made(y), 2), Some{Zeros()}, zeros(y)) : {W.Read.at(_, j) == Some{0} : Mu()}
  h

def zero.words(+y: Mm.Buffers) -> S.Words.zero(17n, Made(y), 2):
  (zero.at(y, 16, {==}), (zero.at(y, 15, {==}), (zero.at(y, 14, {==}), (zero.at(y, 13, {==}), (zero.at(y, 12, {==}), (zero.at(y, 11, {==}), (zero.at(y, 10, {==}), (zero.at(y, 9, {==}), (zero.at(y, 8, {==}), (zero.at(y, 7, {==}), (zero.at(y, 6, {==}), (zero.at(y, 5, {==}), (zero.at(y, 4, {==}), (zero.at(y, 3, {==}),
    (zero.at(y, 2, {==}), (zero.at(y, 1, {==}), (zero.at(y, 0, {==}), Unit{})))))))))))))))))

def flat.zero(+y: Mm.Buffers, +k: Nat) -> Ce.FlatZero(Made(y), k):
  %Equal.sym(MB(), Mm.Buffers.at(Made(y), 2), Some{Zeros()}, zeros(y)) : Ce.BufTreeZero(_, Nat.double(k))
  Unit{}

def size.two(+y: Mm.Buffers) -> {W.Size(Made(y), 2) == Some{16384} : Mu()}:
  Equal.cong(MB(), Mu(), z => W.Size.of(z), Mm.Buffers.at(Made(y), 2), Some{Zeros()}, zeros(y))

def none.words(+n: Lr.Nums, +y: Mm.Buffers, +w: Nt.Wd, +ew: {Nt.Flat.ws(w) == Nil{} : H.Mem()}) -> Ls.Words(Nt.Flat.ws(w), n, Made(y), 2, 0n):
  %Equal.sym(H.Mem(), Nt.Flat.ws(w), Nil{}, ew) : Ls.Words(_, n, Made(y), 2, 0n)
  Unit{}

def none.counts(+y: Mm.Buffers, +w: Nt.Wd, +ep: {Nt.Flat.pages(w) == 1n : Nat}, c: Clear(y)) -> Ls.Counts(False{}, Made(y), 2, 18n, Nt.Flat.pages(w)):
  (_, (_, (_, ((+c6, +c7), (+c8, +c9))))) = c
  %Equal.sym(Nat, Nt.Flat.pages(w), 1n, ep) : Ls.Counts(False{}, Made(y), 2, 18n, _)
  (1n, ({==}, ({==}, (size.two(y), ((is.of(y, 36, 0, {==}, c6), is.of(y, 37, 0, {==}, c7)), (is.of(y, 38, 0, {==}, c8), is.of(y, 39, 0, {==}, c9)))))))

def cell.counts(+y: Mm.Buffers, +q: Nat, +lq: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +pg: Wa.Pages(y, q), c: Clear(y)) -> Ls.Counts(False{}, Made(y), 1, 16n, 0n):
  (_, (_, (((+c2, +c3), (+c4, +c5)), _))) = c
  (q, (K.le.of_zero(q), (lq, (Equal.trans(Mu(), W.Size(Made(y), 1), W.Size(y, 1), Some{U32.mul(U32.from_nat(q), 16384)}, size(y, 1, at(y, 1, {==}, {==})), pg), ((is.of(y, 32, 0, {==}, c2), is.of(y, 33, 0, {==}, c3)), (is.of(y, 34, 0, {==}, c4), is.of(y, 35, 0, {==}, c5)))))))

# LEMMA: the machine of a helper, with a memory whose word of the arrays has none and one page
def bare(+n: Lr.Nums, +y: Mm.Buffers, +w: Nt.Wd, +ew: {Nt.Flat.ws(w) == Nil{} : H.Mem()}, +ep: {Nt.Flat.pages(w) == 1n : Nat}, +q: Nat, +lq: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +pg: Wa.Pages(y, q), +c: Clear(y)) -> S.Arrays.bare(n, Made(y), w):
  (((none.words(n, y, w, ew), none.counts(y, w, ep, c)), (flat.zero(y, Vi.Wds.length(Nt.Flat.ws(w))), flat.zero(y, 0n))), cell.counts(y, q, lq, pg, c))

# LEMMA: and S.Arrays.at
def arrays(+l: Nat, +n: Lr.Nums, +y: Mm.Buffers, +m: H.Mem(), +s: S.Space, +q: Nat, +lq: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +pg: Wa.Pages(y, q), c: Clear(y)) -> S.Arrays.at(1n+l, n, Made(y), Fl.Fresh(m), s):
  (zero.words(y), (%Equal.sym(Nt.Wd, Nt.Mem.get(Fl.Fresh(m), 1n), Fl.Arrs(Nt.Mem.get(m, 1n)), Fl.get.one(m)) : S.Arrays.bare(n, Made(y), _);
    bare(n, y, Fl.Arrs(Nt.Mem.get(m, 1n)), Fl.word.ws(Nt.Mem.get(m, 1n)), Fl.word.pages(Nt.Mem.get(m, 1n)), q, lq, pg, c)))

# The control
# -----------

def highs(+y: Mm.Buffers, c: Clear(y)) -> N.Highs.zero(Made(y)):
  (a, _) = c
  is.of(y, 57, 0, {==}, a)

def ground(+l: Nat, +n: Lr.Nums, +top: Nat, +y: Mm.Buffers, c: Clear(y)) -> N.Ground.frame(1n+l, n, top, Made(y)):
  (_, ((a, b), (((c2, _), (c4, _)), ((c6, _), (c8, _))))) = c
  ((is.of(y, 64, 0, {==}, a), is.of(y, 65, 0, {==}, b)), ((is.of(y, 32, 0, {==}, c2), is.of(y, 34, 0, {==}, c4)), (is.of(y, 36, 0, {==}, c6), is.of(y, 38, 0, {==}, c8))))

def calm(+y: Mm.Buffers, +h1: Ho.Has(y, 1), +h5: Ho.Has(y, 5), h: S.Control.is(y, 0, 0)) -> N.Calm(Made(y)):
  (is.of(y, 0, 0, {==}, h), (one(y, h1), five(y, h5)))

# the word j is none of the two
def out.of(+j: Nat, +f: Ec1.Fits(j), +h: Gc.Le(6n, j)) -> Pt.Yes(Pt.Out(Two(), Gr.U(j))):
  +a = {Ec1.place.ne(Gr.U(j), 1n, 2n, 1n, {==}, {==}, {==}, (j, ({==}, (f, Inl{K.le.trans(2n, 6n, j, {==}, h)})))) : {U32.is_eq(Gr.U(j), 1) == False{} : Bool}}
  +b = {Ec1.place.ne(Gr.U(j), 5n, 6n, 5n, {==}, {==}, {==}, (j, ({==}, (f, Inl{h})))) : {U32.is_eq(Gr.U(j), 5) == False{} : Bool}}
  %Equal.sym(Bool, U32.is_eq(Gr.U(j), 1), False{}, a) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(Gr.U(j), 5)), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(j), 5), False{}, b) : {Bool.and(True{}, Bool.and(Bool.not(_), True{})) == True{} : Bool}
  {==}

# LEMMA: all words from i on, when i is at least 6
def words(k: Nat, +i: Nat, +h: Gc.Le(6n, i), +y: Mm.Buffers, +f: Ec1.Fits(Nat.add(i, k))) -> S.Words.both(k, Made(y), 0, i, y, 0, i):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      +g = {Nu.fits.le(Nm.n32(), Nat.add(i, p), Nat.add(i, 1n+p), (%Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), K.add.succ(i, p)) : Gc.Le(Nat.add(i, p), _); K.le.right(1n, Nat.add(i, p))), f) : Ec1.Fits(Nat.add(i, p))}
      (read(y, Gr.U(Nat.add(i, p)), out.of(Nat.add(i, p), g, K.le.trans(6n, i, Nat.add(i, p), h, K.le.add(i, p)))), words(p, i, h, y, g))

# LEMMA: what the lane sees after a save where it saw y
def scan(+two: Nat, +y: Mm.Buffers, +h: Ec1.Fits(Nat.add(Nat.add(Sl.Slice.links(two), 96n), 4n))) -> N.Scan.same(Made(y), y, two):
  words(4n, Nat.add(Sl.Slice.links(two), 96n), K.le.add(6n, Nat.add(Nat.add(122n, Nat.mul(32n, two)), 96n)), y, h)

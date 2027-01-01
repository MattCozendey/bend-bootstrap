# lanes: the pages of a lane that showed
# ======================================
#
# S.Arrays.at after a turn that shows. The first lane counts the pages that its memory has, and these are no more than the host gave. The arrays are where they were. A helper has neither.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/floats/numbers.bend as Lt
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_word.bend as Sj
import ./lanes_state.bend as S
import ./lanes_make_places.bend as Mp
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn.bend as Tu
import ./lanes_holds.bend as H
import ./lanes_show_room.bend as Rm
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_arrays.bend as Sa
import ../../Link/proofs/cells.bend as Ce
import ../../../../Compiler/Native/proofs/view.bend as Vi

# The numbers
# -----------

def at.words(c: Bool, +x: Nat, +y: Nat) -> {Ss.At(c, Mn.W(x), Mn.W(y)) == Mn.W(Ss.At(c, x, y)) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the pages in use are no more than there are, pa. pu: those in use before
def used(q: Bool, g: Bool, +b: Bool, +me: U32, +p: U32, +lm: U32, +hp: Nat, +tp: Nat, +en: U32, +nd: U32, +pa: Nat, +pu: Nat, +nb: U32, +np: Nat, +n: Rm.Nursery(nb, np), +ho: Mn.Near(Ss.At(b, tp, hp)), +ha: Gc.Le(pa, U32.to_nat(65535)), +le: Gc.Le(pu, pa), +m: {U32.is_ne(me, 0) == False{} : Bool},
  h: {Sc.Takes(me, p, lm, S.Bytes(Ss.At(b, tp, hp)), en, nd, Gr.U(pa), nb) == q : Bool}) -> Gc.Le(Ss.Used(b, q, g, hp, tp, pu, np), pa):
  match q g:
    case True{} True{}:
      Rm.pages.in(Ss.Far(np, Ss.At(b, tp, hp)), pa, Rm.first(me, p, lm, Ss.At(b, tp, hp), en, nd, pa, nb, np, n, ho, ha, h, m))
    case True{} False{}:
      le
    case False{} _:
      le

# The words
# ---------

def size.same(+u: Mm.Buffers, +v: Mm.Buffers, +b: U32, e: {Mm.Buffers.at(u, b) == Mm.Buffers.at(v, b) : Maybe<&2, Mm.Buffer>}) -> {W.Size(u, b) == W.Size(v, b) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => W.Size.of(z), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), e)

def Size(+v: Mm.Buffers, +pa: Nat) -> Data:
  {W.Size(v, 1) == Some{U32.mul(U32.from_nat(pa), 16384)} : Maybe<&2, U32>}

# the arrays: their buffer, and the four words that count their pages
def arrays(+w: Nt.Wd, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +e: Sa.Same2(v, u), +e36: Sw.Same(u, v, 36), +e37: Sw.Same(u, v, 37), +e38: Sw.Same(u, v, 38), +e39: Sw.Same(u, v, 39), h: Ls.Arrays(w, n, v)) -> Ls.Arrays(w, n, u):
  (ws, (+q, (a, (b, (s, ((c1, c2), (c3, c4))))))) = h
  +x = Nt.Flat.pages(w)
  (Tu.words.same.buf(Nt.Flat.ws(w), n, v, u, 2, 0n, e, ws), (q, (a, (b, (Equal.trans(Maybe<&2, U32>, W.Size(u, 2), W.Size(v, 2), Some{U32.mul(U32.from_nat(q), 16384)}, size.same(u, v, 2, e), s),
    ((Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 36), Me.Read(v, 0, 36), Some{Ls.Shown(Lr.Nums.has_host(n), x)}, e36, c1), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 37), Me.Read(v, 0, 37), Some{0}, e37, c2)),
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 38), Me.Read(v, 0, 38), Some{Ls.Shown(Lr.Nums.has_host(n), q)}, e38, c3), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 39), Me.Read(v, 0, 39), Some{0}, e39, c4))))))))

def zeros(n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +e: Sa.Same2(v, u), h: S.Words.zero(n, v, 2)) -> S.Words.zero(n, u, 2):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, more}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 2, Gr.U(p)), Me.Read(v, 2, Gr.U(p)), Some{0}, Tu.read.same.buf(v, u, 2, Gr.U(p), e), a), zeros(p, u, v, e, more))

def zero(+u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +ef: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +e: Sa.Same2(v, u), h: S.Arrays.zero(v, Nt.Mem.get(m, Nt.Flat.at()))) -> S.Arrays.zero(u, Nt.Mem.get(k, Nt.Flat.at())):
  %Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), ef) : S.Arrays.zero(u, _)
  Ce.flat.zero.move(v, u, Vi.Wds.length(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at()))), e, h)

# LAW: for the first lane. r32: the count of the pages after the turn
def owner(+b: Bool, +q: Bool, +g: Bool, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +t9: Nat, +hp: Nat, +st: Nat, +lm: Nat, +tp: Nat, +base: Nat, +np: Nat, +next: Nt.Wd, +pu: Nat, +pa: Nat,
  +ef: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +e: Sa.Same2(v, u), +e33: Sw.Same(u, v, 33), +e34: Sw.Same(u, v, 34), +e35: Sw.Same(u, v, 35), +e36: Sw.Same(u, v, 36), +e37: Sw.Same(u, v, 37), +e38: Sw.Same(u, v, 38), +e39: Sw.Same(u, v, 39),
  +us: Gc.Le(Ss.Used(b, q, g, hp, tp, pu, np), pa), +ha: Gc.Le(pa, U32.to_nat(65535)), +sz: Size(u, pa), +r32: S.Control.is(u, 32, Gr.U(Ss.Used(b, q, g, hp, tp, pu, np))), +h33: S.Control.is(v, 33, 0), +h34: S.Control.is(v, 34, Gr.U(pa)), +h35: S.Control.is(v, 35, 0),
  aa: Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v), S.Arrays.zero(v, Nt.Mem.get(m, Nt.Flat.at())))) -> S.Arrays.at(0n, n, u, k, Ss.Showed(b, q, g, t9, hp, st, lm, tp, Mn.W(pu), base, np, next)):
  (ar, +az) = aa
  +p = Ss.Used(b, q, g, hp, tp, pu, np)
  (((%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), ef) : Ls.Arrays(_, n, u); arrays(Nt.Mem.get(m, Nt.Flat.at()), n, u, v, e, e36, e37, e38, e39, ar)), zero(u, v, m, k, ef, e, az)),
    (p, (at.words(Bool.and(q, g), Mn.Pages(Ss.Far(np, Ss.At(b, tp, hp))), pu), (pa, (us, (K.le.lt(pa, Nm.n65536(), K.le.trans(1n+pa, 1n+U32.to_nat(65535), Nm.n65536(), ha, Rm.few())), (sz,
      (((%Equal.sym(U32, U32.from_nat(p), Gr.U(p), Nu.u32.from(p)) : S.Control.is(u, 32, _); r32), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 33), Me.Read(v, 0, 33), Some{0}, e33, h33)),
        ((%Equal.sym(U32, U32.from_nat(pa), Gr.U(pa), Nu.u32.from(pa)) : S.Control.is(u, 34, _); Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{Gr.U(pa)}, e34, h34)), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 35), Me.Read(v, 0, 35), Some{0}, e35, h35))))))))))

def told(+i: U32, +u: Mm.Buffers, +v: Mm.Buffers, +x: U32, e: Sw.Same(u, v, i), h: S.Control.is(v, i, x)) -> S.Control.is(u, i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(v, 0, i), Some{x}, e, h)

# the pages of the memory, which a helper counts as none
def none.pages(+u: Mm.Buffers, +v: Mm.Buffers, e1: K.P2(Sw.Same(u, v, 32), Sw.Same(u, v, 33)), e2: K.P2(Sw.Same(u, v, 34), Sw.Same(u, v, 35)), z: Hp.Ex(Nat, q => Gc.And({Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, Size(u, q))), h: Ls.Counts(False{}, v, 1, 16n, 0n)) -> Ls.Counts(False{}, u, 1, 16n, 0n):
  (a32, a33) = e1
  (a34, a35) = e2
  (+q, (lt, sz)) = z
  (_, (_, (_, (_, ((c1, c2), (c3, c4)))))) = h
  (q, (K.le.add(0n, q), (lt, (sz, ((told(32, u, v, 0, a32, c1), told(33, u, v, 0, a33, c2)), (told(34, u, v, 0, a34, c3), told(35, u, v, 0, a35, c4)))))))

# what the machine of a helper has (S.Arrays.bare), on other buffers
def bare(+w: Nt.Wd, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +e: Sa.Same2(v, u), e1: K.P2(Sw.Same(u, v, 32), Sw.Same(u, v, 33)), e2: K.P2(Sw.Same(u, v, 34), Sw.Same(u, v, 35)), e3: K.P2(Sw.Same(u, v, 36), Sw.Same(u, v, 37)), e4: K.P2(Sw.Same(u, v, 38), Sw.Same(u, v, 39)),
  z: Hp.Ex(Nat, q => Gc.And({Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, Size(u, q))), h: S.Arrays.bare(n, v, w)) -> S.Arrays.bare(n, u, w):
  (a36, a37) = e3
  (a38, a39) = e4
  (((ws, (+q, (a, (b, (s, ((c1, c2), (c3, c4))))))), (az, a0)), c) = h
  (((Tu.words.same.buf(Nt.Flat.ws(w), n, v, u, 2, 0n, e, ws), (q, (a, (b, (Equal.trans(Maybe<&2, U32>, W.Size(u, 2), W.Size(v, 2), Some{U32.mul(U32.from_nat(q), 16384)}, size.same(u, v, 2, e), s),
    ((told(36, u, v, 0, a36, c1), told(37, u, v, 0, a37, c2)), (told(38, u, v, 0, a38, c3), told(39, u, v, 0, a39, c4)))))))), (Ce.flat.zero.move(v, u, Vi.Wds.length(Nt.Flat.ws(w)), e, az), Ce.flat.zero.move(v, u, 0n, e, a0))), none.pages(u, v, e1, e2, z, c))

# the size that the memory has is one of whole pages
def pages.of(+u: Mm.Buffers, +v: Mm.Buffers, z: {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, h: Ls.Counts(False{}, v, 1, 16n, 0n)) -> Hp.Ex(Nat, q => Gc.And({Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, Size(u, q))):
  (+q, (_, (b, (s, _)))) = h
  (q, (b, Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, z, s)))

def bare.pages(+n: Lr.Nums, +v: Mm.Buffers, +w: Nt.Wd, h: S.Arrays.bare(n, v, w)) -> Ls.Counts(False{}, v, 1, 16n, 0n):
  (_, c) = h
  c

# LAW: and for a helper
def helper(+l: Nat, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +s: S.Space, +s2: S.Space, +ef: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +e: Sa.Same2(v, u), e1: K.P2(Sw.Same(u, v, 32), Sw.Same(u, v, 33)), e2: K.P2(Sw.Same(u, v, 34), Sw.Same(u, v, 35)),
  e3: K.P2(Sw.Same(u, v, 36), Sw.Same(u, v, 37)), e4: K.P2(Sw.Same(u, v, 38), Sw.Same(u, v, 39)), +z: {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, h: S.Arrays.at(1n+l, n, v, m, s)) -> S.Arrays.at(1n+l, n, u, k, s2):
  (a, +b) = h
  (zeros(17n, u, v, e, a), (%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), ef) : S.Arrays.bare(n, u, _);
    bare(Nt.Mem.get(m, Nt.Flat.at()), n, u, v, e, e1, e2, e3, e4, pages.of(u, v, z, bare.pages(n, v, Nt.Mem.get(m, Nt.Flat.at()), b)), b)))

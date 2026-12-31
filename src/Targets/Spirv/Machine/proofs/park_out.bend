# The first lane parks its place: where it is
# ==========================================
#
# Park of ../group.bend up to Show: the words of the slice that say where the place is (Head), the entries with their frames, the registers, and the free memory behind them.
# e: how many entries there are; w: the record that the lane waits for; a: the first free word of 64 bits.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_regs.bend as Re

def Vals() -> Data:
  List<&2, U32>

# The text
# --------

def Rows() -> Sh.Code:
  P.Rest(4n, G.Park())

def Regs() -> Sh.Code:
  P.Rest(1n, Rows())

def Free() -> Sh.Code:
  P.Rest(1n, Regs())

# from Show on
def Fin() -> Sh.Code:
  P.Rest(1n, Free())

def park.is() -> {G.Park() == G.Hold(G.Last(1), G.K(5), G.Hold(G.K(120), G.M(G.Last(0)), G.Hold(G.K(121), G.K(0), G.Hold(G.K(119), G.Reg(16), Rows())))) : Sh.Code}:
  {==}

def rows.is() -> {Rows() == Sh.Code.if{Sh.Exp.k{1}, Pr.Bodies(16n, True{}, 0n), Ma.End(), Regs()} : Sh.Code}:
  {==}

def regs.is(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> {Regs() == Sh.Code.if{Sh.Exp.k{1}, Re.Some.regs(Re.Eight(e, f, rp, rd, fp, al, ac, pc), True{}, 32n), Ma.End(), Free()} : Sh.Code}:
  {==}

def free.is() -> {Free() == Ma.Put(0, G.K(16), Ma.Add(G.Reg(16), G.Park.bytes()), Fin()) : Sh.Code}:
  {==}

# Words of the slice
# ------------------

def L(+two: Nat, +i: Nat) -> Nat:
  Nat.add(Sl.Slice.links(two), i)

def Slice(+two: Nat, +v: Mm.Buffers) -> Data:
  Pw.Room(v, 0, Sl.Slice.size(two))

def D(+v: Mm.Buffers, +x: Nat, +w: U32) -> Mm.Buffers:
  St.Do(v, 0, Gr.U(x), w)

def slice.in(+two: Nat, +v: Mm.Buffers, h: Slice(two, v), +x: Nat, +lt: Li.Le(1n+x, Sl.Slice.size(two))) -> W.In(v, 0, Gr.U(x)):
  Pw.room.in(v, 0, Sl.Slice.size(two), h, x, lt)

def slice.do(+two: Nat, +v: Mm.Buffers, +h: Slice(two, v), +x: Nat, +w: U32, +lt: Li.Le(1n+x, Sl.Slice.size(two))) -> Slice(two, D(v, x, w)):
  Pw.room.do(v, 0, Gr.U(x), w, 0, Sl.Slice.size(two), h, slice.in(two, v, h, x, lt))

def slice.fits(+two: Nat, +v: Mm.Buffers, h: Slice(two, v)) -> Pc.Fits(Sl.Slice.size(two)):
  Tw.room.fits(v, 0, Sl.Slice.size(two), h)

def fits(+two: Nat, +f: Pc.Fits(Sl.Slice.size(two)), +x: Nat, +lt: Li.Le(1n+x, Sl.Slice.size(two))) -> Pc.Fits(x):
  N.fits.le(Nu.n32(), x, Sl.Slice.size(two), K.lt.weak(x, Sl.Slice.size(two), K.le.lt(x, Sl.Slice.size(two), lt)), f)

# another word of the slice
def near(+two: Nat, +v: Mm.Buffers, +h: Slice(two, v), +x: Nat, +w: U32, +y: Nat, +lx: Li.Le(1n+x, Sl.Slice.size(two)), +ly: Li.Le(1n+y, Sl.Slice.size(two)), ne: {Nat.is_eq(x, y) == False{} : Bool}) -> {Me.Read(D(v, x, w), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Maybe<&2, U32>}:
  +f = slice.fits(two, v, h)
  Pp.stays(v, 0, Gr.U(x), w, 0, Gr.U(y), slice.in(two, v, h, x, lx), Pp.other.word(x, y, fits(two, f, x, lx), fits(two, f, y, ly), ne))

def got(+two: Nat, +v: Mm.Buffers, +h: Slice(two, v), +x: Nat, +w: U32, +lx: Li.Le(1n+x, Sl.Slice.size(two))) -> {Me.Read(D(v, x, w), 0, Gr.U(x)) == Some{w} : Maybe<&2, U32>}:
  Re.do.got(v, 0, Gr.U(x), w, slice.in(two, v, h, x, lx))

def link.lt(+two: Nat, +i: Nat, +lt: Li.Le(1n+i, 128n)) -> Li.Le(1n+L(two, i), Sl.Slice.size(two)):
  Li.lin([two, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, (lt, {==}))

def link.less(+two: Nat, +i: Nat, +j: Nat, +lt: Li.Le(1n+i, j)) -> {Nat.is_eq(L(two, i), L(two, j)) == False{} : Bool}:
  Pp.lt.ne(L(two, i), L(two, j), Tw.inner(j, Sl.Slice.links(two), i, lt))

def link.over(+two: Nat, +i: Nat, +j: Nat, +lt: Li.Le(1n+i, j)) -> {Nat.is_eq(L(two, j), L(two, i)) == False{} : Bool}:
  Pt.eq.flip(L(two, i), L(two, j), link.less(two, i, j, lt))

# The words that say where the place is
# -------------------------------------

def Step1(+two: Nat, +e: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  D(v, L(two, Nat.add(63n, Ps.Two(e))), 5)

def Step2(+two: Nat, +e: Nat, +w: U32, +v: Mm.Buffers) -> Mm.Buffers:
  D(Step1(two, e, v), L(two, 120n), w)

def Step3(+two: Nat, +e: Nat, +w: U32, +v: Mm.Buffers) -> Mm.Buffers:
  D(Step2(two, e, w, v), L(two, 121n), 0)

def Head(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  D(Step3(two, e, w, v), L(two, 119n), Gr.U(Nat.mul(8n, a)))

def ent.lt(+e: Nat, +le: Li.Le(e, 8n)) -> Li.Le(1n+Nat.add(63n, Ps.Two(e)), 119n):
  Li.lin([e], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.k{119n}, {==}, (le, {==}))

def ent.in(+two: Nat, +e: Nat, +le: Li.Le(e, 8n)) -> Li.Le(1n+L(two, Nat.add(63n, Ps.Two(e))), Sl.Slice.size(two)):
  link.lt(two, Nat.add(63n, Ps.Two(e)), K.le.trans(1n+Nat.add(63n, Ps.Two(e)), 119n, 128n, ent.lt(e, le), {==}))

def slice1(+two: Nat, +e: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n)) -> Slice(two, Step1(two, e, v)):
  slice.do(two, v, h, L(two, Nat.add(63n, Ps.Two(e))), 5, ent.in(two, e, le))

def slice2(+two: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n)) -> Slice(two, Step2(two, e, w, v)):
  slice.do(two, Step1(two, e, v), slice1(two, e, v, h, le), L(two, 120n), w, link.lt(two, 120n, {==}))

def slice3(+two: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n)) -> Slice(two, Step3(two, e, w, v)):
  slice.do(two, Step2(two, e, w, v), slice2(two, e, w, v, h, le), L(two, 121n), 0, link.lt(two, 121n, {==}))

# a word y that is none of the four
def Aside(+two: Nat, +e: Nat, +y: Nat) -> Data:
  K.P2(K.P2({Nat.is_eq(L(two, Nat.add(63n, Ps.Two(e))), y) == False{} : Bool}, {Nat.is_eq(L(two, 120n), y) == False{} : Bool}), K.P2({Nat.is_eq(L(two, 121n), y) == False{} : Bool}, {Nat.is_eq(L(two, 119n), y) == False{} : Bool}))

def step1.kept(+two: Nat, +e: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n), +y: Nat, +ly: Li.Le(1n+y, Sl.Slice.size(two)), n1: {Nat.is_eq(L(two, Nat.add(63n, Ps.Two(e))), y) == False{} : Bool}) -> {Me.Read(Step1(two, e, v), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Maybe<&2, U32>}:
  near(two, v, h, L(two, Nat.add(63n, Ps.Two(e))), 5, y, ent.in(two, e, le), ly, n1)

def step3.kept(+two: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n), +y: Nat, +ly: Li.Le(1n+y, Sl.Slice.size(two)), n1: {Nat.is_eq(L(two, Nat.add(63n, Ps.Two(e))), y) == False{} : Bool}, n2: {Nat.is_eq(L(two, 120n), y) == False{} : Bool}, n3: {Nat.is_eq(L(two, 121n), y) == False{} : Bool}) ->
  {Me.Read(Step3(two, e, w, v), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Maybe<&2, U32>}:
  +v1 = Step1(two, e, v)
  +v2 = Step2(two, e, w, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Step3(two, e, w, v), 0, Gr.U(y)), Me.Read(v2, 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), near(two, v2, slice2(two, e, w, v, h, le), L(two, 121n), 0, y, link.lt(two, 121n, {==}), ly, n3),
    Equal.trans(Maybe<&2, U32>, Me.Read(v2, 0, Gr.U(y)), Me.Read(v1, 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), near(two, v1, slice1(two, e, v, h, le), L(two, 120n), w, y, link.lt(two, 120n, {==}), ly, n2), step1.kept(two, e, v, h, le, y, ly, n1)))

# LEMMA: it stays
def head.kept(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n), +y: Nat, +ly: Li.Le(1n+y, Sl.Slice.size(two)), n: Aside(two, e, y)) -> {Me.Read(Head(two, e, w, a, v), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Maybe<&2, U32>}:
  ((n1, n2), (n3, n4)) = n
  +v3 = Step3(two, e, w, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Head(two, e, w, a, v), 0, Gr.U(y)), Me.Read(v3, 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), near(two, v3, slice3(two, e, w, v, h, le), L(two, 119n), Gr.U(Nat.mul(8n, a)), y, link.lt(two, 119n, {==}), ly, n4), step3.kept(two, e, w, v, h, le, y, ly, n1, n2, n3))

# a word before the links
def low.off(+two: Nat, +i: Nat, +y: Nat, +ly: Li.Le(1n+y, 128n)) -> {Nat.is_eq(L(two, i), y) == False{} : Bool}:
  Pt.eq.flip(y, L(two, i), Pp.lt.ne(y, L(two, i), Li.lin([two, i, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, (ly, {==}))))

def low.in(+two: Nat, +y: Nat, +ly: Li.Le(1n+y, 128n)) -> Li.Le(1n+y, Sl.Slice.size(two)):
  Li.lin([two, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, (ly, {==}))

def low.aside(+two: Nat, +e: Nat, +y: Nat, +ly: Li.Le(1n+y, 128n)) -> Aside(two, e, y):
  ((low.off(two, Nat.add(63n, Ps.Two(e)), y, ly), low.off(two, 120n, y, ly)), (low.off(two, 121n, y, ly), low.off(two, 119n, y, ly)))

# LEMMA: where the place is
def head.park(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n)) -> {Me.Read(Head(two, e, w, a, v), 0, Gr.U(L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}:
  got(two, Step3(two, e, w, v), slice3(two, e, w, v, h, le), L(two, 119n), Gr.U(Nat.mul(8n, a)), link.lt(two, 119n, {==}))

# LEMMA: the record that the lane waits for
def head.wait(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n)) -> {Me.Read(Head(two, e, w, a, v), 0, Gr.U(L(two, 120n))) == Some{w} : Maybe<&2, U32>}:
  +y = L(two, 120n)
  +ly = link.lt(two, 120n, {==})
  +v2 = Step2(two, e, w, v)
  +v3 = Step3(two, e, w, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Head(two, e, w, a, v), 0, Gr.U(y)), Me.Read(v3, 0, Gr.U(y)), Some{w}, near(two, v3, slice3(two, e, w, v, h, le), L(two, 119n), Gr.U(Nat.mul(8n, a)), y, link.lt(two, 119n, {==}), ly, link.less(two, 119n, 120n, {==})),
    Equal.trans(Maybe<&2, U32>, Me.Read(v3, 0, Gr.U(y)), Me.Read(v2, 0, Gr.U(y)), Some{w}, near(two, v2, slice2(two, e, w, v, h, le), L(two, 121n), 0, y, link.lt(two, 121n, {==}), ly, link.over(two, 120n, 121n, {==})),
      got(two, Step1(two, e, v), slice1(two, e, v, h, le), y, w, ly)))

# LEMMA: no turn went by without work
def head.idle(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n)) -> {Me.Read(Head(two, e, w, a, v), 0, Gr.U(L(two, 121n))) == Some{0} : Maybe<&2, U32>}:
  +y = L(two, 121n)
  +ly = link.lt(two, 121n, {==})
  +v3 = Step3(two, e, w, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Head(two, e, w, a, v), 0, Gr.U(y)), Me.Read(v3, 0, Gr.U(y)), Some{0}, near(two, v3, slice3(two, e, w, v, h, le), L(two, 119n), Gr.U(Nat.mul(8n, a)), y, link.lt(two, 119n, {==}), ly, link.less(two, 119n, 121n, {==})),
    got(two, Step2(two, e, w, v), slice2(two, e, w, v, h, le), y, 0, ly))

# LEMMA: the phase of the last entry is 5
def head.phase(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n)) -> {Me.Read(Head(two, e, w, a, v), 0, Gr.U(L(two, Nat.add(63n, Ps.Two(e))))) == Some{5} : Maybe<&2, U32>}:
  +i = Nat.add(63n, Ps.Two(e))
  +y = L(two, i)
  +ly = ent.in(two, e, le)
  +l1 = ent.lt(e, le)
  +v1 = Step1(two, e, v)
  +v2 = Step2(two, e, w, v)
  +v3 = Step3(two, e, w, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Head(two, e, w, a, v), 0, Gr.U(y)), Me.Read(v3, 0, Gr.U(y)), Some{5}, near(two, v3, slice3(two, e, w, v, h, le), L(two, 119n), Gr.U(Nat.mul(8n, a)), y, link.lt(two, 119n, {==}), ly, link.over(two, i, 119n, l1)),
    Equal.trans(Maybe<&2, U32>, Me.Read(v3, 0, Gr.U(y)), Me.Read(v2, 0, Gr.U(y)), Some{5}, near(two, v2, slice2(two, e, w, v, h, le), L(two, 121n), 0, y, link.lt(two, 121n, {==}), ly, link.over(two, i, 121n, K.le.trans(1n+i, 119n, 121n, l1, {==}))),
      Equal.trans(Maybe<&2, U32>, Me.Read(v2, 0, Gr.U(y)), Me.Read(v1, 0, Gr.U(y)), Some{5}, near(two, v1, slice1(two, e, v, h, le), L(two, 120n), w, y, link.lt(two, 120n, {==}), ly, link.over(two, i, 120n, K.le.trans(1n+i, 119n, 120n, l1, {==}))),
        got(two, v, h, y, 5, ly))))

# LEMMA: the other buffers stay
def head.buf(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n), +y: U32) -> {Me.Read(Head(two, e, w, a, v), 1, y) == Me.Read(v, 1, y) : Maybe<&2, U32>}:
  +v1 = Step1(two, e, v)
  +v2 = Step2(two, e, w, v)
  +v3 = Step3(two, e, w, v)
  +x1 = L(two, Nat.add(63n, Ps.Two(e)))
  Equal.trans(Maybe<&2, U32>, Me.Read(Head(two, e, w, a, v), 1, y), Me.Read(v3, 1, y), Me.Read(v, 1, y), Pp.stays(v3, 0, Gr.U(L(two, 119n)), Gr.U(Nat.mul(8n, a)), 1, y, slice.in(two, v3, slice3(two, e, w, v, h, le), L(two, 119n), link.lt(two, 119n, {==})), {==}),
    Equal.trans(Maybe<&2, U32>, Me.Read(v3, 1, y), Me.Read(v2, 1, y), Me.Read(v, 1, y), Pp.stays(v2, 0, Gr.U(L(two, 121n)), 0, 1, y, slice.in(two, v2, slice2(two, e, w, v, h, le), L(two, 121n), link.lt(two, 121n, {==})), {==}),
      Equal.trans(Maybe<&2, U32>, Me.Read(v2, 1, y), Me.Read(v1, 1, y), Me.Read(v, 1, y), Pp.stays(v1, 0, Gr.U(L(two, 120n)), w, 1, y, slice.in(two, v1, slice1(two, e, v, h, le), L(two, 120n), link.lt(two, 120n, {==})), {==}),
        Pp.stays(v, 0, Gr.U(x1), 5, 1, y, slice.in(two, v, h, x1, ent.in(two, e, le)), {==}))))

# room stays
def head.room(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Slice(two, v), +le: Li.Le(e, 8n), +b: U32, +top: Nat, r: Pw.Room(v, b, top)) -> Pw.Room(Head(two, e, w, a, v), b, top):
  +v1 = Step1(two, e, v)
  +v2 = Step2(two, e, w, v)
  +v3 = Step3(two, e, w, v)
  +x1 = L(two, Nat.add(63n, Ps.Two(e)))
  Pw.room.do(v3, 0, Gr.U(L(two, 119n)), Gr.U(Nat.mul(8n, a)), b, top, Pw.room.do(v2, 0, Gr.U(L(two, 121n)), 0, b, top, Pw.room.do(v1, 0, Gr.U(L(two, 120n)), w, b, top,
    Pw.room.do(v, 0, Gr.U(x1), 5, b, top, r, slice.in(two, v, h, x1, ent.in(two, e, le))), slice.in(two, v1, slice1(two, e, v, h, le), L(two, 120n), link.lt(two, 120n, {==}))),
      slice.in(two, v2, slice2(two, e, w, v, h, le), L(two, 121n), link.lt(two, 121n, {==}))), slice.in(two, v3, slice3(two, e, w, v, h, le), L(two, 119n), link.lt(two, 119n, {==})))

# The code of the head
# --------------------

# what the lane is before
def Before(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +e: Nat, +w: U32, +a: Nat, +b: Nat) -> Data:
  K.P2(K.P2(Ps.Held(vs, Ma.Two(), Gr.U(two)), K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Ps.Held(vs, G.Ent(), Gr.U(e)))),
    K.P2({Me.Read(v, 0, Gr.U(L(two, Nat.add(62n, Ps.Two(e))))) == Some{w} : Maybe<&2, U32>}, K.P2({Me.Read(v, 0, Gr.U(16n)) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}, {Me.Read(v, 0, Gr.U(54n)) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>})))

def last.at(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +e: Nat, +i: Nat, hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Ps.Held(vs, G.Ent(), Gr.U(e))) -> {Me.Exp.eval(Ma.Add(G.V(G.Rel()), Ma.Add(G.K(Gr.U(i)), Ma.Shl(G.V(G.Ent()), 1))), n, vs, v) == Some{Gr.U(L(two, Nat.add(i, Ps.Two(e))))} : Maybe<&2, U32>}:
  Pw.op(Sh.Bin.add{}, G.V(G.Rel()), Ma.Add(G.K(Gr.U(i)), Ma.Shl(G.V(G.Ent()), 1)), n, vs, v, Gr.U(Sl.Slice.links(two)), Gr.U(Nat.add(i, Ps.Two(e))), Gr.U(L(two, Nat.add(i, Ps.Two(e)))), hr,
    Pw.op(Sh.Bin.add{}, G.K(Gr.U(i)), Ma.Shl(G.V(G.Ent()), 1), n, vs, v, Gr.U(i), Gr.U(Ps.Two(e)), Gr.U(Nat.add(i, Ps.Two(e))), {==}, Pw.op(Sh.Bin.shl{}, G.V(G.Ent()), G.K(1), n, vs, v, Gr.U(e), 1, Gr.U(Ps.Two(e)), he, {==}, Pw.twice(e)), Pw.sum(i, Ps.Two(e))),
    Pw.sum(Sl.Slice.links(two), Nat.add(i, Ps.Two(e))))

def before.next(+e: Nat) -> Li.Le(1n+Nat.add(62n, Ps.Two(e)), Nat.add(63n, Ps.Two(e))):
  Li.lin([e], Nil{}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})

# LEMMA: the first four writes
def head(+vs: Vals(), +n: U32, +v: Mm.Buffers, +two: Nat, +e: Nat, +w: U32, +a: Nat, +b: Nat, hb: Before(vs, v, two, e, w, a, b), +h: Slice(two, v), +le: Li.Le(e, 8n)) -> {Me.Code.run(G.Park(), n, 0, 0, vs, v) == Me.Code.run(Rows(), n, 0, 0, vs, Head(two, e, w, a, v)) : Maybe<&2, Me.St>}:
  ((_, (+hr, +he)), (+hw, (+hp, _))) = hb
  +v1 = Step1(two, e, v)
  +v2 = Step2(two, e, w, v)
  +v3 = Step3(two, e, w, v)
  +i1 = Nat.add(63n, Ps.Two(e))
  +i0 = Nat.add(62n, Ps.Two(e))
  +c3 = G.Hold(G.K(119), G.Reg(16), Rows())
  +c2 = G.Hold(G.K(121), G.K(0), c3)
  +c1 = G.Hold(G.K(120), G.M(G.Last(0)), c2)
  +end = Me.Code.run(Rows(), n, 0, 0, vs, Head(two, e, w, a, v))
  +l0 = {K.le.trans(1n+L(two, i0), L(two, i1), Sl.Slice.size(two), Tw.inner(i1, Sl.Slice.links(two), i0, before.next(e)), K.lt.weak(L(two, i1), Sl.Slice.size(two), K.le.lt(L(two, i1), Sl.Slice.size(two), ent.in(two, e, le)))) : Li.Le(1n+L(two, i0), Sl.Slice.size(two))}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park(), n, 0, 0, vs, v), Me.Code.run(c1, n, 0, 0, vs, v1), end,
    Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.Last(1)), G.K(5), c1, n, vs, v, Gr.U(L(two, i1)), 5, last.at(vs, v, n, two, e, 63n, hr, he), {==}, slice.in(two, v, h, L(two, i1), ent.in(two, e, le))),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c1, n, 0, 0, vs, v1), Me.Code.run(c2, n, 0, 0, vs, v2), end,
      Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.K(120)), G.M(G.Last(0)), c2, n, vs, v1, Gr.U(L(two, 120n)), w, Pr.link(vs, v1, n, two, 120n, hr),
        Pr.word(Ma.Add(G.V(G.Rel()), G.Last(0)), n, vs, v1, 0, Gr.U(L(two, i0)), w, last.at(vs, v1, n, two, e, 62n, hr, he), Equal.trans(Maybe<&2, U32>, Me.Read(v1, 0, Gr.U(L(two, i0))), Me.Read(v, 0, Gr.U(L(two, i0))), Some{w}, step1.kept(two, e, v, h, le, L(two, i0), l0, link.over(two, i0, i1, before.next(e))), hw)),
        slice.in(two, v1, slice1(two, e, v, h, le), L(two, 120n), link.lt(two, 120n, {==}))),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c2, n, 0, 0, vs, v2), Me.Code.run(c3, n, 0, 0, vs, v3), end,
        Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.K(121)), G.K(0), c3, n, vs, v2, Gr.U(L(two, 121n)), 0, Pr.link(vs, v2, n, two, 121n, hr), {==}, slice.in(two, v2, slice2(two, e, w, v, h, le), L(two, 121n), link.lt(two, 121n, {==}))),
        Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.K(119)), G.Reg(16), Rows(), n, vs, v3, Gr.U(L(two, 119n)), Gr.U(Nat.mul(8n, a)), Pr.link(vs, v3, n, two, 119n, hr),
          Pr.word(G.K(16), n, vs, v3, 0, 16, Gr.U(Nat.mul(8n, a)), {==}, Equal.trans(Maybe<&2, U32>, Me.Read(v3, 0, Gr.U(16n)), Me.Read(v, 0, Gr.U(16n)), Some{Gr.U(Nat.mul(8n, a))}, step3.kept(two, e, w, v, h, le, 16n, low.in(two, 16n, {==}), low.off(two, i1, 16n, {==}), low.off(two, 120n, 16n, {==}), low.off(two, 121n, 16n, {==})), hp)),
          slice.in(two, v3, slice3(two, e, w, v, h, le), L(two, 119n), link.lt(two, 119n, {==}))))))

def head.base(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +e: Nat, +w: U32, +a: Nat, +b: Nat, hb: Before(vs, v, two, e, w, a, b), +h: Slice(two, v), +le: Li.Le(e, 8n)) -> Pr.Base(vs, Head(two, e, w, a, v), two, a, b):
  ((ht, (hr, _)), (_, (_, hm))) = hb
  ((ht, hr), (head.park(two, e, w, a, v, h, le), Equal.trans(Maybe<&2, U32>, Me.Read(Head(two, e, w, a, v), 0, Gr.U(54n)), Me.Read(v, 0, Gr.U(54n)), Some{Gr.U(Nat.mul(8n, b))}, head.kept(two, e, w, a, v, h, le, 54n, low.in(two, 54n, {==}), low.aside(two, e, 54n, {==})), hm)))

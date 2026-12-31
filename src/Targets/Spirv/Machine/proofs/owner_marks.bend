import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./group.bend as Sl
import ./slice.bend as Sc
import ./slice_view.bend as Sv
import ./slot_view.bend as Sw
import ./writes.bend as Wr
import ./board_text.bend as Bt
import ./owner_gives.bend as Og

# What the marks of the first lane do not touch
# =============================================
#
# Marked of ./board_text.bend writes the phases of the entries, from the link 65 on. The other buffers stay, and each word before them.

# the word j of the buffer c is before the phases, or in another buffer
def Off(+two: Nat, +c: U32, +j: U32) -> Data:
  Gc.Alt({U32.is_eq(c, 0) == False{} : Bool}, Hp.Ex(Nat, q => Gc.And({j == Gr.U(q) : U32}, Li.Le(1n+q, Nat.add(Sl.Slice.links(two), 65n)))))

def weak(+a: Nat, +b: Nat, h: Li.Le(1n+a, b)) -> Li.Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

def word(+two: Nat, +i: Nat, +q: Nat, +sm: Sw.Small(two), +h5: Li.Le(65n, i), +h8: Li.Le(1n+i, 128n), +hq: Li.Le(1n+q, Nat.add(Sl.Slice.links(two), 65n))) -> {Wr.Apart(0, Og.spot(two, i), 0, Gr.U(q)) == True{} : Bool}:
  +p = Nat.add(Sl.Slice.links(two), i)
  +lt = {Li.lin([Sl.Slice.links(two), i, q], [Li.Hy{1n, Li.Ex.k{65n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{65n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, (h5, (hq, {==}))) : Li.Le(1n+q, p)}
  +fz = {K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm) : Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two)))}
  +fp = {Nu.fits.le(Nm.n32(), p, Sl.Slice.size(two), weak(p, Sl.Slice.size(two), Sl.link.word(two, i, h8)), fz) : Sc.Yes(Nu.fits(Nm.n32(), p))}
  %Equal.sym(Bool, U32.is_eq(Gr.U(q), Gr.U(p)), False{}, Sv.u.ne.if(U32.is_eq(Gr.U(q), Gr.U(p)), q, p, Nu.fits.le(Nm.n32(), q, p, weak(q, p, lt), fp), fp, K.le.lt(q, p, lt), {==})) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

def buffer(b: Bool, +c: U32, +i: U32, +j: U32, +e: {U32.is_eq(c, 0) == b : Bool}, h: {b == False{} : Bool}) -> {Wr.Apart(0, i, c, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, 0), False{}, Equal.trans(Bool, U32.is_eq(c, 0), b, False{}, e, h)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i))) == True{} : Bool}
  {==}

# in a run of the marks: c is 0, or not
def zero(b: Bool, +c: U32, +e: {U32.is_eq(c, 0) == b : Bool}) -> Gc.Alt({U32.is_eq(c, 0) == False{} : Bool}, {c == 0 : U32}):
  match b:
    case True{}:
      Inr{No.eq.of(c, 0, e)}
    case False{}:
      Inl{e}

def off(+two: Nat, +i: Nat, +c: U32, +j: U32, +sm: Sw.Small(two), +h5: Li.Le(65n, i), +h8: Li.Le(1n+i, 128n), o: Off(two, c, j), z: Gc.Alt({U32.is_eq(c, 0) == False{} : Bool}, {c == 0 : U32})) -> {Wr.Apart(0, Og.spot(two, i), c, j) == True{} : Bool}:
  match o z:
    case Inl{e} _:
      buffer(U32.is_eq(c, 0), c, Og.spot(two, i), j, {==}, e)
    case Inr{_} Inl{e}:
      buffer(U32.is_eq(c, 0), c, Og.spot(two, i), j, {==}, e)
    case Inr{(+q, (+ej, +hq))} Inr{+ec}:
      %Equal.sym(U32, c, 0, ec) : {Wr.Apart(0, Og.spot(two, i), _, j) == True{} : Bool}
      %Equal.sym(U32, j, Gr.U(q), ej) : {Wr.Apart(0, Og.spot(two, i), 0, _) == True{} : Bool}
      word(two, i, q, sm, h5, h8, hq)

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +j: U32) -> Data:
  K.P2({Me.Read(cs, c, j) == Me.Read(bs, c, j) : Maybe<&2, U32>}, {Wr.Size(cs, c) == Wr.Size(bs, c) : Maybe<&2, U32>})

def same.then(+bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +j: U32, h: Same(bs, ds, c, j), g: Same(ds, cs, c, j)) -> Same(bs, cs, c, j):
  match h g:
    case Tuple{e, f} Tuple{e2, f2}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, c, j), Me.Read(ds, c, j), Me.Read(bs, c, j), e2, e), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, c), Wr.Size(ds, c), Wr.Size(bs, c), f2, f))

def far(+f: Nat) -> Li.Le(65n, Nat.add(65n, Nat.double(f))):
  K.le.add(65n, Nat.double(f))

def split(m: Maybe<&2, Mm.Buffers>, +n: Nat, +f: Nat, +two: Nat, +cs: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, ds => Bt.Marked(n, 1n+f, ds, two, 0n)) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Hp.Ex(Mm.Buffers, ds => Gc.And({m == Some{ds} : Maybe<&2, Mm.Buffers>}, {Bt.Marked(n, 1n+f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>})):
  match m:
    case Some{+ds}:
      (ds, ({==}, h))
    case None{}:
      K.none.some(Mm.Buffers, (Hp.Ex(Mm.Buffers, ds => Gc.And({None{} == Some{ds} : Maybe<&2, Mm.Buffers>}, {Bt.Marked(n, 1n+f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}))), cs, h)

def step(+p: Nat, +f: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +c: U32, +j: U32, +sm: Sw.Small(two), +o: Off(two, c, j), +h8: Li.Le(1n+Nat.add(65n, Nat.double(f)), 128n), next: @+ds: Mm.Buffers -> {Bt.Marked(p, 1n+f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Same(ds, cs, c, j),
    s: Hp.Ex(Mm.Buffers, ds => Gc.And({Me.Write(bs, 0, Og.spot(two, Nat.add(65n, Nat.double(f))), 1) == Some{ds} : Maybe<&2, Mm.Buffers>}, {Bt.Marked(p, 1n+f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}))) -> Same(bs, cs, c, j):
  match s:
    case (+ds, (+e, +g)):
      +i = Nat.add(65n, Nat.double(f))
      same.then(bs, ds, cs, c, j, (Wr.other(bs, 0, Og.spot(two, i), 1, ds, c, j, e, off(two, i, c, j, sm, far(f), h8, o, zero(U32.is_eq(c, 0), c, {==}))), Wr.size(bs, 0, Og.spot(two, i), 1, ds, c, e)), next(ds)(g))

# LAW: a word that is not among the phases stays, and each buffer is as long as before
def marked(n: Nat, +f: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +c: U32, +j: U32, +sm: Sw.Small(two), +o: Off(two, c, j), +h: Li.Le(Nat.add(f, n), 31n), g: {Bt.Marked(n, f, bs, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Same(bs, cs, c, j):
  match n:
    case 0n:
      %K.some.inj(Mm.Buffers, bs, cs, g) : Same(bs, _, c, j)
      ({==}, {==})
    case 1n+(+p):
      step(p, f, bs, cs, two, c, j, sm, o, Og.near(f, p, h), +ds => q => marked(p, 1n+f, ds, cs, two, c, j, sm, o, (%Li.lineq([f, p], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}) : Li.Le(_, 31n); h), q),
        split(Me.Write(bs, 0, Og.spot(two, Nat.add(65n, Nat.double(f))), 1), p, f, two, cs, g))

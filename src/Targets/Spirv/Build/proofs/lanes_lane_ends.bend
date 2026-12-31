# What the lane knows when the pass has ended
# ===========================================
#
# Behind the operation of a turn the pass ends with Pe.End of ../../Machine/proofs/pass_end.bend, when nothing more has to be done. LEMMA keeps: what the lane had in its variables, as L.Known, Lo.code and L.Wants of ./lanes_lane.bend
# say it, it has after that too, since the values of the jump go into the frames. LEMMA watches: Top changes nothing then, when it changed nothing before the values, or has just run.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_end_facts.bend as Ef
import ./lanes_lane.bend as L

def Vs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> Nat:
  Nat.mul(l, Sl.Slice.size(two))

# The numbers of a lane: two is in the buffer 3, all slices fit, and b is the bank that it reads. vs: its variables
def Sized(+l: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.Le(1n+l, 64n), Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And(Pc.Fits(Nat.mul(64n, Sl.Slice.size(two))), Sw.Small(two))))

def Placed(+l: Nat, +two: Nat, +b: Nat, +vs: Vs()) -> Data:
  Gc.And(Tw.Is(vs, G.Base(), Gr.U(At(l, two))), Gc.And(Tw.Is(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(Tw.Is(vs, G.Bank(), Gr.U(b)), Gc.Le(b, 1n))))

def rel.is(+two: Nat) -> {U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0) == Gr.U(Sl.Slice.links(two)) : U32}:
  Equal.trans(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0), Gr.U(Nat.double(Ln.Halves(two))), Gr.U(Sl.Slice.links(two)), Gr.zero(Gr.U(Nat.double(Ln.Halves(two)))), Equal.cong(Nat, U32, x => Gr.U(x), Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)))

def placed.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +hb: Tw.Is(vs, G.Bank(), Gr.U(b)), +lb: Gc.Le(b, 1n), h: Ef.Four(two, l, vs)) -> Placed(l, two, b, vs):
  match h:
    case (_, (h1, (_, (h3, _)))):
      (h1, ((%rel.is(two) : Tw.Is(vs, G.Rel(), _); h3), (hb, lb)))

def placed(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +rm: Le.Room(vs), +hb: Tw.Is(vs, G.Bank(), Gr.U(b)), +lb: Gc.Le(b, 1n), +f: Tw.Stays(L.Fixed.code(), Gr.U(l), vs, bs), z: Sized(l, two, bs)) -> Placed(l, two, b, vs):
  match z:
    case (+hl, (+h3, _)):
      placed.of(l, two, b, vs, hb, lb, Ef.four(l, two, vs, bs, rm, hl, h3, f))

def mul.le(a: Nat, b: Nat, +c: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, c))
    case 1n+(+p) 0n:
      K.ff(Gc.Le(Nat.mul(1n+p, c), 0n), h)
    case 1n+(+p) 1n+(+q):
      Li.le([c, Nat.mul(p, c), Nat.mul(q, c)], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (mul.le(p, q, c, h), Unit{}), {==})

def one.many(+two: Nat) -> Gc.Le(Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two))):
  Li.le([Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})

# the slice of the lane is before the end of all slices
def below(+l: Nat, +two: Nat, +x: Nat, +hl: Gc.Le(1n+l, 64n), +f: Pc.Fits(Nat.mul(64n, Sl.Slice.size(two))), +lt: Gc.Le(x, Nat.mul(1n+l, Sl.Slice.size(two)))) -> Pc.Fits(x):
  Pf.fits.below(x, Nat.mul(64n, Sl.Slice.size(two)), f, K.le.trans(x, Nat.mul(1n+l, Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two)), lt, mul.le(1n+l, 64n, Sl.Slice.size(two), hl)))

# Before and after the end of the pass
# ------------------------------------

# vs, bs: behind the operation; ws, cs: after the pass
def Ended(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  Gc.And(Le.Room(vs), Gc.And(Sized(l, two, bs), Gc.And(Placed(l, two, b, vs), Gc.And(Pf.Frame(Gr.U(l), two, At(l, two), vs, bs), Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs)))))

# a word of control that is not in the frames
def stays(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +q: Nat, h: Ended(l, two, b, vs, bs, ws, cs), +o: Pf.Out(q, two, At(l, two)), +lt: Gc.Le(q, Nat.mul(1n+l, Sl.Slice.size(two)))) -> Pe.Same(bs, cs, Gr.U(q)):
  match h:
    case (+rm, ((+hl, (_, (+f, _))), (_, (+fr, +r)))):
      Pf.stays(q, Gr.U(l), two, At(l, two), vs, bs, ws, cs, rm, below(l, two, q, hl, f, lt),
        below(l, two, Nat.add(At(l, two), Sl.Slice.links(two)), hl, f, Li.le([At(l, two), Sl.Slice.links(two)], [], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, Unit{}, {==})), fr, o, r)

# after the end the lane is still where it was
def placed.after(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, h: Ended(l, two, b, vs, bs, ws, cs)) -> Placed(l, two, b, ws):
  match h:
    case (_, (_, ((h1, (h2, (h3, lb))), (_, +r)))):
      +n = Gr.U(l)
      (Lv.after(Pe.End(), Lv.Fact.exp{G.V(G.Base()), Gr.U(l), bs, Some{Gr.U(At(l, two))}}, Gr.U(l), vs, bs, ws, cs, {==}, r, h1), (Lv.after(Pe.End(), Lv.Fact.exp{G.V(G.Rel()), Gr.U(l), bs, Some{Gr.U(Sl.Slice.links(two))}}, Gr.U(l), vs, bs, ws, cs, {==}, r, h2),
        (Lv.after(Pe.End(), Lv.Fact.exp{G.V(G.Bank()), Gr.U(l), bs, Some{Gr.U(b)}}, Gr.U(l), vs, bs, ws, cs, {==}, r, h3), lb)))

# Expressions of the slice
# ------------------------

# the link j. e: its number
def link.same(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +j: Nat, +e: Sh.Exp, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(j, 128n), +e1: {Lv.Eval(e, Gr.U(l), ws, cs) == Some{Gr.U(j)} : Maybe<&2, U32>}, +e2: {Lv.Eval(e, Gr.U(l), ws, bs) == Some{Gr.U(j)} : Maybe<&2, U32>}, p: Placed(l, two, b, ws)) ->
    {Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e))}, Gr.U(l), ws, cs) == Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e))}, Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  match p:
    case (+hb, (+hr, _)):
      Pf.read.at(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e)), 0, Gr.U(l), ws, bs, cs, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), j))), Pf.link.at(Gr.U(l), two, At(l, two), j, ws, cs, hb, hr, e, e1), Pf.link.at(Gr.U(l), two, At(l, two), j, ws, bs, hb, hr, e, e2),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), j)), h, Pf.out.own(two, At(l, two), j), Li.le([At(l, two), Sl.Slice.links(two), j], [Li.Two{Li.E.v{2n}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lt, Unit{}), {==})))

def m.same(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +j: Nat, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(j, 128n)) ->
    {Lv.Eval(Tw.X(G.M(G.K(Gr.U(j)))), Gr.U(l), ws, cs) == Lv.Eval(Tw.X(G.M(G.K(Gr.U(j)))), Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  link.same(l, two, b, vs, bs, ws, cs, j, G.K(Gr.U(j)), h, lt, {==}, {==}, placed.after(l, two, b, vs, bs, ws, cs, h))

# the word c and the bank, of the first lane
def Told(+c: Nat) -> Sh.Exp:
  Tw.X(G.First(Ma.Add(G.K(Gr.U(c)), G.V(G.Bank()))))

def told.same(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +c: Nat, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(2n+c, 128n), p: Placed(l, two, b, ws)) -> {Lv.Eval(Told(c), Gr.U(l), ws, cs) == Lv.Eval(Told(c), Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  match p:
    case (+hb, (+hr, (+hk, +lb))):
      +lj : Gc.Le(1n+Nat.add(c, b), 128n) = Li.le([c, b], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{128n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{128n}, (lt, (lb, Unit{})), {==})
      Pf.read.at(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(Gr.U(c)), G.V(G.Bank())), G.V(G.Base())))), 0, Gr.U(l), ws, bs, cs, Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b))),
        Pf.first.at(Gr.U(l), two, At(l, two), c, b, ws, cs, hb, hr, hk), Pf.first.at(Gr.U(l), two, At(l, two), c, b, ws, bs, hb, hr, hk),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(Sl.Slice.links(two), Nat.add(c, b)), h, Pf.out.first(l, two, Nat.add(c, b), lj), Li.le([At(l, two), Sl.Slice.links(two), Nat.add(c, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lj, Unit{}), {==})))

# a buffer that the end of the pass does not write
def buf.same(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +c: U32, +q: U32, h: Ended(l, two, b, vs, bs, ws, cs), +w: {Lv.Leaves(Pe.End(), Lv.Fact.buf{c, Mm.Buffers.at(bs, c)}) == True{} : Bool}) -> {Me.Read(cs, c, q) == Me.Read(bs, c, q) : Maybe<&2, U32>}:
  match h:
    case (_, (_, (_, (_, +r)))):
      Pe.buf.read(bs, cs, c, q, Lv.after(Pe.End(), Lv.Fact.buf{c, Mm.Buffers.at(bs, c)}, Gr.U(l), vs, bs, ws, cs, w, r, {==}))

def link.view(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: Nat, +x: U32, +sm: Sw.Small(two), +lt: Gc.Le(1n+j, 128n), e: {Me.Read(cs, 0, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), j)))) == Some{x} : Maybe<&2, U32>}, s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> N.Lane.link(cs, two, l, Gr.U(j), x):
  match sm s:
    case Tuple{+f, _} Tuple{+u, +w}:
      (u, (w, Sw.slot.link(cs, l, two, u, j, x, f, lt, w, e)))

# a link of the lane, as the state says it
def lane.link(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +j: Nat, +x: U32, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(1n+j, 128n), k: N.Lane.link(bs, two, l, Gr.U(j), x)) -> N.Lane.link(cs, two, l, Gr.U(j), x):
  match h k:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+f, +g}}}}, Tuple{_, Tuple{_, +r}}}} Tuple{+v, Tuple{+w, +e}}:
      link.view(l, two, bs, cs, j, x, (f, g), lt, Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), j)))), Me.Read(bs, 0, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), j)))), Some{x},
        stays(l, two, b, vs, bs, ws, cs, Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), j)), h, Pf.out.own(two, At(l, two), j), Li.le([At(l, two), Sl.Slice.links(two), j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lt, Unit{}), {==})),
        Sw.link.slot(bs, l, two, v, j, x, f, w, e)), Sw.view.move(l, two, v, bs, cs, (f, g), w, Lv.after(Pe.End(), Lv.Fact.size{0, W.Size(bs, 0)}, Gr.U(l), vs, bs, ws, cs, {==}, r, {==})))

# Codes that change nothing
# -------------------------

def code.after(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, h: Ended(l, two, b, vs, bs, ws, cs), +w: {Pf.Plain(c) == True{} : Bool}, +v: {Lv.Leaves(Pe.End(), Lv.Fact.code{c, Gr.U(l), bs}) == True{} : Bool}, g: Pf.Reads(c, Gr.U(l), ws, bs, cs), s: Tw.Stays(c, Gr.U(l), vs, bs)) -> Tw.Stays(c, Gr.U(l), ws, cs):
  match h:
    case (+rm, (_, (_, (_, +r)))):
      Pf.row(c, Gr.U(l), ws, bs, cs, Pe.room(Pe.End(), Gr.U(l), vs, bs, ws, cs, rm, r), w, g, Lv.after(Pe.End(), Lv.Fact.code{c, Gr.U(l), bs}, Gr.U(l), vs, bs, ws, cs, v, r, s))

# the length of a slice, from the word of the buffer 3
def Pitch(+n: U32, +m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, +a => Me.Bin.eval(Sh.Bin.shl{}, a, 5)), b => Some{U32.add(256, b)}), b => Some{U32.mul(n, b)})

def fixed.after(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), s: Tw.Stays(L.Fixed.code(), Gr.U(l), vs, bs)) -> Tw.Stays(L.Fixed.code(), Gr.U(l), ws, cs):
  +e = buf.same(l, two, b, vs, bs, ws, cs, 3, 4, h, {==})
  code.after(L.Fixed.code(), l, two, b, vs, bs, ws, cs, h, {==}, {==},
    ({==}, (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Pitch(Gr.U(l), m), Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), e),
      (stays(l, two, b, vs, bs, ws, cs, 2n, h, Inl{Li.le([At(l, two)], [], Li.E.k{3n}, Li.E.a{Li.E.v{0n}, Li.E.k{64n}}, Unit{}, {==})}, Li.le([At(l, two), Sl.Slice.links(two)], [], Li.E.k{2n}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, Unit{}, {==})),
        (e, ({==}, ({==}, Unit{})))))), s)

def Halved(+m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, +a => Some{U32.and(a, 31)}), b => Me.Bin.eval(Sh.Bin.shr{}, G.Helper.pages(), b))

def High(+m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, m, +a => Me.Bin.eval(Sh.Bin.shr{}, a, 24))

def words.after(l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), s: Tw.Stays(G.Group.slice(L.Words.code(l)), Gr.U(l), vs, bs)) -> Tw.Stays(G.Group.slice(L.Words.code(l)), Gr.U(l), ws, cs):
  match l:
    case 0n:
      code.after(G.Group.slice(L.Words.code(0n)), 0n, two, b, vs, bs, ws, cs, h, {==}, {==},
        (m.same(0n, two, b, vs, bs, ws, cs, 48n, h, {==}), (m.same(0n, two, b, vs, bs, ws, cs, 49n, h, {==}), (m.same(0n, two, b, vs, bs, ws, cs, 119n, h, {==}),
          (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Halved(m), Lv.Eval(Tw.X(G.M(G.K(100))), 0, ws, cs), Lv.Eval(Tw.X(G.M(G.K(100))), 0, ws, bs), m.same(0n, two, b, vs, bs, ws, cs, 100n, h, {==})), Unit{})))), s)
    case 1n+(+p):
      code.after(G.Group.slice(L.Words.code(1n+p)), 1n+p, two, b, vs, bs, ws, cs, h, {==}, {==},
        ({==}, ({==}, (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Halved(High(m)), Lv.Eval(Told(52n), Gr.U(1n+p), ws, cs), Lv.Eval(Told(52n), Gr.U(1n+p), ws, bs), told.same(1n+p, two, b, vs, bs, ws, cs, 52n, h, {==}, placed.after(1n+p, two, b, vs, bs, ws, cs, h))), Unit{}))), s)

# where the cells of another lane start, from the word of the pieces
def Low(+ws: Vs(), +m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, a => Some{U32.and(a, 65535)}), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, ws, G.Me(), 0), a => Some{U32.sub(a, 1)}), +a => Maybe.bind(&2, U32, U32, Me.At(U32, ws, G.Piece(), 0), b => Some{U32.mul(a, b)})), b => Some{U32.add(a, b)})), +a => Me.Bin.eval(Sh.Bin.shl{}, a, 16))

def lo.after(l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), s: Tw.Stays(G.Group.slice(L.Lo.code(l)), Gr.U(l), vs, bs)) -> Tw.Stays(G.Group.slice(L.Lo.code(l)), Gr.U(l), ws, cs):
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      code.after(G.Group.slice(L.Lo.code(1n+p)), 1n+p, two, b, vs, bs, ws, cs, h, {==}, {==},
        (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Low(ws, m), Lv.Eval(Told(52n), Gr.U(1n+p), ws, cs), Lv.Eval(Told(52n), Gr.U(1n+p), ws, bs), told.same(1n+p, two, b, vs, bs, ws, cs, 52n, h, {==}, placed.after(1n+p, two, b, vs, bs, ws, cs, h))), Unit{}), s)

# Top, and the frame that the lane watches
# ----------------------------------------

# where the phase of the last of e entries is, of the links
def Last(+e: Nat) -> Nat:
  Nat.add(63n, Ps.Two(e))

def last.at(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: Nat, +he: Tw.Is(ws, G.Ent(), Gr.U(e))) -> {Lv.Eval(G.Last(1), n, ws, bs) == Some{Gr.U(Last(e))} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Lv.Eval(Ma.Shl(G.V(G.Ent()), 1), n, ws, bs), x => Some{U32.add(63, x)}, Gr.U(Ps.Two(e)), Some{Gr.U(Last(e))}, Lv.bind(U32, U32, Me.At(U32, ws, G.Ent(), 0), +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1), Gr.U(e), Some{Gr.U(Ps.Two(e))}, he, Pw.twice(e)),
    Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(63, Gr.U(Ps.Two(e))), Gr.U(Last(e)), Equal.sym(U32, Gr.U(Last(e)), U32.add(Gr.U(63n), Gr.U(Ps.Two(e))), Gr.nat(63n, Ps.Two(e)))))

def Quarter(+m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, m, +a => Me.Bin.eval(Sh.Bin.shr{}, a, 2))

# the same first word of the memory, and the same phase, on two buffers with the same words
def first.same(+l: Nat, +two: Nat, +ws: Vs(), +ds: Mm.Buffers, +cs: Mm.Buffers, +hb: Tw.Is(ws, G.Base(), Gr.U(At(l, two))), +h: Pe.Same(ds, cs, Gr.U(Nat.add(At(l, two), 54n)))) -> {Lv.Eval(Tw.First(), Gr.U(l), ws, cs) == Lv.Eval(Tw.First(), Gr.U(l), ws, ds) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Quarter(m), Lv.Eval(Tw.X(G.Reg(54)), Gr.U(l), ws, cs), Lv.Eval(Tw.X(G.Reg(54)), Gr.U(l), ws, ds),
    Pf.read.at(Ma.Add(G.V(G.Base()), G.K(54)), 0, Gr.U(l), ws, ds, cs, Gr.U(Nat.add(At(l, two), 54n)), Pf.machine.at(Gr.U(l), At(l, two), 54n, ws, cs, hb), Pf.machine.at(Gr.U(l), At(l, two), 54n, ws, ds, hb), h))

def phase.same(+l: Nat, +two: Nat, +e: Nat, +ws: Vs(), +ds: Mm.Buffers, +cs: Mm.Buffers, +hb: Tw.Is(ws, G.Base(), Gr.U(At(l, two))), +hr: Tw.Is(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +h: Pe.Same(ds, cs, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), Last(e)))))) ->
    {Lv.Eval(Tw.Phase(), Gr.U(l), ws, cs) == Lv.Eval(Tw.Phase(), Gr.U(l), ws, ds) : Maybe<&2, U32>}:
  Pf.read.at(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1))), 0, Gr.U(l), ws, ds, cs, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), Last(e)))),
    Pf.link.at(Gr.U(l), two, At(l, two), Last(e), ws, cs, hb, hr, G.Last(1), last.at(Gr.U(l), ws, cs, e, he)), Pf.link.at(Gr.U(l), two, At(l, two), Last(e), ws, ds, hb, hr, G.Last(1), last.at(Gr.U(l), ws, ds, e, he)), h)

# us, ds: when Top is done. The values change nothing of what Top reads
def values.after(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +ru: Le.Room(us), +hd: {Mm.Buffers.at(ds, 0) == Mm.Buffers.at(bs, 0) : Maybe<&2, Mm.Buffer>}, +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +r: Lv.Ran(Pe.Behind(), Gr.U(l), us, ds, ws, cs), s: Tw.Stays(Tw.Top(), Gr.U(l), us, ds), p: Placed(l, two, b, ws)) ->
    Tw.Stays(Tw.Top(), Gr.U(l), ws, cs):
  match p:
    case (+hb, (+hr, _)):
      +i1 = Pe.same.to(ds, bs, cs, Gr.U(Nat.add(At(l, two), 54n)), Pe.buf.read(ds, bs, 0, Gr.U(Nat.add(At(l, two), 54n)), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 0), Mm.Buffers.at(bs, 0), hd)),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(At(l, two), 54n), h, Pf.out.machine(two, At(l, two), 54n, {==}), Li.le([At(l, two), Sl.Slice.links(two)], [], Li.E.a{Li.E.v{0n}, Li.E.k{54n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, Unit{}, {==})))
      +i2 = Pe.same.to(ds, bs, cs, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), Last(e)))), Pe.buf.read(ds, bs, 0, Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), Last(e)))), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 0), Mm.Buffers.at(bs, 0), hd)),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), Last(e))), h, Pf.out.own(two, At(l, two), Last(e)), Li.le([At(l, two), Sl.Slice.links(two), e], [Li.Two{Li.E.v{2n}, Li.E.k{24n}}, Li.Two{Li.E.v{2n}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{63n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{2n}, Li.E.k{0n}}}}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (le, (le, Unit{})), {==})))
      Tw.back(Gr.U(l), ws, cs, Pe.topped.move(Gr.U(l), ws, ds, cs, Lv.after(Pe.Behind(), Lv.Fact.buf{1, Mm.Buffers.at(ds, 1)}, Gr.U(l), us, ds, ws, cs, {==}, r, {==}), first.same(l, two, ws, ds, cs, hb, i1), phase.same(l, two, e, ws, ds, cs, hb, hr, he, i2),
        Tw.facts(Gr.U(l), ws, ds, ws, ds, Pe.room(Pe.Behind(), Gr.U(l), us, ds, ws, cs, ru, r), Lv.after(Pe.Behind(), Lv.Fact.code{Tw.Top(), Gr.U(l), ds}, Gr.U(l), us, ds, ws, cs, {==}, r, s))))

# Again is 1: Top runs. Again is 0: nothing happens
def Settled(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(Tw.Is(vs, G.Again(), 1), Gc.And(Tw.Is(vs, G.Again(), 0), Tw.Stays(Tw.Top(), n, vs, bs)))

def Bare(+vs: Vs()) -> Vs():
  Me.With(U32, vs, G.Goes(), 0, 0)

def late.runs(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +a: Tw.Is(vs, G.Again(), 1), s: Hp.Ex(U32, x => Gc.And({Lv.Eval(G.V(G.Again()), n, vs, bs) == Some{x} : Maybe<&2, U32>}, Tw.Asked(Ma.Let(G.Again(), G.K(0), Tw.Top()), n, vs, bs, us, ds, U32.is_ne(x, 0))))) -> Lv.Ran(Tw.Top(), n, Me.With(U32, vs, G.Again(), 0, 0), bs, us, ds):
  match s:
    case (+x, (e, Inl{(q, _)})):
      K.ff(Lv.Ran(Tw.Top(), n, Me.With(U32, vs, G.Again(), 0, 0), bs, us, ds), Equal.sym(Bool, True{}, False{}, (%Tw.same(Me.At(U32, vs, G.Again(), 0), x, 1, e, a) : {U32.is_ne(_, 0) == False{} : Bool}; q)))
    case (+x, (_, Inr{(_, r)})):
      r

def late.one(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +a: Tw.Is(vs, G.Again(), 1), +r: Lv.Ran(Pe.Late(), n, vs, bs, us, ds)) -> Lv.Ran(Tw.Top(), n, Me.With(U32, vs, G.Again(), 0, 0), bs, us, ds):
  late.runs(n, vs, bs, us, ds, a, Tw.asked(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), Tw.Top()), n, vs, bs, us, ds, r))

def late.none(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +a: Tw.Is(vs, G.Again(), 0), +r: Lv.Ran(Pe.Late(), n, vs, bs, us, ds)) -> {Some{Me.St{vs, bs}} == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, Some{Me.St{vs, bs}}, Lv.Run(Pe.Late(), n, vs, bs), Some{Me.St{us, ds}}, Equal.sym(Maybe<&2, Me.St>, Lv.Run(Pe.Late(), n, vs, bs), Some{Me.St{vs, bs}}, Tw.when.no(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), Tw.Top()), n, vs, bs, 0, a, {==})), r)

# after it, Top changes nothing, and Again is 0
def late.after(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +rm: Le.Room(vs), +r: Lv.Ran(Pe.Late(), n, vs, bs, us, ds), a: Settled(n, vs, bs)) -> Tw.Stays(Tw.Top(), n, us, ds):
  match a:
    case Inl{+a1}:
      Tw.again(n, Me.With(U32, vs, G.Again(), 0, 0), bs, us, ds, Tw.room(vs, G.Again(), 0, rm), late.one(n, vs, bs, us, ds, a1, r))
    case Inr{(+a0, h)}:
      +e = late.none(n, vs, bs, us, ds, a0, r)
      %Lv.end.vs(vs, bs, us, ds, e) : Tw.Stays(Tw.Top(), n, _, ds)
      %Lv.end.bs(vs, bs, us, ds, e) : Tw.Stays(Tw.Top(), n, vs, _)
      h

def again.after(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +rm: Le.Room(vs), +r: Lv.Ran(Pe.Late(), n, vs, bs, us, ds), a: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0))) -> Tw.Is(us, G.Again(), 0):
  match a:
    case Inl{+a1}:
      Lv.after(Tw.Top(), Lv.Fact.exp{G.V(G.Again()), n, bs, Some{0}}, n, Me.With(U32, vs, G.Again(), 0, 0), bs, us, ds, {==}, late.one(n, vs, bs, us, ds, a1, r), Tw.there(vs, G.Again(), 0, rm, {==}))
    case Inr{+a0}:
      %Lv.end.vs(vs, bs, us, ds, late.none(n, vs, bs, us, ds, a0, r)) : Tw.Is(_, G.Again(), 0)
      a0

def settled.bare(+n: U32, +vs: Vs(), +bs: Mm.Buffers, a: Settled(n, vs, bs)) -> Settled(n, Bare(vs), bs):
  match a:
    case Inl{a1}:
      Inl{Lv.eval.to(G.V(G.Again()), G.Goes(), 0, n, vs, bs, 1, {==}, a1)}
    case Inr{(a0, h)}:
      Inr{(Lv.eval.to(G.V(G.Again()), G.Goes(), 0, n, vs, bs, 0, {==}, a0), Lv.run.with(Tw.Top(), G.Goes(), 0, {==})(n)(vs)(bs)(vs)(bs)(h))}

def top.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +rm: Le.Room(vs), a: Settled(Gr.U(l), vs, bs), p: Pe.Parts(Gr.U(l), vs, bs, ws, cs)) -> Tw.Stays(Tw.Top(), Gr.U(l), ws, cs):
  match p:
    case (+us, (+ds, (+r1, +r2))):
      +r0 = Tw.room(vs, G.Goes(), 0, rm)
      values.after(l, two, b, vs, bs, us, ds, ws, cs, e, le, h, Pe.room(Pe.Late(), Gr.U(l), Bare(vs), bs, us, ds, r0, r1), Lv.after(Pe.Late(), Lv.Fact.buf{0, Mm.Buffers.at(bs, 0)}, Gr.U(l), Bare(vs), bs, us, ds, {==}, r1, {==}), he, r2,
        late.after(Gr.U(l), Bare(vs), bs, us, ds, r0, r1, settled.bare(Gr.U(l), vs, bs, a)), placed.after(l, two, b, vs, bs, ws, cs, h))

# a variable that the end leaves
def var.after(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +i: U32, +x: U32, h: Ended(l, two, b, vs, bs, ws, cs), +w: {Lv.Leaves(Pe.End(), Lv.Fact.exp{G.V(i), Gr.U(l), bs, Some{x}}) == True{} : Bool}, v: Tw.Is(vs, i, x)) -> Tw.Is(ws, i, x):
  match h:
    case (_, (_, (_, (_, +r)))):
      Lv.after(Pe.End(), Lv.Fact.exp{G.V(i), Gr.U(l), bs, Some{x}}, Gr.U(l), vs, bs, ws, cs, w, r, v)

# LEMMA
def top.after(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +he: Tw.Is(vs, G.Ent(), Gr.U(e)), a: Settled(Gr.U(l), vs, bs)) -> Tw.Stays(Tw.Top(), Gr.U(l), ws, cs):
  match h:
    case (+rm, (+z, (+p, (+f, +r)))):
      top.of(l, two, b, vs, bs, ws, cs, e, le, (rm, (z, (p, (f, r)))), var.after(l, two, b, vs, bs, ws, cs, G.Ent(), Gr.U(e), (rm, (z, (p, (f, r)))), {==}, he), rm, a, Pe.parts(Gr.U(l), vs, bs, ws, cs, r))

# when Top does not run, its variables stay
def same.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +i: U32, +a: Tw.Is(vs, G.Again(), 0), +w: {Lv.Leaves(Pe.Behind(), Lv.Fact.exp{G.V(i), n, bs, Me.At(U32, vs, i, 0)}) == True{} : Bool}, +g: {U32.is_eq(G.Goes(), i) == False{} : Bool}, p: Pe.Parts(n, vs, bs, ws, cs)) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}:
  match p:
    case (+us, (+ds, (+r1, +r2))):
      Lv.after(Pe.Behind(), Lv.Fact.exp{G.V(i), n, bs, Me.At(U32, vs, i, 0)}, n, us, ds, ws, cs, w, r2,
        (%Lv.end.vs(Bare(vs), bs, us, ds, late.none(n, Bare(vs), bs, us, ds, Lv.eval.to(G.V(G.Again()), G.Goes(), 0, n, vs, bs, 0, {==}, a), r1)) : {Me.At(U32, _, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}; Le.with.other(vs, G.Goes(), i, 0, 0, g)))

# The variables that the end sets
# -------------------------------

def goes.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), p: Pe.Parts(n, vs, bs, ws, cs)) -> Tw.Is(ws, G.Goes(), 0):
  match p:
    case (+us, (+ds, (+r1, +r2))):
      Lv.after(Pe.Behind(), Lv.Fact.exp{G.V(G.Goes()), n, bs, Some{0}}, n, us, ds, ws, cs, {==}, r2, Lv.after(Pe.Late(), Lv.Fact.exp{G.V(G.Goes()), n, bs, Some{0}}, n, Bare(vs), bs, us, ds, {==}, r1, Tw.there(vs, G.Goes(), 0, rm, {==})))

def again.bare(+n: U32, +vs: Vs(), +bs: Mm.Buffers, a: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0))) -> Gc.Alt(Tw.Is(Bare(vs), G.Again(), 1), Tw.Is(Bare(vs), G.Again(), 0)):
  match a:
    case Inl{h}:
      Inl{Lv.eval.to(G.V(G.Again()), G.Goes(), 0, n, vs, bs, 1, {==}, h)}
    case Inr{h}:
      Inr{Lv.eval.to(G.V(G.Again()), G.Goes(), 0, n, vs, bs, 0, {==}, h)}

def again.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), a: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)), p: Pe.Parts(n, vs, bs, ws, cs)) -> Tw.Is(ws, G.Again(), 0):
  match p:
    case (+us, (+ds, (+r1, +r2))):
      Lv.after(Pe.Behind(), Lv.Fact.exp{G.V(G.Again()), n, bs, Some{0}}, n, us, ds, ws, cs, {==}, r2, again.after(n, Bare(vs), bs, us, ds, Tw.room(vs, G.Goes(), 0, rm), r1, again.bare(n, vs, bs, a)))

# the lane has turns left, or it is done
def Turns(+ws: Vs()) -> Data:
  Gc.Alt(Tw.Is(ws, Ma.Run(), 1), Tw.Is(ws, Ma.Run(), 0))

def Lefts() -> Sh.Code:
  Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End())

def Halts() -> Sh.Code:
  Ma.Let(Ma.Run(), G.K(0), Ma.End())

def run.arm(o: Bool, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +v: Tw.Is(vs, Ma.Run(), 1), h: {Lv.Arm(o, Lefts(), Halts(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Turns(ws):
  match o:
    case True{}:
      Inl{Lv.after(Lefts(), Lv.Fact.exp{G.V(Ma.Run()), n, bs, Some{1}}, n, vs, bs, ws, cs, {==}, h, v)}
    case False{}:
      Inr{(%Lv.end.vs(Me.With(U32, vs, Ma.Run(), 0, 0), bs, ws, cs, h) : Tw.Is(_, Ma.Run(), 0); Tw.there(vs, Ma.Run(), 0, rm, {==}))}

def run.last(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +v: Tw.Is(vs, Ma.Run(), 1), h: Lv.Chose(G.V(Ma.Left()), Lefts(), Halts(), Ma.End(), n, vs, bs, ws, cs)) -> Turns(ws):
  match h:
    case (+x, (+us, (+ds, (_, (arm, r))))):
      %Lv.end.vs(us, ds, ws, cs, r) : Turns(_)
      run.arm(U32.is_ne(x, 0), n, vs, bs, us, ds, rm, v, arm)

def run.step(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +v: Tw.Is(vs, Ma.Run(), 1), h: Tw.Step(Ma.Pc(), G.V(Ma.Next()), Sh.Code.if{G.V(Ma.Left()), Lefts(), Halts(), Ma.End()}, n, vs, bs, ws, cs)) -> Turns(ws):
  match h:
    case (+x, (_, r)):
      run.last(n, Me.With(U32, vs, Ma.Pc(), 0, x), bs, ws, cs, Tw.room(vs, Ma.Pc(), x, rm), Lv.eval.to(G.V(Ma.Run()), Ma.Pc(), x, n, vs, bs, 1, {==}, v), Lv.chose(G.V(Ma.Left()), Lefts(), Halts(), Ma.End(), n, Me.With(U32, vs, Ma.Pc(), 0, x), bs, ws, cs, r))

# the code before the last step
def Front() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Ma.End()}

def front(+n: U32, +x: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, v: {Lv.Eval(Ma.Lt(Pe.Op(), G.K(6)), n, vs, bs) == Some{x} : Maybe<&2, U32>}, arm: {Lv.Arm(U32.is_ne(x, 0), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> Lv.Ran(Front(), n, vs, bs, us, ds):
  Lv.bind(U32, Me.St, Lv.Eval(Ma.Lt(Pe.Op(), G.K(6)), n, vs, bs), x => Me.St.then(Lv.Arm(U32.is_ne(x, 0), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, n, vs, bs), us => ds => Some{Me.St{us, ds}}), x, Some{Me.St{us, ds}}, v,
    Lv.then(Lv.Arm(U32.is_ne(x, 0), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, n, vs, bs), us => ds => Some{Me.St{us, ds}}, us, ds, Some{Me.St{us, ds}}, arm, {==}))

def run.behind(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +v: Tw.Is(vs, Ma.Run(), 1), h: Lv.Chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, vs, bs, ws, cs)) -> Turns(ws):
  match h:
    case (+x, (+us, (+ds, (+e, (+arm, r))))):
      +f = front(n, x, vs, bs, us, ds, e, arm)
      run.step(n, us, ds, ws, cs, Pe.room(Front(), n, vs, bs, us, ds, rm, f), Lv.after(Front(), Lv.Fact.exp{G.V(Ma.Run()), n, bs, Some{1}}, n, vs, bs, us, ds, {==}, f, v), Tw.set.split(Ma.Pc(), G.V(Ma.Next()), Sh.Code.if{G.V(Ma.Left()), Lefts(), Halts(), Ma.End()}, n, us, ds, ws, cs, r))

def run.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +v: Tw.Is(vs, Ma.Run(), 1), p: Pe.Parts(n, vs, bs, ws, cs)) -> Turns(ws):
  match p:
    case (+us, (+ds, (+r1, +r2))):
      run.behind(n, us, ds, ws, cs, Pe.room(Pe.Late(), n, Bare(vs), bs, us, ds, Tw.room(vs, G.Goes(), 0, rm), r1), Lv.after(Pe.Late(), Lv.Fact.exp{G.V(Ma.Run()), n, bs, Some{1}}, n, Bare(vs), bs, us, ds, {==}, r1, Lv.eval.to(G.V(Ma.Run()), G.Goes(), 0, n, vs, bs, 1, {==}, v)),
        Lv.chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, us, ds, ws, cs, r2))

# With no entry, none is old
def aged.late(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +rm: Le.Room(vs), +he: Tw.Is(vs, G.Ent(), 0), +ha: Tw.Is(vs, G.Aged(), 0), +r: Lv.Ran(Pe.Late(), n, vs, bs, us, ds), a: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0))) -> Tw.Is(us, G.Aged(), 0):
  match a:
    case Inl{+a1}:
      Tw.aged(n, Me.With(U32, vs, G.Again(), 0, 0), bs, us, ds, Tw.room(vs, G.Again(), 0, rm), Lv.eval.to(G.V(G.Ent()), G.Again(), 0, n, vs, bs, 0, {==}, he), Lv.eval.to(G.V(G.Aged()), G.Again(), 0, n, vs, bs, 0, {==}, ha), late.one(n, vs, bs, us, ds, a1, r))
    case Inr{+a0}:
      %Lv.end.vs(vs, bs, us, ds, late.none(n, vs, bs, us, ds, a0, r)) : Tw.Is(_, G.Aged(), 0)
      ha

def aged.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +he: Tw.Is(vs, G.Ent(), 0), +ha: Tw.Is(vs, G.Aged(), 0), a: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)), p: Pe.Parts(n, vs, bs, ws, cs)) -> Tw.Is(ws, G.Aged(), 0):
  match p:
    case (+us, (+ds, (+r1, +r2))):
      Lv.after(Pe.Behind(), Lv.Fact.exp{G.V(G.Aged()), n, bs, Some{0}}, n, us, ds, ws, cs, {==}, r2,
        aged.late(n, Bare(vs), bs, us, ds, Tw.room(vs, G.Goes(), 0, rm), Lv.eval.to(G.V(G.Ent()), G.Goes(), 0, n, vs, bs, 0, {==}, he), Lv.eval.to(G.V(G.Aged()), G.Goes(), 0, n, vs, bs, 0, {==}, ha), r1, again.bare(n, vs, bs, a)))

# The phase of the last entry, and the word 0 of the machine
# ----------------------------------------------------------

def last.low(+e: Nat, +le: Gc.Le(e, 24n)) -> Gc.Le(1n+Last(e), 128n):
  Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}, Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.k{128n}, (le, (le, Unit{})), {==})

def phase.link(+l: Nat, +two: Nat, +e: Nat, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +f: Pc.Fits(Sl.Slice.size(two)), +hb: Tw.Is(ws, G.Base(), Gr.U(At(l, two))), +hr: Tw.Is(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +w: S.View.of(cs, l, two, v), s: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(Last(e)), x)>) -> Hp.Ex(U32, x => {Lv.Eval(Tw.Phase(), Gr.U(l), ws, cs) == Some{x} : Maybe<&2, U32>}):
  match s:
    case (+x, h):
      (x, Lv.bind(U32, U32, Lv.Eval(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1))), Gr.U(l), ws, cs), j => Me.Read(cs, 0, j), Gr.U(Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), Last(e)))), Some{x}, Pf.link.at(Gr.U(l), two, At(l, two), Last(e), ws, cs, hb, hr, G.Last(1), last.at(Gr.U(l), ws, cs, e, he)), Sw.link.slot(cs, l, two, v, Last(e), x, f, w, h)))

# the word of the phase is there. k: any link of the lane
def phase.there(+l: Nat, +two: Nat, +b: Nat, +e: Nat, +ws: Vs(), +cs: Mm.Buffers, +j: U32, +y: U32, +sm: Sw.Small(two), +le: Gc.Le(e, 24n), +he: Tw.Is(ws, G.Ent(), Gr.U(e)), p: Placed(l, two, b, ws), k: N.Lane.link(cs, two, l, j, y)) -> Hp.Ex(U32, x => {Lv.Eval(Tw.Phase(), Gr.U(l), ws, cs) == Some{x} : Maybe<&2, U32>}):
  match p k:
    case Tuple{+hb, Tuple{+hr, _}} Tuple{+v, Tuple{+w, _}}:
      phase.link(l, two, e, ws, cs, v, K.p2.fst(Pc.Fits(Sl.Slice.size(two)), {Nu.fits(Nm.n30(), Sl.Slice.size(two)) == True{} : Bool}, sm), hb, hr, he, w, Ln.there(cs, two, l, v, Last(e), last.low(e, le), sm, w))

# Top changes nothing, so the phase is this word
def phase.now(+n: U32, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(ws), +t: Tw.Stays(Tw.Top(), n, ws, cs), x: Hp.Ex(U32, x => {Lv.Eval(Tw.Phase(), n, ws, cs) == Some{x} : Maybe<&2, U32>})) -> Tw.Stays(G.Group.slice(L.Phase.code()), n, ws, cs):
  match x:
    case (+m, +hm):
      Tw.set.stays(G.Phase(), Tw.Last.phase(), Ma.End(), n, ws, cs, Tw.last.fix(n, ws, cs, m, hm, Tw.facts(n, ws, cs, ws, cs, rm, t)), {==})

def Mixed(+c: Maybe<&2, U32>, +m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, c, +a => Maybe.bind(&2, U32, U32, m, +x => Some{Me.Pick(a, x, 0)}))

# when Top did not run, the phase stays, and its word too
def phase.stays(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +rw: Le.Room(ws), +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +a: Tw.Is(vs, G.Again(), 0), +s: Tw.Stays(G.Group.slice(L.Phase.code()), Gr.U(l), vs, bs), q: Placed(l, two, b, ws), p: Pe.Parts(Gr.U(l), vs, bs, ws, cs)) ->
    Tw.Stays(G.Group.slice(L.Phase.code()), Gr.U(l), ws, cs):
  match q p:
    case Tuple{+hb, Tuple{+hr, _}} Tuple{+us, Tuple{+ds, Tuple{+r1, +r2}}}:
      +o = late.none(Gr.U(l), Bare(vs), bs, us, ds, Lv.eval.to(G.V(G.Again()), G.Goes(), 0, Gr.U(l), vs, bs, 0, {==}, a), r1)
      +g = phase.same(l, two, e, ws, bs, cs, hb, hr, he, stays(l, two, b, vs, bs, ws, cs, Nat.add(At(l, two), Nat.add(Sl.Slice.links(two), Last(e))), h, Pf.out.own(two, At(l, two), Last(e)), Li.le([At(l, two), Sl.Slice.links(two), Last(e)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (last.low(e, le), Unit{}), {==})))
      Pf.row(G.Group.slice(L.Phase.code()), Gr.U(l), ws, bs, cs, rw, {==}, (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Mixed(Lv.Eval(Tw.Last.ask(), Gr.U(l), ws, bs), m), Lv.Eval(Tw.Phase(), Gr.U(l), ws, cs), Lv.Eval(Tw.Phase(), Gr.U(l), ws, bs), g), Unit{}),
        Lv.after(Pe.Behind(), Lv.Fact.code{G.Group.slice(L.Phase.code()), Gr.U(l), bs}, Gr.U(l), us, ds, ws, cs, {==}, r2, (%Lv.end.vs(Bare(vs), bs, us, ds, o) : Tw.Stays(G.Group.slice(L.Phase.code()), Gr.U(l), _, bs); Lv.run.with(G.Group.slice(L.Phase.code()), G.Goes(), 0, {==})(Gr.U(l))(vs)(bs)(vs)(bs)(s))))

# a word of the machine of the lane
def machine.same(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +j: Nat, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(1n+j, 64n), p: Placed(l, two, b, ws)) ->
    {Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), G.K(Gr.U(j)))}, Gr.U(l), ws, cs) == Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), G.K(Gr.U(j)))}, Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  match p:
    case (+hb, _):
      Pf.read.at(Ma.Add(G.V(G.Base()), G.K(Gr.U(j))), 0, Gr.U(l), ws, bs, cs, Gr.U(Nat.add(At(l, two), j)), Pf.machine.at(Gr.U(l), At(l, two), j, ws, cs, hb), Pf.machine.at(Gr.U(l), At(l, two), j, ws, bs, hb),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(At(l, two), j), h, Pf.out.machine(two, At(l, two), j, lt), Li.le([At(l, two), Sl.Slice.links(two), j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{64n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lt, Unit{}), {==})))

# the word 0 of the machine, whether it is 6
def Six() -> Sh.Exp:
  Tw.X(Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)))

def six.same(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs)) -> {Lv.Eval(Six(), Gr.U(l), ws, cs) == Lv.Eval(Six(), Gr.U(l), vs, bs) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lv.Eval(Six(), Gr.U(l), ws, cs), Lv.Eval(Six(), Gr.U(l), ws, bs), Lv.Eval(Six(), Gr.U(l), vs, bs),
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, m, x => Some{Me.Bit(U32.is_eq(x, 6))}), Lv.Eval(Tw.X(Sh.Exp.at{0, G.K(0)}), Gr.U(l), ws, cs), Lv.Eval(Tw.X(Sh.Exp.at{0, G.K(0)}), Gr.U(l), ws, bs), machine.same(l, two, b, vs, bs, ws, cs, 0n, h, {==}, placed.after(l, two, b, vs, bs, ws, cs, h))),
    Lv.after(Pe.End(), Lv.Fact.exp{Six(), Gr.U(l), bs, Lv.Eval(Six(), Gr.U(l), vs, bs)}, Gr.U(l), vs, bs, ws, cs, {==}, r, {==}))

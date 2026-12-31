# The words where the end of a pass writes no value
# =================================================
#
# The values of a jump go into the frames of the lane, between the words of the machine and the links. So a word of control that is before this place or behind it stays (LEMMA away, for Miss of ./pass_end.bend), and each code that
# only reads such words has the same values (at.same).

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./banks_end.bend as Be
import ./park_pass.bend as Pp
import ./passes_count.bend as Pc
import ./lets.bend as L
import ./leaves.bend as Lv
import ./names.bend as Na
import ./places.bend as P
import ./top_twice.bend as Tw
import ./pass_end.bend as Pe

# q is before the k words from a on, or behind them
def Away(+q: Nat, +a: Nat, +k: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+q, a), Gc.Le(Nat.add(k, a), q))

def ne(+q: Nat, +a: Nat, +k: Nat, +j: Nat, +lt: Gc.Le(1n+j, k), h: Away(q, a, k)) -> {Nat.is_eq(q, Nat.add(a, j)) == False{} : Bool}:
  match h:
    case Inl{b}:
      Pp.lt.ne(q, Nat.add(a, j), Li.le([q, a, j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (b, Unit{}), {==}))
    case Inr{b}:
      Be.ne.less(Nat.add(a, j), q, Li.le([q, a, j, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{0n}, (lt, (b, Unit{})), {==}))

# s: where the slice begins, i: a word of it
def word(+s: Nat, +i: Nat, +j: Nat) -> {U32.add(Gr.U(s), U32.add(Gr.U(i), Gr.U(j))) == Gr.U(Nat.add(Nat.add(s, i), j)) : U32}:
  %Gr.nat(i, j) : {U32.add(Gr.U(s), _) == Gr.U(Nat.add(Nat.add(s, i), j)) : U32}
  %Gr.nat(s, Nat.add(i, j)) : {_ == Gr.U(Nat.add(Nat.add(s, i), j)) : U32}
  Equal.cong(Nat, U32, x => Gr.U(x), Nat.add(s, Nat.add(i, j)), Nat.add(Nat.add(s, i), j), Li.eq([s, i, j], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Unit{}, {==}, {==}))

def not(+q: Nat, +s: Nat, +i: Nat, +k: Nat, +j: Nat, +fq: Pc.Fits(q), +fa: Pc.Fits(Nat.add(Nat.add(s, i), j)), +lt: Gc.Le(1n+j, k), +h: Away(q, Nat.add(s, i), k)) -> Pe.Not(Gr.U(q), U32.add(Gr.U(s), U32.add(Gr.U(i), Gr.U(j)))):
  %Equal.sym(U32, U32.add(Gr.U(s), U32.add(Gr.U(i), Gr.U(j))), Gr.U(Nat.add(Nat.add(s, i), j)), word(s, i, j)) : Pe.Not(Gr.U(q), _)
  Pp.other.word(q, Nat.add(Nat.add(s, i), j), fq, fa, ne(q, Nat.add(s, i), k, j, lt, h))

# the first word is written without a number behind it
def not.first(+q: Nat, +s: Nat, +i: Nat, +k: Nat, +fq: Pc.Fits(q), +fa: Pc.Fits(Nat.add(Nat.add(s, i), 0n)), +lt: Gc.Le(1n, k), +h: Away(q, Nat.add(s, i), k)) -> Pe.Not(Gr.U(q), U32.add(Gr.U(s), Gr.U(i))):
  %Gr.zero(Gr.U(i)) : Pe.Not(Gr.U(q), U32.add(Gr.U(s), _))
  not(q, s, i, k, 0n, fq, fa, lt, h)

def fits.below(+a: Nat, +b: Nat, +f: Pc.Fits(b), lt: Gc.Le(a, b)) -> Pc.Fits(a):
  Nu.fits.le(Nm.n32(), a, b, lt, f)

# the last word of k from a on
def fits.in(+a: Nat, +k: Nat, +j: Nat, +f: Pc.Fits(Nat.add(k, a)), +lt: Gc.Le(1n+j, k)) -> Pc.Fits(Nat.add(a, j)):
  fits.below(Nat.add(a, j), Nat.add(k, a), f, Li.le([a, j, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, (lt, Unit{}), {==}))

def miss.one(+q: Nat, +s: Nat, +i: Nat, +fq: Pc.Fits(q), +f: Pc.Fits(Nat.add(2n, Nat.add(s, i))), +h: Away(q, Nat.add(s, i), 2n)) -> Pe.Miss(Gr.U(q), Gr.U(s), Gr.U(i), 1):
  (not.first(q, s, i, 2n, fq, fits.in(Nat.add(s, i), 2n, 0n, f, {==}), {==}, h), (not(q, s, i, 2n, 1n, fq, fits.in(Nat.add(s, i), 2n, 1n, f, {==}), {==}, h), Inl{{==}}))

def miss.two(+q: Nat, +s: Nat, +i: Nat, +fq: Pc.Fits(q), +f: Pc.Fits(Nat.add(4n, Nat.add(s, i))), +h: Away(q, Nat.add(s, i), 4n)) -> Pe.Miss(Gr.U(q), Gr.U(s), Gr.U(i), 2):
  (not.first(q, s, i, 4n, fq, fits.in(Nat.add(s, i), 4n, 0n, f, {==}), {==}, h), (not(q, s, i, 4n, 1n, fq, fits.in(Nat.add(s, i), 4n, 1n, f, {==}), {==}, h),
    Inr{(not(q, s, i, 4n, 2n, fq, fits.in(Nat.add(s, i), 4n, 2n, f, {==}), {==}, h), not(q, s, i, 4n, 3n, fq, fits.in(Nat.add(s, i), 4n, 3n, f, {==}), {==}, h))}))

# the values go into the frames of the slice that begins at the word s. i: the first word, there, for 1 or 2 values
def Frame(+n: U32, +two: Nat, +s: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, i => Gc.And(Gc.Le(64n, i), Gc.Alt(Gc.And(Pe.Aims(n, vs, bs, Gr.U(s), Gr.U(i), 1), Gc.Le(2n+i, Sl.Slice.links(two))), Gc.And(Pe.Aims(n, vs, bs, Gr.U(s), Gr.U(i), 2), Gc.Le(4n+i, Sl.Slice.links(two))))))

# before the frames, or behind them
def Out(+q: Nat, +two: Nat, +s: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+q, Nat.add(s, 64n)), Gc.Le(Nat.add(s, Sl.Slice.links(two)), q))

def out(+q: Nat, +two: Nat, +s: Nat, +i: Nat, +k: Nat, +lo: Gc.Le(64n, i), +hi: Gc.Le(Nat.add(k, i), Sl.Slice.links(two)), h: Out(q, two, s)) -> Away(q, Nat.add(s, i), k):
  match h:
    case Inl{a}:
      Inl{Li.le([q, s, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{64n}}}, Li.Two{Li.E.k{64n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (a, (lo, Unit{})), {==})}
    case Inr{a}:
      Inr{Li.le([q, s, i, k, Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{4n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{2n}}, Li.E.v{4n}}], Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{0n}, (a, (hi, Unit{})), {==})}

def fits.top(+two: Nat, +s: Nat, +i: Nat, +k: Nat, +f: Pc.Fits(Nat.add(s, Sl.Slice.links(two))), +hi: Gc.Le(Nat.add(k, i), Sl.Slice.links(two))) -> Pc.Fits(Nat.add(k, Nat.add(s, i))):
  fits.below(Nat.add(k, Nat.add(s, i)), Nat.add(s, Sl.Slice.links(two)), f, Li.le([s, i, k, Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{3n}}], Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, (hi, Unit{}), {==}))

# LEMMA
def stays(+q: Nat, +n: U32, +two: Nat, +s: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +rm: L.Room(vs), +fq: Pc.Fits(q), +f: Pc.Fits(Nat.add(s, Sl.Slice.links(two))), h: Frame(n, two, s, vs, bs), +o: Out(q, two, s), +r: Lv.Ran(Pe.End(), n, vs, bs, ws, cs)) -> Pe.Same(bs, cs, Gr.U(q)):
  match h:
    case (+i, (+lo, Inl{(a, +hi)})):
      Pe.words(n, vs, bs, ws, cs, Gr.U(s), Gr.U(i), 1, Gr.U(q), rm, a, miss.one(q, s, i, fq, fits.top(two, s, i, 2n, f, hi), out(q, two, s, i, 2n, lo, hi, o)), r)
    case (+i, (+lo, Inr{(a, +hi)})):
      Pe.words(n, vs, bs, ws, cs, Gr.U(s), Gr.U(i), 2, Gr.U(q), rm, a, miss.two(q, s, i, fq, fits.top(two, s, i, 4n, f, hi), out(q, two, s, i, 4n, lo, hi, o)), r)

# The links of a lane, and the words of its machine
# -------------------------------------------------

def size.is(+two: Nat) -> {Sl.Slice.size(two) == Nat.add(128n, Sl.Slice.links(two)) : Nat}:
  {==}

# the link j of the lane itself
def out.own(+two: Nat, +s: Nat, +j: Nat) -> Out(Nat.add(s, Nat.add(Sl.Slice.links(two), j)), two, s):
  Inr{Li.le([s, j, Sl.Slice.links(two)], [], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}, Unit{}, {==})}

# a word of its machine
def out.machine(+two: Nat, +s: Nat, +j: Nat, +lt: Gc.Le(1n+j, 64n)) -> Out(Nat.add(s, j), two, s):
  Inl{Li.le([s, j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{64n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.k{64n}}, (lt, Unit{}), {==})}

# a link of the first lane, for any lane
def out.first(l: Nat, +two: Nat, +j: Nat, +lt: Gc.Le(1n+j, 128n)) -> Out(Nat.add(Sl.Slice.links(two), j), two, Nat.mul(l, Sl.Slice.size(two))):
  match l:
    case 0n:
      Inr{Li.le([j, Sl.Slice.links(two)], [], Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==})}
    case 1n+p:
      Inl{Li.le([j, Sl.Slice.links(two), Nat.mul(p, Sl.Slice.size(two))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{128n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.k{64n}}, (lt, Unit{}), {==})}

# Values that stay
# ----------------

def read.at(+e: Sh.Exp, +b: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +v: {Lv.Eval(e, n, vs, cs) == Some{j} : Maybe<&2, U32>}, +w: {Lv.Eval(e, n, vs, bs) == Some{j} : Maybe<&2, U32>}, h: {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>}) -> {Lv.Eval(Sh.Exp.at{b, e}, n, vs, cs) == Lv.Eval(Sh.Exp.at{b, e}, n, vs, bs) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lv.Eval(Sh.Exp.at{b, e}, n, vs, cs), Me.Read(bs, b, j), Lv.Eval(Sh.Exp.at{b, e}, n, vs, bs),
    Lv.bind(U32, U32, Lv.Eval(e, n, vs, cs), i => Me.Read(cs, b, i), j, Me.Read(bs, b, j), v, h),
    Equal.sym(Maybe<&2, U32>, Lv.Eval(Sh.Exp.at{b, e}, n, vs, bs), Me.Read(bs, b, j), Lv.bind(U32, U32, Lv.Eval(e, n, vs, bs), i => Me.Read(bs, b, i), j, Me.Read(bs, b, j), w, {==})))

# a row of assignments, each of another variable
def Plain(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, +d}:
      L.Ok(i) && (Na.Row(d, i) && Plain(d))
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

# its values are the same on both buffers
def Reads(c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match c:
    case Sh.Code.set{_, +e, d}:
      Gc.And({Lv.Eval(e, n, vs, cs) == Lv.Eval(e, n, vs, bs) : Maybe<&2, U32>}, Reads(d, n, vs, bs, cs))
    case _:
      Unit

def row.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +g: {Lv.Eval(e, n, vs, cs) == Lv.Eval(e, n, vs, bs) : Maybe<&2, U32>}, f: Na.First(i, e, d, n, vs, bs), next: Tw.Stays(d, n, vs, bs) -> Tw.Stays(d, n, vs, cs)) -> Tw.Stays(Sh.Code.set{i, e, d}, n, vs, cs):
  match f:
    case (+x, (v, (a, r))):
      Tw.set.stays(i, e, d, n, vs, cs, (x, (Equal.trans(Maybe<&2, U32>, Lv.Eval(e, n, vs, cs), Lv.Eval(e, n, vs, bs), Some{x}, g, v), a)), next(r))

# LEMMA
def row(c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +rm: L.Room(vs), +w: {Plain(c) == True{} : Bool}, g: Reads(c, n, vs, bs, cs), h: Tw.Stays(c, n, vs, bs)) -> Tw.Stays(c, n, vs, cs):
  match c g:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+i, +e, +d} Tuple{+a, b}:
      +r = K.and.r(L.Ok(i), Na.Row(d, i) && Plain(d), w)
      row.set(i, e, d, n, vs, bs, cs, a, Na.first(i, e, d, n, vs, bs, K.and.l(Na.Row(d, i), Plain(d), r), L.there(vs, i, rm, K.and.l(L.Ok(i), Na.Row(d, i) && Plain(d), w)), h), z => row(d, n, vs, bs, cs, rm, K.and.r(Na.Row(d, i), Plain(d), r), b, z))
    case Sh.Code.put{+b, +i, +e, +d} _:
      K.ff(Tw.Stays(Sh.Code.put{b, i, e, d}, n, vs, cs), w)
    case Sh.Code.if{+t, +a, +b, +d} _:
      K.ff(Tw.Stays(Sh.Code.if{t, a, b, d}, n, vs, cs), w)
    case Sh.Code.switch{+e, +a, +d} _:
      K.ff(Tw.Stays(Sh.Code.switch{e, a, d}, n, vs, cs), w)
    case Sh.Code.case{+a, +d} _:
      K.ff(Tw.Stays(Sh.Code.case{a, d}, n, vs, cs), w)

# the word j of the links of the lane, and the word j of its machine
def link.at(+n: U32, +two: Nat, +s: Nat, +j: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +hb: Tw.Is(vs, G.Base(), Gr.U(s)), +hr: Tw.Is(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +e: Sh.Exp, he: {Lv.Eval(e, n, vs, bs) == Some{Gr.U(j)} : Maybe<&2, U32>}) ->
    {Lv.Eval(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e)), n, vs, bs) == Some{Gr.U(Nat.add(s, Nat.add(Sl.Slice.links(two), j)))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Base(), 0), Some{Gr.U(s)}, hb) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Rel(), 0), +a => Maybe.bind(&2, U32, U32, Lv.Eval(e, n, vs, bs), b => Some{U32.add(a, b)})), b => Some{U32.add(a, b)})) == Some{Gr.U(Nat.add(s, Nat.add(Sl.Slice.links(two), j)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Rel(), 0), Some{Gr.U(Sl.Slice.links(two))}, hr) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Lv.Eval(e, n, vs, bs), b => Some{U32.add(a, b)})), b => Some{U32.add(Gr.U(s), b)}) == Some{Gr.U(Nat.add(s, Nat.add(Sl.Slice.links(two), j)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Lv.Eval(e, n, vs, bs), Some{Gr.U(j)}, he) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Some{U32.add(Gr.U(Sl.Slice.links(two)), b)}), b => Some{U32.add(Gr.U(s), b)}) == Some{Gr.U(Nat.add(s, Nat.add(Sl.Slice.links(two), j)))} : Maybe<&2, U32>}
  %Gr.nat(Sl.Slice.links(two), j) : {Some{U32.add(Gr.U(s), _)} == Some{Gr.U(Nat.add(s, Nat.add(Sl.Slice.links(two), j)))} : Maybe<&2, U32>}
  %Gr.nat(s, Nat.add(Sl.Slice.links(two), j)) : {Some{_} == Some{Gr.U(Nat.add(s, Nat.add(Sl.Slice.links(two), j)))} : Maybe<&2, U32>}
  {==}

def machine.at(+n: U32, +s: Nat, +j: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +hb: Tw.Is(vs, G.Base(), Gr.U(s))) -> {Lv.Eval(Ma.Add(G.V(G.Base()), G.K(Gr.U(j))), n, vs, bs) == Some{Gr.U(Nat.add(s, j))} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Me.At(U32, vs, G.Base(), 0), a => Some{U32.add(a, Gr.U(j))}, Gr.U(s), Some{Gr.U(Nat.add(s, j))}, hb, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(s), Gr.U(j)), Gr.U(Nat.add(s, j)), Equal.sym(U32, Gr.U(Nat.add(s, j)), U32.add(Gr.U(s), Gr.U(j)), Gr.nat(s, j))))

# the word c and the bank of the links of the first lane
def first.at(+n: U32, +two: Nat, +s: Nat, +c: Nat, +b: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +hb: Tw.Is(vs, G.Base(), Gr.U(s)), +hr: Tw.Is(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hk: Tw.Is(vs, G.Bank(), Gr.U(b))) ->
    {Lv.Eval(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(Gr.U(c)), G.V(G.Bank())), G.V(G.Base())))), n, vs, bs) == Some{Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b)))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Base(), 0), Some{Gr.U(s)}, hb) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Rel(), 0), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Bank(), 0), b => Some{U32.add(Gr.U(c), b)}), +a => Maybe.bind(&2, U32, U32, _, b => Some{U32.sub(a, b)})), b => Some{U32.add(a, b)})), b => Some{U32.add(a, b)})) == Some{Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Rel(), 0), Some{Gr.U(Sl.Slice.links(two))}, hr) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Bank(), 0), b => Some{U32.add(Gr.U(c), b)}), +a => Some{U32.sub(a, Gr.U(s))}), b => Some{U32.add(a, b)})), b => Some{U32.add(Gr.U(s), b)}) == Some{Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Bank(), 0), Some{Gr.U(b)}, hk) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Some{U32.add(Gr.U(c), b)}), +a => Some{U32.sub(a, Gr.U(s))}), b => Some{U32.add(Gr.U(Sl.Slice.links(two)), b)}), b => Some{U32.add(Gr.U(s), b)}) == Some{Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(s), U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(U32.add(Gr.U(c), Gr.U(b)), Gr.U(s)))), Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b))),
    Equal.trans(U32, U32.add(Gr.U(s), U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(U32.add(Gr.U(c), Gr.U(b)), Gr.U(s)))), U32.add(Gr.U(c), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(b))), Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b))), P.away(Gr.U(s), Gr.U(Sl.Slice.links(two)), Gr.U(c), Gr.U(b)),
      Equal.trans(U32, U32.add(Gr.U(c), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(b))), U32.add(Gr.U(Sl.Slice.links(two)), U32.add(Gr.U(c), Gr.U(b))), Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b))), Gr.swap(Gr.U(Sl.Slice.links(two)), Gr.U(c), Gr.U(b)),
        (%Gr.nat(c, b) : {U32.add(Gr.U(Sl.Slice.links(two)), _) == Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b))) : U32}; Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b))), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(Nat.add(c, b))), Gr.nat(Sl.Slice.links(two), Nat.add(c, b)))))))

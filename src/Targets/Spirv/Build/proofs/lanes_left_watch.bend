import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/state.bend as Ls
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Ae
import ./lanes_holds.bend as H
import ./lanes_left_again.bend as La
import ./lanes_left_reads.bend as Ld
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_make_memory.bend as Mk
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

# What Top reads of a lane that works again
# =========================================
#
# Top of ./lanes_left_reads.bend: the two registers of the lane that say where its room starts and where its watched frames are, the two words that Top writes, and the frame and the phase of its last entry. The state says where the
# watched frames are (N.Cells.real), so each word of them can be read.

# THE REGISTERS. Asked of the state for a lane that leaves
def Regs(+n: Lr.Nums, +v: Mm.Buffers, s: S.Space) -> Data:
  match s:
    case S.Space{+start, _, +base, _, _, _}:
      Gc.And(Ls.Has(n, Nt.Wd.adr{start}, v, 0, 20n), Ls.Has(n, Nt.Wd.adr{base}, v, 0, 27n))

# Where the memory of the lane is
# -------------------------------

def within.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, +hi: Nat, e: Ap.Next(rest, l, s0, s, b), +a: Ap.Within(S.Space.spans(y, s0), 0n, hi), ih: Ap.Of(rest, l, s) -> Ap.Within(S.Space.spans(y, s), 0n, hi)) -> Ap.Within(S.Space.spans(y, s), 0n, hi):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Ap.Within(S.Space.spans(y, _), 0n, hi)
      a
    case False{}:
      ih(e)

def within.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +hi: Nat, e: Ap.Of(ss, l, s), h: Ap.Within(S.Spaces.spans(ss, y), 0n, hi)) -> Ap.Within(S.Space.spans(y, s), 0n, hi):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Ap.Within(S.Space.spans(y, s), 0n, hi), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = Mk.within.split(S.Space.spans(y, s0), S.Spaces.spans(rest, y), 0n, hi, h)
      within.pick(Nat.is_eq(k, l), rest, y, l, s0, s, hi, e, K.p2.fst(Ap.Within(S.Space.spans(y, s0), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi), r), e0 => within.of(rest, y, l, s, hi, e0, K.p2.snd(Ap.Within(S.Space.spans(y, s0), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi), r)))

# all spans end before the last word
def ends(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +q: Nat, z: Nd.Sized(bs, q), h: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss})) -> Ap.Within(S.Spaces.spans(ss, y), 0n, Mn.W(q)):
  match z h:
    case Tuple{+e, +lt} Tuple{_, Tuple{+n, Tuple{+en, +wi}}}:
      +s = U32.mul(U32.from_nat(q), 16384)
      +ps = {S.Spaces.spans(ss, y) : H.Spots()}
      +ns = {K.some.inj(U32, n, s, Equal.trans(Maybe<&2, U32>, Some{n}, W.Size(bs, 1), Some{s}, Equal.sym(Maybe<&2, U32>, W.Size(bs, 1), Some{n}, en), e)) : {n == s : U32}}
      +w1 = {(%Mk.half.size(q, lt) : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, _); %ns : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, U32.to_nat(U32.shrn(_, 1n))); wi) : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, Mn.W(q))}
      +w2 = Mk.within.split(shown, Ap.app(notes, ps), 0n, Mn.W(q), w1)
      K.p2.snd(Ap.Within(notes, 0n, Mn.W(q)), Ap.Within(ps, 0n, Mn.W(q)), Mk.within.split(notes, ps, 0n, Mn.W(q), K.p2.snd(Ap.Within(shown, 0n, Mn.W(q)), Ap.Within(Ap.app(notes, ps), 0n, Mn.W(q)), w2)))

def reals(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, h: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss})) -> N.Places.real(S.Spaces.spans(ss, y)):
  match h:
    case Tuple{+r, _}:
      +ps = {S.Spaces.spans(ss, y) : H.Spots()}
      +r2 = {K.p2.snd(N.Places.real(shown), N.Places.real(Ap.app(notes, ps)), Mk.real.split(shown, Ap.app(notes, ps), r)) : N.Places.real(Ap.app(notes, ps))}
      K.p2.snd(N.Places.real(notes), N.Places.real(ps), Mk.real.split(notes, ps, r2))

# THE PLACES: the watched frames are in the memory, and so is the start of the room. q: how many pages it has
def Placed(+q: Nat, s: S.Space) -> Data:
  match s:
    case S.Space{+start, _, +base, _, _, _}:
      Gc.And(Gc.And(Gc.Le(4n, Nat.sub(base, 960n)), Gc.Le(Nat.add(960n, Nat.sub(base, 960n)), Mn.W(q))), Gc.And(Gc.Le(4n, start), Gc.Le(start, Mn.W(q))))

def placed.of(+y: Rt.Layout, s: S.Space, +q: Nat, r: N.Places.real(S.Space.spans(y, s)), w: Ap.Within(S.Space.spans(y, s), 0n, Mn.W(q))) -> Placed(q, s):
  match s r w:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{+a, Tuple{+b, _}} Tuple{Tuple{_, +c}, Tuple{Tuple{_, +d}, _}}:
      ((a, c), (b, K.le.trans(start, Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), start), Mn.W(q), K.le.right(Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), start), d)))

def placed(+y: Rt.Layout, cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +s: S.Space, +q: Nat, +z: Nd.Sized(bs, q), +h: N.Cells.real(y, bs, cs), +e: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}) -> Placed(q, s):
  match cs h e:
    case S.Cells{+m, +shown, +notes, +ss} +h +e:
      placed.of(y, s, q, Ae.real.of(ss, y, l, s, e, reals(y, m, shown, notes, ss, bs, h)), within.of(ss, y, l, s, Mn.W(q), e, ends(y, m, shown, notes, ss, bs, q, z, h)))

# The words
# ---------

def word(+bs: Mm.Buffers, +a: Nat, +i: Nat, +q: Nat, +le: Gc.Le(Nat.add(960n, a), Mn.W(q)), +hi: Li.Le(1n+i, 1920n), +z: Nd.Sized(bs, q)) -> Nd.Has.word(bs, a, i):
  Nd.word(bs, a, i, Rf.read.in(bs, 1, U32.add(Ls.At(a), Gr.U(i)), Nd.there(bs, a, 960n, i, q, le, hi, z)))

def hold(+a: Nat, +two: Nat, +s: U32, +q: U32, +x: U32, +bs: Mm.Buffers, h: S.Note.is(bs, a, q, x), g: {A.Has(To.Areas(Y.Halves(two), a), 2n, q) == True{} : Bool}) -> V.Holds(2n, q, x, To.Areas(Y.Halves(two), a), s, bs):
  ((%Ls.at.u(a) : {Me.Read(bs, 1, U32.add(_, q)) == Some{x} : Maybe<&2, U32>}; h), g)

# the words of the last entry
def Last(+two: Nat, +a: Nat, +j: Nat, +wa: A.Val, +ph: A.Val, +s: U32, +bs: Mm.Buffers) -> Data:
  V.All(To.Lasts(1n+j, wa, ph), To.Areas(Y.Halves(two), a), s, bs)

def Last.words(+two: Nat, +a: Nat, +j: Nat, +s: U32, +bs: Mm.Buffers) -> Data:
  Hp.Ex(A.Val, wa => Hp.Ex(A.Val, ph => Last(two, a, j, wa, ph, s, bs)))

def last(+two: Nat, +k: Nat, +a: Nat, j: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), h8: Gc.Le(1n+j, 8n), h: Nd.Has.word(bs, a, Nat.add(2n, Nat.double(j)))) -> Last.words(two, a, j, Ln.Start(1n+k, two), bs):
  match j h8 h:
    case 0n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 65)}, (hold(a, two, Ln.Start(1n+k, two), 2, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 65n, 65, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 1n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 67)}, (hold(a, two, Ln.Start(1n+k, two), 4, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 67n, 67, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 2n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 69)}, (hold(a, two, Ln.Start(1n+k, two), 6, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 69n, 69, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 3n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 71)}, (hold(a, two, Ln.Start(1n+k, two), 8, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 71n, 71, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 4n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 73)}, (hold(a, two, Ln.Start(1n+k, two), 10, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 73n, 73, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 5n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 75)}, (hold(a, two, Ln.Start(1n+k, two), 12, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 75n, 75, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 6n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 77)}, (hold(a, two, Ln.Start(1n+k, two), 14, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 77n, 77, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 7n _ Tuple{+x, +e}:
      (A.Num{x}, (A.Num{Tk.Val(v, two, 79)}, (hold(a, two, Ln.Start(1n+k, two), 16, x, bs, e, {==}), (Tk.read(bs, two, 1n+k, v, 79n, 79, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 8n+(+i) h8 _:
      K.ff(Last.words(two, a, 8n+i, Ln.Start(1n+k, two), bs), h8)

# The areas
# ---------

def end(+a: Nat, +q: Nat, +le: Gc.Le(Nat.add(960n, a), Mn.W(q))) -> Li.Le(A.End(a, 1920), Nd.T14(q)):
  %Equal.sym(Nat, Nat.add(Nat.double(a), 1920n), 1n+Nat.add(Nat.double(a), 1919n), K.add.succ(Nat.double(a), 1919n)) : Li.Le(_, Nd.T14(q))
  Nd.before(a, 960n, 1919n, q, le, {==})

def fits(+a: Nat, +q: Nat, +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +l4: Gc.Le(4n, a), +le: Gc.Le(Nat.add(960n, a), Mn.W(q))) -> A.Area.fits(A.Area{False{}, a, 1920}):
  +g = {Nu.fits.le(Nm.n30(), A.End(a, 1920), Nd.T14(q), end(a, q, le), Nd.f30(q, lt)) : {Nu.fits(Nm.n30(), A.End(a, 1920)) == True{} : Bool}}
  (Dou.fits.times2(2n, Nm.n30(), A.End(a, 1920), g), K.le.trans(1n, 4n, a, {==}, l4))

def three(+two: Nat, +a: Nat, h: A.Areas.fine(Ln.Areas(Ln.Halves(two))), +f: A.Area.fits(A.Area{False{}, a, 1920})) -> A.Areas.fine(To.Areas(Y.Halves(two), a)):
  (x, ((c, _), (d, _))) = h
  (x, ((c, ({==}, Unit{})), (d, (({==}, Unit{}), (f, (Unit{}, Unit{}))))))

# The registers
# -------------

def some.not(q: Bool, +n: Nat, +f: {Nu.fits(Nm.n32(), 1n+n) == True{} : Bool}, +e: {U32.is_eq(Gr.U(1n+n), 0) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      +a = {Equal.cong(U32, Nat, z => U32.to_nat(z), Gr.U(1n+n), 0, No.eq.of(Gr.U(1n+n), 0, e)) : {U32.to_nat(Gr.U(1n+n)) == 0n : Nat}}
      +b = {(%Nu.fits.eq(Nm.n32(), 1n+n, f) : {_ == 0n : Nat}; a) : {1n+n == 0n : Nat}}
      Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Ld.Is.zero(z), 1n+n, 0n, b))
    case False{}:
      {==}

def not.zero(n: Nat, +f: {Nu.fits(Nm.n32(), n) == True{} : Bool}, h: Gc.Le(1n, n)) -> {U32.is_ne(Gr.U(n), 0) == True{} : Bool}:
  match n f h:
    case 0n _ h:
      K.ff({U32.is_ne(Gr.U(0n), 0) == True{} : Bool}, h)
    case 1n+(+m) +f _:
      %Equal.sym(Bool, U32.is_eq(Gr.U(1n+m), 0), False{}, some.not(U32.is_eq(Gr.U(1n+m), 0), m, f, {==})) : {Bool.not(_) == True{} : Bool}
      {==}

def room(+a: Nat, +q: Nat, +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +le: Gc.Le(a, Mn.W(q))) -> {Nu.fits(Nm.n32(), Mn.T(3n, a)) == True{} : Bool}:
  +b = {(%Mn.twice.up(1n, 13n, q) : Li.Le(Nat.double(a), _); %Fm.mul.times2(13n, q) : Li.Le(Nat.double(a), Nat.double(_)); Dou.times2.le(1n, a, Mn.W(q), le)) : Li.Le(Nat.double(a), Nd.T14(q))}
  +g = {Nu.fits.le(Nm.n30(), Nat.double(a), Nd.T14(q), b, Nd.f30(q, lt)) : {Nu.fits(Nm.n30(), Nat.double(a)) == True{} : Bool}}
  %Mn.twice.up(2n, 1n, a) : Mn.Fits(_)
  Dou.fits.times2(2n, Nm.n30(), Nat.double(a), g)

# the address of a word that is there is not 0
def far(+a: Nat, +q: Nat, +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +l4: Gc.Le(4n, a), +le: Gc.Le(a, Mn.W(q))) -> {U32.is_ne(S.Bytes(a), 0) == True{} : Bool}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {U32.is_ne(_, 0) == True{} : Bool}
  not.zero(Mn.T(3n, a), room(a, q, lt, le), K.le.trans(1n, 8n, Mn.T(3n, a), {==}, Dou.times2.le(3n, 1n, a, K.le.trans(1n, 4n, a, {==}, l4))))

# The whole
# ---------

# sa: the start of the room
def Reads(+k: Nat, +two: Nat, +j: Nat, +cs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, sa => Hp.Ex(La.Tops, i => Gc.And({Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, Ld.Top(k, two, j, cs, sa, i))))

def base.at(+two: Nat, +l: Nat, +a: Nat, +b: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +e: {Nat.add(960n, a) == b : Nat}, h: {Me.Read(v, 0, 54) == Some{S.Bytes(b)} : Maybe<&2, U32>}) -> V.Holds(0n, G.Reg.base(), A.Real(A.Ptr{2n, 1920}, To.Areas(Y.Halves(two), a)), To.Areas(Y.Halves(two), a), Ln.Start(l, two), cs):
  +g = {(%Equal.sym(U32, U32.add(S.Bytes(a), S.Bytes(960n)), S.Bytes(Nat.add(960n, a)), Mn.bytes.add(a, 960n)) : {Me.Read(v, 0, 54) == Some{_} : Maybe<&2, U32>}; %Equal.sym(Nat, Nat.add(960n, a), b, e) : {Me.Read(v, 0, 54) == Some{S.Bytes(_)} : Maybe<&2, U32>}; h) : {Me.Read(v, 0, 54) == Some{U32.add(S.Bytes(a), S.Bytes(960n))} : Maybe<&2, U32>}}
  (Sc.read.zero(v, cs, Ln.Start(l, two), Sl.Slice.size(two), 54, U32.add(S.Bytes(a), S.Bytes(960n)), Ln.fits(two, sm), vw, g), {==})

def all(+k: Nat, +two: Nat, +j: Nat, +a: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +sa: U32, +sm: Sw.Small(two), +hs: {Me.Read(v, 0, 40) == Some{sa} : Maybe<&2, U32>}, +nz: {U32.is_ne(sa, 0) == True{} : Bool}, +ft: A.Areas.fine(To.Areas(Y.Halves(two), a)), +hb: V.Holds(0n, G.Reg.base(), A.Real(A.Ptr{2n, 1920}, To.Areas(Y.Halves(two), a)), To.Areas(Y.Halves(two), a), Ln.Start(1n+k, two), cs),
    h0: Nd.Has.word(cs, a, 0n), h1: Nd.Has.word(cs, a, 1918n), hl: Last.words(two, a, j, Ln.Start(1n+k, two), cs)) -> Reads(k, two, j, cs, v):
  match h0 h1 hl:
    case Tuple{+o0, +e0} Tuple{+o1, +e1} Tuple{+wa, Tuple{+ph, +la}}:
      (sa, (La.Tops{a, o0, o1, wa, ph}, (hs, (ft, (nz, (hb, (hold(a, two, Ln.Start(1n+k, two), 0, o0, cs, e0, {==}), (hold(a, two, Ln.Start(1n+k, two), 1918, o1, cs, e1, {==}), la))))))))

def under(a: Nat, b: Nat, h: Gc.Le(1n, Nat.sub(a, b))) -> Gc.Le(b, a):
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+(+q) h:
      K.ff(Gc.Le(1n+q, 0n), h)
    case 1n+(+p) 0n _:
      {==}
    case 1n+(+p) 1n+(+q) h:
      under(p, q, h)

def back(+base: Nat, +l4: Gc.Le(4n, Nat.sub(base, 960n))) -> {Nat.add(960n, Nat.sub(base, 960n)) == base : Nat}:
  Equal.trans(Nat, Nat.add(960n, Nat.sub(base, 960n)), Nat.add(960n, Nat.sub(base, 960n)), base, {==}, K.le.sub(960n, base, under(base, 960n, K.le.trans(1n, 4n, Nat.sub(base, 960n), {==}, l4))))

def even(+j: Nat, +h8: Gc.Le(1n+j, 8n)) -> Li.Le(3n+Nat.double(j), 1920n):
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{3n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{1920n}, (h8, (h8, Unit{})), {==})

def reads.of(s: S.Space, +k: Nat, +two: Nat, +j: Nat, +n: Lr.Nums, +cs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +z: Nd.Sized(cs, q), +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +sm: Sw.Small(two), +vw: S.View.of(cs, 1n+k, two, v), +h8: Gc.Le(1n+j, 8n), p: Placed(q, s), r: Regs(n, v, s)) -> Reads(k, two, j, cs, v):
  match s p r:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{Tuple{+a4, +le}, Tuple{+s4, +sl}} Tuple{+hs, +hb}:
      +a = Nat.sub(base, 960n)
      all(k, two, j, a, cs, v, S.Bytes(start), sm, Mp.low(n, start, v, 20n, hs), far(start, q, lt, s4, sl), three(two, a, Ln.fine(two, sm), fits(a, q, lt, a4, le)), base.at(two, 1n+k, a, base, cs, v, sm, vw, back(base, a4), Mp.low(n, base, v, 27n, hb)),
        word(cs, a, 0n, q, le, {==}, z), word(cs, a, 1918n, q, le, {==}, z), last(two, k, a, j, v, cs, sm, vw, h8, word(cs, a, Nat.add(2n, Nat.double(j)), q, le, even(j, h8), z)))

def sized(+y: Rt.Layout, +cl: S.Cells, +k: Nat, +two: Nat, +j: Nat, +s: S.Space, +n: Lr.Nums, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, 1n+k, two, v), +h8: Gc.Le(1n+j, 8n), +h: N.Cells.real(y, cs, cl), +e: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Maybe<&2, S.Space>}, +r: Regs(n, v, s), z: Hp.Ex(Nat, q => Nd.Sized(cs, q))) -> Reads(k, two, j, cs, v):
  match z:
    case Tuple{+q, Tuple{+sz, +lt}}:
      reads.of(s, k, two, j, n, cs, v, q, (sz, lt), lt, sm, vw, h8, placed(y, cl, cs, 1n+k, s, q, (sz, lt), h, e), r)

# LEMMA. cl: the cells of the state, and s the memory of the lane 1 + k, which has 1 + j entries
def reads(+y: Rt.Layout, +cl: S.Cells, +k: Nat, +two: Nat, +j: Nat, +s: S.Space, +n: Lr.Nums, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, 1n+k, two, v), +h8: Gc.Le(1n+j, 8n), +h: N.Cells.real(y, cs, cl), +wh: M.Whole(cs, 1), +e: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Maybe<&2, S.Space>}, +r: Regs(n, v, s)) -> Reads(k, two, j, cs, v):
  sized(y, cl, k, two, j, s, n, cs, v, sm, vw, h8, h, e, r, Nd.pages(cs, wh))

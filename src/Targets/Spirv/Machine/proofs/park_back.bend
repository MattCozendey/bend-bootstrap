# The first lane takes its parked place back
# ==========================================
#
# LEMMA back: when the frames are back (park_turn.bend, in), the rest of Park.pass of ../group.bend comes to Clean and Top with the buffers Again and the variables Vars. The entries (ents), their frames (roots) and the
# registers (regs) are then what the parked place says; there is no parked place and no work of another lane (link).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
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
import ./park_out.bend as Po
import ./park_whole.bend as Pk

def Vals() -> Data:
  List<&2, U32>

# The text
# --------

def Regs() -> Sh.Code:
  P.Rest(1n, Tu.Back())

def Links() -> Sh.Code:
  P.Rest(1n, Regs())

def Last() -> Sh.Code:
  G.Seq(G.Clean(), G.Top())

def back.is() -> {Tu.Back() == Sh.Code.if{Sh.Exp.k{1}, Pr.Bodies(16n, False{}, 0n), Ma.End(), Regs()} : Sh.Code}:
  {==}

def regs.is(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> {Regs() == Sh.Code.if{Sh.Exp.k{1}, Re.Some.regs(Re.Eight(e, f, rp, rd, fp, al, ac, pc), False{}, 32n), Ma.End(), Links()} : Sh.Code}:
  {==}

def Sets() -> Sh.Code:
  Ma.Let(G.Aside(), G.K(0), Ma.Let(Ma.Sp(), G.K(1), Ma.Let(G.Join(), G.K(1), Last())))

def links.is() -> {Links() == G.Hold(G.K(119), G.K(0), G.Hold(G.K(17), G.K(0), Sets())) : Sh.Code}:
  {==}

# The buffers and the variables behind it
# ---------------------------------------

def Rowed(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Pr.Copied(16n, False{}, two, a, r, 0n, v)

def Unparked(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Po.D(Rowed(two, a, r, v), Po.L(two, 119n), 0)

def Again(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Po.D(Unparked(two, a, r, v), Po.L(two, 17n), 0)

def Vars(+xs: Le.Sets(), +vs: Vals()) -> Vals():
  Me.With(U32, Me.With(U32, Me.With(U32, Re.Ins(xs, vs), G.Aside(), 0, 0), Ma.Sp(), 0, 1), G.Join(), 0, 1)

def link.memory(+two: Nat, +a: Nat, +r: Nat, +u: Mm.Buffers, +i: Nat, h: Pk.Memory(two, a, r, u), +hi: W.In(u, 0, Gr.U(Po.L(two, i)))) -> Pk.Memory(two, a, r, Po.D(u, Po.L(two, i), 0)):
  (hs, (hp, hr)) = h
  +y = Gr.U(Po.L(two, i))
  (Pw.room.do(u, 0, y, 0, 0, Sl.Slice.size(two), hs, hi), (Pw.room.do(u, 0, y, 0, 1, Nat.add(Pr.Note1(two, a), 40n), hp, hi), Pw.room.do(u, 0, y, 0, 1, Nat.add(r, 16n), hr, hi)))

def memory.un(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v)) -> Pk.Memory(two, a, r, Unparked(two, a, r, v)):
  +u = Rowed(two, a, r, v)
  +m = Pk.memory.rows(False{}, two, a, r, v, h)
  link.memory(two, a, r, u, 119n, m, Po.slice.in(two, u, Pk.slice.of(two, a, r, u, m), Po.L(two, 119n), Po.link.lt(two, 119n, {==})))

def memory.again(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v)) -> Pk.Memory(two, a, r, Again(two, a, r, v)):
  +u = Unparked(two, a, r, v)
  +m = memory.un(two, a, r, v, h)
  link.memory(two, a, r, u, 17n, m, Po.slice.in(two, u, Pk.slice.of(two, a, r, u, m), Po.L(two, 17n), Po.link.lt(two, 17n, {==})))

# What the lane has again
# -----------------------

def other.link(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +y: U32) -> {Me.Read(Again(two, a, r, v), 1, y) == Me.Read(Rowed(two, a, r, v), 1, y) : Maybe<&2, U32>}:
  +u = Rowed(two, a, r, v)
  +w = Unparked(two, a, r, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Again(two, a, r, v), 1, y), Me.Read(w, 1, y), Me.Read(u, 1, y),
    Pp.stays(w, 0, Gr.U(Po.L(two, 17n)), 0, 1, y, Po.slice.in(two, w, Pk.slice.of(two, a, r, w, memory.un(two, a, r, v, h)), Po.L(two, 17n), Po.link.lt(two, 17n, {==})), {==}),
    Pp.stays(u, 0, Gr.U(Po.L(two, 119n)), 0, 1, y, Po.slice.in(two, u, Pk.slice.of(two, a, r, u, Pk.memory.rows(False{}, two, a, r, v, h)), Po.L(two, 119n), Po.link.lt(two, 119n, {==})), {==}))

# LEMMA: a word of the slice that is none of the two links
def kept(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +y: Nat, +ly: Li.Le(1n+y, Sl.Slice.size(two)), n1: {Nat.is_eq(Po.L(two, 119n), y) == False{} : Bool}, n2: {Nat.is_eq(Po.L(two, 17n), y) == False{} : Bool}) ->
  {Me.Read(Again(two, a, r, v), 0, Gr.U(y)) == Me.Read(Rowed(two, a, r, v), 0, Gr.U(y)) : Maybe<&2, U32>}:
  +u = Rowed(two, a, r, v)
  +w = Unparked(two, a, r, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Again(two, a, r, v), 0, Gr.U(y)), Me.Read(w, 0, Gr.U(y)), Me.Read(u, 0, Gr.U(y)),
    Po.near(two, w, Pk.slice.of(two, a, r, w, memory.un(two, a, r, v, h)), Po.L(two, 17n), 0, y, Po.link.lt(two, 17n, {==}), ly, n2),
    Po.near(two, u, Pk.slice.of(two, a, r, u, Pk.memory.rows(False{}, two, a, r, v, h)), Po.L(two, 119n), 0, y, Po.link.lt(two, 119n, {==}), ly, n1))

def ent.link(+i: Nat, lt: Li.Le(1n+i, 16n)) -> Li.Le(1n+Nat.add(64n, i), 80n):
  Li.lin([i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{16n}}], Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{0n}}, Li.Ex.k{80n}, {==}, (lt, {==}))

def ent.first(+i: Nat) -> Li.Le(18n, Nat.add(64n, i)):
  Li.lin([i], Nil{}, Li.Ex.k{18n}, Li.Ex.add{Li.Ex.k{64n}, Li.Ex.v{0n}}, {==}, {==})

# LEMMA: the words of the entries
def ents(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +i: Nat, +lt: Li.Le(1n+i, 16n)) -> {Me.Read(Again(two, a, r, v), 0, Gr.U(Nat.add(Pr.Ent0(two), i))) == Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), i))) : Maybe<&2, U32>}:
  +j = Nat.add(64n, i)
  +lj = ent.link(i, lt)
  Equal.trans(Maybe<&2, U32>, Me.Read(Again(two, a, r, v), 0, Gr.U(Nat.add(Pr.Ent0(two), i))), Me.Read(Rowed(two, a, r, v), 0, Gr.U(Nat.add(Pr.Ent0(two), i))), Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), i))),
    (%Equal.sym(Nat, Nat.add(Pr.Ent0(two), i), Po.L(two, j), K.add.assoc(Sl.Slice.links(two), 64n, i)) : {Me.Read(Again(two, a, r, v), 0, Gr.U(_)) == Me.Read(Rowed(two, a, r, v), 0, Gr.U(_)) : Maybe<&2, U32>};
      kept(two, a, r, v, h, Po.L(two, j), Po.link.lt(two, j, K.le.trans(1n+j, 80n, 128n, lj, {==})), Po.link.over(two, j, 119n, K.le.trans(1n+j, 80n, 119n, lj, {==})), Po.link.less(two, 17n, j, ent.first(i)))),
    Tw.got(16n, i, True{}, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, i, v, Pk.tracks(False{}, two, a, r, v, h), Pk.apart(False{}, two, a, r, aw), Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), {==}, lt, lt))

# LEMMA: the words of their frames
def roots(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +i: Nat, +lt: Li.Le(1n+i, 16n)) -> {Me.Read(Again(two, a, r, v), 1, Gr.U(Nat.add(r, i))) == Me.Read(v, 1, Gr.U(Nat.add(Nat.add(Pr.Note1(two, a), 16n), i))) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Again(two, a, r, v), 1, Gr.U(Nat.add(r, i))), Me.Read(Rowed(two, a, r, v), 1, Gr.U(Nat.add(r, i))), Me.Read(v, 1, Gr.U(Nat.add(Nat.add(Pr.Note1(two, a), 16n), i))),
    other.link(two, a, r, v, h, Gr.U(Nat.add(r, i))),
    Tw.got(16n, i, False{}, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, i, v, Pk.tracks(False{}, two, a, r, v, h), Pk.apart(False{}, two, a, r, aw), Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), {==}, lt, lt))

# LEMMA: there is no parked place, and the lane works for no other
def link.park(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v)) -> {Me.Read(Again(two, a, r, v), 0, Gr.U(Po.L(two, 119n))) == Some{0} : Maybe<&2, U32>}:
  +u = Rowed(two, a, r, v)
  +w = Unparked(two, a, r, v)
  +y = Po.L(two, 119n)
  +ly = Po.link.lt(two, 119n, {==})
  Equal.trans(Maybe<&2, U32>, Me.Read(Again(two, a, r, v), 0, Gr.U(y)), Me.Read(w, 0, Gr.U(y)), Some{0},
    Po.near(two, w, Pk.slice.of(two, a, r, w, memory.un(two, a, r, v, h)), Po.L(two, 17n), 0, y, Po.link.lt(two, 17n, {==}), ly, Po.link.less(two, 17n, 119n, {==})),
    Po.got(two, u, Pk.slice.of(two, a, r, u, Pk.memory.rows(False{}, two, a, r, v, h)), y, 0, ly))

def link.work(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v)) -> {Me.Read(Again(two, a, r, v), 0, Gr.U(Po.L(two, 17n))) == Some{0} : Maybe<&2, U32>}:
  +w = Unparked(two, a, r, v)
  Po.got(two, w, Pk.slice.of(two, a, r, w, memory.un(two, a, r, v, h)), Po.L(two, 17n), 0, Po.link.lt(two, 17n, {==}))

# The code
# --------

# the word j of the place, behind the entries and their frames, is none that they write
def root.off(+x: Nat, +r: Nat, +j: Nat, +lt: Li.Le(1n+j, 40n), h: Either<&2, &2, Li.Le(Nat.add(r, 16n), x), Li.Le(Nat.add(x, 40n), r)>) -> Tw.Off(16n, Tw.Track{1, Nat.add(x, 16n), 1, r}, 0n, 1, Nat.add(x, j)):
  match h:
    case Inl{g}:
      Inr{Inr{K.le.trans(Nat.add(r, 16n), x, Nat.add(x, j), g, K.le.add(x, j))}}
    case Inr{g}:
      Inr{Inl{(%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : Li.Le(1n+Nat.add(x, j), _); K.le.trans(1n+Nat.add(x, j), Nat.add(x, 40n), r, Tw.inner(40n, x, j, lt), g))}}

# LEMMA: the registers in the place stay until they are read
def says.rows(xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +j: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), g: Re.Fill(xs, j, 40n), s: Re.Says(xs, two, a, j, v)) -> Re.Says(xs, two, a, j, Rowed(two, a, r, v)):
  match xs g s:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{_, +z}, +rest} Tuple{+lt, gs} Tuple{e, es}:
      +y = Nat.add(Pr.Note1(two, a), j)
      (Equal.trans(Maybe<&2, U32>, Me.Read(Rowed(two, a, r, v), 1, Gr.U(y)), Me.Read(v, 1, Gr.U(y)), Some{z},
        Tw.stays(16n, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, v, Pk.tracks(False{}, two, a, r, v, h), 1, y, Re.fits.of(two, a, 40n, v, Pk.place.of(two, a, r, v, h), j, lt), {==}, Inl{{==}}, root.off(Pr.Note1(two, a), r, j, lt, aw)), e),
        says.rows(rest, two, a, r, 1n+j, v, h, aw, gs, es))

def rel.of(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, h: Pr.Base(vs, v, two, a, b)) -> Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))):
  ((_, g), _) = h
  g

def Got(+vs: Vals(), +n: U32, +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +u: Mm.Buffers) -> Data:
  K.P2({Me.Code.run(Pr.Bodies(16n, False{}, 0n), n, 0, 0, vs, v) == Some{Me.St{vs, u}} : Maybe<&2, Me.St>}, Pr.Base(vs, u, two, a, b))

def none.two(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Re.None.is(Re.Eight(e, f, rp, rd, fp, al, ac, pc), Ma.Two()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def none.rel(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Re.None.is(Re.Eight(e, f, rp, rd, fp, al, ac, pc), G.Rel()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

# the two links, and the three variables
def ends(+vs: Vals(), +n: U32, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +xs: Le.Sets(), +h: Pk.Memory(two, a, r, v), +hr: Ps.Held(Re.Ins(xs, vs), G.Rel(), Gr.U(Sl.Slice.links(two)))) ->
  {Me.Code.run(Links(), n, 0, 0, Re.Ins(xs, vs), Rowed(two, a, r, v)) == Me.Code.run(Last(), n, 0, 0, Vars(xs, vs), Again(two, a, r, v)) : Maybe<&2, Me.St>}:
  +ws = Re.Ins(xs, vs)
  +u = Rowed(two, a, r, v)
  +w = Unparked(two, a, r, v)
  +c = G.Hold(G.K(17), G.K(0), Sets())
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Links(), n, 0, 0, ws, u), Me.Code.run(c, n, 0, 0, ws, w), Me.Code.run(Last(), n, 0, 0, Vars(xs, vs), Again(two, a, r, v)),
    Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.K(119)), G.K(0), c, n, ws, u, Gr.U(Po.L(two, 119n)), 0, Pr.link(ws, u, n, two, 119n, hr), {==}, Po.slice.in(two, u, Pk.slice.of(two, a, r, u, Pk.memory.rows(False{}, two, a, r, v, h)), Po.L(two, 119n), Po.link.lt(two, 119n, {==}))),
    Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.K(17)), G.K(0), Sets(), n, ws, w, Gr.U(Po.L(two, 17n)), 0, Pr.link(ws, w, n, two, 17n, hr), {==}, Po.slice.in(two, w, Pk.slice.of(two, a, r, w, memory.un(two, a, r, v, h)), Po.L(two, 17n), Po.link.lt(two, 17n, {==}))))

def back.of(+vs: Vals(), +n: U32, +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +fa: Pc.Fits(Nat.mul(8n, a)), +h: Pk.Memory(two, a, r, v), g: Got(vs, n, v, two, a, b, Rowed(two, a, r, v)), +s: Re.Says(Re.Eight(e, f, rp, rd, fp, al, ac, pc), two, a, 32n, Rowed(two, a, r, v))) ->
  {Me.Code.run(Tu.Back(), n, 0, 0, vs, v) == Me.Code.run(Last(), n, 0, 0, Vars(Re.Eight(e, f, rp, rd, fp, al, ac, pc), vs), Again(two, a, r, v)) : Maybe<&2, Me.St>}:
  (+ro, +hu) = g
  +xs = Re.Eight(e, f, rp, rd, fp, al, ac, pc)
  +u = Rowed(two, a, r, v)
  +ws = Re.Ins(xs, vs)
  +end = Me.Code.run(Last(), n, 0, 0, Vars(xs, vs), Again(two, a, r, v))
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Tu.Back(), n, 0, 0, vs, v), Me.Code.run(Regs(), n, 0, 0, vs, u), end, Le.seq(Pr.Bodies(16n, False{}, 0n), Regs(), n, vs, v, vs, u, ro),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Regs(), n, 0, 0, vs, u), Me.Code.run(Links(), n, 0, 0, ws, u), end,
      Le.seq(Re.Some.regs(xs, False{}, 32n), Links(), n, vs, u, ws, u, Re.in(xs, vs, n, two, a, b, 32n, u, s, fa, hu, none.two(e, f, rp, rd, fp, al, ac, pc), none.rel(e, f, rp, rd, fp, al, ac, pc))),
      ends(vs, n, two, a, r, v, xs, h, Re.ins.stays(xs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), none.rel(e, f, rp, rd, fp, al, ac, pc), rel.of(vs, u, two, a, b, hu)))))

# LEMMA: the rest of the way back, up to Clean and Top
def back(+vs: Vals(), +n: U32, +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +nu: Pr.Nums(two, a, b, r), +hv: Pr.Base(vs, v, two, a, b), +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +s: Re.Says(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), two, a, 32n, v)) ->
  {Me.Code.run(Tu.Back(), n, 0, 0, vs, v) == Me.Code.run(Last(), n, 0, 0, Vars(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), vs), Again(two, a, r, v)) : Maybe<&2, Me.St>}:
  back.of(vs, n, v, two, a, b, r, Gr.U(e), f, rp, rd, fp, al, ac, pc, Pk.fits.a(two, a, b, r, nu), h, Pr.rows(16n, False{}, vs, n, two, a, b, r, 0n, v, nu, Pk.tracks(False{}, two, a, r, v, h), hv, {==}),
    says.rows(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), two, a, r, 32n, v, h, aw, Pk.eight.fill(e, f, rp, rd, fp, al, ac, pc), s))

# LEMMA: a register that the place says, but for Sp and Join, is there again
def reg(+xs: Le.Sets(), +vs: Vals(), +i: U32, +x: U32, h: Ps.Held(Re.Ins(xs, vs), i, x), n1: {U32.is_eq(G.Aside(), i) == False{} : Bool}, n2: {U32.is_eq(Ma.Sp(), i) == False{} : Bool}, n3: {U32.is_eq(G.Join(), i) == False{} : Bool}) -> Ps.Held(Vars(xs, vs), i, x):
  +w1 = Me.With(U32, Re.Ins(xs, vs), G.Aside(), 0, 0)
  +w2 = Me.With(U32, w1, Ma.Sp(), 0, 1)
  Ps.held.other(w2, G.Join(), i, x, 1, n3, Ps.held.other(w1, Ma.Sp(), i, x, 1, n2, Ps.held.other(Re.Ins(xs, vs), G.Aside(), i, x, 0, n1, h)))

def regs.of(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), h: Le.Has.all(Re.Eight(e, f, rp, rd, fp, al, ac, pc), Re.Ins(Re.Eight(e, f, rp, rd, fp, al, ac, pc), vs))) -> Le.Has.all(Re.Eight(e, f, rp, rd, fp, al, ac, pc), Vars(Re.Eight(e, f, rp, rd, fp, al, ac, pc), vs)):
  (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, _)))))))) = h
  +xs = Re.Eight(e, f, rp, rd, fp, al, ac, pc)
  (reg(xs, vs, G.Ent(), e, h1, {==}, {==}, {==}), (reg(xs, vs, G.Fc(), f, h2, {==}, {==}, {==}), (reg(xs, vs, G.Ripe(), rp, h3, {==}, {==}, {==}), (reg(xs, vs, G.Ready(), rd, h4, {==}, {==}, {==}),
    (reg(xs, vs, Ma.Fp(), fp, h5, {==}, {==}, {==}), (reg(xs, vs, Ma.Alt(), al, h6, {==}, {==}, {==}), (reg(xs, vs, Ma.Acc(), ac, h7, {==}, {==}, {==}), (reg(xs, vs, Ma.Pc(), pc, h8, {==}, {==}, {==}), Unit{}))))))))

def slots(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), +r: Le.Room(vs)) -> Re.Slots(Re.Eight(e, f, rp, rd, fp, al, ac, pc), vs):
  +u = {Unit{} : Unit}
  ((Le.there(vs, G.Ent(), r, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, u)))))))), ((Le.there(vs, G.Fc(), r, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, u))))))), ((Le.there(vs, G.Ripe(), r, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, u)))))),
    ((Le.there(vs, G.Ready(), r, {==}), ({==}, ({==}, ({==}, ({==}, u))))), ((Le.there(vs, Ma.Fp(), r, {==}), ({==}, ({==}, ({==}, u)))), ((Le.there(vs, Ma.Alt(), r, {==}), ({==}, ({==}, u))), ((Le.there(vs, Ma.Acc(), r, {==}), ({==}, u)), ((Le.there(vs, Ma.Pc(), r, {==}), u), u))))))))

# LEMMA: the eight registers
def regs(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), +r: Le.Room(vs)) -> Le.Has.all(Re.Eight(e, f, rp, rd, fp, al, ac, pc), Vars(Re.Eight(e, f, rp, rd, fp, al, ac, pc), vs)):
  regs.of(e, f, rp, rd, fp, al, ac, pc, vs, Re.has(Re.Eight(e, f, rp, rd, fp, al, ac, pc), vs, slots(e, f, rp, rd, fp, al, ac, pc, vs, r)))

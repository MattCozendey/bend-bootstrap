# The place of the first lane goes to its parked place: Park, and then the passes
# ==============================================================================
#
# LEMMA away: Park of ../group.bend runs, and then passes until the frames have gone, whatever the other lanes write in between. The parked place then holds the frames, the entries, their frames and the registers (Place);
# the lane has no work, says where the place is, and waits for the record w (Gone).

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
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./park_show.bend as Sw
import ./park_among.bend as Am

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# What the parked place holds
# ---------------------------

# u: the buffers with the frames, the entries and their frames where the lane had them. d: the buffers with the parked place at a. r: where the frames of the entries are. xs: the eight registers
def Place(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +d: Mm.Buffers) -> Data:
  K.P2(K.P2(Am.Both(Ps.Two(two), d, 1, Pw.Note0(a), u, 0, Pw.Frame0(two)), Am.Both(16n, d, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two))),
    K.P2(Am.Both(16n, d, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r), Re.Says(xs, two, a, 32n, d)))

# the parked place is the same
def Same(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers) -> Data:
  Am.Both(Am.Long(two), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a))

# the words behind the frames are the same
def Tail(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers) -> Data:
  Am.Both(40n, d, 1, Pr.Note1(two, a), v, 1, Pr.Note1(two, a))

def tail.of(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, h: Same(two, a, v, d)) -> Tail(two, a, v, d):
  Am.both.part(40n, Am.Long(two), Ps.Two(two), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a), h, (%K.add.comm(Ps.Two(two), 40n) : Li.Le(_, Am.Long(two)); K.le.refl(Am.Long(two))))

def tail.at(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, h: Tail(two, a, v, d), +j: Nat, +lt: Li.Le(1n+j, 40n)) -> {Me.Read(d, 1, Gr.U(Nat.add(Pr.Note1(two, a), j))) == Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), j))) : MU()}:
  Am.both.at(40n, j, d, 1, Pr.Note1(two, a), v, 1, Pr.Note1(two, a), h, lt)

def says.move(xs: Le.Sets(), +two: Nat, +a: Nat, +j: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +h: Tail(two, a, v, d), g: Re.Fill(xs, j, 40n), s: Re.Says(xs, two, a, j, v)) -> Re.Says(xs, two, a, j, d):
  match xs g s:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{_, +z}, +rest} Tuple{lt, gs} Tuple{e, es}:
      +y = Gr.U(Nat.add(Pr.Note1(two, a), j))
      (Equal.trans(MU(), Me.Read(d, 1, y), Me.Read(v, 1, y), Some{z}, tail.at(two, a, v, d, h, j, lt), e), says.move(rest, two, a, 1n+j, v, d, h, gs, es))

def sixteen(m: Nat, +s: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +h: Tail(two, a, v, d), +le: Li.Le(Nat.add(s, m), 40n)) -> Am.Both(m, d, 1, Nat.add(Pr.Note1(two, a), s), v, 1, Nat.add(Pr.Note1(two, a), s)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      +x = Pr.Note1(two, a)
      +l1 = {(%K.add.succ(s, p) : Li.Le(_, 40n); le) : Li.Le(1n+Nat.add(s, p), 40n)}
      ((%Equal.sym(Nat, Nat.add(Nat.add(x, s), p), Nat.add(x, Nat.add(s, p)), K.add.assoc(x, s, p)) : {Me.Read(d, 1, Gr.U(_)) == Me.Read(v, 1, Gr.U(_)) : MU()}; tail.at(two, a, v, d, h, Nat.add(s, p), l1)),
        sixteen(p, s, two, a, v, d, h, K.lt.weak(Nat.add(s, p), 40n, K.le.lt(Nat.add(s, p), 40n, l1))))

def same.frames(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +h: Same(two, a, v, d)) -> Am.Both(Ps.Two(two), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a)):
  +g = {Am.both.part(Ps.Two(two), Am.Long(two), 0n, d, 1, Pw.Note0(a), v, 1, Pw.Note0(a), h, (%Equal.sym(Nat, Nat.add(Ps.Two(two), 0n), Ps.Two(two), K.add.zero(Ps.Two(two))) : Li.Le(_, Am.Long(two)); K.le.add(Ps.Two(two), 40n))) : Am.Both(Ps.Two(two), d, 1, Nat.add(Pw.Note0(a), 0n), v, 1, Nat.add(Pw.Note0(a), 0n))}
  (%K.add.zero(Pw.Note0(a)) : Am.Both(Ps.Two(two), d, 1, _, v, 1, _); g)

# the place of d, when its frames are known, and the other words are those of v
def place.tail(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +t: Tail(two, a, v, d), f: Am.Both(Ps.Two(two), d, 1, Pw.Note0(a), u, 0, Pw.Frame0(two)), p2: Am.Both(16n, v, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two)),
  p3: Am.Both(16n, v, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r), p4: Re.Says(xs, two, a, 32n, v)) -> Place(two, a, r, xs, u, d):
  +x = Pr.Note1(two, a)
  ((f, Am.both.trans(16n, d, 1, x, v, 1, x, u, 0, Pr.Ent0(two), (%K.add.zero(x) : Am.Both(16n, d, 1, _, v, 1, _); sixteen(16n, 0n, two, a, v, d, t, {==})), p2)),
    (Am.both.trans(16n, d, 1, Nat.add(x, 16n), v, 1, Nat.add(x, 16n), u, 1, r, sixteen(16n, 16n, two, a, v, d, t, {==}), p3), says.move(xs, two, a, 32n, v, d, t, g, p4)))

# LEMMA: a parked place that nobody writes to holds what it held
def place.move(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +h: Same(two, a, v, d), p: Place(two, a, r, xs, u, v)) -> Place(two, a, r, xs, u, d):
  ((p1, p2), (p3, p4)) = p
  place.tail(two, a, r, xs, u, v, d, g, tail.of(two, a, v, d, h), Am.both.trans(Ps.Two(two), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a), u, 0, Pw.Frame0(two), same.frames(two, a, v, d, h), p1), p2, p3, p4)

# What the lane has after Park
# ----------------------------

# all but the frames is in the place
def Halfway(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +d: Mm.Buffers) -> Data:
  K.P2(K.P2(Am.Both(Ps.Two(two), d, 0, Pw.Frame0(two), u, 0, Pw.Frame0(two)), Am.Both(16n, d, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two))),
    K.P2(Am.Both(16n, d, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r), Re.Says(xs, two, a, 32n, d)))

def frame.slice(+two: Nat, +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) -> Li.Le(1n+Nat.add(Pw.Frame0(two), k), Sl.Slice.links(two)):
  Li.lin([two, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (lt, {==}))

def frame.from(+two: Nat, +k: Nat) -> Li.Le(128n, Nat.add(Pw.Frame0(two), k)):
  Li.lin([two, k], Nil{}, Li.Ex.k{128n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==})

def frames.done(m: Nat, +xs: Le.Sets(), +n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +f: {Me.Code.run(G.Show(), n, 0, 0, vs, Pk.Done(xs, two, a, r, e, w, v)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +hs: Sw.Slice(two, vs, Pk.Done(xs, two, a, r, e, w, v)),
  +h: Pk.Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +lm: Li.Le(m, Ps.Two(two))) -> Am.Both(m, ds, 0, Pw.Frame0(two), Pk.Head1(two, a, e, w, v), 0, Pw.Frame0(two)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      +y = Nat.add(Pw.Frame0(two), p)
      +z = Pk.Done(xs, two, a, r, e, w, v)
      (Equal.trans(MU(), Me.Read(ds, 0, Gr.U(y)), Me.Read(z, 0, Gr.U(y)), Me.Read(Pk.Head1(two, a, e, w, v), 0, Gr.U(y)), Sw.frame(n, two, vs, z, ws, ds, f, hs, y, frame.from(two, p), frame.slice(two, p, lm)),
        Pk.slice.kept(xs, two, a, r, e, w, v, h, le, g, y, Pp.frame.lt(two, p, lm), Pp.lt.ne(16n, y, K.le.trans(17n, 128n, y, {==}, frame.from(two, p))))),
        frames.done(p, xs, n, two, a, r, e, w, vs, v, ws, ds, f, hs, h, le, g, K.lt.weak(p, Ps.Two(two), K.le.lt(p, Ps.Two(two), lm))))

def ents.done(m: Nat, +xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +lm: Li.Le(m, 16n)) -> Am.Both(m, Pk.Done(xs, two, a, r, e, w, v), 1, Pr.Note1(two, a), Pk.Head1(two, a, e, w, v), 0, Pr.Ent0(two)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Pk.ents(xs, two, a, r, e, w, v, h, aw, le, g, p, lm), ents.done(p, xs, two, a, r, e, w, v, h, aw, le, g, K.lt.weak(p, 16n, K.le.lt(p, 16n, lm))))

def roots.done(m: Nat, +xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +lm: Li.Le(m, 16n)) -> Am.Both(m, Pk.Done(xs, two, a, r, e, w, v), 1, Nat.add(Pr.Note1(two, a), 16n), Pk.Head1(two, a, e, w, v), 1, r):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      +y = Gr.U(Nat.add(r, p))
      (Equal.trans(MU(), Me.Read(Pk.Done(xs, two, a, r, e, w, v), 1, Gr.U(Nat.add(Nat.add(Pr.Note1(two, a), 16n), p))), Me.Read(v, 1, y), Me.Read(Pk.Head1(two, a, e, w, v), 1, y), Pk.roots(xs, two, a, r, e, w, v, h, aw, le, g, p, lm),
        Equal.sym(MU(), Me.Read(Pk.Head1(two, a, e, w, v), 1, y), Me.Read(v, 1, y), Po.head.buf(two, e, w, a, v, Pk.slice.of(two, a, r, v, h), le, y))), roots.done(p, xs, two, a, r, e, w, v, h, aw, le, g, K.lt.weak(p, 16n, K.le.lt(p, 16n, lm))))

# Show leaves the memory
def shown.mem(m: Nat, +i: Nat, +n: U32, +two: Nat, +vs: Vals(), +z: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +f: {Me.Code.run(G.Show(), n, 0, 0, vs, z) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +hs: Sw.Slice(two, vs, z)) -> Am.Both(m, ds, 1, i, z, 1, i):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Sw.mem(n, two, vs, z, ws, ds, f, hs, Gr.U(Nat.add(i, p))), shown.mem(p, i, n, two, vs, z, ws, ds, f, hs))

def halfway(+xs: Le.Sets(), +n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +f: {Me.Code.run(G.Show(), n, 0, 0, vs, Pk.Done(xs, two, a, r, e, w, v)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +hs: Sw.Slice(two, vs, Pk.Done(xs, two, a, r, e, w, v)),
  +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> Halfway(two, a, r, xs, Pk.Head1(two, a, e, w, v), ds):
  +z = Pk.Done(xs, two, a, r, e, w, v)
  +u = Pk.Head1(two, a, e, w, v)
  +x = Pr.Note1(two, a)
  ((frames.done(Ps.Two(two), xs, n, two, a, r, e, w, vs, v, ws, ds, f, hs, h, le, g, K.le.refl(Ps.Two(two))),
    Am.both.trans(16n, ds, 1, x, z, 1, x, u, 0, Pr.Ent0(two), shown.mem(16n, x, n, two, vs, z, ws, ds, f, hs), ents.done(16n, xs, two, a, r, e, w, v, h, aw, le, g, {==}))),
    (Am.both.trans(16n, ds, 1, Nat.add(x, 16n), z, 1, Nat.add(x, 16n), u, 1, r, shown.mem(16n, Nat.add(x, 16n), n, two, vs, z, ws, ds, f, hs), roots.done(16n, xs, two, a, r, e, w, v, h, aw, le, g, {==})),
      says.move(xs, two, a, 32n, z, ds, shown.mem(40n, x, n, two, vs, z, ws, ds, f, hs), g, Pk.regs(xs, two, a, r, e, w, v, h, le, g))))

# All passes of a lane that is alone
# ----------------------------------

def came.all(m: Nat, +q: Nat, +out: Bool, +two: Nat, +a: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +ft: Am.To.fit(out, two, a), +en: Ro.Ends(q, two), +lm: Li.Le(m, Ps.Two(two))) -> Am.Both(m, Ro.All(q, out, two, a, v), Pt.To.buf(out), Pt.To.at(out, two, a), v, Pt.From.buf(out), Pt.From.at(out, two, a)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Ro.came(q, out, two, a, v, r, ft, en, p, lm), came.all(p, q, out, two, a, v, r, ft, en, K.lt.weak(p, Ps.Two(two), K.le.lt(p, Ps.Two(two), lm))))

# a buffer that they do not write to
def other.all(m: Nat, +q: Nat, +out: Bool, +two: Nat, +a: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +c: U32, +i: Nat, +nc: {U32.is_eq(Pt.To.buf(out), c) == False{} : Bool}) -> Am.Both(m, Ro.All(q, out, two, a, v), c, i, v, c, i):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Pt.buffer(Nat.add(Ro.Words(q), 8n), out, two, a, 0n, v, r, c, Gr.U(Nat.add(i, p)), nc), other.all(p, q, out, two, a, v, r, c, i, nc))

def tail.all(m: Nat, +q: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), +lm: Li.Le(m, 40n)) -> Am.Both(m, Ro.All(q, True{}, two, a, v), 1, Pr.Note1(two, a), v, 1, Pr.Note1(two, a)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      +x = Pr.Note1(two, a)
      (Pt.word(Nat.add(Ro.Words(q), 8n), True{}, two, a, 0n, v, r, 1, Nat.add(x, p), Tw.fits.at(40n, x, p, fy, lm), N.fits.le(Nu.n32(), x, Nat.add(x, 40n), K.le.add(x, 40n), fy), Inr{K.le.add(x, p)}), tail.all(p, q, two, a, v, r, fy, K.lt.weak(p, 40n, K.le.lt(p, 40n, lm))))

# The last pass
# -------------

# what the lane says of itself while its place is away. a: where the place is
def Idle(+two: Nat, +a: Nat) -> Le.Sets():
  [Le.Known{G.Aside(), Gr.U(Nat.mul(8n, a))}, Le.Known{G.Ent(), 0}, Le.Known{G.Join(), 0}, Le.Known{Ma.Many.var(), 0}, Le.Known{G.Taken(), 1}, Le.Known{G.Again(), 1}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}]

def Gone.vars(+two: Nat, +a: Nat) -> Le.Sets():
  Con{Le.Known{G.Stage(), 0}, Con{Le.Known{Ma.Run(), 0}, Idle(two, a)}}

def Links(+two: Nat, +a: Nat, +w: U32, +v: Mm.Buffers) -> Data:
  K.P2({Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}, {Me.Read(v, 0, Gr.U(Po.L(two, 120n))) == Some{w} : MU()})

# u: the buffers with the head of Park, whose frames and entries are those before it. ds: the buffers after Show, in the same turn
def Gone.at(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +w: U32, +u: Mm.Buffers, +ds: Mm.Buffers, +vars: Vals(), +d: Mm.Buffers) -> Data:
  K.P2(Place(two, a, r, xs, u, d), K.P2(Am.Both(Sl.Slice.size(two), d, 0, 0n, Po.D(ds, Po.L(two, 17n), 0), 0, 0n), K.P2(Links(two, a, w, d), K.P2({Me.Read(d, 0, Gr.U(Po.L(two, 17n))) == Some{0} : MU()}, Le.Has.all(Gone.vars(two, a), vars)))))

# STATEMENT of the last pass, which finds vs and v
def Gone(+n: U32, +two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +w: U32, +u: Mm.Buffers, +ds: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers) -> Type:
  Sigma<Vals(), ws => Sigma<Mm.Buffers, d => {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>} & Am.Leaves(True{}, two, a, Po.D(v, Po.L(two, 17n), 0), d) & Gone.at(two, a, r, xs, w, u, ds, ws, d)>>

# a write to the slice leaves the memory
def slice.write(m: Nat, +i: Nat, +v: Mm.Buffers, +j: U32, +x: U32, +hi: W.In(v, 0, j)) -> Am.Both(m, St.Do(v, 0, j, x), 1, i, v, 1, i):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Pp.stays(v, 0, j, x, 1, Gr.U(Nat.add(i, p)), hi, {==}), slice.write(p, i, v, j, x, hi))

def gone.vars(+two: Nat, +a: Nat, +ws: Vals(), +c: Nat, +r: Le.Room(ws), h: Le.Has.all(Idle(two, a), ws)) -> Le.Has.all(Gone.vars(two, a), Tu.Out.vars(ws, c)):
  (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, _)))))))) = h
  Le.looks(Gone.vars(two, a), [Le.Known{Ma.Run(), 0}, Le.Known{G.Stage(), 0}, Le.Known{G.CH(), Gr.U(Nat.add(c, 8n))}], ws, r, {==}, ({==}, ({==}, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, Unit{})))))))))))

def link.in(+two: Nat, +v: Mm.Buffers, r: Po.Slice(two, v)) -> W.In(v, 0, Gr.U(Po.L(two, 17n))):
  Po.slice.in(two, v, r, Po.L(two, 17n), Po.link.lt(two, 17n, {==}))

def slice.rooms(+two: Nat, +a: Nat, +v: Mm.Buffers, r: Pp.Rooms(v, two, a)) -> Po.Slice(two, v):
  (r0, _) = r
  r0

def links.gone(+two: Nat, +a: Nat, +w: U32, +ds: Mm.Buffers, +d: Mm.Buffers, +rs: Po.Slice(two, ds), h: Links(two, a, w, ds), +e: Am.Both(Sl.Slice.size(two), d, 0, 0n, Po.D(ds, Po.L(two, 17n), 0), 0, 0n)) -> K.P2(Links(two, a, w, d), {Me.Read(d, 0, Gr.U(Po.L(two, 17n))) == Some{0} : MU()}):
  (h1, h2) = h
  +z = Po.D(ds, Po.L(two, 17n), 0)
  +l7 = {Po.link.lt(two, 17n, {==}) : Li.Le(1n+Po.L(two, 17n), Sl.Slice.size(two))}
  +l9 = {Po.link.lt(two, 119n, {==}) : Li.Le(1n+Po.L(two, 119n), Sl.Slice.size(two))}
  +l0 = {Po.link.lt(two, 120n, {==}) : Li.Le(1n+Po.L(two, 120n), Sl.Slice.size(two))}
  +i7 = Gr.U(Po.L(two, 17n))
  +i9 = Gr.U(Po.L(two, 119n))
  +i0 = Gr.U(Po.L(two, 120n))
  ((Equal.trans(MU(), Me.Read(d, 0, i9), Me.Read(z, 0, i9), Some{Gr.U(Nat.mul(8n, a))}, Am.both.at(Sl.Slice.size(two), Po.L(two, 119n), d, 0, 0n, z, 0, 0n, e, l9), Equal.trans(MU(), Me.Read(z, 0, i9), Me.Read(ds, 0, i9), Some{Gr.U(Nat.mul(8n, a))}, Po.near(two, ds, rs, Po.L(two, 17n), 0, Po.L(two, 119n), l7, l9, Po.link.less(two, 17n, 119n, {==})), h1)),
    Equal.trans(MU(), Me.Read(d, 0, i0), Me.Read(z, 0, i0), Some{w}, Am.both.at(Sl.Slice.size(two), Po.L(two, 120n), d, 0, 0n, z, 0, 0n, e, l0), Equal.trans(MU(), Me.Read(z, 0, i0), Me.Read(ds, 0, i0), Some{w}, Po.near(two, ds, rs, Po.L(two, 17n), 0, Po.L(two, 120n), l7, l0, Po.link.less(two, 17n, 120n, {==})), h2))),
    Equal.trans(MU(), Me.Read(d, 0, i7), Me.Read(z, 0, i7), Some{0}, Am.both.at(Sl.Slice.size(two), Po.L(two, 17n), d, 0, 0n, z, 0, 0n, e, l7), Po.got(two, ds, rs, Po.L(two, 17n), 0, l7)))

# the buffers of the last pass. y: those of a lane that is alone
def gone.bufs(+q: Nat, +two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +w: U32, +u: Mm.Buffers, +ds: Mm.Buffers, +m: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +rs: Pp.Rooms(ds, two, a), +rm: Pp.Rooms(m, two, a), +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), +en: Ro.Ends(q, two), h: Halfway(two, a, r, xs, u, ds), l: Links(two, a, w, ds),
  n: Am.Near(two, a, m, Ro.All(q, True{}, two, a, ds)), +vars: Vals(), hv: Le.Has.all(Gone.vars(two, a), vars)) -> Gone.at(two, a, r, xs, w, u, ds, vars, Po.D(m, Po.L(two, 17n), 0)):
  ((h1, h2), (h3, h4)) = h
  (n0, +n1) = n
  +y = Ro.All(q, True{}, two, a, ds)
  +i7 = Gr.U(Po.L(two, 17n))
  +d = Po.D(m, Po.L(two, 17n), 0)
  +x = Pr.Note1(two, a)
  +im = {link.in(two, m, slice.rooms(two, a, m, rm)) : W.In(m, 0, i7)}
  +iz = {link.in(two, ds, slice.rooms(two, a, ds, rs)) : W.In(ds, 0, i7)}
  +fn = {N.fits.le(Nu.n32(), x, Nat.add(x, 40n), K.le.add(x, 40n), fy) : Pc.Fits(x)}
  +t = {Am.both.trans(40n, d, 1, x, m, 1, x, ds, 1, x, slice.write(40n, x, m, i7, 0, im), Am.both.trans(40n, m, 1, x, y, 1, x, ds, 1, x, tail.of(two, a, y, m, n1), tail.all(40n, q, two, a, ds, rs, fy, {==}))) : Tail(two, a, ds, d)}
  +f = {Am.both.trans(Ps.Two(two), d, 1, Pw.Note0(a), m, 1, Pw.Note0(a), u, 0, Pw.Frame0(two), slice.write(Ps.Two(two), Pw.Note0(a), m, i7, 0, im), Am.both.trans(Ps.Two(two), m, 1, Pw.Note0(a), y, 1, Pw.Note0(a), u, 0, Pw.Frame0(two), same.frames(two, a, y, m, n1),
    Am.both.trans(Ps.Two(two), y, 1, Pw.Note0(a), ds, 0, Pw.Frame0(two), u, 0, Pw.Frame0(two), came.all(Ps.Two(two), q, True{}, two, a, ds, rs, fn, en, K.le.refl(Ps.Two(two))), h1))) : Am.Both(Ps.Two(two), d, 1, Pw.Note0(a), u, 0, Pw.Frame0(two))}
  +e = {Am.both.do(Sl.Slice.size(two), m, ds, 0, 0n, 0, i7, 0, im, iz, Am.both.trans(Sl.Slice.size(two), m, 0, 0n, y, 0, 0n, ds, 0, 0n, n0, other.all(Sl.Slice.size(two), q, True{}, two, a, ds, rs, 0, 0n, {==}))) : Am.Both(Sl.Slice.size(two), d, 0, 0n, Po.D(ds, Po.L(two, 17n), 0), 0, 0n)}
  +k = {links.gone(two, a, w, ds, d, slice.rooms(two, a, ds, rs), l, e) : K.P2(Links(two, a, w, d), {Me.Read(d, 0, i7) == Some{0} : MU()})}
  (place.tail(two, a, r, xs, u, ds, d, g, t, f, h2, h3, h4), (e, (K.p2.fst(Links(two, a, w, d), {Me.Read(d, 0, i7) == Some{0} : MU()}, k), (K.p2.snd(Links(two, a, w, d), {Me.Read(d, 0, i7) == Some{0} : MU()}, k), hv))))

def run.gone(+n: U32, +two: Nat, +a: Nat, +c: Nat, +ws: Vals(), +v: Mm.Buffers, h: Ro.Goes(True{}, ws, two, a, c, v), fi: Ro.Fine(two, a), +lt: Li.Le(1n+c, Ps.Two(two)), +ed: {Tu.Done(two, c) == True{} : Bool}, +rm: Pp.Rooms(Pp.Moved(8n, True{}, two, a, c, v), two, a)) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, ws, v) == Some{Me.St{Tu.Out.vars(ws, c), Po.D(Pp.Moved(8n, True{}, two, a, c, v), Po.L(two, 17n), 0)}} : Maybe<&2, Me.St>}:
  (hw, ho) = h
  (+fa, (+fs, +f8)) = fi
  Tu.out(ws, n, two, a, c, v, hw, fa, Ro.fits.next(two, c, f8, lt), fs, Ro.fits.two(two, f8), ho, ed, link.in(two, Pp.Moved(8n, True{}, two, a, c, v), slice.rooms(two, a, Pp.Moved(8n, True{}, two, a, c, v), rm)))

# LEMMA: the last pass, whatever the others wrote before it. g0: the buffers that the first pass found
def gone(+q: Nat, +n: U32, +two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +w: U32, +u: Mm.Buffers, +ds: Mm.Buffers, +g0: Mm.Buffers, +c1: Nat, +ws: Vals(), +v: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +rs: Pp.Rooms(ds, two, a), +fi: Ro.Fine(two, a), +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), +en: Ro.Ends(q, two), +h: Halfway(two, a, r, xs, u, ds), +l: Links(two, a, w, ds),
  t: Am.At(q, True{}, two, a, Idle(two, a), 0n, ds, g0, c1, ws, v)) -> Gone(n, two, a, r, xs, w, u, ds, ws, v):
  (+lt, +ed) = en
  (+ec, (+go, ((+ne, _), (+hu, +rv)))) = t
  +c = Ro.Words(q)
  +e1 = {Equal.trans(Nat, c1, Nat.add(c, 0n), c, ec, K.add.zero(c)) : {c1 == c : Nat}}
  +gc = {(%e1 : Ro.Goes(True{}, ws, two, a, _, v); go) : Ro.Goes(True{}, ws, two, a, c, v)}
  +rw = {Am.rooms.goes(True{}, ws, two, a, c, v, gc) : Pp.Rooms(v, two, a)}
  +m = Pp.Moved(8n, True{}, two, a, c, v)
  +rm = {Am.rooms.moved(8n, True{}, two, a, c, v, rw) : Pp.Rooms(m, two, a)}
  +z = Pp.Moved(c, True{}, two, a, 0n, ds)
  +nm = {(%Ro.all.is(q, True{}, two, a, ds) : Am.Near(two, a, m, _); Am.near.moved(8n, True{}, two, a, c, v, z, rw, Am.rooms.moved(c, True{}, two, a, 0n, ds, rs), ne)) : Am.Near(two, a, m, Ro.All(q, True{}, two, a, ds))}
  +i7 = Gr.U(Po.L(two, 17n))
  +fn = {N.fits.le(Nu.n32(), Pr.Note1(two, a), Nat.add(Pr.Note1(two, a), 40n), K.le.add(Pr.Note1(two, a), 40n), fy) : Pc.Fits(Pr.Note1(two, a))}
  (Tu.Out.vars(ws, c), (Po.D(m, Po.L(two, 17n), 0), (run.gone(n, two, a, c, ws, v, gc, fi, lt, ed, rm),
    (+b => +x => +fx => ox => Am.do.word(m, v, 0, i7, 0, b, Gr.U(x), link.in(two, m, slice.rooms(two, a, m, rm)), link.in(two, v, slice.rooms(two, a, v, rw)), Am.moved.leaves(8n, True{}, two, a, c, v, rw, fn, b, x, fx, ox)),
      gone.bufs(q, two, a, r, xs, w, u, ds, m, g, rs, rm, fy, en, h, l, nm, Tu.Out.vars(ws, c), gone.vars(two, a, ws, c, rv, hu))))))

# Park, and all passes
# --------------------

# a word of the memory that is not in the place
def Beside(+two: Nat, +a: Nat, +x: Nat) -> Data:
  Either<&2, &2, Li.Le(1n+x, Pr.Note1(two, a)), Li.Le(Nat.add(Pr.Note1(two, a), 40n), x)>

# STATEMENT. Park runs in this turn. Then q passes and a last one, and the others may write before each of them
def Sent(+q: Nat, +n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers) -> Type:
  Sigma<Vals(), ws => Sigma<Mm.Buffers, ds => Sigma<U32, pc => {Me.Code.run(G.Show(), n, 0, 0, vs, Pk.Done(xs, two, a, r, e, w, v)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} & {Me.Code.run(G.Park(), n, 0, 0, vs, v) == Some{Me.St{Sw.Ended(ws, a, pc), ds}} : Maybe<&2, Me.St>} &
    (@+x: Nat -> Pc.Fits(x) -> Beside(two, a, x) -> {Me.Read(ds, 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}) &
    (@+g0: Mm.Buffers -> Am.Others(two, a, ds, g0) -> Am.Passes(q, True{}, n, two, a, v1 => u1 => Gone(n, two, a, r, xs, w, Pk.Head1(two, a, e, w, v), ds, v1, u1), Sw.Ended(ws, a, pc), g0))>>>

# what Park finds
def Leaving(+q: Nat, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  K.P2(K.P2(Po.Before(vs, v, two, e, w, a, b), K.P2(Le.Has.all(xs, vs), Le.Room(vs))), K.P2(K.P2(Pr.Nums(two, a, b, r), K.P2(Pk.Away(two, a, r), Li.Le(e, 8n))), K.P2(K.P2(Pk.Memory(two, a, r, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}), Ro.Ends(q, two))))

def off.outs(+x: Nat, +y: Nat, h: Either<&2, &2, Li.Le(1n+y, x), Li.Le(Nat.add(x, 40n), y)>) -> Either<&2, &2, Li.Le(1n+y, Nat.add(x, 32n)), Li.Le(Nat.add(x, 40n), y)>:
  match h:
    case Inl{g}:
      Inl{K.le.trans(1n+y, x, Nat.add(x, 32n), g, K.le.add(x, 32n))}
    case Inr{g}:
      Inr{g}

def off.ents(+x: Nat, +y: Nat, h: Either<&2, &2, Li.Le(1n+y, x), Li.Le(Nat.add(x, 40n), y)>) -> Either<&2, &2, Li.Le(1n+y, Nat.add(x, 0n)), Li.Le(Nat.add(x, 16n), y)>:
  match h:
    case Inl{g}:
      Inl{K.le.trans(1n+y, x, Nat.add(x, 0n), g, K.le.add(x, 0n))}
    case Inr{g}:
      Inr{K.le.trans(Nat.add(x, 16n), Nat.add(x, 40n), y, K.le.mono(x, 16n, 40n, {==}), g)}

def off.roots(+x: Nat, +y: Nat, h: Either<&2, &2, Li.Le(1n+y, x), Li.Le(Nat.add(x, 40n), y)>) -> Either<&2, &2, Li.Le(1n+y, Nat.add(Nat.add(x, 16n), 0n)), Li.Le(Nat.add(Nat.add(x, 16n), 16n), y)>:
  match h:
    case Inl{g}:
      Inl{K.le.trans(1n+y, x, Nat.add(Nat.add(x, 16n), 0n), g, K.le.trans(x, Nat.add(x, 16n), Nat.add(Nat.add(x, 16n), 0n), K.le.add(x, 16n), K.le.add(Nat.add(x, 16n), 0n)))}
    case Inr{g}:
      Inr{K.le.trans(Nat.add(Nat.add(x, 16n), 16n), Nat.add(x, 40n), y, Pk.note.low(x, 16n, {==}), g)}

# LEMMA: Park writes to no other word of the memory
def beside(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +x: Nat, +fx: Pc.Fits(x), +o: Beside(two, a, x)) -> {Me.Read(Pk.Done(xs, two, a, r, e, w, v), 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}:
  +y = Gr.U(x)
  +t = Pr.Note1(two, a)
  +v1 = Pk.Head1(two, a, e, w, v)
  +v2 = Pk.Entered(two, a, r, e, w, v)
  +v3 = Pk.Said(xs, two, a, r, e, w, v)
  +m1 = Pk.memory.head(two, a, r, e, w, v, h, le)
  Equal.trans(MU(), Me.Read(Pk.Done(xs, two, a, r, e, w, v), 1, y), Me.Read(v3, 1, y), Me.Read(v, 1, y), Pk.note.free(two, a, r, v3, Gr.U(Nat.mul(8n, Pk.Next(two, a))), Pk.memory.said(xs, two, a, r, e, w, v, h, le, g), y),
    Equal.trans(MU(), Me.Read(v3, 1, y), Me.Read(v2, 1, y), Me.Read(v, 1, y), Re.outs.stays(xs, two, a, 32n, 40n, v2, Pk.place.of(two, a, r, v2, Pk.memory.rows(True{}, two, a, r, v1, m1)), 1, x, fx, g, Inr{off.outs(t, x, o)}),
      Equal.trans(MU(), Me.Read(v2, 1, y), Me.Read(v1, 1, y), Me.Read(v, 1, y), Tw.stays(16n, 16n, Pr.Ents(True{}, two, a), Pr.Roots(True{}, two, a, r), 0n, v1, Pk.tracks(True{}, two, a, r, v1, m1), 1, x, fx, {==}, Inr{off.ents(t, x, o)}, Inr{off.roots(t, x, o)}),
        Po.head.buf(two, e, w, a, v, Pk.slice.of(two, a, r, v, h), le, y))))

# LEMMA: nor to the table
def head.table(+two: Nat, +e: Nat, +w: U32, +a: Nat, +v: Mm.Buffers, +h: Po.Slice(two, v), +le: Li.Le(e, 8n), +y: U32) -> {Me.Read(Po.Head(two, e, w, a, v), 3, y) == Me.Read(v, 3, y) : MU()}:
  +v1 = Po.Step1(two, e, v)
  +v2 = Po.Step2(two, e, w, v)
  +v3 = Po.Step3(two, e, w, v)
  +x1 = Po.L(two, Nat.add(63n, Ps.Two(e)))
  Equal.trans(MU(), Me.Read(Po.Head(two, e, w, a, v), 3, y), Me.Read(v3, 3, y), Me.Read(v, 3, y), Pp.stays(v3, 0, Gr.U(Po.L(two, 119n)), Gr.U(Nat.mul(8n, a)), 3, y, Po.slice.in(two, v3, Po.slice3(two, e, w, v, h, le), Po.L(two, 119n), Po.link.lt(two, 119n, {==})), {==}),
    Equal.trans(MU(), Me.Read(v3, 3, y), Me.Read(v2, 3, y), Me.Read(v, 3, y), Pp.stays(v2, 0, Gr.U(Po.L(two, 121n)), 0, 3, y, Po.slice.in(two, v2, Po.slice2(two, e, w, v, h, le), Po.L(two, 121n), Po.link.lt(two, 121n, {==})), {==}),
      Equal.trans(MU(), Me.Read(v2, 3, y), Me.Read(v1, 3, y), Me.Read(v, 3, y), Pp.stays(v1, 0, Gr.U(Po.L(two, 120n)), w, 3, y, Po.slice.in(two, v1, Po.slice1(two, e, v, h, le), Po.L(two, 120n), Po.link.lt(two, 120n, {==})), {==}),
        Pp.stays(v, 0, Gr.U(x1), 5, 3, y, Po.slice.in(two, v, h, x1, Po.ent.in(two, e, le)), {==}))))

def table(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> {Me.Read(Pk.Done(xs, two, a, r, e, w, v), 3, 4) == Me.Read(v, 3, 4) : MU()}:
  +v1 = Pk.Head1(two, a, e, w, v)
  +v2 = Pk.Entered(two, a, r, e, w, v)
  +v3 = Pk.Said(xs, two, a, r, e, w, v)
  +m1 = Pk.memory.head(two, a, r, e, w, v, h, le)
  Equal.trans(MU(), Me.Read(Pk.Done(xs, two, a, r, e, w, v), 3, 4), Me.Read(v3, 3, 4), Me.Read(v, 3, 4), Pp.stays(v3, 0, Gr.U(16n), Gr.U(Nat.mul(8n, Pk.Next(two, a))), 3, 4, Po.slice.in(two, v3, Pk.slice.of(two, a, r, v3, Pk.memory.said(xs, two, a, r, e, w, v, h, le, g)), 16n, Po.low.in(two, 16n, {==})), {==}),
    Equal.trans(MU(), Me.Read(v3, 3, 4), Me.Read(v2, 3, 4), Me.Read(v, 3, 4), Re.outs.stays(xs, two, a, 32n, 40n, v2, Pk.place.of(two, a, r, v2, Pk.memory.rows(True{}, two, a, r, v1, m1)), 3, 4n, {==}, g, Inl{{==}}),
      Equal.trans(MU(), Me.Read(v2, 3, 4), Me.Read(v1, 3, 4), Me.Read(v, 3, 4), Tw.stays(16n, 16n, Pr.Ents(True{}, two, a), Pr.Roots(True{}, two, a, r), 0n, v1, Pk.tracks(True{}, two, a, r, v1, m1), 3, 4n, {==}, {==}, Inl{{==}}, Inl{{==}}),
        head.table(two, e, w, a, v, Pk.slice.of(two, a, r, v, h), le, 4))))

def fine.of(+two: Nat, +a: Nat, +b: Nat, +r: Nat, h: Pr.Nums(two, a, b, r)) -> Ro.Fine(two, a):
  ((fa, _), (_, +fs)) = h
  (fa, (fs, N.fits.le(Nu.n32(), Nat.add(8n, Ps.Two(two)), Sl.Slice.size(two), Li.lin([two], Nil{}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==}), fs)))

def rooms.of(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, h: Pk.Memory(two, a, r, v)) -> Pp.Rooms(v, two, a):
  (hs, (hp, _)) = h
  (hs, (%K.add.assoc(Pw.Note0(a), Ps.Two(two), 40n) : Pw.Room(v, 1, _); hp))

def place.fits(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, h: Pk.Memory(two, a, r, v)) -> Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)):
  (_, ((_, (_, (_, (_, f)))), _)) = h
  f

def place.end(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, h: Pk.Memory(two, a, r, v)) -> Pw.Room(v, 1, Pp.NoteEnd(two, a)):
  K.p2.snd(Pw.Room(v, 0, Sl.Slice.size(two)), Pw.Room(v, 1, Pp.NoteEnd(two, a)), rooms.of(two, a, r, v, h))

def middle(+q: Nat, +two: Nat, h: Ro.Ends(q, two)) -> Ro.Middle(q, 0n, two):
  (l, _) = h
  (%Equal.sym(Nat, Nat.add(Ro.Words(q), 0n), Ro.Words(q), K.add.zero(Ro.Words(q))) : Li.Le(1n+_, Ps.Two(two)); l)

def goes.link(+two: Nat, +a: Nat, +vs: Vals(), +v: Mm.Buffers, h: Ro.Goes(True{}, vs, two, a, 0n, v)) -> {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}:
  (_, (_, (_, (_, e)))) = h
  e

# the variables after Show
def Vars.of(s: Me.St) -> Vals():
  match s:
    case Me.St{ws, _}:
      ws

def shown.here(+n: U32, +two: Nat, +vs: Vals(), +z: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Show(), n, 0, 0, vs, z) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, r: Sw.Shown(Su.Link{119n}, n, two, vs, z)) -> K.P2(Sw.Slice(two, ws, ds), {Me.At(U32, ws, Ma.Two(), 0) == Me.At(U32, vs, Ma.Two(), 0) : MU()}):
  (+us, (+es, (+f, (h, ((s1, _), _))))) = r
  %K.some.inj(Me.St, Me.St{us, es}, Me.St{ws, ds}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{us, es}}, Me.Code.run(G.Show(), n, 0, 0, vs, z), Some{Me.St{ws, ds}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(G.Show(), n, 0, 0, vs, z), Some{Me.St{us, es}}, f), e)) :
    K.P2(Sw.Slice(two, Vars.of(_), Sw.Bufs(_)), {Me.At(U32, Vars.of(_), Ma.Two(), 0) == Me.At(U32, vs, Ma.Two(), 0) : MU()})
  (h, s1)

def ended.sets(+a: Nat, +pc: U32) -> Le.Sets():
  [Le.Known{G.Again(), 1}, Le.Known{G.Taken(), 1}, Le.Known{Ma.Many.var(), 0}, Le.Known{Ma.Next(), pc}, Le.Known{G.CH(), 0}, Le.Known{G.Stage(), 10}, Le.Known{G.Join(), 0}, Le.Known{G.Ent(), 0}, Le.Known{G.Aside(), Gr.U(Nat.mul(8n, a))}]

def ended.has(+two: Nat, +a: Nat, +pc: U32, +ws: Vals(), +ds: Mm.Buffers, +ht: Ps.Held(ws, Ma.Two(), Gr.U(two)), h: Sw.Slice(two, ws, ds)) -> K.P2(Le.Has.all(Idle(two, a), Sw.Ended(ws, a, pc)), Le.Room(Sw.Ended(ws, a, pc))):
  ((_, +rv), ((_, (+hr, _)), _)) = h
  (Le.looks(Idle(two, a), ended.sets(a, pc), ws, rv, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (ht, (hr, Unit{}))))))))), Le.room.puts(ended.sets(a, pc), ws, rv))

def before.two(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +e: Nat, +w: U32, +a: Nat, +b: Nat, h: Po.Before(vs, v, two, e, w, a, b)) -> K.P2(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))):
  ((h1, (h2, _)), _) = h
  (h1, h2)

def pc.of(+e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), h: Le.Has.all(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), vs)) -> Ps.Held(vs, Ma.Pc(), pc):
  (_, (_, (_, (_, (_, (_, (_, (h8, _)))))))) = h
  h8

# the links of the buffers that Show finds, and leaves
def links.done(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> Links(two, a, w, Pk.Done(xs, two, a, r, e, w, v)):
  +z = Pk.Done(xs, two, a, r, e, w, v)
  +u = Pk.Head1(two, a, e, w, v)
  +y9 = Po.L(two, 119n)
  +y0 = Po.L(two, 120n)
  +hs = Pk.slice.of(two, a, r, v, h)
  (Equal.trans(MU(), Me.Read(z, 0, Gr.U(y9)), Me.Read(u, 0, Gr.U(y9)), Some{Gr.U(Nat.mul(8n, a))}, Pk.slice.kept(xs, two, a, r, e, w, v, h, le, g, y9, Po.link.lt(two, 119n, {==}), Pt.eq.flip(y9, 16n, Po.low.off(two, 119n, 16n, {==}))), Po.head.park(two, e, w, a, v, hs, le)),
    Equal.trans(MU(), Me.Read(z, 0, Gr.U(y0)), Me.Read(u, 0, Gr.U(y0)), Some{w}, Pk.slice.kept(xs, two, a, r, e, w, v, h, le, g, y0, Po.link.lt(two, 120n, {==}), Pt.eq.flip(y0, 16n, Po.low.off(two, 120n, 16n, {==}))), Po.head.wait(two, e, w, a, v, hs, le)))

# the state between Park and the first pass
def Parted(+n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +pc: U32) -> Data:
  K.P2(K.P2({Me.Code.run(G.Show(), n, 0, 0, vs, Pk.Done(xs, two, a, r, e, w, v)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, {Me.Code.run(G.Park(), n, 0, 0, vs, v) == Some{Me.St{Sw.Ended(ws, a, pc), ds}} : Maybe<&2, Me.St>}),
    K.P2(K.P2(Halfway(two, a, r, xs, Pk.Head1(two, a, e, w, v), ds), Links(two, a, w, ds)), K.P2(Ro.Goes(True{}, Sw.Ended(ws, a, pc), two, a, 0n, ds), K.P2(Le.Has.all(Idle(two, a), Sw.Ended(ws, a, pc)), Le.Room(Sw.Ended(ws, a, pc))))))

def parted.of(+n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +le: Li.Le(e, 8n), +hs: Sw.Slice(two, vs, Pk.Done(xs, two, a, r, e, w, v)), +ht: Ps.Held(vs, Ma.Two(), Gr.U(two)),
  +pk: {Me.Code.run(G.Park(), n, 0, 0, vs, v) == Me.Code.run(Po.Fin(), n, 0, 0, vs, Pk.Done(xs, two, a, r, e, w, v)) : Maybe<&2, Me.St>}, f: Sw.Fined(n, two, a, vs, Pk.Done(xs, two, a, r, e, w, v))) -> Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, U32, pc => Parted(n, two, a, r, e, w, xs, vs, v, ws, ds, pc)>>>:
  (+ws, (+ds, (+f1, (+pc, (+f2, +go))))) = f
  +z = Pk.Done(xs, two, a, r, e, w, v)
  +sh = {shown.here(n, two, vs, z, ws, ds, f1, Su.calm(G.Show(), n, Sw.E0(), 0n, two, Su.Link{119n}, Sw.Stay(), vs, z, hs, {==}, {==})) : K.P2(Sw.Slice(two, ws, ds), {Me.At(U32, ws, Ma.Two(), 0) == Me.At(U32, vs, Ma.Two(), 0) : MU()})}
  +ld = {links.done(xs, two, a, r, e, w, v, h, le, g) : Links(two, a, w, z)}
  +y9 = Gr.U(Po.L(two, 119n))
  +y0 = Gr.U(Po.L(two, 120n))
  (ws, (ds, (pc, ((f1, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park(), n, 0, 0, vs, v), Me.Code.run(Po.Fin(), n, 0, 0, vs, z), Some{Me.St{Sw.Ended(ws, a, pc), ds}}, pk, f2)),
    ((halfway(xs, n, two, a, r, e, w, vs, v, ws, ds, f1, hs, h, aw, le, g),
      (goes.link(two, a, Sw.Ended(ws, a, pc), ds, go), Equal.trans(MU(), Me.Read(ds, 0, y0), Me.Read(z, 0, y0), Some{w}, Sw.wait(n, two, vs, z, ws, ds, f1, hs), K.p2.snd({Me.Read(z, 0, y9) == Some{Gr.U(Nat.mul(8n, a))} : MU()}, {Me.Read(z, 0, y0) == Some{w} : MU()}, ld)))),
      (go, ended.has(two, a, pc, ws, ds, Equal.trans(MU(), Me.At(U32, ws, Ma.Two(), 0), Me.At(U32, vs, Ma.Two(), 0), Some{Gr.U(two)}, K.p2.snd(Sw.Slice(two, ws, ds), {Me.At(U32, ws, Ma.Two(), 0) == Me.At(U32, vs, Ma.Two(), 0) : MU()}, sh), ht), K.p2.fst(Sw.Slice(two, ws, ds), {Me.At(U32, ws, Ma.Two(), 0) == Me.At(U32, vs, Ma.Two(), 0) : MU()}, sh))))))))

def sent.of(+q: Nat, +n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +h: Pk.Memory(two, a, r, v), +le: Li.Le(e, 8n), +hs: Sw.Slice(two, vs, Pk.Done(xs, two, a, r, e, w, v)), +fi: Ro.Fine(two, a), +en: Ro.Ends(q, two),
  p: Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, U32, pc => Parted(n, two, a, r, e, w, xs, vs, v, ws, ds, pc)>>>) -> Sent(q, n, two, a, r, e, w, xs, vs, v):
  (+ws, (+ds, (+pc, ((+f1, +f2), ((+hw, +l), (+go, (+hu, +rv))))))) = p
  +z = Pk.Done(xs, two, a, r, e, w, v)
  +fy = {place.fits(two, a, r, v, h) : Pc.Fits(Nat.add(Pr.Note1(two, a), 40n))}
  +fn = {N.fits.le(Nu.n32(), Pr.Note1(two, a), Nat.add(Pr.Note1(two, a), 40n), K.le.add(Pr.Note1(two, a), 40n), fy) : Pc.Fits(Pr.Note1(two, a))}
  +es = Sw.Ended(ws, a, pc)
  +rs = {Am.rooms.goes(True{}, es, two, a, 0n, ds, go) : Pp.Rooms(ds, two, a)}
  (ws, (ds, (pc, (f1, (f2, (+x => +fx => +o => Equal.trans(MU(), Me.Read(ds, 1, Gr.U(x)), Me.Read(z, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), Sw.mem(n, two, vs, z, ws, ds, f1, hs, Gr.U(x)), beside(xs, two, a, r, e, w, v, h, le, g, x, fx, o)),
    +g0 => +ot => Am.passes(q, True{}, n, two, a, v1 => u1 => Gone(n, two, a, r, xs, w, Pk.Head1(two, a, e, w, v), ds, v1, u1), Idle(two, a), 0n, es, g0, ds, Am.goes.others(True{}, es, two, a, 0n, ds, g0, go, ot), fi, K.p2.fst(Am.Near(two, a, g0, ds), Am.Kin(ds, g0), ot), rs, fn, middle(q, two, en), hu, rv, {==},
      +c1 => +vs1 => +v1 => t => gone(q, n, two, a, r, xs, w, Pk.Head1(two, a, e, w, v), ds, g0, c1, vs1, v1, g, rs, fi, fy, en, hw, l, t))))))))

# LEMMA away: the lane gives its place away
def away(+q: Nat, +n: U32, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: Nat, +w: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), +v: Mm.Buffers, h: Leaving(q, two, a, b, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), vs, v)) ->
  Sent(q, n, two, a, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), vs, v):
  ((+hb, (+hx, +rv)), ((+nu, (+aw, +le)), ((+hm, +h4), +en))) = h
  +xs = Pk.Eight(e, f, rp, rd, fp, al, ac, pc)
  +g = {Pk.eight.fill(e, f, rp, rd, fp, al, ac, pc) : Re.Fill(xs, 32n, 40n)}
  +z = Pk.Done(xs, two, a, r, e, w, v)
  +md = {Pk.memory.done(xs, two, a, r, e, w, v, hm, le, g) : Pk.Memory(two, a, r, z)}
  +tr = {before.two(vs, v, two, e, w, a, b, hb) : K.P2(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))))}
  +ht = {K.p2.fst(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), tr) : Ps.Held(vs, Ma.Two(), Gr.U(two))}
  +hr = {K.p2.snd(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), tr) : Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +hs = {(({==}, rv), ((Unit{}, (hr, Unit{})), (Pk.slice.of(two, a, r, z, md), Equal.trans(MU(), Me.Read(z, 3, 4), Me.Read(v, 3, 4), Some{Gr.U(two)}, table(xs, two, a, r, e, w, v, hm, le, g), h4)))) : Sw.Slice(two, vs, z)}
  +ld = {links.done(xs, two, a, r, e, w, v, hm, le, g) : Links(two, a, w, z)}
  sent.of(q, n, two, a, r, e, w, xs, vs, v, g, hm, le, hs, fine.of(two, a, b, r, nu), en,
    parted.of(n, two, a, r, e, w, xs, vs, v, g, hm, aw, le, hs, ht, Pk.parks(vs, n, v, two, a, b, r, e, w, f, rp, rd, fp, al, ac, pc, hb, nu, hm, le, hx),
      Sw.fin(n, two, a, vs, z, pc, pc.of(e, f, rp, rd, fp, al, ac, pc, vs, hx), ht, hs, K.p2.fst({Me.Read(z, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}, {Me.Read(z, 0, Gr.U(Po.L(two, 120n))) == Some{w} : MU()}, ld), place.end(two, a, r, z, md))))

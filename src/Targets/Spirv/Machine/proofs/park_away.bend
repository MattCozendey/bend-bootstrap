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

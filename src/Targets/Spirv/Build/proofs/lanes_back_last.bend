# The last pass of the way back
# =============================
#
# Park.pass puts the last frames, the entries, the list and the registers back, then Clean and Top run. park_home.bend says what the words of the place are then. Here is the run itself, with the buffers at each point. v: the view
# of the slice when the way back begins (nobody else writes while the lane runs); two, a, b, r: as in Returning of park_home.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# The buffers
# -----------

# all frames are back; and with the entries, the list and the two words
def Framed(+p: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Ro.All(p, False{}, two, a, v)

def Placed(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Bk.Again(two, a, r, Framed(p, two, a, v))

def rooms(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v)) -> Pp.Rooms(v, two, a):
  Aw.rooms.of(two, a, r, v, hm)

def kin(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v)) -> Am.Kin(v, Framed(p, two, a, v)):
  Am.kin.moved(Nat.add(Ro.Words(p), 8n), False{}, two, a, 0n, v, rooms(two, a, r, v, hm))

def framed.memory(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v)) -> Pk.Memory(two, a, r, Framed(p, two, a, v)):
  Ho.memory.kin(two, a, r, v, Framed(p, two, a, v), kin(p, two, a, r, v, hm), hm)

def size.of(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, h: Pk.Memory(two, a, r, v)) -> Pc.Fits(Sl.Slice.size(two)):
  ((_, (_, (_, (_, f)))), _) = h
  f

# LEMMA low: the first 64 words of control are as they were
def low(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v), +y: Nat, +ly: Li.Le(1n+y, 64n)) -> {Me.Read(Placed(p, two, a, r, v), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : MU()}:
  +m = Framed(p, two, a, v)
  +mm = {framed.memory(p, two, a, r, v, hm) : Pk.Memory(two, a, r, m)}
  +l8 = {K.le.trans(1n+y, 64n, 128n, ly, {==}) : Li.Le(1n+y, 128n)}
  +fs = {size.of(two, a, r, v, hm) : Pc.Fits(Sl.Slice.size(two))}
  +li = {Po.low.in(two, y, l8) : Li.Le(1n+y, Sl.Slice.size(two))}
  Equal.trans(MU(), Me.Read(Placed(p, two, a, r, v), 0, Gr.U(y)), Me.Read(m, 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)),
    Equal.trans(MU(), Me.Read(Placed(p, two, a, r, v), 0, Gr.U(y)), Me.Read(Bk.Rowed(two, a, r, m), 0, Gr.U(y)), Me.Read(m, 0, Gr.U(y)), Bk.kept(two, a, r, m, mm, y, li, Po.low.off(two, 119n, y, l8), Po.low.off(two, 17n, y, l8)),
      Tw.stays(16n, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, m, Pk.tracks(False{}, two, a, r, m, mm), 0, y, Po.fits(two, fs, y, li), {==}, Inr{Inl{K.le.trans(1n+y, 128n, Nat.add(Pr.Ent0(two), 0n), l8, Li.lin([two], Nil{}, Li.Ex.k{128n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.k{0n}}, {==}, {==}))}}, Inl{{==}})),
    Ho.all.word(p, two, a, v, m, rooms(two, a, r, v, hm), fs, Am.near.refl(two, a, m), y, li, Inl{K.le.trans(1n+y, 128n, Nat.add(Pw.Frame0(two), 0n), l8, Aw.frame.from(two, 0n))}))

# LEMMA mem: a word of the memory outside of the list is as it was
def mem(+p: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, r, v), +x: Nat, +fx: Pc.Fits(x), o: Ho.Beside(r, x)) -> {Me.Read(Placed(p, two, a, r, v), 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}:
  +m = Framed(p, two, a, v)
  Equal.trans(MU(), Me.Read(Placed(p, two, a, r, v), 1, Gr.U(x)), Me.Read(m, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), Ho.again.mem(two, a, r, m, framed.memory(p, two, a, r, v, hm), x, fx, o), Pt.buffer(Nat.add(Ro.Words(p), 8n), False{}, two, a, 0n, v, rooms(two, a, r, v, hm), 1, Gr.U(x), {==}))

# The run up to Clean
# -------------------

# the variables then: c is the word that the last pass began with
def Vars(+p: Nat, +two: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +ws: Vals()) -> Vals():
  Ho.Home.vars(two, Ro.Words(p), k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc, ws)

def Back(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Ho.Returning(p, two, a, b, r, r, k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc, u, vs, v)

def ground(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, +gd: Ho.Ground(two, a, b, r, v)) -> Ho.Ground(two, a, b, r, Framed(p, two, a, v)):
  +hm = {Ho.ground.memory(two, a, b, r, v, gd) : Pk.Memory(two, a, r, v)}
  +m = Framed(p, two, a, v)
  +k = {kin(p, two, a, r, v, hm) : Am.Kin(v, m)}
  Ho.ground.kin(two, a, b, r, v, m, k, gd, Ho.all.word(p, two, a, v, m, rooms(two, a, r, v, hm), size.of(two, a, r, v, hm), Am.near.refl(two, a, m), 54n, Po.low.in(two, 54n, {==}), Inl{K.le.trans(55n, 128n, Nat.add(Pw.Frame0(two), 0n), {==}, Aw.frame.from(two, 0n))}), Ho.kin.table(v, m, k))

# w: what the last pass finds
def framed.is(+p: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +ew: {w == Pp.Moved(Ro.Words(p), False{}, two, a, 0n, v) : Mm.Buffers}) -> {Pp.Moved(8n, False{}, two, a, Ro.Words(p), w) == Framed(p, two, a, v) : Mm.Buffers}:
  %Equal.sym(Mm.Buffers, w, Pp.Moved(Ro.Words(p), False{}, two, a, 0n, v), ew) : {Pp.Moved(8n, False{}, two, a, Ro.Words(p), _) == Framed(p, two, a, v) : Mm.Buffers}
  Ro.all.is(p, False{}, two, a, v)

def tops.of(+two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, h: Ho.Ground(two, a, b, r, v)) -> Tq.Tops(two, b, r, v):
  K.p2.fst(Tq.Tops(two, b, r, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}, Ho.ground.tops(two, a, b, r, v, h))

# LEMMA run
def run(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +us: Le.Sets(), +c1: Nat, +ws: Vals(), +w: Mm.Buffers, h: Back(p, two, a, b, r, k, rs, fp, al, ac, pc, u, vs, v), t: Am.At(p, False{}, two, a, us, 0n, v, v, c1, ws, w), +ew: {w == Pp.Moved(Ro.Words(p), False{}, two, a, 0n, v) : Mm.Buffers}, +hu: Le.Has.all(Ho.Turning(two), ws)) ->
  {Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w) == Me.Code.run(Bk.Last(), 0, 0, 0, Vars(p, two, k, rs, fp, al, ac, pc, ws), Placed(p, two, a, r, v)) : Maybe<&2, Me.St>}:
  (_, ((+pl, +lk), (+gd, ((+le, _), (+lt, +ed))))) = h
  (+ec, (+go, _)) = t
  +c = Ro.Words(p)
  +xs = {Pk.Eight(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc) : Le.Sets()}
  +hm = {Ho.ground.memory(two, a, b, r, v, gd) : Pk.Memory(two, a, r, v)}
  +nu = {Ho.ground.nums(two, a, b, r, v, gd) : Pr.Nums(two, a, b, r)}
  +fi = {Aw.fine.of(two, a, b, r, nu) : Ro.Fine(two, a)}
  +e1 = {Equal.trans(Nat, c1, Nat.add(c, 0n), c, ec, K.add.zero(c)) : {c1 == c : Nat}}
  +gc = {(%e1 : Ro.Goes(False{}, ws, two, a, _, w); go) : Ro.Goes(False{}, ws, two, a, c, w)}
  +m = Framed(p, two, a, v)
  +gm = {ground(p, two, a, b, r, v, gd) : Ho.Ground(two, a, b, r, m)}
  +rt = {Ho.returned(p, two, a, r, xs, u, v, m, Pk.eight.fill(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), rooms(two, a, r, v, hm), size.of(two, a, r, v, hm), (lt, ed), pl, Am.near.refl(two, a, m)) : Ho.Returned(two, a, r, xs, u, m)}
  +lm = {Equal.trans(MU(), Me.Read(m, 0, Gr.U(Po.L(two, 119n))), Me.Read(v, 0, Gr.U(Po.L(two, 119n))), Some{Gr.U(Nat.mul(8n, a))}, Ho.all.word(p, two, a, v, m, rooms(two, a, r, v, hm), size.of(two, a, r, v, hm), Am.near.refl(two, a, m), Po.L(two, 119n), Po.link.lt(two, 119n, {==}), Inr{Ho.links.after(two)}), lk) : {Me.Read(m, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}}
  +mm = {framed.memory(p, two, a, r, v, hm) : Pk.Memory(two, a, r, m)}
  +v2 = Ho.Turned(two, c, ws)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w), Me.Code.run(Tu.Back(), 0, 0, 0, v2, m), Me.Code.run(Bk.Last(), 0, 0, 0, Vars(p, two, k, rs, fp, al, ac, pc, ws), Placed(p, two, a, r, v)),
    (%framed.is(p, two, a, v, w, ew) : {Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w) == Me.Code.run(Tu.Back(), 0, 0, 0, v2, _) : Maybe<&2, Me.St>}; Ho.run.home(0, two, a, c, ws, w, gc, fi, lt, ed)),
    Bk.back(v2, 0, m, two, a, b, r, k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc, Ho.ground.nums(two, a, b, r, m, gm), (Ho.turned.two(two, c, ws, hu), (lm, Ho.tops.base(two, b, r, m, tops.of(two, a, b, r, m, gm)))), mm, Ho.away.of(two, a, b, r, Ho.ground.note(two, a, b, r, m, gm)), Ho.says.of(two, a, r, xs, u, m, rt)))

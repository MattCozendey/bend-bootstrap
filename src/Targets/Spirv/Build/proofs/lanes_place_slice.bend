# The first lane leaves its place and comes back to it, as the shader runs it
# ============================================================================
#
# park_home.bend and park_away.bend, in the passes of the shader (lanes_park_slice.bend). LEMMA home: from Park.look on, 1 + q passes give the lane its place back. LEMMA away: behind the turn with Park, 1 + q passes put the
# frames into the parked place, and the lane stops.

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
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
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
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_park_slice.bend as Ps

def Vals() -> Data:
  List<&2, U32>

# The way back
# ------------

# what the last pass leaves of the memory: all but the frames of the entries, from r on, and two words of the lane. v: the buffers when the way back began
def Home(+two: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers) -> Type:
  (@+x: Nat -> Pc.Fits(x) -> Ho.Beside(r, x) -> {U32.is_eq(Tq.Before(b, 1920), Gr.U(x)) == False{} : Bool} -> {U32.is_eq(Tq.Before(b, 2), Gr.U(x)) == False{} : Bool} -> {Me.Read(d, 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : Maybe<&2, U32>}) &
    Ho.Back.at(two, r0, r, e, f, rp, rd, fp, al, ac, pc, u, ws, d)

def last(+two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +ws: Vals(), +w: Mm.Buffers, +m: Nat, +rs: Pp.Rooms(v, two, a), +ew: {w == Pp.Moved(m, False{}, two, a, 0n, v) : Mm.Buffers}, h: Ho.Come(0, two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, ws, w)) -> Ps.Last(ws, w, zs => d => Home(two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v, zs, d)):
  (+zs, (+d, (run, (g, t)))) = h
  (zs, (d, (run, (+x => +fx => o => n1 => n2 => Equal.trans(Maybe<&2, U32>, Me.Read(d, 1, Gr.U(x)), Me.Read(w, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), g(x)(fx)(o)(n1)(n2),
    (%Equal.sym(Mm.Buffers, w, Pp.Moved(m, False{}, two, a, 0n, v), ew) : {Me.Read(_, 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : Maybe<&2, U32>}; Pt.buffer(m, False{}, two, a, 0n, v, rs, 1, Gr.U(x), {==}))), t))))

# LEMMA. n: the number of the lane, start: where its slice begins, vs, bs: when the way back begins, v: the view of the slice then, u: the buffers before the lane parked its place, q0: any word of control
def home(+q: Nat, +n: U32, +start: U32, +size: Nat, +bs: Mm.Buffers, +q0: U32, +two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), h: Ho.Returning(q, two, a, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, vs, v)) ->
  Ps.Gets(1n+q, n, start, size, vs, bs, q0, zs => d => Home(two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v, zs, d)):
  (((+s1, (+s2, (+s3, (+s4, (+s5, _))))), +rv), ((+pl, +lk), (+gd, ((+le, +fw), +en)))) = h
  +rs = {Aw.rooms.of(two, a, r, v, Ho.ground.memory(two, a, b, r, v, gd)) : Pp.Rooms(v, two, a)}
  +fi = {Aw.fine.of(two, a, b, r, Ho.ground.nums(two, a, b, r, v, gd)) : Ro.Fine(two, a)}
  +go = {((11, (s1, {==})), (rs, ((s4, s5), (s2, lk)))) : Ro.Goes(False{}, vs, two, a, 0n, v)}
  Ps.passes(q, 11, False{}, n, start, size, two, a, Ho.Turning(two), 0n, vs, v, bs, v, q0, zs => d => Home(two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v, zs, d), fz, (({==}, {==}), ({==}, {==})), (s3, (s1, Unit{})), hb, vw, go, fi, Am.near.refl(two, a, v), rs, Aw.middle(q, two, en), (s3, (s4, (s5, Unit{}))), rv, {==},
    +c1 => +v1 => +u1 => t => +ew => last(two, a, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v, v1, u1, Ro.Words(q), rs, ew, Ho.come(q, 0, two, a, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v, c1, v1, u1, gd, pl, lk, fi, en, le, fw, t)))

# The way out
# -----------

# the frames are in the parked place, the lane does nothing now, and the words that are neither in the place nor in the slice are as they were. ds: the buffers behind the turn with Park
def Away(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +w: U32, +u: Mm.Buffers, +ds: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers) -> Type:
  Am.Leaves(True{}, two, a, Po.D(ds, Po.L(two, 17n), 0), d) & Aw.Gone.at(two, a, r, xs, w, u, ds, ws, d)

def last.out(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +w: U32, +u: Mm.Buffers, +ds: Mm.Buffers, +ws: Vals(), +z: Mm.Buffers, +m: Nat, +rs: Pp.Rooms(ds, two, a), +fn: Pc.Fits(Pr.Note1(two, a)), +ew: {z == Pp.Moved(m, True{}, two, a, 0n, ds) : Mm.Buffers}, h: Aw.Gone(0, two, a, r, xs, w, u, ds, ws, z)) -> Ps.Last(ws, z, zs => d => Away(two, a, r, xs, w, u, ds, zs, d)):
  (+zs, (+d, (run, (g, t)))) = h
  +y = Pp.Moved(m, True{}, two, a, 0n, ds)
  +i7 = Gr.U(Po.L(two, 17n))
  (zs, (d, (run, (+c => +x => +fx => +o => Equal.trans(Maybe<&2, U32>, Me.Read(d, c, Gr.U(x)), Me.Read(Po.D(z, Po.L(two, 17n), 0), c, Gr.U(x)), Me.Read(Po.D(ds, Po.L(two, 17n), 0), c, Gr.U(x)), g(c)(x)(fx)(o),
    (%Equal.sym(Mm.Buffers, z, y, ew) : {Me.Read(Po.D(_, Po.L(two, 17n), 0), c, Gr.U(x)) == Me.Read(Po.D(ds, Po.L(two, 17n), 0), c, Gr.U(x)) : Maybe<&2, U32>};
      Am.do.word(y, ds, 0, i7, 0, c, Gr.U(x), Aw.link.in(two, y, Aw.slice.rooms(two, a, y, Am.rooms.moved(m, True{}, two, a, 0n, ds, rs))), Aw.link.in(two, ds, Aw.slice.rooms(two, a, ds, rs)), Am.moved.leaves(m, True{}, two, a, 0n, ds, rs, fn, c, x, fx, o)))), t))))

# LEMMA. vs, bs: the lane behind the turn with Park, ds: the view of the slice then, u: the buffers at that turn
def away(+q: Nat, +n: U32, +start: U32, +size: Nat, +bs: Mm.Buffers, +q0: U32, +two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +w: U32, +u: Mm.Buffers, +vs: Vals(), +ds: Mm.Buffers, +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(ds, bs, start, size), +on: Ps.On(10, vs), +g: Re.Fill(xs, 32n, 40n), +rs: Pp.Rooms(ds, two, a), +fi: Ro.Fine(two, a), +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), +en: Ro.Ends(q, two),
  +hw: Aw.Halfway(two, a, r, xs, u, ds), +l: Aw.Links(two, a, w, ds), +go: Ro.Goes(True{}, vs, two, a, 0n, ds), +hu: Le.Has.all(Aw.Idle(two, a), vs), +rv: Le.Room(vs)) -> Ps.Gets(1n+q, n, start, size, vs, bs, q0, zs => d => Away(two, a, r, xs, w, u, ds, zs, d)):
  +fn = {N.fits.le(Nu.n32(), Pr.Note1(two, a), Nat.add(Pr.Note1(two, a), 40n), K.le.add(Pr.Note1(two, a), 40n), fy) : Pc.Fits(Pr.Note1(two, a))}
  Ps.passes(q, 10, True{}, n, start, size, two, a, Aw.Idle(two, a), 0n, vs, ds, bs, ds, q0, zs => d => Away(two, a, r, xs, w, u, ds, zs, d), fz, (({==}, {==}), ({==}, {==})), on, hb, vw, go, fi, Am.near.refl(two, a, ds), rs, Aw.middle(q, two, en), hu, rv, {==},
    +c1 => +v1 => +u1 => t => +ew => last.out(two, a, r, xs, w, u, ds, v1, u1, Ro.Words(q), rs, fn, ew, Aw.gone(q, 0, two, a, r, xs, w, u, ds, ds, c1, v1, u1, g, rs, fi, fy, en, hw, l, t)))

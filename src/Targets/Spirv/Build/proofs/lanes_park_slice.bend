# The passes of Park, as the shader runs them
# ============================================
#
# park_away.bend and park_home.bend say what the passes of Park.pass do to the view of the lane, when others may write between them. Here the lane is alone while it runs, as in a dispatch, and the shader runs whole passes on
# all buffers. LEMMA passes: the way out (stage 10) and the way back (stage 11) are passes of L.Passes (lanes_lane.bend). E: what is proven of the last one.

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
import ../../Machine/proofs/pass_slice.bend as Pl
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_step.bend as Ps
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_learns_slice.bend as Sl
import ./lanes_learns_pass.bend as Lq

def Vals() -> Data:
  List<&2, U32>

# j passes come to variables and to a view of which Q holds
def Gets(+j: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +q: U32, Q: Vals() -> Mm.Buffers -> Type) -> Type:
  Sigma<&2, &1, Vals(), zs => Sigma<&2, &1, Mm.Buffers, u => Sl.Went(j, n, start, size, vs, bs, zs, u, q) & Q(zs)(u)>>

def joined(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +cs: Mm.Buffers, +q: U32, -Q: Vals() -> Mm.Buffers -> Type, +hr: S.Vars.has(vs, Ma.Run(), 1), +r: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{xs, cs}} : Maybe<&2, Me.St>}, +k: Sc.Kept(start, size, bs, cs, q), h: Gets(m, n, start, size, xs, cs, q, Q)) -> Gets(1n+m, n, start, size, vs, bs, q, Q):
  (+zs, (+u, (w, t))) = h
  (zs, (u, (Lq.first.join(m, n, start, size, vs, bs, xs, cs, zs, u, q, hr, r, k, w), t)))

# a pass more before them
def before(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +x: Mm.Buffers, +q: U32, -Q: Vals() -> Mm.Buffers -> Type, +hr: S.Vars.has(vs, Ma.Run(), 1), e: Pl.Lifted(n, start, size, vs, bs, xs, x, q),
  more: @+cs: Mm.Buffers -> Sc.View(x, cs, start, size) -> Sc.Based(xs, start) -> Gets(m, n, start, size, xs, cs, q, Q)) -> Gets(1n+m, n, start, size, vs, bs, q, Q):
  (+cs, (+r, (vw, (hb, +k)))) = e
  joined(m, n, start, size, vs, bs, xs, cs, q, Q, hr, r, k, more(cs)(vw)(hb))

# the last pass, and Q after it
def Last(+vs: Vals(), +v: Mm.Buffers, Q: Vals() -> Mm.Buffers -> Type) -> Type:
  Sigma<&2, &1, Vals(), ws => Sigma<&2, &1, Mm.Buffers, d => J.Runs(G.Park.pass(), vs, v, ws, d) & Q(ws)(d)>>

# the lane runs, at the stage of this way
def On(+st: U32, +vs: Vals()) -> Data:
  Le.Has.all([Le.Known{Ma.Run(), 1}, Le.Known{G.Stage(), st}], vs)

def ended(+n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +q: U32, -Q: Vals() -> Mm.Buffers -> Type, +hr: S.Vars.has(vs, Ma.Run(), 1), e: Pl.Lifted(n, start, size, vs, bs, ws, d, q), k: Q(ws)(d)) -> Gets(1n, n, start, size, vs, bs, q, Q):
  (+cs, (+r, (+vw, (+hb, +kp)))) = e
  joined(0n, n, start, size, vs, bs, ws, cs, q, Q, hr, r, kp, (ws, (d, (Sl.went.none(n, start, size, ws, d, cs, ws, d, q, hb, vw, {==}), k))))

def last(+st: U32, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +q: U32, -Q: Vals() -> Mm.Buffers -> Type, +fz: Sc.Yes(N.fits(Nu.n32(), size)), +ls: Pl.Late(st, False{}), o: On(st, vs), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), h: Last(vs, v, Q)) -> Gets(1n, n, start, size, vs, bs, q, Q):
  (hr, (hs, _)) = o
  (+ws, (+d, (e, k))) = h
  ended(n, start, size, vs, bs, ws, d, q, Q, hr, Pl.lifted(False{}, st, n, 0, start, size, vs, v, bs, ws, d, q, fz, hs, ls, hb, vw, e), k)

def alone(+two: Nat, +a: Nat, +v: Mm.Buffers) -> Am.Others(two, a, v, v):
  (Am.near.refl(two, a, v), Am.kin.refl(v))

def on.next(+st: U32, +vs: Vals(), +x: U32, h: On(st, vs)) -> On(st, Me.With(U32, vs, G.CH(), 0, x)):
  Am.has.set([Le.Known{Ma.Run(), 1}, Le.Known{G.Stage(), st}], vs, G.CH(), x, {==}, h)

def step(+st: U32, +p: Nat, +out: Bool, +n: U32, +start: U32, +size: Nat, +two: Nat, +a: Nat, +c: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +q: U32, -Q: Vals() -> Mm.Buffers -> Type, +fz: Sc.Yes(N.fits(Nu.n32(), size)), +ls: Pl.Late(st, False{}), o: On(st, vs), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +h: Ro.Goes(out, vs, two, a, c, v), +fi: Ro.Fine(two, a), +mid: Ro.Middle(1n+p, c, two),
  more: @+cs: Mm.Buffers -> Sc.View(Pp.Moved(8n, out, two, a, c, v), cs, start, size) -> Sc.Based(Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), start) -> Gets(1n+p, n, start, size, Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), cs, q, Q)) -> Gets(2n+p, n, start, size, vs, bs, q, Q):
  (hr, (hs, _)) = o
  +ws = Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c)))
  +d = Pp.Moved(8n, out, two, a, c, v)
  before(1n+p, n, start, size, vs, bs, ws, d, q, Q, hr, Pl.lifted(False{}, st, n, 0, start, size, vs, v, bs, ws, d, q, fz, hs, ls, hb, vw, Ro.one(out, vs, 0, two, a, c, v, h, fi, Ro.first.lt(p, c, Ps.Two(two), mid))), more)

# LEMMA. st: the stage of the way, p: how many passes come before the last one, z: as in Am.passes. Nobody writes in between, so the last pass finds the words moved and all else as it was
def passes(p: Nat, +st: U32, +out: Bool, +n: U32, +start: U32, +size: Nat, +two: Nat, +a: Nat, +us: Le.Sets(), +c: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +z: Mm.Buffers, +q: U32, -Q: Vals() -> Mm.Buffers -> Type, +fz: Sc.Yes(N.fits(Nu.n32(), size)), +ls: Pl.Late(st, False{}), +o: On(st, vs), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size),
  +h: Ro.Goes(out, vs, two, a, c, v), +fi: Ro.Fine(two, a), +ne: Am.Near(two, a, v, z), +rz: Pp.Rooms(z, two, a), +mid: Ro.Middle(p, c, two), +hu: Le.Has.all(us, vs), +rv: Le.Room(vs), +oo: {Am.Names.ok(us, G.CH()) == True{} : Bool},
  fin: @+c1: Nat -> @+ws: Vals() -> @+w: Mm.Buffers -> Am.At(p, out, two, a, us, c, z, v, c1, ws, w) -> {w == Pp.Moved(Ro.Words(p), out, two, a, c, v) : Mm.Buffers} -> Last(ws, w, Q)) -> Gets(1n+p, n, start, size, vs, bs, q, Q):
  match p:
    case 0n:
      last(st, n, start, size, vs, v, bs, q, Q, fz, ls, o, hb, vw, fin(c)(vs)(v)(({==}, (h, ((ne, Am.kin.refl(v)), (hu, rv)))))({==}))
    case 1n+(+k):
      +c8 = Nat.add(8n, c)
      +ws = Me.With(U32, vs, G.CH(), 0, Gr.U(c8))
      +d = Pp.Moved(8n, out, two, a, c, v)
      +z8 = Pp.Moved(8n, out, two, a, c, z)
      +r1 = {Am.rooms.goes(out, vs, two, a, c, v, h) : Pp.Rooms(v, two, a)}
      +ot = {Am.others.moved(two, a, v, d, d, z8, Am.kin.moved(8n, out, two, a, c, v, r1), Am.near.moved(8n, out, two, a, c, v, z, r1, rz, ne), alone(two, a, d)) : K.P2(Am.Near(two, a, d, z8), Am.Kin(v, d))}
      step(st, k, out, n, start, size, two, a, c, vs, v, bs, q, Q, fz, ls, o, hb, vw, h, fi, mid, +cs => +w2 => +b2 =>
        passes(k, st, out, n, start, size, two, a, us, c8, ws, d, cs, z8, q, Q, fz, ls, on.next(st, vs, Gr.U(c8), o), b2, w2, Ro.goes.next(out, vs, two, a, c, v, h, fi), fi, K.p2.fst(Am.Near(two, a, d, z8), Am.Kin(v, d), ot), Am.rooms.moved(8n, out, two, a, c, z, rz),
          (%Ro.words.next(k, c) : Li.Le(1n+_, Ps.Two(two)); mid), Am.has.set(us, vs, G.CH(), Gr.U(c8), oo, hu), Am.room.set(vs, G.CH(), Gr.U(c8), rv), oo,
          +c1 => +xs => +w => +t => e => fin(c1)(xs)(w)(Am.at.next(k, out, two, a, us, c, z, v, d, c1, xs, w, K.p2.snd(Am.Near(two, a, d, z8), Am.Kin(v, d), ot), t))(
            (%Equal.sym(Mm.Buffers, Pp.Moved(Ro.Words(1n+k), out, two, a, c, v), Pp.Moved(Ro.Words(k), out, two, a, c8, d), Pt.moved.more(8n, Ro.Words(k), out, two, a, c, v)) : {w == _ : Mm.Buffers}; e))))

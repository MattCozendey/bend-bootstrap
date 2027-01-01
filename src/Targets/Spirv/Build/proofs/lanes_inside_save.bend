# What a lane saves behind a turn in a call
# =========================================
#
# x: the lane before the turn, u what it saves then. LEMMA after: behind a turn that writes only the places of the lane (Is.Zones of ./lanes_inside_slice.bend), the lane saves itself again, its slice is then the one of the turn with the
# words of the save (So.Out of ./lanes_saves_on.bend), and from u to there only the places of the lane changed.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together.bend as T
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as Ts
import ./lanes_beside.bend as Bd
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Rd
import ./lanes_on_view.bend as V
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_ready_save.bend as Ry
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_like.bend as Lk
import ./lanes_inside_links.bend as Il
import ./lanes_inside_view.bend as Iv

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# the turn writes only what is of the lane
def Writes(+g: N.Prog, +l: Nat, +cs: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(T.Touches(), ts => Gc.And(Lk.Touches.ok(ts, Is.Zones(g, l, cs), Ko.Start(l, N.Prog.two(g))), Lk.Wrote(v, ts, w)))

def Saved(+g: N.Prog, +l: Nat, +cs: S.Cells, +us: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +w: Mm.Buffers, +z: Me.St) -> Data:
  Gc.And({L.Does(L.Save.code(), Gr.U(l), Me.St{ws, ds}) == Some{z} : Mst()}, Gc.And(S.View.of(C.St.bs(z), l, N.Prog.two(g), So.Out(N.Prog.two(g), ws, w)), Le.Wrote(g, l, cs, us, C.St.bs(z))))

def small(+two: Nat, +ro: Re.Room(two)) -> {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}:
  K.p2.snd(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), Rd.small(two, ro))

# what the save behind the turn asks
def quiet(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +ro: Re.Room(two), +r: Lt.Room(vs), +j: J.Sets(vs, ws, js), +nf: {Bt.Numbers.has(js, G.Fail()) == False{} : Bool}, +nr: {Bt.Numbers.has(js, G.Rel()) == False{} : Bool}, +f0: S.Vars.has(vs, G.Fail(), 0), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)),
  +p: Ko.Passed(l, two, vs, bs, ws, ds, v, w), +st: S.Control.is(w, 0, 0)) -> So.Quiet(two, ws, w, 0):
  ((Bd.room.sets(vs, ws, js, r, j), Ry.sized(two, l, ds, w, small(two, ro), Il.view.of(ws, w, ds, Ko.Start(l, two), Ko.Size(two), Il.after(l, two, vs, bs, ws, ds, v, w, p)))), ((Ts.sets.stay(vs, ws, js, G.Fail(), 0, r, nf, j, f0), Ts.sets.stay(vs, ws, js, G.Rel(), Ko.Rel(two), r, nr, j, hr)), (st, {==})))

# what one save writes
def from(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +u: Me.St, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +r: Lt.Room(vs), +s: V.Sees(vs, v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), +f0: S.Vars.has(vs, G.Fail(), 0), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(N.Prog.two(g))), +st: S.Control.is(v, 0, 0),
  +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Mst()}) -> Sa.From(Is.Zones(g, l, cs), bs, C.St.bs(u)):
  +two = N.Prog.two(g)
  Jk.one(l, two, Is.Zones(g, l, cs), vs, bs, u, v, Jk.saved(l, two, Is.Zones(g, l, cs), hl, ro, Jk.step(g, l, cs, Nil{}, Nil{}, Nil{})), r, s, hr, e, (f0, st))

def turn(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, p: Ko.Passed(l, two, vs, bs, ws, ds, v, w)) -> Lk.Turn(G.Group.pass(), Gr.U(l), vs, v, bs, ws, w, ds, Ko.Start(l, two), Ko.Size(two)):
  ((a, _), (b, c)) = p
  (Gt.pass.local(), (a, (b, c)))

def keeps(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, +y: Mm.Buffers, +p: Ko.Passed(l, N.Prog.two(g), vs, bs, ws, ds, v, w), h: Writes(g, l, cs, v, w), a: Sa.From(Is.Zones(g, l, cs), bs, x), b: Sa.From(Is.Zones(g, l, cs), ds, y)) -> Sa.Keeps(Is.Zones(g, l, cs), x, y):
  (+ts, (+ok, wr)) = h
  +two = N.Prog.two(g)
  Lk.keeps(G.Group.pass(), Gr.U(l), vs, v, bs, ws, w, ds, Ko.Start(l, two), Ko.Size(two), Is.Zones(g, l, cs), ts, x, y, {==}, turn(l, two, vs, bs, ws, ds, v, w, p), ok, wr, a, b)

def after.of(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +mf: Re.Memory.fits(C.St.bs(us)), +p: Ko.Passed(l, N.Prog.two(g), vs, bs, ws, ds, v, w), +k: Writes(g, l, cs, v, w), +a: Sa.From(Is.Zones(g, l, cs), bs, C.St.bs(us)), +q: So.Quiet(N.Prog.two(g), ws, w, 0),
  e: V.Ended(L.Save.code(), Gr.U(l), ws, ds, So.Out.vars(N.Prog.two(g), ws, w), So.Out(N.Prog.two(g), ws, w), Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))) -> Hp.Ex(Me.St, z => Saved(g, l, cs, C.St.bs(us), ws, ds, w, z)):
  match q e:
    case Tuple{Tuple{+rw, _}, Tuple{Tuple{+f1, +r1}, Tuple{+st, _}}} Tuple{+es, Tuple{+e, +se}}:
      +two = N.Prog.two(g)
      +z = {Me.St{So.Out.vars(two, ws, w), es} : Me.St}
      (z, (e, (Il.view.of(So.Out.vars(two, ws, w), So.Out(two, ws, w), es, Ko.Start(l, two), Ko.Size(two), se), ((hl, ro), (keeps(g, l, cs, vs, bs, ws, ds, v, w, C.St.bs(us), es, p, k, a, from(g, l, cs, ws, ds, w, z, hl, ro, rw, Il.after(l, two, vs, bs, ws, ds, v, w, p), f1, r1, st, e)), mf)))))

# LEMMA
def after(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +mf: Re.Memory.fits(C.St.bs(us)), +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{us} : Mst()}, +f0: S.Vars.has(vs, G.Fail(), 0), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(N.Prog.two(g))), +s0: S.Control.is(v, 0, 0), +r: Lt.Room(vs),
  +j: J.Sets(vs, ws, js), +nf: {Bt.Numbers.has(js, G.Fail()) == False{} : Bool}, +nr: {Bt.Numbers.has(js, G.Rel()) == False{} : Bool}, +p: Ko.Passed(l, N.Prog.two(g), vs, bs, ws, ds, v, w), +k: Writes(g, l, cs, v, w), +st: S.Control.is(w, 0, 0)) -> Hp.Ex(Me.St, z => Saved(g, l, cs, C.St.bs(us), ws, ds, w, z)):
  +two = N.Prog.two(g)
  +q = {quiet(l, two, vs, bs, ws, ds, v, w, js, ro, r, j, nf, nr, f0, hr, p, st) : So.Quiet(two, ws, w, 0)}
  after.of(g, l, cs, vs, bs, us, ws, ds, v, w, hl, ro, mf, p, k, from(g, l, cs, vs, bs, v, us, hl, ro, r, Il.before(l, two, vs, bs, ws, ds, v, w, p), f0, hr, s0, rn), q, So.saves(two, Gr.U(l), ws, w, ds, Ko.Start(l, two), 0, q, Il.after(l, two, vs, bs, ws, ds, v, w, p)))

# A turn of a stop, and the state behind it
# =========================================
#
# In a stop the first lane collects for the call that the program is at (Halts.at of ./lanes_now.bend). On: what the state says of the walk, said of the variables and of the slice from which the lane runs, as the three ways of ./lanes_inside_ahead.bend.
# LEMMA before: the state of a stop gives it. LEMMA behind: with one turn more it gives the state again, in what the lane saves. LEMMA ended: with what the pass did (Moved of ./lanes_inside_moves.bend) this is Halted of ./lanes_inside_step.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_went.bend as We
import ./lanes_steps.bend as Ts
import ./lanes_saved.bend as Sa

import ./lanes_boots_act.bend as Boa
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_quits_saves.bend as Qs
import ./lanes_still.bend as Q
import ./lanes_still_task.bend as Tk
import ./lanes_still_first.bend as Sf
import ./lanes_shows_views.bend as Vw
import ./lanes_bulk.bend as Bk
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_links.bend as Il
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_stop.bend as Sp
import ./lanes_inside_open.bend as Op
import ./lanes_inside_step.bend as St
import ./lanes_inside_ran.bend as Rn
import ./lanes_halt_settle.bend as Hs

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# What the state says of a stop
# -----------------------------

# the links of a stop, in what the lane saves
def Links(+two: Nat, +o: Mm.Buffers) -> Data:
  N.Stop.links(o, two)

# the walk of the stop, on the variables vm of the machine and the slice v
def On(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots(), +vm: Vs(), +v: Mm.Buffers) -> Data:
  +two = N.Prog.two(g)
  Gc.And(Gc.And(N.Calls.in(u, two), N.Halted.at(g, q, c, ck, x, u, ps)), Gc.And(N.Collects.on(j, two, x, u, z, t, last), Gc.And(Gc.And(Ah.Machine(z, vm), Gc.And(N.Status.now(0n, two, t, v), N.Unread(last, t, v))), Gc.And(S.View.same(0n, t, v, two), N.Scan.same(t, v, two)))))

def buffer(+t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +k: U32, a: Sc.Buffer.same(t, v, k), b: Sc.Buffer.same(v, u, k)) -> Sc.Buffer.same(t, u, k):
  Equal.trans(Mb(), Mm.Buffers.at(t, k), Mm.Buffers.at(v, k), Mm.Buffers.at(u, k), a, b)

def view(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, se: Nc.Sees(two, v, u), h: S.View.same(0n, t, v, two)) -> S.View.same(0n, t, u, two):
  match se h:
    case Tuple{Tuple{e1, Tuple{e2, e3}}, Tuple{w, _}} Tuple{Tuple{x1, Tuple{x2, x3}}, y}:
      ((buffer(t, v, u, 1, x1, e1), (buffer(t, v, u, 2, x2, e2), buffer(t, v, u, 3, x3, e3))), Se.words.trans(Nat.sub(Sl.Slice.links(two), 16n), t, v, u, 0, 16n, y, w))

# LEMMA. wm: the variables of the machine behind the turn, and more: those of the lane
def body(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots(), +wm: Vs(), +more: Vs(), +w: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), w), on: On(g, q, c, ck, x, z, u, t, j, last, ps, wm, w), li: Links(N.Prog.two(g), So.Out(N.Prog.two(g), Gt.Lane.vars(wm, more), w))) ->
  N.Halts.body(g, q, c, ck, So.Out(N.Prog.two(g), Gt.Lane.vars(wm, more), w), x, z, u, t, j, last, ps):
  (a, (b, ((mc, (s1, s2)), (vw, sc)))) = on
  +two = N.Prog.two(g)
  +ws = {Gt.Lane.vars(wm, more) : Vs()}
  +se = {Ns.sees(two, ws, w, sz) : Nc.Sees(two, w, So.Out(two, ws, w))}
  (a, (b, ((Cl.machine(z, two, ws, wm, more, w, sz, {==}, mc), ((Cl.status(0n, two, ws, t, w, sz, s1), Cl.unread(last, two, ws, t, w, sz, s2)), li)), (Inl{view(two, t, w, So.Out(two, ws, w), se, vw)}, Cl.scan(two, t, w, So.Out(two, ws, w), se, sc)))))

# LEMMA. Before the pass
def on.of(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots(), +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +r: Lt.Room(vs), +n: {List.length(&2, U32, vs) == 88n : Nat}, h: N.Halts.body(g, q, c, ck, So.Out(N.Prog.two(g), vs, v), x, z, u, t, j, last, ps), vw: S.View.same(0n, t, So.Out(N.Prog.two(g), vs, v), N.Prog.two(g))) ->
  Gc.And(On(g, q, c, ck, x, z, u, t, j, last, ps, Bk.Of.machine(vs), v), Links(N.Prog.two(g), So.Out(N.Prog.two(g), vs, v))):
  (a, (b, ((mc, ((s1, s2), li)), (_, sc)))) = h
  +two = N.Prog.two(g)
  +o = {So.Out(two, vs, v) : Mm.Buffers}
  +se = {Bf.sees.back(two, v, o, Ns.sees(two, vs, v, sz)) : Nc.Sees(two, o, v)}
  ((a, (b, ((Bf.machine(z, two, vs, v, sz, r, n, mc), (Bf.status(0n, two, vs, t, v, sz, s1), Bf.unread(last, two, vs, t, v, sz, s2))), (view(two, t, o, v, se, vw), Cl.scan(two, t, o, v, se, sc))))), li)

# The links
# ---------

# a link that no save writes, and that the turn leaves
def far(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +k: Nat, +x: U32, +sv: So.Sized(two, v), +sw: So.Sized(two, w), +l: Gc.Le(1n+k, 128n), +o: {U32.is_eq(G.At.ready(), Gr.U(k)) == False{} : Bool}, +o1: {U32.is_eq(44, Gr.U(k)) == False{} : Bool}, +o2: {U32.is_eq(22, Gr.U(k)) == False{} : Bool}, +o3: {U32.is_eq(21, Gr.U(k)) == False{} : Bool}, +o4: {U32.is_eq(20, Gr.U(k)) == False{} : Bool}, +o5: {U32.is_eq(45, Gr.U(k)) == False{} : Bool},
  sd: Il.Side(k), il: Il.Links(two, v, w), h: S.Link.is(So.Out(two, vs, v), two, Gr.U(k), x)) -> S.Link.is(So.Out(two, ws, w), two, Gr.U(k), x):
  Ns.on(two, ws, w, Gr.U(k), x, Ns.stays(two, ws, w, k, sw, l, Ns.six(Gr.U(k), o, o1, o2, o3, o4, o5)),
    Equal.trans(Mu(), S.Link(w, two, Gr.U(k)), S.Link(v, two, Gr.U(k)), Some{x}, Il.link(two, v, w, k, sd, il), Ns.off(two, vs, v, Gr.U(k), x, Ns.stays(two, vs, v, k, sv, l, Ns.six(Gr.U(k), o, o1, o2, o3, o4, o5)), h)))

def links(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +sv: So.Sized(two, v), +sw: So.Sized(two, w), +ls: Sm.Ls(two, So.Out(two, vs, v), So.Out(two, ws, w)), +il: Il.Links(two, v, w), h: Links(two, So.Out(two, vs, v))) -> Links(two, So.Out(two, ws, w)):
  (a, (b, (c, (((+l, (l1, l2)), j1), (+e, (+x, (d, (f, (y, (+m, (k, n))))))))))) = h
  +o = {So.Out(two, vs, v) : Mm.Buffers}
  +p = {So.Out(two, ws, w) : Mm.Buffers}
  (Sm.link(G.At.park(), 0, two, o, p, ls, {==}, a), (Sm.link(44, 0, two, o, p, ls, {==}, b), (Sm.link(45, 0, two, o, p, ls, {==}, c), (((l, (Sm.link(20, l, two, o, p, ls, {==}, l1), l2)), Sm.link(21, 0, two, o, p, ls, {==}, j1)), (e, (x, (Sm.link(G.At.epoch(), e, two, o, p, ls, {==}, d),
    (far(two, vs, v, ws, w, 127n, x, sv, sw, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Inr{(27n, ({==}, {==}))}, il, f), (y, (m, (far(two, vs, v, ws, w, 124n, m, sv, sw, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Inr{(24n, ({==}, {==}))}, il, k), n)))))))))))

# the lane offers no call
def few(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v), h: Links(two, So.Out(two, vs, v))) -> Gc.Le(U32.to_nat(Ts.D(vs, G.Fc())), 8n):
  (_, (+k, _)) = h
  +m = {S.Link(So.Out(two, vs, v), two, 44) : Mu()}
  +ef = {K.some.inj(U32, 0, So.Fc.on(two, vs, v), Equal.trans(Mu(), Some{0}, m, Some{So.Fc.on(two, vs, v)}, Equal.sym(Mu(), m, Some{0}, k), Ns.six.fc(two, vs, v, Ns.written(two, vs, v, sz)))) : {0 == So.Fc.on(two, vs, v) : U32}}
  Bf.few.of(So.Over(two, vs, v), two, vs, v, {==}, (%ef : Gc.Le(U32.to_nat(_), 8n); {==}))

# The state behind the save
# -------------------------

# the zones of the lane, as those of a stop
def spots(+g: N.Prog, +xs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, e: {List.append(&2, Zo.Zone, xs, Nil{}) == xs : Zo.Zones()}, k: Sa.Keeps(List.append(&2, Zo.Zone, Sa.Control(0n, N.Prog.two(g)), List.append(&2, Zo.Zone, Sa.Arrays(0n), xs)), u, w)) ->
  Sa.Keeps(List.append(&2, Zo.Zone, Sa.Control(0n, N.Prog.two(g)), List.append(&2, Zo.Zone, Sa.Arrays(0n), List.append(&2, Zo.Zone, xs, Nil{}))), u, w):
  %Equal.sym(Zo.Zones(), List.append(&2, Zo.Zone, xs, Nil{}), xs, e) : Sa.Keeps(List.append(&2, Zo.Zone, Sa.Control(0n, N.Prog.two(g)), List.append(&2, Zo.Zone, Sa.Arrays(0n), _)), u, w)
  k

def zones(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Le.Wrote(g, 0n, cs, u, w)) -> Sp.Wrote(g, Re.Own.all(N.Cells.lanes(cs), 0n, N.Prog.layout(g)), u, w):
  ((_, ro), (k, _)) = h
  +xs = {Sa.Spots(Re.Own.all(N.Cells.lanes(cs), 0n, N.Prog.layout(g))) : Zo.Zones()}
  (ro, spots(g, xs, u, w, K.app.nil(Zo.Zone, xs), k))

# what a pass of a stop starts from
def H(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers) -> L.Here:
  St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)

# LEMMA
def joined(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, +cs: S.Cells, +w: Mm.Buffers, +z: Me.St,
  +old: I.Old(H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), N.Alone(c, ck), i, C.St.bs(us)), +be: I.Behind(H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{ws, ds}), +tw: Ky.Two(0n, N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs), ws, w, C.St.bs(us), C.St.bs(z)),
  +sv: Sv.Saved(g, 0n, cs, C.St.bs(us), ws, ds, w, z), +pa: L.Pass(Gr.U(0n), Me.St{vs, bs}, Me.St{ws, ds}), +pg: Ky.Pages.word(0n, Qs.At(0n, N.Prog.two(g), bs), w),
  +tn: Co.Turns(0n, We.Left(most, i), We.Left(most, I.Next(0n, i))), hb: N.Halts.at.far(Some{I.Next(0n, i)}, g, q, c, ck, So.Out(N.Prog.two(g), ws, w))) -> St.Halted(H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i):
  (+rn, (+vz, +k)) = sv
  +h = {H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0) : L.Here}
  +two = N.Prog.two(g)
  +a = {N.Alone(c, ck) : S.All}
  +v = {Qs.At(0n, two, bs) : Mm.Buffers}
  +u = C.St.bs(us)
  +t = C.St.bs(z)
  +sm = {Ky.same(0n, g, cs, a, vs, v, ws, w, u, t, k, tw, pg, {==}) : Co.Same(two, a, u, t)}
  (Me.St{ws, ds}, (z, (Re.Own.all(N.Cells.lanes(cs), 0n, N.Prog.layout(g)), ((((pa, be), (rn, (sm, (Rn.near(0n, most, i, We.Left(most, i), {==}, tn, Rn.old.near(h, a, i, u, old)), tn))))),
    (zones(g, cs, u, t, k), (Ky.count(0n, u, t, Ky.size(g, 0n, cs, u, t, 1, {==}, k), Ky.pages(0n, g, cs, vs, v, ws, w, u, t, k, tw, pg), Rn.old.counted(h, a, i, u, old)), (c, (ck, ({==}, (So.Out(two, ws, w), (vz, hb)))))))))))

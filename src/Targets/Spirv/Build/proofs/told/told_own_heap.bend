# own_heap.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as MeTz
import ./told_gc_heap.bend as HpTz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ./told_gc_cells.bend as CeTz
import ./told_gc_write.bend as WrTz
import ../../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ./told_gc_grow.bend as GrTz
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/lane_marked_own.bend as Mw
import ../../../../../Compiler/Runtime/proofs/gc_size.bend as Z
import ./told_arr_hold.bend as AhTz
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/gc_new.bend as Gn
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_alive.bend as Al
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm

def Live(o: MeTz.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots()) -> Data:
  match o:
    case MeTz.Own.all{}:
      HpTz.Live(y, q, max, r, g, new, old)
    case MeTz.Own.lane{+p, +ks, +ens, +r0, _, _, +ts, +pg, +dp, +wb}:
      Sp.And(Lc.Fits(y, p, r, new, old), Sp.And(MeTz.Fixed(y, p, ks, ens, r0, max, r, g), MeTz.Kept(y, p, ts, ens, pg, g)))

def top.of(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old)) -> Sp.And(Sp.Le(4n, MeTz.Top(g)), Sp.Le(Hp.Regs.most(y, r), MeTz.Top(g))):
  match o live:
    case MeTz.Own.all{} +lv:
      MeTz.ended.top(r, g, Hp.Regs.most(y, r), CeTz.ended(y, q, max, r, g, new, old, lv), Ce.end.of(y, fine, r, new, old, WrTz.live.fit(y, q, max, r, g, new, old, lv)))
    case MeTz.Own.lane{+p, +ks, +ens, _, _, _, _, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, +et}}, _}, _}}:
      MeTz.lane.top(y, p, r, new, old, ks, ens, ap, le, MeTz.Top(g), et, f, MeTz.lane.most(y, p, r, new, old, f))

def low.of(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  match o live:
    case MeTz.Own.all{} +lv:
      Ce.low.of(y, fine, r, new, old, WrTz.live.fit(y, q, max, r, g, new, old, lv))
    case MeTz.Own.lane{+p, +ks, +ens, _, _, _, _, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, _}}, _}, _}}:
      Lo.hp.low(y, p, r, new, old, ks, ens, ap, le, f, 0n, MeTz.lane.most(y, p, r, new, old, f))

def engine(o: MeTz.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), live: Live(o, y, q, max, r, g, new, old)) -> MeTz.Reach(g):
  match o live:
    case MeTz.Own.all{} lv:
      MeTz.reach.of(g, GrTz.live.engine(y, q, max, r, g, new, old, lv))
    case MeTz.Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{e, _}}}, _}}:
      e

def max.eq(o: MeTz.Own, -y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: MeTz.Spots(), -old: MeTz.Spots(), live: Live(o, y, q, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  match o live:
    case MeTz.Own.all{} Tuple{_, Tuple{_, e}}:
      e
    case MeTz.Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}, _}}:
      e

def put(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old), +m: MeTz.Words(), +vs: MeTz.Words(), +a: Nat,
  +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(Nv.Wds.length(vs), a), Hp.Regs.most(y, r))) -> Sp.And(Sp.Le(4n, a), MeTz.Keeps(o, m, new, old, Nt.Mem.put(vs, m, a), new, old)):
  match o live:
    case MeTz.Own.all{} +lv:
      MeTz.all.put(m, new, old, vs, a, Hp.apart.hp(y, fine, r, new, old, WrTz.live.fit(y, q, max, r, g, new, old, lv), a, Nv.Wds.length(vs), past, Inl{room}))
    case MeTz.Own.lane{+p, +ks, +ens, _, _, _, +ts, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, _}}, _}, Tuple{Tuple{+ap2, _}, _}}}:
      MeTz.lane.both(m, new, old, ks, ts, vs, a, MeTz.lane.put(y, p, ks, ens, ap, r, new, old, le, f, m, vs, a, past, room, MeTz.lane.most(y, p, r, new, old, f)), MeTz.lane.put(y, p, ts, ens, ap2, r, new, old, le, f, m, vs, a, past, room, MeTz.lane.most(y, p, r, new, old, f)))

def store(+o: MeTz.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, -new: MeTz.Spots(), -old: MeTz.Spots(), -live: Live(o, y, q, max, r, g, new, old), +a: Nat, +w: Nt.Wd, +le: Sp.Lt(a, MeTz.Top(g)), +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}) ->
  {Nt.State.store(MeTz.state(o, m, r, g), a, w) == Some{MeTz.state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Bool.and(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at()))), True{},
    K.and.i(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at())), le,
      (%Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, no) : {Bool.not(_) == True{} : Bool}; {==} : {Bool.not(Nat.is_eq(a, Nt.Flat.at())) == True{} : Bool}))) :
    {Nt.State.store.if(_, a, w, m, MeTz.regs(o, r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{MeTz.state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}
  {==}

def up(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Live(o, y, q, max, Hp.Regs.at(r, a), g, new, old):
  match o live:
    case MeTz.Own.all{} +lv:
      HpTz.up(y, fine, q, max, r, g, new, old, lv, a, past, room)
    case MeTz.Own.lane{+p, +ks, +ens, +r0, _, _, _, _, +dp, +wb} Tuple{f, Tuple{x, z}}:
      (Lh.fits.move(y, p, r, new, old, f, a, past, room), (MeTz.fixed.at(y, p, ks, ens, r0, max, r, g, a, x), z))

def up.cell(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old), +n: Nat, +some: Sp.Le(1n, n), +a: Nat, +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Live(o, y, q, max, Hp.Regs.at(r, a), g, Hp.New.add(MeTz.small(o, y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(MeTz.small(o, y, r), Sp.Spot{Sp.Regs.hp(r), n}, old)):
  match o live:
    case MeTz.Own.all{} +lv:
      HpTz.up.cell(y, fine, q, max, r, g, new, old, lv, n, some, a, past, room)
    case MeTz.Own.lane{+p, +ks, +ens, +r0, _, _, _, _, +dp, +wb} Tuple{f, Tuple{x, z}}:
      (Lh.fits.cell(y, p, r, new, old, f, n, some, a, past, room), (MeTz.fixed.at(y, p, ks, ens, r0, max, r, g, a, x), z))

def Cell.made(+o: MeTz.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +t: Nt.Cell, +ws: MeTz.Words(), +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +sm = MeTz.small(o, y, r)
  +new2 = Hp.New.add(sm, Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(sm, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(MeTz.state(o, m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, MeTz.state(o, m2, r2, g)} : Nt.Made},
    Sp.And(Live(o, y, q, max, r2, g, new2, old2), Sp.And(MeTz.Keeps(o, m, new, old, m2, new2, old2),
      MeTz.Holds(o, Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

def flagged(o: MeTz.Own, -y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, +xs: Sp.Tree, +m: MeTz.Words(), +new: MeTz.Spots(), +old: MeTz.Spots(), +ws: MeTz.Words(), live: Live(o, y, q, max, r, g, new, old), h: MeTz.Sees.all(o, xs, m, new, old, ws)) -> {Nt.Wd.all_flagged(ws) == True{} : Bool}:
  match o live h:
    case MeTz.Own.all{} _ h0:
      Z.all.flagged(xs, m, new, old, ws, h0)
    case MeTz.Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} Tuple{_, Tuple{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+c, _}}}, _}, _}, _}} h0:
      Z.all.flagged(xs, m, new, Kp.app(old, ks), ws, Lh.all.gc(xs, m, new, old, ks, c, ws, Mw.all.plain(xs, m, new, old, ks, dp, wb, ws, h0)))

def all.made(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +t: Nt.Cell, +ws: MeTz.Words(), +xs: Sp.Tree, h: AhTz.Cell.made(y, q, max, m, r, g, new, old, t, ws, xs)) -> Cell.made(MeTz.Own.all{}, y, q, max, m, r, g, new, old, t, ws, xs):
  (e, z) = h
  +a = Sp.Regs.hp(r)
  +n = Nat.add(Nv.Wds.length(ws), a)
  ((%MeTz.all.state(m, r, g) : {Nt.State.cell(_, t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), a, True{}}, MeTz.state(MeTz.Own.all{}, Nt.Mem.put(ws, m, a), Hp.Regs.at(r, n), g)} : Nt.Made};
    %MeTz.all.state(Nt.Mem.put(ws, m, a), Hp.Regs.at(r, n), g) : {Nt.State.cell(Hp.State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), a, True{}}, _} : Nt.Made}; e), z)

def lane.made(+y: Rt.Layout, +p: R.Places, +ks: MeTz.Spots(), +ens: Nat, +r0: Sp.Regs, +m0: MeTz.Words(), +us: MeTz.Words(), +ts: MeTz.Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), x: MeTz.Fixed(y, p, ks, ens, r0, max, r, g), z: MeTz.Kept(y, p, ts, ens, pg, g), +t: Nt.Cell, +ws: MeTz.Words(), +xs: Sp.Tree, s: Sh.Stays(ts, m, Nt.Mem.put(ws, m, Sp.Regs.hp(r))),
  h: Mw.Cell.made(y, p, ks, dp, wb, us, m, r, g, new, old, t, ws, xs)) -> Cell.made(MeTz.Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, y, q, max, m, r, g, new, old, t, ws, xs):
  (e, (f, (k, v))) = h
  +n = Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r))
  (e, ((f, (MeTz.fixed.at(y, p, ks, ens, r0, max, r, g, n, x), z)), ((k, s), v)))

def lane.cell(+y: Rt.Layout, +p: R.Places, +ks: MeTz.Spots(), +ens: Nat, +r0: Sp.Regs, +m0: MeTz.Words(), +us: MeTz.Words(), +ts: MeTz.Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +f: Lc.Fits(y, p, r, new, old), +x: MeTz.Fixed(y, p, ks, ens, r0, max, r, g), +z: MeTz.Kept(y, p, ts, ens, pg, g), +t: Nt.Cell, +ws: MeTz.Words(), +xs: Sp.Tree,
  h: Mw.Holds.all(xs, m, new, old, ks, dp, wb, ws), +fr: Mw.Fresh(t, xs, dp), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(MeTz.Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, y, q, max, m, r, g, new, old, t, ws, xs):
  ((+ap, (+le, +et)), _) = x
  ((+ap2, _), _) = z
  +hp = Sp.Regs.hp(r)
  +hm = {MeTz.lane.most(y, p, r, new, old, f) : Sp.Le(hp, Hp.Regs.most(y, r))}
  lane.made(y, p, ks, ens, r0, m0, us, ts, pg, dp, wb, q, max, m, r, g, new, old, x, z, t, ws, xs, MeTz.stays.of(m, new, old, ts, ws, hp, MeTz.lane.put(y, p, ts, ens, ap2, r, new, old, le, f, m, ws, hp, K.le.refl(hp), room, hm)), Mw.cell(y, p, ks, dp, wb, ens, ap, us, m, r, g, new, old, f, le, et, t, ws, xs, Mw.all.each(xs, m, new, old, ks, dp, wb, ws, h), fr, shape, room))

def cell.test(+o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: MeTz.Words(), +xs: Sp.Tree, holds: MeTz.Sees.all(o, xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> {Gn.Cell.test(r, g, t, ws) == True{} : Bool}:
  +tp = {top.of(o, y, fine, q, max, r, g, new, old, live) : Sp.And(Sp.Le(4n, MeTz.Top(g)), Sp.Le(Hp.Regs.most(y, r), MeTz.Top(g)))}
  Lh.cell.test(r, g, t, ws, low.of(o, y, fine, q, max, r, g, new, old, live), K.le.trans(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r), MeTz.Top(g), room, L.snd(Sp.Le(4n, MeTz.Top(g)), Sp.Le(Hp.Regs.most(y, r), MeTz.Top(g)), tp)), flagged(o, y, q, max, r, g, xs, m, new, old, ws, live, holds), shape)

def cell(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old), +t: Nt.Cell, +ws: MeTz.Words(), +xs: Sp.Tree,
  h: MeTz.Holds.all(o, xs, m, new, old, ws), +fr: MeTz.Fresh(o, t, xs), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(o, y, q, max, m, r, g, new, old, t, ws, xs):
  match o live h fr:
    case MeTz.Own.all{} +lv h0 _:
      all.made(y, q, max, m, r, g, new, old, t, ws, xs, AhTz.cell(y, fine, q, max, m, r, g, new, old, lv, t, ws, xs, MeTz.all.all(xs, m, new, old, ws, h0), shape, room))
    case MeTz.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, Tuple{+x, +z}} h0 f0:
      lane.cell(y, p, ks, ens, r0, m0, us, ts, pg, dp, wb, q, max, m, r, g, new, old, f, x, z, t, ws, xs, MeTz.all.mark(xs, p, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, ws, h0), MeTz.fresh.lane(t, p, ks, ens, r0, m0, us, ts, pg, dp, wb, xs, f0), shape, room)

def load(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: MeTz.Cell(o, t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(MeTz.Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))):
  match o live h:
    case MeTz.Own.all{} +lv h0:
      AhTz.load(y, fine, q, max, m, r, g, new, old, lv, t, d, xs, w, h0, i, x, at)
    case MeTz.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, Tuple{+x0, _}} h0:
      MeTz.lane.load(y, p, ks, dp, wb, ens, r0, max, m, r, g, new, old, f, x0, MeTz.lane.most(y, p, r, new, old, f), t, d, xs, w, h0, i, x, at)

def up.holds(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: MeTz.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  h: MeTz.Holds.list(o, xs, m, new, old, Sp.Regs.hp(r)), +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), +fr: MeTz.Fresh(o, t, xs)) ->
  MeTz.Holds(o, Sp.Tree.cell{t, d, xs}, m, Hp.New.add(MeTz.small(o, y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(MeTz.small(o, y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  match o live h size some fr:
    case MeTz.Own.all{} +lv h0 +z0 +s0 _:
      AhTz.up.holds(y, fine, q, max, m, r, g, new, old, lv, t, d, ub, xs, MeTz.list.all(xs, m, new, old, Sp.Regs.hp(r), h0), z0, s0)
    case MeTz.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, _} h0 +z0 +s0 f0:
      MeTz.lane.up(p, r, m, new, old, ks, dp, wb, t, d, ub, xs, z0, s0, Lh.room.of(y, p, r, new, old, f), Mw.all.each(xs, m, new, old, ks, dp, wb, Hp.Mem.words(Sp.Tree.count(xs), m, Sp.Regs.hp(r)), MeTz.all.mark(xs, p, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, Sp.Regs.hp(r)), MeTz.words.hold(MeTz.Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, xs, m, new, old, Sp.Regs.hp(r), h0))), MeTz.fresh.lane(t, p, ks, ens, r0, m0, us, ts, pg, dp, wb, xs, f0))

def all.row(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: HpTz.Live(y, q, max, r, g, new, old), +m: MeTz.Words(), +k: List<&2, Word(8n)>, +n: Nat, +ys: Sp.Tree, +a: Nat,
  h: Kp.Cell.in(Nt.Cell.ctor{k, n}, ys, m, new, old, a)) -> MeTz.Row(MeTz.Own.all{}, m, MeTz.Top(g), Nt.Cell.ctor{k, n}, ys, a):
  (z, (so, w)) = h
  MeTz.all.row.at(y, fine, r, g, new, old, Inl{((Al.grow.of(y, fine), CeTz.ended(y, q, max, r, g, new, old, live)), WrTz.live.fit(y, q, max, r, g, new, old, live))}, m, k, n, ys, a, z, so, w)

def row(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old), +m: MeTz.Words(), +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +ys: Sp.Tree, +a: Nat, +u: Bool,
  h: MeTz.Sees(o, Sp.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, u})) -> Sp.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Sp.And({d == e : Bool}, MeTz.Row(o, m, MeTz.Top(g), Nt.Cell.ctor{k, n}, ys, a))):
  match o live h:
    case MeTz.Own.all{} +lv Tuple{e1, Tuple{e2, c}}:
      (e1, (e2, all.row(y, fine, q, max, r, g, new, old, lv, m, k, n, ys, a, c)))
    case MeTz.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, Tuple{+x, _}} Tuple{Tuple{e1, Tuple{e2, c}}, Tuple{_, mk}}:
      (e1, (e2, MeTz.lane.row.of(y, p, ks, ens, r0, m0, us, ts, pg, dp, wb, max, r, g, new, old, f, x, m, k, n, ys, a, c, mk)))

def flat.keeps(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old), +m: MeTz.Words(), +n: MeTz.Words(), k: Hp.Keeps(m, new, old, n, new, old), +s: As.Only(m, n), w: Ah.Grows(m, n)) -> MeTz.Keeps(o, m, new, old, n, new, old):
  match o live:
    case MeTz.Own.all{} _:
      (k, w)
    case MeTz.Own.lane{_, +ks, _, _, _, _, +ts, _, +dp, +wb} Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, hi}, _}}, Tuple{Tuple{_, hi2}, _}}}:
      ((k, (MeTz.only.stays(ks, m, n, hi, s), w)), MeTz.only.stays(ts, m, n, hi2, s))

def one(o: MeTz.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +live: Live(o, y, q, max, r, g, new, old)) -> MeTz.One(new, old):
  match o live:
    case MeTz.Own.all{} +lv:
      Al.below(y, MeTz.Top(g), r, new, old, Inl{((Al.grow.of(y, fine), CeTz.ended(y, q, max, r, g, new, old, lv)), WrTz.live.fit(y, q, max, r, g, new, old, lv))}, 1n, 1n, K.le.trans(2n, 4n, Rt.Layout.start(y), {==}, Ce.start.four(y, fine)))
    case MeTz.Own.lane{+p, +ks, +ens, _, _, _, _, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, _}, _}, _}}:
      MeTz.lane.one(y, p, r, new, old, L.fst(Sp.Le(4n, Lm.Start(p)), Sp.And(Rv.Before(y, p), Sp.And(Sh.Cells(ks), Sm.Spots.far(ks, Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Lm.Old(p), ens))), ap), MeTz.before.of(y, p, ks, ens, ap), f)

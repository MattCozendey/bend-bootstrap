# sim_flat.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./told_own_heap.bend as OwTz
import ./told_sel_sim_flat.bend as Me9Tz
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh

def After(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({t == SsQ.Here.state(own9, k) : Nt.State}, Gc.And(SsQTz.Here.live(own9, x, k), Gc.And(SsQ.Here.after(own9, 0n, h, k), Ah.Dir.of(Me9.Here.mem(k), xs)))))

def live.after(own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +ans: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: OwTz.Live(own9, y, q, max, r, Hp.Eng{p, a, oks}, new, old), d: As.Drops(oks, ans)) ->
  OwTz.Live(own9, y, q, max, r, Hp.Eng{p, a, ans}, new, old):
  match own9 live:
    case Ow.Own.all{} live0:
      Me9Tz.live.after(y, q, max, r, p, a, oks, ans, new, old, live0, d)
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _} live0:
      live0

def goes.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +fl: Ow.Flats(own9, m, max), +live: OwTz.Live(own9, y, q, max, r, Hp.Eng{p, a, oks}, new, old), +n: List<&2, Nt.Wd>, +hs: List<&2, Nt.Wd>, +p2: Nat, +a2: Nat, +ans: List<&2, Bool>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max),
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +only: As.Only(m, n), e1: {hs == Ow.regs(own9, r) : List<&2, Nt.Wd>}, e2: {p2 == p : Nat}, e3: {a2 == a : Nat}, +d: As.Drops(oks, ans), +to: A.Flat.is(Nt.Mem.get(n, Nt.Flat.at()), xs, max), +more: A.Dir.after(ds, xs)) ->
  After(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, Hp.Eng{p, a, oks}, new, old}, Nt.State{n, hs, p2, a2, ans}, xs):
  +g = {Hp.Eng{p, a, ans} : Hp.Eng}
  +kp = {OwTz.flat.keeps(own9, y, fine, q, max, r, Hp.Eng{p, a, oks}, new, old, live, m, n, Me9.keeps(m, n, new, old, OwTz.one(own9, y, fine, q, max, r, Hp.Eng{p, a, oks}, new, old, live), only), only, Inr{(ds, (xs, (Ah.dir.in(m, ds, max, most, from), (Ah.dir.in(n, xs, max, most, to), more))))}) : Ow.Keeps(own9, m, new, old, n, new, old)}
  (Ss.Here{n, r, g, new, old}, (Me9.state.eq(n, Ow.regs(own9, r), hs, p, p2, a, a2, ans, e1, e2, e3),
    (ShQTz.live.in(own9, y, q, max, st, ps, n, r, g, new, old, live.after(own9, y, q, max, r, p, a, oks, ans, new, old, live, d), Ow.flats.next(own9, m, new, old, n, new, old, max, kp, fl, (xs, to))),
      ((kp,
        (({==}, ({==}, d)), (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.refl(Gc.Regs.hp(r)))))), Ah.dir.in(n, xs, max, most, to)))))

def goes.at(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +fl: Ow.Flats(own9, m, max), +live: OwTz.Live(own9, y, q, max, r, Hp.Eng{p, a, oks}, new, old), t: Nt.State, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max),
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), mv: As.Moves(Nt.State{m, Ow.regs(own9, r), p, a, oks}, t), to: A.Flat.is(Nt.State.flat(t), xs, max), more: A.Dir.after(ds, xs)) -> After(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, Hp.Eng{p, a, oks}, new, old}, t, xs):
  match t mv:
    case Nt.State{+n, +hs, +p2, +a2, +ans} Tuple{only, Tuple{e1, Tuple{e2, Tuple{e3, d}}}}:
      goes.of(own9, y, q, max, st, ps, fine, m, r, p, a, oks, new, old, fl, live, n, hs, p2, a2, ans, ds, xs, from, most, only, e1, e2, e3, d, to, more)

def goes(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +t: Nt.State, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(Me9.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)),
  +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), mv: As.Moves(SsQ.Here.state(own9, h), t), to: A.Flat.is(Nt.State.flat(t), xs, Ss.Fix.max(x)), more: A.Dir.after(ds, xs)) -> After(own9, x, h, t, xs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, Hp.Eng{+p, +a, +oks}, +new, +old}:
      goes.at(own9, y, q, max, st, ps, layout, m, r, p, a, oks, new, old, ShQTz.live.flats(own9, y, q, max, st, ps, m, r, Hp.Eng{p, a, oks}, new, old, live), ShQTz.live.out(own9, y, q, max, st, ps, m, r, Hp.Eng{p, a, oks}, new, old, live), t, ds, xs, from, (%Me9.fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), mv, to, more)

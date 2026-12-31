# lane_here.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../lane_here.bend as Me0
import ./plain_lane_collect.bend as Lc0
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../lanes_apart.bend as Ap
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../lane_far.bend as Fa
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ./plain_lane_collected.bend as Lcd0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def Side(+own9: Gv9.Low, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree) -> Data:
  Gc.And(Lc0.Place(own9, y, q, Gc.Lim.none{}, ks, us, w, Lg.Most(g)), Gc.And(Ah.Stand(z => Me0.Seen(ks, w, x, m, new, old, z), m, zs), Gc.And(Lc.Fits(y, q, r, new, old),
    Gc.And(Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(En.Engine(g), Gc.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)))),
      Gc.And(Gc.And(Fa.Ok(far, g), Ap.Within(ks, 32n, Nat.mul(Me0.Pages(far, g), Nt.Page.words()))), Gc.And({Hp.Eng.max(g) == max : Nat}, Gc.And(Ah.Flats(m, max), Gc.Regs.room(r, 0n))))))))

def apart(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +ks: Me0.Spots(), +us: Me0.Words(), +w: Nat, +most: Nat, place: Lc0.Place(own9, y, q, Gc.Lim.none{}, ks, us, w, most)) -> Gc.And(Lh.Apart(y, q, ks, most), Sh.High(ks)):
  (_, (_, ((four, (+base, (+bo, _))), ((ck, hk), (_, far))))) = place
  +st = {K.le.trans(Gv9.Lo(own9), Nat.add(Rl.Watch.back(), w), Lm.Start(q), K.le.trans(Gv9.Lo(own9), w, Nat.add(Rl.Watch.back(), w), four, L.le.up(Rl.Watch.back(), w)), base) : Gc.Le(Gv9.Lo(own9), Lm.Start(q))}
  ((Gv9.four(own9, Lm.Start(q), st), (bo, (ck, far))), hk)

def apart.watch(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +ks: Me0.Spots(), +us: Me0.Words(), +w: Nat, +most: Nat, +so: Gc.Le(Lm.Start(q), Lm.Old(q)), place: Lc0.Place(own9, y, q, Gc.Lim.none{}, ks, us, w, most)) -> Gc.And(Lh.Apart(y, q, [Gc.Spot{w, 960n}], most), Sh.High([Gc.Spot{w, 960n}])):
  (_, (_, ((+four, (+base, (+bo, _))), _))) = place
  +st = {K.le.trans(Gv9.Lo(own9), Nat.add(Rl.Watch.back(), w), Lm.Start(q), K.le.trans(Gv9.Lo(own9), w, Nat.add(Rl.Watch.back(), w), four, L.le.up(Rl.Watch.back(), w)), base) : Gc.Le(Gv9.Lo(own9), Lm.Start(q))}
  ((Gv9.four(own9, Lm.Start(q), st), (bo, (Unit{}, (Inl{base}, (Inl{K.le.trans(Nat.add(960n, w), Lm.Start(q), Lm.Old(q), base, so)}, Unit{}))))), (Gv9.four(own9, w, four), Unit{}))

def into(+own9: Gv9.Low, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, side: Side(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> SsQ.Here.live(Me0.Own(q, us, ks, w, m, r, Lg.Most(g), Me0.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}):
  (+place, (_, (+fit, ((+end, (+eng, _)), ((+fo, +wi), (+em, (+fl, _))))))) = side
  +e = Fa.Eng(far, g)
  +ens = Lg.Most(g)
  +bo = {Lcd0.place.before(own9, y, q, Gc.Lim.none{}, ks, us, w, ens, place) : Rv.Before(y, q)}
  +so = {Lcd.start.old(y, q, r, new, old, bo, fit) : Gc.Le(Lm.Start(q), Lm.Old(q))}
  +ap = {apart(own9, y, q, ks, us, w, ens, place) : Gc.And(Lh.Apart(y, q, ks, ens), Sh.High(ks))}
  +le = {(%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end) : Gc.Le(_, ens); Fa.mul.le(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), Me0.engine.le(g, eng))) : Gc.Le(Gc.Regs.end(r), ens)}
  ((fit, (((L.fst(Lh.Apart(y, q, ks, ens), Sh.High(ks), ap), (le, Fa.end.le(far, g, Gc.Regs.end(r), end, fo))), ((Me0.under(ks, 32n, Nat.mul(Me0.Pages(far, g), Nt.Page.words()), wi), L.snd(Lh.Apart(y, q, ks, ens), Sh.High(ks), ap)),
      (Fa.reach(far, g, eng, fo), (Me0.at.self(r), Equal.trans(Nat, Hp.Eng.max(e), Hp.Eng.max(g), max, Me0.eng.max(far, g), em))))), (apart.watch(own9, y, q, ks, us, w, ens, so, place), {==}))),
    (fl, (Me0.stays.refl(ks, m), Me0.stays.refl([Gc.Spot{w, 960n}], m))))

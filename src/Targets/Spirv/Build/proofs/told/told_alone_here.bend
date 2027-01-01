# alone_here.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../alone_here.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/told/told_gc_spec.bend as GcTzc
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../lanes_apart.bend as Ap
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../lane_far.bend as Fa
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/since.bend as NwQ

def Limits(+lq: Gc.Lim, +y: Rt.Layout, +m: MeTz.Words(), +r: Gc.Regs, +g: Hp.Eng) -> Data:
  GcTzc.Lim.fits(y, lq, Lm.St(m, r, g, Nil{}), r)

def limits.at(lq: Gc.Lim, +y: Rt.Layout, +m: MeTz.Words(), r: Gc.Regs, +g: Hp.Eng, +n: MeTz.Words(), +s: Gc.Regs, h: Hp.Eng, +a: Nat, at: {s == Hp.Regs.at(r, a) : Gc.Regs}, pm: {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}, dr: Ah.Drops(Hp.Eng.oks(g), Hp.Eng.oks(h)), l: Limits(lq, y, m, r, g)) -> Limits(lq, y, n, s, h):
  match lq r at h pm dr l:
    case Gc.Lim.none{} _ _ _ _ _ _:
      (Unit{}, Unit{})
    case Gc.Lim.most{+l1, +m1} Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} +e Hp.Eng{+pages, +max, +oks} +p +d Tuple{Tuple{+no, +nd}, +b}:
      %Equal.sym(Gc.Regs, s, Gc.Regs{a, lim, from, to, top, full, end, next}, e) : Limits(Gc.Lim.most{l1, m1}, y, n, _, Hp.Eng{pages, max, oks})
      (({==}, nd), b)

def Side(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: MeTz.Words(), +ks: MeTz.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: MeTz.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +zs: Gc.Tree) -> Data:
  Gc.And(Lc.Place(y, q, lq, ks, us, w, Lg.Most(g)), Gc.And(Ah.Stand(z => MeTz.Seen(ks, w, x, m, new, old, z), m, zs), Gc.And(Lc.Fits(y, q, r, new, old),
    Gc.And(Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(En.Engine(g), Gc.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)))),
      Gc.And(Gc.And(Fa.Ok(far, g), Ap.Within(ks, 32n, Nat.mul(MeTz.Pages(far, g), Nt.Page.words()))), Gc.And({Hp.Eng.max(g) == max : Nat}, Gc.And(Ah.Flats(m, max), Gc.And(Gc.Regs.room(r, 0n), Limits(lq, y, m, r, g)))))))))

def into(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: MeTz.Words(), +ks: MeTz.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: MeTz.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, side: Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> SsQTz.Here.live(MeTz.Own(q, us, ks, w, m, r, Lg.Most(g), MeTz.Pages(far, g), dp, wb), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}):
  (+place, (_, (+fit, ((+end, (+eng, _)), ((+fo, +wi), (+em, (+fl, _))))))) = side
  +e = Fa.Eng(far, g)
  +ens = Lg.Most(g)
  +bo = {Lcd.place.before(y, q, lq, ks, us, w, ens, place) : Rv.Before(y, q)}
  +so = {Lcd.start.old(y, q, r, new, old, bo, fit) : Gc.Le(Lm.Start(q), Lm.Old(q))}
  +ap = {MeTz.apart(lq, y, q, ks, us, w, ens, place) : Gc.And(Lh.Apart(y, q, ks, ens), Sh.High(ks))}
  +le = {(%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end) : Gc.Le(_, ens); Fa.mul.le(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), MeTz.engine.le(g, eng))) : Gc.Le(Gc.Regs.end(r), ens)}
  ((fit, (((L.fst(Lh.Apart(y, q, ks, ens), Sh.High(ks), ap), (le, Fa.end.le(far, g, Gc.Regs.end(r), end, fo))), ((MeTz.under(ks, 32n, Nat.mul(MeTz.Pages(far, g), Nt.Page.words()), wi), L.snd(Lh.Apart(y, q, ks, ens), Sh.High(ks), ap)),
      (Fa.reach(far, g, eng, fo), (MeTz.at.self(r), Equal.trans(Nat, Hp.Eng.max(e), Hp.Eng.max(g), max, MeTz.eng.max(far, g), em))))), (MeTz.apart.watch(lq, y, q, ks, us, w, ens, so, place), {==}))),
    (fl, (MeTz.stays.refl(ks, m), MeTz.stays.refl([Gc.Spot{w, 960n}], m))))

def back(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: MeTz.Words(), +ks: MeTz.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: MeTz.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, side: Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +m3: MeTz.Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: MeTz.Spots(), +old3: MeTz.Spots(),
  live: SsQTz.Here.live(MeTz.Own(q, us, ks, w, m, r, Lg.Most(g), MeTz.Pages(far, g), dp, wb), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3}), +room: Gc.Regs.room(r3, 0n), since: NwQ.Since(MeTz.Own(q, us, ks, w, m, r, Lg.Most(g), MeTz.Pages(far, g), dp, wb), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}, Ss.Here{m3, r3, e3, new3, old3})) ->
  Gc.And(Side(lq, y, max, q, us, ks, w, x, far, m3, r3, MeTz.Piece(far, g, e3), new3, old3, zs), Sh.Stays(ks, m, m3)):
  (+place, (+seen, (_, ((+end, (+eng, +least)), ((+fo, +wi), (+em, (_, (_, +li)))))))) = side
  ((+fit3, ((_, (_, (_, (+at, +em3)))), (_, +pg))), (+fl3, (+sk, _))) = live
  (_, (((+kp, ((+ss, _), +gw)), ((+wm, _), _)), (+aq, _))) = since
  +h = MeTz.Piece(far, g, e3)
  +pp = {MeTz.piece.pages(far, g, e3, pg) : {Hp.Eng.pages(h) == Hp.Eng.pages(g) : Nat}}
  +pm = {Equal.trans(Nat, Hp.Eng.max(h), Hp.Eng.max(e3), max, MeTz.piece.max(far, g, e3), em3) : {Hp.Eng.max(h) == max : Nat}}
  +pa = {Equal.trans(Nat, Hp.Eng.max(h), max, Hp.Eng.max(g), pm, Equal.sym(Nat, Hp.Eng.max(g), max, em)) : {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}}
  +ws = {wm : MeTz.Words.same(m, m3, 960n, w)}
  +end3 = {Equal.trans(Nat, Gc.Regs.end(r3), Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Equal.trans(Nat, Gc.Regs.end(r3), Gc.Regs.end(Hp.Regs.at(r, Gc.Regs.hp(r3))), Gc.Regs.end(r), Equal.cong(Gc.Regs, Nat, z => Gc.Regs.end(z), r3, Hp.Regs.at(r, Gc.Regs.hp(r3)), at), MeTz.end.at(r, Gc.Regs.hp(r3))), end) : {Gc.Regs.end(r3) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  (((%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), pa) : Lc.Place(y, q, lq, ks, us, w, Nat.mul(_, Nt.Page.words())); place),
    (Ah.stand.map(z => MeTz.Seen(ks, w, x, m, new, old, z), z => MeTz.Seen(ks, w, x, m3, new3, old3, z), m, m3, zs, gw, +z => s => MeTz.seen.keep(ks, w, x, m, new, old, m3, new3, old3, kp, ss, ws, z, s), seen),
      (fit3, (((%Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), pp) : {Gc.Regs.end(r3) == Nat.mul(_, Nt.Page.words()) : Nat}; end3), (MeTz.engine.like(g, h, pp, pa, eng), (%Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), pp) : Gc.Le(Rt.Layout.pages(y), _); least))),
        ((MeTz.ok.like(far, g, h, pp, pa, fo), (%Equal.sym(Nat, MeTz.Pages(far, h), MeTz.Pages(far, g), MeTz.pages.like(far, g, h, pp)) : Ap.Within(ks, 32n, Nat.mul(_, Nt.Page.words())); wi)), (pm, (fl3, (room, limits.at(lq, y, m, r, g, m3, r3, h, Gc.Regs.hp(r3), at, pa, MeTz.asked.piece(far, g, e3, aq), li))))))))), sk)

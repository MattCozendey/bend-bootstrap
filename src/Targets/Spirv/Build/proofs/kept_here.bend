# A lane as lane_here.bend has it, with the words behind its piece
# ================================================================
#
# In the heap of a lane (Own.lane) ts are places that the lane leaves alone: in lane_here.bend the list of watched frames, and here also the 1 + n9 words from the end of its piece on (Ts). So the rule of a block (own_seen.bend) forbids
# them, and all runs from a call to the next one keep the one rule of Wd: that of ../../../../Compiler/Runtime/proofs/wide_seen.bend for this lane. FACT more: Wd allows what a block may do.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Lw9
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./lanes_apart.bend as Ap
import ./lane/since.bend as NwQ
import ./lane_far.bend as Fa
import ./lane_enter.bend as Le
import ./lane_here.bend as He
import ./seen_col/plain_lane_here.bend as He0
import ./seen_col/plain_lane_collect.bend as Lc0

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Ts(+n9: Nat, +w: Nat, +ens: Nat) -> Spots():
  [Gc.Spot{w, 960n}, Gc.Spot{ens, 1n+n9}]

def Own(+n9: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +m: Words(), +r: Gc.Regs, +ens: Nat, +pg: Nat, +dp: Nat, +wb: Nt.Wd) -> Ow.Own:
  Ow.Own.lane{q, ks, ens, r, m, us, Ts(n9, w, ens), pg, dp, wb}

# the lane with the list of watched frames at w, the shown cells ks and a piece of max pages. A load sees the bottom frame and the shown cells too
def Wd(+w: Nat, +ks: Spots(), +max: Nat, +n9: Nat) -> Gv9.Wide:
  Gv9.Wide{Lw9.Low{Nat.sub(w, 4n), ks}, Os.Spans.of(Os.Shown(ks)), max, 1n+n9}

# The places
# ----------

def fits(+g: Hp.Eng, e: En.Engine(g)) -> {Nt.Nat.fits(Lg.Most(g)) == True{} : Bool}:
  match g e:
    case Hp.Eng{+p, +a, +o} Tuple{_, +b}:
      Ft.below(Nat.mul(a, Nt.Page.words()), Nat.mul(a, Nt.Page.words()), En.cap.of(Hp.Eng{a, a, o}, Nat.mul(a, Nt.Page.words()), (K.le.refl(a), b), {==}), K.le.refl(Nat.mul(a, Nt.Page.words())))

def apart(+n9: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +ens: Nat, +oe: Gc.Le(Lm.Old(q), ens), +ft: {Nt.Nat.fits(ens) == True{} : Bool}, +so: Gc.Le(Lm.Start(q), Lm.Old(q)), h: Gc.And(Lh.Apart(y, q, [Gc.Spot{w, 960n}], ens), Sh.High([Gc.Spot{w, 960n}]))) ->
  Gc.And(Lh.Apart(y, q, Ts(n9, w, ens), ens), Sh.High(Ts(n9, w, ens))):
  ((+st, (+bo, (_, (a, (b, _))))), (c, _)) = h
  +be = {bo : Gc.Le(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))}
  ((st, (bo, (Unit{}, (a, (b, (Inr{K.le.trans(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens, be, oe)}, (Inr{(K.le.of_zero(n9), (K.le.refl(ens), ft))}, Unit{}))))))), (c, (K.le.trans(4n, Lm.Start(q), ens, st, K.le.trans(Lm.Start(q), Lm.Old(q), ens, so, oe)), Unit{})))

def into.of(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, +so: Gc.Le(Lm.Start(q), Lm.Old(q)), +oe: Gc.Le(Lm.Old(q), Lg.Most(g)), +ft: {Nt.Nat.fits(Lg.Most(g)) == True{} : Bool},
  h: SsQ.Here.live(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old})) -> SsQ.Here.live(Own(n9, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}):
  ((+f, (+fx, ((+ap, +hw), +pg))), (+fl, (+s1, _))) = h
  ((f, (fx, (apart(n9, y, q, w, Lg.Most(g), oe, ft, so, (ap, hw)), pg))), (fl, (s1, He.stays.refl(Ts(n9, w, Lg.Most(g)), m))))

# FACT: a lane is a heap of the copies
def into(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> SsQ.Here.live(Own(n9, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}):
  (+place, (_, (+fit, ((+end, (+eng, _)), _)))) = side
  +ens = Lg.Most(g)
  +so = {Lcd.start.old(y, q, r, new, old, Lcd.place.before(y, q, Gc.Lim.none{}, ks, us, w, ens, place), fit) : Gc.Le(Lm.Start(q), Lm.Old(q))}
  +le = {(%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end) : Gc.Le(_, ens); Fa.mul.le(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), He.engine.le(g, eng))) : Gc.Le(Gc.Regs.end(r), ens)}
  into.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, dp, wb, so, K.le.trans(Lm.Old(q), Gc.Regs.end(r), ens, Le.old.end(y, q, r, new, old, fit), le), fits(g, eng), He.into(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, dp, wb, side))

# FACT: the heap at the end of a function is a lane, and its watched frames have the same trees. As in lane_here.bend
def back(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(),
  live: SsQ.Here.live(Own(n9, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3}), +room: Gc.Regs.room(r3, 0n), since: NwQ.Since(Own(n9, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}, Ss.Here{m3, r3, e3, new3, old3})) ->
  Gc.And(He.Side(y, max, q, us, ks, w, x, far, m3, r3, He.Piece(far, g, e3), new3, old3, zs), Sh.Stays(ks, m, m3)):
  (+place, (+seen, (_, ((+end, (+eng, +least)), ((+fo, +wi), (+em, _)))))) = side
  ((+fit3, ((_, (_, (_, (+at, +em3)))), (_, +pg))), (+fl3, (+sk, _))) = live
  (_, (((+kp, ((+ss, _), +gw)), ((+wm, _), _)), _)) = since
  +h = He.Piece(far, g, e3)
  +pp = {He.piece.pages(far, g, e3, pg) : {Hp.Eng.pages(h) == Hp.Eng.pages(g) : Nat}}
  +pm = {Equal.trans(Nat, Hp.Eng.max(h), Hp.Eng.max(e3), max, He.piece.max(far, g, e3), em3) : {Hp.Eng.max(h) == max : Nat}}
  +pa = {Equal.trans(Nat, Hp.Eng.max(h), max, Hp.Eng.max(g), pm, Equal.sym(Nat, Hp.Eng.max(g), max, em)) : {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}}
  +ws = {wm : He.Words.same(m, m3, 960n, w)}
  +end3 = {Equal.trans(Nat, Gc.Regs.end(r3), Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Equal.trans(Nat, Gc.Regs.end(r3), Gc.Regs.end(Hp.Regs.at(r, Gc.Regs.hp(r3))), Gc.Regs.end(r), Equal.cong(Gc.Regs, Nat, z => Gc.Regs.end(z), r3, Hp.Regs.at(r, Gc.Regs.hp(r3)), at), He.end.at(r, Gc.Regs.hp(r3))), end) : {Gc.Regs.end(r3) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  (((%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), pa) : Lc.Place(y, q, Gc.Lim.none{}, ks, us, w, Nat.mul(_, Nt.Page.words())); place),
    (Ah.stand.map(z => He.Seen(ks, w, x, m, new, old, z), z => He.Seen(ks, w, x, m3, new3, old3, z), m, m3, zs, gw, +z => s => He.seen.keep(ks, w, x, m, new, old, m3, new3, old3, kp, ss, ws, z, s), seen),
      (fit3, (((%Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), pp) : {Gc.Regs.end(r3) == Nat.mul(_, Nt.Page.words()) : Nat}; end3), (He.engine.like(g, h, pp, pa, eng), (%Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), pp) : Gc.Le(Rt.Layout.pages(y), _); least))),
        ((He.ok.like(far, g, h, pp, pa, fo), (%Equal.sym(Nat, He.Pages(far, h), He.Pages(far, g), He.pages.like(far, g, h, pp)) : Ap.Within(ks, 32n, Nat.mul(_, Nt.Page.words())); wi)), (pm, (fl3, room))))))), sk)

# The rule
# --------

def low.first(+w: Nat, +ks: Spots(), +max: Nat, +n9: Nat, +four: Gc.Le(4n, w)) -> {Gv9.Lo(Wd(w, ks, max, n9)) == w : Nat}:
  K.le.sub(4n, w, four)

# what the collector asks of a lane, and back
def side.to(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> He0.Side(Gv9.low(Wd(w, ks, max, n9)), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs):
  ((+a, (+b, ((+four, +c), +d))), +rest) = side
  ((a, (b, (((%Equal.sym(Nat, Gv9.Lo(Wd(w, ks, max, n9)), w, low.first(w, ks, max, n9, four)) : Gc.Le(_, w); K.le.refl(w)), c), d))), rest)

def side.from(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +k: Nat, +v: Nat, side: He0.Side(Gv9.low(Wd(v, ks, k, n9)), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs):
  ((+a, (+b, ((+four, +c), +d))), +rest) = side
  ((a, (b, ((Gv9.four(Wd(v, ks, k, n9), w, four), c), d))), rest)

def side.rule(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Gv9.Side(Wd(w, ks, max, n9), ks, g):
  (_, (_, (_, (_, (_, (+em, _)))))) = side
  (Sh.sub.refl(ks), Equal.sym(Nat, Hp.Eng.max(g), max, em))

def back.one(+s: Nat, +h: Gc.Le(1n, s)) -> {Nat.add(Nat.sub(s, 1n), 1n) == s : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(s, 1n), 1n), 1n+Nat.sub(s, 1n), s, K.add.comm(Nat.sub(s, 1n), 1n), K.le.sub(1n, s, h))

# FACT: a block does only what the rule of the lane allows
def more(+n9: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +m: Words(), +r: Gc.Regs, +ens: Nat, +pg: Nat, +dp: Nat, +wb: Nt.Wd, +max: Nat, +four: Gc.Le(4n, w), +base: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +em: {ens == Nat.mul(max, Nt.Page.words()) : Nat}) ->
  Cm.More(Os.rule(Own(n9, q, us, ks, w, m, r, ens, pg, dp, wb)), Gv9.rule(Wd(w, ks, max, n9))):
  +ws = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), Lm.Start(q), L.le.up(Rl.Watch.back(), w), base) : Gc.Le(w, Lm.Start(q))}
  +s1 = {K.le.trans(1n, w, Lm.Start(q), K.le.trans(1n, 4n, w, {==}, four), ws) : Gc.Le(1n, Lm.Start(q))}
  +v = Nat.sub(w, 4n)
  +e1 = {Equal.trans(Nat, Nat.add(3n+v, 1n), 4n+v, w, K.add.comm(3n+v, 1n), K.le.sub(4n, w, four)) : {Nat.add(3n+v, 1n) == w : Nat}}
  +a = {(%Equal.sym(Nat, Nat.add(3n+v, 1n), w, e1) : Gc.Le(_, Nat.add(Nat.sub(Lm.Start(q), 1n), 1n)); %Equal.sym(Nat, Nat.add(Nat.sub(Lm.Start(q), 1n), 1n), Lm.Start(q), back.one(Lm.Start(q), s1)) : Gc.Le(w, _); ws) : Gc.Le(Nat.add(3n+v, 1n), Nat.add(Nat.sub(Lm.Start(q), 1n), 1n))}
  %Equal.sym(Nat, ens, Nat.mul(max, Nt.Page.words()), em) : Cm.More(Os.rule(Own(n9, q, us, ks, w, m, r, _, pg, dp, wb)), Gv9.rule(Wd(w, ks, max, n9)))
  +e = Nat.mul(max, Nt.Page.words())
  ({==}, (Cm.within.refl(Os.Spans.of(Os.Shown(ks))), ((Inr{Inl{({==}, a)}}, (Inr{Inr{Inr{Inl{(K.le.refl(e), K.le.refl(Nat.add(1n+n9, e)))}}}}, Unit{})), (Cm.within.refl(Os.Spans.of(ks)), ({==}, {==})))))

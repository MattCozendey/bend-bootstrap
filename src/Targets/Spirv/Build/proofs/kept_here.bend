# A lane as lane_here.bend has it, with the words behind its piece
# ================================================================
#
# In the heap of a lane (Own.lane) ts are places that the lane leaves alone: in lane_here.bend the list of watched frames, and here also the 1 + n9 words from the end of its piece on, the gap between its nursery and its old space (Gap)
# and the shown cells (Ts). So the rule of a block (own_seen.bend) forbids them, but for a load of a shown cell, and all runs from a call to the next one keep the one rule of Wd: that of ../../../../Compiler/Runtime/proofs/wide_seen.bend for this lane. FACT more: Wd allows what a block may do.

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
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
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

# n words from a on
def Gap.of(n: Nat, +a: Nat) -> Spots():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      [Gc.Spot{a, 1n+p}]

# what lies between the nursery of the lane, with its spare words, and its old space
def Gap(+y: Rt.Layout, +q: R.Places) -> Spots():
  Gap.of(Nat.sub(Lm.Old(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)))

# the places that the lane does not write: the gap and the shown cells
def Shut(+y: Rt.Layout, +q: R.Places, +ks: Spots()) -> Spots():
  Kp.app(Gap(y, q), ks)

def Ts(+n9: Nat, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +w: Nat, +ens: Nat) -> Spots():
  Con{Gc.Spot{w, 960n}, Con{Gc.Spot{ens, 1n+n9}, Shut(y, q, ks)}}

def Own(+n9: Nat, +y: Rt.Layout, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +m: Words(), +r: Gc.Regs, +ens: Nat, +pg: Nat, +dp: Nat, +wb: Nt.Wd) -> Ow.Own:
  Ow.Own.lane{q, ks, ens, r, m, us, Ts(n9, y, q, ks, w, ens), pg, dp, wb}

# the last word of the watched frames, which says how many of them a collection keeps, and what lies between them and the nursery. For the first lane the pieces of others can be there
def First(+q: R.Places, +w: Nat) -> Spots():
  Gap.of(Nat.sub(Lm.Start(q), Nat.add(959n, w)), Nat.add(959n, w))

# the lane with the list of watched frames at w, the shown cells ks and a piece of max pages. A load sees the watched frames and the shown cells too, and no word of the two gaps. A store may reach the watched frames but for their last word
def Wd(+y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots(), +max: Nat, +n9: Nat) -> Gv9.Wide:
  Gv9.Wide{Lw9.Low{Nat.sub(w, 4n), Kp.app(First(q, w), Shut(y, q, ks)), Nat.add(959n, w)}, Os.Spans.of(Os.Shown(ks)), max, 1n+n9}

# The places
# ----------

def fits(+g: Hp.Eng, e: En.Engine(g)) -> {Nt.Nat.fits(Lg.Most(g)) == True{} : Bool}:
  match g e:
    case Hp.Eng{+p, +a, +o} Tuple{_, +b}:
      Ft.below(Nat.mul(a, Nt.Page.words()), Nat.mul(a, Nt.Page.words()), En.cap.of(Hp.Eng{a, a, o}, Nat.mul(a, Nt.Page.words()), (K.le.refl(a), b), {==}), K.le.refl(Nat.mul(a, Nt.Page.words())))

def gap.cells(n: Nat, +a: Nat, +ks: Spots(), h: Sh.Cells(ks)) -> Sh.Cells(Kp.app(Gap.of(n, a), ks)):
  match n:
    case 0n:
      h
    case 1n+_:
      h

def gap.high(n: Nat, +a: Nat, +ks: Spots(), +four: Gc.Le(4n, a), h: Sh.High(ks)) -> Sh.High(Kp.app(Gap.of(n, a), ks)):
  match n:
    case 0n:
      h
    case 1n+_:
      (four, h)

def gap.far(n: Nat, +a: Nat, +ks: Spots(), +lo: Nat, +at: Nat, +ens: Nat, +le: Gc.Le(Nat.add(n, a), at), h: Sm.Spots.far(ks, lo, a, at, ens)) -> Sm.Spots.far(Kp.app(Gap.of(n, a), ks), lo, a, at, ens):
  match n le:
    case 0n _:
      h
    case 1n+(+p) +le:
      (Inr{K.le.refl(a)}, (Inl{le}, h))

def gap.kin(n: Nat, +a: Nat, +ks: Spots(), +c: Nat, +sn: Nat, +o: Nat, +ca: Gc.Le(c, a), +le: Gc.Le(Nat.add(n, a), o), h: Lw9.Kin(ks, ks, c, sn, a, o)) -> Lw9.Kin(Kp.app(Gap.of(n, a), ks), ks, c, sn, a, o):
  match n le:
    case 0n _:
      h
    case 1n+(+p) +le:
      (Inr{(K.le.trans(c, a, 1n+a, ca, L.le.up(1n, a)), (le, Inr{K.le.refl(a)}))}, h)

def first.kin(n: Nat, +a: Nat, +js: Spots(), +ks: Spots(), +c: Nat, +ca: Gc.Le(c, 1n+a), +sn: Nat, +e: Nat, +o: Nat, +le: Gc.Le(Nat.add(n, a), sn), +so: Gc.Le(sn, o), h: Lw9.Kin(js, ks, c, sn, e, o)) -> Lw9.Kin(Kp.app(Gap.of(n, a), js), ks, c, sn, e, o):
  match n le:
    case 0n _:
      h
    case 1n+(+p) +le:
      (Inr{(ca, (K.le.trans(Nat.add(1n+p, a), sn, o, le, so), Inl{le}))}, h)

# the words from a up to b
def span.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.add(Nat.sub(b, a), a), b):
  +d = Nat.sub(b, a)
  %Equal.sym(Nat, Nat.add(d, a), b, Equal.trans(Nat, Nat.add(d, a), Nat.add(a, d), b, K.add.comm(d, a), K.le.sub(a, b, h))) : Gc.Le(_, b)
  K.le.refl(b)

def gap.le(+y: Rt.Layout, +q: R.Places, +bo: Rv.Before(y, q)) -> Gc.Le(Nat.add(Nat.sub(Lm.Old(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), Lm.Old(q)):
  +a = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  +d = Nat.sub(Lm.Old(q), a)
  +e = {Equal.trans(Nat, Nat.add(d, a), Nat.add(a, d), Lm.Old(q), K.add.comm(d, a), K.le.sub(a, Lm.Old(q), bo)) : {Nat.add(d, a) == Lm.Old(q) : Nat}}
  %Equal.sym(Nat, Nat.add(d, a), Lm.Old(q), e) : Gc.Le(_, Lm.Old(q))
  K.le.refl(Lm.Old(q))

def apart(+n9: Nat, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +w: Nat, +ens: Nat, +oe: Gc.Le(Lm.Old(q), ens), +ft: {Nt.Nat.fits(ens) == True{} : Bool}, +so: Gc.Le(Lm.Start(q), Lm.Old(q)), +sl: Gc.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), h: Gc.And(Lh.Apart(y, q, [Gc.Spot{w, 960n}], ens), Sh.High([Gc.Spot{w, 960n}])), h2: Gc.And(Lh.Apart(y, q, ks, ens), Sh.High(ks))) ->
  Gc.And(Lh.Apart(y, q, Ts(n9, y, q, ks, w, ens), ens), Sh.High(Ts(n9, y, q, ks, w, ens))):
  ((+st, (+bo, (_, (a, (b, _))))), (c, _)) = h
  ((_, (_, (ck, far))), hk) = h2
  +sp = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  +d = Nat.sub(Lm.Old(q), sp)
  +be = {bo : Gc.Le(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))}
  ((st, (bo, (gap.cells(d, sp, ks, ck), (a, (b, (Inr{K.le.trans(sp, Lm.Old(q), ens, be, oe)}, (Inr{(K.le.of_zero(n9), (K.le.refl(ens), ft))}, gap.far(d, sp, ks, Lm.Start(q), Lm.Old(q), ens, gap.le(y, q, bo), far)))))))), (c, (K.le.trans(4n, Lm.Start(q), ens, st, K.le.trans(Lm.Start(q), Lm.Old(q), ens, so, oe)), gap.high(d, sp, ks, K.le.trans(4n, Lm.Start(q), sp, st, sl), hk))))

# the nursery with its spare words is no less than nothing
def start.lim(+y: Rt.Layout, +q: R.Places, r: Gc.Regs, +new: Spots(), +old: Spots(), h: Lc.Fits(y, q, r, new, old)) -> Gc.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))):
  match r h:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{+ho, _}}}}:
      K.le.trans(Lm.Start(q), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Wr.fit.le(new, Lm.Start(q), hp, fn), ho)
    case Gc.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{+hs, _}}}:
      hs

def into.of(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, +so: Gc.Le(Lm.Start(q), Lm.Old(q)), +oe: Gc.Le(Lm.Old(q), Lg.Most(g)), +ft: {Nt.Nat.fits(Lg.Most(g)) == True{} : Bool}, +sl: Gc.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), h2: Gc.And(Lh.Apart(y, q, ks, Lg.Most(g)), Sh.High(ks)),
  h: SsQ.Here.live(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old})) -> SsQ.Here.live(Own(n9, y, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}):
  ((+f, (+fx, ((+ap, +hw), +pg))), (+fl, (+s1, _))) = h
  ((f, (fx, (apart(n9, y, q, ks, w, Lg.Most(g), oe, ft, so, sl, (ap, hw), h2), pg))), (fl, (s1, He.stays.refl(Ts(n9, y, q, ks, w, Lg.Most(g)), m))))

# FACT: a lane is a heap of the copies
def into(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> SsQ.Here.live(Own(n9, y, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}):
  (+place, (_, (+fit, ((+end, (+eng, _)), _)))) = side
  +ens = Lg.Most(g)
  +so = {Lcd.start.old(y, q, r, new, old, Lcd.place.before(y, q, Gc.Lim.none{}, ks, us, w, ens, place), fit) : Gc.Le(Lm.Start(q), Lm.Old(q))}
  +le = {(%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end) : Gc.Le(_, ens); Fa.mul.le(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), He.engine.le(g, eng))) : Gc.Le(Gc.Regs.end(r), ens)}
  into.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, dp, wb, so, K.le.trans(Lm.Old(q), Gc.Regs.end(r), ens, Le.old.end(y, q, r, new, old, fit), le), fits(g, eng), start.lim(y, q, r, new, old, fit), He.apart(y, q, ks, us, w, ens, place), He.into(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, dp, wb, side))

# FACT: the heap at the end of a function is a lane, and its watched frames have the same trees. As in lane_here.bend
def back(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(),
  live: SsQ.Here.live(Own(n9, y, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3}), +room: Gc.Regs.room(r3, 0n), since: NwQ.Since(Own(n9, y, q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), dp, wb), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}, Ss.Here{m3, r3, e3, new3, old3})) ->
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

def low.first(+y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots(), +max: Nat, +n9: Nat, +four: Gc.Le(4n, w)) -> {Gv9.Lo(Wd(y, q, w, ks, max, n9)) == w : Nat}:
  K.le.sub(4n, w, four)

# what the collector asks of a lane, and back
def side.to(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> He0.Side(Gv9.low(Wd(y, q, w, ks, max, n9)), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs):
  ((+a, (+b, ((+four, +c), +d))), +rest) = side
  ((a, (b, (((%Equal.sym(Nat, Gv9.Lo(Wd(y, q, w, ks, max, n9)), w, low.first(y, q, w, ks, max, n9, four)) : Gc.Le(_, w); K.le.refl(w)), c), d))), rest)

def side.from(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +k: Nat, +v: Nat, side: He0.Side(Gv9.low(Wd(y, q, v, ks, k, n9)), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs):
  ((+a, (+b, ((+four, +c), +d))), +rest) = side
  ((a, (b, ((Gv9.four(Wd(y, q, v, ks, k, n9), w, four), c), d))), rest)

def side.rule(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Gv9.Side(Wd(y, q, w, ks, max, n9), ks, g, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q)):
  ((_, (_, ((_, (+base, (+bo, _))), _))), (_, (+fit, (_, (_, (+em, _)))))) = side
  +c = Nat.add(Rl.Watch.back(), w)
  +sp = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  +sl = {start.lim(y, q, r, new, old, fit) : Gc.Le(Lm.Start(q), sp)}
  +d = Nat.add(959n, w)
  ((first.kin(Nat.sub(Lm.Start(q), d), d, Shut(y, q, ks), ks, c, K.le.refl(c), Lm.Start(q), sp, Lm.Old(q), span.le(d, Lm.Start(q), K.le.trans(d, c, Lm.Start(q), L.le.up(1n, d), base)), K.le.trans(Lm.Start(q), sp, Lm.Old(q), sl, bo),
    gap.kin(Nat.sub(Lm.Old(q), sp), sp, ks, c, Lm.Start(q), Lm.Old(q), K.le.trans(c, Lm.Start(q), sp, base, sl), gap.le(y, q, bo), Lw9.kin.sub(ks, ks, c, Lm.Start(q), sp, Lm.Old(q), Sh.sub.refl(ks)))), {==}), Equal.sym(Nat, Hp.Eng.max(g), max, em))

def back.one(+s: Nat, +h: Gc.Le(1n, s)) -> {Nat.add(Nat.sub(s, 1n), 1n) == s : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(s, 1n), 1n), 1n+Nat.sub(s, 1n), s, K.add.comm(Nat.sub(s, 1n), 1n), K.le.sub(1n, s, h))

# the first gap is in the words before the nursery
def first.cover(n: Nat, +a: Nat, +js: Spots(), +m: Nat, +off: Ck.Spans(), +lo: Gc.Le(1n, a), +le: Gc.Le(Nat.add(n, a), Nat.add(m, 1n)), h: Cm.Cover(Os.Spans.of(js), Con{Ck.Span{1n, m}, off}, 0n)) -> Cm.Cover(Os.Spans.of(Kp.app(Gap.of(n, a), js)), Con{Ck.Span{1n, m}, off}, 0n):
  match n le:
    case 0n _:
      h
    case 1n+(+p) +le:
      (Inr{Inl{(lo, le)}}, h)

# FACT: a block does only what the rule of the lane allows
def more(+n9: Nat, +y: Rt.Layout, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +m: Words(), +r: Gc.Regs, +ens: Nat, +pg: Nat, +dp: Nat, +wb: Nt.Wd, +max: Nat, +four: Gc.Le(4n, w), +base: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +em: {ens == Nat.mul(max, Nt.Page.words()) : Nat}) ->
  Cm.More(Os.rule(Own(n9, y, q, us, ks, w, m, r, ens, pg, dp, wb)), Gv9.rule(Wd(y, q, w, ks, max, n9))):
  +ws = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), Lm.Start(q), L.le.up(Rl.Watch.back(), w), base) : Gc.Le(w, Lm.Start(q))}
  +s1 = {K.le.trans(1n, w, Lm.Start(q), K.le.trans(1n, 4n, w, {==}, four), ws) : Gc.Le(1n, Lm.Start(q))}
  +v = Nat.sub(w, 4n)
  +e1 = {Equal.trans(Nat, Nat.add(3n+v, 1n), 4n+v, w, K.add.comm(3n+v, 1n), K.le.sub(4n, w, four)) : {Nat.add(3n+v, 1n) == w : Nat}}
  +a = {(%Equal.sym(Nat, Nat.add(3n+v, 1n), w, e1) : Gc.Le(_, Nat.add(Nat.sub(Lm.Start(q), 1n), 1n)); %Equal.sym(Nat, Nat.add(Nat.sub(Lm.Start(q), 1n), 1n), Lm.Start(q), back.one(Lm.Start(q), s1)) : Gc.Le(w, _); ws) : Gc.Le(Nat.add(3n+v, 1n), Nat.add(Nat.sub(Lm.Start(q), 1n), 1n))}
  %Equal.sym(Nat, ens, Nat.mul(max, Nt.Page.words()), em) : Cm.More(Os.rule(Own(n9, y, q, us, ks, w, m, r, _, pg, dp, wb)), Gv9.rule(Wd(y, q, w, ks, max, n9)))
  +e = Nat.mul(max, Nt.Page.words())
  +zs = Os.Spans.of(Shut(y, q, ks))
  +lst = {Ck.Span{e, 1n+n9} : Ck.Span}
  +wt = {Ck.Span{w, 960n} : Ck.Span}
  +st = {Ck.Span{1n, Nat.sub(Lm.Start(q), 1n)} : Ck.Span}
  ({==}, (Cm.within.more(Os.Spans.of(Os.Shown(ks)), Os.Spans.of(Os.Shown(ks)), Ck.Span{Nat.add(959n, w), 1n}, Cm.within.refl(Os.Spans.of(Os.Shown(ks)))), ((Inr{Inl{({==}, a)}}, (Inr{Inr{Inr{Inl{(K.le.refl(e), K.le.refl(Nat.add(1n+n9, e)))}}}},
    first.cover(Nat.sub(Lm.Start(q), Nat.add(959n, w)), Nat.add(959n, w), Shut(y, q, ks), Nat.sub(Lm.Start(q), 1n), Con{wt, Con{lst, zs}}, K.le.of_zero(Nat.add(958n, w)), (%Equal.sym(Nat, Nat.add(Nat.sub(Lm.Start(q), 1n), 1n), Lm.Start(q), back.one(Lm.Start(q), s1)) : Gc.Le(Nat.add(Nat.sub(Lm.Start(q), Nat.add(959n, w)), Nat.add(959n, w)), _); span.le(Nat.add(959n, w), Lm.Start(q), K.le.trans(Nat.add(959n, w), Nat.add(Rl.Watch.back(), w), Lm.Start(q), L.le.up(1n, Nat.add(959n, w)), base))),
    Cm.cover.of(zs, Con{st, Con{wt, Con{lst, zs}}}, 0n, Cm.within.more(zs, Con{wt, Con{lst, zs}}, st, Cm.within.more(zs, Con{lst, zs}, wt, Cm.within.more(zs, zs, lst, Cm.within.refl(zs)))))))), (Unit{}, ({==}, {==})))))

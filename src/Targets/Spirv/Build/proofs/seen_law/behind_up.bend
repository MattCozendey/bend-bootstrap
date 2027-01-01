# As ./up.bend, with the rule that leaves the watched words
# =========================================================
#
# The rule of a block allows no watched word (narrow), so its run is that of the rule Behind too, or the block is wrong.

import Base
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lanes_block.bend as Bl
import ../lanes_now.bend as N
import ../lane_far.bend as Fa
import ../lane_funs.bend as Lf
import ../lane_here.bend as He
import ../kept_here.bend as Hk
import ../kept_ends.bend as Ke
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../seen/sim_spec.bend as Se
import ../seen/sim_round.bend as Sr
import ./behind.bend as Bh

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def most.of(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), live: SsQ.Here.live(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2})) -> {Lg.Most(g2) == Nat.mul(max, Nt.Page.words()) : Nat}:
  ((_, ((_, (_, (_, (_, +em)))), _)), _) = live
  Equal.cong(Nat, Nat, k => Nat.mul(k, Nt.Page.words()), Hp.Eng.max(g2), max, Equal.trans(Nat, Hp.Eng.max(g2), Hp.Eng.max(Fa.Eng(far, g2)), max, Equal.sym(Nat, Hp.Eng.max(Fa.Eng(far, g2)), Hp.Eng.max(g2), He.eng.max(far, g2)), em))

# k words and the first ones come before the place s
def first.le(+k: Nat, +v: Nat, +w: Nat, +s: Nat, +e: {4n+v == w : Nat}, +base: Gc.Le(Nat.add(k, w), s), +s1: Gc.Le(1n, s)) -> Gc.Le(Nat.add(3n+Nat.add(k, v), 1n), Nat.add(Nat.sub(s, 1n), 1n)):
  +g = {Equal.trans(Nat, Nat.add(k, 4n+v), 4n+Nat.add(v, k), 4n+Nat.add(k, v), K.add.comm(k, 4n+v), Equal.cong(Nat, Nat, z => 4n+z, Nat.add(v, k), Nat.add(k, v), K.add.comm(v, k))) : {Nat.add(k, 4n+v) == 4n+Nat.add(k, v) : Nat}}
  %Equal.sym(Nat, Nat.add(3n+Nat.add(k, v), 1n), 4n+Nat.add(k, v), K.add.comm(3n+Nat.add(k, v), 1n)) : Gc.Le(_, Nat.add(Nat.sub(s, 1n), 1n))
  %Equal.sym(Nat, Nat.add(Nat.sub(s, 1n), 1n), s, Hk.back.one(s, s1)) : Gc.Le(4n+Nat.add(k, v), _)
  %g : Gc.Le(_, s)
  %Equal.sym(Nat, 4n+v, w, e) : Gc.Le(Nat.add(k, _), s)
  base

# the rule of the block allows no word that is watched
def narrow(+n9: Nat, +y: Rt.Layout, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +m: Words(), +r: Gc.Regs, +ens: Nat, +pg: Nat, +dp: Nat, +wb: Nt.Wd, +max: Nat, +four: Gc.Le(4n, w), +base: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +em: {ens == Nat.mul(max, Nt.Page.words()) : Nat}) ->
  Cm.More(Os.rule(Hk.Own(n9, y, q, us, ks, w, m, r, ens, pg, dp, wb)), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9)))):
  +ws = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), Lm.Start(q), L.le.up(Rl.Watch.back(), w), base) : Gc.Le(w, Lm.Start(q))}
  +s1 = {K.le.trans(1n, w, Lm.Start(q), K.le.trans(1n, 4n, w, {==}, four), ws) : Gc.Le(1n, Lm.Start(q))}
  +v = Nat.sub(w, 4n)
  +a = {first.le(960n, v, w, Lm.Start(q), K.le.sub(4n, w, four), base, s1) : Gc.Le(Nat.add(3n+Nat.add(960n, v), 1n), Nat.add(Nat.sub(Lm.Start(q), 1n), 1n))}
  %Equal.sym(Nat, ens, Nat.mul(max, Nt.Page.words()), em) : Cm.More(Os.rule(Hk.Own(n9, y, q, us, ks, w, m, r, _, pg, dp, wb)), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))))
  +e = Nat.mul(max, Nt.Page.words())
  +zs = Os.Spans.of(Hk.Shut(y, q, ks))
  +lst = {Ck.Span{e, 1n+n9} : Ck.Span}
  +wt = {Ck.Span{w, 960n} : Ck.Span}
  +st = {Ck.Span{1n, Nat.sub(Lm.Start(q), 1n)} : Ck.Span}
  ({==}, (Cm.within.more(Os.Spans.of(Os.Shown(ks)), Os.Spans.of(Os.Shown(ks)), Ck.Span{1n+Nat.add(959n, w), 1n}, Cm.within.refl(Os.Spans.of(Os.Shown(ks)))), ((Inr{Inl{({==}, a)}}, (Inr{Inr{Inr{Inl{(K.le.refl(e), K.le.refl(Nat.add(1n+n9, e)))}}}},
    Hk.first.cover(Nat.sub(Lm.Start(q), Nat.add(959n, w)), Nat.add(959n, w), Hk.Shut(y, q, ks), Nat.sub(Lm.Start(q), 1n), Con{wt, Con{lst, zs}}, K.le.of_zero(Nat.add(958n, w)), (%Equal.sym(Nat, Nat.add(Nat.sub(Lm.Start(q), 1n), 1n), Lm.Start(q), Hk.back.one(Lm.Start(q), s1)) : Gc.Le(Nat.add(Nat.sub(Lm.Start(q), Nat.add(959n, w)), Nat.add(959n, w)), _); Hk.span.le(Nat.add(959n, w), Lm.Start(q), K.le.trans(Nat.add(959n, w), Nat.add(Rl.Watch.back(), w), Lm.Start(q), L.le.up(1n, Nat.add(959n, w)), base))),
    Cm.cover.of(zs, Con{st, Con{wt, Con{lst, zs}}}, 0n, Cm.within.more(zs, Con{wt, Con{lst, zs}}, st, Cm.within.more(zs, Con{lst, zs}, wt, Cm.within.more(zs, zs, lst, Cm.within.refl(zs)))))))), (Unit{}, ({==}, {==})))))

def narrow.of(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2})) ->
  Cm.More(Os.rule(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9)))):
  ((_, (_, ((+four, (+base, _)), _))), _) = side
  narrow(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)), max, four, base, most.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, live))

# FACT
def ends(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +t: Fl.Step, +c0: Nt.Ins, +p: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}),
  h: Se.Ends(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, t, Os.Leg.run(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)))) -> Ke.Ends(Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))), Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, t, Gv9.Leg.run(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9)), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps))):
  +mo = {narrow.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, side, live) : Cm.More(Os.rule(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))))}
  Ke.ends.up(Os.rule(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))), mo, Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, t, Os.Leg.run(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Gv9.Leg.run(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9)), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Cm.leg(Os.rule(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))), mo, p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), h)

# FACT
def round(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +c0: Nt.Ins, +p: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}),
  h: Sr.Round(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, Os.Leg.run(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)))) -> Ke.Round(Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))), Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, Gv9.Leg.run(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9)), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps))):
  +mo = {narrow.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, side, live) : Cm.More(Os.rule(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))))}
  Ke.round.up(Os.rule(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))), mo, Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, Os.Leg.run(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Gv9.Leg.run(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9)), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Cm.leg(Os.rule(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Bh.Behind(Hk.Wd(y, q, w, ks, max, n9))), mo, p, c0, ws2, SsQ.Here.state(Hk.Own(n9, y, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), h)

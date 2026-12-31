# From the code of a block to the rule of the lane
# ================================================
#
# The lemmas of ../seen/ say how the code of a call ends when it keeps the rule of its heap. FACTS ends, round: so it does with the rule Wd of ../kept_here.bend, which allows more. Made by handover/inside/kept_law.py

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
import ../seen/sim_spec.bend as Se
import ../seen/sim_round.bend as Sr

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def most.of(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), live: SsQ.Here.live(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2})) -> {Lg.Most(g2) == Nat.mul(max, Nt.Page.words()) : Nat}:
  ((_, ((_, (_, (_, (_, +em)))), _)), _) = live
  Equal.cong(Nat, Nat, k => Nat.mul(k, Nt.Page.words()), Hp.Eng.max(g2), max, Equal.trans(Nat, Hp.Eng.max(g2), Hp.Eng.max(Fa.Eng(far, g2)), max, Equal.sym(Nat, Hp.Eng.max(Fa.Eng(far, g2)), Hp.Eng.max(g2), He.eng.max(far, g2)), em))

def more.of(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2})) ->
  Cm.More(Os.rule(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Hk.Wd(w, ks, max, n9))):
  ((_, (_, ((+four, (+base, _)), _))), _) = side
  Hk.more(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)), max, four, base, most.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, live))

# FACT
def ends(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +t: Fl.Step, +c0: Nt.Ins, +p: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}),
  h: Se.Ends(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, t, Os.Leg.run(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)))) -> Ke.Ends(Gv9.rule(Hk.Wd(w, ks, max, n9)), Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, t, Gv9.Leg.run(Hk.Wd(w, ks, max, n9), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps))):
  +mo = {more.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, side, live) : Cm.More(Os.rule(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Hk.Wd(w, ks, max, n9)))}
  Ke.ends.up(Os.rule(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Hk.Wd(w, ks, max, n9)), mo, Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, t, Os.Leg.run(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Gv9.Leg.run(Hk.Wd(w, ks, max, n9), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Cm.leg(Os.rule(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Hk.Wd(w, ks, max, n9)), mo, p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), h)

# FACT
def round(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +c0: Nt.Ins, +p: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}),
  h: Sr.Round(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, Os.Leg.run(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)))) -> Ke.Round(Gv9.rule(Hk.Wd(w, ks, max, n9)), Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, Gv9.Leg.run(Hk.Wd(w, ks, max, n9), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps))):
  +mo = {more.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, side, live) : Cm.More(Os.rule(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Hk.Wd(w, ks, max, n9)))}
  Ke.round.up(Os.rule(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Hk.Wd(w, ks, max, n9)), mo, Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, Os.Leg.run(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Gv9.Leg.run(Hk.Wd(w, ks, max, n9), p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Cm.leg(Os.rule(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))), Gv9.rule(Hk.Wd(w, ks, max, n9)), mo, p, c0, ws2, SsQ.Here.state(Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2))), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), h)


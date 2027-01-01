# The last call of a turn in a lane
# =================================
#
# The laws of the lanes say of the first lane that it is at a call (Lane.tight and Lane.all of lanes_block.bend). At the last call of a turn, that of Rt.done, this is what the lemma on the end of a turn needs
# (../../../../Compiler/Select/proofs/own/last_runs.bend). FACT ends: the run of Rt.done ends the turn as Flow says, or there is no more memory, or it needs more steps than Ds.Done.steps.

import Base
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/turn_free.bend as Fr
import ../../../../Compiler/Select/proofs/own/frame.bend as Fm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/done_ends.bend as De
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/own/deep.bend as Dp
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../../../Compiler/Select/proofs/own/own_done_later.bend as DlN
import ./lanes_block.bend as Bl
import ./alone_here.bend as He
import ./lanes_apart.bend as Ap

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The lane
# --------

# the lane of last.bend with the places q and the shown cells ks, whose watched frames are at w. m: the memory now
def Rec(+q: R.Places, +ks: Spots(), +w: Nat, +m: Words(), +g: Hp.Eng) -> Ls.Rec:
  Ls.Rec{q, ks, Lg.Most(g), m, [Gc.Spot{w, 960n}]}

def past(ks: Spots(), +top: Nat, h: Ap.Within(ks, 32n, top)) -> Dp.Past(ks):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{lo, _}, more}:
      (K.le.trans(Nu.n24(), 32n, a, {==}, lo), past(rest, top, more))

def Lane(+q: R.Places, +ks: Spots(), +w: Nat, +m: Words(), +g: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +st: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +wi: Dp.Past(ks)) -> Ls.Lane():
  (Rec(q, ks, w, m, g), (K.le.trans(Nu.n24(), w, Lm.Start(q), low, K.le.trans(w, Nat.add(Rl.Watch.back(), w), Lm.Start(q), L.le.up(Rl.Watch.back(), w), st)), (wi, (low, Unit{}))))

# Where the bytes go
# ------------------

def spare.lim(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)):
  De.spare.here(y, fine, r, room)

def past.free(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +p: R.Places, r: Gc.Regs, +new: Spots(), +old: Spots(), +be: Rv.Before(y, p), f: Lc.Fits(y, p, r, new, old), room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Ls.Free.of(p, r, y)):
  match r f:
    case Gc.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{+e, Tuple{+fn, Tuple{+m, Tuple{+fo, +te}}}}}:
      %Equal.sym(Nat, Bool.pick(Nat, Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(Rt.Layout.spare(y), hp)), top, Ls.pick.yes(Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(Rt.Layout.spare(y), hp), Lh.small.yes(p, lim, e))) : Gc.Le(Nat.add(Fl.Split.room(), hp), _)
      De.nursery.sum(Fl.Split.room(), hp, lim, Rt.Layout.spare(y), Lm.Old(p), top, De.spare.room(y, fine), room, (%Equal.sym(Nat, lim, Lm.Lim(p), e) : Gc.Le(Nat.add(Rt.Layout.spare(y), _), Lm.Old(p)); be), Wr.old.le(from, to, old, Lm.Old(p), top, fo))
    case Gc.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inr{Tuple{no, _}}:
      %Equal.sym(Nat, Bool.pick(Nat, Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(Rt.Layout.spare(y), hp)), Nat.add(Rt.Layout.spare(y), hp), Ls.pick.no(Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(Rt.Layout.spare(y), hp), no)) : Gc.Le(Nat.add(Fl.Split.room(), hp), _)
      L.le.both(Fl.Split.room(), Rt.Layout.spare(y), hp, hp, De.spare.room(y, fine), K.le.refl(hp))

# The end
# -------

def side.ends(+lq: Gc.Lim, -y: Rt.Layout, +max: Nat, -q: R.Places, -us: Words(), -ks: Spots(), -w: Nat, -x: Nat, -m: Words(), -r: Gc.Regs, +g: Hp.Eng, -new: Spots(), -old: Spots(), -zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) ->
  Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(En.Engine(g), Gc.And(Gc.Le(Nat.mul(max, Nt.Page.words()), Lg.Most(g)), Gc.And(Gc.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), Gc.And(Gc.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Gc.Lim.bounds(y, lq, r)))))):
  (_, (_, (_, ((+end, (+eng, +le)), (_, (+em, (_, (_, (+gr, +bn))))))))) = side
  (end, (eng, ((%em : Gc.Le(Nat.mul(_, Nt.Page.words()), Lg.Most(g)); K.le.refl(Lg.Most(g))), (gr, (le, bn)))))

def live.of(-A: Data, -B: Data, -C: Data, a: Gc.And(A, C), b: B) -> Gc.And(Gc.And(A, B), C):
  (x, z) = a
  ((x, b), z)

def live(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +low: Gc.Le(Nu.n24(), w), +st: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +pa: Dp.Past(ks), +side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) ->
  Ls.Here.live(Lane(q, ks, w, m, g, low, st, pa), Lr.Bare(lq, y, max), Ss.Here{m, r, g, new, old}):
  +l = Lane(q, ks, w, m, g, low, st, pa)
  live.of(Ow.Live(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old), Ls.Ending(l, y, lq, max, r, g), Ow.Flats(Ls.own(l), m, max), He.into(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs, Nil{}, Nil{}, 0n, Ts.Turn.frame(), side), side.ends(lq, y, max, q, us, ks, w, x, m, r, g, new, old, zs, side))

def fits(+lq: Gc.Lim, -y: Rt.Layout, -max: Nat, -q: R.Places, -us: Words(), -ks: Spots(), -w: Nat, -x: Nat, -m: Words(), -r: Gc.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), -zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) ->
  Gc.And(Lc.Fits(y, q, r, new, old), Gc.Regs.room(r, 0n)):
  (_, (_, (fit, (_, (_, (_, (_, (room, _)))))))) = side
  (fit, room)

def place(+lq: Gc.Lim, -y: Rt.Layout, -max: Nat, -q: R.Places, -us: Words(), -ks: Spots(), -w: Nat, -x: Nat, -m: Words(), -r: Gc.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), -zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) ->
  Gc.And(R.Placed(us, q), Gc.And(Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), Rv.Before(y, q))):
  (((pl, _), (_, ((_, (st, (be, _))), _))), _) = side
  (pl, (st, be))

def shown(+lq: Gc.Lim, +g: Hp.Eng, -y: Rt.Layout, -max: Nat, -q: R.Places, -us: Words(), +ks: Spots(), -w: Nat, -x: Nat, -m: Words(), -r: Gc.Regs, -new: Spots(), -old: Spots(), -zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) -> Dp.Past(ks):
  (_, (_, (_, (_, ((_, wi), _))))) = side
  past(ks, Nat.mul(He.Pages(None{}, g), Nt.Page.words()), wi)

def frame(+lq: Gc.Lim, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +l: Ls.Lane(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +be: Rv.Before(y, Ls.q(l)), h: Gc.And(Lc.Fits(y, Ls.q(l), r, new, old), Gc.Regs.room(r, 0n))) -> DlN.Frame(l, Lr.Bare(lq, y, max), Ss.Here{m, r, g, new, old}, Ls.Free(l, r, y), None{}):
  (fit, +room) = h
  (De.spare.here(y, fine, r, room), (past.free(y, fine, Ls.q(l), r, new, old, be, fit, room), ({==}, Unit{})))

def Ended(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +m: Words(), +g: Hp.Eng, +v: Fl.Val, +n: Nat, +low: Gc.Le(Nu.n24(), w), +r0: Nt.Res) -> Data:
  Hp.Ex(Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), st => Hp.Ex(Dp.Past(ks), pa => Lr.Ends(lq, Lane(q, ks, w, m, g, low, st, pa), y, max, v, n, us, r0)))

def ends.of(+lq: Gc.Lim, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +low: Gc.Le(Nu.n24(), w), +side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs),
  +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(W.Funs(y), fs), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +need: Ls.Need.of(y, lq, max, Ls.Free.of(q, r, y), Gc.Tree.words(Re.Tree.of(v))), +pl: Gc.And(R.Placed(us, q), Gc.And(Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), Rv.Before(y, q))), +pa: Dp.Past(ks), ws: Words(), h: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, ks, ws)) ->
  Ended(lq, y, max, q, us, ks, w, m, g, v, n, low, Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, Lm.St(m, r, g, us), fs)):
  match pl ws h:
    case _ Nil{} e:
      match e:
    case _ Con{_, Nil{}} Tuple{_, e}:
      match e:
    case _ Con{_, Con{_, Con{_, _}}} Tuple{_, Tuple{_, e}}:
      match e:
    case Tuple{+pq, Tuple{+st, +be}} Con{+u, Con{+v0, Nil{}}} Tuple{+a, _}:
      +l = Lane(q, ks, w, m, g, low, st, pa)
      (st, (pa, Lr.ends(lq, l, y, fine, wide, max, us, pq, fs, linked, n, v, good, m, r, g, new, old, live(lq, y, max, q, us, ks, w, x, m, r, g, new, old, zs, low, st, pa, side), Ls.Free(l, r, y),
        frame(lq, y, fine, max, l, m, r, g, new, old, be, fits(lq, y, max, q, us, ks, w, x, m, r, g, new, old, zs, side)), u, v0, Fm.marked(Re.Tree.of(v), m, new, old, ks, 0n, Ts.Turn.frame(), u, Fr.free(v, False{}), a), need)))

# FACT ends
def ends(+lq: Gc.Lim, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +low: Gc.Le(Nu.n24(), w), +side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs),
  +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(W.Funs(y), fs), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +need: Ls.Need.of(y, lq, max, Ls.Free.of(q, r, y), Gc.Tree.words(Re.Tree.of(v))), +ws: Words(), h: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, ks, ws)) ->
  Ended(lq, y, max, q, us, ks, w, m, g, v, n, low, Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, Lm.St(m, r, g, us), fs)):
  ends.of(lq, y, fine, wide, max, q, us, ks, w, x, m, r, g, new, old, zs, low, side, fs, linked, n, v, good, need, place(lq, y, max, q, us, ks, w, x, m, r, g, new, old, zs, side), shown(lq, g, y, max, q, us, ks, w, x, m, r, new, old, zs, side), ws, h)

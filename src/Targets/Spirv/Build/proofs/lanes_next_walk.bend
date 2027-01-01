# lanes_next_walk.bend: where the walk of lanes_meets.bend stands, as lanes_next_joined.bend asks it
#
# LEMMA walk: from Next of lanes_meets.bend (the lane came from the call of a to that of d) and the watched frames xs at a, to Walk of lanes_next_joined.bend at d. The buffer of the memory has q0 pages, and the list of the watched frames is inside

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ./lanes_block.bend as Bl
import ./lanes_due_places.bend as Dp
import ./lanes_holds.bend as H
import ./lanes_meets.bend as Me
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_next_on.bend as On
import ./lanes_next_room.bend as Ro
import ./lanes_next_way.bend as Wy
import ./lanes_next_watched.bend as Nw
import ./lanes_now.bend as N
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_stands_watch.bend as Sw
import ./lanes_tasks_entries.bend as E
import ./lanes_turns.bend as Tu
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

# The list is in the memory
# -------------------------

def Is.num(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{_}:
      True{}
    case _:
      False{}

def in.memory(m: H.Mem(), k: Nat, +x: Nat, h: {Nt.Mem.get(m, k) == Nt.Wd.num{x} : Nt.Wd}) -> Gc.Le(1n+k, Nv.Wds.length(m)):
  match m k:
    case Nil{} _:
      K.ff(Gc.Le(1n+k, 0n), Equal.cong(Nt.Wd, Bool, z => Is.num(z), Nt.Mem.get(Nil{}, k), Nt.Wd.num{x}, h))
    case Con{_, +rest} 0n:
      K.le.of_zero(Nv.Wds.length(rest))
    case Con{_, +rest} 1n+(+j):
      in.memory(rest, j, x, h)

def long(x: Ss.Fix, p: Bl.Where, s: S.Space, +l: Nat, +y: Rt.Layout, +cs: S.Cells, +m: H.Mem(), +g: Hp.Eng, +zs: Gc.Tree, w: Bl.Where.is(l, y, cs, s, p), t: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs)) -> Gc.And(Gc.Le(S.Watch.words(), Wy.Base(s)), Gc.Le(Wy.Base(s), Nv.Wds.length(m))):
  match x p s w t:
    case Ss.Fix{+y0, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +wa, +k, +far} S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} Tuple{_, Tuple{_, Tuple{+e, _}}} Tuple{_, Tuple{Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, mk}, _}}}}}}}}, _}}:
      +b = {Equal.trans(Nat, base, Nat.add(wa, 960n), Nat.add(960n, wa), Equal.sym(Nat, Nat.add(wa, 960n), base, e), K.add.comm(wa, 960n)) : {base == Nat.add(960n, wa) : Nat}}
      %Equal.sym(Nat, base, Nat.add(960n, wa), b) : Gc.And(Gc.Le(960n, _), Gc.Le(_, Nv.Wds.length(m)))
      (K.le.of_zero(wa), in.memory(m, Nat.add(959n, wa), k, mk))

# The forks
# ---------

def forks.less(hs: N.Halfs(), +n: Lr.Nums, +d: Ss.Call, +m: H.Mem(), +w: Nt.Wd, +j: Nat, +k: Nat, +l: Gc.Le(j, k), h: Bl.Forks.at(hs, n, d, m, w, k)) -> Bl.Forks.at(hs, n, d, m, w, j):
  match hs h:
    case Nil{} _:
      Unit{}
    case Con{N.Half{+lo, +hi}, +rest} Tuple{+f, Tuple{+fs, Tuple{o, Tuple{+le, r}}}}:
      (f, (fs, (o, (K.le.trans(j, k, List.length(&2, Fl.Frame, fs), l, le), r))))

# no block leaves fewer frames than the first call has below it
def deep(n: Nat, +bs: S.Blocks(), +a: Me.Pose, +k: Nat, h: Me.Deep(1n+n, bs, a, k)) -> Gc.Le(Bl.Len(Bl.Call.below(Me.Pose.call(a))), k):
  match n h:
    case 0n Tuple{+f, Tuple{+e, Tuple{_, z}}}:
      %Equal.sym(Nat, k, Bl.Len(Bl.Call.below(Me.Pose.call(f))), z) : Gc.Le(Bl.Len(Bl.Call.below(Me.Pose.call(a))), _)
      %e : Gc.Le(Bl.Len(Bl.Call.below(Me.Pose.call(a))), Bl.Len(Bl.Call.below(Me.Pose.call(_))))
      K.le.refl(Bl.Len(Bl.Call.below(Me.Pose.call(a))))
    case 1n+(+p) Tuple{+f, Tuple{_, Tuple{Inl{z}, _}}}:
      K.ft(Gc.Le(Bl.Len(Bl.Call.below(Me.Pose.call(a))), k), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+p, Equal.sym(Nat, 1n+p, 0n, z)))
    case 1n+(+p) Tuple{+f, Tuple{b, Tuple{Inr{+t}, z}}}:
      %Equal.sym(Nat, k, Bl.Len(Bl.Call.below(Me.Pose.call(f))), z) : Gc.Le(Bl.Len(Bl.Call.below(Me.Pose.call(a))), _)
      %Equal.sym(Ph.Fs(), Bl.Call.below(Me.Pose.call(f)), S.Call.frames(Me.Pose.call(f)), Wy.whole(Me.Pose.call(f), t)) : Gc.Le(Bl.Len(Bl.Call.below(Me.Pose.call(a))), Bl.Len(_))
      E.over.len(S.Call.frames(Me.Pose.call(f)), Bl.Call.below(Me.Pose.call(a)), On.blocks(p, bs, a, f, Bl.Call.below(Me.Pose.call(a)), b, E.over.refl(Bl.Call.below(Me.Pose.call(a)))))

# The walk
# --------

def Pose.space(a: Me.Pose) -> S.Space:
  match a:
    case Me.Pose{_, _, _, s, _}:
      s

def Done(+g: N.Prog, +l: Nat, cs: S.Cells, d: Me.Pose, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, +q0: Nat) -> Data:
  match g cs d:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} S.Cells{_, +ks, +ns, +ss} Me.Pose{+e, +w, +m0, +s2, +zs}:
      Gc.And(Jo.Walk(n, ms, top, two, l, e, w, z, q0, s2, ks, ns, ss, m0, u, t, xs, ys, hs, kd), Gc.Le(Wy.Base(s2), Nm.T(q0)))

def words(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, ks, ns, ss}, s)) -> Lw.Words(m, n, ms, v, 1, 0n):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{r, _}}}}}}}}}:
      r

def done(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +m9: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat,
  +p: Bl.Where, +g: Hp.Eng, +few: Gc.Le(Nw.Many(xs), 24n), +ca: N.Call.at(n, ms, top, l, e, w, z, u, S.Cells{m0, ks, ns, ss}, s2), sn: N.Calls.in(u, two), an: N.Arrays.none(l, u), fk: Bl.Forks.at(hs, n, e, m0, w, kd), st: N.Halves.start(ys, hs), kp: N.Notes.kept(ys, Nw.Many(xs), s2, u, t),
  +po: Wy.Posed(xs, Me.Pose{e, w, m0, s2, zs}), ho: Sy.Watch.holds(zs, m0, S.Space.lay(s2), ks, S.Space.watch(s2, 0n)), +wi: Bl.Where.is(l, y, S.Cells{m0, ks, ns, ss}, s2, p), +ti: Bl.Lane.tight(x, p, Bl.Space.here(s2, m0, g), zs), pg: Hp.Ex(Nat, q => Ro.Paged(l, s2, u, q)), lo: Gc.And(Gc.Le(S.Watch.words(), Wy.Base(s2)), Gc.Le(Wy.Base(s2), Nv.Wds.length(m0)))) ->
  Hp.Ex(Nat, q0 => Done(N.Prog{bs, n, y, top, two, ms}, l, S.Cells{m9, ks, ns, ss}, Me.Pose{e, w, m0, s2, zs}, z, u, t, xs, ys, hs, kd, q0)):
  match po pg lo:
    case Tuple{+ez, +po} Tuple{+q0, Tuple{+sm, Tuple{+pg, _}}} Tuple{+l9, +l8}:
      +fq = Dp.small.fits(q0, sm)
      +ec = {Equal.trans(Nat, Gc.Tree.count(zs), Gc.Tree.count(Sw.Trees(xs)), Nw.Many(xs), Equal.cong(Gc.Tree, Nat, j => Gc.Tree.count(j), zs, Sw.Trees(xs), ez), Wy.count.trees(xs)) : {Gc.Tree.count(zs) == Nw.Many(xs) : Nat}}
      (q0, (((ca, (sn, an)), ((fk, st), ((Wy.watched(xs, e, w, m0, s2, zs, ks, Wy.listed(s2, l9), (ez, po), ho),
        (%ec : N.Room.now(m0, s2, _); Ro.room(x, p, s2, l, y, S.Cells{m0, ks, ns, ss}, m0, g, zs, wi, ti, (%Equal.sym(Nat, Gc.Tree.count(zs), Nw.Many(xs), ec) : Gc.Le(_, 24n); few)))), (kp, (fq, pg))))),
        K.le.trans(Wy.Base(s2), Nv.Wds.length(m0), Nm.T(q0), l8, Wa.long(m0, n, ms, u, q0, fq, pg, words(n, ms, top, l, e, w, z, u, m0, ks, ns, ss, s2, ca)))))

def here(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +m9: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat,
  few: Gc.Le(Nw.Many(xs), 24n), an: N.Arrays.none(l, u), fk: Bl.Forks.at(hs, n, e, m0, w, kd), st: N.Halves.start(ys, hs), kp: N.Notes.kept(ys, Nw.Many(xs), s2, u, t), po: Wy.Posed(xs, Me.Pose{e, w, m0, s2, zs}), h: Me.Here(N.Prog{bs, n, y, top, two, ms}, x, l, Me.Pose{e, w, m0, s2, zs}, z, u, S.Cells{m0, ks, ns, ss})) ->
  Hp.Ex(Nat, q0 => Done(N.Prog{bs, n, y, top, two, ms}, l, S.Cells{m9, ks, ns, ss}, Me.Pose{e, w, m0, s2, zs}, z, u, t, xs, ys, hs, kd, q0)):
  match h:
    case Tuple{_, Tuple{ho, Tuple{Tuple{_, Tuple{Tuple{_, sn}, _}}, Tuple{+p, Tuple{+g, Tuple{+us, Tuple{+o, Tuple{Tuple{ca, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{+wi, Tuple{+ti, Tuple{_, Tuple{_, Tuple{_, Tuple{en, Tuple{_, Tuple{Tuple{cz, _}, _}}}}}}}}}}}}}}}}}}}:
      done(bs, n, y, top, two, ms, x, l, m9, ks, ns, ss, e, w, m0, s2, zs, z, u, t, xs, ys, hs, kd, p, g, few, ca, (sn, cz), an, fk, st, kp, po, ho, wi, ti, Ro.pages(l, p, x, s2, m0, g, zs, u, en, ti), long(x, p, s2, l, y, S.Cells{m0, ks, ns, ss}, m0, g, zs, wi, ti))

def with(+bs: S.Blocks(), cs: S.Cells, d: Me.Pose, +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +k: Nat, +kd: Nat, lk: Gc.Le(kd, k),
  few: Gc.Le(Nw.Many(xs), 24n), an: N.Arrays.none(l, u), st: N.Halves.start(ys, hs), kp: N.Notes.kept(ys, Nw.Many(xs), Pose.space(d), u, t), po: Wy.Posed(xs, d), h: Me.At(N.Prog{bs, n, y, top, two, ms}, x, l, cs, d, z, u, hs, k)) ->
  Hp.Ex(Nat, q0 => Done(N.Prog{bs, n, y, top, two, ms}, l, cs, d, z, u, t, xs, ys, hs, kd, q0)):
  match cs d kp po h:
    case S.Cells{+m9, +ks, +ns, +ss} Me.Pose{+e, +w, +m0, +s2, +zs} kp po Tuple{fk, Tuple{_, he}}:
      here(bs, n, y, top, two, ms, x, l, m9, ks, ns, ss, e, w, m0, s2, zs, z, u, t, xs, ys, hs, kd, few, an, forks.less(hs, n, e, m0, w, kd, k, lk, fk), st, kp, po, he)

# LEMMA. kd: how many frames the last one of xs has, or the last entry
def walk(+n: Nat, g: N.Prog, +x: Ss.Fix, +l: Nat, +a: Me.Pose, +cs: S.Cells, +d: Me.Pose, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat,
  few: Gc.Le(Nw.Many(xs), 24n), an: N.Arrays.none(l, u), st: N.Halves.start(ys, hs), kp: N.Notes.kept(ys, Nw.Many(xs), Pose.space(d), u, t), po: Wy.Posed(xs, a), lo: Wy.Lows(xs, a), le: Gc.Le(kd, Bl.Len(Bl.Call.below(Me.Pose.call(a)))), h: Me.Next(1n+n, g, x, l, a, cs, d, z, u, hs)) ->
  Hp.Ex(Nat, q0 => Done(g, l, cs, d, z, u, t, xs, ys, hs, kd, q0)):
  match g h:
    case N.Prog{+bs, +m, +y, +top, +two, +ms} Tuple{+b, Tuple{+k, Tuple{dp, at}}}:
      with(bs, cs, d, m, y, top, two, ms, x, l, z, u, t, xs, ys, hs, k, kd, K.le.trans(kd, Bl.Len(Bl.Call.below(Me.Pose.call(a))), k, le, deep(n, bs, a, k, dp)), few, an, st, kp, Wy.way(1n+n, xs, bs, a, d, Inr{lo}, po, b), at)

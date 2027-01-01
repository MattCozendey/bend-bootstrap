# The lane is above its entries, or at the enter of its last offer
# ===============================================================
#
# Low (./lanes_next_means.bend): all entries of the task are below the call. With Join 1 that is not so: the lane enters the frame of its last offer (Entering of ./lanes_leaves_open.bend). In both cases the program does nothing wrong, and the walk
# comes to the next call.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Me2
import ./lanes_jump_tasks.bend as J
import ./lanes_solo_next.bend as So
import ./lanes_host_starts.bend as Hs
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_stands_watch.bend as Wtr
import ./lanes_stands_now.bend as No
import ./lanes_behind_here.bend as Be
import ./lanes_behind_sees.bend as Bs
import ./lanes_behind_lane.bend as Bn
import ./lanes_jump_rest.bend as Jr
import ./lanes_behind_open.bend as Bo
import ../../../../Compiler/Native/calls.bend as Nc
import ./lanes_leaves_near.bend as Nr
import ./lanes_block.bend as Bl
import ./lanes_leaves_open.bend as Lo

def Under(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Gc.Alt(Me2.Low(own, es, Bl.Call.below(c)), Lo.Entering(own, c, es))

def wrong(-G: Type, +x: Ss.Fix, +pg: Nat, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Bo.Words(), +s: S.Space, +lo: Under(own, c, es), h: Mt.Near(He.With(x, pg), Bo.Pose(own, c, es, ns, k, m, s)), q: Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es)) -> G:
  match lo:
    case Inl{+lo}:
      Bo.wrong(G, x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, h, q)
    case Inr{+lo}:
      Lo.wrong(G, x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, h, q)

def met(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +l: Nat, +n: Nat, +s: S.Space, +m: Bo.Words(), +ks: Bo.Spots(), +ms: N.Halfs(), +out: Mm.Buffers, +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Bs.Vs(), +ws: Bs.Vs(), +v2: Mm.Buffers,
  +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Under(own, c, es), q: Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es),
  fr: @+pg: Nat -> Jr.Frees.law(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s), tn: Bo.Turn(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2),
  h: Be.Stands(g, x, cs, l, s, c, k, z, v0, ks, own, es, ns, ms, out, m)) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match lo:
    case Inl{+lo}:
      Bo.met(n9, big, nl, ml, j, last, g, x, cs, l, n, s, m, ks, ms, out, z, v0, zh, w, hh, t, v, vm, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, fr, tn, h)
    case Inr{+lo}:
      Lo.met(n9, big, nl, ml, j, last, g, x, cs, l, n, s, m, ks, ms, out, z, v0, zh, w, hh, t, v, vm, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, fr, tn, h)

# alone_tight.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../alone_tight.bend as MeTz
import ./told_alone_here.bend as HeTz
import ./told_lanes_block.bend as BlTz
import ./told_lane_tight.bend as TiTz
import ../lanes_block.bend as Bl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tight.bend as Ti
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../alone_here.bend as He

def tight.of(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: MeTz.Words(), +ks: MeTz.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: MeTz.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +side: HeTz.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), out: Ti.Out(ks, w, x, m, new, old, zs)) -> BlTz.Lane.tight(Ss.Fix{y, lq, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs):
  (place, (_, (fit, ((end, (eng, least)), (fo, (em, (fl, (room, li)))))))) = side
  (+ys, (stand, (mk, sv))) = out
  (place, ((ys, (stand, (fit, (end, (eng, (least, (li, (mk, (sv, Unit{}))))))))), (TiTz.far.out(far, g, ks, fo), (em, (fl, room)))))

def side.seen(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: MeTz.Words(), +ks: MeTz.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: MeTz.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +zs: Gc.Tree, side: HeTz.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, zs):
  (_, (seen, _)) = side
  seen

def tight(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: MeTz.Words(), +ks: MeTz.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: MeTz.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: MeTz.Spots(), +old: MeTz.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +side: HeTz.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> BlTz.Lane.tight(Ss.Fix{y, lq, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs):
  tight.of(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, side, Ti.seen.out(ks, w, x, m, new, old, zs, side.seen(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side)))

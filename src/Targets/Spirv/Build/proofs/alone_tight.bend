# The state of the first lane alone, where memory is counted
# ==========================================================
#
# As the last part of ./lane_tight.bend, for each limit

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lane_far.bend as Fa
import ./alone_here.bend as He
import ./lane_roots.bend as Rs
import ./lane_tight.bend as Ti

def Words() -> Data:
  List<&2, Nt.Wd>
def Spots() -> Data:
  List<&2, Gc.Spot>

# The lane
# --------

# FACT
def side(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  t: Bl.Lane.tight(Ss.Fix{y, lq, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs), +s: Bl.Far.small(far), +few: Gc.Le(Gc.Tree.count(zs), 958n)) -> He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs):
  (place, ((+ys, (stand, (fit, (end, (eng, (least, (li, (mk, (sv, _))))))))), (ff, (em, (fl, room))))) = t
  (place, (Ti.seen.in(ks, w, x, m, new, old, zs, ys, stand, few, mk, sv), (fit, ((end, (eng, least)), (Ti.far.in(far, g, ks, ff, s), (em, (fl, (room, li))))))))

def tight.of(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), out: Ti.Out(ks, w, x, m, new, old, zs)) -> Bl.Lane.tight(Ss.Fix{y, lq, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs):
  (place, (_, (fit, ((end, (eng, least)), (fo, (em, (fl, (room, li)))))))) = side
  (+ys, (stand, (mk, sv))) = out
  (place, ((ys, (stand, (fit, (end, (eng, (least, (li, (mk, (sv, Unit{}))))))))), (Ti.far.out(far, g, ks, fo), (em, (fl, room)))))

def side.seen(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, zs):
  (_, (seen, _)) = side
  seen

# FACT
def tight(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Bl.Lane.tight(Ss.Fix{y, lq, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs):
  tight.of(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, side, Ti.seen.out(ks, w, x, m, new, old, zs, side.seen(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side)))

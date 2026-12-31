# collector of a lane: the functions that name no place
# =====================================================
#
# Rt.ensure, Rt.copy, Rt.move, Rt.scan and Rt.follow do in the program of a lane what they do in that for one lane (lane_regs.bend),
# whatever its places are.

import Base
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_funs.bend as Fu
import ./gc_does.bend as D
import ./lane_regs.bend as Lr
import ../../../Shared/proofs/nums.bend as Nu

def Base.funs() -> List<&2, Nat>:
  [8n, 9n, 10n, 11n, Nu.n103()]

def base(+y: Rt.Layout, +q: Lr.Places, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +old: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +new: Sp.Funs.in(Rl.Runtime.funs(y), gs)) -> Lr.Entries(Base.funs(), y, q, Base.funs(), fs, gs):
  +ds = Rl.Runtime.funs(y)
  ((1n, (D.Fun.body(Rt.Fun.ensure(y)), (Fu.find(ds, 8n, Rl.Fun.of(Rt.Fun.ensure(y), y), gs, new, {==}), (Fu.ensure(y, fs, old), {==})))),
    ((3n, (D.Fun.body(Rt.Fun.copy()), (Fu.find(ds, 9n, Rl.Fun.of(Rt.Fun.copy(), y), gs, new, {==}), (Fu.copy(y, fs, old), {==})))),
    ((1n, (D.Fun.body(Rt.Fun.move()), (Fu.find(ds, 10n, Rl.Fun.of(Rt.Fun.move(), y), gs, new, {==}), (Fu.move(y, fs, old), {==})))),
    ((1n, (D.Fun.body(Rt.Fun.scan()), (Fu.find(ds, 11n, Rl.Fun.of(Rt.Fun.scan(), y), gs, new, {==}), (Fu.scan(y, fs, old), {==})))),
    ((1n, (D.Fun.body(Rt.Fun.follow()), (Fu.find(ds, Nu.n103(), Rl.Fun.of(Rt.Fun.follow(), y), gs, new, {==}), (Fu.follow(y, fs, old), {==})))),
    Unit{})))))

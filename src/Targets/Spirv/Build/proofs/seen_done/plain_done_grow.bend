# done_grow.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ./plain_gc_ensure.bend as En0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/done_grow.bend as Me0
import ../seen/plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def ensure.code(+own9: Ow.Own, +n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {En0.Ensure(own9, n, e, m, r, g, fs) == Gv9.Ins.run(own9, n, Me0.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs) : Nt.Res}:
  Rk0.free.run(own9, n, Nt.Fn.rt{Rt.Rt.ensure()}, 1n, Me0.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, Fu.ensure(y, fs, linked), {==}, {==})

def Then(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, r1: Nt.Res) -> Nt.Res:
  Nt.Res.then(r1, v => s2 => Gv9.Ins.run(own9, n, Me0.Grown.code(), Nt.Wds.snoc(ls, v), s2, Ss.Fix.fs(x)))

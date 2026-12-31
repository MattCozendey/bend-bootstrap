# lane_reserve.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs

def Reserve(+own9: Gv9.Wide, +k: Nat, +n: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs)

def Reserved(+own9: Gv9.Wide, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +k: Nat, +n: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +new: Me0.Spots(), +old: Me0.Spots(), +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rs.Pre, p => Sp.And(Me0.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), Me0.Kept(y, q, lq, p, n, m, r, g, us, Reserve(own9, k, n, m, r, g, us, fs))))

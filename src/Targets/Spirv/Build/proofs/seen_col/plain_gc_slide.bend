# gc_slide.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_slide.bend as Me0
import ./plain_gc_ops.bend as O0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O

def Slide(+own9: Gv9.Low, +k: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, r, g), fs)

def store.next(+own9: Gv9.Low, +q: Nat, +i: Nat, +j: Nat, +w: Nt.Wd, +v: Nt.Wd, +x: Nt.Exp, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), val: {Gv9.State.exp(own9, Hp.State.of(m, r, g), x, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, w]) == Some{v} : Maybe<&2, Nt.Wd>}, +fr9: Gv9.Free(own9, j, 1n)) ->
  D0.Does(own9, Nt.Ins.store{Rt.L(1n), 0n, x, Me0.Next.code()}, q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, w], Hp.State.of(m, r, g), fs, Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs)):
  (j, (v, (Hp.State.of(Nt.Wds.set(m, j, v), r, g), ({==}, (val, (O0.store(own9, m, r, g, end, j, v, e, lj, two, fr9), ([Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}],
    (Mv.two(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{1n}), Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{j}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}, O.plus(i, 1n, Ft.below(1n+i, end, c, li)), O.plus(j, 1n, Ft.below(1n+j, end, c, lj))), {==}))))))))

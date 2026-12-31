# gc_reach.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_ensure.bend as En0
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9

def ensured.eng(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fuel: Sp.Le(2n+Hp.Eng.max(g), k)) -> En0.Ensured(own9, y, k, e, m, r, g, fs):
  match g ok:
    case Hp.Eng{+pages, +max, +oks} Tuple{le, most}:
      En0.ensure.run(own9, k, y, fs, found, some, e, m, r, pages, max, M.le.or(e, Sp.Regs.end(r)), oks, pg, le, most, K.le.trans(2n+max, k, Nat.add(k, pages), fuel, K.le.add(k, pages)))

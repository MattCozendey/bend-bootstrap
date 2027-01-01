# lane_collected.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/lane_collected.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ./plain_gc_steps.bend as St0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/impl.bend as Sel

# Rt.collect has no mark
def collect.no(few: Bool, +n: Nat) -> {Ck.Is.bulk(Nt.Fn.rt{Sel.Rt.collect.if(few, n)}) == False{} : Bool}:
  match few:
    case True{}:
      {==}
    case False{}:
      {==}

def code.of(+own9: Gv9.Wide, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Lc.Collect.fun(n)} : Maybe<&2, Nt.Fun>}, +p: Nat) ->
  {Sp0.Fn.run(own9, p, Nt.Fn.rt{Sel.Rt.collect(n)}, Lc.Ls(ws, a, f, Nil{}), s, fs) == Gv9.Ins.run(own9, p, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), s, fs) : Nt.Res}:
  St0.free.code(own9, Lc.Collect.fun(n), p, Lc.Ls(ws, a, f, Nil{}), s, fs, found,
    (%Equal.sym(Nat, Nv.Wds.length(Lc.Ls(ws, a, f, Nil{})), 2n+n, Lo.len.two(ws, n, Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, len)) : {Nat.is_eq(2n+n, _) == True{} : Bool}; K.eq.refl(n) : {Nat.is_eq(2n+n, Nv.Wds.length(Lc.Ls(ws, a, f, Nil{}))) == True{} : Bool}), collect.no(Nat.is_lt(n, 25n), n))

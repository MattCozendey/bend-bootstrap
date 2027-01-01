# sim_block.bend, for runs that keep the rule Wd of ../kept_here.bend. Made by handover/inside/kept_law.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../seen_far/plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Select/proofs/sim_begin.bend as B
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/impl.bend as Sl

def trap.of(+own9: Gv9.Wide, m0: Nat, +n: Nat, +w0: Nt.Wd, +f: Nt.Fn, +f0: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fn: {Nt.Wd.fn(w0) == Some{f} : Maybe<&2, Nt.Fn>}, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(m0, f0, n0, c0)} : Maybe<&2, Nt.Fun>},
  +no: {Nat.is_eq(n0, Nv.Wds.length(ws)) == False{} : Bool}, +nb: {Ck.Is.bulk(f) == False{} : Bool}) -> {Gc0.Wd.run(own9, n, w0, ws, s, fs) == Nt.Res.trap{} : Nt.Res}:
  match m0:
    case 0n:
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w0), Some{f}, fn) : {Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, _), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Ck.Is.bulk(f), False{}, nb) : {Nt.Res.goto(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Sl.Fun.of(0n, f0, n0, c0)}, found) : {Nt.Res.goto(_, Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n0, Nv.Wds.length(ws)), False{}, no) : {Nt.Res.goto.if(_, c0, c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      {==}
    case 1n+(+a):
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w0), Some{f}, fn) : {Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, _), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Ck.Is.bulk(f), False{}, nb) : {Nt.Res.goto(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Sl.Fun.of(1n+a, f0, n0, c0)}, found) : {Nt.Res.goto(_, Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n0, Nv.Wds.length(ws)), False{}, no) : {Nt.Res.goto.if(_, B.Head.ins(a, f0, n0, c0), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      {==}

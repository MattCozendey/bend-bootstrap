# sim_begin.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_begin.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def wd.run(+own9: Gv9.Wide, +n: Nat, +w: Nt.Wd, +f: Nt.Fn, fn: {Nt.Wd.fn(w) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}, len: {Nv.Wds.length(ws) == n0 : Nat}, no: {Ck.Is.bulk(f) == False{} : Bool}) ->
  {Gc0.Wd.run(own9, n, w, ws, s, fs) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w), Some{f}, fn) : {Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, _), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Bool, Ck.Is.bulk(f), False{}, no) : {Nt.Res.goto(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n0, c0}}, found) : {Nt.Res.goto(_, Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  Me0.goto.if(Nat.is_eq(n0, Nv.Wds.length(ws)), c0, c => Gv9.Ins.run(own9, n, c, ws, s, fs), Me0.takes(n0, ws, len))

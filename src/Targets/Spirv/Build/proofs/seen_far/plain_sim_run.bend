# sim_run.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_run.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Native/proofs/checked.bend as Ck

def run.let(+own9: Gv9.Wide, n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Ins.run(own9, n, Nt.Ins.let{e, d}, ls, s, fs) == Gv9.Ins.run(own9, n, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  match n:
    case 0n:
      Me0.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), h)
    case 1n+(+p):
      Me0.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h)

def run.if(+own9: Gv9.Wide, n: Nat, b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}) -> {Gv9.Ins.run(own9, n, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Gv9.Ins.run(own9, n, Me0.Pick(b, h, m), ls, s, fs) : Nt.Res}:
  match n b:
    case 0n True{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Ins.run(own9, 0n, h, ls, s, fs), u => Gv9.Ins.run(own9, 0n, m, ls, s, fs), e)
    case 0n False{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Ins.run(own9, 0n, h, ls, s, fs), u => Gv9.Ins.run(own9, 0n, m, ls, s, fs), e)
    case 1n+(+p) True{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Ins.run(own9, 1n+p, h, ls, s, fs), u => Gv9.Ins.run(own9, 1n+p, m, ls, s, fs), e)
    case 1n+(+p) False{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Ins.run(own9, 1n+p, h, ls, s, fs), u => Gv9.Ins.run(own9, 1n+p, m, ls, s, fs), e)

def run.jump(+own9: Gv9.Wide, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, a: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Gv9.Ins.run(own9, 1n+p, Nt.Ins.jump{f, es}, ls, s, fs) == Gc0.Fn.at(own9, p, f, ws, s, fs) : Nt.Res}:
  Me0.res.words(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), Nv.Wds.length(ws)), b => Gv9.Ins.run(own9, p, b, ws, s, fs)), a)

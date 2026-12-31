# rt_kit.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt

def res.store(+own9: Gv9.Wide, -m: Maybe<&2, Nat>, -b: Nat, -v: Maybe<&2, Nt.Wd>, -w: Nt.Wd, -s: Nt.State, -t: Nt.State, -f: Nt.State -> Nt.Res, ha: {m == Some{b} : Maybe<&2, Nat>}, he: {v == Some{w} : Maybe<&2, Nt.Wd>}, hs: {Gv9.State.store(own9, s, b, w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Nt.Res.adr(m, b => Nt.Res.word(v, w => Nt.Res.state(Gv9.State.store(own9, s, b, w), f))) == f(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nat>, m, Some{b}, ha) : {Nt.Res.adr(_, b => Nt.Res.word(v, w => Nt.Res.state(Gv9.State.store(own9, s, b, w), f))) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Wd>, v, Some{w}, he) : {Nt.Res.word(_, w => Nt.Res.state(Gv9.State.store(own9, s, b, w), f)) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.State>, Gv9.State.store(own9, s, b, w), Some{t}, hs) : {Nt.Res.state(_, f) == f(t) : Nt.Res}
  {==}

def run.store(+own9: Gv9.Wide, n: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +w: Nt.Wd, +t: Nt.State, ha: {Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i) == Some{b} : Maybe<&2, Nat>}, he: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  hs: {Gv9.State.store(own9, s, b, w) == Some{t} : Maybe<&2, Nt.State>}) -> {Gv9.Ins.run(own9, n, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Gv9.Ins.run(own9, n, d, ls, t, fs) : Nt.Res}:
  match n:
    case 0n:
      res.store(own9, Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b, Gv9.State.exp(own9, s, e, ls), w, s, t, s2 => Gv9.Ins.run(own9, 0n, d, ls, s2, fs), ha, he, hs)
    case 1n+(+p):
      res.store(own9, Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b, Gv9.State.exp(own9, s, e, ls), w, s, t, s2 => Gv9.Ins.run(own9, 1n+p, d, ls, s2, fs), ha, he, hs)

# rt_kit.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/checked_at.bend as At
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def fn.run(+own9: Ow.Own, +n: Nat, +f: Nt.Fn, +k: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(k, Nv.Wds.length(ws)))) ->
  {Gc0.Fn.run(own9, n, f, ws, s, fs) == Gv9.Ins.run(own9, n, c, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, k, c}}, found) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), d => Gv9.Ins.run(own9, n, d, ws, s, fs)) == Gv9.Ins.run(own9, n, c, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code.if(Nat.is_eq(k, Nv.Wds.length(ws)), c), Some{c}, Me0.code.if(Nat.is_eq(k, Nv.Wds.length(ws)), c, len)) : {Nt.Res.code(_, d => Gv9.Ins.run(own9, n, d, ws, s, fs)) == Gv9.Ins.run(own9, n, c, ws, s, fs) : Nt.Res}
  {==}

def run.set(+own9: Ow.Own, n: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Ins.run(own9, n, Nt.Ins.set{i, e, d}, ls, s, fs) == Gv9.Ins.run(own9, n, d, ls, Nt.State.set(s, i, w), fs) : Nt.Res}:
  match n:
    case 0n:
      Sr.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 0n, d, ls, Nt.State.set(s, i, w), fs), h)
    case 1n+(+p):
      Sr.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 1n+p, d, ls, Nt.State.set(s, i, w), fs), h)

def res.store(+own9: Ow.Own, -m: Maybe<&2, Nat>, -b: Nat, -v: Maybe<&2, Nt.Wd>, -w: Nt.Wd, -s: Nt.State, -t: Nt.State, -f: Nt.State -> Nt.Res, ha: {m == Some{b} : Maybe<&2, Nat>}, he: {v == Some{w} : Maybe<&2, Nt.Wd>}, hs: {Gv9.State.store(own9, s, b, w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Nt.Res.adr(m, b => Nt.Res.word(v, w => Nt.Res.state(Gv9.State.store(own9, s, b, w), f))) == f(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nat>, m, Some{b}, ha) : {Nt.Res.adr(_, b => Nt.Res.word(v, w => Nt.Res.state(Gv9.State.store(own9, s, b, w), f))) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Wd>, v, Some{w}, he) : {Nt.Res.word(_, w => Nt.Res.state(Gv9.State.store(own9, s, b, w), f)) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.State>, Gv9.State.store(own9, s, b, w), Some{t}, hs) : {Nt.Res.state(_, f) == f(t) : Nt.Res}
  {==}

def run.store(+own9: Ow.Own, n: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +w: Nt.Wd, +t: Nt.State, ha: {Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i) == Some{b} : Maybe<&2, Nat>}, he: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  hs: {Gv9.State.store(own9, s, b, w) == Some{t} : Maybe<&2, Nt.State>}) -> {Gv9.Ins.run(own9, n, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Gv9.Ins.run(own9, n, d, ls, t, fs) : Nt.Res}:
  match n:
    case 0n:
      res.store(own9, Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b, Gv9.State.exp(own9, s, e, ls), w, s, t, s2 => Gv9.Ins.run(own9, 0n, d, ls, s2, fs), ha, he, hs)
    case 1n+(+p):
      res.store(own9, Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b, Gv9.State.exp(own9, s, e, ls), w, s, t, s2 => Gv9.Ins.run(own9, 1n+p, d, ls, s2, fs), ha, he, hs)

# A function without a mark
# -------------------------
# fn.run above does not hold at a mark, where a run does more than the code; these hold

# the run at it is the run where no mark may be
def free.at(+own9: Ow.Own, +n: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, no: {Ck.Is.bulk(f) == False{} : Bool}) -> {Gc0.Fn.run(own9, n, f, ws, s, fs) == Gc0.Fn.at(own9, n, f, ws, s, fs) : Nt.Res}:
  %Equal.sym(Bool, Ck.Marked(Gv9.rule(own9), f), False{}, At.unmarked(Gv9.rule(own9), f, no)) : {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), +c => Ck.Call.if(_, Gv9.rule(own9), f, ws, s, Nt.Ins.run(n, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), n, c, ws2, s0, fs))) == Nt.Res.code(Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) : Nt.Res}
  {==}

# and the run of its code
def free.run(+own9: Ow.Own, +n: Nat, +f: Nt.Fn, +k: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(k, Nv.Wds.length(ws))), no: {Ck.Is.bulk(f) == False{} : Bool}) ->
  {Gc0.Fn.run(own9, n, f, ws, s, fs) == Gv9.Ins.run(own9, n, c, ws, s, fs) : Nt.Res}:
  %Equal.sym(Bool, Ck.Marked(Gv9.rule(own9), f), False{}, At.unmarked(Gv9.rule(own9), f, no)) : {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), +c => Ck.Call.if(_, Gv9.rule(own9), f, ws, s, Nt.Ins.run(n, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), n, c, ws2, s0, fs))) == Gv9.Ins.run(own9, n, c, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, k, c}}, found) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), d => Gv9.Ins.run(own9, n, d, ws, s, fs)) == Gv9.Ins.run(own9, n, c, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code.if(Nat.is_eq(k, Nv.Wds.length(ws)), c), Some{c}, Me0.code.if(Nat.is_eq(k, Nv.Wds.length(ws)), c, len)) : {Nt.Res.code(_, d => Gv9.Ins.run(own9, n, d, ws, s, fs)) == Gv9.Ins.run(own9, n, c, ws, s, fs) : Nt.Res}
  {==}

# no function that makes a cell has a mark
def box.no(sp: Nt.Special) -> {Ck.Is.bulk(Nt.Fn.rt{Sl.Rt.box(sp)}) == False{} : Bool}:
  match sp:
    case Nt.Special.zero{}:
      {==}
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      {==}
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}
    case Nt.Special.none{}:
      {==}

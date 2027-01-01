# gc_spec.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/checked_at.bend as At
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def Fn.run(+own9: Ow.Own, +p: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), +c => Gv9.Go(own9, p, f, c, ws, s, fs))

# the same where no mark may be
def Fn.plain(+own9: Ow.Own, +p: Nat, f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, p, c, ws, s, fs))

def Fn.at.if(b: Bool, +own9: Ow.Own, +p: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match b:
    case True{}:
      Fn.plain(own9, p, f, ws, s, fs)
    case False{}:
      Fn.run(own9, p, f, ws, s, fs)

# the same, said so that at a function that is named and has no mark it is its run by computation
def Fn.at(+own9: Ow.Own, +p: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Fn.at.if(Ck.Is.bulk(f), own9, p, f, ws, s, fs)

def at.if(b: Bool, +own9: Ow.Own, +p: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Ck.Is.bulk(f) == b : Bool}) -> {Fn.plain(own9, p, f, ws, s, fs) == Fn.at.if(b, own9, p, f, ws, s, fs) : Nt.Res}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Ck.Marked(Gv9.rule(own9), f), False{}, At.unmarked(Gv9.rule(own9), f, e)) : {Nt.Res.code(Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, p, c, ws, s, fs)) == Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), +c => Ck.Call.if(_, Gv9.rule(own9), f, ws, s, Nt.Ins.run(p, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), p, c, ws2, s0, fs))) : Nt.Res}
      {==}

def at.is(+own9: Ow.Own, +p: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> {Fn.plain(own9, p, f, ws, s, fs) == Fn.at(own9, p, f, ws, s, fs) : Nt.Res}:
  at.if(Ck.Is.bulk(f), own9, p, f, ws, s, fs, {==})

def at.to(+own9: Ow.Own, +p: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: {Fn.at(own9, p, f, ws, s, fs) == r : Nt.Res}) -> {Fn.plain(own9, p, f, ws, s, fs) == r : Nt.Res}:
  Equal.trans(Nt.Res, Fn.plain(own9, p, f, ws, s, fs), Fn.at(own9, p, f, ws, s, fs), r, at.is(own9, p, f, ws, s, fs), h)

def Wd.run(+own9: Ow.Own, +p: Nat, x: Nt.Wd, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), c => Gv9.Ins.run(own9, p, c, ws, s, fs))

# The way over the collector, hop by hop
# ======================================
#
# A function that asks for memory goes to Rt.collect, and this one starts the function again. Each of the two is one hop (Compiler/Native/proofs/hop.bend).
# LEMMAs: asks, back.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Select/impl.bend as Sl
import ./lane_ruled.bend as Ru
import ./lane_mute.bend as Mu

def Words() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Collector(+ws: Words()) -> Nt.Fn:
  Nt.Fn.rt{Sl.Rt.collect(List.length(&2, Nt.Wd, ws))}

# a function with the words ws goes to the collector at once
def Once(+fs: Funs(), +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Words(), +t: Nt.State) -> Data:
  Gc.And(Gc.And({n == 1n+j : Nat}, {f1 == Collector(ws) : Nt.Fn}), Gc.And(Gc.And({List.length(&2, Nt.Wd, us) == 2n+List.length(&2, Nt.Wd, ws) : Nat}, Gc.Le(List.length(&2, Nt.Wd, ws), Nu.n40())), {Ho.run(n, c, ws, s, fs) == Ho.tail(j, f1, us, t) : Nt.Res}))

# The function f with the words us is the collector for the words ws, with its code, and it was asked by g: behind ws stand how much room g wants, and the word of g. So it goes back to g
def Asked(+fs: Funs(), +f: Nt.Fn, +ws: Words(), +w: Nt.Wd, +us: Words(), +g: Nt.Fn) -> Data:
  Gc.And({f == Collector(ws) : Nt.Fn}, Gc.And({us == List.append(&2, Nt.Wd, ws, [w, Nt.Wd.hdr{0n, g}]) : Words()}, Gc.Alt({Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{Rl.Collect.code(List.length(&2, Nt.Wd, ws))} : Maybe<&2, Nt.Ins>},
    {Nt.Fun.find(fs, f) == Some{Rt.Fun.collect(List.length(&2, Nt.Wd, ws))} : Maybe<&2, Nt.Fun>})))

# the function f goes to the collector, and this one goes back to f
def Twice(+fs: Funs(), +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Words(), +t: Nt.State) -> Data:
  Hp.Ex(Words(), vs => Hp.Ex(Nt.Ins, d => Gc.And(Gc.And({n == 2n+j : Nat}, Gc.And({f == f1 : Nt.Fn}, Hp.Ex(Nt.Wd, w => Asked(fs, Collector(ws), ws, w, vs, f)))), Gc.And(Once(fs, n, c, ws, s, 1n+j, Collector(ws), vs, s),
    Gc.And({Nt.Fun.code(Nt.Fun.find(fs, Collector(ws)), List.length(&2, Nt.Wd, vs)) == Some{d} : Maybe<&2, Nt.Ins>}, {Ho.run(1n+j, d, vs, s, fs) == Ho.tail(j, f, us, t) : Nt.Res})))))

def Two(+fs: Funs(), +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Words(), +t: Nt.State) -> Data:
  Gc.Alt(Once(fs, n, c, ws, s, j, f1, us, t), Twice(fs, n, f, c, ws, s, j, f1, us, t))

# LEMMA
def asks(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +ws: Words(), +c: Nt.Ins, t: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, Words()>},
  g: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Ho.run(1n+p, Nt.Ins.if{o, x, y, Nt.Ins.jump{f, es}, d}, ls, s, fs) == Ho.tail(p, f, ws, s) : Nt.Res}:
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{True{}}, t) : {Nt.Res.if(_, u => Ho.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs), u => Ho.run(1n+p, d, ls, s, fs)) == Ho.tail(p, f, ws, s) : Nt.Res}
  %Equal.sym(Maybe<&2, Words()>, Nt.State.exps(s, es, ls), Some{ws}, e) : {Nt.Res.words(_, +vs => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, vs)), u => Ho.tail(p, f, vs, s))) == Ho.tail(p, f, ws, s) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Some{c}, g) : {Nt.Res.code(_, u => Ho.tail(p, f, ws, s)) == Ho.tail(p, f, ws, s) : Nt.Res}
  {==}

def goto.if(b: Bool, +f: Nt.Fn, +m: Nat, +c1: Nt.Ins, +c: Nt.Ins, +z: Nt.Res, e: {Nt.Fun.code.if(b, c1) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Nt.Res.goto.if(b, c1, _ => z) == z : Nt.Res}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Ins, {Nt.Res.goto.if(False{}, c1, _ => z) == z : Nt.Res}, c, e)

def goto.at(d: Maybe<&2, Nt.Fun>, +n: Nat, +c: Nt.Ins, +z: Nt.Res, e: {Nt.Fun.code(d, n) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Nt.Res.goto(d, n, _ => z) == z : Nt.Res}:
  match d:
    case Some{Nt.Fun{+f, +m, +c1}}:
      goto.if(Nat.is_eq(m, n), f, m, c1, c, z, e)
    case None{}:
      K.none.some(Nt.Ins, {Nt.Res.goto(None{}, n, _ => z) == z : Nt.Res}, c, e)

# LEMMA
def back(+n: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +ws: Words(), +t: Nt.State, +b: Nt.Ins, eq: {Leg.run(n, c, ls, s, fs) == Leg.goto(j, Nt.Wd.hdr{0n, f}, ws, t) : Nt.Res}, e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}) ->
  {Ho.run(n, c, ls, s, fs) == Ho.tail(j, f, ws, t) : Nt.Res}:
  Equal.trans(Nt.Res, Ho.run(n, c, ls, s, fs), Ru.Hop(Leg.run(n, c, ls, s, fs), fs), Ho.tail(j, f, ws, t), Mu.hopped(n, c, ls, s, fs), (%Equal.sym(Nt.Res, Leg.run(n, c, ls, s, fs), Leg.goto(j, Nt.Wd.hdr{0n, f}, ws, t), eq) : {Ru.Hop(_, fs) == Ho.tail(j, f, ws, t) : Nt.Res};
    goto.at(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), b, Ho.tail(j, f, ws, t), e)))

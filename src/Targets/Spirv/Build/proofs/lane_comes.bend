# How a function of a lane comes to its own code, and no frame is made before
# ==========================================================================
#
# Came: a function starts with the test of the room. It has the room, or the collector runs and starts it again, and the functions on this way make no frame. Tested: then the test says that there is room, so the run is that of the
# function's own code, also under the rule of ../../../../Compiler/Native/proofs/checked.bend. Stopped: the collector ends the run, for memory has an end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ./lanes_last.bend as La
import ./lane_ruled.bend as Ru
import ./lane_mute.bend as Mu
import ./lane_quiets.bend as Qu
import ./lane_twice.bend as Tw

def Words() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Adrs() -> Data:
  List<&2, Nat>

# the test of the room has gone well: the code c goes on as c0
def Tested(+c: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State) -> Data:
  Gc.Alt({c == c0 : Nt.Ins}, Hp.Ex(Nt.Test, o => Hp.Ex(Nt.Exp, x => Hp.Ex(Nt.Exp, y => Hp.Ex(Nt.Ins, d => Gc.And({c == Nt.Ins.if{o, x, y, d, c0} : Nt.Ins}, {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}))))))

def ck.if(n: Nat, +as: Adrs(), +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +d: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Hc.run(La.Frames.only(as), n, Nt.Ins.if{o, x, y, d, c0}, ls, s, fs) == Hc.run(La.Frames.only(as), n, c0, ls, s, fs) : Nt.Res}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Bool>, Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Ru.state.test(as, s, o, x, y, ls)) : {Nt.Res.if(_, u => Hc.run(La.Frames.only(as), 0n, d, ls, s, fs), u => Hc.run(La.Frames.only(as), 0n, c0, ls, s, fs)) == Hc.run(La.Frames.only(as), 0n, c0, ls, s, fs) : Nt.Res}
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : {Nt.Res.if(_, u => Hc.run(La.Frames.only(as), 0n, d, ls, s, fs), u => Hc.run(La.Frames.only(as), 0n, c0, ls, s, fs)) == Hc.run(La.Frames.only(as), 0n, c0, ls, s, fs) : Nt.Res}
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Bool>, Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Ru.state.test(as, s, o, x, y, ls)) : {Nt.Res.if(_, u => Hc.run(La.Frames.only(as), 1n+p, d, ls, s, fs), u => Hc.run(La.Frames.only(as), 1n+p, c0, ls, s, fs)) == Hc.run(La.Frames.only(as), 1n+p, c0, ls, s, fs) : Nt.Res}
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : {Nt.Res.if(_, u => Hc.run(La.Frames.only(as), 1n+p, d, ls, s, fs), u => Hc.run(La.Frames.only(as), 1n+p, c0, ls, s, fs)) == Hc.run(La.Frames.only(as), 1n+p, c0, ls, s, fs) : Nt.Res}
      {==}

def ho.if(n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +d: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Ho.run(n, Nt.Ins.if{o, x, y, d, c0}, ls, s, fs) == Ho.run(n, c0, ls, s, fs) : Nt.Res}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : {Nt.Res.if(_, u => Ho.run(0n, d, ls, s, fs), u => Ho.run(0n, c0, ls, s, fs)) == Ho.run(0n, c0, ls, s, fs) : Nt.Res}
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : {Nt.Res.if(_, u => Ho.run(1n+p, d, ls, s, fs), u => Ho.run(1n+p, c0, ls, s, fs)) == Ho.run(1n+p, c0, ls, s, fs) : Nt.Res}
      {==}

# FACT
def ck(+c: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, t: Tested(c, c0, ls, s), +n: Nat, +as: Adrs(), +fs: Funs()) -> {Hc.run(La.Frames.only(as), n, c, ls, s, fs) == Hc.run(La.Frames.only(as), n, c0, ls, s, fs) : Nt.Res}:
  match t:
    case Inl{e}:
      Equal.cong(Nt.Ins, Nt.Res, z => Hc.run(La.Frames.only(as), n, z, ls, s, fs), c, c0, e)
    case Inr{Tuple{+o, Tuple{+x, Tuple{+y, Tuple{+d, Tuple{e, +g}}}}}}:
      %Equal.sym(Nt.Ins, c, Nt.Ins.if{o, x, y, d, c0}, e) : {Hc.run(La.Frames.only(as), n, _, ls, s, fs) == Hc.run(La.Frames.only(as), n, c0, ls, s, fs) : Nt.Res}
      ck.if(n, as, o, x, y, d, c0, ls, s, fs, g)

# FACT
def ho(+c: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, t: Tested(c, c0, ls, s), +n: Nat, +fs: Funs()) -> {Ho.run(n, c, ls, s, fs) == Ho.run(n, c0, ls, s, fs) : Nt.Res}:
  match t:
    case Inl{e}:
      Equal.cong(Nt.Ins, Nt.Res, z => Ho.run(n, z, ls, s, fs), c, c0, e)
    case Inr{Tuple{+o, Tuple{+x, Tuple{+y, Tuple{+d, Tuple{e, +g}}}}}}:
      %Equal.sym(Nt.Ins, c, Nt.Ins.if{o, x, y, d, c0}, e) : {Ho.run(n, _, ls, s, fs) == Ho.run(n, c0, ls, s, fs) : Nt.Res}
      ho.if(n, o, x, y, d, c0, ls, s, fs, g)

# The way to the collector and back
# ---------------------------------

def pass.if(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop, e: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, h: Pc.Passes(La.Frames.only(Nil{}), 1n+p, c, ls, s, fs, g)) ->
  Pc.Passes(La.Frames.only(Nil{}), 1n+p, Nt.Ins.if{o, x, y, c, d}, ls, s, fs, g):
  %Equal.sym(Maybe<&2, Bool>, Ck.State.test(La.Frames.only(Nil{}), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Ru.state.test(Nil{}, s, o, x, y, ls)) : P.In.if(_, u => Pc.Passes(La.Frames.only(Nil{}), 1n+p, c, ls, s, fs, g), u => Pc.Passes(La.Frames.only(Nil{}), 1n+p, d, ls, s, fs, g))
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{True{}}, e) : P.In.if(_, u => Pc.Passes(La.Frames.only(Nil{}), 1n+p, c, ls, s, fs, g), u => Pc.Passes(La.Frames.only(Nil{}), 1n+p, d, ls, s, fs, g))
  h

def pass.jump(+p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop, +ws: Words(), e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, Words()>}, h: P.Enter(p, f, ws, s, fs, g, i => Pc.Passes(La.Frames.only(Nil{}), p, i, ws, s, fs, g))) ->
  Pc.Passes(La.Frames.only(Nil{}), 1n+p, Nt.Ins.jump{f, es}, ls, s, fs, g):
  %Equal.sym(Maybe<&2, Words()>, Ck.State.exps(La.Frames.only(Nil{}), s, es, ls), Nt.State.exps(s, es, ls), Ru.state.exps(Nil{}, s, es, ls)) : P.In.words(_, +vs => P.Enter(p, f, vs, s, fs, g, i => Pc.Passes(La.Frames.only(Nil{}), p, i, vs, s, fs, g)))
  %Equal.sym(Maybe<&2, Words()>, Nt.State.exps(s, es, ls), Some{ws}, e) : P.In.words(_, +vs => P.Enter(p, f, vs, s, fs, g, i => Pc.Passes(La.Frames.only(Nil{}), p, i, vs, s, fs, g)))
  h

# the function asks: es are the words for the collector, whose function f has the code b, and it comes to g
def asks(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop, +ws: Words(), t: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, Words()>},
  h: P.Enter(p, f, ws, s, fs, g, i => Pc.Passes(La.Frames.only(Nil{}), p, i, ws, s, fs, g))) -> Pc.Passes(La.Frames.only(Nil{}), 1n+p, Nt.Ins.if{o, x, y, Nt.Ins.jump{f, es}, d}, ls, s, fs, g):
  pass.if(p, o, x, y, Nt.Ins.jump{f, es}, d, ls, s, fs, g, t, pass.jump(p, f, es, ls, s, fs, g, ws, e, h))

# FACT: the collector, which starts the function f again
def collects(+n: Nat, +n0: Nat, +ls: Words(), +s: Nt.State, +fs: Funs(), all: Ru.Stills(Qu.Collectors(), fs), +j: Nat, +f: Nt.Fn, +ws: Words(), +s2: Nt.State, +c: Nt.Ins, eq: {Leg.run(n, Lq.Code.all(n0), ls, s, fs) == Leg.goto(j, Nt.Wd.hdr{0n, f}, ws, s2) : Nt.Res}, e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}) ->
  Pc.Passes(La.Frames.only(Nil{}), n, Lq.Code.all(n0), ls, s, fs, P.Stop{j, f, ws, s2}):
  Mu.passes(n, Lq.Code.all(n0), Nil{}, fs, P.Stop{j, f, ws, s2}, Qu.Collectors(), all, ls, s, Qu.all(n0),
    (%Equal.sym(Nt.Res, Leg.run(n, Lq.Code.all(n0), ls, s, fs), Leg.goto(j, Nt.Wd.hdr{0n, f}, ws, s2), eq) : Mu.Now(_, fs, P.Stop{j, f, ws, s2}); (f, ({==}, (c, (e, {==}))))))

# the run of the code c with n steps from the state s comes to a function that ends it with r, and no frame is made before
def Stopped(+fs: Funs(), +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +u: Nt.State) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Nt.Fn, f => Hp.Ex(Words(), vs => Hp.Ex(Nt.Ins, d => Gc.And(Gc.And(Pc.Passes(La.Frames.only(Nil{}), n, c, ws, s, fs, P.Stop{j, f, vs, s}), Tw.Once(fs, n, c, ws, s, j, f, vs, s)), Gc.And({Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, vs)) == Some{d} : Maybe<&2, Nt.Ins>},
    {Ho.run(j, d, vs, s, fs) == Ho.done(Nt.Status.memory(), u) : Nt.Res}))))))

# a run that ends at once is the same without a rule
def ends(+n: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +w: Nt.Wd, +u: Nt.State, eq: {Leg.run(n, c, ls, s, fs) == Leg.done(w, u) : Nt.Res}) -> {Ho.run(n, c, ls, s, fs) == Ho.done(w, u) : Nt.Res}:
  Equal.trans(Nt.Res, Ho.run(n, c, ls, s, fs), Ru.Hop(Leg.run(n, c, ls, s, fs), fs), Ho.done(w, u), Mu.hopped(n, c, ls, s, fs), Equal.cong(Nt.Res, Nt.Res, z => Ru.Hop(z, fs), Leg.run(n, c, ls, s, fs), Leg.done(w, u), eq))

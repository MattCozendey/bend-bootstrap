# The first instruction of a function of a lane
# =============================================
#
# A function that asks for words compares Reg.lim with Reg.hp and goes to the collector when there are too few (Head.ins of ../../../../Compiler/Select/proofs/sim_begin.bend). What this test and the words of the
# collector are, in the state of a lane; and that a run passes a function (../../../../Compiler/Native/proofs/passes.bend) when the branch does that the test takes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as Ge
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_begin.bend as B
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr

def Words() -> Data:
  List<&2, Nt.Wd>

# the state of a lane, in the terms of both
def state.eq(+o: Ow.Own, +m: Words(), r: Gc.Regs, +g: Hp.Eng) -> {Ow.state(o, m, r, g) == Lm.St(m, r, g, Ow.us(o)) : Nt.State}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def room.test(+m: Words(), r: Gc.Regs, +g: Hp.Eng, +us: Words(), +a: Nat, +ws: Words(), +b: Bool, fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, h: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == b : Bool}) ->
  {Nt.State.test(Lm.St(m, r, g, us), Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, ws) == Some{b} : Maybe<&2, Bool>}:
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{1n+a}), Some{Nt.Wd.adr{Nat.add(1n+a, hp)}}, O.plus(hp, 1n+a, fits)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{lim}}, _) == Some{b} : Maybe<&2, Bool>}
      O.some(Bool, Nat.is_lt(lim, Nat.add(1n+a, hp)), b, h)

# the words of the collector
def ask.exps(+o: Ow.Own, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +n: Nat, +a: Nat, +f: Nt.Fn, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}) ->
  {Nt.State.exps(Lm.St(m, r, g, Ow.us(o)), Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Words()>}:
  %state.eq(o, m, r, g) : {Nt.State.exps(_, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Words()>}
  %len : {Nt.State.exps(Ow.state(o, m, r, g), Sl.Exp.locs(_, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Words()>}
  Ow.locs.run(o, ws, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], [Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}], ws, m, r, g, Ge.gets.refl(ws), {==})

# Passes
# ------

def pass.if(n: Nat, b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: P.Stop, e: {Nt.State.test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}, h: P.Passes(n, Sr.Pick(b, c, d), ls, s, fs, g)) ->
  P.Passes(n, Nt.Ins.if{o, x, y, c, d}, ls, s, fs, g):
  match n b:
    case 0n True{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{True{}}, e) : P.In.if(_, u => P.Passes(0n, c, ls, s, fs, g), u => P.Passes(0n, d, ls, s, fs, g))
      h
    case 0n False{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : P.In.if(_, u => P.Passes(0n, c, ls, s, fs, g), u => P.Passes(0n, d, ls, s, fs, g))
      h
    case 1n+(+p) True{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{True{}}, e) : P.In.if(_, u => P.Passes(1n+p, c, ls, s, fs, g), u => P.Passes(1n+p, d, ls, s, fs, g))
      h
    case 1n+(+p) False{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : P.In.if(_, u => P.Passes(1n+p, c, ls, s, fs, g), u => P.Passes(1n+p, d, ls, s, fs, g))
      h

def pass.jump(+p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: P.Stop, +ws: Words(), +b: Nt.Ins, e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, Words()>}, +c: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>},
  h: P.Passes(p, b, ws, s, fs, g)) -> P.Passes(1n+p, Nt.Ins.jump{f, es}, ls, s, fs, g):
  %Equal.sym(Maybe<&2, Words()>, Nt.State.exps(s, es, ls), Some{ws}, e) : P.In.words(_, +vs => P.Enter(p, f, vs, s, fs, g, i => P.Passes(p, i, vs, s, fs, g)))
  (b, (c, (False{}, h)))

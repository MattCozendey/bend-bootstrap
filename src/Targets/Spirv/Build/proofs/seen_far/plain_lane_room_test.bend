# lane_room_test.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../lane_room_test.bend as Me0
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_enter.bend as Ge
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def room.test(+own9: Gv9.Wide, +m: Me0.Words(), r: Gc.Regs, +g: Hp.Eng, +us: Me0.Words(), +a: Nat, +ws: Me0.Words(), +b: Bool, fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, h: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == b : Bool}) ->
  {Gv9.State.test(own9, Lm.St(m, r, g, us), Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, ws) == Some{b} : Maybe<&2, Bool>}:
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{1n+a}), Some{Nt.Wd.adr{Nat.add(1n+a, hp)}}, O.plus(hp, 1n+a, fits)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{lim}}, _) == Some{b} : Maybe<&2, Bool>}
      O.some(Bool, Nat.is_lt(lim, Nat.add(1n+a, hp)), b, h)

def ask.exps(+own9: Gv9.Wide, +o: Ow.Own, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +n: Nat, +a: Nat, +f: Nt.Fn, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}) ->
  {Gv9.State.exps(own9, Lm.St(m, r, g, Ow.us(o)), Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Me0.Words()>}:
  %Me0.state.eq(o, m, r, g) : {Gv9.State.exps(own9, _, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Me0.Words()>}
  %len : {Gv9.State.exps(own9, Ow.state(o, m, r, g), Sl.Exp.locs(_, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Me0.Words()>}
  Gv9.locs.run(own9, o, ws, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], [Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}], ws, m, r, g, Ge.gets.refl(ws), {==})

def pass.if(+own9: Gv9.Wide, n: Nat, b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: P.Stop, e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}, h: Gv9.Passes(own9, n, Sr.Pick(b, c, d), ls, s, fs, g)) ->
  Gv9.Passes(own9, n, Nt.Ins.if{o, x, y, c, d}, ls, s, fs, g):
  match n b:
    case 0n True{}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, s, o, x, y, ls), Some{True{}}, e) : P.In.if(_, u => Gv9.Passes(own9, 0n, c, ls, s, fs, g), u => Gv9.Passes(own9, 0n, d, ls, s, fs, g))
      h
    case 0n False{}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, s, o, x, y, ls), Some{False{}}, e) : P.In.if(_, u => Gv9.Passes(own9, 0n, c, ls, s, fs, g), u => Gv9.Passes(own9, 0n, d, ls, s, fs, g))
      h
    case 1n+(+p) True{}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, s, o, x, y, ls), Some{True{}}, e) : P.In.if(_, u => Gv9.Passes(own9, 1n+p, c, ls, s, fs, g), u => Gv9.Passes(own9, 1n+p, d, ls, s, fs, g))
      h
    case 1n+(+p) False{}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, s, o, x, y, ls), Some{False{}}, e) : P.In.if(_, u => Gv9.Passes(own9, 1n+p, c, ls, s, fs, g), u => Gv9.Passes(own9, 1n+p, d, ls, s, fs, g))
      h

def pass.jump(+own9: Gv9.Wide, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: P.Stop, +ws: Me0.Words(), +b: Nt.Ins, e: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, Me0.Words()>}, +c: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>},
  h: Gv9.Passes(own9, p, b, ws, s, fs, g), no: {Ck.Is.bulk(f) == False{} : Bool}) -> Gv9.Passes(own9, 1n+p, Nt.Ins.jump{f, es}, ls, s, fs, g):
  %Equal.sym(Maybe<&2, Me0.Words()>, Gv9.State.exps(own9, s, es, ls), Some{ws}, e) : P.In.words(_, +vs => Pc.Enter(Gv9.rule(own9), p, f, vs, s, fs, g, i => Gv9.Passes(own9, p, i, vs, s, fs, g)))
  (b, ((%Equal.sym(Bool, Ck.Is.bulk(f), False{}, no) : {Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}; c), (False{}, h)))

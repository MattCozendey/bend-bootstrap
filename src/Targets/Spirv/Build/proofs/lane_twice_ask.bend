# The start of a function that asks for memory goes the way of lane_twice.bend
# ============================================================================
#
# LEMMAs: once, twice.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lx
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Select/impl.bend as Sl
import ./lane_twice.bend as Tw

# the code at the start of a function, as Head.ins of ../../../../Compiler/Select/proofs/valid_fun.bend
def Es(+n0: Nat, +a: Nat, +f: Nt.Fn) -> List<&2, Nt.Exp>:
  Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])

def Hd(+a: Nat, +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Es(n0, a, f)}, c0}

def same(+ws: Tw.Words(), +n0: Nat, +len: {Nv.Wds.length(ws) == n0 : Nat}) -> {Nt.Fn.rt{Sl.Rt.collect(n0)} == Tw.Collector(ws) : Nt.Fn}:
  Equal.cong(Nat, Nt.Fn, k => Nt.Fn.rt{Sl.Rt.collect(k)}, n0, List.length(&2, Nt.Wd, ws), Equal.sym(Nat, Nv.Wds.length(ws), n0, len))

def long(+ws: Tw.Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +len: {Nv.Wds.length(ws) == n0 : Nat}) -> {List.length(&2, Nt.Wd, Lq.Ls(ws, 1n+a, f, Nil{})) == 2n+List.length(&2, Nt.Wd, ws) : Nat}:
  Equal.trans(Nat, List.length(&2, Nt.Wd, Lq.Ls(ws, 1n+a, f, Nil{})), 2n+n0, 2n+List.length(&2, Nt.Wd, ws), Lx.len.two(ws, n0, Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}, len), Equal.cong(Nat, Nat, k => 2n+k, n0, List.length(&2, Nt.Wd, ws), Equal.sym(Nat, Nv.Wds.length(ws), n0, len)))

# LEMMA
def once(+p: Nat, +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Tw.Words(), +s: Nt.State, +fs: Tw.Funs(), +len: {Nv.Wds.length(ws) == n0 : Nat}, +few: Gc.Le(n0, Nu.n40()), t: {Nt.State.test(s, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, ws) == Some{True{}} : Maybe<&2, Bool>},
  e: {Nt.State.exps(s, Es(n0, a, f), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Tw.Words()>}, +g: {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}), List.length(&2, Nt.Wd, Lq.Ls(ws, 1n+a, f, Nil{}))) == Some{Lq.Code.all(n0)} : Maybe<&2, Nt.Ins>}) ->
  Tw.Once(fs, 1n+p, Hd(a, f, n0, c0), ws, s, p, Nt.Fn.rt{Sl.Rt.collect(n0)}, Lq.Ls(ws, 1n+a, f, Nil{}), s):
  (({==}, same(ws, n0, len)), ((long(ws, n0, a, f, len), (%Equal.sym(Nat, Nv.Wds.length(ws), n0, len) : Gc.Le(_, Nu.n40()); few)), Tw.asks(p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Fn.rt{Sl.Rt.collect(n0)}, Es(n0, a, f), c0, ws, s, fs, Lq.Ls(ws, 1n+a, f, Nil{}), Lq.Code.all(n0), t, e, g)))

def asked(+n0: Nat, +a: Nat, +f: Nt.Fn, +ws: Tw.Words(), +fs: Tw.Funs(), +len: {Nv.Wds.length(ws) == n0 : Nat}, +g: {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}), List.length(&2, Nt.Wd, Lq.Ls(ws, 1n+a, f, Nil{}))) == Some{Lq.Code.all(n0)} : Maybe<&2, Nt.Ins>}) ->
  Hp.Ex(Nt.Wd, w => Tw.Asked(fs, Tw.Collector(ws), ws, w, Lq.Ls(ws, 1n+a, f, Nil{}), f)):
  (Nt.Wd.num{1n+a}, ({==}, ({==}, Inl{(%Equal.sym(Nat, Nv.Wds.length(ws), n0, len) : {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(_)}), List.length(&2, Nt.Wd, Lq.Ls(ws, 1n+a, f, Nil{}))) == Some{Rl.Collect.code(_)} : Maybe<&2, Nt.Ins>}; g)})))

# LEMMA
def twice(+p: Nat, +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Tw.Words(), +s: Nt.State, +fs: Tw.Funs(), +len: {Nv.Wds.length(ws) == n0 : Nat}, +few: Gc.Le(n0, Nu.n40()), t: {Nt.State.test(s, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, ws) == Some{True{}} : Maybe<&2, Bool>},
  e: {Nt.State.exps(s, Es(n0, a, f), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Tw.Words()>}, +g: {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}), List.length(&2, Nt.Wd, Lq.Ls(ws, 1n+a, f, Nil{}))) == Some{Lq.Code.all(n0)} : Maybe<&2, Nt.Ins>},
  +ws2: Tw.Words(), +s2: Nt.State, +b: Nt.Ins, eq: {Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), s, fs) == Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, s2) : Nt.Res}, e2: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws2)) == Some{b} : Maybe<&2, Nt.Ins>}) ->
  Tw.Twice(fs, 2n+p, f, Hd(a, f, n0, c0), ws, s, p, f, ws2, s2):
  +e0 = {same(ws, n0, len) : {Nt.Fn.rt{Sl.Rt.collect(n0)} == Tw.Collector(ws) : Nt.Fn}}
  (Lq.Ls(ws, 1n+a, f, Nil{}), (Lq.Code.all(n0), (({==}, ({==}, asked(n0, a, f, ws, fs, len, g))), ((%e0 : Tw.Once(fs, 2n+p, Hd(a, f, n0, c0), ws, s, 1n+p, _, Lq.Ls(ws, 1n+a, f, Nil{}), s); once(1n+p, n0, a, f, c0, ws, s, fs, len, few, t, e, g)), ((%e0 : {Nt.Fun.code(Nt.Fun.find(fs, _), List.length(&2, Nt.Wd, Lq.Ls(ws, 1n+a, f, Nil{}))) == Some{Lq.Code.all(n0)} : Maybe<&2, Nt.Ins>}; g),
    Tw.back(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), s, fs, p, f, ws2, s2, b, eq, e2))))))

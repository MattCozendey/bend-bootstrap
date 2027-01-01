# The functions of the runtime that a call of a helper runs
# =========================================================
#
# FACT eval, apply, call: Rt.eval, Rt.apply and Rt.call are in the helper as Select's proofs know them (Funs.has of work_enter.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../slots.bend as Sl2
import ./collect_work.bend as Cw
import ./state.bend as Sa
import ./work_enter.bend as We
import ./work_room.bend as Wr

def Funs() -> Data:
  List<&2, Nt.Fun>

def eval.of(+b: Nat, +y: Rt.Layout, +gs: Funs(), +li: Gc.Funs.in(Cw.Funs(b, y), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Sl.Rt.eval()}) == Some{Sl.Fun.of(Nat.add(3n, Fl.Split.room()), Nt.Fn.rt{Sl.Rt.eval()}, 2n, Dp.Eval.code())} : Maybe<&2, Nt.Fun>}:
  +d = Sl.Fun.of(Nat.add(3n, Fl.Split.room()), Nt.Fn.rt{Sl.Rt.eval()}, 2n, Dp.Eval.code())
  Cw.find(b, y, gs, li, Sl.Rt.eval(), d, d, {==}, {==})

def apply.of(t: Bool, +b: Nat, +y: Rt.Layout, +gs: Funs(), +li: Gc.Funs.in(Cw.Funs(b, y), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Sl.Rt.apply(t)}) == Some{Sl.Fun.of(3n, Nt.Fn.rt{Sl.Rt.apply(t)}, 3n, Dp.Apply.code(t))} : Maybe<&2, Nt.Fun>}:
  match t:
    case True{}:
      +d = Sl.Fun.of(3n, Nt.Fn.rt{Sl.Rt.apply(True{})}, 3n, Dp.Apply.code(True{}))
      Cw.find(b, y, gs, li, Sl.Rt.apply(True{}), d, d, {==}, {==})
    case False{}:
      +d = Sl.Fun.of(3n, Nt.Fn.rt{Sl.Rt.apply(False{})}, 3n, Dp.Apply.code(False{}))
      Cw.find(b, y, gs, li, Sl.Rt.apply(False{}), d, d, {==}, {==})

def call.of(t: Bool, +b: Nat, +y: Rt.Layout, +gs: Funs(), +li: Gc.Funs.in(Cw.Funs(b, y), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.call(t)}) == Some{Sl.Fun.of(3n, Nt.Fn.rt{Rt.Rt.call(t)}, 4n, Dp.Call.code(t))} : Maybe<&2, Nt.Fun>}:
  match t:
    case True{}:
      +d = Sl.Fun.of(3n, Nt.Fn.rt{Rt.Rt.call(True{})}, 4n, Dp.Call.code(True{}))
      Cw.find(b, y, gs, li, Rt.Rt.call(True{}), d, d, {==}, {==})
    case False{}:
      +d = Sl.Fun.of(3n, Nt.Fn.rt{Rt.Rt.call(False{})}, 4n, Dp.Call.code(False{}))
      Cw.find(b, y, gs, li, Rt.Rt.call(False{}), d, d, {==}, {==})

# FACT
def eval(+y: Rt.Layout, r: Sa.Role, h: Wr.Role.asks(y, r), +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> We.Funs.has(r, Ss.Call.eval{v, fs}, Nat.add(3n, Fl.Split.room()), Dp.Eval.code()):
  match r h:
    case Sa.Role{Ss.Fix{_, _, _, _, _}, +gs, +b, _, _, _} Tuple{_, Tuple{_, Tuple{+li, _}}}:
      eval.of(b, y, gs, li)

# FACT
def apply(+y: Rt.Layout, r: Sa.Role, h: Wr.Role.asks(y, r), +t: Bool, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>) -> We.Funs.has(r, Ss.Call.apply{t, v, u, fs}, 3n, Dp.Apply.code(t)):
  match r h:
    case Sa.Role{Ss.Fix{_, _, _, _, _}, +gs, +b, _, _, _} Tuple{_, Tuple{_, Tuple{+li, _}}}:
      apply.of(t, b, y, gs, li)

# FACT
def call(+y: Rt.Layout, r: Sa.Role, h: Wr.Role.asks(y, r), +t: Bool, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>) -> We.Funs.has(r, Ss.Call.call{t, lb, v, u, fs}, 3n, Dp.Call.code(t)):
  match r h:
    case Sa.Role{Ss.Fix{_, _, _, _, _}, +gs, +b, _, _, _} Tuple{_, Tuple{_, Tuple{+li, _}}}:
      call.of(t, b, y, gs, li)

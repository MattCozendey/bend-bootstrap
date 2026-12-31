# The functions that begin a turn
# ===============================
#
# Rt.run, Rt.input and Rt.turn have low addresses only, so a lane has them as they are (Compiler/Runtime/proofs/lane_low.bend). FACT one: a program with the runtime for one lane has them. FACT lane: a program with that
# of a lane has them.

import Base
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/lanes.bend as Rl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_does.bend as D
import ../../../Runtime/proofs/gc_funs.bend as Fu
import ../../../Runtime/proofs/lane_low.bend as Lo
import ../../../Runtime/proofs/lane_whole.bend as W
import ../turn_spec.bend as Ts
import ../turn_begin.bend as Tb
import ../turn_input.bend as Ti

def Funs() -> Data:
  List<&2, Nt.Fun>

def Is(+fs: Funs(), +u: Nat, +n: Nat, +c: Nt.Ins) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, c}} : Maybe<&2, Nt.Fun>}

def Has(+fs: Funs()) -> Data:
  Gc.And(Is(fs, Rt.Rt.run(), 2n, Tb.Run.code()), Gc.And(Is(fs, Rt.Rt.input(), 3n, Ti.Input.code()), Is(fs, Rt.Rt.turn(), 1n, Ts.Turn.code())))

def run(-fs: Funs(), h: Has(fs)) -> Is(fs, Rt.Rt.run(), 2n, Tb.Run.code()):
  (a, _) = h
  a

def input(-fs: Funs(), h: Has(fs)) -> Is(fs, Rt.Rt.input(), 3n, Ti.Input.code()):
  (_, (a, _)) = h
  a

def turn(-fs: Funs(), h: Has(fs)) -> Is(fs, Rt.Rt.turn(), 1n, Ts.Turn.code()):
  (_, (_, a)) = h
  a

def one(+y: Rt.Layout, +fs: Funs(), +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs)) -> Has(fs):
  (Tb.run.found(y, fs, linked), (Ti.input.found(y, fs, linked), Ti.turn.found(y, fs, linked)))

def low(+u: Nat, +n: Nat, +c: Nt.Ins, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: Funs(), +ok: {Lo.Ins.is_low(c, 9n) == True{} : Bool}, h: Is(fs, u, n, Rl.Ins.at(c, y))) -> Is(fs, u, n, c):
  %Lo.ins.at(c, y, 9n, ok, Lo.fine.high(y, fine)) : Is(fs, u, n, _)
  h

def lane(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: Funs(), +linked: Gc.Funs.in(W.Funs(y), fs)) -> Has(fs):
  (low(Rt.Rt.run(), 2n, Tb.Run.code(), y, fine, fs, {==}, Fu.find(W.Funs(y), Rt.Rt.run(), Rl.Fun.of(Rt.Fun.run(), y), fs, linked, {==})),
    (low(Rt.Rt.input(), 3n, Ti.Input.code(), y, fine, fs, {==}, Fu.find(W.Funs(y), Rt.Rt.input(), Rl.Fun.of(Rt.Fun.input(), y), fs, linked, {==})),
      low(Rt.Rt.turn(), 1n, Ts.Turn.code(), y, fine, fs, {==}, Fu.find(W.Funs(y), Rt.Rt.turn(), Rl.Fun.of(Rt.Fun.turn(), y), fs, linked, {==}))))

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
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_keep.bend as Kp
import ../../../Runtime/proofs/gc_write.bend as Wr
import ./deep.bend as Dp
import ./frame.bend as Fm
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

# What stays
# ----------

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# the places where the lane never writes have the words that they had at the start. The bottom frame is none of them here, as Rt.run writes it
def Rest(o: Ow.Own, +m: Words()) -> Data:
  match o:
    case Ow.Own.all{}:
      Unit
    case Ow.Own.lane{_, +ks, _, _, +m0, _, +ts, _, _, _}:
      Gc.And(Hp.Spots.same(ks, m0, m), Hp.Spots.same(ts, m0, m))

# and the word of the flat arrays is fl
def Since(+o: Ow.Own, +m: Words(), +fl: Nt.Wd) -> Data:
  Gc.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Rest(o, m))

def rest.next(o: Ow.Own, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), k: Ow.Keeps(o, m, new, old, n, new2, old2), h: Rest(o, m)) -> Rest(o, n):
  match o k h:
    case Ow.Own.all{} _ _:
      Unit{}
    case Ow.Own.lane{_, +ks, _, _, +m0, _, +ts, _, _, _} Tuple{Tuple{_, Tuple{Tuple{s, _}, _}}, Tuple{s2, _}} Tuple{t, t2}:
      (Kp.same.trans(ks, m0, m, n, t, s), Kp.same.trans(ts, m0, m, n, t2, s2))

def since.next(+o: Ow.Own, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), k: Ow.Keeps(o, m, new, old, n, new2, old2), +fl: Nt.Wd, e: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, h: Since(o, m, fl)) -> Since(o, n, fl):
  (f, r) = h
  (Equal.trans(Nt.Wd, Nt.Mem.get(n, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, e, f), rest.next(o, m, new, old, n, new2, old2, k, r))

def rest.bottom(o: Ow.Own, d: Dp.Is.deep(o), +m: Words(), h: Rest(o, m)) -> Rest(o, Tb.Bottom.put(m)):
  match o d h:
    case Ow.Own.all{} _ _:
      Unit{}
    case Ow.Own.lane{_, +ks, _, _, +m0, _, +ts, _, _, _} Tuple{_, Tuple{a, Tuple{b, _}}} Tuple{t, t2}:
      +n = Tb.Bottom.put(m)
      (Kp.same.trans(ks, m0, m, n, t, Wr.same.put(ks, m, Tb.Bottom.words(), Rt.Bottom.frame(), Fm.past.apart(ks, a))), Kp.same.trans(ts, m0, m, n, t2, Wr.same.put(ts, m, Tb.Bottom.words(), Rt.Bottom.frame(), Fm.past.apart(ts, b))))

def since.bottom(d: Dp.Deep(), +m: Words(), +fl: Nt.Wd, e: {Nt.Mem.get(Tb.Bottom.put(m), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, h: Since(Dp.own(d), m, fl)) -> Since(Dp.own(d), Tb.Bottom.put(m), fl):
  match d h:
    case Tuple{+o, a} Tuple{f, r}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(Tb.Bottom.put(m), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, e, f), rest.bottom(o, a, m, r))

def since.flat(-o: Ow.Own, -m: Words(), -fl: Nt.Wd, h: Since(o, m, fl)) -> {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}:
  (f, _) = h
  f

# at the start, when the lane is in the memory m0 already
def since.flats(o: Ow.Own, +m: Words(), +max: Nat, h: Ow.Flats(o, m, max)) -> Since(o, m, Nt.Mem.get(m, Nt.Flat.at())):
  match o h:
    case Ow.Own.all{} _:
      ({==}, Unit{})
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _} Tuple{_, Tuple{Tuple{a, _}, Tuple{b, _}}}:
      ({==}, (a, b))

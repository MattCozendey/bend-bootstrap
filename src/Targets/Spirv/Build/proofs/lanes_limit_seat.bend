# The first lane, with a limit: the seat of one call
# ===================================================
#
# The state of the lanes says no limit: the lane runs with the most pages that there are. Here the same memory and the same registers are a state of a run that counts its memory, when the registers keep the limit.
# So the law of one call for all answers of the engine (./told/told_alone_law.bend) speaks of the lane.
#
#   LEMMA side      the state of the lane is one with the limit
#   LEMMA asks      a call of the run asks for no more than the limit
#   LEMMA round     what the call does, for all answers of the engine

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ./alone_enter.bend as En
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_low.bend as Lw
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ./lane_named.bend as Nm
import ./lanes_block.bend as Bl
import ./alone_here.bend as He
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ./lane_funs.bend as Lf
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ./lane_far.bend as Fa
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ./lanes_bound.bend as Bo
import ./lanes_limit_real.bend as Rl2
import ./lanes_small.bend as Sm
import ./alone_law.bend as Al
import ./alone_tight.bend as Ai
import ./lane_law.bend as Ln
import ./told/told_alone_here.bend as Th
import ./told/told_alone_law.bend as Tl

def Ws() -> Data:
  List<&2, Nt.Wd>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# the places are those of one lane alone
def place(+y: Rt.Layout, +q: R.Places, +lq: Gc.Lim, +us: Ws(), +w: Nat, +most: Nat, +ks: Al.Spots(), al: Lm.Alone(lq, y, q), h: Lc.Place(y, q, Gc.Lim.none{}, ks, us, w, most)) -> Lc.Place(y, q, lq, ks, us, w, most):
  (a, (_, b)) = h
  (a, (al, b))

def alone(lq: Gc.Lim, +y: Rt.Layout, +q: R.Places, e: {q == R.Places.of(y) : R.Places}) -> Lm.Alone(lq, y, q):
  match lq:
    case Gc.Lim.none{}:
      Unit{}
    case Gc.Lim.most{_, _}:
      e

def limits(lq: Gc.Lim, +y: Rt.Layout, +m: Ws(), +r: Gc.Regs, g: Hp.Eng, b: Gc.Lim.bounds(y, lq, r)) -> Th.Limits(lq, y, m, r, g):
  match lq g b:
    case Gc.Lim.none{} Hp.Eng{_, _, _} _:
      (Unit{}, Unit{})
    case Gc.Lim.most{+l, +m0} Hp.Eng{_, _, _} b:
      (({==}, K.le.refl(Gc.Need.words(y, l, m0))), b)

def side.of(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Ws(), +ks: Al.Spots(), +w: Nat, +x: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Al.Spots(), +old: Al.Spots(), +zs: Gc.Tree, al: {q == R.Places.of(y) : R.Places}, b: Gc.Lim.bounds(y, lq, r),
  s: He.Side(Gc.Lim.none{}, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) -> Th.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs):
  (pl, (seen, (fit, (end, (fo, (em, (fl, (room, _)))))))) = s
  (place(y, q, lq, us, w, Lg.Most(g), ks, alone(lq, y, q, al), pl), (seen, (fit, (end, (fo, (em, (fl, (room, limits(lq, y, m, r, g, b)))))))))

# LEMMA
def side(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Ws(), +ks: Al.Spots(), +w: Nat, +x: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Al.Spots(), +old: Al.Spots(), +st: Bls(), +ps: Pts(), +al: {q == R.Places.of(y) : R.Places}, +b: Gc.Lim.bounds(y, lq, r),
  +t: Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, None{}}, Ss.Here{m, r, g, new, old}, Gc.Tree.nil{})) -> Th.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, Gc.Tree.nil{}):
  side.of(lq, y, max, q, us, ks, w, x, m, r, g, new, old, Gc.Tree.nil{}, al, b, Ai.side(Gc.Lim.none{}, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, Gc.Tree.nil{}, st, ps, t, Unit{}, {==}))

def high(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), lanes: Al.Wides(y, st)) -> Lw.High(y, 8n):
  Ln.high.of(y, max, st, ps, fine, ({==}, lanes))

# what the run of the call ends with
def Ran(+y: Rt.Layout, +q: R.Places, +us: Ws(), +ks: Al.Spots(), +w: Nat, +x: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Al.Spots(), +old: Al.Spots(), +st: Bls(), +ps: Pts(), +n: Nat, +o: Ss.Go, +ws: Ws(), +max: Nat) -> Nt.Res:
  Ss.Go.run(n, o, ws, Bl.Lane.state(Bl.Where{q, us, ks, w, x, None{}}, Ss.Here{m, r, g, new, old}), Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}))

# LEMMA
def round(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Ws(), +ks: Al.Spots(), +w: Nat, +x: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Al.Spots(), +old: Al.Spots(), +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Ws(), +hx: Gc.Le(x, 24n),
  +al: {q == R.Places.of(y) : R.Places}, +b: Gc.Lim.bounds(y, lq, r), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Al.Wides(y, st),
  +t: Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, None{}}, Ss.Here{m, r, g, new, old}, Gc.Tree.nil{}), +all: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws),
  +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +goes: Ss.T(Rd.Call.goes(c)), +good: Ss.T(Ss.Call.is_good(c)), +asked: Al.Called(lq, x, Gc.Tree.nil{}, st, ps, c)) ->
  Tl.Law(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, Gc.Tree.nil{}, st, ps, c, n, o, ws, Ran(y, q, us, ks, w, x, m, r, g, new, old, st, ps, n, o, ws, max)):
  Tl.kind.law(c, lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, Gc.Tree.nil{}, st, ps, n, o, ws, fine, lanes, side(lq, y, max, q, us, ks, w, x, m, r, g, new, old, st, ps, al, b, t),
    (hx, (Unit{}, ({==}, (Unit{}, Unit{})))), high(y, max, st, ps, fine, lanes), Ran(y, q, us, ks, w, x, m, r, g, new, old, st, ps, n, o, ws, max), {==}, all, names, suits, goes, good, asked)

def up(a: Nat, +x: Nat, +y: Nat, h: Gc.Le(x, y)) -> Gc.Le(x, Nat.add(a, y)):
  match a:
    case 0n:
      h
    case 1n+(+b):
      K.le.succ(x, Nat.add(b, y), up(b, x, y, h))

# LEMMA: a call of the run asks for no more than the limit
def asks(+st: Bls(), +ps: Pts(), +s: Fl.Step, +l: Nat, +m0: Nat, +x: Nat, +c: Ss.Call, room: Gc.Le(Fs.Blocks.room(Lf.Blocks(st, ps)), m0), v: Bo.Lives(Lf.Blocks(st, ps), s, l), sm: Sm.Small(Lf.Blocks(st, ps), s, c)) -> Al.Called(Rm.Bounds(l, m0), x, Gc.Tree.nil{}, st, ps, c):
  +ld = {Rl2.load(Lf.Blocks(st, ps), s, l, c, v, sm) : Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), l))}
  +rm = {Mx.max.le(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(Lf.Blocks(st, ps)), Nat.add(Nu.n35(), m0), K.le.trans(Nat.add(3n, Fl.Split.room()), Nu.n35(), Nat.add(Nu.n35(), m0), {==}, K.le.add(Nu.n35(), m0)), up(Nu.n35(), Fs.Blocks.room(Lf.Blocks(st, ps)), m0, room)) : Gc.Le(Rg.Room(Lf.Blocks(st, ps)), Nat.add(Nu.n35(), m0))}
  ((K.le.trans(Rd.Call.words(c), Rg.Load(c), Nat.add(Nu.n36(), l), K.le.add(Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), Nu.n17())), ld),
    K.le.trans(Ss.Call.room(Lf.Blocks(st, ps), c), Rg.Room(Lf.Blocks(st, ps)), Nat.add(Nu.n35(), m0), Rg.call.room(c, Lf.Blocks(st, ps)), rm)), {==})

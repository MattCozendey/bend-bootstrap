# The run of a lane has the right words
# =====================================
#
# Follows.law of ./lanes_hops_more.bend asks that the run of Native passes Asked of ../../Link/proofs/asked.bend. Asked.law says it of the run of a lane, from a call to the next one or to its end: the run that Kept.next.law of ./lanes_kept_next.bend speaks of, with the same premises.
#
# Without a proof yet. It is a law of Native alone: no machine is in it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../Machine/proofs/host/more.bend as Mo
import ../../Link/proofs/asked.bend as Ad
import ./lane_named.bend as Nm
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu

def Helper(l: Nat) -> Bool:
  match l:
    case 0n:
      False{}
    case 1n+_:
      True{}

# the word that counts the watched frames, for the first lane
def Count(l: Nat, +s: S.Space) -> Maybe<&2, Nat>:
  match l:
    case 0n:
      Some{Nat.sub(S.Space.watch(s, 0n), 1n)}
    case 1n+_:
      None{}

# what is asked of the turns of the lane l. ss: where the functions of the program start
def Lane.asks(+l: Nat, +s: S.Space, +q: Ck.Rule, +ss: Mo.Vs()) -> Mo.Asks:
  Mo.Asks{q, Helper(l), Count(l, s), ss, True{}}

def Is.low(w: Maybe<&2, Nt.Wd>) -> Bool:
  match w:
    case Some{x}:
      Ad.Low(x)
    case None{}:
      False{}

def Alike(w: Maybe<&2, Nt.Wd>, v: Maybe<&2, Nt.Wd>) -> Bool:
  match v:
    case Some{x}:
      Ad.Same(w, x)
    case None{}:
      False{}

# The registers of a helper when it begins. A collection saves the registers 2 and 3 and gives them back, so their high halves are 0 from the start. Out of a stop there are no gaps, and a collection of all the old space leaves it where it starts
def Regs.start(l: Nat, +s: Nt.State) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Gc.And(Gc.And({Is.low(Ad.Reg(s, Nt.Reg.from())) == True{} : Bool}, {Is.low(Ad.Reg(s, Nt.Reg.to())) == True{} : Bool}), Gc.And({Ad.Same(Ad.Reg(s, Rl.Reg.gaps()), Nt.Wd.num{0n}) == True{} : Bool}, {Alike(Ad.Reg(s, Rl.Reg.old()), Ad.Reg(s, Rl.Reg.slide())) == True{} : Bool}))

# the run of o with the words ws passes Asked as far as j says
def Run(+ak: Mo.Asks, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Maybe<&2, Nat>) -> Type:
  @+f: Nt.Fn -> @+b: Nt.Ins -> {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>} -> {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>} -> Ad.Asked(ak, q, j, n, b, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))

# to the next call, d
def Next(+ak: Mo.Asks, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Type:
  @+j: Nat -> @+o2: Ss.Go -> @+us: Bl.Words() -> @+k: Ss.Here -> Kr.Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k) -> Tu.Near.call(x, p, h, n, o, ws, j, o2, us, k) -> Run(ak, q, x, p, h, n, o, ws, Some{j})

# The first lane to the end r
def End(l: Nat, +ak: Mo.Asks, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Type:
  @+r: Nt.Res -> {l == 0n : Nat} -> Kr.Ends.kept(q, x, p, h, n, o, ws, r) -> Tu.Near.end(x, p, h, n, o, ws, r) -> Run(ak, q, x, p, h, n, o, ws, None{})

# Each lane to Rt.output. This function stores in the word 0, so a helper is asked only up to there
def Output(+ak: Mo.Asks, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Type:
  @+r: Nt.Res -> @+f: Nt.Fn -> @+b: Nt.Ins -> @+i: Nat -> @+us: Bl.Words() -> @+t: Nt.State -> Tu.Near.end(x, p, h, n, o, ws, r) -> {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>} -> {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>} ->
    Pc.Passes(q, n, b, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), Ps.Stop{i, Nt.Fn.rt{Sl.Rt.output()}, us, t}) -> Run(ak, q, x, p, h, n, o, ws, Some{i})

# LAW, open: the real run of a lane passes Asked
def Asked.law() -> Type:
  @+l: Nat -> @+y: Rt.Layout -> @+cs: S.Cells -> @+s: S.Space -> @+ss: Mo.Vs() -> @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> Bl.Where.is(l, y, cs, s, p) -> Regs.start(l, Bl.Lane.state(p, h)) -> Ss.T(Rd.Call.goes(c)) -> {Ss.Call.is_good(c) == True{} : Bool} -> Bl.Lane.tight(x, p, h, zs) -> Bl.Lane.all(p, h, Ss.Call.trees(c), ws) ->
    {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>} -> {Ss.Go.suits(o, c) == True{} : Bool} ->
    Next(Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws) & (End(l, Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws) & Output(Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws))

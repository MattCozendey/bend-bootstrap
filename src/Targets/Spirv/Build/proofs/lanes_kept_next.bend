# The next call of a lane, and the run to it keeps the rule
# =========================================================
#
# PROVEN in lanes_kept_next_law.bend. Block.law of lanes_block.bend and kept of lanes_kept_rule.bend as one law: the next call d, the steps j that are left and the memory k are the same ones in Next.call and in Goes.kept, and an end has Next.end and Ends.kept for the same result. So it is what
# Nexts.near and Quits.near of lanes_turns.bend ask. With b steps or more the run comes to the next call or to an end, so the case of too few steps is not here

import Base
import ./wrong_near.bend as Wn
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./lane_named.bend as Nm
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./path_ways.bend as Pw
import ./lanes_turns.bend as Tu

# as Bl.Is.next, and the run to d keeps the rule and comes to no call before d (Tu.Near.call)
def Is.next(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Ss.Go, o2 => Hp.Ex(Bl.Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, i => Gc.And(Gc.And(Bl.Kept(p, c, zs, i), Gc.And(Gc.And(Bl.Cells.same(p, h, i, c, ws, d, us, k), Bl.Cells.new(p, i, c, d, us, k)), Bl.Next.call(x, p, h, n, o, ws, c, d, j, o2, us, k))),
    Gc.And(Bl.Calls.at(x, p, h, zs, d, j, o2, us, k, i, n, o, ws), Gc.And(Kr.Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k), Tu.Near.call(x, p, h, n, o, ws, j, o2, us, k))))))))

# as Bl.Ends.last, and the run to the end keeps the rule and comes to no call before
def Ends.last(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And(Bl.Next.end(x, p, h, n, o, ws, r), Gc.And(Kr.Ends.kept(q, x, p, h, n, o, ws, r), Tu.Near.end(x, p, h, n, o, ws, r))), Hp.Ex(Nt.Fn, f => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == None{} : Maybe<&2, Nt.Ins>})))

def Ends.call(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And(Pw.Path(Pw.Call.away(c), i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Gc.And(Th.Ends.in(s, d), Be.Keeps(Ss.Fix.bs(x), c)), Gc.And(Rd.Fuel(n, 3n, j), Is.next(q, x, p, h, zs, c, d, j, n, o, ws)))))))))

def Ends.pass(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
    Gc.And(Rd.Fuel(n, 3n, j), Is.next(q, x, p, h, zs, c, d, j, n, o, ws)))))))

# z: the run
def Goal(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +z: Nt.Res) -> Data:
  Gc.Alt(Wn.Block(x, c), Gc.Alt(Gc.And(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), z), Ends.last(q, x, p, h, n, o, ws, z)),
    Gc.Alt(Gc.And(Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), z), Ends.last(q, x, p, h, n, o, ws, z)), Gc.Alt(Ends.call(q, x, p, h, zs, c, n, o, ws), Ends.pass(q, x, p, h, zs, c, n, o, ws)))))

# THE LAW
def Kept.next.law() -> Type:
  @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+b: Nat -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> Ss.T(Rd.Call.goes(c)) ->
    {Ss.Call.is_good(c) == True{} : Bool} -> Bl.Lane.tight(x, p, h, zs) -> Bl.Lane.all(p, h, Ss.Call.trees(c), ws) -> {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>} -> {Ss.Go.suits(o, c) == True{} : Bool} ->
    {b == Nat.add(3n, Gc.Steps(Ss.Fix.max(x))) : Nat} -> Gc.Le(b, n) -> Goal(Kr.Rule(n9, x, p), x, p, h, zs, c, ws, o, n, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)))

# lanes_block.bend, for runs that keep the rule Wd of ../kept_here.bend. Made by handover/inside/kept_law.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../lanes_block.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th

def Goes.on(+own9: Gv9.Wide, +x: Ss.Fix, +p: Me0.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +j: Nat, +o2: Ss.Go, +us: Me0.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Hp.Ex(Nt.Fn, g => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And({Nt.Fun.code(Nt.Fun.find(Me0.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>},
    Gc.And({Ss.Go.fn(o2) == Some{g} : Maybe<&2, Nt.Fn>}, Gv9.Passes(own9, n, c, ws, Me0.Lane.state(p, h), Me0.Lane.fs(x), Ps.Stop{j, g, us, Me0.Lane.state(p, k)})))))))

def Calls.at(+own9: Gv9.Wide, +x: Ss.Fix, +p: Me0.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +k: Ss.Here, +i: Nat, +n0: Nat, +o0: Ss.Go, +ws0: Me0.Words()) -> Data:
  Gc.And(Goes.on(own9, x, p, h, n0, o0, ws0, n, o, ws, k),
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o, c) == True{} : Bool}), Gc.And(Me0.Lane.tight(x, p, k, Lc.take(i, zs)), Gc.And(Me0.Lane.all(p, k, Ss.Call.trees(c), ws),
      Gc.And(Me0.Lane.stays(p, h, k), {Ss.Call.is_good(c) == True{} : Bool})))))

def Is.next(+own9: Gv9.Wide, +x: Ss.Fix, +p: Me0.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: Me0.Words()) -> Data:
  Hp.Ex(Ss.Go, o2 => Hp.Ex(Me0.Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, i => Gc.And(Gc.And(Me0.Kept(p, c, zs, i), Me0.Cells.same(p, h, i, c, ws, d, us, k)), Calls.at(own9, x, p, h, zs, d, j, o2, us, k, i, n, o, ws))))))

# how many steps the next call leaves: one hop, or that and the two of the collector. As Far of ../lane_law.bend
def Far(+n: Nat, +j: Nat) -> Data:
  Gc.Alt({n == 1n+j : Nat}, {n == 3n+j : Nat})

def Ends.call(+own9: Gv9.Wide, +x: Ss.Fix, +p: Me0.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Gc.And(Th.Ends.in(s, d), Be.Keeps(Ss.Fix.bs(x), c)), Gc.And(Gc.And(Rd.Fuel(n, 3n, j), Far(n, j)), Is.next(own9, x, p, h, zs, c, d, j, n, o, ws)))))))))

def Ends.pass(+own9: Gv9.Wide, +x: Ss.Fix, +p: Me0.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words()) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
    Gc.And(Gc.And(Rd.Fuel(n, 3n, j), Far(n, j)), Is.next(own9, x, p, h, zs, c, d, j, n, o, ws)))))))

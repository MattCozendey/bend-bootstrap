# selection: from one call to the next one
# ========================================
#
# Law block (sim_spec.bend) says it for a block. Here it is said for each call, also those
# that the runtime takes: Rt.eval, Rt.apply and Rt.call. Flow makes a step between two calls,
# or the first one goes over into the second (Round.pass), which happens twice at most (rank).

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_spec.bend as Ss
import ./sim_then.bend as Th

# the turn goes on with c
def Call.goes(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{_}:
      False{}
    case _:
      True{}

# a constructor is made a pair first
def Eval.rank(v: Fl.Val) -> Nat:
  match v:
    case Fl.Val.ctor{_, _}:
      2n
    case _:
      1n

# how many calls can follow with no step of Flow between them
def Call.rank(c: Ss.Call) -> Nat:
  match c:
    case Ss.Call.done{_}:
      0n
    case Ss.Call.block{_, _, _, _}:
      0n
    case Ss.Call.eval{v, _}:
      Eval.rank(v)
    case Ss.Call.apply{_, _, _, _}:
      2n
    case Ss.Call.call{_, _, _, _, _}:
      1n

# the words of the cells that the call c holds
def Call.words(c: Ss.Call) -> Nat:
  Gc.Tree.words(Ss.Call.trees(c))

# p steps are left of n, of which at most k are gone, and at least one
def Fuel(+n: Nat, +k: Nat, +p: Nat) -> Data:
  Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p)))

# Flow gets to a state s, whose next step is the call d. The words of the bottom frame are
# not among those of s. Ends.in says which call d is, without the blocks
def Round.next(+x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Ss.Path(i, Ss.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Ends.in(s, d), Gc.And(Gc.Le(Call.words(d), 2n+Fs.State.words(s)),
      Gc.And(Fuel(n, k, p), Ss.Is.call(x, d, p, r))))))))))

# Flow is where it was: c goes over into d. A constructor as a pair has some words more
def Round.pass(+x: Ss.Fix, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Call.rank(d), Call.rank(c)),
    Gc.And(Gc.Le(Call.words(d), Nat.add(17n, Call.words(c))), Gc.And(Fuel(n, k, p), Ss.Is.call(x, d, p, r))))))))

# how the call c ends that has n steps and gives r; the first four are those of Ends
def Round(+x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Gc.Alt(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Ss.Ends.more(b, n, r),
    Gc.Alt(Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Round.next(x, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r), Round.pass(x, k, n, c, r))))))

# LAW: each call but the last one runs until the next one, or stops, as Flow does
law round:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +c: Ss.Call
  for +goes: Ss.T(Call.goes(c))
  for +good: Ss.T(Ss.Call.is_good(c))
  for +h: Ss.Here
  for +live: Ss.Here.tight(x, h)
  for +ws: List<&2, Nt.Wd>
  for +holds: Ss.Here.all(h, Ss.Call.trees(c), ws)
  for +asks: Ss.Call.asks(x, c)
  for +o: Ss.Go
  for +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}
  for +suits: Ss.T(Ss.Go.suits(o, c))
  for +n: Nat
  Round(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, c, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)))

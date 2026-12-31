# The block of a frame that gets its value: a named def, not proven
# ==================================================================
#
# UNFINISHED: Frame.hop is stated and has no proof.
#
# The law block (Select/proofs/sim_spec.bend) says that the machine makes the next call where Flow makes it, and that Flow takes none of the frames that wait
# on its way. It does not say that Flow is in the same block all the time, and for Array.new it is not: lanes_far.bend. For the block of a frame it is: Select makes
# its function with Block.fun, one instruction after another. A lane that enters the frame of an offer needs this to know that it comes to the call beside,
# and that its next call is one under this call: S.Hop in the premises of Goes.on and Waits.fine (lanes_tasks.bend).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_tasks.bend as S

# Ss.Ends.call with Flow in one block
def Ends.call(+x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Fg.Goes(i, Ss.Fix.bs(x), t, u),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), u) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And({Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Ss.Is.call(x, d, p, r)))))))))

def Ends(+x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, t), Gc.Alt(Ss.Ends.stuck(x, t, r), Gc.Alt(Ss.Ends.more(b, n, r), Gc.Alt(Ss.Ends.memory(x, t, r), Ends.call(x, k, n, t, r)))))

# STATEMENT: the law block for the frame f on the frames fs, which gets the value v
def Frame.hop() -> Type:
  @+x: Ss.Fix -> @+fine: Ss.Fix.fine(x) -> @+f: Nt.Fn -> @+v: Fl.Val -> @+vs: Fl.Val -> @+fs: List<&2, Fl.Frame> -> @+good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{Fl.Frame{f, vs}, fs}))) -> @+h: Ss.Here -> @+live: Ss.Here.tight(x, h) ->
    @+ws: List<&2, Nt.Wd> -> @+holds: Ss.Here.all(h, Ss.Call.trees(Ss.Give.call(v, Con{Fl.Frame{f, vs}, fs})), ws) -> @+asks: Ss.Call.asks(x, Ss.Give.call(v, Con{Fl.Frame{f, vs}, fs})) ->
      @+o: Ss.Go -> @+names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>} -> @+suits: Ss.T(Ss.Go.suits(o, Ss.Give.call(v, Con{Fl.Frame{f, vs}, fs}))) -> @+n: Nat ->
        Ends(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, Ss.Call.step(Ss.Fix.bs(x), Ss.Give.call(v, Con{Fl.Frame{f, vs}, fs})), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)))

# what is asked of the next call is a hop of lanes_tasks.bend
def hop.of(+x: Ss.Fix, +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, g: Fg.Goes(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), u), e: {Fl.State.step(Ss.Fix.bs(x), u) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
  t: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}) -> S.Hop(Ss.Fix.bs(x), i, u, c, d):
  (g, (t, e))

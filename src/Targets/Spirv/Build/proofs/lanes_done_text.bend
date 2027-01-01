# A text for Done.law that says enough of the state
# =================================================
#
# UNFINISHED: a proposal, nothing uses it. Done.law of lanes_x2_laws.bend is false (lanes_done_false.bend). What is new here: xs is what the host still has in the session, so a free driver has the memory for the next input (Turn.at);
# the buffers are those of the whole run (L.Kept); the program is loaded, and the word 34 counts no more pages than there are (N.Loaded, as for each other call); and the question of the first lane is one that it asks (N.Question.now, which X1 gives).
# Still missing, in N.Status.now of lanes_now.bend: with no question of the walk open, the status is 0 or the first lane asks for itself; and the word At.asks is not 0 when the walk asks for pages.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ./lanes_boots.bend as Br
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

# As L.Legal, and the host still has the responses xs behind this turn
def Turn.at(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Data:
  Gc.And(X.Fixed.fine(z), Hp.Ex(Nat, t => Hp.Ex(Nat, n => Hp.Ex(X.Bs(), asked => Hp.Ex(F.Fn(), k => Hp.Ex(T.Bytes(), j =>
    Gc.And(F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), xs, asked, k, j), {s == X.Start(k, j) : Fl.Step})))))))

# the turn t is at its last call, in the buffers v
def Last(+z: X.Fixed, +t: N.Turn, +v: Fl.Val, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Works.now(t, N.Alone(Ss.Call.done{v}, None{}), bs), Gc.And(N.Loaded(t, bs), Gc.And(N.Question.now(bs, X.Fixed.two(z)), L.Kept(z, bs))))

def Done.goes(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers) -> Type:
  Turn.at(z, s, xs) -> N.Means(X.Turn.of(z, s, r, e, w), N.Alone(Ss.Call.done{v}, None{})) -> Last(z, X.Turn.of(z, s, r, e, w), v, Mm.Buffers.settle(bs)) ->
    Br.Boots(False{}, X.Done.steps(X.Fixed.size(z), s, v, xs), X.Fixed.driver(z), Br.Says.gives{Fs.Val.turn(v)}, X.Turn.of(z, Br.Start.next(Fs.Val.turn(v), xs, s), r, e, w), xs, bs)

# FACT: the old premise on the session follows
def legal(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), h: Turn.at(z, s, xs)) -> L.Legal(z, s):
  match h:
    case Tuple{+fine, Tuple{+t, Tuple{+n, Tuple{+asked, Tuple{+k, Tuple{+j, +at}}}}}}:
      Tuple{fine, Tuple{t, Tuple{n, Tuple{xs, Tuple{asked, Tuple{k, Tuple{j, at}}}}}}}

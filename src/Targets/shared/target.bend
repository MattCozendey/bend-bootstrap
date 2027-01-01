# target: the laws of README 2.5 for any machine
# ==============================================
#
# A target is a machine that runs programs in turns with a host. Driver: all that the machine
# decides and its spec leaves open. Size: the part of a driver that may change how many steps a
# run takes. The laws name nothing else of a machine, so one that is made of several others
# is a target too.

import Base
import ./outcome.bend as Oc
import ../../Session/impl.bend as Sn

def Bytes() -> Data:
  List<&2, Word(8n)>

# the end of a run that shows the trace tr
def Outcome.of(tr: Sn.Session.Trace) -> Oc.Outcome:
  match tr:
    case Sn.Session.Trace.halt{reqs, out}:
      Oc.Outcome.halt{reqs, out}
    case Sn.Session.Trace.yield{reqs}:
      Oc.Outcome.yield{reqs}

# Laws of one program
# -------------------
#
# run: the machine with the program w in it, for a fuel, an input, the responses and a driver.
# p: the bytes of the book of w

# what the program gives is what Eval gives
def NoWrongTrace(-Driver: Data, run: Nat -> Bytes() -> List<&2, Bytes()> -> Driver -> Oc.Outcome, p: Bytes()) -> Type:
  @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+d: Driver -> @+tr: Sn.Session.Trace ->
  {run(f, i, rs, d) == Outcome.of(tr) : Oc.Outcome} ->
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

# when Eval gives a trace, the program gives it or comes to a limit of the machine, in one fuel
# for all drivers of a size. is_limit: the ends that this machine may always answer. Each target
# says its own, so that one without a call stack does not get to run out of it
def NoOtherFailure(-Driver: Data, -Size: Data, size: Driver -> Size, is_limit: Oc.Outcome -> Bool, run: Nat -> Bytes() -> List<&2, Bytes()> -> Driver -> Oc.Outcome, p: Bytes()) -> Type:
  @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Size ->
  {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<Nat, f => @+d: Driver -> {size(d) == m : Size} ->
    Either<{run(f, i, rs, d) == Outcome.of(tr) : Oc.Outcome}, {is_limit(run(f, i, rs, d)) == True{} : Bool}>>

# on a driver that refuses nothing within its memory, and has enough of it, the program gives what
# Eval gives. is_enough: whether a size is enough for the book bytes, the input, the responses and
# the steps of the evaluation (README 4.2). It is one test, and not a number of bytes, so that a
# target made of several machines can ask for enough on each of them
def EnoughMemory(-Driver: Data, -Size: Data, size: Driver -> Size, is_open: Driver -> Bool,
  is_enough: Bytes() -> Bytes() -> List<&2, Bytes()> -> List<&2, Nat> -> Size -> Bool, run: Nat -> Bytes() -> List<&2, Bytes()> -> Driver -> Oc.Outcome, p: Bytes()) -> Type:
  @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Size ->
  {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  {is_enough(p, i, rs, ns, m) == True{} : Bool} ->
  Sigma<Nat, f => @+d: Driver -> {size(d) == m : Size} -> {is_open(d) == True{} : Bool} ->
    {run(f, i, rs, d) == Outcome.of(tr) : Oc.Outcome}>

# the program never comes to what the model of the machine does not cover
def InSubset(-Driver: Data, run: Nat -> Bytes() -> List<&2, Bytes()> -> Driver -> Oc.Outcome) -> Type:
  @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+d: Driver ->
  {run(f, i, rs, d) != Oc.Outcome.unsupported{} : Oc.Outcome}

# the four laws of a program w of the book bytes p. run: the machine, for a fuel, a program, an
# input, the responses and a driver
def Right(-Driver: Data, -Size: Data, size: Driver -> Size, is_open: Driver -> Bool, is_limit: Oc.Outcome -> Bool,
  is_enough: Bytes() -> Bytes() -> List<&2, Bytes()> -> List<&2, Nat> -> Size -> Bool, run: Nat -> Bytes() -> Bytes() -> List<&2, Bytes()> -> Driver -> Oc.Outcome,
  w: Bytes(), p: Bytes()) -> Type:
  NoWrongTrace(Driver, f => i => rs => d => run(f, w, i, rs, d), p) &
    NoOtherFailure(Driver, Size, size, is_limit, f => i => rs => d => run(f, w, i, rs, d), p) &
    EnoughMemory(Driver, Size, size, is_open, is_enough, f => i => rs => d => run(f, w, i, rs, d), p) &
    InSubset(Driver, f => i => rs => d => run(f, w, i, rs, d))

# The pair as a target, when its main program runs on WASM
# ========================================================
#
# A target is a function of a fuel, a program, an input, the responses and a driver (shared/target.bend). The driver of a pair has
# the engine of main, the machines of the roles, what the clocks showed, and when the coordinator stops without a result: the
# module that ships has a fuel and a memory of its own, so it may stop at any input.

import Base
import ../../../Shared/tree.bend as Tr
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../instances.bend as I
import ./raw.bend as Raw
import ./module.bend as Mo
import ./follows.bend as F
import ./shipped.bend as Sh

type Driver is Data:
  # stop: how many inputs the coordinator answers before it stops without a result
  Driver{main: W.Wasm.Engine, roles: Tr.Tree<Maybe<&2, I.X>>, seen: List<&2, Raw.Raw.Seen>, stop: Nat}

def Driver.main(d: Driver) -> W.Wasm.Engine:
  match d:
    case Driver{e, _, _, _}: e

def Driver.seen(d: Driver) -> List<&2, Raw.Raw.Seen>:
  match d:
    case Driver{_, _, vs, _}: vs

def Driver.stop(d: Driver) -> Nat:
  match d:
    case Driver{_, _, _, n}: n

# d, but its coordinator stops after n inputs
def Driver.stops(d: Driver, n: Nat) -> Driver:
  match d:
    case Driver{e, roles, vs, _}: Driver{e, roles, vs, n}

# the turns of the coordinator for the fuel f: at least the first input and its result
def rounds(f: Nat) -> Nat:
  2n+f

# the program w runs as main, and once more from its start when the pair gives up
def plan(f: Nat, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, d: Driver) -> Raw.Raw.Plan<I.X>:
  match d:
    case Driver{e, roles, _, _}: Raw.Raw.Plan{roles, I.X.wasm{f, Wh.Wasm.Resident.new{w, e}}, i, rs}

# the pair with the steps of its coordinator
def run(+f: Nat, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, +d: Driver) -> Oc.Outcome:
  Sh.run.stopped(rounds(f), Driver.stop(d), Oc.Outcome.out_of_memory{}, plan(f, w, i, rs, d), Driver.seen(d))

# the pair that ships, with the module m of its coordinator
def ship(+f: Nat, m: Mo.Module, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, +d: Driver) -> Oc.Outcome:
  Sh.run(rounds(f), m, plan(f, w, i, rs, d), Driver.seen(d))

# what the module m does in this run: the inputs that it answers, how many they are, and how it stops
def answered(+f: Nat, m: Mo.Module, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, +d: Driver) -> List<&2, T.Bytes()>:
  Sh.answered(rounds(f), m, plan(f, w, i, rs, d), Driver.seen(d))

def count(+f: Nat, m: Mo.Module, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, +d: Driver) -> Nat:
  Sh.count(rounds(f), m, plan(f, w, i, rs, d), Driver.seen(d))

def stop(+f: Nat, m: Mo.Module, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, +d: Driver) -> Oc.Outcome:
  Sh.stop(rounds(f), m, plan(f, w, i, rs, d), Driver.seen(d))

# LAW, the pair that ships is a pair of this target: when the session of the module says what the steps say to the inputs that it
# answers, the run gives what the pair with the steps gives for the same choices and a stop where the module stops. Or the module
# had too little fuel, and then the run says that it is not done
law the_pair_that_ships_is_a_pair:
  for +f: Nat
  for +w: T.Bytes()
  for +i: T.Bytes()
  for +rs: List<&2, T.Bytes()>
  for +d: Driver
  for +g: Nat
  for +v: T.Bytes()
  for +e: W.Wasm.Engine
  for same: @+a: T.Bytes() -> @+as: List<&2, T.Bytes()> -> {answered(f, Mo.Module.new{g, v, e}, w, i, rs, d) == Con{a, as} : List<&2, T.Bytes()>} ->
    {Sh.steps(Con{a, as}) == Sh.words(W.Wasm.run_session(g, v, a, as, e)) : List<&2, F.Said>}
  Either<{ship(f, Mo.Module.new{g, v, e}, w, i, rs, d) == run(f, w, i, rs, Driver.stops(d, count(f, Mo.Module.new{g, v, e}, w, i, rs, d))) : Oc.Outcome},
    Pair({ship(f, Mo.Module.new{g, v, e}, w, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {stop(f, Mo.Module.new{g, v, e}, w, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome})>

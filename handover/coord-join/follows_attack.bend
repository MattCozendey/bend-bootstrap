# Small runs with a fall, and tries to make the law of follows.bend hold for a wrong coordinator
import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/shared.bend as Sd
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ./host.bend as H
import ./raw.bend as Raw
import ./follows.bend as F
import ../../../Shared/proofs/kit.bend as K

def bytes(ns: List<&2, Nat>) -> T.Bytes():
  match ns:
    case Nil{}: Nil{}
    case Con{n, r}: Con{Sd.Word.from_nat(8n, n), bytes(r)}

# the program asks 1, asks 2, and gives 9. bad: it traps in place of the 9
type Toy is Data:
  Toy{at: Nat, bad: Bool}

def last(bad: Bool) -> Oc.Outcome:
  Bool.pick(Oc.Outcome, bad, Oc.Outcome.trap{}, Oc.Outcome.halt{Nil{}, bytes([9n])})

def drive(l: H.Live, x: Toy, i: T.Bytes()) -> Maybe<&2, H.Pulse<Toy>>:
  match x:
    case Toy{0n, bad}: Some{H.Pulse.reply{Toy{1n, bad}, bytes([1n])}}
    case Toy{1n, bad}: Some{H.Pulse.reply{Toy{2n, bad}, bytes([2n])}}
    case Toy{_, +bad}: Some{H.Pulse.end{Toy{3n, bad}, last(bad)}}

def read(x: Toy, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Toy{+k, _}: Some{bytes([k])}

# a replay as both adapters do it (Wasm.replay)
def cons(q: T.Bytes(), o: Oc.Outcome) -> Oc.Outcome:
  match o:
    case Oc.Outcome.halt{qs, out}: Oc.Outcome.halt{Con{q, qs}, out}
    case Oc.Outcome.yield{qs}: Oc.Outcome.yield{Con{q, qs}}
    case other: other

def turn(qs: List<&2, T.Bytes()>, end: Oc.Outcome, rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  match qs rs saved:
    case Con{+q, more} Con{_, rest} Con{old, keep}: Bool.pick(Oc.Outcome, H.Request.same(old, q), cons(q, turn(more, end, rest, keep)), Oc.Outcome.unsupported{})
    case Con{q, more} Con{_, rest} Nil{}: cons(q, turn(more, end, rest, Nil{}))
    case Con{q, _} Nil{} keep: H.Request.final(keep, Oc.Outcome.yield{[q]})
    case Nil{} _ keep: H.Request.final(keep, end)

def replay(x: Toy, i: T.Bytes(), rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  match x:
    case Toy{_, bad}: turn([bytes([1n]), bytes([2n])], last(bad), rs, saved)

# a coordinator that sends its lists of numbers, and then ends
type Script is Data:
  Script{says: List<&2, List<&2, Nat>>, end: Oc.Outcome}

def next(c: Script, a: T.Bytes()) -> H.Pulse<Script>:
  match c:
    case Script{Nil{}, +o}: H.Pulse.end{Script{Nil{}, o}, o}
    case Script{Con{q, rest}, o}: H.Pulse.reply{Script{rest, o}, Raw.Raw.write(q)}

def plan(+bad: Bool, rs: List<&2, T.Bytes()>) -> Raw.Raw.Plan<Toy>:
  Raw.Raw.Plan{Tn.Tree.nat.add(~Toy, Tr.Tree.none{}, 0n, Toy{0n, bad}), Toy{0n, bad}, bytes([4n]), rs}

def run(bad: Bool, rs: List<&2, T.Bytes()>, c: Script) -> Oc.Outcome:
  Raw.Raw.session(~Toy, ~drive, ~read, ~replay, ~Script, ~next, 9n, c, plan(bad, rs), Nil{})

def two() -> List<&2, T.Bytes()>:
  [bytes([11n]), bytes([12n])]

def one() -> List<&2, T.Bytes()>:
  [bytes([11n])]

def halt(ns: List<&2, Nat>) -> Oc.Outcome:
  Oc.Outcome.halt{Nil{}, Raw.Raw.write(ns)}

# the requests of a right coordinator
def open() -> List<&2, Nat>:
  [0n, 0n, 2n, 0n, 0n, 1n, 3n, 0n, 4n, 0n]

def ask1() -> List<&2, Nat>:
  [5n, 0n, 0n, 1n, 8n, 1n, 0n, 1n, 2n, 2n, 0n, 1n, 3n, 0n, 4n, 0n]

def ask2() -> List<&2, Nat>:
  [5n, 0n, 0n, 1n, 8n, 3n, 0n, 1n, 2n, 4n, 0n, 1n, 3n, 0n, 4n, 0n]

# the last request alone, since nothing can follow when it has no response
def ask3() -> List<&2, Nat>:
  [5n, 0n, 0n, 1n, 8n, 3n, 0n, 1n]

def right() -> Oc.Outcome:
  Oc.Outcome.halt{[bytes([1n]), bytes([2n])], bytes([9n])}

def yields() -> Oc.Outcome:
  Oc.Outcome.yield{[bytes([1n]), bytes([2n])]}

def OUT(a: Oc.Outcome, b: Oc.Outcome) -> Type:
  {a == b : Oc.Outcome}

# 0. The right coordinator, without a fall
def whole() -> OUT(run(False{}, two(), Script{[open(), ask1(), ask2()], halt([1n, 5n, 0n, 1n])}), right()):
  {==}

def whole.yields() -> OUT(run(False{}, one(), Script{[open(), ask1(), ask3()], halt([8n])}), yields()):
  {==}

# 1. A fall before the first operation, before the first request, after one, after both
def at0() -> OUT(run(False{}, two(), Script{Nil{}, Oc.Outcome.refused{}}), right()):
  {==}

def at1() -> OUT(run(False{}, two(), Script{[open()], Oc.Outcome.out_of_memory{}}), right()):
  {==}

def at2() -> OUT(run(False{}, two(), Script{[open(), ask1()], Oc.Outcome.out_of_stack{}}), right()):
  {==}

def at3() -> OUT(run(False{}, two(), Script{[open(), ask1(), ask2()], Oc.Outcome.no_result{}}), right()):
  {==}

# 2. A fall when the last request has no response. A replay with all that was sent gives unsupported, in both adapters
def no_response() -> OUT(run(False{}, one(), Script{[open(), ask1(), ask3()], Oc.Outcome.out_of_memory{}}), yields()):
  {==}

def no_response.replayed() -> OUT(replay(Toy{0n, False{}}, bytes([4n]), one(), [bytes([1n]), bytes([2n])]), Oc.Outcome.unsupported{}):
  {==}

# 3. A fall after a replay that ended well, one that stopped at a request, and one that trapped after new requests
def after_replay() -> OUT(run(False{}, two(), Script{[open(), ask1(), [9n]], Oc.Outcome.out_of_memory{}}), right()):
  {==}

def after_yield() -> OUT(run(False{}, one(), Script{[open(), ask1(), [9n]], Oc.Outcome.out_of_memory{}}), yields()):
  {==}

def after_trap() -> OUT(run(True{}, two(), Script{[open(), ask1(), [9n]], Oc.Outcome.out_of_memory{}}), Oc.Outcome.trap{}):
  {==}

# 4. The fuel of the coordinator in the model is too small: no fall
def not_done() -> OUT(run(False{}, two(), Script{[open(), ask1()], Oc.Outcome.not_done{}}), Oc.Outcome.not_done{}):
  {==}

# 5. A wrong coordinator that sent a request which the program does not make: the fall says unsupported and never a result
def wrong_request() -> OUT(run(False{}, two(), Script{[[8n, 0n, 0n, 1n]], Oc.Outcome.out_of_memory{}}), Oc.Outcome.unsupported{}):
  {==}

# 6. The law needs its premise: these two differ in their last word, or in one operation, and so do the ends
def talk(c: Script, as: List<&2, T.Bytes()>) -> List<&2, F.Said>:
  F.talk(~Script, ~next, as, c)

def heard(c: Script) -> List<&2, T.Bytes()>:
  F.heard(~Toy, ~drive, ~read, ~replay, ~Script, ~next, 9n, c, plan(False{}, two()), Nil{})

def good() -> Script:
  Script{[open(), ask1(), ask2()], halt([1n, 5n, 0n, 1n])}

def liar() -> Script:
  Script{[open(), ask1(), ask2()], halt([1n, 0n, 0n, 1n])}

def liar.gives() -> OUT(run(False{}, two(), liar()), Oc.Outcome.halt{[bytes([1n]), bytes([2n])], bytes([4n])}):
  {==}

# whether the fourth word names the handle 5
def is_five(ss: List<&2, F.Said>) -> Bool:
  match ss:
    case Con{_, Con{_, Con{_, Con{F.Said.ends{Oc.Outcome.halt{_, Con{_, Con{b, _}}}}, _}}}}: Nat.is_eq(Word.to_nat(8n, b), 5n)
    case _: False{}

def liar.is_caught(e: {talk(good(), heard(liar())) == talk(liar(), heard(liar())) : List<&2, F.Said>}) -> Empty:
  K.ft(Empty, Equal.cong(List<&2, F.Said>, Bool, ss => is_five(ss), talk(good(), heard(liar())), talk(liar(), heard(liar())), e))

# the inputs that count are all there: the first one, and one for each request
def heard.is_all() -> {List.length(&2, T.Bytes(), heard(liar())) == 4n : Nat}:
  {==}

# 7. The right coordinator that stops before its third input: what a module does that has no memory there
def stopped() -> F.Cut<Script>:
  F.Cut{2n, Oc.Outcome.out_of_memory{}, good()}

def stopped.gives() -> OUT(Raw.Raw.session(~Toy, ~drive, ~read, ~replay, ~F.Cut<Script>, ~(k => a => F.Cut.next(~Script, ~next, k, a)), 9n, stopped(), plan(False{}, two()), Nil{}), right()):
  {==}

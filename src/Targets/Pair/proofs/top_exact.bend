# The text: the coordinator over the slots does exactly what the pair of nest.bend does
# =====================================================================================
#
# top_law.bend proves it from the facts of the link (top_facts.bend).
# session is the pair, or any other machine, as a main alone with its user.

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/raw_fall.bend as Rfa
import ../body.bend as Bo
import ../instances.bend as I
import ../nest.bend as N
import ../read.bend as Rd
import ../role.bend as Ro
import ../steps.bend as St
import ../top.bend as To
import ./own_law.bend as Ow
import ./own_links.bend as Re
import ./top_text.bend as X

def Bs() -> Data:
  List<&2, T.Bytes()>

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def Row() -> Data:
  List<&2, Ro.Say<T.Bytes()>>

# The session
# -----------

# qs: the requests until then
type Run is Data:
  Run.end{qs: Bs(), o: Oc.Outcome}
  # n steps are not enough
  Run.short{qs: Bs()}
  # a message with a note or a wait, one that has no meaning, or a forbidden write
  Run.other{}

def asked(q: MB(), rs: Bs(), +qs: Bs(), more: Row() -> Bs() -> Bs() -> Run) -> Run:
  match q rs:
    case Some{q} Con{r, rest}: more([Ro.Say.response{r}])(rest)(List.append(&2, T.Bytes(), qs, [q]))
    case Some{q} Nil{}: Run.end{List.append(&2, T.Bytes(), qs, [q]), Oc.Outcome.yield{Nil{}}}
    case None{} _: Run.other{}

def heard(~X: Data, ~read: X -> Nat -> Nat -> MB(), w: Maybe<&2, Ro.Tell>, x: X, rs: Bs(), qs: Bs(), more: Row() -> Bs() -> Bs() -> Run) -> Run:
  match w:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{a, n}}}}: asked(read(x)(a)(n), rs, qs, more)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}}: more(Nil{})(rs)(qs)
    case _: Run.other{}

def pulse(~X: Data, ~read: X -> Nat -> Nat -> MB(), m: Maybe<&2, H.Pulse<X>>, rs: Bs(), qs: Bs(), more: X -> Row() -> Bs() -> Bs() -> Run) -> Run:
  match m:
    case Some{H.Pulse.reply{+x, bs}}: heard(~X, ~read, Rd.Tell.read(bs), x, rs, qs, more(x))
    case Some{H.Pulse.end{_, o}}: Run.end{qs, o}
    case None{}: Run.other{}

# n: how many steps. f: the fuel of each step
def session(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, n: Nat, +f: Nat, x: X, row: Row(), rs: Bs(), qs: Bs()) -> Run:
  match n:
    case 0n: Run.short{qs}
    case 1n+m: pulse(~X, ~read, drive(N.Live.none())(False{})(f)(x)(Ro.Says.bytes(row)), rs, qs, y => row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs))

# What the loop gives for it
# --------------------------

# the pair ended with e after the requests qs. A pair without a result: the ordinary program x goes on after the same requests
def End.outcome(e: Oc.Outcome, qs: Bs(), x: I.X, i: T.Bytes(), rs: Bs()) -> Oc.Outcome:
  match e:
    case Oc.Outcome.halt{_, bs}: Oc.Outcome.halt{qs, bs}
    case Oc.Outcome.yield{_}: Oc.Outcome.yield{qs}
    case Oc.Outcome.not_done{}: Oc.Outcome.not_done{}
    case _: I.restore(x, i, rs, qs)

# the requests that the user has seen at the end o. An ordinary program with a trace has said its own ones, which start with qs when it is right
def End.sent(o: Oc.Outcome, qs: Bs()) -> Bs():
  match o:
    case Oc.Outcome.halt{as, _}: as
    case Oc.Outcome.yield{as}: as
    case _: qs

# a bound for the requests of the loop for one step of the pair, and for its begin and its end
def Cost() -> Nat:
  16n

# a bound for the choices, from the number of entries that the machines show and the number of responses
def Most(vs: Nat, rs: Nat) -> Nat:
  Nat.add(2n, Nat.double(Nat.add(vs, rs)))

# o: the end of the loop within g requests, and sent: what it has asked by then. r: the session within n steps
def Run.is(r: Run, +o: Oc.Outcome, +sent: Bs(), +g: Nat, +n: Nat, +x: I.X, +i: T.Bytes(), +rs: Bs()) -> Type:
  match r:
    case Run.end{+qs, e}: {o == End.outcome(e, qs, x, i, rs) : Oc.Outcome} & {sent == End.sent(o, qs) : Bs()}
    case Run.short{+qs}: {o == Oc.Outcome.not_done{} : Oc.Outcome} & {sent == qs : Bs()} & {Nat.is_le(g, Nat.mul(1n+n, Cost())) == True{} : Bool}
    case Run.other{}: Empty

# the requests of the loop to its user within g requests to the host
def sent(+g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Bs(), +vs: List<&2, Raw.Raw.Seen>) -> Bs():
  Rfa.sent(~I.X, Rfa.reached(~I.X, ~I.read, ~I.step, ~I.restore, ~To.Top, ~To.Top.next, g, X.roles(a, b), x, i, rs, Re.links(), To.Top.start(St.cap(), St.slots()), vs))

# THE LAW. For each number g of requests of the loop, done or not, there are choices of the pair and a number of steps that give the same. f: the fuel of each step
#   halt: the result of main, after the same requests. yield: the user has no more responses, after the same requests.
#   out_of_memory, out_of_stack, refused, trap, or no_result, which is also the end of a main whose machine is lost: the ordinary program runs again with the
#     same input and responses, and goes on after the requests that the user has seen.
#   an end of the helper, or a lost helper, is no end of the pair: main goes on alone.
# When the module of the coordinator stops too early, the ordinary program runs again too: own_law.bend says it
def Coordinator.is_exact(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~read_a: A -> Nat -> Nat -> MB(), ~read_b: B -> Nat -> Nat -> MB(),
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~names: Fs.Prog -> Bo.Names, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b)) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+wa: T.Bytes() -> @+wb: T.Bytes() ->
  Ro.Role.is_right(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~R.Reach.never{}, ~R.Reach.never{}, ~names, True{}, wa, q, p) ->
  Ro.Role.is_right(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~names, False{}, wb, q, p) ->
  @+da: Da -> @+db: Db -> @+f: Nat -> @+x: I.X -> @+i: T.Bytes() -> @+rs: Bs() -> @+vs: List<&2, Raw.Raw.Seen> -> @+g: Nat ->
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n =>
    {Nat.is_le(List.length(&2, N.Choice, cs), Most(List.length(&2, Raw.Raw.Seen, vs), List.length(&2, T.Bytes(), rs))) == True{} : Bool} &
    Run.is(session(~N.Both<A, B>, ~N.Both.read(~A, ~B), ~N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}),
        n, f, N.Both.new(~A, ~B, start_a(wa)(da), start_b(wb)(db), True{}, cs, St.cap(), St.slots()), [Ro.Say.begin{i}], rs, Nil{}),
      Ow.loop(g, X.roles(into_a(f)(start_a(wa)(da)), into_b(f)(start_b(wb)(db))), x, i, rs, vs), sent(g, into_a(f)(start_a(wa)(da)), into_b(f)(start_b(wb)(db)), x, i, rs, vs), g, n, x, i, rs)>>

# A use of the text with two WASM machines, since a template that nothing uses is not checked
def use.is_exact() -> Type:
  Coordinator.is_exact(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~X.use.into(), ~X.use.into())

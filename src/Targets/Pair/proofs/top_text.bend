# The text: the coordinator over the slots does what the pair of nest.bend does
# =========================================================================
#
# The loop of the model runs top.bend (own_law.bend). session runs the pair of nest.bend with its user. In both a body is copied.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/raw_loop.bend as Rl
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../body.bend as Bo
import ../../../Compiler/Flow/spec.bend as Fs
import ../steps.bend as St
import ./own_law.bend as Ow

def P() -> Data:
  N.Both<I.X, I.X>

def drive(p: P(), row: List<&2, Ro.Say<T.Bytes()>>) -> Maybe<&2, H.Pulse<P()>>:
  N.Both.drive(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Live.none(), False{}, 0n, p, Ro.Says.bytes(row))

# how the pair of nest.bend ends with its user, and the requests before that
type End is Data:
  End{qs: List<&2, T.Bytes()>, o: Oc.Outcome}

def asked(q: Maybe<&2, T.Bytes()>, rs: List<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>,
  more: T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Maybe<&2, End>) -> Maybe<&2, End>:
  match q rs:
    case Some{q} Con{r, rest}: more(r)(rest)(List.append(&2, T.Bytes(), qs, [q]))
    case Some{q} Nil{}: Some{End{List.append(&2, T.Bytes(), qs, [q]), Oc.Outcome.yield{Nil{}}}}
    case None{} _: None{}

def heard(w: Maybe<&2, Ro.Tell>, p: P(), rs: List<&2, T.Bytes()>, qs: List<&2, T.Bytes()>,
  more: List<&2, Ro.Say<T.Bytes()>> -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Maybe<&2, End>) -> Maybe<&2, End>:
  match w:
    case Some{Ro.Tell{_, _, Ro.Last.ask{Ro.Spot{a, n}}}}: asked(N.Both.read(~I.X, ~I.X, p, a, n), rs, qs, r => rest => all => more([Ro.Say.response{r}])(rest)(all))
    case Some{_}: more(Nil{})(rs)(qs)
    case None{}: None{}

def pulse(m: Maybe<&2, H.Pulse<P()>>, rs: List<&2, T.Bytes()>, qs: List<&2, T.Bytes()>,
  more: P() -> List<&2, Ro.Say<T.Bytes()>> -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Maybe<&2, End>) -> Maybe<&2, End>:
  match m:
    case Some{H.Pulse.reply{+p, bs}}: heard(Rd.Tell.read(bs), p, rs, qs, more(p))
    case Some{H.Pulse.end{_, o}}: Some{End{qs, o}}
    case None{}: None{}

# None: n steps are not enough
def session(n: Nat, p: P(), row: List<&2, Ro.Say<T.Bytes()>>, rs: List<&2, T.Bytes()>, qs: List<&2, T.Bytes()>) -> Maybe<&2, End>:
  match n:
    case 0n: None{}
    case 1n+m: pulse(drive(p, row), rs, qs, p => row => rs => qs => session(m, p, row, rs, qs))

# a main that ends without a result: the ordinary program goes on after the same requests
def End.outcome(e: End, x: I.X, i: T.Bytes(), rs: List<&2, T.Bytes()>) -> Oc.Outcome:
  match e:
    case End{qs, Oc.Outcome.halt{_, bs}}: Oc.Outcome.halt{qs, bs}
    case End{qs, Oc.Outcome.yield{_}}: Oc.Outcome.yield{qs}
    case End{qs, _}: I.restore(x, i, rs, qs)

def roles(a: I.X, b: I.X) -> Tr.Tree<Maybe<&2, I.X>>:
  Tn.Tree.nat.add(~I.X, Tn.Tree.nat.add(~I.X, Tr.Tree.none{}, 0n, a), 1n, b)

# How a role of a target is a machine of the host: f is the fuel of each of its steps
def Into(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X) -> Type:
  (@+f: Nat -> @+x: A -> @+a: Nat -> @+n: Nat -> {I.read(into(f)(x), a, n) == read(x)(a)(n) : Maybe<&2, T.Bytes()>}) &
  (@+l: H.Live -> @+m: Bool -> @+f: Nat -> @+x: A -> @+bs: T.Bytes() -> {I.step(l, m, into(f)(x), bs) == I.wrap(~A, drive(l)(m)(f)(x)(bs), into(f)) : Maybe<&2, H.Pulse<I.X>>})

# THE LAW. For each run of the loop there are choices of the pair, and the pair ends as the loop does. The ends of the pair, and what the loop gives:
#   halt: the result of main, after the same requests.
#   yield: the user has no more responses, after the same requests.
#   out_of_memory, out_of_stack, refused, trap, or no_result, which is also the end of a main whose machine is lost: the ordinary program runs again with the
#     same input and responses, and goes on after the requests that the user has seen (End.outcome).
#   an end of the helper, or a lost helper, is no end of the pair: main goes on alone.
# done leaves out only not_done: the loop or a role had too little fuel, and the run says so. When the module of the coordinator stops too early,
# the ordinary program runs again too: own_law.bend says it for the run of the law the_pair_that_ships_is_a_pair (Model/target.bend)
def Coordinator.is_link(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~names: Fs.Prog -> Bo.Names, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: Into(~B, ~read_b, ~drive_b, ~into_b)) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+wa: T.Bytes() -> @+wb: T.Bytes() ->
  Ro.Role.is_right(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~R.Reach.never{}, ~R.Reach.never{}, ~names, True{}, wa, q, p) ->
  Ro.Role.is_right(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~names, False{}, wb, q, p) ->
  @+da: Da -> @+db: Db -> @+fa: Nat -> @+fb: Nat -> @+x: I.X -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+vs: List<&2, Raw.Raw.Seen> -> @+f: Nat ->
  @+done: {Rl.is_done(Ow.loop(f, roles(into_a(fa)(start_a(wa)(da)), into_b(fb)(start_b(wb)(db))), x, i, rs, vs)) == True{} : Bool} ->
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => Sigma<End, e =>
    {session(n, N.Both.new(~I.X, ~I.X, into_a(fa)(start_a(wa)(da)), into_b(fb)(start_b(wb)(db)), True{}, cs, St.cap(), St.slots()), [Ro.Say.begin{i}], rs, Nil{}) == Some{e} : Maybe<&2, End>} &
    {Ow.loop(f, roles(into_a(fa)(start_a(wa)(da)), into_b(fb)(start_b(wb)(db))), x, i, rs, vs) == End.outcome(e, x, i, rs) : Oc.Outcome}>>>

# A use of the laws with two WASM machines, since a template that nothing uses is not checked
# ------------------------------------------------------------------------------------------

def use.none(q: Fs.Prog) -> Bo.Names:
  Bo.Names{Nil{}, Nil{}}

def use.size(d: W.Wasm.Engine) -> Unit:
  Unit{}

def use.into() -> Into(~Wh.Wasm.Resident, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(f => w => I.X.wasm{f, w})):
  (+f => +x => +a => +n => {==}, +l => +m => +f => +x => +bs => {==})

def use.is_link() -> Type:
  Coordinator.is_link(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~use.size, ~use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~use.into(), ~use.into())

def use.is_role() -> Type:
  N.Pair.is_role(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~use.size, ~use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~use.none)

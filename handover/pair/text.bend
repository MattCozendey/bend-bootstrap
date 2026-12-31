# The coordinator over the slots does what the link does: the text
import Base
import ../../src/Shared/tree.bend as Tr
import ../../src/Shared/tree_nat.bend as Tn
import ../../src/Targets/shared/target.bend as T
import ../../src/Targets/shared/outcome.bend as Oc
import ../../src/Targets/shared/reach.bend as R
import ../../src/Targets/Pair/Model/host.bend as H
import ../../src/Targets/Pair/Model/raw.bend as Raw
import ../../src/Targets/Pair/Model/raw_loop.bend as Rl
import ../../src/Targets/Pair/instances.bend as I
import ../../src/Targets/Pair/role.bend as Ro
import ../../src/Targets/Pair/read.bend as Rd
import ../../src/Targets/Pair/link.bend as L
import ../../src/Targets/Pair/nest.bend as N
import ../../src/Targets/Pair/steps.bend as St
import ../../src/Targets/Pair/proofs/own_law.bend as Ow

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

# for each run of the loop there are choices of the pair, and the pair ends as the loop does.
# Good: what two right roles give (P3 and P4)
def Coordinator.is_link(-Good: I.X -> I.X -> T.Bytes() -> List<&2, T.Bytes()> -> Type) -> Type:
  @+a: I.X -> @+b: I.X -> @+x: I.X -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+vs: List<&2, Raw.Raw.Seen> -> @+f: Nat ->
  Good(a)(b)(i)(rs) -> {Rl.is_done(Ow.loop(f, roles(a, b), x, i, rs, vs)) == True{} : Bool} ->
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => Sigma<End, e =>
    {session(n, N.Both.new(~I.X, ~I.X, a, b, True{}, cs, St.cap(), St.slots()), [Ro.Say.begin{i}], rs, Nil{}) == Some{e} : Maybe<&2, End>} &
    {Ow.loop(f, roles(a, b), x, i, rs, vs) == End.outcome(e, x, i, rs) : Oc.Outcome}>>>

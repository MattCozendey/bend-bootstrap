import Base
import ./host.bend as H
import ../control.bend as C
import ../storage.bend as M
import ../packet.bend as Q
import ../../shared/target.bend as T
import ../../shared/outcome.bend as O
import ../../shared/reach.bend as R
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
def E(~X: Data) -> Data:
  M.Env<X, T.Bytes()>
def local(~X: Data, e: E(~X), a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  match e:
    case M.Env{_, _, M.Mail{_, bs}, _, _}:
      Maybe.bind(&2, T.Bytes(), T.Bytes(), Tn.Tree.nat.get(~T.Bytes(), bs, a),
        +xs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(n, List.length(&2, Word(8n), xs)),
          Some{List.take(&2, Word(8n), xs, n)}, None{}))

def private(~X: Data, +e: E(~X), +bs: T.Bytes()) -> H.Response<E(~X)>:
  match e:
    case M.Env{_, _, M.Mail{t, _}, _, _}: M.stored(~X, ~T.Bytes(), e, C.Table.issue(t, None{}, 0n, List.length(&2, Word(8n), bs)), Some{bs})

def publish.one(~X: Data, +e: E(~X), +k: Nat, +a: Nat, +n: Nat, link: Maybe<&2, R.Reach>, bs: Maybe<&2, T.Bytes()>) -> H.Response<E(~X)>:
  match e link bs:
    case M.Env{_, _, M.Mail{t, _}, _, _} Some{R.Reach.never{}} Some{bytes}:
      M.stored(~X, ~T.Bytes(), e, C.Table.issue(t, None{}, 0n, n), Some{bytes})
    case M.Env{_, _, M.Mail{t, _}, _, _} Some{_} Some{_}:
      M.stored(~X, ~T.Bytes(), e, C.Table.issue(t, Some{k}, a, n), None{})
    case _ _ _: H.Response{e, H.Answer.unsupported{}}

def publish.all(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, entries: List<&2, Q.Entry>,
  +x: X, +e: E(~X), +k: Nat, head: T.Bytes(), rev: List<&2, H.Part>) -> H.Response<E(~X)>:
  match entries:
    case Nil{}: H.Response{e, H.Answer.output{head, List.reverse(&2, H.Part, rev)}}
    case Con{Q.Entry{_, 0n, 0n, Con{a, b}}, tail}:
      publish.all(~X, ~read, tail, x, e, k, head, Con{H.Part{H.Range{0n, 0n, 0n, 0n}, Con{a, b}}, rev})
    case Con{Q.Entry{+dest, +a, +n, h}, tail}:
      # what a role publishes for itself, to ask or to halt, is a copy: no step of its own can change it
      link = Bool.pick(Maybe<&2, R.Reach>, Nat.is_eq(k, dest), Some{R.Reach.never{}}, M.route(~X, ~T.Bytes(), e, k, dest))
      M.publish.next(~X, ~T.Bytes(), publish.one(~X, e, k, a, n, link, read(x)(a)(n)), h,
        next => part => publish.all(~X, ~read, tail, x, next, k, head, Con{part, rev}))

def publish.packet(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, x: X, e: E(~X), k: Nat, packet: Q.Packet, p: Maybe<&2, H.Port>) -> H.Response<E(~X)>:
  match packet p:
    case Q.Packet{head, parts} Some{H.Port.idle{_}}: publish.all(~X, ~read, parts, x, e, k, head, Nil{})
    case _ _: H.Response{e, H.Answer.unsupported{}}

# A role never halts with requests (role.bend), and the host does not see them
def terminal(~X: Data, e: E(~X), o: O.Outcome) -> H.Response<E(~X)>:
  match o:
    case O.Outcome.halt{_, bs}: M.terminal.out(~X, ~T.Bytes(), private(~X, e, bs))
    case O.Outcome.out_of_memory{}: H.Response{e, H.Answer.out_of_memory{}}
    case O.Outcome.out_of_stack{}: H.Response{e, H.Answer.out_of_stack{}}
    case O.Outcome.refused{}: H.Response{e, H.Answer.refused{}}
    case O.Outcome.trap{}: H.Response{e, H.Answer.trap{}}
    case O.Outcome.not_done{}: H.Response{e, H.Answer.not_done{}}
    case O.Outcome.no_result{}: H.Response{e, H.Answer.no_result{}}
    case _: H.Response{e, H.Answer.unsupported{}}

def published(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +e: E(~X), +k: Nat, +ports: H.Ports(), pulse: H.Pulse<X>) -> H.Response<E(~X)>:
  match pulse:
    case H.Pulse.reply{x, bs}:
      Maybe.default(&2, H.Response<E(~X)>, Maybe.map(&2, Q.Packet, H.Response<E(~X)>,
        packet => publish.packet(~X, ~read, x, e, k, packet, Tn.Tree.nat.get(~H.Port, ports, k)), Q.Packet.read(bs)), H.Response{e, H.Answer.unsupported{}})
    case H.Pulse.end{_, o}: terminal(~X, e, o)

# what a lost machine gave is gone
def publish(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, e: E(~X), k: Nat, ports: H.Ports(), pulse: H.Pulse<X>) -> H.Response<E(~X)>:
  M.decided(~X, ~T.Bytes(), e, lost => +g => Bool.pick(H.Response<E(~X)>, lost, H.Response{g, H.Answer.lost{}}, published(~X, ~read, g, k, ports, pulse)))

def ask(~X: Data, e: E(~X), q: T.Bytes()) -> H.Response<E(~X)>:
  match e:
    case M.Env{p, l, m, Con{x, rs}, seen}: private(~X, M.Env{p, l, m, rs, Con{q, seen}}, x)
    case M.Env{p, l, m, Nil{}, seen}: H.Response{M.Env{p, l, m, Nil{}, Con{q, seen}}, H.Answer.yield{}}

# the session has then sent the requests qs, and each one took a response of rs
def sent(~X: Data, e: E(~X), +qs: List<&2, T.Bytes()>, rs: List<&2, T.Bytes()>) -> E(~X):
  match e:
    case M.Env{p, l, m, _, _}: M.Env{p, l, m, List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), qs)), List.reverse(&2, T.Bytes(), qs)}

def restored(~X: Data, e: E(~X), rs: List<&2, T.Bytes()>, o: O.Outcome) -> H.Response<E(~X)>:
  match e o:
    case state O.Outcome.halt{qs, bs}: M.terminal.out(~X, ~T.Bytes(), private(~X, sent(~X, state, qs, rs), bs))
    case state O.Outcome.yield{qs}: H.Response{sent(~X, state, qs, rs), H.Answer.yield{}}
    case state other: terminal(~X, state, other)

def external(~X: Data, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, +e: E(~X), q: H.Request) -> H.Response<E(~X)>:
  match e q:
    case M.Env{M.Plan{_, _, _, i, _}, _, _, _, _} H.Request.initial{}: private(~X, e, i)
    case M.Env{M.Plan{_, _, x, i, +rs}, _, _, _, seen} H.Request.restore{0n}:
      restored(~X, e, rs, restore(x)(i)(rs)(List.reverse(&2, T.Bytes(), seen)))
    case _ other: M.picked(~X, ~T.Bytes(), e, other)

def finish(qs: List<&2, T.Bytes()>, bs: Maybe<&2, T.Bytes()>) -> O.Outcome:
  match bs:
    case Some{out}: O.Outcome.halt{List.reverse(&2, T.Bytes(), qs), out}
    case None{}: O.Outcome.unsupported{}

def observe.out(ps: H.Ports(), s: Maybe<&2, H.Backing>, qs: List<&2, T.Bytes()>,
  read: Maybe<&2, Nat> -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> O.Outcome:
  match s:
    case Some{H.Backing{owner, _, a, n}}: finish(qs, H.Host.public(owner, ps, read, a, n))
    case None{}: O.Outcome.unsupported{}

def observe.end(~X: Data, +e: E(~X), a: H.Answer, ps: H.Ports(),
  read: Maybe<&2, Nat> -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> O.Outcome:
  match e a:
    case M.Env{_, _, _, _, qs} H.Answer.halt{r}: observe.out(ps, H.Range.lookup(r, M.registry(~X, ~T.Bytes(), e)), qs, read)
    case M.Env{_, _, _, _, qs} H.Answer.yield{}: O.Outcome.yield{List.reverse(&2, T.Bytes(), qs)}
    case _ H.Answer.out_of_memory{}: O.Outcome.out_of_memory{}
    case _ H.Answer.out_of_stack{}: O.Outcome.out_of_stack{}
    case _ H.Answer.refused{}: O.Outcome.refused{}
    case _ H.Answer.trap{}: O.Outcome.trap{}
    case _ H.Answer.no_result{}: O.Outcome.no_result{}
    case _ H.Answer.not_done{}: O.Outcome.not_done{}
    case _ _: O.Outcome.unsupported{}

def observe(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, result: H.Response<H.Host<E(~X), X>>) -> O.Outcome:
  match result:
    case H.Response{H.Host{+e, +ps, xs}, a}:
      Bool.pick(O.Outcome, C.Ports.stop(ps), observe.end(~X, e, a, ps,
        owner => b => n => H.Host.read(~X, xs, read, x => size => local(~X, e, x, size), owner, b, n)), O.Outcome.unsupported{})

def run(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive: E(~X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome,
  ~State: Data, ~next: State -> H.Answer -> H.Action<State>, fuel: Nat, e: E(~X), action: H.Action<State>) -> O.Outcome:
  observe(~X, ~read, H.Loop(~State, ~next, ~E(~X), ~X, ~M.registry(~X, ~T.Bytes()), ~(s => c => M.change(~X, ~T.Bytes(), s, c)),
    ~M.route(~X, ~T.Bytes()), ~read, ~(s => x => size => local(~X, s, x, size)), ~M.start(~X, ~T.Bytes()), ~drive,
    ~(s => k => ps => pulse => publish(~X, ~read, s, k, ps, pulse)), ~ask(~X), ~(s => q => external(~X, ~restore, s, q)),
    fuel, H.Host{e, Tr.Tree.none{}, Tr.Tree.none{}}, action))

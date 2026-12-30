# What a request issues: the list of the records that ask, external and publish put into the table
# ================================================================================================

import Base
import ../control.bend as C
import ../storage.bend as M
import ../packet.bend as Q
import ../Model/host.bend as H
import ../Model/bind.bend as B
import ../Model/proofs/host.bend as S
import ../Model/proofs/facts.bend as F
import ../../shared/target.bend as T
import ../../shared/outcome.bend as O
import ../../shared/reach.bend as R
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K

type Put is Data:
  Put{owner: Maybe<&2, Nat>, addr: Nat, size: Nat, body: Maybe<&2, T.Bytes()>}

def Env(-X: Data) -> Data:
  M.Env<X, T.Bytes()>

# what the lemmas on ranges speak of. A request changes the links and the queues too, but no range depends on them
type Core<-X: Data> is Data:
  Core{plan: M.Plan<X, T.Bytes()>, mem: M.Mail<T.Bytes()>}

def Env.core(-X: Data, e: Env(X)) -> Core<X>:
  match e:
    case M.Env{p, _, m, _, _}:
      Core{p, m}

def Core.issued(-X: Data, p: M.Plan<X, T.Bytes()>, i: C.Issued, a: Nat, m: Tr.Tree<Maybe<&2, T.Bytes()>>, body: Maybe<&2, T.Bytes()>) -> Core<X>:
  match i body:
    case C.Issued{t, _} None{}:
      Core{p, M.Mail{t, m}}
    case C.Issued{t, _} Some{bs}:
      Core{p, M.Mail{t, Tn.Tree.nat.add(~T.Bytes(), m, a, bs)}}

def Core.put(-X: Data, c: Core<X>, p: Put) -> Core<X>:
  match c p:
    case Core{plan, M.Mail{+t, m}} Put{o, a, n, body}:
      Core.issued(X, plan, C.Table.issue(t, o, a, n), C.Table.dest(t), m, body)

# the records ps, each of which is allowed, turn c into g
def Grows(-X: Data, ps: List<&2, Put>, -ok: Put -> Data, -c: Core<X>, -g: Core<X>) -> Data:
  match ps:
    case Nil{}:
      {c == g : Core<X>}
    case Con{+p, rest}:
      K.P2(K.P2(Unit, ok(p)), Grows(X, rest, ok, Core.put(X, c, p), g))

def Grown(-X: Data, -ok: Put -> Data, -c: Core<X>, -g: Core<X>) -> Data:
  S.Ex(List<&2, Put>, ps => Grows(X, ps, ok, c, g))

# only private memory
def Lone(p: Put) -> Data:
  match p:
    case Put{None{}, _, _, _}:
      Unit
    case Put{Some{_}, _, _, _}:
      Empty

# private memory, or a range of the slot k that its reply p shows
def Shown(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -k: Nat, -p: H.Pulse<X>, o: Put) -> Data:
  match o:
    case Put{None{}, _, _, _}:
      Unit
    case Put{Some{j}, +a, +n, _}:
      K.P2({j == k : Nat}, F.Pulse.shows(X, read, p, a, n))

def same(-X: Data, -ok: Put -> Data, -m: Core<X>) -> Grown(X, ok, m, m):
  Tuple{Nil{}, {==}}

def more(-X: Data, -ok: Put -> Data, -m: Core<X>, -g: Core<X>, +p: Put, h: K.P2(Unit, ok(p)), r: Grown(X, ok, Core.put(X, m, p), g)) -> Grown(X, ok, m, g):
  match r:
    case Tuple{ps, hs}:
      Tuple{Con{p, ps}, Tuple{h, hs}}

def chain(ps: List<&2, Put>, -X: Data, -ok: Put -> Data, -m: Core<X>, -k: Core<X>, -g: Core<X>, h: Grows(X, ps, ok, m, k), r: Grown(X, ok, k, g)) -> Grown(X, ok, m, g):
  match ps h:
    case Nil{} eq:
      %Equal.sym(Core<X>, m, k, eq) : Grown(X, ok, _, g)
      r
    case Con{+p, rest} Tuple{hp, hs}:
      more(X, ok, m, g, p, hp, chain(rest, X, ok, Core.put(X, m, p), k, g, hs, r))

def then(-X: Data, -ok: Put -> Data, -m: Core<X>, -k: Core<X>, -g: Core<X>, a: Grown(X, ok, m, k), b: Grown(X, ok, k, g)) -> Grown(X, ok, m, g):
  match a:
    case Tuple{ps, hs}:
      chain(ps, X, ok, m, k, g, hs, b)

def lone.shown(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -k: Nat, -q: H.Pulse<X>, p: Put, h: K.P2(Unit, Lone(p))) -> K.P2(Unit, Shown(X, read, k, q, p)):
  match p h:
    case Put{None{}, _, _, _} _:
      Tuple{Unit{}, Unit{}}
    case Put{Some{j}, a, n, b} Tuple{_, no}:
      Empty.absurd(K.P2(Unit, Shown(X, read, k, q, Put{Some{j}, a, n, b})), no)

def shown.go(ps: List<&2, Put>, -X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -k: Nat, -q: H.Pulse<X>, -m: Core<X>, -g: Core<X>, h: Grows(X, ps, Lone, m, g)) -> Grows(X, ps, Shown(X, read, k, q), m, g):
  match ps h:
    case Nil{} eq:
      eq
    case Con{+p, rest} Tuple{hp, hs}:
      Tuple{lone.shown(X, read, k, q, p, hp), shown.go(rest, X, read, k, q, Core.put(X, m, p), g, hs)}

def shown(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -k: Nat, -q: H.Pulse<X>, -m: Core<X>, -g: Core<X>, h: Grown(X, Lone, m, g)) -> Grown(X, Shown(X, read, k, q), m, g):
  match h:
    case Tuple{+ps, hs}:
      Tuple{ps, shown.go(ps, X, read, k, q, m, g, hs)}

# The requests
# ------------

# the state after the response r
def After(-X: Data, r: H.Response<Env(X)>) -> Core<X>:
  match r:
    case H.Response{e, _}:
      Env.core(X, e)

def stored.is(~X: Data, p: M.Plan<X, T.Bytes()>, l: C.Links(), t: C.Table, m: Tr.Tree<Maybe<&2, T.Bytes()>>, rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>, i: C.Issued, body: Maybe<&2, T.Bytes()>) ->
  {Core.issued(X, p, i, C.Table.dest(t), m, body) == After(X, M.stored(~X, ~T.Bytes(), M.Env{p, l, M.Mail{t, m}, rs, seen}, i, body)) : Core<X>}:
  match i body:
    case C.Issued{_, _} None{}:
      {==}
    case C.Issued{_, _} Some{_}:
      {==}

def stored(~X: Data, -ok: Put -> Data, p: M.Plan<X, T.Bytes()>, l: C.Links(), +t: C.Table, m: Tr.Tree<Maybe<&2, T.Bytes()>>, rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>,
  +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, +body: Maybe<&2, T.Bytes()>, h: K.P2(Unit, ok(Put{o, a, n, body}))) ->
  Grown(X, ok, Core{p, M.Mail{t, m}}, After(X, M.stored(~X, ~T.Bytes(), M.Env{p, l, M.Mail{t, m}, rs, seen}, C.Table.issue(t, o, a, n), body))):
  Tuple{Con{Put{o, a, n, body}, Nil{}}, Tuple{h, stored.is(~X, p, l, t, m, rs, seen, C.Table.issue(t, o, a, n), body)}}

def private(~X: Data, e: Env(X), +bs: T.Bytes()) -> Grown(X, Lone, Env.core(X, e), After(X, B.private(~X, e, bs))):
  match e:
    case M.Env{p, l, M.Mail{+t, m}, rs, seen}:
      stored(~X, Lone, p, l, t, m, rs, seen, None{}, 0n, List.length(&2, Word(8n), bs), Some{bs}, Tuple{Unit{}, Unit{}})

def ask(~X: Data, e: Env(X), q: T.Bytes()) -> Grown(X, Lone, Env.core(X, e), After(X, B.ask(~X, e, q))):
  match e:
    case M.Env{p, l, m, Con{x, rs}, seen}:
      private(~X, M.Env{p, l, m, rs, Con{q, seen}}, x)
    case M.Env{p, _, m, Nil{}, _}:
      same(X, Lone, Core{p, m})

# an end of the run changes the answer only
def out.is(~X: Data, r: H.Response<Env(X)>) -> {After(X, r) == After(X, M.terminal.out(~X, ~T.Bytes(), r)) : Core<X>}:
  match r:
    case H.Response{_, H.Answer.region{_}}:
      {==}
    case H.Response{_, H.Answer.ok{}}:
      {==}
    case H.Response{_, H.Answer.links{_}}:
      {==}
    case H.Response{_, H.Answer.bit{_}}:
      {==}
    case H.Response{_, H.Answer.output{_, _}}:
      {==}
    case H.Response{_, H.Answer.lost{}}:
      {==}
    case H.Response{_, H.Answer.halt{_}}:
      {==}
    case H.Response{_, H.Answer.yield{}}:
      {==}
    case H.Response{_, H.Answer.out_of_memory{}}:
      {==}
    case H.Response{_, H.Answer.out_of_stack{}}:
      {==}
    case H.Response{_, H.Answer.refused{}}:
      {==}
    case H.Response{_, H.Answer.no_result{}}:
      {==}
    case H.Response{_, H.Answer.unsupported{}}:
      {==}
    case H.Response{_, H.Answer.trap{}}:
      {==}
    case H.Response{_, H.Answer.not_done{}}:
      {==}

def out(~X: Data, +e: Env(X), +bs: T.Bytes()) -> Grown(X, Lone, Env.core(X, e), After(X, M.terminal.out(~X, ~T.Bytes(), B.private(~X, e, bs)))):
  %out.is(~X, B.private(~X, e, bs)) : Grown(X, Lone, Env.core(X, e), _)
  private(~X, e, bs)

def terminal(~X: Data, +e: Env(X), o: O.Outcome) -> Grown(X, Lone, Env.core(X, e), After(X, B.terminal(~X, e, o))):
  match o:
    case O.Outcome.halt{Nil{}, bs}:
      out(~X, e, bs)
    case O.Outcome.halt{Con{_, _}, _}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.yield{_}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.out_of_memory{}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.out_of_stack{}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.refused{}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.no_result{}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.unsupported{}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.trap{}:
      same(X, Lone, Env.core(X, e))
    case O.Outcome.not_done{}:
      same(X, Lone, Env.core(X, e))

def restored(~X: Data, e: Env(X), o: O.Outcome) -> Grown(X, Lone, Env.core(X, e), After(X, B.restored(~X, e, o))):
  match e o:
    case M.Env{p, l, m, rs, _} O.Outcome.halt{qs, bs}:
      out(~X, M.Env{p, l, m, rs, List.reverse(&2, T.Bytes(), qs)}, bs)
    case M.Env{p, _, m, _, _} O.Outcome.yield{_}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} O.Outcome.out_of_memory{}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} O.Outcome.out_of_stack{}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} O.Outcome.refused{}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} O.Outcome.no_result{}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} O.Outcome.unsupported{}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} O.Outcome.trap{}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} O.Outcome.not_done{}:
      same(X, Lone, Core{p, m})

def picked(~X: Data, e: Env(X), c: Maybe<&2, C.Chosen>) -> Grown(X, Lone, Env.core(X, e), After(X, M.picked(~X, ~T.Bytes(), e, c))):
  match e c:
    case M.Env{p, _, m, _, _} Some{C.Chosen{_, _}}:
      same(X, Lone, Core{p, m})
    case M.Env{p, _, m, _, _} None{}:
      same(X, Lone, Core{p, m})

def external(~X: Data, ~restore: X -> Nat -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, +e: Env(X), +q: H.Request) ->
  Grown(X, Lone, Env.core(X, e), After(X, B.external(~X, ~restore, e, q))):
  match e q:
    case M.Env{M.Plan{a, b, c, d, i, f}, l, m, rs, seen} H.Request.initial{}:
      private(~X, M.Env{M.Plan{a, b, c, d, i, f}, l, m, rs, seen}, i)
    case M.Env{M.Plan{a, b, +x, +fuel, +i, +rs}, l, m, qs, +seen} H.Request.restore{0n}:
      restored(~X, M.Env{M.Plan{a, b, x, fuel, i, rs}, l, m, qs, seen}, restore(x)(fuel)(i)(rs)(List.reverse(&2, T.Bytes(), seen)))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.restore{1n+j}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.links{_}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.decision{_, _}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.start{_}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.step{_, _, _}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.collect{_}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.change{_}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.stop{_}:
      picked(~X, e, C.Links.choose(l, q))
    case M.Env{M.Plan{_, _, _, _, _, _}, +l, m, _, _} H.Request.ask{_}:
      picked(~X, e, C.Links.choose(l, q))

# The records of a reply
# ----------------------

def published(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, e: Env(X), +k: Nat, +x: X, -q: T.Bytes(), +a: Nat, +n: Nat, link: Maybe<&2, R.Reach>, bs: Maybe<&2, T.Bytes()>,
  eq: {read(x)(a)(n) == bs : Maybe<&2, T.Bytes()>}) ->
  Grown(X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e), After(X, B.publish.one(~X, e, k, a, n, link, bs))):
  match e link bs:
    case M.Env{p, l, M.Mail{+t, m}, rs, seen} Some{R.Reach.never{}} Some{+b}:
      stored(~X, Shown(X, read, k, H.Pulse.reply{x, q}), p, l, t, m, rs, seen, None{}, 0n, n, Some{b}, Tuple{Unit{}, Unit{}})
    case M.Env{p, l, M.Mail{+t, m}, rs, seen} Some{R.Reach.between{}} Some{+b}:
      stored(~X, Shown(X, read, k, H.Pulse.reply{x, q}), p, l, t, m, rs, seen, Some{k}, a, n, None{}, Tuple{Unit{}, Tuple{{==}, Tuple{b, eq}}})
    case M.Env{p, l, M.Mail{+t, m}, rs, seen} Some{R.Reach.always{}} Some{+b}:
      stored(~X, Shown(X, read, k, H.Pulse.reply{x, q}), p, l, t, m, rs, seen, Some{k}, a, n, None{}, Tuple{Unit{}, Tuple{{==}, Tuple{b, eq}}})
    case M.Env{p, _, M.Mail{t, m}, _, _} Some{R.Reach.never{}} None{}:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Core{p, M.Mail{t, m}})
    case M.Env{p, _, M.Mail{t, m}, _, _} Some{R.Reach.between{}} None{}:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Core{p, M.Mail{t, m}})
    case M.Env{p, _, M.Mail{t, m}, _, _} Some{R.Reach.always{}} None{}:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Core{p, M.Mail{t, m}})
    case M.Env{p, _, M.Mail{t, m}, _, _} None{} _:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Core{p, M.Mail{t, m}})

def next(~X: Data, -ok: Put -> Data, -m: Core<X>, r: H.Response<Env(X)>, +h: T.Bytes(), -go: Env(X) -> H.Part -> H.Response<Env(X)>, hr: Grown(X, ok, m, After(X, r)),
  hm: @+e: Env(X) -> @+part: H.Part -> Grown(X, ok, Env.core(X, e), After(X, go(e)(part)))) ->
  Grown(X, ok, m, After(X, M.publish.next(~X, ~T.Bytes(), r, h, go))):
  match r:
    case H.Response{+e, H.Answer.region{+site}}:
      then(X, ok, m, Env.core(X, e), After(X, go(e)(H.Part{site, h})), hr, hm(e)(H.Part{site, h}))
    case H.Response{_, H.Answer.ok{}}:
      hr
    case H.Response{_, H.Answer.links{_}}:
      hr
    case H.Response{_, H.Answer.bit{_}}:
      hr
    case H.Response{_, H.Answer.output{_, _}}:
      hr
    case H.Response{_, H.Answer.lost{}}:
      hr
    case H.Response{_, H.Answer.halt{_}}:
      hr
    case H.Response{_, H.Answer.yield{}}:
      hr
    case H.Response{_, H.Answer.out_of_memory{}}:
      hr
    case H.Response{_, H.Answer.out_of_stack{}}:
      hr
    case H.Response{_, H.Answer.refused{}}:
      hr
    case H.Response{_, H.Answer.no_result{}}:
      hr
    case H.Response{_, H.Answer.unsupported{}}:
      hr
    case H.Response{_, H.Answer.trap{}}:
      hr
    case H.Response{_, H.Answer.not_done{}}:
      hr

def link(~X: Data, e: Env(X), +k: Nat, +dest: Nat) -> Maybe<&2, R.Reach>:
  Bool.pick(Maybe<&2, R.Reach>, Nat.is_eq(k, dest), Some{R.Reach.always{}}, M.route(~X, ~T.Bytes(), e, k, dest))

def all(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, entries: List<&2, Q.Entry>, +x: X, -q: T.Bytes(), +e: Env(X), +k: Nat, +head: T.Bytes(), +rev: List<&2, H.Part>) ->
  Grown(X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e), After(X, B.publish.all(~X, ~read, entries, x, e, k, head, rev))):
  match entries:
    case Nil{}:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e))
    case Con{Q.Entry{_, 0n, 0n, Con{a, b}}, tail}:
      all(~X, ~read, tail, x, q, e, k, head, Con{H.Part{H.Range{0n, 0n, 0n, 0n}, Con{a, b}}, rev})
    case Con{Q.Entry{+dest, 0n, 0n, Nil{}}, +tail}:
      next(~X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e), B.publish.one(~X, e, k, 0n, 0n, link(~X, e, k, dest), read(x)(0n)(0n)), Nil{},
        g => part => B.publish.all(~X, ~read, tail, x, g, k, head, Con{part, rev}),
        published(~X, ~read, e, k, x, q, 0n, 0n, link(~X, e, k, dest), read(x)(0n)(0n), {==}), +g => +part => all(~X, ~read, tail, x, q, g, k, head, Con{part, rev}))
    case Con{Q.Entry{+dest, 0n, 1n+(+n), +h}, +tail}:
      next(~X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e), B.publish.one(~X, e, k, 0n, 1n+n, link(~X, e, k, dest), read(x)(0n)(1n+n)), h,
        g => part => B.publish.all(~X, ~read, tail, x, g, k, head, Con{part, rev}),
        published(~X, ~read, e, k, x, q, 0n, 1n+n, link(~X, e, k, dest), read(x)(0n)(1n+n), {==}), +g => +part => all(~X, ~read, tail, x, q, g, k, head, Con{part, rev}))
    case Con{Q.Entry{+dest, 1n+(+a), +n, +h}, +tail}:
      next(~X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e), B.publish.one(~X, e, k, 1n+a, n, link(~X, e, k, dest), read(x)(1n+a)(n)), h,
        g => part => B.publish.all(~X, ~read, tail, x, g, k, head, Con{part, rev}),
        published(~X, ~read, e, k, x, q, 1n+a, n, link(~X, e, k, dest), read(x)(1n+a)(n), {==}), +g => +part => all(~X, ~read, tail, x, q, g, k, head, Con{part, rev}))

def packet(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +x: X, -q: T.Bytes(), +e: Env(X), +k: Nat, p: Maybe<&2, Q.Packet>, port: Maybe<&2, H.Port>) ->
  Grown(X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e), After(X, Maybe.default(&2, H.Response<Env(X)>, Maybe.map(&2, Q.Packet, H.Response<Env(X)>,
    p => B.publish.packet(~X, ~read, x, e, k, p, port), p), H.Response{e, H.Answer.unsupported{}}))):
  match p port:
    case Some{Q.Packet{head, parts}} Some{H.Port.idle{_}}:
      all(~X, ~read, parts, x, q, e, k, head, Nil{})
    case Some{Q.Packet{_, _}} Some{H.Port.running{_}}:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e))
    case Some{Q.Packet{_, _}} None{}:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e))
    case None{} _:
      same(X, Shown(X, read, k, H.Pulse.reply{x, q}), Env.core(X, e))

# LAW: the publication of a pulse adds private memory, and ranges of its own slot that its reply shows
def publish(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +e: Env(X), +k: Nat, +ps: H.Ports(), pulse: H.Pulse<X>) ->
  Grown(X, Shown(X, read, k, pulse), Env.core(X, e), After(X, B.publish(~X, ~read, e, k, ps, pulse))):
  match pulse:
    case H.Pulse.reply{+x, +bs}:
      packet(~X, ~read, x, bs, e, k, Q.Packet.read(bs), Tn.Tree.nat.get(~H.Port, ps, k))
    case H.Pulse.end{+x, +o}:
      shown(X, read, k, H.Pulse.end{x, o}, Env.core(X, e), After(X, B.terminal(~X, e, o)), terminal(~X, e, o))

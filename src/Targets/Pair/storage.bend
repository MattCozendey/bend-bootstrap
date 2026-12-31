import Base
import ./Model/host.bend as H
import ./control.bend as C
import ../shared/reach.bend as R
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn

# X and Y are opaque role and buffer references. Only the host can
# dereference one. No value bytes occur in this program's messages.
type Plan<-X: Data, -Y: Data> is Data:
  Plan{roles: Tr.Tree<Maybe<&2, X>>, routes: C.Routes(), unsent: X, input: Y, replies: List<&2, Y>}

type Mail<-Y: Data> is Data:
  Mail{table: C.Table, private: Tr.Tree<Maybe<&2, Y>>}

type Env<-X: Data, -Y: Data> is Data:
  Env{plan: Plan<X, Y>, net: C.Net, mem: Mail<Y>, queue: List<&2, Y>, seen: List<&2, Y>}

def registry(~X: Data, ~Y: Data, e: Env<X, Y>) -> H.Regions():
  match e:
    case Env{_, _, Mail{t, _}, _, _}: C.Table.live(t)

def route(~X: Data, ~Y: Data, e: Env<X, Y>, a: Nat, b: Nat) -> Maybe<&2, R.Reach>:
  match e:
    case Env{Plan{_, routes, _, _, _}, _, _, _, _}: C.Routes.get(routes, a, b)

# how the slot k gives what it publishes
def gives(~X: Data, ~Y: Data, e: Env<X, Y>, k: Nat) -> R.Reach:
  match e:
    case Env{Plan{_, routes, _, _, _}, _, _, _, _}: C.Routes.gives(routes, k)

def start(~X: Data, ~Y: Data, e: Env<X, Y>, k: Nat) -> Maybe<&2, X>:
  match e:
    case Env{Plan{roles, _, _, _, _}, _, _, _, _}: Tn.Tree.nat.get(~X, roles, k)

def changed(~X: Data, ~Y: Data, e: Env<X, Y>, c: C.Changed) -> Env<X, Y>:
  match e c:
    case Env{p, l, Mail{_, m}, rs, seen} C.Changed{t, drops}:
      Env{p, l, Mail{t, C.Tree.release(~Y, drops, m)}, rs, seen}

def change(~X: Data, ~Y: Data, +e: Env<X, Y>, c: H.Change) -> Maybe<&2, Env<X, Y>>:
  match e:
    case Env{_, _, Mail{t, _}, _, _}: Maybe.map(&2, C.Changed, Env<X, Y>, x => changed(~X, ~Y, e, x), C.Table.change(t, c))

def stored(~X: Data, ~Y: Data, e: Env<X, Y>, i: C.Issued, bs: Maybe<&2, Y>) -> H.Response<Env<X, Y>>:
  match e i bs:
    case Env{p, l, Mail{_, m}, rs, seen} C.Issued{t, r} None{}:
      H.Response{Env{p, l, Mail{t, m}, rs, seen}, H.Answer.region{r}}
    case Env{p, l, Mail{old, m}, rs, seen} C.Issued{t, r} Some{bytes}:
      H.Response{Env{p, l, Mail{t, Tn.Tree.nat.add(~Y, m, C.Table.dest(old), bytes)}, rs, seen}, H.Answer.region{r}}

def publish.next(~X: Data, ~Y: Data, r: H.Response<Env<X, Y>>, head: List<&2, Word(8n)>, more: Env<X, Y> -> H.Part -> H.Response<Env<X, Y>>) -> H.Response<Env<X, Y>>:
  match r:
    case H.Response{e, H.Answer.region{site}}: more(e)(H.Part{site, head})
    case H.Response{e, _}: H.Response{e, H.Answer.unsupported{}}

def terminal.out(~X: Data, ~Y: Data, r: H.Response<Env<X, Y>>) -> H.Response<Env<X, Y>>:
  match r:
    case H.Response{e, H.Answer.region{out}}: H.Response{e, H.Answer.halt{out}}
    case other: other

# the next decision
def decided(~X: Data, ~Y: Data, e: Env<X, Y>, more: Bool -> Env<X, Y> -> H.Response<Env<X, Y>>) -> H.Response<Env<X, Y>>:
  match e:
    case Env{p, C.Net{ls, Nil{}}, m, rs, qs}: more(False{})(Env{p, C.Net{ls, Nil{}}, m, rs, qs})
    case Env{p, C.Net{ls, Con{yes, fate}}, m, rs, qs}: more(yes)(Env{p, C.Net{ls, fate}, m, rs, qs})

def link(~X: Data, ~Y: Data, e: Env<X, Y>, k: Nat) -> Maybe<&2, C.Link>:
  match e:
    case Env{_, C.Net{ls, _}, _, _, _}: Tn.Tree.nat.get(~C.Link, ls, k)

def picked(~X: Data, ~Y: Data, +e: Env<X, Y>, +q: H.Request) -> H.Response<Env<X, Y>>:
  match q:
    case H.Request.links{k}: H.Response{e, C.Link.answer(link(~X, ~Y, e, k), q, False{})}
    case H.Request.decision{+k, _}: decided(~X, ~Y, e, yes => g => H.Response{g, C.Link.answer(link(~X, ~Y, e, k), q, yes)})
    case _: H.Response{e, H.Answer.unsupported{}}

def prepare(~X: Data, ~Y: Data, roles: Tr.Tree<Maybe<&2, X>>, +links: C.Links(), fate: List<&2, Bool>, ordinary: X, i: Y, +rs: List<&2, Y>) -> Env<X, Y>:
  routes = C.Routes.of(links, Tr.Tree.none{})
  Env{Plan{roles, routes, ordinary, i, rs}, C.Net{links, fate}, Mail{C.Table.new(), Tr.Tree.none{}}, rs, Nil{}}

def roles(~X: Data, a: X, b: Maybe<&2, X>) -> Tr.Tree<Maybe<&2, X>>:
  Tn.Tree.nat.set(~Maybe<&2, X>, ~None{}, Tn.Tree.nat.add(~X, Tr.Tree.none{}, 0n, a), 1n, b)

def pair(~X: Data, ~Y: Data, a: X, b: Maybe<&2, X>, l: R.Links, fate: List<&2, Bool>, ordinary: X, i: Y, rs: List<&2, Y>) -> Env<X, Y>:
  prepare(~X, ~Y, roles(~X, a, b), C.Links.pair(l), fate, ordinary, i, rs)

def nested(~X: Data, ~Y: Data, a: X, b: Maybe<&2, X>, c: Maybe<&2, X>, l: R.Links,
  m: R.Links, fate: List<&2, Bool>, ordinary: X, i: Y, rs: List<&2, Y>) -> Env<X, Y>:
  slots = Tn.Tree.nat.set(~Maybe<&2, X>, ~None{}, roles(~X, a, b), 2n, c)
  prepare(~X, ~Y, slots, C.Links.nested(l, m), fate, ordinary, i, rs)

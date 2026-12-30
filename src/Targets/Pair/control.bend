import Base
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn
import ../shared/reach.bend as R
import ./Model/host.bend as H

# The host mirrors this descriptor table. Only opaque addresses cross the boundary.
type Table is Data:
  Table{live: H.Regions(), spare: List<&2, Nat>, next: Nat, stamp: Nat, top: Nat}

# Generation zero denotes the empty retirement marker.
def Table.new() -> Table:
  Table{Tr.Tree.none{}, Nil{}, 0n, 1n, 0n}

def Table.live(t: Table) -> H.Regions():
  match t:
    case Table{live, _, _, _, _}:
      live

def Table.dest(t: Table) -> Nat:
  match t:
    case Table{_, _, _, _, top}:
      top

type Issued is Data:
  Issued{table: Table, site: H.Range}

def Table.reserve(live: H.Regions(), free: List<&2, Nat>, next: Nat, +stamp: Nat, +top: Nat,
  +i: Nat, +owner: Maybe<&2, Nat>, a: Nat, +n: Nat) -> Issued:
  +addr = Bool.pick(Nat, Maybe.is_some(&2, Nat, owner), a, top)
  limit = Bool.pick(Nat, Maybe.is_some(&2, Nat, owner), top, 1n+Nat.add(top, n))
  now = Tn.Tree.nat.add(~H.Backing, live, i, H.Backing{owner, stamp, addr, n})
  Issued{Table{now, free, next, 1n+stamp, limit}, H.Range{i, stamp, 0n, n}}

def Table.issue(t: Table, owner: Maybe<&2, Nat>, a: Nat, n: Nat) -> Issued:
  match t:
    case Table{live, Nil{}, +next, stamp, top}:
      Table.reserve(live, Nil{}, 1n+next, stamp, top, next, owner, a, n)
    case Table{live, Con{i, free}, next, stamp, top}:
      Table.reserve(live, free, next, stamp, top, i, owner, a, n)

# Each published record has one custodian. Further retention is counted in
# the executable pool. Only the last reference reaches this table as a drop.
type Changed is Data:
  Changed{table: Table, local: List<&2, Nat>}

def Table.keep(xs: List<&2, H.Range>, +t: Table) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{r, rs}:
      Maybe.is_some(&2, H.Backing, H.Range.lookup(r, Table.live(t))) && Table.keep(rs, t)

def Changed.drop(c: Changed, +i: Nat, g: Nat, n: Nat, old: Maybe<&2, H.Backing>) -> Maybe<&2, Changed>:
  match c old:
    case Changed{Table{live, free, next, stamp, top}, +ls} Some{H.Backing{owner, version, a, length}}:
      now = Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, i, None{})
      remove = Bool.pick(List<&2, Nat>, Maybe.is_some(&2, Nat, owner), ls, Con{a, ls})
      Bool.pick(Maybe<&2, Changed>, Nat.is_eq(g, version) && Nat.is_eq(n, length),
        Some{Changed{Table{now, Con{i, free}, next, stamp, top}, remove}}, None{})
    case _ None{}:
      None{}

def Changed.apply(xs: List<&2, H.Range>, c: Maybe<&2, Changed>) -> Maybe<&2, Changed>:
  match xs c:
    case Nil{} current:
      current
    case Con{H.Range{+i, g, 0n, n}, rs} Some{Changed{+t, ls}}:
      Changed.apply(rs, Changed.drop(Changed{t, ls}, i, g, n, Tn.Tree.nat.get(~H.Backing, Table.live(t), i)))
    case _ _:
      None{}

def Table.change(+t: Table, c: H.Change) -> Maybe<&2, Changed>:
  match c:
    case H.Change{keep, drop}:
      Bool.pick(Maybe<&2, Changed>, Table.keep(keep, t), Changed.apply(drop, Some{Changed{t, Nil{}}}), None{})

# A table of directed physical links. Consecutive slots are not assumed
# to be connected. A nested link can use the same endpoints as an outer one.
type Link is Data:
  Link{a: Nat, b: Nat, reach: R.Links, policy: H.Policy, waiting: List<&2, H.Waits>}

def Links() -> Data:
  Tr.Tree<Maybe<&2, Link>>

def Link.new(a: Nat, b: Nat, reach: R.Links, policy: H.Policy) -> Link:
  Link{a, b, reach, policy, Nil{}}

def Links.pair(l: R.Links, p: H.Policy) -> Links():
  Tn.Tree.nat.add(~Link, Tr.Tree.none{}, 0n, Link.new(0n, 1n, l, p))

def Links.nested(l: R.Links, p: H.Policy, m: R.Links, q: H.Policy) -> Links():
  Tn.Tree.nat.add(~Link, Links.pair(l, p), 1n, Link.new(1n, 2n, m, q))

def Routes() -> Data:
  Tr.Tree<Maybe<&2, Tr.Tree<Maybe<&2, R.Reach>>>>

def Routes.set(+m: Routes(), +a: Nat, b: Nat, reach: R.Reach) -> Routes():
  +row = Maybe.default(&2, Tr.Tree<Maybe<&2, R.Reach>>, Tn.Tree.nat.get(~Tr.Tree<Maybe<&2, R.Reach>>, m, a), Tr.Tree.none{})
  Tn.Tree.nat.add(~Tr.Tree<Maybe<&2, R.Reach>>, m, a, Tn.Tree.nat.add(~R.Reach, row, b, reach))

def Routes.add(m: Routes(), l: Maybe<&2, Link>) -> Routes():
  match l:
    case Some{Link{+a, +b, R.Links{out, back}, _, _}}:
      Routes.set(Routes.set(m, a, b, out), b, a, back)
    case None{}:
      m

def Routes.of(links: Links(), m: Routes()) -> Routes():
  match links:
    case Tr.Tree.none{}:
      m
    case Tr.Tree.node{l, left, right}:
      Routes.of(right, Routes.of(left, Routes.add(m, l)))

def Routes.get(m: Routes(), a: Nat, b: Nat) -> Maybe<&2, R.Reach>:
  Maybe.bind(&2, Tr.Tree<Maybe<&2, R.Reach>>, R.Reach, Tn.Tree.nat.get(~Tr.Tree<Maybe<&2, R.Reach>>, m, a),
    row => Tn.Tree.nat.get(~R.Reach, row, b))

type Pick is Data:
  Pick{link: Link, answer: H.Answer}

def Waits.head(waiting: List<&2, H.Waits>) -> Maybe<&2, Bool>:
  match waiting:
    case Nil{}:
      None{}
    case Con{H.Waits{lost}, _}:
      Some{lost}

def Link.decide(l: Link, d: H.Decision) -> Pick:
  match l d:
    case Link{a, b, r, H.Policy{+cs, ws, os, ls}, rest} H.Decision.choice{}:
      Pick{Link{a, b, r, H.Policy{H.List.rest(~Bool, cs), ws, os, ls}, rest}, H.Answer.bit{List.head(&2, Bool, cs)}}
    case Link{a, b, r, H.Policy{cs, +ws, os, ls}, _} H.Decision.join{}:
      next = Maybe.default(&2, List<&2, H.Waits>, List.head(&2, List<&2, H.Waits>, ws), Nil{})
      Pick{Link{a, b, r, H.Policy{cs, H.List.rest(~List<&2, H.Waits>, ws), os, ls}, next}, H.Answer.ok{}}
    case Link{a, b, r, p, +rest} H.Decision.wait{}:
      Pick{Link{a, b, r, p, H.List.rest(~H.Waits, rest)}, H.Answer.bit{Waits.head(rest)}}
    case Link{a, b, r, H.Policy{cs, ws, +os, ls}, rest} H.Decision.order{}:
      Pick{Link{a, b, r, H.Policy{cs, ws, H.List.rest(~Bool, os), ls}, rest}, H.Answer.bit{List.head(&2, Bool, os)}}
    case Link{a, b, r, H.Policy{cs, ws, os, +ls}, rest} H.Decision.loss{}:
      Pick{Link{a, b, r, H.Policy{cs, ws, os, H.List.rest(~Bool, ls)}, rest}, H.Answer.bit{List.head(&2, Bool, ls)}}

def Link.reach(l: Link) -> R.Links:
  match l:
    case Link{_, _, r, _, _}:
      r

def Link.pick(l: Maybe<&2, Link>, request: H.Request) -> Maybe<&2, Pick>:
  match l request:
    case Some{+link} H.Request.links{_}:
      Some{Pick{link, H.Answer.links{Link.reach(link)}}}
    case Some{link} H.Request.decision{_, d}:
      Some{Link.decide(link, d)}
    case _ _:
      None{}

type Chosen is Data:
  Chosen{links: Links(), answer: H.Answer}

def Links.with(links: Links(), key: Nat, value: Pick) -> Chosen:
  match value:
    case Pick{l, answer}:
      Chosen{Tn.Tree.nat.add(~Link, links, key, l), answer}

def Links.at(+links: Links(), +key: Nat, q: H.Request) -> Maybe<&2, Chosen>:
  Maybe.map(&2, Pick, Chosen, pair => Links.with(links, key, pair), Link.pick(Tn.Tree.nat.get(~Link, links, key), q))

def Links.choose(t: Links(), +q: H.Request) -> Maybe<&2, Chosen>:
  match q:
    case H.Request.links{k}:
      Links.at(t, k, q)
    case H.Request.decision{k, _}:
      Links.at(t, k, q)
    case _:
      None{}

# Prune an empty path whenever a host reference is released. The values
# passed by the host are references. This never descends into their contents.
def Tree.node(~X: Data, x: Maybe<&2, X>, l: Tr.Tree<Maybe<&2, X>>, r: Tr.Tree<Maybe<&2, X>>) -> Tr.Tree<Maybe<&2, X>>:
  match x l r:
    case None{} Tr.Tree.none{} Tr.Tree.none{}:
      Tr.Tree.none{}
    case here lo hi:
      Tr.Tree.node{here, lo, hi}

def Tree.erase(~X: Data, m: Tr.Tree<Maybe<&2, X>>, index: Nat) -> Tr.Tree<Maybe<&2, X>>:
  match m index:
    case Tr.Tree.none{} _:
      Tr.Tree.none{}
    case Tr.Tree.node{_, l, r} 0n:
      Tree.node(~X, None{}, l, r)
    case Tr.Tree.node{+x, +l, +r} 1n+(+p):
      Bool.pick(Unit -> Tr.Tree<Maybe<&2, X>>, Tn.Nat.is_even(p),
        _ => Tree.node(~X, x, Tree.erase(~X, l, Nat.div(p, 2n)), r),
        _ => Tree.node(~X, x, l, Tree.erase(~X, r, Nat.div(p, 2n))))(Unit{})

def Tree.release(~X: Data, drops: List<&2, Nat>, t: Tr.Tree<Maybe<&2, X>>) -> Tr.Tree<Maybe<&2, X>>:
  match drops:
    case Nil{}:
      t
    case Con{a, rest}:
      Tree.release(~X, rest, Tree.erase(~X, t, a))

# Shutdown stops only the slots which are still running. The host joins
# each unmap before destroying its stores. It ignores the pending answers.
def Ports.cancel(p: Maybe<&2, H.Port>, k: Nat, ps: H.Ports()) -> Maybe<&2, H.Ports()>:
  match p:
    case Some{H.Port.running{_}}:
      H.Ports.stop(ps, k)
    case _:
      Some{ps}

def Ports.walk(xs: H.Ports(), +at: Nat, +by: Nat, state: Maybe<&2, H.Ports()>) -> Maybe<&2, H.Ports()>:
  match xs state:
    case Tr.Tree.none{} final:
      final
    case Tr.Tree.node{p, l, r} Some{ps}:
      +d = Nat.add(by, by)
      Ports.walk(r, Nat.add(at, d), d, Ports.walk(l, Nat.add(at, by), d, Ports.cancel(p, at, ps)))
    case _ None{}:
      None{}

def Ports.stop(+ps: H.Ports()) -> Bool:
  Maybe.is_some(&2, H.Ports(), Ports.walk(ps, 0n, 1n, Some{ps}))

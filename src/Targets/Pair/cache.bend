import Base
import ./commands.bend as D
import ./impl.bend as P
import ./Model/host.bend as H
import ../shared/reach.bend as R
import ../../Shared/leaf.bend as Lf
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn

type Stamp is Data:
  Stamp{k: P.Key(), version: Nat}

def Stamp.matches(k: P.Key(), v: Nat, was: Maybe<&2, Stamp>) -> Bool:
  match was:
    case None{}:
      False{}
    case Some{Stamp{m, w}}:
      Nat.is_eq(P.Key.n(k), P.Key.n(m)) && Nat.is_eq(v, w)

def Seen() -> Data:
  Tr.Tree<Maybe<&2, Stamp>>

type Batch is Data:
  Batch{seen: Seen(), slices: P.Delta()}

def Batch.include(same: Bool, b: Batch, +slot: Nat, +k: P.Key(), +v: Nat, site: H.Range, next: Batch -> Batch) -> Batch:
  match same b:
    case False{} Batch{seen, parts}:
      next(Batch{Tn.Tree.nat.add(~Stamp, seen, slot, Stamp{k, v}),
        P.Delta.plus(parts, Some{Lf.Leaf.one{P.Chunk{slot, k, v, site}}})})
    case _ other:
      other

def Batch.add(t: P.Tree, +label: P.CacheTag, +b: Batch) -> Batch:
  match t b:
    case P.Tree.node{+k, +v, site, x, y} Batch{seen, _}:
      +slot = P.CacheTag.slot(label, k)
      Batch.include(Stamp.matches(k, v, Tn.Tree.nat.get(~Stamp, seen, slot)), b, slot, k, v, site,
        current => Batch.add(y, P.CacheTag.second(label), Batch.add(x, P.CacheTag.first(label), current)))
    case _ _:
      b

type Caches is Data:
  Caches.none{}
  Caches.more{seen: Seen(), tail: Caches}

type Bound is Data:
  Bound{caches: Caches, h: D.Handle}

def Bound.up(seen: Seen(), x: Bound) -> Bound:
  match x:
    case Bound{tail, h}:
      Bound{Caches.more{seen, tail}, h}

def Bound.here(b: Batch, tail: Caches, r: R.Reach, n: Nat, t: P.Tree, hint: P.CacheTag) -> Bound:
  match b:
    case Batch{seen, parts}:
      Bound{Caches.more{seen, tail}, D.Handle{r, n, t, parts, hint}}

def Bound.at(c: Caches, depth: Nat, r: R.Reach, n: Nat, +t: P.Tree, +hint: P.CacheTag) -> Bound:
  match c depth:
    case Caches.none{} 0n:
      Bound.here(Batch.add(t, hint, Batch{Tr.Tree.none{}, None{}}), Caches.none{}, r, n, t, hint)
    case Caches.none{} 1n+k:
      Bound.up(Tr.Tree.none{}, Bound.at(Caches.none{}, k, r, n, t, hint))
    case Caches.more{seen, tail} 0n:
      Bound.here(Batch.add(t, hint, Batch{seen, None{}}), tail, r, n, t, hint)
    case Caches.more{seen, tail} 1n+k:
      Bound.up(seen, Bound.at(tail, k, r, n, t, hint))

def Bound.of(c: Caches, h: D.Handle) -> Bound:
  match h:
    case D.Handle{r, +d, t, _, hint}:
      Bound.at(c, d, r, d, t, hint)

type Input is Data:
  Input{caches: Caches, c: D.Cmd}

def Input.bind(b: Bound, k: P.Key(), submit: Bool) -> Input:
  match b submit:
    case Bound{c, h} True{}:
      Input{c, D.Cmd.submit{k, h}}
    case Bound{c, h} False{}:
      Input{c, D.Cmd.value{k, h}}

def Input.join(a: D.Cmd, i: Input) -> Input:
  match i:
    case Input{c, b}:
      Input{c, D.Cmd.append(a, b)}

def Input.more(i: Input, next: Caches -> Input) -> Input:
  match i:
    case Input{c, a}:
      Input.join(a, next(c))

def Seen.evict(xs: List<&2, P.Eviction>, +seen: Seen()) -> Seen():
  match xs:
    case Nil{}:
      seen
    case Con{P.Eviction{+i, k, v, _}, rest}:
      Seen.evict(rest, Bool.pick(Seen(), Stamp.matches(k, v, Tn.Tree.nat.get(~Stamp, seen, i)),
        Tn.Tree.nat.set(~Maybe<&2, Stamp>, ~None{}, seen, i, None{}), seen))

def Caches.evict(c: Caches, d: Nat, xs: List<&2, P.Eviction>) -> Caches:
  match c d:
    case Caches.none{} _:
      Caches.none{}
    case Caches.more{seen, tail} 0n:
      Caches.more{Seen.evict(xs, seen), tail}
    case Caches.more{seen, tail} 1n+n:
      Caches.more{seen, Caches.evict(tail, n, xs)}

def Input.reserved(take: Bool, i: Input) -> Input:
  match i:
    case Input{cs, c}:
      Input{cs, D.Cmd.reserved{take, c}}

def Input.cleanup(drain: Bool, i: Input) -> Input:
  match drain i:
    case True{} Input{cs, c}:
      Input{cs, D.Cmd.drain{c}}
    case False{} Input{cs, c}:
      Input{cs, D.Cmd.flush{c}}

def Input.of(cmd: D.Cmd, c: Caches) -> Input:
  match cmd:
    case D.Cmd.drain{notes}:
      Input.cleanup(True{}, Input.of(notes, c))
    case D.Cmd.flush{notes}:
      Input.cleanup(False{}, Input.of(notes, c))
    case D.Cmd.reserved{take, body}:
      Input.reserved(take, Input.of(body, c))
    case D.Cmd.evict{+d, +xs}:
      Input{Caches.evict(c, d, xs), D.Cmd.evict{d, xs}}
    case D.Cmd.submit{k, h}:
      Input.bind(Bound.of(c, h), k, True{})
    case D.Cmd.value{k, h}:
      Input.bind(Bound.of(c, h), k, False{})
    case D.Cmd.both{a, b}:
      Input.more(Input.of(a, c), cs => Input.of(b, cs))
    case other:
      Input{c, other}

def Input.command(i: Input) -> D.Cmd:
  match i:
    case Input{_, c}:
      c

def Input.caches(i: Input) -> Caches:
  match i:
    case Input{cs, _}:
      cs

# Only a nonempty delta can introduce a new between-steps restriction.
def Handle.between(h: D.Handle) -> Bool:
  match h:
    case D.Handle{R.Reach.between{}, _, _, Some{_}, _}:
      True{}
    case _:
      False{}

def Cmd.between(c: D.Cmd) -> Bool:
  match c:
    case D.Cmd.reserved{_, body}:
      Cmd.between(body)
    case D.Cmd.submit{_, h}:
      Handle.between(h)
    case D.Cmd.value{_, h}:
      Handle.between(h)
    case D.Cmd.both{a, b}:
      Cmd.between(a) || Cmd.between(b)
    case _:
      False{}

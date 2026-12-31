import Base
import ./Model/host.bend as H
import ./Model/impl.bend as F
import ./impl.bend as P
import ../shared/target.bend as T
import ../shared/reach.bend as R
import ../../Shared/leaf.bend as Lf

type Seal is Data:
  Seal{tree: P.Tree, access: R.Reach}

def Seal.of(h: P.Root) -> Seal:
  match h:
    case P.Root{k, g, r}:
      Seal{P.Graph.public(g, k), r}

type Handle is Data:
  Handle{reach: R.Reach, depth: Nat, root: P.Tree, slices: P.Delta(), label: P.CacheTag}

def Handle.sealed(h: Seal, depth: Nat, hint: P.CacheTag) -> Handle:
  match h:
    case Seal{t, r}:
      Handle{r, depth, t, None{}, hint}

def Handle.of(h: P.Root, depth: Nat, hint: P.CacheTag) -> Handle:
  Handle.sealed(Seal.of(h), depth, hint)

def Handle.outer(h: Handle) -> Handle:
  match h:
    case Handle{r, n, t, _, hint}:
      Handle{r, 1n+n, t, None{}, hint}

type Cmd is Data:
  Cmd.idle{}
  Cmd.begin{i: H.Range}
  Cmd.response{bs: H.Range}
  Cmd.submit{k: P.Key(), arg: Handle}
  Cmd.cancel{k: P.Key()}
  Cmd.left{k: P.Key()}
  Cmd.local{k: P.Key()}
  Cmd.value{k: P.Key(), h: Handle}
  Cmd.drain{notices: Cmd}
  Cmd.flush{notices: Cmd}
  Cmd.taken{k: P.Key()}
  Cmd.evict{depth: Nat, cells: List<&2, P.Eviction>}
  Cmd.both{a: Cmd, b: Cmd}
  Cmd.reserved{take: Bool, input: Cmd}

def Cmd.append(a: Cmd, b: Cmd) -> Cmd:
  match a b:
    case Cmd.idle{} y:
      y
    case x Cmd.idle{}:
      x
    case x y:
      Cmd.both{x, y}

# Prefix one already queued sequence. Fold the incoming tree once.
def Cmd.fold(c: Cmd, prefix: Cmd) -> Cmd:
  match c:
    case Cmd.both{a, b}:
      Cmd.fold(b, Cmd.fold(a, prefix))
    case next:
      Cmd.append(prefix, next)

def Cmd.plus(a: Cmd, b: Cmd) -> Cmd:
  Cmd.fold(b, a)

def Cmd.positive(c: Cmd) -> Bool:
  match c:
    case Cmd.idle{}:
      True{}
    case Cmd.evict{1n+n, _}:
      True{}
    case Cmd.both{a, b}:
      Cmd.positive(a) && Cmd.positive(b)
    case _:
      False{}

def Cmd.notices(c: Cmd) -> Cmd:
  match c:
    case Cmd.taken{k}:
      Cmd.taken{k}
    case Cmd.evict{d, xs}:
      Cmd.evict{d, xs}
    case Cmd.both{a, b}:
      Cmd.append(Cmd.notices(a), Cmd.notices(b))
    case _:
      Cmd.idle{}

def Cmd.outer(c: Cmd) -> Cmd:
  match c:
    case Cmd.value{k, h}:
      Cmd.value{k, Handle.outer(h)}
    case Cmd.evict{1n+n, cells}:
      Cmd.evict{2n+n, cells}
    case Cmd.both{a, b}:
      Cmd.both{Cmd.outer(a), Cmd.outer(b)}
    case other:
      other
# The next actual offer consumes the choice. No-ops between offers do not.
def Cmd.authorize(choice: Maybe<&2, Bool>, c: Cmd) -> Cmd:
  match choice:
    case Some{take}:
      Cmd.reserved{take, c}
    case None{}:
      c

def Cmd.incoming(here: Maybe<&2, Bool>, reply: Cmd, incoming: Cmd) -> Cmd:
  match incoming:
    case Cmd.reserved{outer, c}:
      Cmd.reserved{outer || Maybe.default(&2, Bool, here, False{}), Cmd.plus(reply, Cmd.outer(c))}
    case other:
      Cmd.authorize(here, Cmd.plus(reply, Cmd.outer(other)))

type Hook is Data:
  Hook.more{}
  Hook.pass{}
  Hook.ask{req: H.Range}
  Hook.fork{claimed: Bool, parent: Maybe<&2, P.Key()>, ticket: P.Key(), at: P.Key(), updates: P.Updates()}
  Hook.join{ticket: P.Key()}
  Hook.ready{ticket: P.Key(), at: P.Key(), updates: P.Updates()}
  Hook.release{ticket: P.Key()}
  Hook.retire{results: Bool, updates: P.Updates()}
  Hook.low{}
  Hook.drained{results: P.Updates()}
  Hook.flushed{}
  Hook.disposed{cause: H.Answer}
  Hook.end{o: H.Answer}

# Lengths are in bytes. The receiver retains the addressed block versions.
def Handle.kind(r: R.Reach) -> Nat:
  match r:
    case R.Reach.never{}:
      0n
    case R.Reach.between{}:
      1n
    case R.Reach.always{}:
      2n

# Only control fields are inserted as immediate bytes.
def Header.bytes(xs: T.Bytes(), tail: H.Input) -> H.Input:
  match xs:
    case Nil{}:
      tail
    case Con{b, rest}:
      H.Input.byte{b, Header.bytes(rest, tail)}

def Header.field(n: Nat, tail: H.Input) -> H.Input:
  Header.bytes(F.Field.put(n, Nil{}), tail)

def Header.site(+site: H.Range, r: R.Reach, tail: H.Input) -> H.Input:
  match site r:
    case H.Range{_, _, _, n} R.Reach.never{}:
      Header.field(n, H.Input.copy{site, tail})
    case H.Range{_, _, _, n} _:
      Header.field(n, H.Input.bind{site, tail})

def Slice.image(c: P.Chunk, r: R.Reach, tail: H.Input) -> H.Input:
  match c:
    case P.Chunk{+cell, k, v, site}:
      Header.field(2n, Header.field(cell, Header.field(1n, Header.field(cell, Header.field(P.Key.n(k),
        Header.field(v, Header.site(site, r, tail)))))))

def Slice.join(t: Lf.Leaf<P.Chunk>, +r: R.Reach, tail: H.Input) -> H.Input:
  match t:
    case Lf.Leaf.one{c}:
      Slice.image(c, r, tail)
    case Lf.Leaf.two{a, b}:
      Slice.join(a, r, Slice.join(b, r, tail))

def Slice.stream(s: P.Delta(), r: R.Reach, tail: H.Input) -> H.Input:
  match s:
    case None{}:
      Header.field(0n, tail)
    case Some{t}:
      Slice.join(t, r, Header.field(0n, tail))

def Handle.put(h: Handle, tail: H.Input) -> H.Input:
  match h:
    case Handle{+r, depth, P.Tree.node{+k, v, _, _, _}, slices, hint}:
      Header.field(P.Key.n(k), Header.field(v, Header.field(depth, Header.field(P.CacheTag.slot(hint, k),
        Header.field(Handle.kind(r), Slice.stream(slices, r, tail))))))
    case Handle{_, _, P.Tree.empty{}, _, _}:
      H.Input.end{}

def Receipt.put(xs: List<&2, P.Eviction>, tail: H.Input) -> H.Input:
  match xs:
    case Nil{}:
      tail
    case Con{P.Eviction{i, k, v, _}, rest}:
      Header.field(i, Header.field(P.Key.n(k), Header.field(v, Receipt.put(rest, tail))))

def Cmd.put(c: Cmd, tail: H.Input) -> H.Input:
  match c:
    case Cmd.idle{}:
      tail
    case Cmd.begin{i}:
      Header.field(1n, Header.site(i, R.Reach.never{}, tail))
    case Cmd.response{bs}:
      Header.field(2n, Header.site(bs, R.Reach.never{}, tail))
    case Cmd.submit{k, h}:
      Header.field(3n, Header.field(P.Key.n(k), Handle.put(h, tail)))
    case Cmd.cancel{k}:
      Header.field(4n, Header.field(P.Key.n(k), tail))
    case Cmd.left{k}:
      Header.field(5n, Header.field(P.Key.n(k), tail))
    case Cmd.local{k}:
      Header.field(6n, Header.field(P.Key.n(k), tail))
    case Cmd.value{k, h}:
      Header.field(7n, Header.field(P.Key.n(k), Handle.put(h, tail)))
    case Cmd.drain{notes}:
      Cmd.put(notes, Header.field(8n, tail))
    case Cmd.flush{notes}:
      Cmd.put(notes, Header.field(13n, tail))
    case Cmd.evict{d, +xs}:
      Header.field(9n, Header.field(d, Header.field(List.length(&2, P.Eviction, xs), Receipt.put(xs, tail))))
    case Cmd.taken{k}:
      Header.field(10n, Header.field(P.Key.n(k), tail))
    case Cmd.both{a, b}:
      Cmd.put(a, Cmd.put(b, tail))
    case Cmd.reserved{take, body}:
      Header.field(Bool.pick(Nat, take, 11n, 12n), Cmd.put(body, tail))

def Cmd.image(c: Cmd) -> H.Input:
  Cmd.put(c, Header.field(0n, H.Input.end{}))

# The control block and all operation headers must end exactly at a field boundary.
def Hook.bad() -> Hook:
  Hook.end{H.Answer.unsupported{}}

def Hook.key(bs: T.Bytes()) -> Maybe<&2, P.KeyTail>:
  P.Key.read(F.Field.read(bs))

def Hook.batch(tag: Nat, ticket: P.Key(), at: P.Key(), tail: Maybe<&2, P.KeyTail>, updates: Maybe<&2, P.Updates()>) -> Hook:
  match tag tail updates:
    case 2n None{} Some{us}:
      Hook.fork{False{}, None{}, ticket, at, us}
    case 4n None{} Some{us}:
      Hook.ready{ticket, at, us}
    case 9n Some{P.KeyTail{p, Nil{}}} Some{us}:
      Hook.fork{False{}, Some{p}, ticket, at, us}
    case _ _ _:
      Hook.bad()

def Hook.args(tag: Nat, ticket: P.Key(), f: Maybe<&2, P.KeyTail>, parts: List<&2, H.Part>) -> Hook:
  match f:
    case Some{P.KeyTail{at, Nil{}}}:
      Hook.batch(tag, ticket, at, None{}, P.Updates.read(parts))
    case Some{P.KeyTail{at, Con{b, rest}}}:
      Bool.pick(Hook, Nat.is_eq(tag, 9n), Hook.batch(9n, ticket, at, Hook.key(Con{b, rest}), P.Updates.read(parts)), Hook.bad())
    case None{}:
      Hook.bad()

def Hook.ticket(tag: Nat, f: Maybe<&2, P.KeyTail>, parts: List<&2, H.Part>) -> Hook:
  match tag f parts:
    case 3n Some{P.KeyTail{k, Nil{}}} Nil{}:
      Hook.join{k}
    case 6n Some{P.KeyTail{k, Nil{}}} Nil{}:
      Hook.release{k}
    case t Some{P.KeyTail{k, bs}} xs:
      Hook.args(t, k, Hook.key(bs), xs)
    case _ None{} _:
      Hook.bad()

def Hook.release_all(tag: Nat, us: Maybe<&2, P.Updates()>) -> Hook:
  match tag us:
    case 13n Some{+xs}:
      Bool.pick(Hook, P.Updates.empty(xs), Hook.drained{xs}, Hook.bad())
    case t Some{Con{+u, +xs}}:
      Bool.pick(Hook, P.Updates.empty(Con{u, xs}), Hook.retire{Nat.is_eq(t, 11n), Con{u, xs}}, Hook.bad())
    case _ _:
      Hook.bad()

def Hook.header(f: Maybe<&2, F.Field>, parts: List<&2, H.Part>) -> Hook:
  match f parts:
    case Some{F.Field{0n, Nil{}}} Con{H.Part{site, Nil{}}, Nil{}}:
      Hook.ask{site}
    case Some{F.Field{7n, Nil{}}} Nil{}:
      Hook.more{}
    case Some{F.Field{10n, Nil{}}} xs:
      Hook.release_all(10n, P.Updates.read(xs))
    case Some{F.Field{11n, Nil{}}} xs:
      Hook.release_all(11n, P.Updates.read(xs))
    case Some{F.Field{12n, Nil{}}} Nil{}:
      Hook.low{}
    case Some{F.Field{13n, Nil{}}} xs:
      Hook.release_all(13n, P.Updates.read(xs))
    case Some{F.Field{14n, Nil{}}} Nil{}:
      Hook.pass{}
    case Some{F.Field{15n, Nil{}}} Nil{}:
      Hook.flushed{}
    case Some{F.Field{tag, bs}} xs:
      Hook.ticket(tag, Hook.key(bs), xs)
    case None{} _:
      Hook.bad()

def Hook.of(a: H.Answer) -> Hook:
  match a:
    case H.Answer.output{head, parts}:
      Hook.header(F.Field.read(head), parts)
    case end:
      Hook.end{end}

# What the host of a pair keeps: the words for the lemmas on views, ports, results and wrong ends
# ==============================================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S

# Ports
# -----

def Pins.readers(pins: List<&2, H.Pin>, +o: Nat) -> Nat:
  match pins:
    case Nil{}:
      0n
    case Con{H.Pin{j, _, _, True{}}, rest}:
      Nat.add(Bool.pick(Nat, Nat.is_eq(j, o), 1n, 0n), Pins.readers(rest, o))
    case Con{H.Pin{_, _, _, False{}}, rest}:
      Pins.readers(rest, o)

def Port.readers(p: S.MP(), +o: Nat) -> Nat:
  match p:
    case Some{H.Port.running{pins}}:
      Pins.readers(pins, o)
    case _:
      0n

# the number of the between-views on o, of all running ports
def Ports.readers(ps: H.Ports(), +o: Nat) -> Nat:
  match ps:
    case Tr.Tree.none{}:
      0n
    case Tr.Tree.node{p, l, r}:
      Nat.add(Port.readers(p, o), Nat.add(Ports.readers(l, o), Ports.readers(r, o)))

# the port p of a slot counts its n readers. A slot that runs, or that is not open, has none
def Port.counts(p: S.MP(), +n: Nat) -> Data:
  match p:
    case Some{H.Port.idle{c}}:
      {c == n : Nat}
    case _:
      {0n == n : Nat}

# Views
# -----

def In(-A: Data, +x: A, xs: List<&2, A>) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{y, rest}:
      S.Any({x == y : A}, In(A, x, rest))

# a slice that runs has a view of the bytes from a to a + n of the slot o
def Pinned(+ps: H.Ports(), +o: Nat, +a: Nat, +n: Nat) -> Data:
  S.Ex(Nat, k => S.Ex(List<&2, H.Pin>, pins => S.Ex(Bool, w => K.P2({S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, In(H.Pin, H.Pin{o, a, n, w}, pins)))))

# a range of the table or a view keeps these bytes
def Held(+t: H.Regions(), +ps: H.Ports(), +o: Nat, +a: Nat, +n: Nat) -> Data:
  S.Any(S.Named(t, Some{o}, a, n), Pinned(ps, o, a, n))

# the bytes of b in the host
def Host.at(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, h: H.Host<E, X>, b: H.Backing) -> Maybe<&2, T.Bytes()>:
  match h b:
    case H.Host{e, _, xs} H.Backing{o, _, a, n}:
      H.Host.read(~X, xs, read, local(e), o, a, n)

# the machine of the slot o is stopped
def Gone(~X: Data, +xs: S.Actors(X), o: Maybe<&2, Nat>) -> Data:
  match o:
    case Some{k}:
      {S.actor(~X, xs, k) == None{} : Maybe<&2, H.Actor<X>>}
    case None{}:
      Empty

def Backing.owner(b: H.Backing) -> Maybe<&2, Nat>:
  match b:
    case H.Backing{o, _, _, _}:
      o

# each state from h on finds r at b
def Finds(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, qs: List<&2, H.Request>, +r: H.Range, +b: H.Backing) -> Data:
  match qs:
    case Nil{}:
      {H.Range.lookup(r, registry(S.Host.env(E, X, h))) == Some{b} : Maybe<&2, H.Backing>}
    case Con{+q, +before}:
      K.P2({H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, Con{q, before})))) == Some{b} : Maybe<&2, H.Backing>}, Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before, r, b))

def collects(qs: List<&2, H.Request>, +k: Nat) -> Bool:
  match qs:
    case Nil{}:
      False{}
    case Con{q, rest}:
      Bool.or(S.Request.is_collect(q, k), collects(rest, k))

def stops(qs: List<&2, H.Request>, +k: Nat) -> Bool:
  match qs:
    case Nil{}:
      False{}
    case Con{q, rest}:
      Bool.or(S.Request.is_stop(q, k), stops(rest, k))

# the owner of private bytes is never stopped
def owner_stops(+qs: List<&2, H.Request>, o: Maybe<&2, Nat>) -> Bool:
  match o:
    case Some{+k}:
      stops(qs, k)
    case None{}:
      False{}

# what a name finds in t, it finds in u
def Names(+t: H.Regions(), +u: H.Regions()) -> Type:
  @+r: H.Range -> @+b: H.Backing -> {H.Range.lookup(r, t) == Some{b} : Maybe<&2, H.Backing>} -> {H.Range.lookup(r, u) == Some{b} : Maybe<&2, H.Backing>}

# What the lemmas need from an adapter and a session
# --------------------------------------------------

# Sized is what an adapter knows of each machine that a run comes to, for example that a memory has whole pages. It holds at the start, and each slice that gives a reply keeps it.
# Fine is in Table.keeps below: the plan of another environment could hold a machine that is not Sized.
# Owed by: start of each adapter
def Start.sized(-E: Data, -X: Data, -start: E -> Nat -> Maybe<&2, X>, -Sized: X -> Data, -Fine: E -> Data) -> Type:
  @+e: E -> @+k: Nat -> @+x: X -> Fine(e) -> {start(e)(k) == Some{x} : Maybe<&2, X>} -> Sized(x)

# Owed by: drive of each adapter
def Drive.sized(-E: Data, -X: Data, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, -Sized: X -> Data) -> Type:
  @+e: E -> @+k: Nat -> @+t: H.Regions() -> @+ps: H.Ports() -> @+w: Bool -> @+x: X -> @+i: T.Bytes() -> @+y: X -> @+q: T.Bytes() ->
    Sized(x) -> {drive(e)(k)(H.Live{k, t, ps})(w)(x)(i) == Some{H.Pulse.reply{y, q}} : Maybe<&2, H.Pulse<X>>} -> Sized(y)

# A slice that gives a reply did not write where Live.safe is false. An empty range counts, too: the memory does not get shorter.
# A slice gives back only the machine of its own slot, so it cannot change another memory.
# Owed by: drive and read of each adapter
def Drive.keeps(-E: Data, -X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, -Sized: X -> Data) -> Type:
  @+e: E -> @+k: Nat -> @+t: H.Regions() -> @+ps: H.Ports() -> @+w: Bool -> @+x: X -> @+i: T.Bytes() -> @+y: X -> @+q: T.Bytes() -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() ->
    Sized(x) ->
    {drive(e)(k)(H.Live{k, t, ps})(w)(x)(i) == Some{H.Pulse.reply{y, q}} : Maybe<&2, H.Pulse<X>>} ->
    (@+j: Nat -> {Nat.is_lt(j, n) == True{} : Bool} -> {H.Live.safe(H.Live{k, t, ps}, Nat.add(a, j), 1n) == False{} : Bool}) ->
    {read(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>}

# each machine that an actor holds is Sized: the one it goes on from, the one in a reply that waits, and the one of an ended slot, which is still read
# The state in a Pulse.end that waits is not here: the host never reads it. The ended slot keeps the state from before that slice.
def Actor.sized(~X: Data, ~Sized: X -> Data, m: Maybe<&2, H.Actor<X>>) -> Data:
  match m:
    case Some{H.Actor{x, Some{H.Pulse.reply{y, _}}}}:
      K.P2(Sized(x), Sized(y))
    case Some{H.Actor{x, _}}:
      Sized(x)
    case Some{H.Actor.ended{x}}:
      Sized(x)
    case None{}:
      Unit

# the machine has these bytes after a slice that it can go on from
def Pulse.shows(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, p: H.Pulse<X>, +a: Nat, +n: Nat) -> Data:
  match p:
    case H.Pulse.reply{x, _}:
      S.Ex(T.Bytes(), bs => {read(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>})
    case H.Pulse.end{_, _}:
      Empty

# The bytes that a request may add to the table: private ones, and at the collect of a reply those that the machine of this slot has now. A lost machine adds none of its own
def Moved.adds(-E: Data, -X: Data, -registry: E -> H.Regions(), -change: E -> H.Change -> Maybe<&2, E>, -route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -start: E -> Nat -> Maybe<&2, X>, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, -publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, -ask: E -> T.Bytes() -> H.Response<E>, -external: E -> H.Request -> H.Response<E>, -e: E, -g: E, m: S.Moved<E, X, change, publish, ask, external, e, g>, o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  match m o:
    case S.Moved.change{_, _} _:
      Empty
    case S.Moved.ask{_, _, _} None{}:
      Unit
    case S.Moved.ask{_, _, _} Some{_}:
      Empty
    case S.Moved.other{_, _, _} None{}:
      Unit
    case S.Moved.other{_, _, _} Some{_}:
      Empty
    case S.Moved.publish{_, _, _, _, _} None{}:
      Unit
    case S.Moved.publish{k, _, p, w, _} Some{j}:
      K.P2({j == k : Nat}, K.P2({S.Answer.is_lost(w) == False{} : Bool}, Pulse.shows(X, read, p, a, n)))

# Fine is what the session knows of each table that a run comes to. It holds at the start, and each request keeps it.
# Owed by: change, ask, external and publish
def Table.keeps(-E: Data, -X: Data, -registry: E -> H.Regions(), -change: E -> H.Change -> Maybe<&2, E>, -route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -start: E -> Nat -> Maybe<&2, X>, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, -publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, -ask: E -> T.Bytes() -> H.Response<E>, -external: E -> H.Request -> H.Response<E>, -Fine: E -> Data) -> Type:
  @+e: E -> @+g: E -> @+m: S.Moved<E, X, change, publish, ask, external, e, g> -> Fine(e) -> Fine(g)

# Each range of the table after a request is one from before, or a new one.
# Owed by: change (it only keeps and drops), ask and external (they add private ranges only), publish (it adds ranges of the slot that it is for)
def Table.back(-E: Data, -X: Data, -registry: E -> H.Regions(), -change: E -> H.Change -> Maybe<&2, E>, -route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -start: E -> Nat -> Maybe<&2, X>, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, -publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, -ask: E -> T.Bytes() -> H.Response<E>, -external: E -> H.Request -> H.Response<E>, -Fine: E -> Data) -> Type:
  @+e: E -> @+g: E -> @+m: S.Moved<E, X, change, publish, ask, external, e, g> -> Fine(e) -> @+o: Maybe<&2, Nat> -> @+a: Nat -> @+n: Nat ->
    S.Named(registry(g), o, a, n) -> S.Any(S.Named(registry(e), o, a, n), Moved.adds(E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m, o, a, n))

# A name never moves to another place: what a name finds after a change, it found before.
# Owed by: change (it only keeps and drops)
def Change.names(-E: Data, -registry: E -> H.Regions(), -change: E -> H.Change -> Maybe<&2, E>, -Fine: E -> Data) -> Type:
  @+e: E -> @+g: E -> Fine(e) -> @+c: S.Ex(H.Change, d => {change(e)(d) == Some{g} : Maybe<&2, E>}) -> Names(registry(g), registry(e))

# Private bytes with a range before and after a request are the same.
# Owed by: local, for each request that writes private memory
def Private.stays(-E: Data, -X: Data, -registry: E -> H.Regions(), -change: E -> H.Change -> Maybe<&2, E>, -route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -start: E -> Nat -> Maybe<&2, X>, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, -publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, -ask: E -> T.Bytes() -> H.Response<E>, -external: E -> H.Request -> H.Response<E>, -Fine: E -> Data) -> Type:
  @+e: E -> @+g: E -> @+m: S.Moved<E, X, change, publish, ask, external, e, g> -> Fine(e) -> @+a: Nat -> @+n: Nat ->
    S.Named(registry(e), None{}, a, n) -> S.Named(registry(g), None{}, a, n) -> {local(g)(a)(n) == local(e)(a)(n) : Maybe<&2, T.Bytes()>}

# The first table has no range of a machine.
# Owed by: the start of the session
def Table.clean(+t: H.Regions()) -> Type:
  @+o: Nat -> @+a: Nat -> @+n: Nat -> S.Named(t, Some{o}, a, n) -> Empty

# The same for each first state, where First is what the session knows of it
def First.clean(-E: Data, -registry: E -> H.Regions(), -First: E -> Data) -> Type:
  @+e: E -> First(e) -> Table.clean(registry(e))

# The input of a launch
# ---------------------

def Input.join(a: Maybe<&2, T.Bytes()>, b: Maybe<&2, T.Bytes()>) -> Maybe<&2, T.Bytes()>:
  match a b:
    case Some{x} Some{y}:
      Some{List.append(&2, Word(8n), x, y)}
    case _ _:
      None{}

def Range.reads(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, e: E, xs: S.Actors(X), b: Maybe<&2, H.Backing>) -> Maybe<&2, T.Bytes()>:
  match b:
    case Some{H.Backing{o, _, a, n}}:
      H.Host.read(~X, xs, read, local(e), o, a, n)
    case None{}:
      None{}

# the bytes of the input, each range read where it is now
def Input.reads(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +e: E, +xs: S.Actors(X), +t: H.Regions(), i: H.Input) -> Maybe<&2, T.Bytes()>:
  match i:
    case H.Input.end{}:
      Some{Nil{}}
    case H.Input.byte{b, tail}:
      Input.join(Some{[b]}, Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail))
    case H.Input.bind{r, tail}:
      Input.join(Range.reads(~E, ~X, ~read, ~local, e, xs, H.Range.lookup(r, t)), Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail))
    case H.Input.copy{r, tail}:
      Input.join(Range.reads(~E, ~X, ~read, ~local, e, xs, H.Range.lookup(r, t)), Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail))

# the ranges that the input binds, in their order
def Input.binds(+t: H.Regions(), i: H.Input) -> List<&2, Maybe<&2, H.Backing>>:
  match i:
    case H.Input.end{}:
      Nil{}
    case H.Input.byte{_, tail}:
      Input.binds(t, tail)
    case H.Input.copy{_, tail}:
      Input.binds(t, tail)
    case H.Input.bind{r, tail}:
      Con{H.Range.lookup(r, t), Input.binds(t, tail)}

# the views pins are of the ranges bs
def Pins.are(pins: List<&2, H.Pin>, bs: List<&2, Maybe<&2, H.Backing>>) -> Data:
  match pins bs:
    case Nil{} Nil{}:
      Unit
    case Con{H.Pin{+o, +a, +n, _}, rest} Con{+b, more}:
      K.P2(S.Ex(Nat, v => {b == Some{H.Backing{Some{o}, v, a, n}} : Maybe<&2, H.Backing>}), Pins.are(rest, more))
    case _ _:
      Empty

# Results that wait
# -----------------

# the host h, where the result p of the slot k waits
def Host.waits(~E: Data, ~X: Data, h: H.Host<E, X>, k: Nat, x: X, p: H.Pulse<X>) -> H.Host<E, X>:
  match h:
    case H.Host{e, ps, xs}:
      H.Host{e, ps, Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor{x, Some{p}})}

def Response.waits(~E: Data, ~X: Data, r: H.Response<H.Host<E, X>>, k: Nat, x: X, p: H.Pulse<X>) -> H.Response<H.Host<E, X>>:
  match r:
    case H.Response{h, a}:
      H.Response{Host.waits(~E, ~X, h, k, x, p), a}

def Outcome.answer(o: Oc.Outcome) -> H.Answer:
  match o:
    case Oc.Outcome.trap{}:
      H.Answer.trap{}
    case Oc.Outcome.not_done{}:
      H.Answer.not_done{}
    case Oc.Outcome.no_result{}:
      H.Answer.no_result{}
    case _:
      H.Answer.unsupported{}

def Range.kept(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +qs: List<&2, H.Request>, +r: H.Range) -> Data:
  S.Ex(H.Backing, b => S.Ex(T.Bytes(), bs => K.P2(Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, r, b), K.P2({Host.at(~E, ~X, ~read, ~local, h, b) == Some{bs} : Maybe<&2, T.Bytes()>}, {owner_stops(qs, Backing.owner(b)) == False{} : Bool}))))

# Each range of the input was in the table at each state since h, its owner was not stopped, and at h it could be read
def Input.kept(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +qs: List<&2, H.Request>, i: H.Input) -> Data:
  match i:
    case H.Input.end{}:
      Unit
    case H.Input.byte{_, tail}:
      Input.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, tail)
    case H.Input.bind{+r, tail}:
      K.P2(Range.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, r), Input.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, tail))
    case H.Input.copy{+r, tail}:
      K.P2(Range.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, r), Input.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, tail))

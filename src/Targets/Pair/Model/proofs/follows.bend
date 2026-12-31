# Proof of the law of follows.bend: one induction on the number of requests
import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ../raw.bend as Raw
import ../follows.bend as F

def first.asks(ss: List<&2, F.Said>) -> Bool:
  match ss:
    case Con{F.Said.asks{_}, _}: True{}
    case _: False{}

def first.request(ss: List<&2, F.Said>) -> T.Bytes():
  match ss:
    case Con{F.Said.asks{q}, _}: q
    case _: Nil{}

def first.end(ss: List<&2, F.Said>) -> Oc.Outcome:
  match ss:
    case Con{F.Said.ends{o}, _}: o
    case _: Oc.Outcome.not_done{}

def others(ss: List<&2, F.Said>) -> List<&2, F.Said>:
  match ss:
    case Con{_, rest}: rest
    case Nil{}: Nil{}

# the end of a run does not look into the state of the coordinator
def end.same(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>,
  fuel: Nat, +p: Raw.Raw.Plan<X>, -h: Raw.Raw.Host<X>, -c: C, -d: D, o: Oc.Outcome) ->
  {Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, fuel, p, h, H.Pulse.end{c, o})
    == Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, p, h, H.Pulse.end{d, o}) : Oc.Outcome}:
  match fuel o:
    case 0n Oc.Outcome.halt{rs, bs}: {==}
    case 0n Oc.Outcome.yield{rs}: {==}
    case 0n Oc.Outcome.out_of_memory{}: {==}
    case 0n Oc.Outcome.out_of_stack{}: {==}
    case 0n Oc.Outcome.refused{}: {==}
    case 0n Oc.Outcome.no_result{}: {==}
    case 0n Oc.Outcome.unsupported{}: {==}
    case 0n Oc.Outcome.trap{}: {==}
    case 0n Oc.Outcome.not_done{}: {==}
    case 1n+_ Oc.Outcome.halt{rs, bs}: {==}
    case 1n+_ Oc.Outcome.yield{rs}: {==}
    case 1n+_ Oc.Outcome.out_of_memory{}: {==}
    case 1n+_ Oc.Outcome.out_of_stack{}: {==}
    case 1n+_ Oc.Outcome.refused{}: {==}
    case 1n+_ Oc.Outcome.no_result{}: {==}
    case 1n+_ Oc.Outcome.unsupported{}: {==}
    case 1n+_ Oc.Outcome.trap{}: {==}
    case 1n+_ Oc.Outcome.not_done{}: {==}

# one request, when what follows it is the same for each host that it leaves
def turn.same(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>,
  +left: Nat, +p: Raw.Raw.Plan<X>, +c: C, +d: D, w: Maybe<&2, Raw.Raw.Host<X>>,
  e: {F.talk(~C, ~next, F.heard.turn(~X, w, g => a => F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, left, p, g, other(d)(a))), c)
    == F.talk(~D, ~other, F.heard.turn(~X, w, g => a => F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, left, p, g, other(d)(a))), d) : List<&2, F.Said>},
  more: @+g: Raw.Raw.Host<X> -> @+t: H.Pulse<C> -> @+u: H.Pulse<D> ->
    {F.said(~C, t, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, left, p, g, u), k)) == F.said(~D, u, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, left, p, g, u), k)) : List<&2, F.Said>} ->
    {Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, left, p, g, t) == Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, left, p, g, u) : Oc.Outcome}) ->
  {Raw.Raw.turn(~X, w, g => a => Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, left, p, g, next(c)(a)))
    == Raw.Raw.turn(~X, w, g => a => Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, left, p, g, other(d)(a))) : Oc.Outcome}:
  match w:
    case None{}: {==}
    case Some{Raw.Raw.Host{+ss, +m, +top, +i, +qs, +vs, +out}}:
      more(Raw.Raw.Host{ss, m, top, i, qs, vs, Nil{}}, next(c)(Raw.Raw.write(out)), other(d)(Raw.Raw.write(out)), e)

def loop.same(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>,
  +fuel: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, t: H.Pulse<C>, u: H.Pulse<D>,
  +e: {F.said(~C, t, c => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, p, h, u), c))
    == F.said(~D, u, d => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, p, h, u), d)) : List<&2, F.Said>}) ->
  {Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, fuel, p, h, t) == Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, p, h, u) : Oc.Outcome}:
  match fuel t u:
    case 0n H.Pulse.reply{+c, +q} H.Pulse.end{+d, +l}:
      K.ft({Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 0n, p, h, H.Pulse.reply{c, q}) == Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.end{d, l}) : Oc.Outcome}, Equal.cong(List<&2, F.Said>, Bool, ss => first.asks(ss), F.said(~C, H.Pulse.reply{c, q}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.end{d, l}), k)), F.said(~D, H.Pulse.end{d, l}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.end{d, l}), k)), e))
    case 0n H.Pulse.end{+c, +o} H.Pulse.reply{+d, +r}:
      K.ff({Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 0n, p, h, H.Pulse.end{c, o}) == Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.reply{d, r}) : Oc.Outcome}, Equal.cong(List<&2, F.Said>, Bool, ss => first.asks(ss), F.said(~C, H.Pulse.end{c, o}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.reply{d, r}), k)), F.said(~D, H.Pulse.reply{d, r}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.reply{d, r}), k)), e))
    case 0n H.Pulse.end{+c, +o} H.Pulse.end{+d, +l}:
      Equal.trans(Oc.Outcome, Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 0n, p, h, H.Pulse.end{c, o}), Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 0n, p, h, H.Pulse.end{c, l}), Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.end{d, l}),
        Equal.cong(Oc.Outcome, Oc.Outcome, x => Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 0n, p, h, H.Pulse.end{c, x}), o, l,
          Equal.cong(List<&2, F.Said>, Oc.Outcome, ss => first.end(ss), F.said(~C, H.Pulse.end{c, o}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.end{d, l}), k)), F.said(~D, H.Pulse.end{d, l}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 0n, p, h, H.Pulse.end{d, l}), k)), e)),
        end.same(~X, ~drive, ~read, ~replay, ~C, ~next, ~D, ~other, 0n, p, h, c, d, l))
    case 1n++left H.Pulse.reply{+c, +q} H.Pulse.end{+d, +l}:
      K.ft({Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.reply{c, q}) == Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.end{d, l}) : Oc.Outcome}, Equal.cong(List<&2, F.Said>, Bool, ss => first.asks(ss), F.said(~C, H.Pulse.reply{c, q}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.end{d, l}), k)), F.said(~D, H.Pulse.end{d, l}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.end{d, l}), k)), e))
    case 1n++left H.Pulse.end{+c, +o} H.Pulse.reply{+d, +r}:
      K.ff({Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.end{c, o}) == Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}) : Oc.Outcome}, Equal.cong(List<&2, F.Said>, Bool, ss => first.asks(ss), F.said(~C, H.Pulse.end{c, o}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}), k)), F.said(~D, H.Pulse.reply{d, r}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}), k)), e))
    case 1n++left H.Pulse.end{+c, +o} H.Pulse.end{+d, +l}:
      Equal.trans(Oc.Outcome, Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.end{c, o}), Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.end{c, l}), Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.end{d, l}),
        Equal.cong(Oc.Outcome, Oc.Outcome, x => Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.end{c, x}), o, l,
          Equal.cong(List<&2, F.Said>, Oc.Outcome, ss => first.end(ss), F.said(~C, H.Pulse.end{c, o}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.end{d, l}), k)), F.said(~D, H.Pulse.end{d, l}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.end{d, l}), k)), e)),
        end.same(~X, ~drive, ~read, ~replay, ~C, ~next, ~D, ~other, 1n+left, p, h, c, d, l))
    case 0n H.Pulse.reply{_, _} H.Pulse.reply{_, _}: {==}
    case 1n++left H.Pulse.reply{+c, +q} H.Pulse.reply{+d, +r}:
      Equal.trans(Oc.Outcome, Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.reply{c, q}), Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.reply{c, r}), Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}),
        Equal.cong(T.Bytes(), Oc.Outcome, x => Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, 1n+left, p, h, H.Pulse.reply{c, x}), q, r,
          Equal.cong(List<&2, F.Said>, T.Bytes(), ss => first.request(ss), F.said(~C, H.Pulse.reply{c, q}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}), k)), F.said(~D, H.Pulse.reply{d, r}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}), k)), e)),
        turn.same(~X, ~drive, ~read, ~replay, ~C, ~next, ~D, ~other, left, p, c, d, Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<X>, Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(r), ns => Raw.Raw.ops(ns)),
          ops => Raw.Raw.all(~X, ~drive, ~read, ~replay, p, ops, Some{h})),
          Equal.cong(List<&2, F.Said>, List<&2, F.Said>, ss => others(ss), F.said(~C, H.Pulse.reply{c, q}, k => F.talk(~C, ~next, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}), k)), F.said(~D, H.Pulse.reply{d, r}, k => F.talk(~D, ~other, F.heard.loop(~X, ~drive, ~read, ~replay, ~D, ~other, 1n+left, p, h, H.Pulse.reply{d, r}), k)), e),
          g => t2 => u2 => e2 => loop.same(~X, ~drive, ~read, ~replay, ~C, ~next, ~D, ~other, left, p, g, t2, u2, e2)))

def session.same(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>,
  +fuel: Nat, +c: C, +d: D, p: Raw.Raw.Plan<X>, +seen: List<&2, Raw.Raw.Seen>,
  e: {F.talk(~C, ~next, F.heard(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, d, p, seen), c) == F.talk(~D, ~other, F.heard(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, d, p, seen), d) : List<&2, F.Said>}) ->
  {Raw.Raw.session(~X, ~drive, ~read, ~replay, ~C, ~next, fuel, c, p, seen) == Raw.Raw.session(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, d, p, seen) : Oc.Outcome}:
  match p:
    case Raw.Raw.Plan{+roles, +x, +i, +rs}:
      +size = Raw.Raw.write([Raw.Raw.size(i)])
      loop.same(~X, ~drive, ~read, ~replay, ~C, ~next, ~D, ~other, fuel, Raw.Raw.Plan{roles, x, i, rs},
        Raw.Raw.Host{Tr.Tree.none{}, Tn.Tree.nat.add(~T.Bytes(), Tr.Tree.none{}, 0n, i), 1n, Nil{}, Nil{}, seen, Nil{}}, next(c)(size), other(d)(size), e)

def follows(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>) ->
  F.follows(~X, ~drive, ~read, ~replay, ~C, ~next, ~D, ~other):
  +fuel => +c => +d => +p => +seen => e => session.same(~X, ~drive, ~read, ~replay, ~C, ~next, ~D, ~other, fuel, c, d, p, seen, e)

# A coordinator that says what the first one says, up to an end without a halt of the second one
# ----------------------------------------------------------------------------------------------

# what is said to the first n inputs, when the pulse t is the answer to the first of them and rest come after it
def few(~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, n: Nat, rest: List<&2, T.Bytes()>, t: H.Pulse<C>) -> List<&2, F.Said>:
  match n:
    case 0n: Nil{}
    case 1n+m: F.said(~C, t, k => F.talk(~C, ~next, List.take(&2, T.Bytes(), rest, m), k))

def few.is(~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, n: Nat, +a: T.Bytes(), +rest: List<&2, T.Bytes()>, +c: C) ->
  {F.talk(~C, ~next, List.take(&2, T.Bytes(), Con{a, rest}, n), c) == few(~C, ~next, n, rest, next(c)(a)) : List<&2, F.Said>}:
  match n:
    case 0n: {==}
    case 1n+m: {==}

# F.Cut.next, when t is the answer of c
def cut.turn(~C: Data, n: Nat, o: Oc.Outcome, c: C, t: H.Pulse<C>) -> H.Pulse<F.Cut<C>>:
  match n:
    case 0n:
      +l = o
      H.Pulse.end{F.Cut{0n, l, c}, l}
    case 1n+m: F.Cut.after(~C, m, o, t)

def cut.turn.is(~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, n: Nat, +o: Oc.Outcome, +c: C, +a: T.Bytes(), +rest: List<&2, T.Bytes()>) ->
  {F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), Con{a, rest}, F.Cut{n, o, c}) == F.said(~F.Cut<C>, cut.turn(~C, n, o, c, next(c)(a)), k => F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), rest, k)) : List<&2, F.Said>}:
  match n:
    case 0n: {==}
    case 1n+m: {==}

def cut.input(~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>,
  +c: C, +rest: List<&2, T.Bytes()>, t: H.Pulse<C>, u: H.Pulse<D>, +e: {few(~C, ~next, F.Cut.count(F.said(~D, u, k => F.talk(~D, ~other, rest, k))), rest, t) == few(~D, ~other, F.Cut.count(F.said(~D, u, k => F.talk(~D, ~other, rest, k))), rest, u) : List<&2, F.Said>},
  more: @+c1: C -> @+d1: D -> {F.talk(~C, ~next, List.take(&2, T.Bytes(), rest, F.Cut.count(F.talk(~D, ~other, rest, d1))), c1) == F.talk(~D, ~other, List.take(&2, T.Bytes(), rest, F.Cut.count(F.talk(~D, ~other, rest, d1))), d1) : List<&2, F.Said>} ->
    {F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), rest, F.Cut{F.Cut.count(F.talk(~D, ~other, rest, d1)), F.Cut.last(F.talk(~D, ~other, rest, d1)), c1}) == F.talk(~D, ~other, rest, d1) : List<&2, F.Said>}) ->
  {F.said(~F.Cut<C>, cut.turn(~C, F.Cut.count(F.said(~D, u, k => F.talk(~D, ~other, rest, k))), F.Cut.last(F.said(~D, u, k => F.talk(~D, ~other, rest, k))), c, t), k => F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), rest, k)) == F.said(~D, u, k => F.talk(~D, ~other, rest, k)) : List<&2, F.Said>}:
  match t u:
    case H.Pulse.reply{+c1, +q} H.Pulse.end{+d1, Oc.Outcome.halt{+qs, +bs}}:
      K.ft({F.said(~F.Cut<C>, cut.turn(~C, F.Cut.count(F.said(~D, H.Pulse.end{d1, Oc.Outcome.halt{qs, bs}}, k => F.talk(~D, ~other, rest, k))), F.Cut.last(F.said(~D, H.Pulse.end{d1, Oc.Outcome.halt{qs, bs}}, k => F.talk(~D, ~other, rest, k))), c, H.Pulse.reply{c1, q}), k => F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), rest, k)) == F.said(~D, H.Pulse.end{d1, Oc.Outcome.halt{qs, bs}}, k => F.talk(~D, ~other, rest, k)) : List<&2, F.Said>}, Equal.cong(List<&2, F.Said>, Bool, ss => first.asks(ss), few(~C, ~next, F.Cut.count(F.said(~D, H.Pulse.end{d1, Oc.Outcome.halt{qs, bs}}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.reply{c1, q}), few(~D, ~other, F.Cut.count(F.said(~D, H.Pulse.end{d1, Oc.Outcome.halt{qs, bs}}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.end{d1, Oc.Outcome.halt{qs, bs}}), e))
    case H.Pulse.end{+c1, +l} H.Pulse.end{+d1, Oc.Outcome.halt{+qs, +bs}}: e
    case _ H.Pulse.end{+d1, Oc.Outcome.yield{+qs}}: {==}
    case _ H.Pulse.end{+d1, Oc.Outcome.out_of_memory{}}: {==}
    case _ H.Pulse.end{+d1, Oc.Outcome.out_of_stack{}}: {==}
    case _ H.Pulse.end{+d1, Oc.Outcome.refused{}}: {==}
    case _ H.Pulse.end{+d1, Oc.Outcome.no_result{}}: {==}
    case _ H.Pulse.end{+d1, Oc.Outcome.unsupported{}}: {==}
    case _ H.Pulse.end{+d1, Oc.Outcome.trap{}}: {==}
    case _ H.Pulse.end{+d1, Oc.Outcome.not_done{}}: {==}
    case H.Pulse.end{+c1, +l} H.Pulse.reply{+d1, +r}:
      K.ff({F.said(~F.Cut<C>, cut.turn(~C, F.Cut.count(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), F.Cut.last(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), c, H.Pulse.end{c1, l}), k => F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), rest, k)) == F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k)) : List<&2, F.Said>}, Equal.cong(List<&2, F.Said>, Bool, ss => first.asks(ss), few(~C, ~next, F.Cut.count(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.end{c1, l}), few(~D, ~other, F.Cut.count(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.reply{d1, r}), e))
    case H.Pulse.reply{+c1, +q} H.Pulse.reply{+d1, +r}:
      K.cong2(T.Bytes(), List<&2, F.Said>, List<&2, F.Said>, x => ss => Con{F.Said.asks{x}, ss}, q, r, F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), rest, F.Cut{F.Cut.count(F.talk(~D, ~other, rest, d1)), F.Cut.last(F.talk(~D, ~other, rest, d1)), c1}), F.talk(~D, ~other, rest, d1),
        Equal.cong(List<&2, F.Said>, T.Bytes(), ss => first.request(ss), few(~C, ~next, F.Cut.count(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.reply{c1, q}), few(~D, ~other, F.Cut.count(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.reply{d1, r}), e),
        more(c1, d1, Equal.cong(List<&2, F.Said>, List<&2, F.Said>, ss => others(ss), few(~C, ~next, F.Cut.count(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.reply{c1, q}), few(~D, ~other, F.Cut.count(F.said(~D, H.Pulse.reply{d1, r}, k => F.talk(~D, ~other, rest, k))), rest, H.Pulse.reply{d1, r}), e)))

# the first one, stopped where the second one stops, says all that the second one says
def cut.same(~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>,
  as: List<&2, T.Bytes()>, +c: C, +d: D,
  +e: {F.talk(~C, ~next, List.take(&2, T.Bytes(), as, F.Cut.count(F.talk(~D, ~other, as, d))), c) == F.talk(~D, ~other, List.take(&2, T.Bytes(), as, F.Cut.count(F.talk(~D, ~other, as, d))), d) : List<&2, F.Said>}) ->
  {F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), as, F.Cut{F.Cut.count(F.talk(~D, ~other, as, d)), F.Cut.last(F.talk(~D, ~other, as, d)), c}) == F.talk(~D, ~other, as, d) : List<&2, F.Said>}:
  match as:
    case Nil{}: {==}
    case Con{+a, +rest}:
      Equal.trans(List<&2, F.Said>, F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), Con{a, rest}, F.Cut{F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), F.Cut.last(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), c}),
        F.said(~F.Cut<C>, cut.turn(~C, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), F.Cut.last(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), c, next(c)(a)), k => F.talk(~F.Cut<C>, ~(k => x => F.Cut.next(~C, ~next, k, x)), rest, k)), F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k)),
        cut.turn.is(~C, ~next, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), F.Cut.last(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), c, a, rest),
        cut.input(~C, ~next, ~D, ~other, c, rest, next(c)(a), other(d)(a),
          K.trans3(List<&2, F.Said>, few(~C, ~next, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), rest, next(c)(a)), F.talk(~C, ~next, List.take(&2, T.Bytes(), Con{a, rest}, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k)))), c), F.talk(~D, ~other, List.take(&2, T.Bytes(), Con{a, rest}, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k)))), d), few(~D, ~other, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), rest, other(d)(a)),
            Equal.sym(List<&2, F.Said>, F.talk(~C, ~next, List.take(&2, T.Bytes(), Con{a, rest}, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k)))), c), few(~C, ~next, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), rest, next(c)(a)), few.is(~C, ~next, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), a, rest, c)),
            e, few.is(~D, ~other, F.Cut.count(F.said(~D, other(d)(a), k => F.talk(~D, ~other, rest, k))), a, rest, d)),
          c1 => d1 => e1 => cut.same(~C, ~next, ~D, ~other, rest, c1, d1, e1)))

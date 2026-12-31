# The host of a pair only sees what its coordinator says
# ======================================================
#
# So two coordinators that say the same to the inputs of one run give the same end of that run. One of them is the function
# that the laws of a pair speak of, and the other one the module that ships.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ./host.bend as H
import ./raw.bend as Raw

# what a coordinator says to one input
type Said is Data:
  Said.asks{q: T.Bytes()}
  Said.ends{o: Oc.Outcome}

def said(~C: Data, turn: H.Pulse<C>, more: C -> List<&2, Said>) -> List<&2, Said>:
  match turn:
    case H.Pulse.reply{c, q}: Con{Said.asks{q}, more(c)}
    case H.Pulse.end{_, o}: [Said.ends{o}]

# what it says to these inputs, one after the other, up to its end
def talk(~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, as: List<&2, T.Bytes()>, c: C) -> List<&2, Said>:
  match as:
    case Nil{}: Nil{}
    case Con{a, rest}: said(~C, next(c)(a), d => talk(~C, ~next, rest, d))

# the inputs of a coordinator in a run of Raw.session
def heard.turn(~X: Data, h: Maybe<&2, Raw.Raw.Host<X>>, more: Raw.Raw.Host<X> -> T.Bytes() -> List<&2, T.Bytes()>) -> List<&2, T.Bytes()>:
  match h:
    case Some{Raw.Raw.Host{ss, m, top, i, qs, vs, out}}:
      +answers = Raw.Raw.write(out)
      Con{answers, more(Raw.Raw.Host{ss, m, top, i, qs, vs, Nil{}})(answers)}
    case None{}: Nil{}

def heard.loop(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>,
  fuel: Nat, +p: Raw.Raw.Plan<X>, h: Raw.Raw.Host<X>, turn: H.Pulse<C>) -> List<&2, T.Bytes()>:
  match fuel turn:
    case 1n+left H.Pulse.reply{+c, bs}:
      heard.turn(~X, Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<X>, Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(bs), ns => Raw.Raw.ops(ns)),
        ops => Raw.Raw.all(~X, ~drive, ~read, ~replay, p, ops, Some{h})),
        g => answers => heard.loop(~X, ~drive, ~read, ~replay, ~C, ~next, left, p, g, next(c)(answers)))
    case _ _: Nil{}

def heard(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>,
  fuel: Nat, c: C, p: Raw.Raw.Plan<X>, seen: List<&2, Raw.Raw.Seen>) -> List<&2, T.Bytes()>:
  match p:
    case Raw.Raw.Plan{roles, x, +i, rs}:
      +size = Raw.Raw.write([Raw.Raw.size(i)])
      Con{size, heard.loop(~X, ~drive, ~read, ~replay, ~C, ~next, fuel, Raw.Raw.Plan{roles, x, i, rs},
        Raw.Raw.Host{Tr.Tree.none{}, Tn.Tree.nat.add(~T.Bytes(), Tr.Tree.none{}, 0n, i), 1n, Nil{}, Nil{}, seen, Nil{}}, next(c)(size))}

# THE LAW. d is followed by c on the inputs of the run of d
def follows(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>,
  ~D: Data, ~other: D -> T.Bytes() -> H.Pulse<D>) -> Type:
  @+fuel: Nat -> @+c: C -> @+d: D -> @+p: Raw.Raw.Plan<X> -> @+seen: List<&2, Raw.Raw.Seen> ->
    {talk(~C, ~next, heard(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, d, p, seen), c)
      == talk(~D, ~other, heard(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, d, p, seen), d) : List<&2, Said>} ->
    {Raw.Raw.session(~X, ~drive, ~read, ~replay, ~C, ~next, fuel, c, p, seen)
      == Raw.Raw.session(~X, ~drive, ~read, ~replay, ~D, ~other, fuel, d, p, seen) : Oc.Outcome}

# The coordinator c that hears at most left inputs, and ends with o on the next one
type Cut<-C: Data> is Data:
  Cut{left: Nat, o: Oc.Outcome, c: C}

def Cut.after(~C: Data, left: Nat, o: Oc.Outcome, turn: H.Pulse<C>) -> H.Pulse<Cut<C>>:
  match turn:
    case H.Pulse.reply{c, q}: H.Pulse.reply{Cut{left, o, c}, q}
    case H.Pulse.end{c, last}: H.Pulse.end{Cut{left, o, c}, last}

def Cut.next(~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>, k: Cut<C>, a: T.Bytes()) -> H.Pulse<Cut<C>>:
  match k:
    case Cut{0n, +o, c}: H.Pulse.end{Cut{0n, o, c}, o}
    case Cut{1n+left, o, c}: Cut.after(~C, left, o, next(c)(a))

# what was said before an end without a halt: how many words, and that end. With no such end it is all of them, and the end does
# not matter
def Cut.count(ss: List<&2, Said>) -> Nat:
  match ss:
    case Nil{}: 0n
    case Con{Said.asks{_}, rest}: 1n+Cut.count(rest)
    case Con{Said.ends{Oc.Outcome.halt{_, _}}, _}: 1n
    case Con{Said.ends{_}, _}: 0n

def Cut.stop(o: Oc.Outcome) -> Oc.Outcome:
  match o:
    case Oc.Outcome.halt{_, _}: Oc.Outcome.out_of_memory{}
    case other: other

def Cut.last(ss: List<&2, Said>) -> Oc.Outcome:
  match ss:
    case Nil{}: Oc.Outcome.out_of_memory{}
    case Con{Said.asks{_}, rest}: Cut.last(rest)
    case Con{Said.ends{o}, _}: Cut.stop(o)

# One step of the pair of nest.bend, in parts
# ===========================================
#
# Each lemma says what a part of a step gives, for all choices that come later.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../read.bend as Rd
import ../role.bend as Ro
import ./link/commands.bend as Cm
import ./link/message.bend as Me
import ./top_text.bend as X
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_packet.bend as Pa
import ./top_heard.bend as Hd
import ./top_flags.bend as F
import ./top_tells.bend as Te
import ./top_moves.bend as Mo

# the pair without its choices. ra, rb: the rows of the steps that run. la, lb: what the roles published
type Y is Data:
  Y{a: I.X, b: I.X, l: L.Link, z: N.Heap<T.Bytes()>, la: List<&2, Ro.Spot>, ra: T.Bytes(), lb: List<&2, Ro.Spot>, rb: T.Bytes()}

def both(y: Y, cs: List<&2, N.Choice>) -> X.P():
  match y:
    case Y{a, b, l, z, la, ra, lb, rb}: N.Both{a, b, l, z, N.Held{la, ra}, N.Held{lb, rb}, cs}

def MP() -> Data:
  Maybe<&2, H.Pulse<X.P()>>

def Next() -> Type:
  X.P() -> MP()

def link(y: Y) -> L.Link:
  match y:
    case Y{_, _, l, _, _, _, _, _}: l

def heap(y: Y) -> N.Heap<T.Bytes()>:
  match y:
    case Y{_, _, _, z, _, _, _, _}: z

def with_link(y: Y, l: L.Link) -> Y:
  match y:
    case Y{a, b, _, z, la, ra, lb, rb}: Y{a, b, l, z, la, ra, lb, rb}

# the start
# ---------

def row.bytes(r: Maybe<&2, List<&2, Ro.Say<L.Body>>>, old: T.Bytes(), z: N.Heap<T.Bytes()>) -> T.Bytes():
  match r:
    case Some{ss}: Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))
    case None{}: old

def held(r: Maybe<&2, List<&2, Ro.Say<L.Body>>>, -la: List<&2, Ro.Spot>, -ra: T.Bytes(), -z: N.Heap<T.Bytes()>) -> {N.Held.start(r, N.Held{la, ra}, z) == N.Held{la, row.bytes(r, ra, z)} : N.Held}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def two.of(x: L.Launch, a: I.X, b: I.X, +z: N.Heap<T.Bytes()>, la: List<&2, Ro.Spot>, ra: T.Bytes(), lb: List<&2, Ro.Spot>, rb: T.Bytes()) -> Y:
  match x:
    case L.Launch{l, row}: Y{a, b, l, z, la, ra, lb, row.bytes(row, rb, z)}

def one.of(x: L.Launch, a: I.X, b: I.X, +z: N.Heap<T.Bytes()>, la: List<&2, Ro.Spot>, ra: T.Bytes(), lb: List<&2, Ro.Spot>, rb: T.Bytes()) -> Y:
  match x:
    case L.Launch{l, row}: Y{a, b, l, z, la, row.bytes(row, ra, z), lb, rb}

# the pair after it started its helper, and after it started main
def two(y: Y) -> Y:
  match y:
    case Y{a, b, l, +z, la, ra, lb, rb}: two.of(L.Link.launch(L.Link.clean(l), L.Who.two{}), a, b, z, la, ra, lb, rb)

def one(y: Y) -> Y:
  match y:
    case Y{a, b, l, +z, la, ra, lb, rb}: one.of(L.Link.launch(l, L.Who.one{}), a, b, z, la, ra, lb, rb)

def two.held(x: L.Launch, +a: I.X, +b: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +cs: List<&2, N.Choice>) ->
  {N.Launch.two(~I.X, ~I.X, x, N.Both{a, b, l, z, N.Held{la, ra}, N.Held{lb, rb}, cs}) == both(two.of(x, a, b, z, la, ra, lb, rb), cs) : X.P()}:
  match x:
    case L.Launch{+m, +row}: Equal.cong(N.Held, X.P(), h => N.Both{a, b, m, z, N.Held{la, ra}, h, cs}, N.Held.start(row, N.Held{lb, rb}, z), N.Held{lb, row.bytes(row, rb, z)}, held(row, lb, rb, z))

def one.held(x: L.Launch, +a: I.X, +b: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +cs: List<&2, N.Choice>) ->
  {N.Launch.one(~I.X, ~I.X, x, N.Both{a, b, l, z, N.Held{la, ra}, N.Held{lb, rb}, cs}) == both(one.of(x, a, b, z, la, ra, lb, rb), cs) : X.P()}:
  match x:
    case L.Launch{+m, +row}: Equal.cong(N.Held, X.P(), h => N.Both{a, b, m, z, h, N.Held{lb, rb}, cs}, N.Held.start(row, N.Held{la, ra}, z), N.Held{la, row.bytes(row, ra, z)}, held(row, la, ra, z))

def two.is(y: Y, +cs: List<&2, N.Choice>) -> {N.Both.two(~I.X, ~I.X, Fa.cleaned(both(y, cs))) == both(two(y), cs) : X.P()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}: two.held(L.Link.launch(L.Link.clean(l), L.Who.two{}), a, b, L.Link.clean(l), z, la, ra, lb, rb, cs)

def one.is(y: Y, +cs: List<&2, N.Choice>) -> {N.Both.one(~I.X, ~I.X, both(y, cs)) == both(one(y), cs) : X.P()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}: one.held(L.Link.launch(l, L.Who.one{}), a, b, l, z, la, ra, lb, rb, cs)

def started(y: Y) -> Y:
  one(two(y))

def started.is(+y: Y, +cs: List<&2, N.Choice>) -> {Fa.started(both(y, cs)) == both(started(y), cs) : X.P()}:
  %Equal.sym(X.P(), N.Both.two(~I.X, ~I.X, Fa.cleaned(both(y, cs))), both(two(y), cs), two.is(y, cs)) : {N.Both.one(~I.X, ~I.X, _) == both(started(y), cs) : X.P()}
  one.is(two(y), cs)

# what the pair says
# ------------------

def Out.l(o: L.Out) -> L.Link:
  match o:
    case L.Out{l, _}: l

def Out.w(o: L.Out) -> Ro.Tell:
  match o:
    case L.Out{_, w}: w

def out(y: Y) -> L.Out:
  L.Link.out_of(link(started(y)), False{})

# the pair after it spoke: the bodies that nobody needs are gone
def left(o: L.Out, y: Y) -> Y:
  match o y:
    case L.Out{+l, _} Y{a, b, _, z, la, ra, lb, rb}: Y{a, b, L.Link.with_gone(l, Nil{}), N.Heap.free(~T.Bytes(), L.Link.gone(l), z), la, ra, lb, rb}

def spoke(+y: Y) -> Y:
  left(out(y), started(y))

# no number is left
def full(+y: Y) -> Bool:
  L.Link.is_full(Out.l(out(y))) || N.Heap.is_full(T.Bytes(), heap(spoke(y)))

def said(+y: Y, +cs: List<&2, N.Choice>) -> MP():
  Some{Bool.pick(H.Pulse<X.P()>, full(y), H.Pulse.end{both(spoke(y), cs), Oc.Outcome.out_of_memory{}}, H.Pulse.reply{both(spoke(y), cs), Ro.Tell.bytes(Out.w(out(y)))})}

def out.pulse(o: L.Out, y: Y, +cs: List<&2, N.Choice>) ->
  {N.Out.pulse(~I.X, ~I.X, o, both(y, cs)) == Some{Bool.pick(H.Pulse<X.P()>, L.Link.is_full(Out.l(o)) || N.Heap.is_full(T.Bytes(), heap(left(o, y))), H.Pulse.end{both(left(o, y), cs), Oc.Outcome.out_of_memory{}}, H.Pulse.reply{both(left(o, y), cs), Ro.Tell.bytes(Out.w(o))})} : MP()}:
  match o y:
    case L.Out{_, _} Y{_, _, _, _, _, _, _, _}: {==}

def link.is(y: Y, -cs: List<&2, N.Choice>) -> {N.Both.link(~I.X, ~I.X, both(y, cs)) == link(y) : L.Link}:
  match y:
    case Y{_, _, _, _, _, _, _, _}: {==}

# LEMMA
def say.is(+y: Y, +cs: List<&2, N.Choice>) -> {N.Both.say(~I.X, ~I.X, both(y, cs), Nil{}, False{}) == said(y, cs) : MP()}:
  %Equal.sym(X.P(), Fa.started(both(y, cs)), both(started(y), cs), started.is(y, cs)) : {N.Both.out(~I.X, ~I.X, _, False{}) == said(y, cs) : MP()}
  %Equal.sym(L.Link, N.Both.link(~I.X, ~I.X, both(started(y), cs)), link(started(y)), link.is(started(y), cs)) : {N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, False{}), both(started(y), cs)) == said(y, cs) : MP()}
  out.pulse(out(y), started(y), cs)

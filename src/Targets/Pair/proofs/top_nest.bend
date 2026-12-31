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

def Launch.l(x: L.Launch) -> L.Link:
  match x:
    case L.Launch{l, _}: l

def Launch.row(x: L.Launch) -> Maybe<&2, List<&2, Ro.Say<L.Body>>>:
  match x:
    case L.Launch{_, row}: row

def two.of(+x: L.Launch, a: I.X, b: I.X, +z: N.Heap<T.Bytes()>, la: List<&2, Ro.Spot>, ra: T.Bytes(), lb: List<&2, Ro.Spot>, rb: T.Bytes()) -> Y:
  Y{a, b, Launch.l(x), z, la, ra, lb, row.bytes(Launch.row(x), rb, z)}

def one.of(+x: L.Launch, a: I.X, b: I.X, +z: N.Heap<T.Bytes()>, la: List<&2, Ro.Spot>, ra: T.Bytes(), lb: List<&2, Ro.Spot>, rb: T.Bytes()) -> Y:
  Y{a, b, Launch.l(x), z, la, row.bytes(Launch.row(x), ra, z), lb, rb}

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

# A take
# ------

def take(w: L.Who, is_lost: Bool, y: Y, cs: List<&2, N.Choice>, next: Next()) -> MP():
  +w = w
  N.Both.take(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Take{w, Fa.live(w), False{}, is_lost}, 0n, both(y, cs), next)

def Flags.main(p: F.Flags) -> Bool:
  match p:
    case F.Flags{_, _, _, _, main}: main

def main.is(l: L.Link) -> {L.Link.main(l) == Flags.main(F.flags(l)) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def Is.main(-l: L.Link) -> Data:
  {Flags.main(F.flags(l)) == True{} : Bool}

# main is lost: the pair ends
def lost.one(y: Y, +cs: List<&2, N.Choice>, -next: Next(), h: Is.main(link(y))) -> {take(L.Who.one{}, True{}, y, cs, next) == Some{H.Pulse.end{both(y, cs), Oc.Outcome.no_result{}}} : MP()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      %Equal.sym(Bool, L.Link.main(l), True{}, Equal.trans(Bool, L.Link.main(l), Flags.main(F.flags(l)), True{}, main.is(l), h)) :
        {N.Both.end.if(~I.X, ~I.X, (_ && True{}) || False{}, both(Y{a, b, l, z, la, ra, lb, rb}, cs), L.Who.one{}, Oc.Outcome.no_result{}, next) == Some{H.Pulse.end{both(Y{a, b, l, z, la, ra, lb, rb}, cs), Oc.Outcome.no_result{}}} : MP()}
      {==}

def and.no(a: Bool) -> {(a && False{}) == False{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

# the pair without its helper
def dead(y: Y) -> Y:
  match y:
    case Y{a, b, l, z, la, ra, lb, rb}: Y{a, b, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb}

def lost.two(y: Y, +cs: List<&2, N.Choice>, -next: Next()) -> {take(L.Who.two{}, True{}, y, cs, next) == next(both(dead(y), cs)) : MP()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      %Equal.sym(Bool, L.Link.main(l) && False{}, False{}, and.no(L.Link.main(l))) :
        {N.Both.end.if(~I.X, ~I.X, _ || False{}, both(Y{a, b, l, z, la, ra, lb, rb}, cs), L.Who.two{}, Oc.Outcome.no_result{}, next) == next(both(dead(Y{a, b, l, z, la, ra, lb, rb}), cs)) : MP()}
      {==}

# LEMMA: a take before the end of the helper changes nothing
def died.taken(l: L.Link) -> {L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}) == L.Link.died(l, L.Who.two{}) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _}: {==}

# the blocks of a message with their numbers, the heap after them, and the request
def news(+t: Ro.Tell, +yy: I.X, +z: N.Heap<T.Bytes()>) -> Hd.Ps():
  Hd.Parts.rev(Hd.known(t, yy, z))

def more(+t: Ro.Tell, +yy: I.X, +z: N.Heap<T.Bytes()>) -> N.Heap<T.Bytes()>:
  Hd.Parts.h(Hd.known(t, yy, z))

def quest(+t: Ro.Tell, +yy: I.X, +z: N.Heap<T.Bytes()>) -> Maybe<&2, L.Body>:
  Hd.Asked.q(Hd.asks(Hd.Tell.last(t), yy, z))

# the link after the message
def heard(l: L.Link, w: L.Who, +t: Ro.Tell, +yy: I.X, +z: N.Heap<T.Bytes()>) -> L.Link:
  L.Link.told(l, w, news(t, yy, z), Hd.Tell.ns(t), Hd.Tell.last(t), quest(t, yy, z))

def told.one(y: Y, +yy: I.X, +t: Ro.Tell) -> Y:
  match y:
    case Y{_, b, l, +z, la, _, lb, rb}: Y{yy, b, heard(L.Link.taken(l, L.Who.one{}), L.Who.one{}, t, yy, z), more(t, yy, z), N.Entries.lend(Hd.Tell.es(t), la), Nil{}, lb, rb}

def told.two(y: Y, +yy: I.X, +t: Ro.Tell) -> Y:
  match y:
    case Y{a, _, l, +z, la, ra, lb, _}: Y{a, yy, heard(L.Link.taken(l, L.Who.two{}), L.Who.two{}, t, yy, z), more(t, yy, z), la, ra, N.Entries.lend(Hd.Tell.es(t), lb), Nil{}}

def parts.one(p: Hd.NP(), +a: I.X, +b: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +cs: List<&2, N.Choice>, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>) ->
  {N.Parts.told(~I.X, ~I.X, p, N.Both{a, b, l, z, N.Held{la, Nil{}}, N.Held{lb, rb}, cs}, L.Who.one{}, es, ns, x, q)
    == N.Both{a, b, L.Link.told(l, L.Who.one{}, Hd.Parts.rev(p), ns, x, q), Hd.Parts.h(p), N.Held{N.Entries.lend(es, la), Nil{}}, N.Held{lb, rb}, cs} : X.P()}:
  match p:
    case N.Parts{_, _}: {==}

def parts.two(p: Hd.NP(), +a: I.X, +b: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +cs: List<&2, N.Choice>, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>) ->
  {N.Parts.told(~I.X, ~I.X, p, N.Both{a, b, l, z, N.Held{la, ra}, N.Held{lb, Nil{}}, cs}, L.Who.two{}, es, ns, x, q)
    == N.Both{a, b, L.Link.told(l, L.Who.two{}, Hd.Parts.rev(p), ns, x, q), Hd.Parts.h(p), N.Held{la, ra}, N.Held{N.Entries.lend(es, lb), Nil{}}, cs} : X.P()}:
  match p:
    case N.Parts{_, _}: {==}

def asked.told(k: N.Asked<T.Bytes()>, +yy: I.X, +x: X.P(), +w: L.Who, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +e: Ro.Last) ->
  {N.Asked.told(~I.X, ~I.X, ~I.X, ~I.read, k, yy, x, w, es, ns, e) == N.Parts.told(~I.X, ~I.X, Hd.names(es, yy, N.Parts{Hd.Asked.h(k), Nil{}}), x, w, es, ns, e, Hd.Asked.q(k)) : X.P()}:
  match k:
    case N.Asked{_, _}: {==}

def MX() -> Data:
  Maybe<&2, H.Pulse<I.X>>

# LEMMA: main gave a message
def run.one(y: Y, +cs: List<&2, N.Choice>, -next: Next(), +yy: I.X, t: Ro.Tell, +runs: {L.Side.runs(L.Link.side(link(y), L.Who.one{})) == True{} : Bool}, p: {Fa.step(both(y, cs), L.Who.one{}) == Some{H.Pulse.reply{yy, Ro.Tell.bytes(t)}} : MX()}) ->
  {take(L.Who.one{}, False{}, y, cs, next) == next(both(told.one(y, yy, t), cs)) : MP()}:
  match y t:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb} Ro.Tell{+es, +ns, +x}:
      +m: L.Link = L.Link.taken(l, L.Who.one{})
      +bs: T.Bytes() = Ro.Tell.bytes(Ro.Tell{es, ns, x})
      +old: Y = Y{a, b, l, z, la, ra, lb, rb}
      +k: N.Asked<T.Bytes()> = Hd.asks(x, yy, z)
      +put: X.P() = N.Both{yy, b, m, z, N.Held{la, Nil{}}, N.Held{lb, rb}, cs}
      %Equal.sym(L.Acting, L.Link.act(l, L.Who.one{}), L.Acting{l, L.Act.take{L.Who.one{}}}, Mo.act.runs(l, L.Who.one{}, runs)) :
        {N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
          _, both(old, cs), 0n, Fa.live(L.Who.one{}), False{}, next) == next(both(told.one(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      %Equal.sym(MX(), I.step(Fa.live(L.Who.one{}), False{}, a, ra), Some{H.Pulse.reply{yy, bs}}, p) :
        {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{y, b, m, z, N.Held{la, Nil{}}, N.Held{lb, rb}, cs}, L.Who.one{}, next) == next(both(told.one(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(bs), Some{Ro.Tell{es, ns, x}}, Me.tell.back(Ro.Tell{es, ns, x})) :
        {N.Tell.heard(~I.X, ~I.X, ~I.X, ~I.read, _, yy, put, L.Who.one{}, next) == next(both(told.one(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      %Equal.sym(X.P(), N.Asked.told(~I.X, ~I.X, ~I.X, ~I.read, k, yy, put, L.Who.one{}, es, ns, x), N.Parts.told(~I.X, ~I.X, Hd.names(es, yy, N.Parts{Hd.Asked.h(k), Nil{}}), put, L.Who.one{}, es, ns, x, Hd.Asked.q(k)), asked.told(k, yy, put, L.Who.one{}, es, ns, x)) :
        {next(_) == next(both(told.one(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      Equal.cong(X.P(), MP(), w => next(w), N.Parts.told(~I.X, ~I.X, Hd.names(es, yy, N.Parts{Hd.Asked.h(k), Nil{}}), put, L.Who.one{}, es, ns, x, Hd.Asked.q(k)), both(told.one(old, yy, Ro.Tell{es, ns, x}), cs),
        parts.one(Hd.names(es, yy, N.Parts{Hd.Asked.h(k), Nil{}}), yy, b, m, z, la, lb, rb, cs, es, ns, x, Hd.Asked.q(k)))

# LEMMA: the helper gave a message
def run.two(y: Y, +cs: List<&2, N.Choice>, -next: Next(), +yy: I.X, t: Ro.Tell, +runs: {L.Side.runs(L.Link.side(link(y), L.Who.two{})) == True{} : Bool}, p: {Fa.step(both(y, cs), L.Who.two{}) == Some{H.Pulse.reply{yy, Ro.Tell.bytes(t)}} : MX()}) ->
  {take(L.Who.two{}, False{}, y, cs, next) == next(both(told.two(y, yy, t), cs)) : MP()}:
  match y t:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb} Ro.Tell{+es, +ns, +x}:
      +m: L.Link = L.Link.taken(l, L.Who.two{})
      +bs: T.Bytes() = Ro.Tell.bytes(Ro.Tell{es, ns, x})
      +old: Y = Y{a, b, l, z, la, ra, lb, rb}
      +k: N.Asked<T.Bytes()> = Hd.asks(x, yy, z)
      +put: X.P() = N.Both{a, yy, m, z, N.Held{la, ra}, N.Held{lb, Nil{}}, cs}
      %Equal.sym(L.Acting, L.Link.act(l, L.Who.two{}), L.Acting{l, L.Act.take{L.Who.two{}}}, Mo.act.runs(l, L.Who.two{}, runs)) :
        {N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
          _, both(old, cs), 0n, Fa.live(L.Who.two{}), False{}, next) == next(both(told.two(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      %Equal.sym(MX(), I.step(Fa.live(L.Who.two{}), False{}, b, rb), Some{H.Pulse.reply{yy, bs}}, p) :
        {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{a, y, m, z, N.Held{la, ra}, N.Held{lb, Nil{}}, cs}, L.Who.two{}, next) == next(both(told.two(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(bs), Some{Ro.Tell{es, ns, x}}, Me.tell.back(Ro.Tell{es, ns, x})) :
        {N.Tell.heard(~I.X, ~I.X, ~I.X, ~I.read, _, yy, put, L.Who.two{}, next) == next(both(told.two(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      %Equal.sym(X.P(), N.Asked.told(~I.X, ~I.X, ~I.X, ~I.read, k, yy, put, L.Who.two{}, es, ns, x), N.Parts.told(~I.X, ~I.X, Hd.names(es, yy, N.Parts{Hd.Asked.h(k), Nil{}}), put, L.Who.two{}, es, ns, x, Hd.Asked.q(k)), asked.told(k, yy, put, L.Who.two{}, es, ns, x)) :
        {next(_) == next(both(told.two(old, yy, Ro.Tell{es, ns, x}), cs)) : MP()}
      Equal.cong(X.P(), MP(), w => next(w), N.Parts.told(~I.X, ~I.X, Hd.names(es, yy, N.Parts{Hd.Asked.h(k), Nil{}}), put, L.Who.two{}, es, ns, x, Hd.Asked.q(k)), both(told.two(old, yy, Ro.Tell{es, ns, x}), cs),
        parts.two(Hd.names(es, yy, N.Parts{Hd.Asked.h(k), Nil{}}), a, yy, m, z, la, ra, lb, cs, es, ns, x, Hd.Asked.q(k)))

# the pair after the end of a role, which comes with its last state
def over.one(y: Y, yy: I.X) -> Y:
  match y:
    case Y{_, b, l, z, la, _, lb, rb}: Y{yy, b, L.Link.taken(l, L.Who.one{}), z, la, Nil{}, lb, rb}

def over.two(y: Y, yy: I.X) -> Y:
  match y:
    case Y{a, _, l, z, la, ra, lb, _}: Y{a, yy, L.Link.taken(l, L.Who.two{}), z, la, ra, lb, Nil{}}

def put.main(p: F.Flags, w: L.Who, -f: F.Flag) -> {Flags.main(Mo.put(p, w, f)) == Flags.main(p) : Bool}:
  match p w:
    case F.Flags{_, _, _, _, _} L.Who.one{}: {==}
    case F.Flags{_, _, _, _, _} L.Who.two{}: {==}
    case F.Flags{_, _, _, _, _} L.Who.out{}: {==}

def taken.main(+l: L.Link, +w: L.Who, h: Is.main(l)) -> {L.Link.main(L.Link.taken(l, w)) == True{} : Bool}:
  K.trans3(Bool, L.Link.main(L.Link.taken(l, w)), Flags.main(F.flags(L.Link.taken(l, w))), Flags.main(F.flags(l)), True{}, main.is(L.Link.taken(l, w)),
    (%Equal.sym(F.Flags, F.flags(L.Link.taken(l, w)), Mo.put(F.flags(l), w, F.Flag{False{}, Mo.Flag.dead(Mo.at(F.flags(l), w))}), Mo.taken(l, w)) : {Flags.main(_) == Flags.main(F.flags(l)) : Bool}; put.main(F.flags(l), w, F.Flag{False{}, Mo.Flag.dead(Mo.at(F.flags(l), w))})), h)

# LEMMA: main ended
def end.one(y: Y, +cs: List<&2, N.Choice>, -next: Next(), +yy: I.X, +o: Oc.Outcome, +main: Is.main(link(y)), +runs: {L.Side.runs(L.Link.side(link(y), L.Who.one{})) == True{} : Bool}, p: {Fa.step(both(y, cs), L.Who.one{}) == Some{H.Pulse.end{yy, o}} : MX()}) ->
  {take(L.Who.one{}, False{}, y, cs, next) == Some{H.Pulse.end{both(over.one(y, yy), cs), o}} : MP()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      +m: L.Link = L.Link.taken(l, L.Who.one{})
      +old: Y = Y{a, b, l, z, la, ra, lb, rb}
      %Equal.sym(L.Acting, L.Link.act(l, L.Who.one{}), L.Acting{l, L.Act.take{L.Who.one{}}}, Mo.act.runs(l, L.Who.one{}, runs)) :
        {N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
          _, both(old, cs), 0n, Fa.live(L.Who.one{}), False{}, next) == Some{H.Pulse.end{both(over.one(old, yy), cs), o}} : MP()}
      %Equal.sym(MX(), I.step(Fa.live(L.Who.one{}), False{}, a, ra), Some{H.Pulse.end{yy, o}}, p) :
        {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{y, b, m, z, N.Held{la, Nil{}}, N.Held{lb, rb}, cs}, L.Who.one{}, next) == Some{H.Pulse.end{both(over.one(old, yy), cs), o}} : MP()}
      %Equal.sym(Bool, L.Link.main(m), True{}, taken.main(l, L.Who.one{}, main)) :
        {N.Both.end.if(~I.X, ~I.X, (_ && True{}) || N.Outcome.is_short(o), both(over.one(old, yy), cs), L.Who.one{}, o, next) == Some{H.Pulse.end{both(over.one(old, yy), cs), o}} : MP()}
      {==}

# LEMMA: the helper ended, and not for too little fuel
def end.two(y: Y, +cs: List<&2, N.Choice>, -next: Next(), +yy: I.X, +o: Oc.Outcome, +long: {N.Outcome.is_short(o) == False{} : Bool}, +runs: {L.Side.runs(L.Link.side(link(y), L.Who.two{})) == True{} : Bool}, p: {Fa.step(both(y, cs), L.Who.two{}) == Some{H.Pulse.end{yy, o}} : MX()}) ->
  {take(L.Who.two{}, False{}, y, cs, next) == next(both(dead(over.two(y, yy)), cs)) : MP()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      +m: L.Link = L.Link.taken(l, L.Who.two{})
      +old: Y = Y{a, b, l, z, la, ra, lb, rb}
      %Equal.sym(L.Acting, L.Link.act(l, L.Who.two{}), L.Acting{l, L.Act.take{L.Who.two{}}}, Mo.act.runs(l, L.Who.two{}, runs)) :
        {N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
          _, both(old, cs), 0n, Fa.live(L.Who.two{}), False{}, next) == next(both(dead(over.two(old, yy)), cs)) : MP()}
      %Equal.sym(MX(), I.step(Fa.live(L.Who.two{}), False{}, b, rb), Some{H.Pulse.end{yy, o}}, p) :
        {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{a, y, m, z, N.Held{la, ra}, N.Held{lb, Nil{}}, cs}, L.Who.two{}, next) == next(both(dead(over.two(old, yy)), cs)) : MP()}
      %Equal.sym(Bool, L.Link.main(m) && False{}, False{}, and.no(L.Link.main(m))) :
        {N.Both.end.if(~I.X, ~I.X, _ || N.Outcome.is_short(o), both(over.two(old, yy), cs), L.Who.two{}, o, next) == next(both(dead(over.two(old, yy)), cs)) : MP()}
      %Equal.sym(Bool, N.Outcome.is_short(o), False{}, long) :
        {N.Both.end.if(~I.X, ~I.X, _, both(over.two(old, yy), cs), L.Who.two{}, o, next) == next(both(dead(over.two(old, yy)), cs)) : MP()}
      {==}

# LEMMA: the helper had too little fuel, and the pair ends
def end.short(y: Y, +cs: List<&2, N.Choice>, -next: Next(), +yy: I.X, +o: Oc.Outcome, +short: {N.Outcome.is_short(o) == True{} : Bool}, +runs: {L.Side.runs(L.Link.side(link(y), L.Who.two{})) == True{} : Bool}, p: {Fa.step(both(y, cs), L.Who.two{}) == Some{H.Pulse.end{yy, o}} : MX()}) ->
  {take(L.Who.two{}, False{}, y, cs, next) == Some{H.Pulse.end{both(over.two(y, yy), cs), o}} : MP()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      +m: L.Link = L.Link.taken(l, L.Who.two{})
      +old: Y = Y{a, b, l, z, la, ra, lb, rb}
      %Equal.sym(L.Acting, L.Link.act(l, L.Who.two{}), L.Acting{l, L.Act.take{L.Who.two{}}}, Mo.act.runs(l, L.Who.two{}, runs)) :
        {N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
          _, both(old, cs), 0n, Fa.live(L.Who.two{}), False{}, next) == Some{H.Pulse.end{both(over.two(old, yy), cs), o}} : MP()}
      %Equal.sym(MX(), I.step(Fa.live(L.Who.two{}), False{}, b, rb), Some{H.Pulse.end{yy, o}}, p) :
        {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{a, y, m, z, N.Held{la, ra}, N.Held{lb, Nil{}}, cs}, L.Who.two{}, next) == Some{H.Pulse.end{both(over.two(old, yy), cs), o}} : MP()}
      %Equal.sym(Bool, N.Outcome.is_short(o), True{}, short) :
        {N.Both.end.if(~I.X, ~I.X, (L.Link.main(m) && False{}) || _, both(over.two(old, yy), cs), L.Who.two{}, o, next) == Some{H.Pulse.end{both(over.two(old, yy), cs), o}} : MP()}
      %Equal.sym(Bool, (L.Link.main(m) && False{}) || True{}, True{}, K.or.t(L.Link.main(m) && False{})) :
        {N.Both.end.if(~I.X, ~I.X, _, both(over.two(old, yy), cs), L.Who.two{}, o, next) == Some{H.Pulse.end{both(over.two(old, yy), cs), o}} : MP()}
      {==}

# LEMMA: nobody waits for the call c any longer
def wakes(y: Y, +cs: List<&2, N.Choice>, -next: Next(), +m: L.Link, +c: U32, e: {L.Link.act(link(y), L.Who.one{}) == L.Acting{m, L.Act.wake{c}} : L.Acting}) ->
  {take(L.Who.one{}, False{}, y, cs, next) == next(both(with_link(y, L.Link.wake(m, c)), cs)) : MP()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      +old: Y = Y{a, b, l, z, la, ra, lb, rb}
      %Equal.sym(L.Acting, L.Link.act(l, L.Who.one{}), L.Acting{m, L.Act.wake{c}}, e) :
        {N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
          _, both(old, cs), 0n, Fa.live(L.Who.one{}), False{}, next) == next(both(with_link(old, L.Link.wake(m, c)), cs)) : MP()}
      {==}

# The session
# -----------

def takes(ts: List<&2, N.Take>, p: X.P(), next: Next()) -> MP():
  N.Both.takes(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ts, 0n, p, next)

def taker(+w: L.Who, is_lost: Bool) -> N.Take:
  N.Take{w, Fa.live(w), False{}, is_lost}

def says() -> Next():
  q => N.Both.say(~I.X, ~I.X, q, Nil{}, False{})

def takes.more(+w: L.Who, +is_lost: Bool, +ts: List<&2, N.Take>, +y: Y, +cs: List<&2, N.Choice>) -> {takes(Con{taker(w, is_lost), ts}, both(y, cs), says()) == take(w, is_lost, y, cs, q => takes(ts, q, says())) : MP()}:
  {==}

def choice(ts: List<&2, N.Take>, n: Nat) -> N.Choice:
  N.Choice{ts, Fa.twos(n), Nil{}}

def Row() -> Data:
  List<&2, Ro.Say<T.Bytes()>>

def drive(+y: Y, +row: Row(), +ts: List<&2, N.Take>, +n: Nat, +cs: List<&2, N.Choice>) ->
  {X.drive(both(y, Con{choice(ts, n), cs}), row) == takes(ts, Fa.heard(both(y, Con{choice(ts, n), cs}), row, n, cs), says()) : MP()}:
  match y:
    case Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      +p: X.P() = both(Y{a, b, l, z, la, ra, lb, rb}, Con{choice(ts, n), cs})
      %Equal.sym(Maybe<&2, Row()>, Rd.Says.all(Ro.Says.bytes(row)), Some{row}, Cm.says.back(row)) :
        {N.Both.hear(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, _, 0n, p)
          == takes(ts, Fa.heard(p, row, n, cs), says()) : MP()}
      {==}

# the pair after an empty row
def quiet(y: Y, n: Nat) -> Y:
  match y:
    case Y{a, b, l, z, la, ra, lb, rb}: Y{a, b, L.Link.next(l, Fa.twos(n)), z, la, ra, lb, rb}

def quiet.is(y: Y, -n: Nat, -c: List<&2, N.Choice>, -cs: List<&2, N.Choice>) -> {Fa.heard(both(y, c), Nil{}, n, cs) == both(quiet(y, n), cs) : X.P()}:
  match y:
    case Y{_, _, _, _, _, _, _, _}: {==}

def kept(-A: Data, k: N.Kept<T.Bytes()>, f: N.Heap<T.Bytes()> -> U32 -> A) -> A:
  match k:
    case N.Kept{h, n}: f(h)(n)

# the pair after the row with the word say of the user
def worded(k: N.Kept<T.Bytes()>, y: Y, +size: Nat, say: L.Body -> Ro.Say<L.Body>) -> Y:
  match k y:
    case N.Kept{z, at} Y{a, b, l, _, la, ra, lb, rb}: Y{a, b, L.Link.says([say(L.Body{at, size})], L.Link.next(l, Nil{})), z, la, ra, lb, rb}

def answered(+y: Y, +r: T.Bytes()) -> Y:
  worded(N.Heap.add(~T.Bytes(), heap(y), r), y, Ro.size(r), b => Ro.Say.response{b})

def begun(+y: Y, +i: T.Bytes()) -> Y:
  worded(N.Heap.add(~T.Bytes(), heap(y), i), y, Ro.size(i), b => Ro.Say.begin{b})

def named(k: N.Kept<T.Bytes()>, +y: Y, +size: Nat, -say: L.Body -> Ro.Say<L.Body>, -c: List<&2, N.Choice>, -cs: List<&2, N.Choice>) ->
  {N.Row.heard(~I.X, ~I.X, N.Says.name(~T.Bytes(), ~Ro.size, Nil{}, N.Says.body(T.Bytes(), k, size, Nil{}, say)), both(y, c), Nil{}, cs) == both(worded(k, y, size, say), cs) : X.P()}:
  match k y:
    case N.Kept{_, _} Y{_, _, _, _, _, _, _, _}: {==}

def heap.is(y: Y, -c: List<&2, N.Choice>) -> {N.Both.heap(~I.X, ~I.X, both(y, c)) == heap(y) : N.Heap<T.Bytes()>}:
  match y:
    case Y{_, _, _, _, _, _, _, _}: {==}

def answered.is(+y: Y, +r: T.Bytes(), +c: List<&2, N.Choice>, +cs: List<&2, N.Choice>) -> {Fa.heard(both(y, c), [Ro.Say.response{r}], 0n, cs) == both(answered(y, r), cs) : X.P()}:
  %Equal.sym(N.Heap<T.Bytes()>, N.Both.heap(~I.X, ~I.X, both(y, c)), heap(y), heap.is(y, c)) :
    {N.Row.heard(~I.X, ~I.X, N.Says.name(~T.Bytes(), ~Ro.size, [Ro.Say.response{r}], N.Says{_, Nil{}}), both(y, c), Nil{}, cs) == both(answered(y, r), cs) : X.P()}
  named(N.Heap.add(~T.Bytes(), heap(y), r), y, Ro.size(r), b => Ro.Say.response{b}, c, cs)

def begun.is(+y: Y, +i: T.Bytes(), +c: List<&2, N.Choice>, +cs: List<&2, N.Choice>) -> {Fa.heard(both(y, c), [Ro.Say.begin{i}], 0n, cs) == both(begun(y, i), cs) : X.P()}:
  %Equal.sym(N.Heap<T.Bytes()>, N.Both.heap(~I.X, ~I.X, both(y, c)), heap(y), heap.is(y, c)) :
    {N.Row.heard(~I.X, ~I.X, N.Says.name(~T.Bytes(), ~Ro.size, [Ro.Say.begin{i}], N.Says{_, Nil{}}), both(y, c), Nil{}, cs) == both(begun(y, i), cs) : X.P()}
  named(N.Heap.add(~T.Bytes(), heap(y), i), y, Ro.size(i), b => Ro.Say.begin{b}, c, cs)

# The pair when no choice is left
# ===============================
#
# is_last changes only what the pair waits for. A main whose user is all that is outside never says that it waits, so its message is the same.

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
import ./top_facts.bend as Fa
import ./top_nest.bend as Ne
import ./top_out.bend as Ou
import ./top_sim.bend as Si
import ./top_full.bend as Fu

# The message
# -----------

def Quiet(t: Ro.Tell) -> Data:
  match t:
    case Ro.Tell{_, _, Ro.Last.wait{_}}: Empty
    case _: Unit

# two outputs with the same link, and the same message when the first one does not wait
def Alike(o1: L.Out, o2: L.Out) -> Type:
  match o1 o2:
    case L.Out{+l1, +w1} L.Out{+l2, +w2}: {l1 == l2 : L.Link} & (Quiet(w1) -> {w1 == w2 : Ro.Tell})

def alike.refl(o: L.Out) -> Alike(o, o):
  match o:
    case L.Out{_, _}: ({==}, q => {==})

def last.none(ask: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, h: Quiet(Ro.Tell{es, ns, L.Last.of(ask, on)})) -> {Ro.Tell{es, ns, L.Last.of(ask, on)} == Ro.Tell{es, ns, L.Last.of(ask, None{})} : Ro.Tell}:
  match ask on:
    case Some{L.Body{_, _}} _: {==}
    case None{} Some{+cs}: Empty.absurd({Ro.Tell{es, ns, Ro.Last.wait{cs}} == Ro.Tell{es, ns, Ro.Last.go{}} : Ro.Tell}, h)
    case None{} None{}: {==}

def alike.none(s: L.Said, +l: L.Link, +on: Maybe<&2, L.Us()>) -> Alike(L.Said.end(s, L.Rest{l, on}), L.Said.end(s, L.Rest{l, None{}})):
  match s:
    case L.Said{+es, +ns}: ({==}, h => last.none(L.Link.ask(l), on, es, ns, h))

def rest.alike(x: L.Rest, is_still: Bool, is_free: Bool, +s: L.Said) -> Alike(L.Said.end(s, L.Rest.all(L.Rest.all(x, True{}), is_free)), L.Said.end(s, L.Rest.all(L.Rest.all(x, is_still), is_free))):
  match x is_still is_free:
    case L.Rest{+l, +on} True{} True{}: alike.refl(L.Said.end(s, L.Rest{l, on}))
    case L.Rest{+l, +on} True{} False{}: alike.refl(L.Said.end(s, L.Rest{l, None{}}))
    case L.Rest{+l, +on} False{} True{}: alike.none(s, l, on)
    case L.Rest{+l, +on} False{} False{}: alike.refl(L.Said.end(s, L.Rest{l, None{}}))

def main.alike(main: Bool, +l: L.Link, +is_free: Bool, +s: L.Said) -> Alike(L.Said.end(s, L.Rest.all(L.Link.rest(main, l, True{}), is_free)), L.Said.end(s, L.Rest.all(L.Link.rest(main, l, False{}), is_free))):
  match main:
    case True{}: rest.alike(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), Bool.not(L.Link.runs(l)), is_free, s)
    case False{}: alike.refl(L.Said.end(s, L.Rest.all(L.Link.rest(False{}, l, False{}), is_free)))

def line.alike(x: L.Line) -> Alike(L.Line.out(x, True{}), L.Line.out(x, False{})):
  match x:
    case L.Line{+l, +rev, _, _}: main.alike(L.Link.main(l), l, Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))), L.Puts.tell(rev, L.Said{Nil{}, Nil{}}))

def out.alike(+l: L.Link) -> Alike(L.Link.out_of(l, True{}), L.Link.out_of(l, False{})):
  line.alike(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})))

# each lemma gives its fact back, since a proof has it once
def quiet.of(+p: X.P(), w: Ro.Tell, h: Fa.Told.goes_on(p, Some{w})) -> Quiet(w) & Fa.Told.goes_on(p, Some{w}):
  match w:
    case Ro.Tell{_, Nil{}, Ro.Last.ask{_}}: (Unit{}, h)
    case Ro.Tell{_, Nil{}, Ro.Last.go{}}: (Unit{}, h)
    case Ro.Tell{_, Nil{}, Ro.Last.wait{_}}: Empty.absurd(Empty & Empty, h)
    case Ro.Tell{_, Con{_, _}, Ro.Last.ask{_}}: Empty.absurd(Unit & Empty, h)
    case Ro.Tell{_, Con{_, _}, Ro.Last.go{}}: Empty.absurd(Unit & Empty, h)
    case Ro.Tell{_, Con{_, _}, Ro.Last.wait{_}}: Empty.absurd(Empty & Empty, h)

def swap(-A: Type, -B: Type, -C: Type, x: A & B, c: C) -> A & (B & C):
  (a, b) = x
  (a, (b, c))

def quiet.fst(+p: X.P(), +w: Ro.Tell, -C: Type, h: Fa.Told.goes_on(p, Rd.Tell.read(Ro.Tell.bytes(w))) & C) -> Quiet(w) & (Fa.Told.goes_on(p, Rd.Tell.read(Ro.Tell.bytes(w))) & C):
  (on, c) = h
  +e: {Rd.Tell.read(Ro.Tell.bytes(w)) == Some{w} : Maybe<&2, Ro.Tell>} = Me.tell.back(w)
  %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(Ro.Tell.bytes(w)), Some{w}, e) : Quiet(w) & (Fa.Told.goes_on(p, _) & C)
  swap(Quiet(w), Fa.Told.goes_on(p, Some{w}), C, quiet.of(p, w, (%e : Fa.Told.goes_on(p, _); on)), c)

def Said(b: Bool, p: X.P(), w: Ro.Tell) -> Ne.MP():
  +p = p
  Some{Bool.pick(H.Pulse<X.P()>, b, H.Pulse.end{p, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{p, Ro.Tell.bytes(w)})}

def pulse.eq(+p: X.P(), +w: Ro.Tell, +u: Ro.Tell, -C: Type, e: Quiet(w) -> {w == u : Ro.Tell}, h: Quiet(w) & C) -> {Said(False{}, p, w) == Said(False{}, p, u) : Ne.MP()} & C:
  (q, c) = h
  (Equal.cong(Ro.Tell, Ne.MP(), z => Said(False{}, p, z), w, u, e(q)), c)

def pulse.if(b: Bool, -F: Si.Bytes() -> X.P() -> Type, -rs: Si.Bytes(), +p: X.P(), +w: Ro.Tell, +u: Ro.Tell, e: Quiet(w) -> {w == u : Ro.Tell}, h: Fa.Said.goes_on(F, rs, Said(b, p, w))) -> {Said(b, p, w) == Said(b, p, u) : Ne.MP()} & Fa.Said.goes_on(F, rs, Said(b, p, w)):
  match b:
    case True{}: ({==}, h)
    case False{}: pulse.eq(p, w, u, Fa.Said.goes_on(F, rs, Said(False{}, p, w)), e, quiet.fst(p, w, Fa.Told.next(F, p, Rd.Tell.read(Ro.Tell.bytes(w)), rs), h))

def pulse.alike(o1: L.Out, o2: L.Out, y: Ne.Y, -F: Si.Bytes() -> X.P() -> Type, -rs: Si.Bytes(), a: Alike(o1, o2), h: Fa.Said.goes_on(F, rs, N.Out.pulse(~I.X, ~I.X, o1, Ne.both(y, Nil{})))) ->
  {N.Out.pulse(~I.X, ~I.X, o1, Ne.both(y, Nil{})) == N.Out.pulse(~I.X, ~I.X, o2, Ne.both(y, Nil{})) : Ne.MP()} & Fa.Said.goes_on(F, rs, N.Out.pulse(~I.X, ~I.X, o1, Ne.both(y, Nil{}))):
  match o1 o2 y:
    case L.Out{+l1, +w1} L.Out{+l2, +w2} Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      (+e, same) = a
      +old: X.P() = Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{})
      %e : {N.Out.pulse(~I.X, ~I.X, L.Out{l1, w1}, old) == N.Out.pulse(~I.X, ~I.X, L.Out{_, w2}, old) : Ne.MP()} & Fa.Said.goes_on(F, rs, N.Out.pulse(~I.X, ~I.X, L.Out{l1, w1}, old))
      +k: N.Heap<T.Bytes()> = N.Heap.free(~T.Bytes(), L.Link.gone(l1), z)
      pulse.if(L.Link.is_full(l1) || N.Heap.is_full(T.Bytes(), k), F, rs, Ne.both(Ne.Y{ya, yb, L.Link.with_gone(l1, Nil{}), k, la, ra, lb, rb}, Nil{}), w1, w2, same, h)

def flat.goes(+y: Ne.Y, -F: Si.Bytes() -> X.P() -> Type, -rs: Si.Bytes(), h: Si.Flat(y) & Fa.Said.goes_on(F, rs, Si.last()(Ne.both(y, Nil{})))) -> Si.Flat(y) & Fa.Said.goes_on(F, rs, Ne.said(y, Nil{})):
  (+e, goes) = h
  (e, (%e : Fa.Said.goes_on(F, rs, _); goes))

# LEMMA
def flat(+y: Ne.Y, -F: Si.Bytes() -> X.P() -> Type, -rs: Si.Bytes(), h: Fa.Said.goes_on(F, rs, N.Both.say(~I.X, ~I.X, Ne.both(y, Nil{}), Nil{}, True{}))) -> Si.Flat(y) & Fa.Said.goes_on(F, rs, Ne.said(y, Nil{})):
  +p: X.P() = Ne.both(y, Nil{})
  +s: Ne.Y = Ne.started(y)
  +ps: X.P() = Ne.both(s, Nil{})
  +e1: {Fa.started(p) == ps : X.P()} = Ne.started.is(y, Nil{})
  +e2: {N.Both.link(~I.X, ~I.X, ps) == Ne.link(s) : L.Link} = Ne.link.is(s, Nil{})
  flat.goes(y, F, rs,
    (%Ne.say.is(y, Nil{}) : {N.Both.say(~I.X, ~I.X, p, Nil{}, True{}) == _ : Ne.MP()} & Fa.Said.goes_on(F, rs, N.Both.say(~I.X, ~I.X, p, Nil{}, True{}));
     %Equal.sym(X.P(), Fa.started(p), ps, e1) : {N.Both.out(~I.X, ~I.X, _, True{}) == N.Both.out(~I.X, ~I.X, _, False{}) : Ne.MP()} & Fa.Said.goes_on(F, rs, N.Both.out(~I.X, ~I.X, _, True{}));
     %Equal.sym(L.Link, N.Both.link(~I.X, ~I.X, ps), Ne.link(s), e2) :
       {N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, True{}), ps) == N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, False{}), ps) : Ne.MP()} & Fa.Said.goes_on(F, rs, N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, True{}), ps));
     pulse.alike(L.Link.out_of(Ne.link(s), True{}), L.Link.out_of(Ne.link(s), False{}), s, F, rs, out.alike(Ne.link(s)),
       (%e2 : Fa.Said.goes_on(F, rs, N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, True{}), ps));
        %e1 : Fa.Said.goes_on(F, rs, N.Both.out(~I.X, ~I.X, _, True{}));
        h))))

# A full pair
# -----------

def left.heap(o: L.Out, y: Ne.Y) -> {Ne.heap(Ne.left(o, y)) == N.Heap.free(~T.Bytes(), L.Link.gone(Ne.Out.l(o)), Ne.heap(y)) : N.Heap<T.Bytes()>}:
  match o y:
    case L.Out{_, _} Ne.Y{_, _, _, _, _, _, _, _}: {==}

def out.l(o: L.Out) -> {Ne.Out.l(o) == Fu.go.Out.l(o) : L.Link}:
  match o:
    case L.Out{_, _}: {==}

def launch.l(x: L.Launch) -> {Ne.Launch.l(x) == Fu.Launch.l(x) : L.Link}:
  match x:
    case L.Launch{_, _}: {==}

def launched(+l: L.Link, +w: L.Who) -> Fu.E(l, Ne.Launch.l(L.Link.launch(l, w))):
  %Equal.sym(L.Link, Ne.Launch.l(L.Link.launch(l, w)), Fu.Launch.l(L.Link.launch(l, w)), launch.l(L.Link.launch(l, w))) : Fu.E(l, _)
  Fu.go.launch(l, w)

def outed(+l: L.Link) -> Fu.E(l, Ne.Out.l(L.Link.out_of(l, False{}))):
  %Equal.sym(L.Link, Ne.Out.l(L.Link.out_of(l, False{})), Fu.go.Out.l(L.Link.out_of(l, False{})), out.l(L.Link.out_of(l, False{}))) : Fu.E(l, _)
  Fu.go.out_of(l, False{})

def Full(+y: Ne.Y) -> Bool:
  L.Link.is_full(Ne.link(y)) || N.Heap.is_full(T.Bytes(), Ne.heap(y))

# LEMMA: the pair is full before its start when it is full after its message
def full.is(y: Ne.Y) -> {Ne.full(y) == Full(y) : Bool}:
  match y:
    case Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +c: L.Link = L.Link.clean(l)
      +l2: L.Link = Ne.Launch.l(L.Link.launch(c, L.Who.two{}))
      +l1: L.Link = Ne.Launch.l(L.Link.launch(l2, L.Who.one{}))
      +o: L.Out = L.Link.out_of(l1, False{})
      +e: Fu.E(l, Ne.Out.l(o)) = Fu.tr(l, c, Ne.Out.l(o), Fu.clean(l), Fu.tr(c, l2, Ne.Out.l(o), launched(c, L.Who.two{}), Fu.tr(l2, l1, Ne.Out.l(o), launched(l2, L.Who.one{}), outed(l1))))
      +s: Ne.Y = Ne.started(y)
      %Equal.sym(N.Heap<T.Bytes()>, Ne.heap(Ne.left(o, s)), N.Heap.free(~T.Bytes(), L.Link.gone(Ne.Out.l(o)), z), left.heap(o, s)) : {L.Link.is_full(Ne.Out.l(o)) || N.Heap.is_full(T.Bytes(), _) == Full(y) : Bool}
      %Equal.sym(Bool, N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(Ne.Out.l(o)), z)), N.Heap.is_full(T.Bytes(), z), Ou.free.full(L.Link.gone(Ne.Out.l(o)), z)) : {L.Link.is_full(Ne.Out.l(o)) || _ == Full(y) : Bool}
      Equal.cong(U32, Bool, n => U32.is_eq(n, 4294967295) || N.Heap.is_full(T.Bytes(), z), Fu.top(Ne.Out.l(o)), Fu.top(l), e)

def pulse.same(b: Bool, +p: X.P(), +w: Ro.Tell, +u: Ro.Tell, e: {b == True{} : Bool}) -> {Said(b, p, w) == Said(b, p, u) : Ne.MP()}:
  match b:
    case True{}: {==}
    case False{}: K.ff({Said(False{}, p, w) == Said(False{}, p, u) : Ne.MP()}, e)

def pulse.full(o1: L.Out, o2: L.Out, y: Ne.Y, a: Alike(o1, o2), e: {L.Link.is_full(Ne.Out.l(o2)) || N.Heap.is_full(T.Bytes(), Ne.heap(Ne.left(o2, y))) == True{} : Bool}) ->
  {N.Out.pulse(~I.X, ~I.X, o1, Ne.both(y, Nil{})) == N.Out.pulse(~I.X, ~I.X, o2, Ne.both(y, Nil{})) : Ne.MP()}:
  match o1 o2 y:
    case L.Out{+l1, +w1} L.Out{+l2, +w2} Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      (+e1, _) = a
      +old: X.P() = Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{})
      %Equal.sym(L.Link, l1, l2, e1) : {N.Out.pulse(~I.X, ~I.X, L.Out{_, w1}, old) == N.Out.pulse(~I.X, ~I.X, L.Out{l2, w2}, old) : Ne.MP()}
      +k: N.Heap<T.Bytes()> = N.Heap.free(~T.Bytes(), L.Link.gone(l2), z)
      pulse.same(L.Link.is_full(l2) || N.Heap.is_full(T.Bytes(), k), Ne.both(Ne.Y{ya, yb, L.Link.with_gone(l2, Nil{}), k, la, ra, lb, rb}, Nil{}), w1, w2, e)

def flat.full(+y: Ne.Y, e: {Ne.full(y) == True{} : Bool}) -> Si.Flat(y):
  +p: X.P() = Ne.both(y, Nil{})
  +s: Ne.Y = Ne.started(y)
  +ps: X.P() = Ne.both(s, Nil{})
  %Ne.say.is(y, Nil{}) : {N.Both.say(~I.X, ~I.X, p, Nil{}, True{}) == _ : Ne.MP()}
  %Equal.sym(X.P(), Fa.started(p), ps, Ne.started.is(y, Nil{})) : {N.Both.out(~I.X, ~I.X, _, True{}) == N.Both.out(~I.X, ~I.X, _, False{}) : Ne.MP()}
  %Equal.sym(L.Link, N.Both.link(~I.X, ~I.X, ps), Ne.link(s), Ne.link.is(s, Nil{})) : {N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, True{}), ps) == N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, False{}), ps) : Ne.MP()}
  pulse.full(L.Link.out_of(Ne.link(s), True{}), L.Link.out_of(Ne.link(s), False{}), s, out.alike(Ne.link(s)), e)

# The step without a choice
# -------------------------

def is.con(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{_, _}: True{}

def con.nil(-A: Data, -G: Type, -x: A, -xs: List<&2, A>, e: {Con{x, xs} == Nil{} : List<&2, A>}) -> G:
  K.ft(G, Equal.cong(List<&2, A>, Bool, z => is.con(A, z), Con{x, xs}, Nil{}, e))

# who the pair takes in then
def Lasts(has_user: Bool) -> List<&2, N.Take>:
  match has_user:
    case True{}: Nil{}
    case False{}: [Ne.taker(L.Who.one{}, False{})]

def next.last(b: Bool, +p: X.P(), +row: Ne.Row()) ->
  {N.Both.next(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Next.of(Nil{}, b), row, 0n, p)
    == Ne.takes(Lasts(b), Fa.heard(p, row, 0n, Nil{}), Si.last()) : Ne.MP()}:
  match b:
    case True{}: {==}
    case False{}: {==}

# LEMMA
def drive(+y: Ne.Y, +row: Ne.Row()) -> {X.drive(Ne.both(y, Nil{}), row) == Ne.takes(Lasts(N.Says.has_user(T.Bytes(), row)), Fa.heard(Ne.both(y, Nil{}), row, 0n, Nil{}), Si.last()) : Ne.MP()}:
  match y:
    case Ne.Y{+a, +b, +l, +z, +la, +ra, +lb, +rb}:
      +p: X.P() = Ne.both(Ne.Y{a, b, l, z, la, ra, lb, rb}, Nil{})
      %Equal.sym(Maybe<&2, Ne.Row()>, Rd.Says.all(Ro.Says.bytes(row)), Some{row}, Cm.says.back(row)) :
        {N.Both.hear(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, _, 0n, p)
          == Ne.takes(Lasts(N.Says.has_user(T.Bytes(), row)), Fa.heard(p, row, 0n, Nil{}), Si.last()) : Ne.MP()}
      next.last(N.Says.has_user(T.Bytes(), row), p, row)

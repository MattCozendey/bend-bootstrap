# The pair of two roles is a pair of machines of the host
# =======================================================
#
# A role is a machine of the host in the sense of Into (top_text.bend). Here the whole session is the same for both.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../Wasm/Model/host.bend as Wh
import ../Model/host.bend as H
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../read.bend as Rd
import ../role.bend as Ro
import ./top_text.bend as X
import ./top_exact.bend as Ex
import ./top_nest.bend as Ne
import ./top_sim.bend as Si

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# f: the fuel of each step of a role
def both(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, +f: Nat, x: N.Both<A, B>) -> X.P():
  match x:
    case N.Both{a, b, l, h, xa, xb, cs}: N.Both{into_a(f)(a), into_b(f)(b), l, h, xa, xb, cs}

def pulse(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, +f: Nat, m: N.Pulses(A, B)) -> Ne.MP():
  match m:
    case None{}: None{}
    case Some{H.Pulse.reply{x, bs}}: Some{H.Pulse.reply{both(~A, ~B, ~into_a, ~into_b, f, x), bs}}
    case Some{H.Pulse.end{x, o}}: Some{H.Pulse.end{both(~A, ~B, ~into_a, ~into_b, f, x), o}}

# A message
# ---------

def Reads(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~into: Nat -> A -> I.X) -> Type:
  @+f: Nat -> @+x: A -> @+a: Nat -> @+n: Nat -> {I.read(into(f)(x), a, n) == read(x)(a)(n) : MB()}

def last.is(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~into: Nat -> A -> I.X, ~reads: Reads(~A, ~read, ~into), last: Ro.Last, +f: Nat, +y: A, +h: N.Heap<T.Bytes()>) ->
  {N.Last.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, last, into(f)(y), h) == N.Last.name(~T.Bytes(), ~A, ~read, ~Nil{}, last, y, h) : N.Asked<T.Bytes()>}:
  match last:
    case Ro.Last.ask{Ro.Spot{+a, +n}}: Equal.cong(MB(), N.Asked<T.Bytes()>, z => N.Asked.of(T.Bytes(), N.Heap.add(~T.Bytes(), h, Maybe.default(&2, T.Bytes(), z, Nil{})), n), I.read(into(f)(y), a, n), read(y)(a)(n), reads(f)(y)(a)(n))
    case Ro.Last.go{}: {==}
    case Ro.Last.wait{_}: {==}

def parts.is(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~into: Nat -> A -> I.X, ~reads: Reads(~A, ~read, ~into), es: List<&2, Ro.Entry>, p: N.Parts<T.Bytes()>, +f: Nat, +y: A) ->
  {N.Parts.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, es, into(f)(y), p) == N.Parts.name(~T.Bytes(), ~A, ~read, ~Nil{}, es, y, p) : N.Parts<T.Bytes()>}:
  match es p:
    case Nil{} N.Parts{_, _}: {==}
    case Con{Ro.Entry.retire{+k}, +rest} N.Parts{+h, +rev}: parts.is(~A, ~read, ~into, ~reads, rest, N.Parts{h, Con{L.Part.retire{k}, rev}}, f, y)
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} N.Parts{+h, +rev}:
      %Equal.sym(MB(), I.read(into(f)(y), a, n), read(y)(a)(n), reads(f)(y)(a)(n)) :
        {N.Parts.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, rest, into(f)(y), N.Parts.block(T.Bytes(), N.Heap.add(~T.Bytes(), h, Maybe.default(&2, T.Bytes(), _, Nil{})), k, kids, n, rev))
          == N.Parts.name(~T.Bytes(), ~A, ~read, ~Nil{}, rest, y, N.Parts.block(T.Bytes(), N.Heap.add(~T.Bytes(), h, Maybe.default(&2, T.Bytes(), read(y)(a)(n), Nil{})), k, kids, n, rev)) : N.Parts<T.Bytes()>}
      parts.is(~A, ~read, ~into, ~reads, rest, N.Parts.block(T.Bytes(), N.Heap.add(~T.Bytes(), h, Maybe.default(&2, T.Bytes(), read(y)(a)(n), Nil{})), k, kids, n, rev), f, y)

def parts.told(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, p: N.Parts<T.Bytes()>, w: L.Who, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs(), -es: List<&2, Ro.Entry>, -ns: List<&2, Ro.Note>, -last: Ro.Last, -q: Maybe<&2, L.Body>) ->
  {N.Parts.told(~I.X, ~I.X, p, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), w, es, ns, last, q) == both(~A, ~B, ~into_a, ~into_b, f, N.Parts.told(~A, ~B, p, N.Both{a, b, l, h, xa, xb, cs}, w, es, ns, last, q)) : X.P()}:
  match p w:
    case N.Parts{_, _} L.Who.one{}: {==}
    case N.Parts{_, _} L.Who.two{}: {==}
    case N.Parts{_, _} L.Who.out{}: {==}

# y: the state of the role that said it, one of type C
def asked.told(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~C: Data, ~read: C -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~into: Nat -> C -> I.X, ~reads: Reads(~C, ~read, ~into), k: N.Asked<T.Bytes()>, +y: C, +w: L.Who, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +last: Ro.Last) ->
  {N.Asked.told(~I.X, ~I.X, ~I.X, ~I.read, k, into(f)(y), both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), w, es, ns, last) == both(~A, ~B, ~into_a, ~into_b, f, N.Asked.told(~A, ~B, ~C, ~read, k, y, N.Both{a, b, l, h, xa, xb, cs}, w, es, ns, last)) : X.P()}:
  match k:
    case N.Asked{+h1, +q}:
      +p: N.Parts<T.Bytes()> = N.Parts.name(~T.Bytes(), ~C, ~read, ~Nil{}, es, y, N.Parts{h1, Nil{}})
      %Equal.sym(N.Parts<T.Bytes()>, N.Parts.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, es, into(f)(y), N.Parts{h1, Nil{}}), p, parts.is(~C, ~read, ~into, ~reads, es, N.Parts{h1, Nil{}}, f, y)) :
        {N.Parts.told(~I.X, ~I.X, _, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), w, es, ns, last, q) == both(~A, ~B, ~into_a, ~into_b, f, N.Parts.told(~A, ~B, p, N.Both{a, b, l, h, xa, xb, cs}, w, es, ns, last, q)) : X.P()}
      parts.told(~A, ~B, ~into_a, ~into_b, p, w, f, a, b, l, h, xa, xb, cs, es, ns, last, q)

def told.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~C: Data, ~read: C -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~into: Nat -> C -> I.X, ~reads: Reads(~C, ~read, ~into), t: Ro.Tell, +y: C, +w: L.Who, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs()) ->
  {N.Both.told(~I.X, ~I.X, ~I.X, ~I.read, t, into(f)(y), both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), w) == both(~A, ~B, ~into_a, ~into_b, f, N.Both.told(~A, ~B, ~C, ~read, t, y, N.Both{a, b, l, h, xa, xb, cs}, w)) : X.P()}:
  match t:
    case Ro.Tell{+es, +ns, +last}:
      +k: N.Asked<T.Bytes()> = N.Last.name(~T.Bytes(), ~C, ~read, ~Nil{}, last, y, h)
      %Equal.sym(N.Asked<T.Bytes()>, N.Last.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, last, into(f)(y), h), k, last.is(~C, ~read, ~into, ~reads, last, f, y, h)) :
        {N.Asked.told(~I.X, ~I.X, ~I.X, ~I.read, _, into(f)(y), both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), w, es, ns, last) == both(~A, ~B, ~into_a, ~into_b, f, N.Asked.told(~A, ~B, ~C, ~read, k, y, N.Both{a, b, l, h, xa, xb, cs}, w, es, ns, last)) : X.P()}
      asked.told(~A, ~B, ~into_a, ~into_b, ~C, ~read, ~into, ~reads, k, y, w, f, a, b, l, h, xa, xb, cs, es, ns, last)

# The step of a role
# ------------------

def end.if(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, c: Bool, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs(), +w: L.Who, +o: Oc.Outcome, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.end.if(~I.X, ~I.X, c, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), w, o, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.end.if(~A, ~B, c, N.Both{a, b, l, h, xa, xb, cs}, w, o, next)) : Ne.MP()}:
  match c:
    case True{}: {==}
    case False{}: e(N.Both{a, b, L.Link.died(l, w), h, xa, xb, cs})

def end.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, +f: Nat, x: N.Both<A, B>, +w: L.Who, +o: Oc.Outcome, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.end(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x), w, o, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.end(~A, ~B, x, w, o, next)) : Ne.MP()}:
  match x:
    case N.Both{+a, +b, +l, +h, +xa, +xb, +cs}: end.if(~A, ~B, ~into_a, ~into_b, (L.Link.main(l) && L.Who.is_same(w, L.Who.one{})) || N.Outcome.is_short(o), f, a, b, l, h, xa, xb, cs, w, o, next, after, e)

def heard.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~C: Data, ~read: C -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~into: Nat -> C -> I.X, ~reads: Reads(~C, ~read, ~into), t: Maybe<&2, Ro.Tell>, +y: C, x: N.Both<A, B>, +w: L.Who, +f: Nat, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Tell.heard(~I.X, ~I.X, ~I.X, ~I.read, t, into(f)(y), both(~A, ~B, ~into_a, ~into_b, f, x), w, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Tell.heard(~A, ~B, ~C, ~read, t, y, x, w, next)) : Ne.MP()}:
  match t x:
    case None{} N.Both{_, _, _, _, _, _, _}: {==}
    case Some{+t} N.Both{+a, +b, +l, +h, +xa, +xb, +cs}:
      +x: N.Both<A, B> = N.Both{a, b, l, h, xa, xb, cs}
      Equal.trans(Ne.MP(), after(N.Both.told(~I.X, ~I.X, ~I.X, ~I.read, t, into(f)(y), both(~A, ~B, ~into_a, ~into_b, f, x), w)), after(both(~A, ~B, ~into_a, ~into_b, f, N.Both.told(~A, ~B, ~C, ~read, t, y, x, w))), pulse(~A, ~B, ~into_a, ~into_b, f, next(N.Both.told(~A, ~B, ~C, ~read, t, y, x, w))),
        Equal.cong(X.P(), Ne.MP(), z => after(z), N.Both.told(~I.X, ~I.X, ~I.X, ~I.read, t, into(f)(y), both(~A, ~B, ~into_a, ~into_b, f, x), w), both(~A, ~B, ~into_a, ~into_b, f, N.Both.told(~A, ~B, ~C, ~read, t, y, x, w)), told.is(~A, ~B, ~into_a, ~into_b, ~C, ~read, ~into, ~reads, t, y, w, f, a, b, l, h, xa, xb, cs)),
        e(N.Both.told(~A, ~B, ~C, ~read, t, y, x, w)))

def Steps(~A: Data, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X) -> Type:
  @+l: H.Live -> @+m: Bool -> @+f: Nat -> @+x: A -> @+bs: T.Bytes() -> {I.step(l, m, into(f)(x), bs) == I.wrap(A, drive(l)(m)(f)(x)(bs), into(f)) : Ne.MX()}

def fst(-P: Type, -Q: Type, h: P & Q) -> P:
  (a, _) = h
  a

def snd(-P: Type, -Q: Type, h: P & Q) -> Q:
  (_, b) = h
  b

def taken.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), p: Maybe<&2, H.Pulse<A>>, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs(), -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, I.wrap(A, p, into_a(f)), y => N.Both{y, into_b(f)(b), l, h, xa, xb, cs}, L.Who.one{}, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.taken(~A, ~B, ~A, ~read_a, p, y => N.Both{y, b, l, h, xa, xb, cs}, L.Who.one{}, next)) : Ne.MP()}:
  match p:
    case None{}: {==}
    case Some{H.Pulse.reply{+y, +bs}}: heard.is(~A, ~B, ~into_a, ~into_b, ~A, ~read_a, ~into_a, ~fst(Reads(~A, ~read_a, ~into_a), Steps(~A, ~drive_a, ~into_a), is_a), Rd.Tell.read(bs), y, N.Both{y, b, l, h, xa, xb, cs}, L.Who.one{}, f, next, after, e)
    case Some{H.Pulse.end{+y, +o}}: end.is(~A, ~B, ~into_a, ~into_b, f, N.Both{y, b, l, h, xa, xb, cs}, L.Who.one{}, o, next, after, e)

def taken.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), p: Maybe<&2, H.Pulse<B>>, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs(), -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, I.wrap(B, p, into_b(f)), y => N.Both{into_a(f)(a), y, l, h, xa, xb, cs}, L.Who.two{}, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.taken(~A, ~B, ~B, ~read_b, p, y => N.Both{a, y, l, h, xa, xb, cs}, L.Who.two{}, next)) : Ne.MP()}:
  match p:
    case None{}: {==}
    case Some{H.Pulse.reply{+y, +bs}}: heard.is(~A, ~B, ~into_a, ~into_b, ~B, ~read_b, ~into_b, ~fst(Reads(~B, ~read_b, ~into_b), Steps(~B, ~drive_b, ~into_b), is_b), Rd.Tell.read(bs), y, N.Both{a, y, l, h, xa, xb, cs}, L.Who.two{}, f, next, after, e)
    case Some{H.Pulse.end{+y, +o}}: end.is(~A, ~B, ~into_a, ~into_b, f, N.Both{a, y, l, h, xa, xb, cs}, L.Who.two{}, o, next, after, e)

def act.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +cs: Si.Cs(), +live: H.Live, +mapped: Bool, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.one{}}, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, N.Held{lent, row}, N.Held{lb, rb}, cs}), 0n, live, mapped, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.one{}}, N.Both{a, b, l, h, N.Held{lent, row}, N.Held{lb, rb}, cs}, f, live, mapped, next)) : Ne.MP()}:
  +lv: H.Live = N.Live.of(live, Ro.Lent.by(R.Reach.never{}, lent))
  %Equal.sym(Ne.MX(), I.step(lv, False{}, into_a(f)(a), row), I.wrap(A, drive_a(lv)(False{})(f)(a)(row), into_a(f)), snd(Reads(~A, ~read_a, ~into_a), Steps(~A, ~drive_a, ~into_a), is_a)(lv)(False{})(f)(a)(row)) :
    {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{y, into_b(f)(b), L.Link.taken(l, L.Who.one{}), h, N.Held{lent, Nil{}}, N.Held{lb, rb}, cs}, L.Who.one{}, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.taken(~A, ~B, ~A, ~read_a, drive_a(lv)(False{})(f)(a)(row), y => N.Both{y, b, L.Link.taken(l, L.Who.one{}), h, N.Held{lent, Nil{}}, N.Held{lb, rb}, cs}, L.Who.one{}, next)) : Ne.MP()}
  taken.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, drive_a(lv)(False{})(f)(a)(row), f, a, b, L.Link.taken(l, L.Who.one{}), h, N.Held{lent, Nil{}}, N.Held{lb, rb}, cs, next, after, e)

def act.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +cs: Si.Cs(), +live: H.Live, +mapped: Bool, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.two{}}, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, N.Held{lent, row}, cs}), 0n, live, mapped, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.two{}}, N.Both{a, b, l, h, xa, N.Held{lent, row}, cs}, f, live, mapped, next)) : Ne.MP()}:
  +lv: H.Live = N.Live.of(live, Ro.Lent.by(R.Reach.never{}, lent))
  %Equal.sym(Ne.MX(), I.step(lv, False{}, into_b(f)(b), row), I.wrap(B, drive_b(lv)(False{})(f)(b)(row), into_b(f)), snd(Reads(~B, ~read_b, ~into_b), Steps(~B, ~drive_b, ~into_b), is_b)(lv)(False{})(f)(b)(row)) :
    {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{into_a(f)(a), y, L.Link.taken(l, L.Who.two{}), h, xa, N.Held{lent, Nil{}}, cs}, L.Who.two{}, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.taken(~A, ~B, ~B, ~read_b, drive_b(lv)(False{})(f)(b)(row), y => N.Both{a, y, L.Link.taken(l, L.Who.two{}), h, xa, N.Held{lent, Nil{}}, cs}, L.Who.two{}, next)) : Ne.MP()}
  taken.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, drive_b(lv)(False{})(f)(b)(row), f, a, b, L.Link.taken(l, L.Who.two{}), h, xa, N.Held{lent, Nil{}}, cs, next, after, e)

def act.out(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +cs: Si.Cs(), +live: H.Live, +mapped: Bool, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.out{}}, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, N.Held{lent, row}, cs}), 0n, live, mapped, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.out{}}, N.Both{a, b, l, h, xa, N.Held{lent, row}, cs}, f, live, mapped, next)) : Ne.MP()}:
  +lv: H.Live = N.Live.of(live, Ro.Lent.by(R.Reach.never{}, lent))
  %Equal.sym(Ne.MX(), I.step(lv, False{}, into_b(f)(b), row), I.wrap(B, drive_b(lv)(False{})(f)(b)(row), into_b(f)), snd(Reads(~B, ~read_b, ~into_b), Steps(~B, ~drive_b, ~into_b), is_b)(lv)(False{})(f)(b)(row)) :
    {N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, _, y => N.Both{into_a(f)(a), y, L.Link.taken(l, L.Who.two{}), h, xa, N.Held{lent, Nil{}}, cs}, L.Who.two{}, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.taken(~A, ~B, ~B, ~read_b, drive_b(lv)(False{})(f)(b)(row), y => N.Both{a, y, L.Link.taken(l, L.Who.two{}), h, xa, N.Held{lent, Nil{}}, cs}, L.Who.two{}, next)) : Ne.MP()}
  taken.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, drive_b(lv)(False{})(f)(b)(row), f, a, b, L.Link.taken(l, L.Who.two{}), h, xa, N.Held{lent, Nil{}}, cs, next, after, e)

def act.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), act: L.Act, xa: N.Held, xb: N.Held, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +cs: Si.Cs(), +live: H.Live, +mapped: Bool, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, act, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), 0n, live, mapped, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, act, N.Both{a, b, l, h, xa, xb, cs}, f, live, mapped, next)) : Ne.MP()}:
  match act xa xb:
    case L.Act.take{L.Who.one{}} N.Held{+lent, +row} N.Held{+lb, +rb}: act.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, f, a, b, l, h, lent, row, lb, rb, cs, live, mapped, next, after, e)
    case L.Act.take{L.Who.two{}} +xa N.Held{+lent, +row}: act.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, f, a, b, l, h, xa, lent, row, cs, live, mapped, next, after, e)
    case L.Act.take{L.Who.out{}} +xa N.Held{+lent, +row}: act.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, f, a, b, l, h, xa, lent, row, cs, live, mapped, next, after, e)
    case L.Act.wake{+c} +xa +xb: e(N.Both{a, b, L.Link.wake(l, c), h, xa, xb, cs})
    case L.Act.idle{} +xa +xb: e(N.Both{a, b, l, h, xa, xb, cs})

def acting.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), g: L.Acting, +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs(), +live: H.Live, +mapped: Bool, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, g, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs}), 0n, live, mapped, after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, g, N.Both{a, b, l, h, xa, xb, cs}, f, live, mapped, next)) : Ne.MP()}:
  match g:
    case L.Acting{+k, +act}: act.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, act, xa, xb, f, a, b, k, h, cs, live, mapped, next, after, e)

def take.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), t: N.Take, x: N.Both<A, B>, +f: Nat, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.take(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, t, 0n, both(~A, ~B, ~into_a, ~into_b, f, x), after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.take(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, t, f, x, next)) : Ne.MP()}:
  match t x:
    case N.Take{L.Who.one{}, _, _, True{}} +x: end.is(~A, ~B, ~into_a, ~into_b, f, x, L.Who.one{}, Oc.Outcome.no_result{}, next, after, e)
    case N.Take{L.Who.two{}, _, _, True{}} +x: end.is(~A, ~B, ~into_a, ~into_b, f, x, L.Who.two{}, Oc.Outcome.no_result{}, next, after, e)
    case N.Take{L.Who.out{}, +live, +mapped, True{}} N.Both{+a, +b, +l, +h, +xa, +xb, +cs}: acting.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, L.Link.act(l, L.Who.out{}), f, a, b, l, h, xa, xb, cs, live, mapped, next, after, e)
    case N.Take{L.Who.one{}, +live, +mapped, False{}} N.Both{+a, +b, +l, +h, +xa, +xb, +cs}: acting.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, L.Link.act(l, L.Who.one{}), f, a, b, l, h, xa, xb, cs, live, mapped, next, after, e)
    case N.Take{L.Who.two{}, +live, +mapped, False{}} N.Both{+a, +b, +l, +h, +xa, +xb, +cs}: acting.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, L.Link.act(l, L.Who.two{}), f, a, b, l, h, xa, xb, cs, live, mapped, next, after, e)
    case N.Take{L.Who.out{}, +live, +mapped, False{}} N.Both{+a, +b, +l, +h, +xa, +xb, +cs}: acting.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, L.Link.act(l, L.Who.out{}), f, a, b, l, h, xa, xb, cs, live, mapped, next, after, e)

def takes.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), ts: List<&2, N.Take>, +x: N.Both<A, B>, +f: Nat, -next: N.Both<A, B> -> N.Pulses(A, B), -after: Ne.Next(), e: @+x: N.Both<A, B> -> {after(both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, next(x)) : Ne.MP()}) ->
  {N.Both.takes(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ts, 0n, both(~A, ~B, ~into_a, ~into_b, f, x), after) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ts, f, x, next)) : Ne.MP()}:
  match ts:
    case Nil{}: e(x)
    case Con{+t, +rest}:
      take.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, t, x, f, y => N.Both.takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, rest, f, y, next), y => N.Both.takes(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, rest, 0n, y, after), +y => takes.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, rest, y, f, next, after, e))

# The pair starts its roles and speaks
# ------------------------------------

def launch.one(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, s: L.Launch, x: N.Both<A, B>, +f: Nat) -> {N.Launch.one(~I.X, ~I.X, s, both(~A, ~B, ~into_a, ~into_b, f, x)) == both(~A, ~B, ~into_a, ~into_b, f, N.Launch.one(~A, ~B, s, x)) : X.P()}:
  match s x:
    case L.Launch{_, _} N.Both{_, _, _, _, _, _, _}: {==}

def launch.two(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, s: L.Launch, x: N.Both<A, B>, +f: Nat) -> {N.Launch.two(~I.X, ~I.X, s, both(~A, ~B, ~into_a, ~into_b, f, x)) == both(~A, ~B, ~into_a, ~into_b, f, N.Launch.two(~A, ~B, s, x)) : X.P()}:
  match s x:
    case L.Launch{_, _} N.Both{_, _, _, _, _, _, _}: {==}

def link.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, x: N.Both<A, B>, -f: Nat) -> {N.Both.link(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x)) == N.Both.link(~A, ~B, x) : L.Link}:
  match x:
    case N.Both{_, _, _, _, _, _, _}: {==}

def one.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, +x: N.Both<A, B>, +f: Nat) -> {N.Both.one(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x)) == both(~A, ~B, ~into_a, ~into_b, f, N.Both.one(~A, ~B, x)) : X.P()}:
  %Equal.sym(L.Link, N.Both.link(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x)), N.Both.link(~A, ~B, x), link.is(~A, ~B, ~into_a, ~into_b, x, f)) : {N.Launch.one(~I.X, ~I.X, L.Link.launch(_, L.Who.one{}), both(~A, ~B, ~into_a, ~into_b, f, x)) == both(~A, ~B, ~into_a, ~into_b, f, N.Both.one(~A, ~B, x)) : X.P()}
  launch.one(~A, ~B, ~into_a, ~into_b, L.Link.launch(N.Both.link(~A, ~B, x), L.Who.one{}), x, f)

def two.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, +x: N.Both<A, B>, +f: Nat) -> {N.Both.two(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x)) == both(~A, ~B, ~into_a, ~into_b, f, N.Both.two(~A, ~B, x)) : X.P()}:
  %Equal.sym(L.Link, N.Both.link(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x)), N.Both.link(~A, ~B, x), link.is(~A, ~B, ~into_a, ~into_b, x, f)) : {N.Launch.two(~I.X, ~I.X, L.Link.launch(_, L.Who.two{}), both(~A, ~B, ~into_a, ~into_b, f, x)) == both(~A, ~B, ~into_a, ~into_b, f, N.Both.two(~A, ~B, x)) : X.P()}
  launch.two(~A, ~B, ~into_a, ~into_b, L.Link.launch(N.Both.link(~A, ~B, x), L.Who.two{}), x, f)

def pick.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, c: Bool, -f: Nat, -x: N.Both<A, B>, -bs: T.Bytes()) ->
  {Some{Bool.pick(H.Pulse<X.P()>, c, H.Pulse.end{both(~A, ~B, ~into_a, ~into_b, f, x), Oc.Outcome.out_of_memory{}}, H.Pulse.reply{both(~A, ~B, ~into_a, ~into_b, f, x), bs})} == pulse(~A, ~B, ~into_a, ~into_b, f, Some{Bool.pick(H.Pulse<N.Both<A, B>>, c, H.Pulse.end{x, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{x, bs})}) : Ne.MP()}:
  match c:
    case True{}: {==}
    case False{}: {==}

def out.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, o: L.Out, x: N.Both<A, B>, +f: Nat) -> {N.Out.pulse(~I.X, ~I.X, o, both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Out.pulse(~A, ~B, o, x)) : Ne.MP()}:
  match o x:
    case L.Out{+l, +w} N.Both{+a, +b, _, +h, +xa, +xb, +cs}:
      +k: N.Heap<T.Bytes()> = N.Heap.free(~T.Bytes(), L.Link.gone(l), h)
      pick.is(~A, ~B, ~into_a, ~into_b, L.Link.is_full(l) || N.Heap.is_full(T.Bytes(), k), f, N.Both{a, b, L.Link.with_gone(l, Nil{}), k, xa, xb, cs}, Ro.Tell.bytes(w))

def said.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, +x: N.Both<A, B>, +f: Nat, +is_last: Bool) -> {N.Both.out(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x), is_last) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.out(~A, ~B, x, is_last)) : Ne.MP()}:
  %Equal.sym(L.Link, N.Both.link(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x)), N.Both.link(~A, ~B, x), link.is(~A, ~B, ~into_a, ~into_b, x, f)) : {N.Out.pulse(~I.X, ~I.X, L.Link.out_of(_, is_last), both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.out(~A, ~B, x, is_last)) : Ne.MP()}
  out.is(~A, ~B, ~into_a, ~into_b, L.Link.out_of(N.Both.link(~A, ~B, x), is_last), x, f)

def say.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, x: N.Both<A, B>, +f: Nat, +es: List<&2, N.Evict>, +is_last: Bool) -> {N.Both.say(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, x), es, is_last) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.say(~A, ~B, x, es, is_last)) : Ne.MP()}:
  match x:
    case N.Both{+a, +b, +l, +h, +xa, +xb, +cs}:
      +y: N.Both<A, B> = N.Both{a, b, L.Link.clean(N.Evicts.give_up(es, l)), h, xa, xb, cs}
      +y2: N.Both<A, B> = N.Both.two(~A, ~B, y)
      +y1: N.Both<A, B> = N.Both.one(~A, ~B, y2)
      %Equal.sym(X.P(), N.Both.two(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, y)), both(~A, ~B, ~into_a, ~into_b, f, y2), two.is(~A, ~B, ~into_a, ~into_b, y, f)) : {N.Both.out(~I.X, ~I.X, N.Both.one(~I.X, ~I.X, _), is_last) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.out(~A, ~B, y1, is_last)) : Ne.MP()}
      %Equal.sym(X.P(), N.Both.one(~I.X, ~I.X, both(~A, ~B, ~into_a, ~into_b, f, y2)), both(~A, ~B, ~into_a, ~into_b, f, y1), one.is(~A, ~B, ~into_a, ~into_b, y2, f)) : {N.Both.out(~I.X, ~I.X, _, is_last) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.out(~A, ~B, y1, is_last)) : Ne.MP()}
      said.is(~A, ~B, ~into_a, ~into_b, y1, f, is_last)

# The step of the pair
# --------------------

def row.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, s: N.Says<T.Bytes()>, x: N.Both<A, B>, -f: Nat, -places: List<&2, L.Who>, -rest: Si.Cs()) -> {N.Row.heard(~I.X, ~I.X, s, both(~A, ~B, ~into_a, ~into_b, f, x), places, rest) == both(~A, ~B, ~into_a, ~into_b, f, N.Row.heard(~A, ~B, s, x, places, rest)) : X.P()}:
  match s x:
    case N.Says{_, _} N.Both{_, _, _, _, _, _, _}: {==}

def next.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), n: N.Next, +row: Ne.Row(), +f: Nat, +a: A, +b: B, +l: L.Link, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: Si.Cs()) ->
  {N.Both.next(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, n, row, 0n, both(~A, ~B, ~into_a, ~into_b, f, N.Both{a, b, l, h, xa, xb, cs})) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.next(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, n, row, f, N.Both{a, b, l, h, xa, xb, cs})) : Ne.MP()}:
  match n:
    case N.Next{N.Choice{+ts, +places, +es}, +is_last, +rest}:
      +x: N.Both<A, B> = N.Both{a, b, l, h, xa, xb, cs}
      +s: N.Says<T.Bytes()> = N.Says.name(~T.Bytes(), ~Ro.size, row, N.Says{h, Nil{}})
      +y: N.Both<A, B> = N.Row.heard(~A, ~B, s, x, places, rest)
      %Equal.sym(X.P(), N.Row.heard(~I.X, ~I.X, s, both(~A, ~B, ~into_a, ~into_b, f, x), places, rest), both(~A, ~B, ~into_a, ~into_b, f, y), row.is(~A, ~B, ~into_a, ~into_b, s, x, f, places, rest)) :
        {N.Both.takes(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ts, 0n, _, y => N.Both.say(~I.X, ~I.X, y, es, is_last)) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ts, f, y, y => N.Both.say(~A, ~B, y, es, is_last))) : Ne.MP()}
      takes.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, ts, y, f, y => N.Both.say(~A, ~B, y, es, is_last), y => N.Both.say(~I.X, ~I.X, y, es, is_last), +z => say.is(~A, ~B, ~into_a, ~into_b, z, f, es, is_last))

def hear.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), m: Maybe<&2, Ne.Row()>, x: N.Both<A, B>, +f: Nat) -> {N.Both.hear(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, m, 0n, both(~A, ~B, ~into_a, ~into_b, f, x)) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.hear(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, m, f, x)) : Ne.MP()}:
  match m x:
    case None{} N.Both{_, _, _, _, _, _, _}: {==}
    case Some{+ss} N.Both{+a, +b, +l, +h, +xa, +xb, +cs}: next.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, N.Next.of(cs, N.Says.has_user(T.Bytes(), ss)), ss, f, a, b, l, h, xa, xb, cs)

# LEMMA
def drive.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), +x: N.Both<A, B>, +live: H.Live, +mapped: Bool, +f: Nat, +bs: T.Bytes()) ->
  {Si.dr(live, mapped, 0n, both(~A, ~B, ~into_a, ~into_b, f, x), bs) == pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, live, mapped, f, x, bs)) : Ne.MP()}:
  hear.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, Rd.Says.all(bs), x, f)

# The session
# -----------

def read.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, x: N.Both<A, B>, -f: Nat, -a: Nat, -n: Nat) -> {Si.rd(both(~A, ~B, ~into_a, ~into_b, f, x), a, n) == N.Both.read(~A, ~B, x, a, n) : MB()}:
  match x:
    case N.Both{_, _, _, _, _, _, _}: {==}

def asked.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, q: MB(), rs: Si.Bytes(), +x: N.Both<A, B>, +f: Nat, +qs: Si.Bytes(), -m1: X.P() -> Ne.Row() -> Si.Bytes() -> Si.Bytes() -> Ex.Run, -m2: N.Both<A, B> -> Ne.Row() -> Si.Bytes() -> Si.Bytes() -> Ex.Run, e: @+x: N.Both<A, B> -> @+row: Ne.Row() -> @+rs: Si.Bytes() -> @+qs: Si.Bytes() -> {m1(both(~A, ~B, ~into_a, ~into_b, f, x))(row)(rs)(qs) == m2(x)(row)(rs)(qs) : Ex.Run}) -> {Ex.asked(q, rs, qs, m1(both(~A, ~B, ~into_a, ~into_b, f, x))) == Ex.asked(q, rs, qs, m2(x)) : Ex.Run}:
  match q rs:
    case Some{+q} Con{+r, +rest}: e(x)([Ro.Say.response{r}])(rest)(List.append(&2, T.Bytes(), qs, [q]))
    case Some{+q} Nil{}: {==}
    case None{} _: {==}

def message.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, t: Maybe<&2, Ro.Tell>, +x: N.Both<A, B>, +f: Nat, +rs: Si.Bytes(), +qs: Si.Bytes(), -m1: X.P() -> Ne.Row() -> Si.Bytes() -> Si.Bytes() -> Ex.Run, -m2: N.Both<A, B> -> Ne.Row() -> Si.Bytes() -> Si.Bytes() -> Ex.Run, e: @+x: N.Both<A, B> -> @+row: Ne.Row() -> @+rs: Si.Bytes() -> @+qs: Si.Bytes() -> {m1(both(~A, ~B, ~into_a, ~into_b, f, x))(row)(rs)(qs) == m2(x)(row)(rs)(qs) : Ex.Run}) ->
  {Ex.heard(~X.P(), ~Si.rd, t, both(~A, ~B, ~into_a, ~into_b, f, x), rs, qs, m1(both(~A, ~B, ~into_a, ~into_b, f, x))) == Ex.heard(~N.Both<A, B>, ~N.Both.read(~A, ~B), t, x, rs, qs, m2(x)) : Ex.Run}:
  match t:
    case None{}: {==}
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}}: e(x)(Nil{})(rs)(qs)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{+a, +n}}}}:
      %Equal.sym(MB(), Si.rd(both(~A, ~B, ~into_a, ~into_b, f, x), a, n), N.Both.read(~A, ~B, x, a, n), read.is(~A, ~B, ~into_a, ~into_b, x, f, a, n)) : {Ex.asked(_, rs, qs, m1(both(~A, ~B, ~into_a, ~into_b, f, x))) == Ex.asked(N.Both.read(~A, ~B, x, a, n), rs, qs, m2(x)) : Ex.Run}
      asked.is(~A, ~B, ~into_a, ~into_b, N.Both.read(~A, ~B, x, a, n), rs, x, f, qs, m1, m2, e)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.wait{_}}}: {==}
    case Some{Ro.Tell{_, Con{_, _}, Ro.Last.go{}}}: {==}
    case Some{Ro.Tell{_, Con{_, _}, Ro.Last.ask{_}}}: {==}
    case Some{Ro.Tell{_, Con{_, _}, Ro.Last.wait{_}}}: {==}

def pulse.is(~A: Data, ~B: Data, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, m: N.Pulses(A, B), +f: Nat, +rs: Si.Bytes(), +qs: Si.Bytes(), -m1: X.P() -> Ne.Row() -> Si.Bytes() -> Si.Bytes() -> Ex.Run, -m2: N.Both<A, B> -> Ne.Row() -> Si.Bytes() -> Si.Bytes() -> Ex.Run, e: @+x: N.Both<A, B> -> @+row: Ne.Row() -> @+rs: Si.Bytes() -> @+qs: Si.Bytes() -> {m1(both(~A, ~B, ~into_a, ~into_b, f, x))(row)(rs)(qs) == m2(x)(row)(rs)(qs) : Ex.Run}) ->
  {Ex.pulse(~X.P(), ~Si.rd, pulse(~A, ~B, ~into_a, ~into_b, f, m), rs, qs, m1) == Ex.pulse(~N.Both<A, B>, ~N.Both.read(~A, ~B), m, rs, qs, m2) : Ex.Run}:
  match m:
    case None{}: {==}
    case Some{H.Pulse.end{_, _}}: {==}
    case Some{H.Pulse.reply{+x, +bs}}: message.is(~A, ~B, ~into_a, ~into_b, Rd.Tell.read(bs), x, f, rs, qs, m1, m2, e)

# LEMMA
def session.is(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), n: Nat, +f: Nat, +x: N.Both<A, B>, +row: Ne.Row(), +rs: Si.Bytes(), +qs: Si.Bytes()) -> {Si.session(n, both(~A, ~B, ~into_a, ~into_b, f, x), row, rs, qs) == Ex.session(~N.Both<A, B>, ~N.Both.read(~A, ~B), ~N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}), n, f, x, row, rs, qs) : Ex.Run}:
  match n:
    case 0n: {==}
    case 1n+(+m):
      +bs: T.Bytes() = Ro.Says.bytes(row)
      %Equal.sym(Ne.MP(), Si.dr(N.Live.none(), False{}, 0n, both(~A, ~B, ~into_a, ~into_b, f, x), bs), pulse(~A, ~B, ~into_a, ~into_b, f, N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Live.none(), False{}, f, x, bs)), drive.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, x, N.Live.none(), False{}, f, bs)) :
        {Si.after(m, _, rs, qs) == Ex.session(~N.Both<A, B>, ~N.Both.read(~A, ~B), ~N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}), 1n+m, f, x, row, rs, qs) : Ex.Run}
      pulse.is(~A, ~B, ~into_a, ~into_b, N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Live.none(), False{}, f, x, bs), f, rs, qs, y => row => rs => qs => Si.session(m, y, row, rs, qs), y => row => rs => qs => Ex.session(~N.Both<A, B>, ~N.Both.read(~A, ~B), ~N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}), m, f, y, row, rs, qs),
        +y => +row => +rs => +qs => session.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, m, f, y, row, rs, qs))

def use.session.is(n: Nat, +f: Nat, +x: N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>, +row: Ne.Row(), +rs: Si.Bytes(), +qs: Si.Bytes()) ->
  {Si.session(n, both(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), f, x), row, rs, qs)
    == Ex.session(~N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>, ~N.Both.read(~Wh.Wasm.Resident, ~Wh.Wasm.Resident), ~N.Both.drive(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}), n, f, x, row, rs, qs) : Ex.Run}:
  session.is(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)),
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~X.use.into(), ~X.use.into(), n, f, x, row, rs, qs)

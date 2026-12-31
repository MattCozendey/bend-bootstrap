# A right role is right in the words of the coordinator
# =====================================================
#
# LAW goes: a role of its own machine (A) that goes on for n steps goes on as an I.X (instances.bend), when it was put in with X.Into (top_text.bend). f0: the fuel of each step.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../Model/host.bend as H
import ../body.bend as B
import ../instances.bend as I
import ../role.bend as Ro
import ./top_text.bend as X
import ./top_into.bend as In
import ./link/pair_law.bend as Pl
import ./link/pair_talk.bend as Pt

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def reads(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into), +f: Nat, +x: A, +a: Nat, +n: Nat) -> {I.read(into(f)(x), a, n) == read(x)(a)(n) : MB()}:
  In.fst(In.Reads(~A, ~read, ~into), In.Steps(~A, ~drive, ~into), ok)(f)(x)(a)(n)

def steps(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into), +l: H.Live, +m: Bool, +f: Nat, +x: A, +bs: T.Bytes()) -> {I.step(l, m, into(f)(x), bs) == I.wrap(A, drive(l)(m)(f)(x)(bs), into(f)) : Maybe<&2, H.Pulse<I.X>>}:
  In.snd(In.Reads(~A, ~read, ~into), In.Steps(~A, ~drive, ~into), ok)(l)(m)(f)(x)(bs)

# A message
# ---------

def entries(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into), es: List<&2, Ro.Entry>, +ns: B.Names, +f: Nat, +x: A, s: Maybe<&2, Ro.Sent>) ->
  {Ro.Entries.read(~I.X, ~I.read, es, ns, into(f)(x), s) == Ro.Entries.read(~A, ~read, es, ns, x, s) : Maybe<&2, Ro.Sent>}:
  match es s:
    case Nil{} Some{Ro.Sent{_, _}}: {==}
    case Nil{} None{}: {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Some{Ro.Sent{+sent, +lent}}:
      %Equal.sym(MB(), I.read(into(f)(x), a, n), read(x)(a)(n), reads(~A, ~read, ~drive, ~into, ~ok, f, x, a, n)) :
        {Ro.Entries.read(~I.X, ~I.read, rest, ns, into(f)(x), Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(_, n)))) == Ro.Entries.read(~A, ~read, rest, ns, x, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(read(x)(a)(n), n)))) : Maybe<&2, Ro.Sent>}
      entries(~A, ~read, ~drive, ~into, ~ok, rest, ns, f, x, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(read(x)(a)(n), n))))
    case Con{Ro.Entry.retire{+k}, +rest} Some{Ro.Sent{+sent, +lent}}: entries(~A, ~read, ~drive, ~into, ~ok, rest, ns, f, x, Some{Ro.Sent{Ro.Table.del(~B.Item, sent, k), lent}})
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _} None{}: {==}
    case Con{Ro.Entry.retire{_}, _} None{}: {==}

def last(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into), l: Ro.Last, +r: Ro.Run, +main: Bool, +f: Nat, +x: A, +t: Ro.Talk, -P: Ro.Talk -> Type, -Q: Ro.Talk -> Type, k: Pt.Carry(P, Q),
  h: Ro.Last.is_right(~A, ~read, l, r, main, x, t, P)) -> Ro.Last.is_right(~I.X, ~I.read, l, r, main, into(f)(x), t, Q):
  match l:
    case Ro.Last.go{}: k(t)(h)
    case Ro.Last.wait{+ts}: Pt.wait.map(ts, t, P, Q, k, h)
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      %Equal.sym(MB(), I.read(into(f)(x), a, n), read(x)(a)(n), reads(~A, ~read, ~drive, ~into, ~ok, f, x, a, n)) : Ro.Told.ask(r, main, t, Ro.Bytes.exact(_, n), Q)
      Pt.ask.map(r, main, t, Ro.Bytes.exact(read(x)(a)(n), n), P, Q, k, h)

def tell(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into), m: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: B.Names, +f: Nat, +x: A, +t: Ro.Talk, -P: Ro.Talk -> Type, -Q: Ro.Talk -> Type, k: Pt.Carry(P, Q),
  h: Ro.Tell.is_right(~A, ~read, m, r, main, ns, x, t, P)) -> Ro.Tell.is_right(~I.X, ~I.read, m, r, main, ns, into(f)(x), t, Q):
  match m h:
    case Ro.Tell{+es, +nt, +l} Tuple{+s, Tuple{+e, n}}:
      (s, (Equal.trans(Maybe<&2, Ro.Sent>, Ro.Entries.read(~I.X, ~I.read, es, ns, into(f)(x), Some{Ro.Talk.sent(t)}), Ro.Entries.read(~A, ~read, es, ns, x, Some{Ro.Talk.sent(t)}), Some{s}, entries(~A, ~read, ~drive, ~into, ~ok, es, ns, f, x, Some{Ro.Talk.sent(t)}), e),
        Pt.sent.map(s, t, w => Ro.Notes.are_right(nt, r, main, w, v => Ro.Last.is_right(~A, ~read, l, r, main, x, v, P)), w => Ro.Notes.are_right(nt, r, main, w, v => Ro.Last.is_right(~I.X, ~I.read, l, r, main, into(f)(x), v, Q)),
          +w => q => Pt.notes.map(nt, r, main, w, v => Ro.Last.is_right(~A, ~read, l, r, main, x, v, P), v => Ro.Last.is_right(~I.X, ~I.read, l, r, main, into(f)(x), v, Q), +v => p => last(~A, ~read, ~drive, ~into, ~ok, l, r, main, f, x, v, P, Q, k, p), q), n)))

# A step
# ------

def pulse(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into), m: Maybe<&2, H.Pulse<A>>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +f: Nat, +t: Ro.Talk, -P: A -> Ro.Talk -> Type, -Q: I.X -> Ro.Talk -> Type,
  k: @+y: A -> Pt.Carry(P(y), Q(into(f)(y))), h: Ro.Pulse.is_right(~A, ~read, m, r, main, due, ns, t, P)) -> Ro.Pulse.is_right(~I.X, ~I.read, I.wrap(A, m, into(f)), r, main, due, ns, t, Q):
  match m h:
    case None{} no: no
    case Some{H.Pulse.end{_, _}} h1: h1
    case Some{H.Pulse.reply{+y, +bs}} Tuple{+w, Tuple{a, Tuple{b, h1}}}: (w, (a, (b, tell(~A, ~read, ~drive, ~into, ~ok, w, r, main, ns, f, y, t, P(y), Q(into(f)(y)), k(y), h1))))

def Goes.a(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, +n: Nat, +r: Ro.Run, +main: Bool, +ns: B.Names, +x: A, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~A, ~read, ~drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Pl.free(), ns, x, t)

def Goes.x(+n: Nat, +r: Ro.Run, +main: Bool, +ns: B.Names, +x: I.X, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Pl.free(), ns, x, t)

# LAW
def goes(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into), n: Nat, +f0: Nat, +r: Ro.Run, +main: Bool, +ns: B.Names, +x: A, +t: Ro.Talk,
  h: Goes.a(~A, ~read, ~drive, n, r, main, ns, x, t)) -> Goes.x(n, r, main, ns, into(f0)(x), t):
  match n:
    case 0n: h
    case 1n+(+m):
      +f => +live => +mapped => +ss => +u => +cs => +he => hc => _ => hl => hm =>
        %Equal.sym(Maybe<&2, H.Pulse<I.X>>, I.step(live, mapped, into(f0)(x), Ro.Says.bytes(ss)), I.wrap(A, drive(live)(mapped)(f0)(x)(Ro.Says.bytes(ss)), into(f0)), steps(~A, ~read, ~drive, ~into, ~ok, live, mapped, f0, x, Ro.Says.bytes(ss))) :
          Ro.Pulse.is_right(~I.X, ~I.read, _, r, main, Pl.free(), ns, u, y => v => Goes.x(m, r, main, ns, y, v))
        pulse(~A, ~read, ~drive, ~into, ~ok, drive(live)(mapped)(f0)(x)(Ro.Says.bytes(ss)), r, main, Pl.free(), ns, f0, u, y => v => Goes.a(~A, ~read, ~drive, m, r, main, ns, y, v), y => v => Goes.x(m, r, main, ns, y, v),
          +y => +v => q => goes(~A, ~read, ~drive, ~into, ~ok, m, f0, r, main, ns, y, v, q), h(f0)(live)(mapped)(ss)(u)(cs)(he)(hc)(Unit{})(hl)(hm))

# A use with a WASM machine, since a template that nothing uses is not checked
def use.goes(+n: Nat, +f0: Nat, +r: Ro.Run, +main: Bool, +ns: B.Names, +x: Wh.Wasm.Resident, +t: Ro.Talk, h: Goes.a(~Wh.Wasm.Resident, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), n, r, main, ns, x, t)) -> Goes.x(n, r, main, ns, I.X.wasm{f0, x}, t):
  goes(~Wh.Wasm.Resident, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(f => w => I.X.wasm{f, w}), ~X.use.into(), n, f0, r, main, ns, x, t, h)

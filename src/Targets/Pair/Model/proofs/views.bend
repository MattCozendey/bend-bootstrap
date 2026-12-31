# The bytes of a range and of a view stay
# =======================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/tree_nat.bend as Np
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M
import ./ports.bend as Po
import ./results.bend as Re
import ./safe.bend as Sa
import ./fine.bend as Fi
import ./sized.bend as Sz
import ./collect.bend as Co

def Reads() -> Data:
  Maybe<&2, T.Bytes()>

# A port that is open stays open
# ------------------------------

def Open(+ps: H.Ports(), +o: Nat) -> Data:
  S.Ex(H.Port, p => {S.port(ps, o) == Some{p} : S.MP()})

def open.add(b: Bool, +ps: H.Ports(), +j: Nat, +q: H.Port, +o: Nat, +eb: {Nat.is_eq(j, o) == b : Bool}, h: Open(ps, o)) -> Open(Tn.Tree.nat.add(~H.Port, ps, j, q), o):
  match b:
    case True{}:
      %K.eq.nat(j, o, eb) : Open(Tn.Tree.nat.add(~H.Port, ps, j, q), _)
      (q, Np.get.same(~H.Port, ps, j, q))
    case False{}:
      (+p, e) = h
      (p, Re.port.other(ps, j, o, q, Some{p}, eb, e))

def open.bound(pins: List<&2, H.Pin>, +t: H.Regions(), +k: Nat, +ps: H.Ports(), +qs: H.Ports(), +o: Nat, b: S.Bound(t, k, ps, pins, qs), h: Open(ps, o)) -> Open(qs, o):
  match pins:
    case Nil{}:
      %b : Open(_, o)
      h
    case Con{H.Pin{+j, _, _, True{}}, +rest}:
      (+ms, (+c, (g, (_, (_, (_, e)))))) = b
      %Equal.sym(H.Ports(), qs, Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), e) : Open(_, o)
      open.add(Nat.is_eq(j, o), ms, j, H.Port.idle{1n+c}, o, {==}, open.bound(rest, t, k, ps, ms, o, g, h))
    case Con{H.Pin{_, _, _, False{}}, +rest}:
      (g, _) = b
      open.bound(rest, t, k, ps, qs, o, g, h)

def open.freed(pins: List<&2, H.Pin>, +ps: H.Ports(), +qs: H.Ports(), +o: Nat, f: S.Freed(pins, ps, qs), h: Open(ps, o)) -> Open(qs, o):
  match pins:
    case Nil{}:
      %f : Open(_, o)
      h
    case Con{H.Pin{_, _, _, False{}}, +rest}:
      open.freed(rest, ps, qs, o, f, h)
    case Con{H.Pin{+j, _, _, True{}}, +rest}:
      (+c, (_, g)) = f
      open.freed(rest, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), qs, o, g, open.add(Nat.is_eq(j, o), ps, j, H.Port.idle{c}, o, {==}, h))

def move.open(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: Fi.RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +o: Nat, op: Open(ps, o)) ->
  Open(Fi.RP(E, X, r), o):
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : Open(Fi.RP(E, X, _), o)
      op
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : Open(Fi.RP(E, X, _), o)
      op
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : Open(Fi.RP(E, X, _), o)
      open.add(Nat.is_eq(j, o), ps, j, H.Port.idle{0n}, o, {==}, op)
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : Open(Fi.RP(E, X, _), o)
      open.add(Nat.is_eq(j, o), ps, j, H.Port.idle{0n}, o, {==}, op)
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : Open(Fi.RP(E, X, _), o)
      open.add(Nat.is_eq(j, o), qs, j, H.Port.running{ys}, o, {==}, open.bound(ys, registry(e1), j, ps, qs, o, bound, op))
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : Open(Fi.RP(E, X, _), o)
      open.freed(ys, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), qs, o, freed, open.add(Nat.is_eq(j, o), ps, j, H.Port.idle{0n}, o, {==}, op))
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : Open(Fi.RP(E, X, _), o)
      op

def step.open(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +q: H.Request, +o: Nat, op: Open(S.Host.ports(E, X, h), o)) ->
  Open(Fi.RP(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.open(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), o, op)

# What a slot shows
# -----------------

# the machine m has the bytes bs from a on, and so has the one in a reply that waits
def Sees(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Re.MA(X), +a: Nat, +n: Nat, +bs: T.Bytes()) -> Data:
  match m:
    case Some{H.Actor{+x, Some{H.Pulse.reply{+y, _}}}}:
      K.P2({read(x)(a)(n) == Some{bs} : Reads()}, {read(y)(a)(n) == Some{bs} : Reads()})
    case Some{H.Actor{+x, _}}:
      {read(x)(a)(n) == Some{bs} : Reads()}
    case Some{H.Actor.ended{+x}}:
      {read(x)(a)(n) == Some{bs} : Reads()}
    case None{}:
      Empty

def sees.some(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Re.MA(X), +a: Nat, +n: Nat, +bs: T.Bytes(), s: Sees(X, read, m, a, n, bs)) -> {Maybe.bind(&2, H.Actor<X>, T.Bytes(), m, act => H.Actor.read(~X, act, read, a, n)) == Some{bs} : Reads()}:
  match m:
    case Some{H.Actor{+x, Some{H.Pulse.reply{+y, _}}}}:
      K.p2.fst({read(x)(a)(n) == Some{bs} : Reads()}, {read(y)(a)(n) == Some{bs} : Reads()}, s)
    case Some{H.Actor{+x, Some{H.Pulse.end{_, _}}}}:
      s
    case Some{H.Actor{+x, None{}}}:
      s
    case Some{H.Actor.ended{+x}}:
      s
    case None{}:
      Empty.absurd({None{} == Some{bs} : Reads()}, s)

# what the slot j shows, if it is o
def sees.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +xs: S.Actors(X), +j: Nat, +o: Nat, +c: Re.MA(X), +a: Nat, +n: Nat, +bs: T.Bytes(), eq: {Nat.is_eq(j, o) == True{} : Bool}, cur: {S.actor(~X, xs, j) == c : Re.MA(X)},
  s: Sees(X, read, S.actor(~X, xs, o), a, n, bs)) -> Sees(X, read, c, a, n, bs):
  %cur : Sees(X, read, _, a, n, bs)
  %Equal.sym(Nat, j, o, K.eq.nat(j, o, eq)) : Sees(X, read, S.actor(~X, xs, _), a, n, bs)
  s

def sees.set(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, b: Bool, +xs: S.Actors(X), +j: Nat, +o: Nat, +y: Re.MA(X), +a: Nat, +n: Nat, +bs: T.Bytes(), +eb: {Nat.is_eq(j, o) == b : Bool},
  new: @+eq: {Nat.is_eq(j, o) == True{} : Bool} -> @+s: Sees(X, read, S.actor(~X, xs, o), a, n, bs) -> Sees(X, read, y, a, n, bs), +old: Sees(X, read, S.actor(~X, xs, o), a, n, bs)) ->
  Sees(X, read, S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), o), a, n, bs):
  match b:
    case True{}:
      %K.eq.nat(j, o, eb) : Sees(X, read, S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), _), a, n, bs)
      %Equal.sym(Re.MA(X), S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), j), y, Np.nat.same(~Re.MA(X), ~None{}, xs, j, y)) : Sees(X, read, _, a, n, bs)
      new(eb)(old)
    case False{}:
      %Equal.sym(Re.MA(X), S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), o), S.actor(~X, xs, o), Np.nat.other(~Re.MA(X), ~None{}, xs, j, o, y, eb)) : Sees(X, read, _, a, n, bs)
      old

def sees.settle(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, p: H.Pulse<X>, lost: Bool, +xs: S.Actors(X), +j: Nat, +o: Nat, +x: X, +a: Nat, +n: Nat, +bs: T.Bytes(), +cur: {S.actor(~X, xs, j) == Some{H.Actor{x, Some{p}}} : Re.MA(X)},
  +old: Sees(X, read, S.actor(~X, xs, o), a, n, bs)) -> Sees(X, read, S.actor(~X, S.Actors.settle(~X, xs, j, x, p, lost), o), a, n, bs):
  match p lost:
    case H.Pulse.reply{+y, +q} True{}:
      sees.set(~X, ~read, Nat.is_eq(j, o), xs, j, o, Some{H.Actor.ended{x}}, a, n, bs, {==},
        +eq => +s => K.p2.fst({read(x)(a)(n) == Some{bs} : Reads()}, {read(y)(a)(n) == Some{bs} : Reads()}, sees.at(~X, ~read, xs, j, o, Some{H.Actor{x, Some{H.Pulse.reply{y, q}}}}, a, n, bs, eq, cur, s)), old)
    case H.Pulse.reply{+y, +q} False{}:
      sees.set(~X, ~read, Nat.is_eq(j, o), xs, j, o, Some{H.Actor{y, None{}}}, a, n, bs, {==},
        +eq => +s => K.p2.snd({read(x)(a)(n) == Some{bs} : Reads()}, {read(y)(a)(n) == Some{bs} : Reads()}, sees.at(~X, ~read, xs, j, o, Some{H.Actor{x, Some{H.Pulse.reply{y, q}}}}, a, n, bs, eq, cur, s)), old)
    case H.Pulse.end{+y, +q} _:
      sees.set(~X, ~read, Nat.is_eq(j, o), xs, j, o, Some{H.Actor.ended{x}}, a, n, bs, {==},
        +eq => +s => sees.at(~X, ~read, xs, j, o, Some{H.Actor{x, Some{H.Pulse.end{y, q}}}}, a, n, bs, eq, cur, s), old)

# a slice keeps the bytes that a range or a view holds
def sees.launch(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~stays: F.Drive.keeps(E, X, read, drive, Sized), p: H.Pulse<X>, +e: E, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +w: Bool, +x: X, +i: T.Bytes(), +a: Nat, +n: Nat, +bs: T.Bytes(),
  ran: {Some{p} == drive(e)(k)(H.Live{k, t, ps})(w)(x)(i) : Maybe<&2, H.Pulse<X>>}, z: Sized(x), +held: F.Held(t, ps, k, a, n), +s: {read(x)(a)(n) == Some{bs} : Reads()}) -> Sees(X, read, Some{H.Actor{x, Some{p}}}, a, n, bs):
  match p:
    case H.Pulse.reply{+y, +q}:
      (s, stays(e)(k)(t)(ps)(w)(x)(i)(y)(q)(a)(n)(bs)(z)(Equal.sym(Maybe<&2, H.Pulse<X>>, Some{H.Pulse.reply{y, q}}, drive(e)(k)(H.Live{k, t, ps})(w)(x)(i), ran))(+j => +lt => Sa.held.no(t, ps, k, a, n, j, held, lt))(s))
    case H.Pulse.end{_, _}:
      s

# The views before a request
# --------------------------

def raised.back(p: S.MP(), q: S.MP(), +n: Nat, +pins: List<&2, H.Pin>, h: Po.Raised(p, q, n), r: {q == Some{H.Port.running{pins}} : S.MP()}) -> {p == Some{H.Port.running{pins}} : S.MP()}:
  match p q:
    case Some{H.Port.running{+a}} Some{H.Port.running{+b}}:
      %Equal.sym(List<&2, H.Pin>, a, b, K.p2.fst({a == b : List<&2, H.Pin>}, {n == 0n : Nat}, h)) : {Some{H.Port.running{_}} == Some{H.Port.running{pins}} : S.MP()}
      r
    case Some{H.Port.running{+a}} Some{H.Port.idle{+d}}:
      Empty.absurd({Some{H.Port.running{a}} == Some{H.Port.running{pins}} : S.MP()}, h)
    case Some{H.Port.running{+a}} None{}:
      Empty.absurd({Some{H.Port.running{a}} == Some{H.Port.running{pins}} : S.MP()}, h)
    case Some{H.Port.idle{+c}} Some{H.Port.idle{+d}}:
      Re.runs.idle({Some{H.Port.idle{c}} == Some{H.Port.running{pins}} : S.MP()}, Some{H.Port.idle{d}}, pins, d, r, {==})
    case Some{H.Port.idle{+c}} Some{H.Port.running{+b}}:
      Empty.absurd({Some{H.Port.idle{c}} == Some{H.Port.running{pins}} : S.MP()}, h)
    case Some{H.Port.idle{+c}} None{}:
      Empty.absurd({Some{H.Port.idle{c}} == Some{H.Port.running{pins}} : S.MP()}, h)
    case None{} Some{+x}:
      Empty.absurd({None{} == Some{H.Port.running{pins}} : S.MP()}, Po.raised.no(x, n, h))
    case None{} None{}:
      r

def pins.of(m: S.MP()) -> List<&2, H.Pin>:
  match m:
    case Some{H.Port.running{pins}}:
      pins
    case _:
      Nil{}

def idle.back(b: Bool, +ps: H.Ports(), +j: Nat, +c: Nat, +i: Nat, +pins: List<&2, H.Pin>, +eb: {Nat.is_eq(j, i) == b : Bool}, at: {S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), i) == Some{H.Port.running{pins}} : S.MP()}) ->
  {S.port(ps, i) == Some{H.Port.running{pins}} : S.MP()}:
  match b:
    case True{}:
      Re.runs.idle({S.port(ps, i) == Some{H.Port.running{pins}} : S.MP()}, S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), i), pins, c, at,
        (%K.eq.nat(j, i, eb) : {S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), _) == Some{H.Port.idle{c}} : S.MP()}; Np.get.same(~H.Port, ps, j, H.Port.idle{c})))
    case False{}:
      Equal.trans(S.MP(), S.port(ps, i), S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), i), Some{H.Port.running{pins}},
        Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), i), S.port(ps, i), Np.get.other(~H.Port, ps, j, i, H.Port.idle{c}, eb)), at)

# a view of a slot that is not the one whose port changed
def pinned.idle(+ps: H.Ports(), +j: Nat, +c: Nat, +o: Nat, +a: Nat, +n: Nat, h: F.Pinned(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), o, a, n)) -> F.Pinned(ps, o, a, n):
  (+i, (+pins, (+w, (at, g)))) = h
  (i, (pins, (w, (idle.back(Nat.is_eq(j, i), ps, j, c, i, pins, {==}, at), g))))

def pinned.freed(ys: List<&2, H.Pin>, +ps: H.Ports(), +qs: H.Ports(), +o: Nat, +a: Nat, +n: Nat, f: S.Freed(ys, ps, qs), h: F.Pinned(qs, o, a, n)) -> F.Pinned(ps, o, a, n):
  match ys:
    case Nil{}:
      %Equal.sym(H.Ports(), ps, qs, f) : F.Pinned(_, o, a, n)
      h
    case Con{H.Pin{_, _, _, False{}}, +rest}:
      pinned.freed(rest, ps, qs, o, a, n, f, h)
    case Con{H.Pin{+j, _, _, True{}}, +rest}:
      (+c, (_, g)) = f
      pinned.idle(ps, j, c, o, a, n, pinned.freed(rest, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), qs, o, a, n, g, h))

# a view of the slot j, which was launched, or of another one
def New(+ys: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat) -> Data:
  S.Ex(Bool, w => F.In(H.Pin, H.Pin{o, a, n, w}, ys))

def run.same(+qs: H.Ports(), +j: Nat, +ys: List<&2, H.Pin>, +i: Nat, +pins: List<&2, H.Pin>, eb: {Nat.is_eq(j, i) == True{} : Bool}, at: {S.port(Po.Run(qs, j, ys), i) == Some{H.Port.running{pins}} : S.MP()}) -> {pins == ys : List<&2, H.Pin>}:
  Equal.cong(S.MP(), List<&2, H.Pin>, m => pins.of(m), Some{H.Port.running{pins}}, Some{H.Port.running{ys}},
    Equal.trans(S.MP(), Some{H.Port.running{pins}}, S.port(Po.Run(qs, j, ys), i), Some{H.Port.running{ys}}, Equal.sym(S.MP(), S.port(Po.Run(qs, j, ys), i), Some{H.Port.running{pins}}, at),
      (%K.eq.nat(j, i, eb) : {S.port(Po.Run(qs, j, ys), _) == Some{H.Port.running{ys}} : S.MP()}; Np.get.same(~H.Port, qs, j, H.Port.running{ys}))))

def run.at(b: Bool, +t: H.Regions(), +ps: H.Ports(), +qs: H.Ports(), +j: Nat, +ys: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, +i: Nat, +pins: List<&2, H.Pin>, +w: Bool, +eb: {Nat.is_eq(j, i) == b : Bool}, bound: S.Bound(t, j, ps, ys, qs),
  at: {S.port(Po.Run(qs, j, ys), i) == Some{H.Port.running{pins}} : S.MP()}, g: F.In(H.Pin, H.Pin{o, a, n, w}, pins)) -> S.Any(F.Pinned(ps, o, a, n), New(ys, o, a, n)):
  match b:
    case True{}:
      Inr{(w, (%run.same(qs, j, ys, i, pins, eb, at) : F.In(H.Pin, H.Pin{o, a, n, w}, _); g))}
    case False{}:
      Inl{(i, (pins, (w, (raised.back(S.port(ps, i), S.port(qs, i), F.Pins.readers(ys, i), pins, Po.bound.port(ys, t, j, ps, qs, i, bound),
        Equal.trans(S.MP(), S.port(qs, i), S.port(Po.Run(qs, j, ys), i), Some{H.Port.running{pins}}, Equal.sym(S.MP(), S.port(Po.Run(qs, j, ys), i), S.port(qs, i), Np.get.other(~H.Port, qs, j, i, H.Port.running{ys}, eb)), at)), g))))}

def pinned.run(+t: H.Regions(), +ps: H.Ports(), +qs: H.Ports(), +j: Nat, +ys: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, bound: S.Bound(t, j, ps, ys, qs), h: F.Pinned(Po.Run(qs, j, ys), o, a, n)) -> S.Any(F.Pinned(ps, o, a, n), New(ys, o, a, n)):
  (+i, (+pins, (+w, (at, g)))) = h
  run.at(Nat.is_eq(j, i), t, ps, qs, j, ys, o, a, n, i, pins, w, {==}, bound, at, g)

def Named.pin(+t: H.Regions(), p: H.Pin) -> Data:
  match p:
    case H.Pin{+o, +a, +n, _}:
      S.Named(t, Some{o}, a, n)

# a new view is of a range of the table
def bound.named(ys: List<&2, H.Pin>, +t: H.Regions(), +k: Nat, +ps: H.Ports(), +qs: H.Ports(), +p: H.Pin, i: F.In(H.Pin, p, ys), b: S.Bound(t, k, ps, ys, qs)) -> Named.pin(t, p):
  match ys i:
    case Nil{} i0:
      Empty.absurd(Named.pin(t, p), i0)
    case Con{H.Pin{+o, +a, +n, True{}}, +rest} Inl{e}:
      (_, (_, (_, (nm, _)))) = b
      %Equal.sym(H.Pin, p, H.Pin{o, a, n, True{}}, e) : Named.pin(t, _)
      nm
    case Con{H.Pin{+o, +a, +n, False{}}, +rest} Inl{e}:
      (_, (nm, _)) = b
      %Equal.sym(H.Pin, p, H.Pin{o, a, n, False{}}, e) : Named.pin(t, _)
      nm
    case Con{H.Pin{_, _, _, True{}}, +rest} Inr{g}:
      (+ms, (_, (more, _))) = b
      bound.named(rest, t, k, ps, ms, p, g, more)
    case Con{H.Pin{_, _, _, False{}}, +rest} Inr{g}:
      (more, _) = b
      bound.named(rest, t, k, ps, qs, p, g, more)

def new.named(+ys: List<&2, H.Pin>, +t: H.Regions(), +k: Nat, +ps: H.Ports(), +qs: H.Ports(), +o: Nat, +a: Nat, +n: Nat, b: S.Bound(t, k, ps, ys, qs), i: New(ys, o, a, n)) -> S.Named(t, Some{o}, a, n):
  (+w, g) = i
  bound.named(ys, t, k, ps, qs, H.Pin{o, a, n, w}, g, b)

def Lives(~X: Data, +xs: S.Actors(X), +o: Nat) -> Data:
  S.Ex(H.Actor<X>, y => {S.actor(~X, xs, o) == Some{y} : Re.MA(X)})

def Lives.pin(~X: Data, +xs: S.Actors(X), p: H.Pin) -> Data:
  match p:
    case H.Pin{+o, _, _, _}:
      Lives(~X, xs, o)

# a new view was read
def viewed.lives(~X: Data, ys: List<&2, H.Pin>, +xs: S.Actors(X), +p: H.Pin, i: F.In(H.Pin, p, ys), v: S.Viewed(~X, xs, ys)) -> Lives.pin(~X, xs, p):
  match ys i:
    case Nil{} i0:
      Empty.absurd(Lives.pin(~X, xs, p), i0)
    case Con{H.Pin{+o, +a, +n, +w}, +rest} Inl{e}:
      (l, _) = v
      %Equal.sym(H.Pin, p, H.Pin{o, a, n, w}, e) : Lives.pin(~X, xs, _)
      l
    case Con{H.Pin{_, _, _, _}, +rest} Inr{g}:
      (_, more) = v
      viewed.lives(~X, rest, xs, p, g, more)

def new.lives(~X: Data, +ys: List<&2, H.Pin>, +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat, v: S.Viewed(~X, xs, ys), i: New(ys, o, a, n)) -> Lives(~X, xs, o):
  (+w, g) = i
  viewed.lives(~X, ys, xs, H.Pin{o, a, n, w}, g, v)

# The table before a request
# --------------------------

def any.left(-A: Data, h: S.Any(A, Empty)) -> A:
  match h:
    case Inl{a}:
      a
    case Inr{b}:
      Empty.absurd(A, b)

def change.back(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +g: E, fine: Fine(e), c: S.Ex(H.Change, d => {change(e)(d) == Some{g} : Maybe<&2, E>}), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, nm: S.Named(registry(g), o, a, n)) -> S.Named(registry(e), o, a, n):
  (+d, by) = c
  any.left(S.Named(registry(e), o, a, n), back(e)(g)(S.Moved.change{d, by})(fine)(o)(a)(n)(nm))


# What a slot shows after a request
# ---------------------------------

# o shows the bytes, or the request q stopped it, and then no view names it
def Kept(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +ps: H.Ports(), +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +q: H.Request) -> Data:
  S.Any(Sees(X, read, S.actor(~X, xs, o), a, n, bs), K.P2({S.actor(~X, xs, o) == None{} : Re.MA(X)}, K.P2({H.Ports.has(ps, o) == False{} : Bool}, {S.Request.is_stop(q, o) == True{} : Bool})))

def open.no(+ps: H.Ports(), +j: Nat, +o: Nat, eq: {Nat.is_eq(j, o) == True{} : Bool}, no: {S.port(ps, j) == None{} : S.MP()}, op: Open(ps, o)) -> Empty:
  (+p, e) = op
  K.none.some(H.Port, Empty, p, Equal.trans(S.MP(), None{}, S.port(ps, j), Some{p}, Equal.sym(S.MP(), S.port(ps, j), None{}, no), (%Equal.sym(Nat, j, o, K.eq.nat(j, o, eq)) : {S.port(ps, _) == Some{p} : S.MP()}; e)))

def new.held(+t: H.Regions(), +ps: H.Ports(), +qs: H.Ports(), +j: Nat, +ys: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, bound: S.Bound(t, j, ps, ys, qs), h: S.Any(F.Pinned(ps, o, a, n), New(ys, o, a, n))) -> F.Held(t, ps, o, a, n):
  match h:
    case Inl{p}:
      Inr{p}
    case Inr{i}:
      Inl{new.named(ys, t, j, ps, qs, o, a, n, bound, i)}

# what is held after a launch was held when its slice ran
def launch.held(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e1: E, +e2: E, fine: Fine(e1), m2: S.Ex(H.Change, d => {change(e1)(d) == Some{e2} : Maybe<&2, E>}), +ps: H.Ports(), +qs: H.Ports(), +j: Nat, +ys: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat,
  +bound: S.Bound(registry(e1), j, ps, ys, qs), held: F.Held(registry(e2), Po.Run(qs, j, ys), o, a, n)) -> F.Held(registry(e1), ps, o, a, n):
  match held:
    case Inl{nm}:
      Inl{change.back(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e1, e2, fine, m2, Some{o}, a, n, nm)}
    case Inr{pn}:
      new.held(registry(e1), ps, qs, j, ys, o, a, n, bound, pinned.run(registry(e1), ps, qs, j, ys, o, a, n, bound, pn))

def launch.sees(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e1: E, +e2: E, +fine: Fine(e1), +m2: S.Ex(H.Change, d => {change(e1)(d) == Some{e2} : Maybe<&2, E>}), +ps: H.Ports(), +xs: S.Actors(X), +qs: H.Ports(), +j: Nat, +ys: List<&2, H.Pin>, +x: X, +z: H.Pulse<X>, +w: Bool, +ib: T.Bytes(),
  +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +bound: S.Bound(registry(e1), j, ps, ys, qs), +cur: {S.actor(~X, xs, j) == Some{H.Actor{x, None{}}} : Re.MA(X)}, ran: {Some{z} == drive(e1)(j)(H.Live{j, registry(e1), ps})(w)(x)(ib) : Maybe<&2, H.Pulse<X>>},
  sized: F.Actor.sized(~X, ~Sized, S.actor(~X, xs, j)), +held: F.Held(registry(e2), Po.Run(qs, j, ys), o, a, n), +eq: {Nat.is_eq(j, o) == True{} : Bool}, +s: Sees(X, read, S.actor(~X, xs, o), a, n, bs)) -> Sees(X, read, Some{H.Actor{x, Some{z}}}, a, n, bs):
  sees.launch(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~stays, z, e1, j, registry(e1), ps, w, x, ib, a, n, bs, ran, Sz.sized.idle(~X, ~Sized, S.actor(~X, xs, j), x, cur, sized),
    (%Equal.sym(Nat, j, o, K.eq.nat(j, o, eq)) : F.Held(registry(e1), ps, _, a, n); launch.held(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e1, e2, fine, m2, ps, qs, j, ys, o, a, n, bound, held)),
    sees.at(~X, ~read, xs, j, o, Some{H.Actor{x, None{}}}, a, n, bs, eq, cur, s))

def stop.kept(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, b: Bool, +ps: H.Ports(), +xs: S.Actors(X), +j: Nat, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +eb: {Nat.is_eq(j, o) == b : Bool}, +q: H.Request, qe: {q == H.Request.stop{j} : H.Request}, free: {H.Ports.has(ps, j) == False{} : Bool},
  s: Sees(X, read, S.actor(~X, xs, o), a, n, bs)) -> Kept(~X, ~read, ps, S.Actors.end(~X, xs, j), o, a, n, bs, q):
  match b:
    case True{}:
      Inr{(%K.eq.nat(j, o, eb) : K.P2({S.actor(~X, S.Actors.end(~X, xs, j), _) == None{} : Re.MA(X)}, K.P2({H.Ports.has(ps, _) == False{} : Bool}, {S.Request.is_stop(q, _) == True{} : Bool}));
        (Np.nat.same(~Re.MA(X), ~None{}, xs, j, None{}), (free, (%Equal.sym(H.Request, q, H.Request.stop{j}, qe) : {S.Request.is_stop(_, j) == True{} : Bool}; K.eq.refl(j)))))}
    case False{}:
      Inl{(%Equal.sym(Re.MA(X), S.actor(~X, S.Actors.end(~X, xs, j), o), S.actor(~X, xs, o), Np.nat.other(~Re.MA(X), ~None{}, xs, j, o, None{}, eb)) : Sees(X, read, _, a, n, bs); s)}

def move.sees(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: Fi.RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +fine: Fine(e), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, xs, i)), +op: Open(ps, o), +s: Sees(X, read, S.actor(~X, xs, o), a, n, bs)) ->
  @+held: F.Held(registry(Fi.RE(E, X, r)), Fi.RP(E, X, r), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, r), Fi.RA(E, X, r), o, a, n, bs, q):
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : (@+held: F.Held(registry(Fi.RE(E, X, _)), Fi.RP(E, X, _), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n, bs, q))
      +held => Inl{s}
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : (@+held: F.Held(registry(Fi.RE(E, X, _)), Fi.RP(E, X, _), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n, bs, q))
      +held => Inl{s}
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : (@+held: F.Held(registry(Fi.RE(E, X, _)), Fi.RP(E, X, _), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n, bs, q))
      +held => Inl{sees.set(~X, ~read, Nat.is_eq(j, o), xs, j, o, Some{H.Actor{y, None{}}}, a, n, bs, {==}, +eq => +s0 => Empty.absurd(Sees(X, read, Some{H.Actor{y, None{}}}, a, n, bs), open.no(ps, j, o, eq, no, op)), s)}
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : (@+held: F.Held(registry(Fi.RE(E, X, _)), Fi.RP(E, X, _), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n, bs, q))
      +held => Inl{s}
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : (@+held: F.Held(registry(Fi.RE(E, X, _)), Fi.RP(E, X, _), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n, bs, q))
      +held => Inl{sees.set(~X, ~read, Nat.is_eq(j, o), xs, j, o, Some{H.Actor{x, Some{z}}}, a, n, bs, {==}, +eq => +s0 => launch.sees(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e1, e2, Fi.change.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e, e1, fine, m1), m2, ps, xs, qs, j, ys, x, z, w, ib, o, a, n, bs, bound, cur, ran, sized(j), held, eq, s0), s)}
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : (@+held: F.Held(registry(Fi.RE(E, X, _)), Fi.RP(E, X, _), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n, bs, q))
      +held => Inl{sees.settle(~X, ~read, z, S.Answer.is_lost(an), xs, j, o, x, a, n, bs, cur, s)}
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : (@+held: F.Held(registry(Fi.RE(E, X, _)), Fi.RP(E, X, _), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n, bs, q))
      +held => stop.kept(~X, ~read, Nat.is_eq(j, o), ps, xs, j, o, a, n, bs, {==}, q, qe, free, s)

def step.sees(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)), +op: Open(S.Host.ports(E, X, h), o), +s: Sees(X, read, S.actor(~X, S.Host.actors(E, X, h), o), a, n, bs)) ->
  @+held: F.Held(registry(Fi.RE(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))), Fi.RP(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n) -> Kept(~X, ~read, Fi.RP(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), Fi.RA(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n, bs, q):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.sees(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), o, a, n, bs, fine, sized, op, s)

# A slot that was stopped
# -----------------------

def gone.set(~X: Data, b: Bool, +xs: S.Actors(X), +j: Nat, +o: Nat, +y: Re.MA(X), +eb: {Nat.is_eq(j, o) == b : Bool}, no: {Nat.is_eq(j, o) == True{} : Bool} -> Empty, g: {S.actor(~X, xs, o) == None{} : Re.MA(X)}) ->
  {S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), o) == None{} : Re.MA(X)}:
  match b:
    case True{}:
      Empty.absurd({S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), o) == None{} : Re.MA(X)}, no(eb))
    case False{}:
      Re.actor.other(~X, xs, j, o, y, None{}, eb, g)

def gone.no(~X: Data, +xs: S.Actors(X), +j: Nat, +o: Nat, +c: H.Actor<X>, eq: {Nat.is_eq(j, o) == True{} : Bool}, cur: {S.actor(~X, xs, j) == Some{c} : Re.MA(X)}, g: {S.actor(~X, xs, o) == None{} : Re.MA(X)}) -> Empty:
  K.none.some(H.Actor<X>, Empty, c, Equal.trans(Re.MA(X), None{}, S.actor(~X, xs, j), Some{c},
    (%Equal.sym(Nat, j, o, K.eq.nat(j, o, eq)) : {None{} == S.actor(~X, xs, _) : Re.MA(X)}; Equal.sym(Re.MA(X), S.actor(~X, xs, o), None{}, g)), cur))

def gone.settle(~X: Data, p: H.Pulse<X>, lost: Bool, +xs: S.Actors(X), +j: Nat, +o: Nat, +x: X, +cur: {S.actor(~X, xs, j) == Some{H.Actor{x, Some{p}}} : Re.MA(X)}, +g: {S.actor(~X, xs, o) == None{} : Re.MA(X)}) -> {S.actor(~X, S.Actors.settle(~X, xs, j, x, p, lost), o) == None{} : Re.MA(X)}:
  match p lost:
    case H.Pulse.reply{+y, +q} True{}:
      gone.set(~X, Nat.is_eq(j, o), xs, j, o, Some{H.Actor.ended{x}}, {==}, eq => gone.no(~X, xs, j, o, H.Actor{x, Some{H.Pulse.reply{y, q}}}, eq, cur, g), g)
    case H.Pulse.reply{+y, +q} False{}:
      gone.set(~X, Nat.is_eq(j, o), xs, j, o, Some{H.Actor{y, None{}}}, {==}, eq => gone.no(~X, xs, j, o, H.Actor{x, Some{H.Pulse.reply{y, q}}}, eq, cur, g), g)
    case H.Pulse.end{+y, +q} _:
      gone.set(~X, Nat.is_eq(j, o), xs, j, o, Some{H.Actor.ended{x}}, {==}, eq => gone.no(~X, xs, j, o, H.Actor{x, Some{H.Pulse.end{y, q}}}, eq, cur, g), g)

def gone.end(~X: Data, b: Bool, +xs: S.Actors(X), +j: Nat, +o: Nat, +eb: {Nat.is_eq(j, o) == b : Bool}, g: {S.actor(~X, xs, o) == None{} : Re.MA(X)}) -> {S.actor(~X, S.Actors.end(~X, xs, j), o) == None{} : Re.MA(X)}:
  match b:
    case True{}:
      %K.eq.nat(j, o, eb) : {S.actor(~X, S.Actors.end(~X, xs, j), _) == None{} : Re.MA(X)}
      Np.nat.same(~Re.MA(X), ~None{}, xs, j, None{})
    case False{}:
      Re.actor.other(~X, xs, j, o, None{}, None{}, eb, g)

def move.gone(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: Fi.RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +o: Nat, +op: Open(ps, o), +g0: {S.actor(~X, xs, o) == None{} : Re.MA(X)}) ->
  {S.actor(~X, Fi.RA(E, X, r), o) == None{} : Re.MA(X)}:
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : {S.actor(~X, Fi.RA(E, X, _), o) == None{} : Re.MA(X)}
      g0
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : {S.actor(~X, Fi.RA(E, X, _), o) == None{} : Re.MA(X)}
      g0
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : {S.actor(~X, Fi.RA(E, X, _), o) == None{} : Re.MA(X)}
      gone.set(~X, Nat.is_eq(j, o), xs, j, o, Some{H.Actor{y, None{}}}, {==}, eq => open.no(ps, j, o, eq, no, op), g0)
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : {S.actor(~X, Fi.RA(E, X, _), o) == None{} : Re.MA(X)}
      g0
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : {S.actor(~X, Fi.RA(E, X, _), o) == None{} : Re.MA(X)}
      gone.set(~X, Nat.is_eq(j, o), xs, j, o, Some{H.Actor{x, Some{z}}}, {==}, eq => gone.no(~X, xs, j, o, H.Actor{x, None{}}, eq, cur, g0), g0)
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : {S.actor(~X, Fi.RA(E, X, _), o) == None{} : Re.MA(X)}
      gone.settle(~X, z, S.Answer.is_lost(an), xs, j, o, x, cur, g0)
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : {S.actor(~X, Fi.RA(E, X, _), o) == None{} : Re.MA(X)}
      gone.end(~X, Nat.is_eq(j, o), xs, j, o, {==}, g0)

def step.gone(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +q: H.Request, +o: Nat, +op: Open(S.Host.ports(E, X, h), o), +g0: {S.actor(~X, S.Host.actors(E, X, h), o) == None{} : Re.MA(X)}) ->
  {S.actor(~X, Fi.RA(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o) == None{} : Re.MA(X)}:
  match h:
    case H.Host{+e, +ps, +xs}:
      move.gone(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), o, op, g0)

# A range of the table
# --------------------

# o is open, and shows the bytes. Or it was stopped, which z says
def State(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +z: Bool, +ps: H.Ports(), +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes()) -> Data:
  K.P2(Open(ps, o), S.Any(Sees(X, read, S.actor(~X, xs, o), a, n, bs), K.P2({S.actor(~X, xs, o) == None{} : Re.MA(X)}, {z == True{} : Bool})))

def HS(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -E: Data, +z: Bool, +h: H.Host<E, X>, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes()) -> Data:
  State(~X, ~read, z, S.Host.ports(E, X, h), S.Host.actors(E, X, h), o, a, n, bs)

def kept.any(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -z: Bool, -ps: H.Ports(), -xs: S.Actors(X), +o: Nat, -a: Nat, -n: Nat, -bs: T.Bytes(), +q: H.Request, k: Kept(~X, ~read, ps, xs, o, a, n, bs, q)) ->
  S.Any(Sees(X, read, S.actor(~X, xs, o), a, n, bs), K.P2({S.actor(~X, xs, o) == None{} : Re.MA(X)}, {Bool.or(S.Request.is_stop(q, o), z) == True{} : Bool})):
  match k:
    case Inl{s}:
      Inl{s}
    case Inr{(g, (_, e))}:
      Inr{(g, (%Equal.sym(Bool, S.Request.is_stop(q, o), True{}, e) : {Bool.or(_, z) == True{} : Bool}; {==}))}

def state.any(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +z: Bool, +h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)), +op: Open(S.Host.ports(E, X, h), o),
  s: S.Any(Sees(X, read, S.actor(~X, S.Host.actors(E, X, h), o), a, n, bs), K.P2({S.actor(~X, S.Host.actors(E, X, h), o) == None{} : Re.MA(X)}, {z == True{} : Bool})),
  +held: F.Held(registry(S.Host.env(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))), S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n)) ->
  S.Any(Sees(X, read, S.actor(~X, S.Host.actors(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o), a, n, bs), K.P2({S.actor(~X, S.Host.actors(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o) == None{} : Re.MA(X)}, {Bool.or(S.Request.is_stop(q, o), z) == True{} : Bool})):
  match s:
    case Inl{+s0}:
      kept.any(~X, ~read, z, S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), S.Host.actors(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n, bs, q, step.sees(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, h, q, o, a, n, bs, fine, sized, op, s0)(held))
    case Inr{(+g, e)}:
      Inr{(step.gone(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q, o, op, g), Bo.or.r(S.Request.is_stop(q, o), z, e))}

def state.step(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +z: Bool, +h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)), st: HS(~X, ~read, E, z, h, o, a, n, bs),
  +held: F.Held(registry(S.Host.env(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))), S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n)) -> HS(~X, ~read, E, Bool.or(S.Request.is_stop(q, o), z), S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), o, a, n, bs):
  (+op, s) = st
  (step.open(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q, o, op), state.any(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, z, h, q, o, a, n, bs, fine, sized, op, s, held))

def env.old(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +g: E, m: S.Moved<E, X, change, publish, ask, external, e, g>, +o: Nat, +a: Nat, +n: Nat, np: {S.Moved.is_publish(E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m) == False{} : Bool},
  h: S.Any(S.Named(registry(e), Some{o}, a, n), F.Moved.adds(E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m, Some{o}, a, n))) -> S.Named(registry(e), Some{o}, a, n):
  match m h:
    case S.Moved.change{_, _} Inl{nm}:
      nm
    case S.Moved.change{_, _} Inr{no}:
      Empty.absurd(S.Named(registry(e), Some{o}, a, n), no)
    case S.Moved.ask{_, _, _} Inl{nm}:
      nm
    case S.Moved.ask{_, _, _} Inr{no}:
      Empty.absurd(S.Named(registry(e), Some{o}, a, n), no)
    case S.Moved.other{_, _, _} Inl{nm}:
      nm
    case S.Moved.other{_, _, _} Inr{no}:
      Empty.absurd(S.Named(registry(e), Some{o}, a, n), no)
    case S.Moved.publish{_, _, _, _, _} _:
      K.ft(S.Named(registry(e), Some{o}, a, n), np)

def env.back(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +g: E, fine: Fine(e), mv: S.Ex(S.Moved<E, X, change, publish, ask, external, e, g>, m => {S.Moved.is_publish(E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m) == False{} : Bool}), +o: Nat, +a: Nat, +n: Nat, nm: S.Named(registry(g), Some{o}, a, n)) ->
  S.Named(registry(e), Some{o}, a, n):
  (+m, np) = mv
  env.old(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, g, m, o, a, n, np, back(e)(g)(m)(fine)(Some{o})(a)(n)(nm))

def Fresh(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +z: Bool, +ps: H.Ports(), +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat) -> Data:
  S.Ex(T.Bytes(), bs => State(~X, ~read, z, ps, xs, o, a, n, bs))

# a range that a collect published shows the bytes of the reply
def collect.new(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, p: H.Pulse<X>, +xs: S.Actors(X), +qs: H.Ports(), +j: Nat, +o: Nat, +x: X, +a: Nat, +n: Nat, -z: Bool, lost: Bool, oj: {o == j : Nat}, op: Open(qs, j), nl: {lost == False{} : Bool}, sh: F.Pulse.shows(X, read, p, a, n)) ->
  Fresh(~X, ~read, z, qs, S.Actors.settle(~X, xs, j, x, p, lost), o, a, n):
  match p lost:
    case H.Pulse.reply{+y, +q} True{}:
      K.ft(Fresh(~X, ~read, z, qs, S.Actors.settle(~X, xs, j, x, H.Pulse.reply{y, q}, True{}), o, a, n), nl)
    case H.Pulse.reply{+y, _} False{}:
      (+bs, rd) = sh
      %Equal.sym(Nat, o, j, oj) : Fresh(~X, ~read, z, qs, Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}}), _, a, n)
      (bs, (op, Inl{(%Equal.sym(Re.MA(X), S.actor(~X, Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}}), j), Some{H.Actor{y, None{}}}, Np.get.same(~H.Actor<X>, xs, j, H.Actor{y, None{}})) : Sees(X, read, _, a, n, bs); rd)}))
    case H.Pulse.end{+y, +q} _:
      Empty.absurd(Fresh(~X, ~read, z, qs, S.Actors.settle(~X, xs, j, x, H.Pulse.end{y, q}, lost), o, a, n), sh)

def collect.named(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +t: H.Regions(), +p: H.Pulse<X>, +xs: S.Actors(X), +qs: H.Ports(), +j: Nat, +o: Nat, +x: X, +a: Nat, +n: Nat, -z: Bool, +lost: Bool, op: Open(qs, j), h: S.Any(S.Named(t, Some{o}, a, n), K.P2({o == j : Nat}, K.P2({lost == False{} : Bool}, F.Pulse.shows(X, read, p, a, n))))) ->
  S.Any(S.Named(t, Some{o}, a, n), Fresh(~X, ~read, z, qs, S.Actors.settle(~X, xs, j, x, p, lost), o, a, n)):
  match h:
    case Inl{nm}:
      Inl{nm}
    case Inr{(oj, (nl, sh))}:
      Inr{collect.new(~X, ~read, p, xs, qs, j, o, x, a, n, z, lost, oj, op, nl, sh)}

def move.named(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: Fi.RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +o: Nat, +a: Nat, +n: Nat, -flag: Bool, +fine: Fine(e)) ->
  @+nm: S.Named(registry(Fi.RE(E, X, r)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, r), Fi.RA(E, X, r), o, a, n)):
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : (@+nm: S.Named(registry(Fi.RE(E, X, _)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n)))
      +nm => Inl{nm}
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : (@+nm: S.Named(registry(Fi.RE(E, X, _)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n)))
      +nm => Inl{env.back(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e, g, fine, mv, o, a, n, nm)}
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : (@+nm: S.Named(registry(Fi.RE(E, X, _)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n)))
      +nm => Inl{nm}
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : (@+nm: S.Named(registry(Fi.RE(E, X, _)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n)))
      +nm => Inl{nm}
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : (@+nm: S.Named(registry(Fi.RE(E, X, _)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n)))
      +nm => Inl{change.back(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e, e1, fine, m1, Some{o}, a, n, change.back(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e1, e2, Fi.change.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e, e1, fine, m1), m2, Some{o}, a, n, nm))}
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : (@+nm: S.Named(registry(Fi.RE(E, X, _)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n)))
      +nm => collect.named(~X, ~read, registry(e), z, xs, qs, j, o, x, a, n, flag, S.Answer.is_lost(an), open.freed(ys, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), qs, j, freed, (H.Port.idle{0n}, Np.get.same(~H.Port, ps, j, H.Port.idle{0n}))), back(e)(g)(S.Moved.publish{j, qs, z, an, by})(fine)(Some{o})(a)(n)(nm))
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : (@+nm: S.Named(registry(Fi.RE(E, X, _)), Some{o}, a, n) -> S.Any(S.Named(registry(e), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, _), Fi.RA(E, X, _), o, a, n)))
      +nm => Inl{nm}

def step.named(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, -flag: Bool, +fine: Fine(S.Host.env(E, X, h))) ->
  @+nm: S.Named(registry(Fi.RE(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))), Some{o}, a, n) -> S.Any(S.Named(registry(S.Host.env(E, X, h)), Some{o}, a, n), Fresh(~X, ~read, flag, Fi.RP(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), Fi.RA(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n)):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.named(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), o, a, n, flag, fine)

def HF(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -E: Data, +z: Bool, +h: H.Host<E, X>, +o: Nat, +a: Nat, +n: Nat) -> Data:
  Fresh(~X, ~read, z, S.Host.ports(E, X, h), S.Host.actors(E, X, h), o, a, n)

def fresh.step(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +z: Bool, +h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)), f: HF(~X, ~read, E, z, h, o, a, n),
  +held: F.Held(registry(S.Host.env(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))), S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n)) -> HF(~X, ~read, E, Bool.or(S.Request.is_stop(q, o), z), S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), o, a, n):
  (+bs, st) = f
  (bs, state.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, z, h, q, o, a, n, bs, fine, sized, st, held))

def named.next(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +z: Bool, +h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)),
  d: S.Any(S.Named(registry(S.Host.env(E, X, h)), Some{o}, a, n), HF(~X, ~read, E, Bool.or(S.Request.is_stop(q, o), z), S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), o, a, n)), ih: @+nm: S.Named(registry(S.Host.env(E, X, h)), Some{o}, a, n) -> HF(~X, ~read, E, z, h, o, a, n),
  +held: F.Held(registry(S.Host.env(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))), S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n)) -> HF(~X, ~read, E, Bool.or(S.Request.is_stop(q, o), z), S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), o, a, n):
  match d:
    case Inl{+old}:
      fresh.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, z, h, q, o, a, n, fine, sized, ih(old), held)
    case Inr{new}:
      new

# LEMMA: each range of the table has its bytes in its owner, or the owner was stopped
def named.kept(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), qs: Co.RQ(), +o: Nat, +a: Nat, +n: Nat, +nm: S.Named(registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs))), Some{o}, a, n)) ->
  HF(~X, ~read, E, F.stops(qs, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs), o, a, n):
  match qs:
    case Nil{}:
      Empty.absurd(HF(~X, ~read, E, False{}, S.Host.opened(E, X, e0), o, a, n), clean(o)(a)(n)(nm))
    case Con{+q, +before}:
      named.next(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, F.stops(before, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, o, a, n, Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, before, fine), +i => Sz.host.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~holds, e0, fine, before, i),
        step.named(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, o, a, n, Bool.or(S.Request.is_stop(q, o), F.stops(before, o)), Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, before, fine))(nm),
        +old => named.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, before, o, a, n, old), Inl{nm})

# A view
# ------

def launch.pinned(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +e1: E, fine: Fine(e), m1: S.Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), +ps: H.Ports(), +xs: S.Actors(X), +qs: H.Ports(), +j: Nat, +ys: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat,
  bound: S.Bound(registry(e1), j, ps, ys, qs), seen: S.Viewed(~X, xs, ys), h: S.Any(F.Pinned(ps, o, a, n), New(ys, o, a, n))) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))):
  match h:
    case Inl{p}:
      Inl{p}
    case Inr{+i}:
      Inr{(change.back(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e, e1, fine, m1, Some{o}, a, n, new.named(ys, registry(e1), j, ps, qs, o, a, n, bound, i)), new.lives(~X, ys, xs, o, a, n, seen, i))}

# a view after a request is one from before, or a new one of a range of the table, and its owner has a machine
def move.pinned(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: Fi.RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +o: Nat, +a: Nat, +n: Nat, +fine: Fine(e)) ->
  @+pn: F.Pinned(Fi.RP(E, X, r), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))):
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : (@+pn: F.Pinned(Fi.RP(E, X, _), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))))
      +pn => Inl{pn}
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : (@+pn: F.Pinned(Fi.RP(E, X, _), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))))
      +pn => Inl{pn}
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : (@+pn: F.Pinned(Fi.RP(E, X, _), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))))
      +pn => Inl{pinned.idle(ps, j, 0n, o, a, n, pn)}
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : (@+pn: F.Pinned(Fi.RP(E, X, _), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))))
      +pn => Inl{pinned.idle(ps, j, 0n, o, a, n, pn)}
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : (@+pn: F.Pinned(Fi.RP(E, X, _), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))))
      +pn => launch.pinned(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e, e1, fine, m1, ps, xs, qs, j, ys, o, a, n, bound, seen, pinned.run(registry(e1), ps, qs, j, ys, o, a, n, bound, pn))
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : (@+pn: F.Pinned(Fi.RP(E, X, _), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))))
      +pn => Inl{pinned.idle(ps, j, 0n, o, a, n, pinned.freed(ys, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), qs, o, a, n, freed, pn))}
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : (@+pn: F.Pinned(Fi.RP(E, X, _), o, a, n) -> S.Any(F.Pinned(ps, o, a, n), K.P2(S.Named(registry(e), Some{o}, a, n), Lives(~X, xs, o))))
      +pn => Inl{pn}

def step.pinned(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +fine: Fine(S.Host.env(E, X, h))) ->
  @+pn: F.Pinned(Fi.RP(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n) -> S.Any(F.Pinned(S.Host.ports(E, X, h), o, a, n), K.P2(S.Named(registry(S.Host.env(E, X, h)), Some{o}, a, n), Lives(~X, S.Host.actors(E, X, h), o))):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.pinned(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), o, a, n, fine)

# o is open and shows the bytes
def Shows(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -E: Data, +h: H.Host<E, X>, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes()) -> Data:
  K.P2(Open(S.Host.ports(E, X, h), o), Sees(X, read, S.actor(~X, S.Host.actors(E, X, h), o), a, n, bs))

def kept.pinned(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +ps: H.Ports(), +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), pn: F.Pinned(ps, o, a, n), -q: H.Request, k: Kept(~X, ~read, ps, xs, o, a, n, bs, q)) -> Sees(X, read, S.actor(~X, xs, o), a, n, bs):
  match k:
    case Inl{s}:
      s
    case Inr{(_, (free, _))}:
      K.ft(Sees(X, read, S.actor(~X, xs, o), a, n, bs), Equal.trans(Bool, True{}, H.Ports.has(ps, o), False{}, Equal.sym(Bool, H.Ports.has(ps, o), True{}, Sa.pinned.has(ps, o, a, n, pn)), free))

def shows.step(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)), v: Shows(~X, ~read, E, h, o, a, n, bs),
  +pn: F.Pinned(S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n)) -> Shows(~X, ~read, E, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), o, a, n, bs):
  (+op, +s) = v
  (step.open(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q, o, op), kept.pinned(~X, ~read, S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), S.Host.actors(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n, bs, pn, q, step.sees(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, h, q, o, a, n, bs, fine, sized, op, s)(Inr{pn})))

def EShows(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -E: Data, +h: H.Host<E, X>, +o: Nat, +a: Nat, +n: Nat) -> Data:
  S.Ex(T.Bytes(), bs => Shows(~X, ~read, E, h, o, a, n, bs))

def shows.next(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +h: H.Host<E, X>, +q: H.Request, +o: Nat, +a: Nat, +n: Nat, +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)), v: EShows(~X, ~read, E, h, o, a, n),
  +pn: F.Pinned(S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o, a, n)) -> EShows(~X, ~read, E, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), o, a, n):
  (+bs, w) = v
  (bs, shows.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, h, q, o, a, n, bs, fine, sized, w, pn))

def lives.sees(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), -z: Bool, s: S.Any(Sees(X, read, S.actor(~X, xs, o), a, n, bs), K.P2({S.actor(~X, xs, o) == None{} : Re.MA(X)}, {z == True{} : Bool})), l: Lives(~X, xs, o)) -> Sees(X, read, S.actor(~X, xs, o), a, n, bs):
  match s:
    case Inl{s0}:
      s0
    case Inr{(g, _)}:
      (+y, e) = l
      K.none.some(H.Actor<X>, Sees(X, read, S.actor(~X, xs, o), a, n, bs), y, Equal.trans(Re.MA(X), None{}, S.actor(~X, xs, o), Some{y}, Equal.sym(Re.MA(X), S.actor(~X, xs, o), None{}, g), e))

def fresh.lives(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -E: Data, -z: Bool, +h: H.Host<E, X>, +o: Nat, +a: Nat, +n: Nat, f: HF(~X, ~read, E, z, h, o, a, n), l: Lives(~X, S.Host.actors(E, X, h), o)) -> EShows(~X, ~read, E, h, o, a, n):
  (+bs, (op, s)) = f
  (bs, (op, lives.sees(~X, ~read, S.Host.actors(E, X, h), o, a, n, bs, z, s, l)))

def none.port(k: Nat, +pins: List<&2, H.Pin>, at: {S.port(Tr.Tree.none{}, k) == Some{H.Port.running{pins}} : S.MP()}) -> Empty:
  match k:
    case 0n:
      K.none.some(H.Port, Empty, H.Port.running{pins}, at)
    case 1n+_:
      K.none.some(H.Port, Empty, H.Port.running{pins}, at)

def none.pinned(+o: Nat, +a: Nat, +n: Nat, h: F.Pinned(Tr.Tree.none{}, o, a, n)) -> Empty:
  (+k, (+pins, (_, (at, _)))) = h
  none.port(k, pins, at)

# a view that exists, or that can be bound now
def Viewable(~E: Data, ~X: Data, ~registry: E -> H.Regions(), +h: H.Host<E, X>, +o: Nat, +a: Nat, +n: Nat) -> Data:
  S.Any(F.Pinned(S.Host.ports(E, X, h), o, a, n), K.P2(S.Named(registry(S.Host.env(E, X, h)), Some{o}, a, n), Lives(~X, S.Host.actors(E, X, h), o)))

# LEMMA: the owner of each view shows its bytes. It was not stopped
def pinned.kept(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), qs: Co.RQ(), +o: Nat, +a: Nat, +n: Nat, d: Viewable(~E, ~X, ~registry, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs), o, a, n)) ->
  EShows(~X, ~read, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs), o, a, n):
  match qs d:
    case Nil{} Inl{p}:
      Empty.absurd(EShows(~X, ~read, E, S.Host.opened(E, X, e0), o, a, n), none.pinned(o, a, n, p))
    case Nil{} Inr{(+nm, l)}:
      fresh.lives(~X, ~read, E, False{}, S.Host.opened(E, X, e0), o, a, n, named.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, Nil{}, o, a, n, nm), l)
    case Con{+q, +before} Inl{+pn}:
      shows.next(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, o, a, n, Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, before, fine), +i => Sz.host.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~holds, e0, fine, before, i),
        pinned.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, before, o, a, n, step.pinned(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, o, a, n, Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, before, fine))(pn)), pn)
    case Con{+q, +before} Inr{(+nm, l)}:
      fresh.lives(~X, ~read, E, F.stops(Con{q, before}, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{q, before}), o, a, n, named.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, Con{q, before}, o, a, n, nm), l)

# Until the collect
# -----------------

def move.runs(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: Fi.RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +k: Nat, +pins: List<&2, H.Pin>, nc: {S.Request.is_collect(q, k) == False{} : Bool}, +wp: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}) ->
  {S.port(Fi.RP(E, X, r), k) == Some{H.Port.running{pins}} : S.MP()}:
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : {S.port(Fi.RP(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
      wp
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : {S.port(Fi.RP(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
      wp
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : {S.port(Fi.RP(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
      Re.port.other(ps, j, k, H.Port.idle{0n}, Some{H.Port.running{pins}}, Re.apart.none(ps, j, k, pins, wp, no), wp)
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : {S.port(Fi.RP(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
      Re.port.other(ps, j, k, H.Port.idle{0n}, Some{H.Port.running{pins}}, Re.apart.none(ps, j, k, pins, wp, no), wp)
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : {S.port(Fi.RP(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
      Re.port.other(qs, j, k, H.Port.running{ys}, Some{H.Port.running{pins}}, Re.apart.idle(ps, j, k, pins, 0n, wp, idle), Re.bound.runs(registry(e1), j, ps, qs, ys, k, pins, bound, wp))
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : {S.port(Fi.RP(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
      Re.freed.runs(ys, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), qs, k, pins, freed, Re.port.other(ps, j, k, H.Port.idle{0n}, Some{H.Port.running{pins}}, Re.not.this(j, k, q, qe, nc), wp))
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : {S.port(Fi.RP(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
      wp

def step.runs(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +q: H.Request, +k: Nat, +pins: List<&2, H.Pin>, nc: {S.Request.is_collect(q, k) == False{} : Bool}, +wp: {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}) ->
  {S.port(Fi.RP(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), k) == Some{H.Port.running{pins}} : S.MP()}:
  match h:
    case H.Host{+e, +ps, +xs}:
      move.runs(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), k, pins, nc, wp)

def View(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -E: Data, +h: H.Host<E, X>, +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes()) -> Data:
  K.P2({S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}, Shows(~X, ~read, E, h, o, a, n, bs))

def view.next(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +h: H.Host<E, X>, +q: H.Request, +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, +w: Bool, +bs: T.Bytes(), +i: F.In(H.Pin, H.Pin{o, a, n, w}, pins), nc: {S.Request.is_collect(q, k) == False{} : Bool},
  +fine: Fine(S.Host.env(E, X, h)), sized: @+i: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), i)), v: View(~X, ~read, E, h, k, pins, o, a, n, bs)) -> View(~X, ~read, E, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), k, pins, o, a, n, bs):
  (+wp, sh) = v
  +wq = step.runs(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q, k, pins, nc, wp)
  (wq, shows.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, h, q, o, a, n, bs, fine, sized, sh, (k, (pins, (w, (wq, i))))))

def view.run(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), qs: Co.RQ(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, +w: Bool, +bs: T.Bytes(), +i: F.In(H.Pin, H.Pin{o, a, n, w}, pins), +nc: {F.collects(qs, k) == False{} : Bool},
  v: View(~X, ~read, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), k, pins, o, a, n, bs)) -> View(~X, ~read, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), k, pins, o, a, n, bs):
  match qs:
    case Nil{}:
      v
    case Con{+q, +before}:
      view.next(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, before, qs0)), q, k, pins, o, a, n, w, bs, i, Bo.or.f.l(S.Request.is_collect(q, k), F.collects(before, k), nc),
        Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, List.append(&2, H.Request, before, qs0), fine), +i => Sz.host.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~holds, e0, fine, List.append(&2, H.Request, before, qs0), i),
        view.run(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, before, k, pins, o, a, n, w, bs, i, Bo.or.f.r(S.Request.is_collect(q, k), F.collects(before, k), nc), v))

def at.sees(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, h: H.Host<E, X>, +o: Nat, +v: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), s: Sees(X, read, S.actor(~X, S.Host.actors(E, X, h), o), a, n, bs)) ->
  {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == Some{bs} : Reads()}:
  match h:
    case H.Host{_, _, +xs}:
      sees.some(~X, ~read, S.actor(~X, xs, o), a, n, bs, s)

def at.gone(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, h: H.Host<E, X>, +o: Nat, +v: Nat, +a: Nat, +n: Nat, g: {S.actor(~X, S.Host.actors(E, X, h), o) == None{} : Re.MA(X)}) ->
  {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == None{} : Reads()}:
  match h:
    case H.Host{_, _, +xs}:
      %Equal.sym(Re.MA(X), S.actor(~X, xs, o), None{}, g) : {Maybe.bind(&2, H.Actor<X>, T.Bytes(), _, act => H.Actor.read(~X, act, read, a, n)) == None{} : Reads()}
      {==}

def view.sees(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -E: Data, -h: H.Host<E, X>, -k: Nat, -pins: List<&2, H.Pin>, -o: Nat, -a: Nat, -n: Nat, -bs: T.Bytes(), v: View(~X, ~read, E, h, k, pins, o, a, n, bs)) -> Sees(X, read, S.actor(~X, S.Host.actors(E, X, h), o), a, n, bs):
  (_, (_, s)) = v
  s

def view.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, +w: Bool, +wp: {S.port(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), k) == Some{H.Port.running{pins}} : S.MP()},
  +i: F.In(H.Pin, H.Pin{o, a, n, w}, pins), +nc: {F.collects(qs, k) == False{} : Bool}, v: EShows(~X, ~read, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, a, n)) ->
  {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), H.Backing{Some{o}, 0n, a, n}) == F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, 0n, a, n}) : Reads()}:
  (+bs, (+op, +s)) = v
  Equal.trans(Reads(), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), H.Backing{Some{o}, 0n, a, n}), Some{bs}, F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, 0n, a, n}),
    (%Co.after.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs, qs0) : {F.Host.at(~E, ~X, ~read, ~local, _, H.Backing{Some{o}, 0n, a, n}) == Some{bs} : Reads()};
      at.sees(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), o, 0n, a, n, bs,
        view.sees(~X, ~read, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), k, pins, o, a, n, bs, view.run(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, qs, k, pins, o, a, n, w, bs, i, nc, (wp, (op, s)))))),
    Equal.sym(Reads(), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, 0n, a, n}), Some{bs}, at.sees(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, 0n, a, n, bs, s)))

# LEMMA 1b: the bytes under a view of the slot k stay until k is collected, whatever happens to the range or to its owner
def view.stays(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, +a: Nat, +n: Nat, +w: Bool,
  +wp: {S.port(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), k) == Some{H.Port.running{pins}} : S.MP()}, +i: F.In(H.Pin, H.Pin{o, a, n, w}, pins), +nc: {F.collects(qs, k) == False{} : Bool}) ->
  {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), H.Backing{Some{o}, 0n, a, n}) == F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, 0n, a, n}) : Reads()}:
  view.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, qs, k, pins, o, a, n, w, wp, i, nc, pinned.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, qs0, o, a, n, Inl{(k, (pins, (w, (wp, i))))}))

# Until a range leaves the table
# ------------------------------

def finds.start(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, qs: Co.RQ(), +r: H.Range, +b: H.Backing, f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, r, b)) -> {H.Range.lookup(r, registry(S.Host.env(E, X, h))) == Some{b} : Maybe<&2, H.Backing>}:
  match qs:
    case Nil{}:
      f
    case Con{+q, +before}:
      (_, more) = f
      finds.start(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before, r, b, more)

# the last state finds the range
def finds.end(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, qs: Co.RQ(), +r: H.Range, +b: H.Backing, f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs, r, b)) -> {H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs)))) == Some{b} : Maybe<&2, H.Backing>}:
  match qs:
    case Nil{}:
      f
    case Con{_, _}:
      (e, _) = f
      e

def finds.app(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, +b: H.Backing, f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b)) ->
  {H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0))))) == Some{b} : Maybe<&2, H.Backing>}:
  %Equal.sym(H.Host<E, X>, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), Co.after.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs, qs0)) :
    {H.Range.lookup(r, registry(S.Host.env(E, X, _))) == Some{b} : Maybe<&2, H.Backing>}
  finds.end(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b, f)

def finds.more(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +q: H.Request, +before: Co.RQ(), +r: H.Range, +b: H.Backing, f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, Con{q, before}, r, b)) -> F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before, r, b):
  (_, more) = f
  more

def region.run(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), qs: Co.RQ(), +r: H.Range, +v: Nat, +o: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, H.Backing{Some{o}, v, a, n}),
  st: HS(~X, ~read, E, False{}, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, a, n, bs)) -> HS(~X, ~read, E, F.stops(qs, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), o, a, n, bs):
  match qs:
    case Nil{}:
      st
    case Con{+q, +before}:
      state.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, F.stops(before, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, before, qs0)), q, o, a, n, bs,
        Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, List.append(&2, H.Request, before, qs0), fine), +i => Sz.host.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~holds, e0, fine, List.append(&2, H.Request, before, qs0), i),
        region.run(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, before, r, v, o, a, n, bs, finds.more(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), q, before, r, H.Backing{Some{o}, v, a, n}, f), st),
        Inl{(r, (v, finds.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs0, Con{q, before}, r, H.Backing{Some{o}, v, a, n}, f)))})

def Gone(~X: Data, -E: Data, +h: H.Host<E, X>, +o: Nat) -> Data:
  K.P2(Open(S.Host.ports(E, X, h), o), {S.actor(~X, S.Host.actors(E, X, h), o) == None{} : Re.MA(X)})

def gone.next(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +q: H.Request, +o: Nat, g: Gone(~X, E, h, o)) -> Gone(~X, E, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), o):
  (+op, +e) = g
  (step.open(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q, o, op), step.gone(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q, o, op, e))

# a slot that was stopped stays so
def gone.run(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, qs: Co.RQ(), +o: Nat, g: Gone(~X, E, h, o)) -> Gone(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs), o):
  match qs:
    case Nil{}:
      g
    case Con{+q, +before}:
      gone.next(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before), q, o, gone.run(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before, o, g))

def gone.last(~X: Data, -E: Data, -h: H.Host<E, X>, -o: Nat, g: Gone(~X, E, h, o)) -> {S.actor(~X, S.Host.actors(E, X, h), o) == None{} : Re.MA(X)}:
  (_, e) = g
  e

def gone.read(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -G: Data, +h: H.Host<E, X>, +o: Nat, +v: Nat, +a: Nat, +n: Nat, +cs: T.Bytes(), g: {S.actor(~X, S.Host.actors(E, X, h), o) == None{} : Re.MA(X)},
  got: {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}) -> G:
  K.none.some(T.Bytes(), G, cs, Equal.trans(Reads(), None{}, F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}), Some{cs},
    Equal.sym(Reads(), F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}), None{}, at.gone(~E, ~X, ~read, ~local, h, o, v, a, n, g)), got))

def region.end(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +h: H.Host<E, X>, -b: Reads(), -z: Bool, +o: Nat, +v: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), +cs: T.Bytes(),
  got: {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}, first: {b == Some{bs} : Reads()}, st: HS(~X, ~read, E, z, h, o, a, n, bs)) -> {b == Some{cs} : Reads()}:
  match st:
    case (_, Inl{s}):
      Equal.trans(Reads(), b, Some{bs}, Some{cs}, first, Equal.trans(Reads(), Some{bs}, F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}), Some{cs},
        Equal.sym(Reads(), F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}), Some{bs}, at.sees(~E, ~X, ~read, ~local, h, o, v, a, n, bs, s)), got))
    case (_, Inr{(g, _)}):
      gone.read(~E, ~X, ~read, ~local, {b == Some{cs} : Reads()}, h, o, v, a, n, cs, g, got)

def gone.app(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +qs0: Co.RQ(), +qs: Co.RQ(), +o: Nat, g: Gone(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o)) -> {S.actor(~X, S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0))), o) == None{} : Re.MA(X)}:
  %Equal.sym(H.Host<E, X>, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), Co.after.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs, qs0)) :
    {S.actor(~X, S.Host.actors(E, X, _), o) == None{} : Re.MA(X)}
  gone.last(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), o, gone.run(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, o, g))

def region.from(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, +v: Nat, +o: Nat, +a: Nat, +n: Nat, +cs: T.Bytes(), +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, H.Backing{Some{o}, v, a, n}),
  got: {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}, z: HF(~X, ~read, E, F.stops(qs0, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, a, n)) ->
  {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}:
  match z:
    case (+bs, (+op, Inl{+s})):
      region.end(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, v, a, n}), F.stops(qs, o), o, v, a, n, bs, cs, got,
        at.sees(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, v, a, n, bs, s), region.run(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, qs, r, v, o, a, n, bs, f, (op, Inl{s})))
    case (_, (+op, Inr{(+g, _)})):
      gone.read(~E, ~X, ~read, ~local, {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), o, v, a, n, cs,
        gone.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs0, qs, o, (op, g)), got)

# Private bytes
# -------------

def change.local(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +g: E, fine: Fine(e), c: S.Ex(H.Change, d => {change(e)(d) == Some{g} : Maybe<&2, E>}), +a: Nat, +n: Nat, old: S.Named(registry(e), None{}, a, n), new: S.Named(registry(g), None{}, a, n)) -> {local(g)(a)(n) == local(e)(a)(n) : Reads()}:
  (+d, by) = c
  private(e)(g)(S.Moved.change{d, by})(fine)(a)(n)(old)(new)

def env.local(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +g: E, fine: Fine(e), mv: S.Ex(S.Moved<E, X, change, publish, ask, external, e, g>, m => {S.Moved.is_publish(E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m) == False{} : Bool}), +a: Nat, +n: Nat, old: S.Named(registry(e), None{}, a, n), new: S.Named(registry(g), None{}, a, n)) ->
  {local(g)(a)(n) == local(e)(a)(n) : Reads()}:
  (+m, _) = mv
  private(e)(g)(m)(fine)(a)(n)(old)(new)

def launch.local(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +e1: E, +e2: E, fine: Fine(e), fine1: Fine(e1), m1: S.Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), m2: S.Ex(H.Change, d => {change(e1)(d) == Some{e2} : Maybe<&2, E>}),
  +a: Nat, +n: Nat, old: S.Named(registry(e), None{}, a, n), +mid: S.Named(registry(e1), None{}, a, n), new: S.Named(registry(e2), None{}, a, n)) -> {local(e2)(a)(n) == local(e)(a)(n) : Reads()}:
  Equal.trans(Reads(), local(e2)(a)(n), local(e1)(a)(n), local(e)(a)(n), change.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~private, e1, e2, fine1, m2, a, n, mid, new), change.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~private, e, e1, fine, m1, a, n, old, mid))

def move.local(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: Fi.RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +a: Nat, +n: Nat, +fine: Fine(e), +old: S.Named(registry(e), None{}, a, n)) ->
  @+new: S.Named(registry(Fi.RE(E, X, r)), None{}, a, n) -> {local(Fi.RE(E, X, r))(a)(n) == local(e)(a)(n) : Reads()}:
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : (@+new: S.Named(registry(Fi.RE(E, X, _)), None{}, a, n) -> {local(Fi.RE(E, X, _))(a)(n) == local(e)(a)(n) : Reads()})
      +new => {==}
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : (@+new: S.Named(registry(Fi.RE(E, X, _)), None{}, a, n) -> {local(Fi.RE(E, X, _))(a)(n) == local(e)(a)(n) : Reads()})
      +new => env.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~private, e, g, fine, mv, a, n, old, new)
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : (@+new: S.Named(registry(Fi.RE(E, X, _)), None{}, a, n) -> {local(Fi.RE(E, X, _))(a)(n) == local(e)(a)(n) : Reads()})
      +new => {==}
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : (@+new: S.Named(registry(Fi.RE(E, X, _)), None{}, a, n) -> {local(Fi.RE(E, X, _))(a)(n) == local(e)(a)(n) : Reads()})
      +new => {==}
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : (@+new: S.Named(registry(Fi.RE(E, X, _)), None{}, a, n) -> {local(Fi.RE(E, X, _))(a)(n) == local(e)(a)(n) : Reads()})
      +new => launch.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~private, e, e1, e2, fine, Fi.change.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e, e1, fine, m1), m1, m2, a, n, old, change.back(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e1, e2, Fi.change.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e, e1, fine, m1), m2, None{}, a, n, new), new)
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : (@+new: S.Named(registry(Fi.RE(E, X, _)), None{}, a, n) -> {local(Fi.RE(E, X, _))(a)(n) == local(e)(a)(n) : Reads()})
      +new => private(e)(g)(S.Moved.publish{j, qs, z, an, by})(fine)(a)(n)(old)(new)
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(Fi.RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : (@+new: S.Named(registry(Fi.RE(E, X, _)), None{}, a, n) -> {local(Fi.RE(E, X, _))(a)(n) == local(e)(a)(n) : Reads()})
      +new => {==}

def step.local(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), h: H.Host<E, X>, +q: H.Request, +a: Nat, +n: Nat, +fine: Fine(S.Host.env(E, X, h)), +old: S.Named(registry(S.Host.env(E, X, h)), None{}, a, n)) ->
  @+new: S.Named(registry(Fi.RE(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))), None{}, a, n) -> {local(Fi.RE(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)))(a)(n) == local(S.Host.env(E, X, h))(a)(n) : Reads()}:
  match h:
    case H.Host{+e, +ps, +xs}:
      move.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), a, n, fine, old)

def region.local(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), qs: Co.RQ(), +r: H.Range, +v: Nat, +a: Nat, +n: Nat,
  +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, H.Backing{None{}, v, a, n})) ->
  {local(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0))))(a)(n) == local(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)))(a)(n) : Reads()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +before}:
      +more = finds.more(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), q, before, r, H.Backing{None{}, v, a, n}, f)
      Equal.trans(Reads(), local(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, Con{q, before}, qs0))))(a)(n), local(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, before, qs0))))(a)(n),
        local(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)))(a)(n),
        step.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, before, qs0)), q, a, n, Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, List.append(&2, H.Request, before, qs0), fine),
          (r, (v, finds.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs0, before, r, H.Backing{None{}, v, a, n}, more))))((r, (v, finds.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs0, Con{q, before}, r, H.Backing{None{}, v, a, n}, f)))),
        region.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, e0, fine, qs0, before, r, v, a, n, more))

def at.local(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, h: H.Host<E, X>, +v: Nat, +a: Nat, +n: Nat) ->
  {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{None{}, v, a, n}) == local(S.Host.env(E, X, h))(a)(n) : Reads()}:
  match h:
    case H.Host{_, _, _}:
      {==}

def region.app(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, b: H.Backing, +cs: T.Bytes(), +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b),
  got: {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), b) == Some{cs} : Reads()}) -> {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b) == Some{cs} : Reads()}:
  match b:
    case H.Backing{None{}, +v, +a, +n}:
      +h1 = S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0))
      +h0 = S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)
      K.trans4(Reads(), F.Host.at(~E, ~X, ~read, ~local, h0, H.Backing{None{}, v, a, n}), local(S.Host.env(E, X, h0))(a)(n), local(S.Host.env(E, X, h1))(a)(n), F.Host.at(~E, ~X, ~read, ~local, h1, H.Backing{None{}, v, a, n}), Some{cs},
        at.local(~E, ~X, ~read, ~local, h0, v, a, n),
        Equal.sym(Reads(), local(S.Host.env(E, X, h1))(a)(n), local(S.Host.env(E, X, h0))(a)(n), region.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, e0, fine, qs0, qs, r, v, a, n, f)),
        Equal.sym(Reads(), F.Host.at(~E, ~X, ~read, ~local, h1, H.Backing{None{}, v, a, n}), local(S.Host.env(E, X, h1))(a)(n), at.local(~E, ~X, ~read, ~local, h1, v, a, n)), got)
    case H.Backing{Some{+o}, +v, +a, +n}:
      region.from(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, qs, r, v, o, a, n, cs, f, got,
        named.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, qs0, o, a, n, (r, (v, finds.start(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, H.Backing{Some{o}, v, a, n}, f)))))

# LEMMA 1a, the way back: bytes that are read from a range of the table are the ones that it had at each state before, back to its collect
def region.stays(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, +b: H.Backing, +cs: T.Bytes(), +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b),
  got: {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), b) == Some{cs} : Reads()}) -> {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b) == Some{cs} : Reads()}:
  region.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, e0, clean, fine, qs0, qs, r, b, cs, f,
    (%Equal.sym(H.Host<E, X>, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), Co.after.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs, qs0)) :
      {F.Host.at(~E, ~X, ~read, ~local, _, b) == Some{cs} : Reads()}; got))

# LEMMA 1a, first half: a range that is in the table can be read, unless its owner was stopped. An ended slot was not stopped
def owned.reads(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -z: Bool, +h: H.Host<E, X>, +o: Nat, +v: Nat, +a: Nat, +n: Nat, ns: {z == False{} : Bool}, f: HF(~X, ~read, E, z, h, o, a, n)) ->
  S.Ex(T.Bytes(), bs => {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == Some{bs} : Reads()}):
  match f:
    case (+bs, (_, Inl{s})):
      (bs, at.sees(~E, ~X, ~read, ~local, h, o, v, a, n, bs, s))
    case (_, (_, Inr{(_, e)})):
      K.ft(S.Ex(T.Bytes(), bs => {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == Some{bs} : Reads()}), Equal.trans(Bool, True{}, z, False{}, Equal.sym(Bool, z, True{}, e), ns))

def range.reads(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), +qs: Co.RQ(), +r: H.Range, +v: Nat, +o: Nat, +a: Nat, +n: Nat,
  e: {H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)))) == Some{H.Backing{Some{o}, v, a, n}} : Maybe<&2, H.Backing>}, ns: {F.stops(qs, o) == False{} : Bool}) ->
  S.Ex(T.Bytes(), bs => {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs), H.Backing{Some{o}, v, a, n}) == Some{bs} : Reads()}):
  owned.reads(~E, ~X, ~read, ~local, F.stops(qs, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs), o, v, a, n, ns, named.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, qs, o, a, n, (r, (v, e))))

def owned.keeps(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -z: Bool, +h: H.Host<E, X>, +o: Nat, +v: Nat, +a: Nat, +n: Nat, +bs: T.Bytes(), ns: {z == False{} : Bool}, st: HS(~X, ~read, E, z, h, o, a, n, bs)) ->
  {F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == Some{bs} : Reads()}:
  match st:
    case (_, Inl{s}):
      at.sees(~E, ~X, ~read, ~local, h, o, v, a, n, bs, s)
    case (_, Inr{(_, e)}):
      K.ft({F.Host.at(~E, ~X, ~read, ~local, h, H.Backing{Some{o}, v, a, n}) == Some{bs} : Reads()}, Equal.trans(Bool, True{}, z, False{}, Equal.sym(Bool, z, True{}, e), ns))

def region.on(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, +v: Nat, +o: Nat, +a: Nat, +n: Nat, +cs: T.Bytes(), +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, H.Backing{Some{o}, v, a, n}),
  got: {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}, ns: {F.stops(qs, o) == False{} : Bool}, z: HF(~X, ~read, E, F.stops(qs0, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, a, n)) ->
  {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}:
  match z:
    case (+bs, (+op, Inl{+s})):
      Equal.trans(Reads(), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), H.Backing{Some{o}, v, a, n}), Some{bs}, Some{cs},
        owned.keeps(~E, ~X, ~read, ~local, F.stops(qs, o), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), o, v, a, n, bs, ns, region.run(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, qs, r, v, o, a, n, bs, f, (op, Inl{s}))),
        Equal.trans(Reads(), Some{bs}, F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, v, a, n}), Some{cs},
          Equal.sym(Reads(), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Backing{Some{o}, v, a, n}), Some{bs}, at.sees(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, v, a, n, bs, s)), got))
    case (_, (_, Inr{(+g, _)})):
      gone.read(~E, ~X, ~read, ~local, {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), H.Backing{Some{o}, v, a, n}) == Some{cs} : Reads()}, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), o, v, a, n, cs, g, got)

def region.owner(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, b: H.Backing, +cs: T.Bytes(), +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b),
  got: {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b) == Some{cs} : Reads()}, ns: {F.owner_stops(qs, F.Backing.owner(b)) == False{} : Bool}) ->
  {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0)), b) == Some{cs} : Reads()}:
  match b:
    case H.Backing{None{}, +v, +a, +n}:
      +h1 = S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, qs0))
      +h0 = S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)
      K.trans4(Reads(), F.Host.at(~E, ~X, ~read, ~local, h1, H.Backing{None{}, v, a, n}), local(S.Host.env(E, X, h1))(a)(n), local(S.Host.env(E, X, h0))(a)(n), F.Host.at(~E, ~X, ~read, ~local, h0, H.Backing{None{}, v, a, n}), Some{cs},
        at.local(~E, ~X, ~read, ~local, h1, v, a, n), region.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, e0, fine, qs0, qs, r, v, a, n, f),
        Equal.sym(Reads(), F.Host.at(~E, ~X, ~read, ~local, h0, H.Backing{None{}, v, a, n}), local(S.Host.env(E, X, h0))(a)(n), at.local(~E, ~X, ~read, ~local, h0, v, a, n)), got)
    case H.Backing{Some{+o}, +v, +a, +n}:
      region.on(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, fine, qs0, qs, r, v, o, a, n, cs, f, got, ns,
        named.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, e0, clean, fine, qs0, o, a, n, (r, (v, finds.start(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, H.Backing{Some{o}, v, a, n}, f)))))

# LEMMA 1a, second half: while a range stays in the table at the same place and its owner is not stopped, it can be read and has the same bytes. A private range needs no more than its place
def region.keeps(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, +b: H.Backing, +cs: T.Bytes(), +f: F.Finds(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b),
  got: {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b) == Some{cs} : Reads()}, ns: {F.owner_stops(qs, F.Backing.owner(b)) == False{} : Bool}) ->
  {F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), b) == Some{cs} : Reads()}:
  %Co.after.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs, qs0) : {F.Host.at(~E, ~X, ~read, ~local, _, b) == Some{cs} : Reads()}
  region.owner(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, e0, clean, fine, qs0, qs, r, b, cs, f, got, ns)

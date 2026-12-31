# What the host needs from the storage of a session: Table.keeps, Table.back, Private.stays and Table.clean
# =========================================================================================================

import Base
import ../control.bend as C
import ../storage.bend as M
import ../Model/host.bend as H
import ../Model/bind.bend as B
import ../Model/proofs/host.bend as S
import ../Model/proofs/facts.bend as Fa
import ./grows.bend as G
import ./fine.bend as F
import ./drops.bend as D
import ./back.bend as Bk
import ./reads.bend as Rd
import ../../shared/target.bend as T
import ../../shared/outcome.bend as O
import ../../shared/reach.bend as R
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/kit.bend as K

def Moved(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -e: G.Env(X), -g: G.Env(X)) -> Data:
  S.Moved<G.Env(X), X, s => c => M.change(~X, ~T.Bytes(), s, c), s => k => ps => pulse => B.publish(~X, ~read, s, k, ps, pulse), s => q => B.ask(~X, s, q), s => q => B.external(~X, ~restore, s, q), e, g>

def grown.to(-X: Data, -ok: G.Put -> Data, -c: G.Core<X>, -r: H.Response<G.Env(X)>, -g: G.Env(X), -a: H.Answer, by: {r == H.Response{g, a} : H.Response<G.Env(X)>}, h: G.Grown(X, ok, c, G.After(X, r))) -> G.Grown(X, ok, c, G.Env.core(X, g)):
  %by : G.Grown(X, ok, c, G.After(X, _))
  h

# the same for a publication, whose rule speaks of its answer
def published.to(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -k: Nat, -p: H.Pulse<X>, -c: G.Core<X>, -r: H.Response<G.Env(X)>, -g: G.Env(X), -a: H.Answer, by: {r == H.Response{g, a} : H.Response<G.Env(X)>},
  h: G.Grown(X, G.Shown(X, read, k, p, G.Lost(X, r)), c, G.After(X, r))) -> G.Grown(X, G.Shown(X, read, k, p, S.Answer.is_lost(a)), c, G.Env.core(X, g)):
  %by : G.Grown(X, G.Shown(X, read, k, p, G.Lost(X, _)), c, G.After(X, _))
  h

def grown.fine(-X: Data, -sized: X -> Data, -ok: G.Put -> Data, +c: G.Core<X>, -g: G.Core<X>, h: F.Core.fine(X, sized, c), r: G.Grown(X, ok, c, g)) -> F.Core.fine(X, sized, g):
  match r:
    case Tuple{ps, hs}:
      F.grows.fine(ps, X, sized, ok, c, g, hs, h)

def changed.fine(~X: Data, -sized: X -> Data, r: Maybe<&2, C.Changed>, p: M.Plan<X, T.Bytes()>, l: C.Net, t: C.Table, m: Tr.Tree<Maybe<&2, T.Bytes()>>, rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>, -g: G.Env(X),
  by: {Maybe.map(&2, C.Changed, G.Env(X), x => M.changed(~X, ~T.Bytes(), M.Env{p, l, M.Mail{t, m}, rs, seen}, x), r) == Some{g} : Maybe<&2, G.Env(X)>}, hr: D.Changed.fine(r), h: F.Fine(X, sized, M.Env{p, l, M.Mail{t, m}, rs, seen})) ->
  F.Fine(X, sized, g):
  match r p hr h:
    case None{} _ _ _:
      K.none.some(G.Env(X), F.Fine(X, sized, g), g, by)
    case Some{C.Changed{t2, ls}} M.Plan{r1, r2, r3, r4, r5} Tuple{ht, _} Tuple{roles, _}:
      %K.some.inj(G.Env(X), M.Env{M.Plan{r1, r2, r3, r4, r5}, l, M.Mail{t2, C.Tree.release(~T.Bytes(), ls, m)}, rs, seen}, g, by) : F.Fine(X, sized, _)
      Tuple{roles, ht}

def table.of(-X: Data, -sized: X -> Data, p: M.Plan<X, T.Bytes()>, -t: C.Table, -m: Tr.Tree<Maybe<&2, T.Bytes()>>, h: F.Core.fine(X, sized, G.Core{p, M.Mail{t, m}})) -> F.Table.fine(t):
  match p h:
    case M.Plan{_, _, _, _, _} Tuple{_, ht}:
      ht

def change.keeps(~X: Data, -sized: X -> Data, e: G.Env(X), +c: H.Change, -g: G.Env(X), by: {M.change(~X, ~T.Bytes(), e, c) == Some{g} : Maybe<&2, G.Env(X)>}, +h: F.Fine(X, sized, e)) -> F.Fine(X, sized, g):
  match e:
    case M.Env{+p, l, M.Mail{+t, +m}, rs, seen}:
      changed.fine(~X, sized, C.Table.change(t, c), p, l, t, m, rs, seen, g, by, D.change.fine(t, c, table.of(X, sized, p, t, m, h)), h)

# LAW: each request keeps Fine. This is Table.keeps
def keeps(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -sized: X -> Data,
  +e: G.Env(X), +g: G.Env(X), m: Moved(~X, ~read, ~restore, e, g), h: F.Fine(X, sized, e)) -> F.Fine(X, sized, g):
  match m:
    case S.Moved.change{+c, by}:
      change.keeps(~X, sized, e, c, g, by, h)
    case S.Moved.ask{+bs, a, by}:
      grown.fine(X, sized, G.Lone, G.Env.core(X, e), G.Env.core(X, g), h, grown.to(X, G.Lone, G.Env.core(X, e), B.ask(~X, e, bs), g, a, by, G.ask(~X, e, bs)))
    case S.Moved.other{+q, a, by}:
      grown.fine(X, sized, G.Lone, G.Env.core(X, e), G.Env.core(X, g), h, grown.to(X, G.Lone, G.Env.core(X, e), B.external(~X, ~restore, e, q), g, a, by, G.external(~X, ~restore, e, q)))
    case S.Moved.publish{+k, +ps, +p, +a, by}:
      grown.fine(X, sized, G.Shown(X, read, k, p, S.Answer.is_lost(a)), G.Env.core(X, e), G.Env.core(X, g), h, published.to(X, read, k, p, G.Env.core(X, e), B.publish(~X, ~read, e, k, ps, p), g, a, by, G.publish(~X, ~read, e, k, ps, p)))

# Which ranges are new
# --------------------

def Core.live(-X: Data, c: G.Core<X>) -> H.Regions():
  match c:
    case G.Core{_, M.Mail{t, _}}:
      C.Table.live(t)

def Issued.live(i: C.Issued) -> H.Regions():
  match i:
    case C.Issued{t, _}:
      C.Table.live(t)

# the range is a part of what the record p puts
def Part(p: G.Put, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  match p:
    case G.Put{None{}, _, _, _}:
      {None{} == o : Maybe<&2, Nat>}
    case G.Put{Some{j}, +a0, +n0, _}:
      K.P2({Some{j} == o : Maybe<&2, Nat>}, S.Ex(Nat, off => K.P2({Nat.add(a0, off) == a : Nat}, {Nat.is_le(Nat.add(off, n), n0) == True{} : Bool})))

def Piece(-w: Maybe<&2, Nat>, -base: Nat, -size: Nat, -o: Maybe<&2, Nat>, -a: Nat, -n: Nat) -> Data:
  K.P2({w == o : Maybe<&2, Nat>}, S.Ex(Nat, off => K.P2({Nat.add(base, off) == a : Nat}, {Nat.is_le(Nat.add(off, n), size) == True{} : Bool})))

def piece.of(-w: Maybe<&2, Nat>, -g: Nat, -base: Nat, -size: Nat, -o: Maybe<&2, Nat>, -a: Nat, -n: Nat, +x: Nat, -l: Nat, +g2: Nat, +stamp: Nat,
  h: K.P2({Bool.and(Nat.is_eq(g2, stamp), Nat.is_le(Nat.add(x, l), size)) == True{} : Bool}, D.Same(Some{H.Backing{w, g, Nat.add(base, x), l}}, o, a, n))) -> Piece(w, base, size, o, a, n):
  match h:
    case Tuple{c, Tuple{eo, Tuple{ea, en}}}:
      Tuple{eo, Tuple{x, Tuple{ea, (%en : {Nat.is_le(Nat.add(x, _), size) == True{} : Bool}; K.and.r(Nat.is_eq(g2, stamp), Nat.is_le(Nat.add(x, l), size), c))}}}

def piece(+w: Maybe<&2, Nat>, +stamp: Nat, +base: Nat, +size: Nat, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: Bk.Slice(Some{H.Backing{w, stamp, base, size}}, o, a, n)) -> Piece(w, base, size, o, a, n):
  match h:
    case Tuple{H.Range{+j, +g, +x, +l}, Tuple{+v, eq}}:
      piece.of(w, g, base, size, o, a, n, x, l, g, stamp,
        D.cut.if(Nat.is_eq(g, stamp) && Nat.is_le(Nat.add(x, l), size), w, g, Nat.add(base, x), l, o, a, n,
          (%Equal.sym(Maybe<&2, H.Backing>, H.Range.cut(H.Range{j, g, x, l}, Some{H.Backing{w, stamp, base, size}}), Some{H.Backing{o, v, a, n}}, eq) : D.Same(_, o, a, n); Tuple{{==}, Tuple{{==}, {==}}})))

def New(-t: H.Regions(), -p: G.Put, -o: Maybe<&2, Nat>, -a: Nat, -n: Nat) -> Data:
  S.Any(S.Named(t, o, a, n), Part(p, o, a, n))

def new.lone(+t: H.Regions(), +base: Nat, +size: Nat, +stamp: Nat, +a0: Nat, -b: Maybe<&2, T.Bytes()>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: Bk.At(t, Some{H.Backing{None{}, stamp, base, size}}, o, a, n)) ->
  New(t, G.Put{None{}, a0, size, b}, o, a, n):
  match h:
    case Inl{old}:
      Inl{old}
    case Inr{new}:
      Inr{K.p2.fst({None{} == o : Maybe<&2, Nat>}, S.Ex(Nat, off => K.P2({Nat.add(base, off) == a : Nat}, {Nat.is_le(Nat.add(off, n), size) == True{} : Bool})), piece(None{}, stamp, base, size, o, a, n, new))}

def new.own(+t: H.Regions(), +j: Nat, +base: Nat, +size: Nat, +stamp: Nat, -b: Maybe<&2, T.Bytes()>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: Bk.At(t, Some{H.Backing{Some{j}, stamp, base, size}}, o, a, n)) ->
  New(t, G.Put{Some{j}, base, size, b}, o, a, n):
  match h:
    case Inl{old}:
      Inl{old}
    case Inr{new}:
      Inr{piece(Some{j}, stamp, base, size, o, a, n, new)}

def issue.back(t: C.Table, w: Maybe<&2, Nat>, +a0: Nat, +n0: Nat, -b: Maybe<&2, T.Bytes()>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Named(Issued.live(C.Table.issue(t, w, a0, n0)), o, a, n)) -> New(C.Table.live(t), G.Put{w, a0, n0, b}, o, a, n):
  match t w:
    case C.Table{+live, Nil{}, +next, +stamp, +top} None{}:
      new.lone(live, top, n0, stamp, a0, b, o, a, n, Bk.written(live, next, Some{H.Backing{None{}, stamp, top, n0}}, o, a, n, h))
    case C.Table{+live, Con{+k, _}, _, +stamp, +top} None{}:
      new.lone(live, top, n0, stamp, a0, b, o, a, n, Bk.written(live, k, Some{H.Backing{None{}, stamp, top, n0}}, o, a, n, h))
    case C.Table{+live, Nil{}, +next, +stamp, _} Some{+j}:
      new.own(live, j, a0, n0, stamp, b, o, a, n, Bk.written(live, next, Some{H.Backing{Some{j}, stamp, a0, n0}}, o, a, n, h))
    case C.Table{+live, Con{+k, _}, _, +stamp, _} Some{+j}:
      new.own(live, j, a0, n0, stamp, b, o, a, n, Bk.written(live, k, Some{H.Backing{Some{j}, stamp, a0, n0}}, o, a, n, h))

def issued.live(-X: Data, -p: M.Plan<X, T.Bytes()>, i: C.Issued, -a: Nat, -m: Tr.Tree<Maybe<&2, T.Bytes()>>, body: Maybe<&2, T.Bytes()>) -> {Core.live(X, G.Core.issued(X, p, i, a, m, body)) == Issued.live(i) : H.Regions()}:
  match i body:
    case C.Issued{_, _} None{}:
      {==}
    case C.Issued{_, _} Some{_}:
      {==}

def put.back(-X: Data, c: G.Core<X>, p: G.Put, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Named(Core.live(X, G.Core.put(X, c, p)), o, a, n)) -> New(Core.live(X, c), p, o, a, n):
  match c p:
    case G.Core{plan, M.Mail{+t, +m}} G.Put{+w, +a0, +n0, +b}:
      issue.back(t, w, a0, n0, b, o, a, n,
        (%issued.live(X, plan, C.Table.issue(t, w, a0, n0), C.Table.dest(t), m, b) : S.Named(_, o, a, n); h))

def back.either(-old: Data, -mid: Data, -adds: Data, h: S.Any(mid, adds), f: mid -> S.Any(old, adds)) -> S.Any(old, adds):
  match h:
    case Inl{x}:
      f(x)
    case Inr{y}:
      Inr{y}

def back.new(-old: Data, -part: Data, -adds: Data, h: S.Any(old, part), f: part -> adds) -> S.Any(old, adds):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{y}:
      Inr{f(y)}

# Z is what the rule on the records speaks of: nothing for ask and external, the slot and its pulse for publish
def grows.back(~Z: Data, ~ok: Z -> G.Put -> Data, ~adds: Z -> Maybe<&2, Nat> -> Nat -> Nat -> Data,
  ~f: @+z: Z -> @+p: G.Put -> @+o: Maybe<&2, Nat> -> @+a: Nat -> @+n: Nat -> K.P2(Unit, ok(z)(p)) -> Part(p, o, a, n) -> adds(z)(o)(a)(n),
  ps: List<&2, G.Put>, -X: Data, +z: Z, +c: G.Core<X>, -g: G.Core<X>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, hs: G.Grows(X, ps, ok(z), c, g), h: S.Named(Core.live(X, g), o, a, n)) ->
  S.Any(S.Named(Core.live(X, c), o, a, n), adds(z)(o)(a)(n)):
  match ps hs:
    case Nil{} eq:
      Inl{(%Equal.sym(G.Core<X>, c, g, eq) : S.Named(Core.live(X, _), o, a, n); h)}
    case Con{+p, rest} Tuple{hp, more}:
      back.either(S.Named(Core.live(X, c), o, a, n), S.Named(Core.live(X, G.Core.put(X, c, p)), o, a, n), adds(z)(o)(a)(n),
        grows.back(~Z, ~ok, ~adds, ~f, rest, X, z, G.Core.put(X, c, p), g, o, a, n, more, h),
        mid => back.new(S.Named(Core.live(X, c), o, a, n), Part(p, o, a, n), adds(z)(o)(a)(n), put.back(X, c, p, o, a, n, mid), part => f(z)(p)(o)(a)(n)(hp)(part)))

def grown.back(~Z: Data, ~ok: Z -> G.Put -> Data, ~adds: Z -> Maybe<&2, Nat> -> Nat -> Nat -> Data,
  ~f: @+z: Z -> @+p: G.Put -> @+o: Maybe<&2, Nat> -> @+a: Nat -> @+n: Nat -> K.P2(Unit, ok(z)(p)) -> Part(p, o, a, n) -> adds(z)(o)(a)(n),
  -X: Data, +z: Z, +c: G.Core<X>, -g: G.Core<X>, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, hs: G.Grown(X, ok(z), c, g), h: S.Named(Core.live(X, g), o, a, n)) ->
  S.Any(S.Named(Core.live(X, c), o, a, n), adds(z)(o)(a)(n)):
  match hs:
    case Tuple{ps, more}:
      grows.back(~Z, ~ok, ~adds, ~f, ps, X, z, c, g, o, a, n, more, h)

def Lone.adds(z: Unit, o: Maybe<&2, Nat>, a: Nat, n: Nat) -> Data:
  match o:
    case None{}:
      Unit
    case Some{_}:
      Empty

def lone.adds(+z: Unit, +p: G.Put, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: K.P2(Unit, G.Lone(p)), part: Part(p, o, a, n)) -> Lone.adds(z, o, a, n):
  match p h:
    case G.Put{None{}, _, _, _} _:
      %part : Lone.adds(z, _, a, n)
      Unit{}
    case G.Put{Some{_}, _, _, _} Tuple{_, no}:
      Empty.absurd(Lone.adds(z, o, a, n), no)

type Turn<-X: Data> is Data:
  Turn{slot: Nat, pulse: H.Pulse<X>, lost: Bool}

def Turn.ok(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, z: Turn<X>, p: G.Put) -> Data:
  match z:
    case Turn{k, q, l}:
      G.Shown(X, read, k, q, l, p)

def Turn.adds(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, z: Turn<X>, o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  match z o:
    case Turn{_, _, _} None{}:
      Unit
    case Turn{k, q, l} Some{j}:
      K.P2({j == k : Nat}, K.P2({l == False{} : Bool}, Fa.Pulse.shows(X, read, q, a, n)))

def shows.part(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~closed: Rd.Closed(X, read), q: H.Pulse<X>, +a: Nat, +n: Nat, +off: Nat, +size: Nat, h: Fa.Pulse.shows(X, read, q, a, n), fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) ->
  Fa.Pulse.shows(X, read, q, Nat.add(a, off), size):
  match q h:
    case H.Pulse.reply{+x, _} Tuple{+bs, eq}:
      closed(x)(a)(n)(off)(size)(bs)(eq)(fits)
    case H.Pulse.end{_, _} no:
      no

def turn.adds(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~closed: Rd.Closed(X, read), +z: Turn<X>, +p: G.Put, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: K.P2(Unit, Turn.ok(X, read, z, p)), part: Part(p, o, a, n)) -> Turn.adds(X, read, z, o, a, n):
  match z p h part:
    case Turn{_, _, _} G.Put{None{}, _, _, _} _ eo:
      %eo : Turn.adds(X, read, z, _, a, n)
      Unit{}
    case Turn{+k, +q, +l} G.Put{Some{+j}, +a0, +n0, _} Tuple{_, Tuple{ej, Tuple{nl, shows}}} Tuple{eo, Tuple{+off, Tuple{ea, fits}}}:
      %eo : Turn.adds(X, read, Turn{k, q, l}, _, a, n)
      %ea : K.P2({j == k : Nat}, K.P2({l == False{} : Bool}, Fa.Pulse.shows(X, read, q, _, n)))
      Tuple{ej, Tuple{nl, shows.part(~X, ~read, ~closed, q, a0, n0, off, n, shows, fits)}}

def registry.is(~X: Data, e: G.Env(X)) -> {Core.live(X, G.Env.core(X, e)) == M.registry(~X, ~T.Bytes(), e) : H.Regions()}:
  match e:
    case M.Env{_, _, M.Mail{_, _}, _, _}:
      {==}

def named.core(~X: Data, +e: G.Env(X), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n)) -> S.Named(Core.live(X, G.Env.core(X, e)), o, a, n):
  %Equal.sym(H.Regions(), Core.live(X, G.Env.core(X, e)), M.registry(~X, ~T.Bytes(), e), registry.is(~X, e)) : S.Named(_, o, a, n)
  h

def named.env(~X: Data, +e: G.Env(X), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, -adds: Data, h: S.Any(S.Named(Core.live(X, G.Env.core(X, e)), o, a, n), adds)) -> S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), adds):
  %registry.is(~X, e) : S.Any(S.Named(_, o, a, n), adds)
  h

def changed.back(~X: Data, r: Maybe<&2, C.Changed>, p: M.Plan<X, T.Bytes()>, l: C.Net, +t: C.Table, m: Tr.Tree<Maybe<&2, T.Bytes()>>, rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>, -g: G.Env(X),
  by: {Maybe.map(&2, C.Changed, G.Env(X), x => M.changed(~X, ~T.Bytes(), M.Env{p, l, M.Mail{t, m}, rs, seen}, x), r) == Some{g} : Maybe<&2, G.Env(X)>}, hr: Bk.change.back(C.Table.live(t), r), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat,
  h: S.Named(M.registry(~X, ~T.Bytes(), g), o, a, n)) -> S.Named(C.Table.live(t), o, a, n):
  match r:
    case None{}:
      K.none.some(G.Env(X), S.Named(C.Table.live(t), o, a, n), g, by)
    case Some{C.Changed{t2, ls}}:
      hr(o)(a)(n)((%Equal.sym(G.Env(X), M.Env{p, l, M.Mail{t2, C.Tree.release(~T.Bytes(), ls, m)}, rs, seen}, g, K.some.inj(G.Env(X), M.Env{p, l, M.Mail{t2, C.Tree.release(~T.Bytes(), ls, m)}, rs, seen}, g, by)) :
        S.Named(M.registry(~X, ~T.Bytes(), _), o, a, n); h))

def change.named(~X: Data, e: G.Env(X), +c: H.Change, -g: G.Env(X), by: {M.change(~X, ~T.Bytes(), e, c) == Some{g} : Maybe<&2, G.Env(X)>}, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat,
  h: S.Named(M.registry(~X, ~T.Bytes(), g), o, a, n)) -> S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n):
  match e:
    case M.Env{p, l, M.Mail{+t, m}, rs, seen}:
      changed.back(~X, C.Table.change(t, c), p, l, t, m, rs, seen, g, by, Bk.change.table(t, c), o, a, n, h)

# LAW: each range after a request was there before, or is one that the request may add. This is Table.back
def Adds(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -e: G.Env(X), -g: G.Env(X), m: Moved(~X, ~read, ~restore, e, g), o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  Fa.Moved.adds(G.Env(X), X, s => M.registry(~X, ~T.Bytes(), s), s => c => M.change(~X, ~T.Bytes(), s, c), s => i => j => M.route(~X, ~T.Bytes(), s, i, j), read, s => i => j => B.local(~X, s, i, j),
    s => k => M.start(~X, ~T.Bytes(), s, k), drive, s => k => ps => pulse => B.publish(~X, ~read, s, k, ps, pulse), s => q => B.ask(~X, s, q), s => q => B.external(~X, ~restore, s, q), e, g, m, o, a, n)

def adds.ask(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -e: G.Env(X), -g: G.Env(X), -bs: T.Bytes(), -b: H.Answer, -by: {B.ask(~X, e, bs) == H.Response{g, b} : H.Response<G.Env(X)>},
  o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), Lone.adds(Unit{}, o, a, n))) ->
  S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), Adds(~X, ~read, ~drive, ~restore, e, g, S.Moved.ask{bs, b, by}, o, a, n)):
  match o:
    case None{}:
      h
    case Some{_}:
      h

def adds.other(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -e: G.Env(X), -g: G.Env(X), -q: H.Request, -b: H.Answer, -by: {B.external(~X, ~restore, e, q) == H.Response{g, b} : H.Response<G.Env(X)>},
  o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), Lone.adds(Unit{}, o, a, n))) ->
  S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), Adds(~X, ~read, ~drive, ~restore, e, g, S.Moved.other{q, b, by}, o, a, n)):
  match o:
    case None{}:
      h
    case Some{_}:
      h

def adds.publish(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -e: G.Env(X), -g: G.Env(X), -k: Nat, -ps: H.Ports(), -p: H.Pulse<X>, -b: H.Answer, -by: {B.publish(~X, ~read, e, k, ps, p) == H.Response{g, b} : H.Response<G.Env(X)>},
  o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), Turn.adds(X, read, Turn{k, p, S.Answer.is_lost(b)}, o, a, n))) ->
  S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), Adds(~X, ~read, ~drive, ~restore, e, g, S.Moved.publish{k, ps, p, b, by}, o, a, n)):
  match o:
    case None{}:
      h
    case Some{_}:
      h

def back(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~closed: Rd.Closed(X, read), ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, +e: G.Env(X), +g: G.Env(X), m: Moved(~X, ~read, ~restore, e, g), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat,
  h: S.Named(M.registry(~X, ~T.Bytes(), g), o, a, n)) -> S.Any(S.Named(M.registry(~X, ~T.Bytes(), e), o, a, n), Adds(~X, ~read, ~drive, ~restore, e, g, m, o, a, n)):
  match m:
    case S.Moved.change{+c, by}:
      Inl{change.named(~X, e, c, g, by, o, a, n, h)}
    case S.Moved.ask{+bs, +b, +by}:
      adds.ask(~X, ~read, ~drive, ~restore, e, g, bs, b, by, o, a, n, named.env(~X, e, o, a, n, Lone.adds(Unit{}, o, a, n),
        grown.back(~Unit, ~(z => p => G.Lone(p)), ~(z => o => a => n => Lone.adds(z, o, a, n)), ~lone.adds, X, Unit{}, G.Env.core(X, e), G.Env.core(X, g), o, a, n,
          grown.to(X, G.Lone, G.Env.core(X, e), B.ask(~X, e, bs), g, b, by, G.ask(~X, e, bs)), named.core(~X, g, o, a, n, h))))
    case S.Moved.other{+q, +b, +by}:
      adds.other(~X, ~read, ~drive, ~restore, e, g, q, b, by, o, a, n, named.env(~X, e, o, a, n, Lone.adds(Unit{}, o, a, n),
        grown.back(~Unit, ~(z => p => G.Lone(p)), ~(z => o => a => n => Lone.adds(z, o, a, n)), ~lone.adds, X, Unit{}, G.Env.core(X, e), G.Env.core(X, g), o, a, n,
          grown.to(X, G.Lone, G.Env.core(X, e), B.external(~X, ~restore, e, q), g, b, by, G.external(~X, ~restore, e, q)), named.core(~X, g, o, a, n, h))))
    case S.Moved.publish{+k, +ps, +p, +b, +by}:
      adds.publish(~X, ~read, ~drive, ~restore, e, g, k, ps, p, b, by, o, a, n, named.env(~X, e, o, a, n, Turn.adds(X, read, Turn{k, p, S.Answer.is_lost(b)}, o, a, n),
        grown.back(~Turn<X>, ~(z => p => Turn.ok(X, read, z, p)), ~(z => o => a => n => Turn.adds(X, read, z, o, a, n)), ~turn.adds(~X, ~read, ~closed), X, Turn{k, p, S.Answer.is_lost(b)}, G.Env.core(X, e), G.Env.core(X, g), o, a, n,
          published.to(X, read, k, p, G.Env.core(X, e), B.publish(~X, ~read, e, k, ps, p), g, b, by, G.publish(~X, ~read, e, k, ps, p)), named.core(~X, g, o, a, n, h))))

# Private bytes
# -------------

def Core.top(-X: Data, c: G.Core<X>) -> Nat:
  match c:
    case G.Core{_, M.Mail{t, _}}:
      C.Table.dest(t)

def Core.bytes(-X: Data, c: G.Core<X>, a: Nat) -> Maybe<&2, T.Bytes()>:
  match c:
    case G.Core{_, M.Mail{_, m}}:
      D.Bytes(m, a)

def Under(-X: Data, -c: G.Core<X>, -a: Nat) -> Data:
  {Nat.is_lt(a, Core.top(X, c)) == True{} : Bool}

# the same bytes at a, which is below the top still
def Stays(-X: Data, -c: G.Core<X>, -g: G.Core<X>, -a: Nat) -> Data:
  K.P2({Core.bytes(X, g, a) == Core.bytes(X, c, a) : Maybe<&2, T.Bytes()>}, Under(X, g, a))

def Rises(i: C.Issued, -a: Nat) -> Data:
  match i:
    case C.Issued{t, _}:
      {Nat.is_lt(a, C.Table.dest(t)) == True{} : Bool}

def rises(t: C.Table, o: Maybe<&2, Nat>, +x: Nat, +n: Nat, +a: Nat, h: {Nat.is_lt(a, C.Table.dest(t)) == True{} : Bool}) -> Rises(C.Table.issue(t, o, x, n), a):
  match t o:
    case C.Table{_, Nil{}, _, _, +top} None{}:
      K.lt.le.lt(a, top, 1n+Nat.add(top, n), h, K.le.succ(top, Nat.add(top, n), K.le.add(top, n)))
    case C.Table{_, Con{_, _}, _, _, +top} None{}:
      K.lt.le.lt(a, top, 1n+Nat.add(top, n), h, K.le.succ(top, Nat.add(top, n), K.le.add(top, n)))
    case C.Table{_, Nil{}, _, _, _} Some{_}:
      h
    case C.Table{_, Con{_, _}, _, _, _} Some{_}:
      h

def issued.stays(-X: Data, -p: M.Plan<X, T.Bytes()>, i: C.Issued, +t: C.Table, +m: Tr.Tree<Maybe<&2, T.Bytes()>>, body: Maybe<&2, T.Bytes()>, +a: Nat, +h: {Nat.is_lt(a, C.Table.dest(t)) == True{} : Bool}, r: Rises(i, a)) ->
  Stays(X, G.Core{p, M.Mail{t, m}}, G.Core.issued(X, p, i, C.Table.dest(t), m, body), a):
  match i body:
    case C.Issued{_, _} None{}:
      Tuple{{==}, r}
    case C.Issued{_, _} Some{+bs}:
      Tuple{Tp.get.other(~T.Bytes(), m, C.Table.dest(t), a, bs, (%D.eq.flip(a, C.Table.dest(t)) : {_ == False{} : Bool}; K.lt.ne(a, C.Table.dest(t), h))), r}

def put.stays(-X: Data, c: G.Core<X>, p: G.Put, +a: Nat, +h: Under(X, c, a)) -> Stays(X, c, G.Core.put(X, c, p), a):
  match c p:
    case G.Core{plan, M.Mail{+t, +m}} G.Put{+o, +x, +n, body}:
      issued.stays(X, plan, C.Table.issue(t, o, x, n), t, m, body, a, h, rises(t, o, x, n, a, h))

def stays.then(-X: Data, -c: G.Core<X>, -k: G.Core<X>, -g: G.Core<X>, -a: Nat, h: Stays(X, c, k, a), f: Under(X, k, a) -> {Core.bytes(X, g, a) == Core.bytes(X, k, a) : Maybe<&2, T.Bytes()>}) ->
  {Core.bytes(X, g, a) == Core.bytes(X, c, a) : Maybe<&2, T.Bytes()>}:
  match h:
    case Tuple{e, u}:
      Equal.trans(Maybe<&2, T.Bytes()>, Core.bytes(X, g, a), Core.bytes(X, k, a), Core.bytes(X, c, a), f(u), e)

def grows.stays(ps: List<&2, G.Put>, -X: Data, -ok: G.Put -> Data, +c: G.Core<X>, -g: G.Core<X>, +a: Nat, hs: G.Grows(X, ps, ok, c, g), +h: Under(X, c, a)) -> {Core.bytes(X, g, a) == Core.bytes(X, c, a) : Maybe<&2, T.Bytes()>}:
  match ps hs:
    case Nil{} eq:
      Equal.cong(G.Core<X>, Maybe<&2, T.Bytes()>, z => Core.bytes(X, z, a), g, c, Equal.sym(G.Core<X>, c, g, eq))
    case Con{+p, rest} Tuple{_, more}:
      stays.then(X, c, G.Core.put(X, c, p), g, a, put.stays(X, c, p, a, h), u => grows.stays(rest, X, ok, G.Core.put(X, c, p), g, a, more, u))

def grown.stays(-X: Data, -ok: G.Put -> Data, +c: G.Core<X>, -g: G.Core<X>, +a: Nat, hs: G.Grown(X, ok, c, g), +h: Under(X, c, a)) -> {Core.bytes(X, g, a) == Core.bytes(X, c, a) : Maybe<&2, T.Bytes()>}:
  match hs:
    case Tuple{ps, more}:
      grows.stays(ps, X, ok, c, g, a, more, h)

# a private range is below the top
def hit.under(+live: H.Regions(), +top: Nat, +a: Nat, +n: Nat, ht: Ta.All(H.Backing, live, F.Good(F.World{live, top})), h: D.Hit<live, None{}, a, n>) -> {Nat.is_lt(a, top) == True{} : Bool}:
  match h:
    case D.Hit{+j, +g, +y, +m, +x, at, adds, fits}:
      +mine = {(%at : Ta.Holds(H.Backing, _, F.Good(F.World{live, top}, j)); Ta.get.all(~H.Backing, live, F.Good(F.World{live, top}), j, ht)) : Ta.Holds(H.Backing, Some{H.Backing{None{}, g, y, m}}, F.Good(F.World{live, top}, j))}
      +low = K.p2.fst({Nat.is_lt(Nat.add(y, m), top) == True{} : Bool}, Ta.All(H.Backing, live, F.Clear(F.Slot{j, y, m})), K.p2.fst(F.Good(F.World{live, top}, j, H.Backing{None{}, g, y, m}), Unit, mine))
      %adds : {Nat.is_lt(_, top) == True{} : Bool}
      K.le.lt.lt(Nat.add(y, x), Nat.add(y, m), top, K.le.mono(y, x, m, K.le.trans(x, Nat.add(x, n), m, K.le.add(x, n), fits)), low)

def table.under(t: C.Table, +a: Nat, +n: Nat, ht: F.Table.fine(t), h: S.Named(C.Table.live(t), None{}, a, n)) -> {Nat.is_lt(a, C.Table.dest(t)) == True{} : Bool}:
  match t:
    case C.Table{+live, _, _, _, +top}:
      hit.under(live, top, a, n, ht, D.hit(live, None{}, a, n, h))

def env.under(~X: Data, -sized: X -> Data, e: G.Env(X), +a: Nat, +n: Nat, hf: F.Fine(X, sized, e), h: S.Named(M.registry(~X, ~T.Bytes(), e), None{}, a, n)) -> Under(X, G.Env.core(X, e), a):
  match e:
    case M.Env{+p, _, M.Mail{+t, m}, _, _}:
      table.under(t, a, n, table.of(X, sized, p, t, m, hf), h)

def hit.misses(+live: H.Regions(), +ls: List<&2, Nat>, +a: Nat, +n: Nat, h: D.Hit<live, None{}, a, n>, hs: D.Frees(ls, live)) -> D.Misses(ls, a):
  match h:
    case D.Hit{+j, +g, +y, +m, +x, at, adds, fits}:
      %adds : D.Misses(ls, _)
      D.misses(ls, live, j, g, y, m, x, at, K.le.trans(x, Nat.add(x, n), m, K.le.add(x, n), fits), hs)

def changed.stays(~X: Data, r: Maybe<&2, C.Changed>, +p: M.Plan<X, T.Bytes()>, +l: C.Net, +t: C.Table, +m: Tr.Tree<Maybe<&2, T.Bytes()>>, +rs: List<&2, T.Bytes()>, +seen: List<&2, T.Bytes()>, -g: G.Env(X),
  by: {Maybe.map(&2, C.Changed, G.Env(X), x => M.changed(~X, ~T.Bytes(), M.Env{p, l, M.Mail{t, m}, rs, seen}, x), r) == Some{g} : Maybe<&2, G.Env(X)>}, hr: D.Changed.fine(r), +a: Nat, +n: Nat,
  h: S.Named(M.registry(~X, ~T.Bytes(), g), None{}, a, n)) -> {Core.bytes(X, G.Env.core(X, g), a) == D.Bytes(m, a) : Maybe<&2, T.Bytes()>}:
  match r hr:
    case None{} _:
      K.none.some(G.Env(X), {Core.bytes(X, G.Env.core(X, g), a) == D.Bytes(m, a) : Maybe<&2, T.Bytes()>}, g, by)
    case Some{C.Changed{+t2, +ls}} Tuple{_, frees}:
      +eq = K.some.inj(G.Env(X), M.Env{p, l, M.Mail{t2, C.Tree.release(~T.Bytes(), ls, m)}, rs, seen}, g, by)
      %eq : {Core.bytes(X, G.Env.core(X, _), a) == D.Bytes(m, a) : Maybe<&2, T.Bytes()>}
      D.release.is(ls, m, a, hit.misses(C.Table.live(t2), ls, a, n, D.hit(C.Table.live(t2), None{}, a, n,
        (%Equal.sym(G.Env(X), M.Env{p, l, M.Mail{t2, C.Tree.release(~T.Bytes(), ls, m)}, rs, seen}, g, eq) : S.Named(M.registry(~X, ~T.Bytes(), _), None{}, a, n); h)), frees))

def change.stays(~X: Data, -sized: X -> Data, e: G.Env(X), +c: H.Change, -g: G.Env(X), by: {M.change(~X, ~T.Bytes(), e, c) == Some{g} : Maybe<&2, G.Env(X)>}, hf: F.Fine(X, sized, e), +a: Nat, +n: Nat,
  h: S.Named(M.registry(~X, ~T.Bytes(), g), None{}, a, n)) -> {Core.bytes(X, G.Env.core(X, g), a) == Core.bytes(X, G.Env.core(X, e), a) : Maybe<&2, T.Bytes()>}:
  match e:
    case M.Env{+p, l, M.Mail{+t, +m}, rs, seen}:
      changed.stays(~X, C.Table.change(t, c), p, l, t, m, rs, seen, g, by, D.change.fine(t, c, table.of(X, sized, p, t, m, hf)), a, n, h)

def Cut(m: Maybe<&2, T.Bytes()>, +n: Nat) -> Maybe<&2, T.Bytes()>:
  Maybe.bind(&2, T.Bytes(), T.Bytes(), m, +xs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(n, List.length(&2, Word(8n), xs)), Some{List.take(&2, Word(8n), xs, n)}, None{}))

def local.is(~X: Data, e: G.Env(X), +a: Nat, +n: Nat) -> {B.local(~X, e, a, n) == Cut(Core.bytes(X, G.Env.core(X, e), a), n) : Maybe<&2, T.Bytes()>}:
  match e:
    case M.Env{_, _, M.Mail{_, _}, _, _}:
      {==}

def local.same(~X: Data, +e: G.Env(X), +g: G.Env(X), +a: Nat, +n: Nat, h: {Core.bytes(X, G.Env.core(X, g), a) == Core.bytes(X, G.Env.core(X, e), a) : Maybe<&2, T.Bytes()>}) -> {B.local(~X, g, a, n) == B.local(~X, e, a, n) : Maybe<&2, T.Bytes()>}:
  K.trans3(Maybe<&2, T.Bytes()>, B.local(~X, g, a, n), Cut(Core.bytes(X, G.Env.core(X, g), a), n), Cut(Core.bytes(X, G.Env.core(X, e), a), n), B.local(~X, e, a, n), local.is(~X, g, a, n),
    Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, T.Bytes()>, z => Cut(z, n), Core.bytes(X, G.Env.core(X, g), a), Core.bytes(X, G.Env.core(X, e), a), h),
    Equal.sym(Maybe<&2, T.Bytes()>, B.local(~X, e, a, n), Cut(Core.bytes(X, G.Env.core(X, e), a), n), local.is(~X, e, a, n)))

# LAW: private bytes with a range before and after a request are the same. This is Private.stays
def stays(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -sized: X -> Data,
  +e: G.Env(X), +g: G.Env(X), m: Moved(~X, ~read, ~restore, e, g), +hf: F.Fine(X, sized, e), +a: Nat, +n: Nat, h0: S.Named(M.registry(~X, ~T.Bytes(), e), None{}, a, n), h1: S.Named(M.registry(~X, ~T.Bytes(), g), None{}, a, n)) ->
  {B.local(~X, g, a, n) == B.local(~X, e, a, n) : Maybe<&2, T.Bytes()>}:
  match m:
    case S.Moved.change{+c, by}:
      local.same(~X, e, g, a, n, change.stays(~X, sized, e, c, g, by, hf, a, n, h1))
    case S.Moved.ask{+bs, b, by}:
      local.same(~X, e, g, a, n, grown.stays(X, G.Lone, G.Env.core(X, e), G.Env.core(X, g), a, grown.to(X, G.Lone, G.Env.core(X, e), B.ask(~X, e, bs), g, b, by, G.ask(~X, e, bs)), env.under(~X, sized, e, a, n, hf, h0)))
    case S.Moved.other{+q, b, by}:
      local.same(~X, e, g, a, n, grown.stays(X, G.Lone, G.Env.core(X, e), G.Env.core(X, g), a, grown.to(X, G.Lone, G.Env.core(X, e), B.external(~X, ~restore, e, q), g, b, by, G.external(~X, ~restore, e, q)), env.under(~X, sized, e, a, n, hf, h0)))
    case S.Moved.publish{+k, +ps, +p, +b, by}:
      local.same(~X, e, g, a, n, grown.stays(X, G.Shown(X, read, k, p, S.Answer.is_lost(b)), G.Env.core(X, e), G.Env.core(X, g), a,
        published.to(X, read, k, p, G.Env.core(X, e), B.publish(~X, ~read, e, k, ps, p), g, b, by, G.publish(~X, ~read, e, k, ps, p)), env.under(~X, sized, e, a, n, hf, h0)))

# The first table
# ---------------

def clean.at(+o: Nat, +a: Nat, +n: Nat, h: S.Named(Tr.Tree.none{}, Some{o}, a, n)) -> Empty:
  match h:
    case Tuple{H.Range{_, _, _, _}, Tuple{v, eq}}:
      K.none.some(H.Backing, Empty, H.Backing{Some{o}, v, a, n}, eq)

# LAW: the first table of a pair has no range of a machine
def pair.clean(~X: Data, a: X, b: Maybe<&2, X>, l: R.Links, fate: List<&2, Bool>, ordinary: X, i: T.Bytes(), rs: List<&2, T.Bytes()>) ->
  Fa.Table.clean(M.registry(~X, ~T.Bytes(), M.pair(~X, ~T.Bytes(), a, b, l, fate, ordinary, i, rs))):
  +o => +x => +n => h => clean.at(o, x, n, h)

# LAW: nor has that of a pair with a third machine
def nested.clean(~X: Data, a: X, b: Maybe<&2, X>, c: Maybe<&2, X>, l: R.Links, m: R.Links, fate: List<&2, Bool>, ordinary: X, i: T.Bytes(), rs: List<&2, T.Bytes()>) ->
  Fa.Table.clean(M.registry(~X, ~T.Bytes(), M.nested(~X, ~T.Bytes(), a, b, c, l, m, fate, ordinary, i, rs))):
  +o => +x => +n => h => clean.at(o, x, n, h)

# The forms of the host
# ---------------------

def table.keeps(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -sized: X -> Data) ->
  Fa.Table.keeps(G.Env(X), X, s => M.registry(~X, ~T.Bytes(), s), s => c => M.change(~X, ~T.Bytes(), s, c), s => i => j => M.route(~X, ~T.Bytes(), s, i, j), read, s => i => j => B.local(~X, s, i, j),
    s => k => M.start(~X, ~T.Bytes(), s, k), drive, s => k => ps => pulse => B.publish(~X, ~read, s, k, ps, pulse), s => q => B.ask(~X, s, q), s => q => B.external(~X, ~restore, s, q), s => F.Fine(X, sized, s)):
  +e => +g => +m => h => keeps(~X, ~read, ~restore, sized, e, g, m, h)

def table.back(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~closed: Rd.Closed(X, read), ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -sized: X -> Data) ->
  Fa.Table.back(G.Env(X), X, s => M.registry(~X, ~T.Bytes(), s), s => c => M.change(~X, ~T.Bytes(), s, c), s => i => j => M.route(~X, ~T.Bytes(), s, i, j), read, s => i => j => B.local(~X, s, i, j),
    s => k => M.start(~X, ~T.Bytes(), s, k), drive, s => k => ps => pulse => B.publish(~X, ~read, s, k, ps, pulse), s => q => B.ask(~X, s, q), s => q => B.external(~X, ~restore, s, q), s => F.Fine(X, sized, s)):
  +e => +g => +m => h => +o => +a => +n => named => back(~X, ~read, ~closed, ~drive, ~restore, e, g, m, o, a, n, named)

def private.stays(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: G.Env(X) -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -sized: X -> Data) ->
  Fa.Private.stays(G.Env(X), X, s => M.registry(~X, ~T.Bytes(), s), s => c => M.change(~X, ~T.Bytes(), s, c), s => i => j => M.route(~X, ~T.Bytes(), s, i, j), read, s => i => j => B.local(~X, s, i, j),
    s => k => M.start(~X, ~T.Bytes(), s, k), drive, s => k => ps => pulse => B.publish(~X, ~read, s, k, ps, pulse), s => q => B.ask(~X, s, q), s => q => B.external(~X, ~restore, s, q), s => F.Fine(X, sized, s)):
  +e => +g => +m => h => +a => +n => h0 => h1 => stays(~X, ~read, ~restore, sized, e, g, m, h, a, n, h0, h1)

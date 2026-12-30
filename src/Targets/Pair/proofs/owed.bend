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

def Moved(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~restore: X -> Nat -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -e: G.Env(X), -g: G.Env(X)) -> Data:
  S.Moved<G.Env(X), X, s => c => M.change(~X, ~T.Bytes(), s, c), s => k => ps => pulse => B.publish(~X, ~read, s, k, ps, pulse), s => q => B.ask(~X, s, q), s => q => B.external(~X, ~restore, s, q), e, g>

def grown.to(-X: Data, -ok: G.Put -> Data, -c: G.Core<X>, -r: H.Response<G.Env(X)>, -g: G.Env(X), -a: H.Answer, by: {r == H.Response{g, a} : H.Response<G.Env(X)>}, h: G.Grown(X, ok, c, G.After(X, r))) -> G.Grown(X, ok, c, G.Env.core(X, g)):
  %by : G.Grown(X, ok, c, G.After(X, _))
  h

def grown.fine(-X: Data, -sized: X -> Data, -ok: G.Put -> Data, +c: G.Core<X>, -g: G.Core<X>, h: F.Core.fine(X, sized, c), r: G.Grown(X, ok, c, g)) -> F.Core.fine(X, sized, g):
  match r:
    case Tuple{ps, hs}:
      F.grows.fine(ps, X, sized, ok, c, g, hs, h)

def changed.fine(~X: Data, -sized: X -> Data, r: Maybe<&2, C.Changed>, p: M.Plan<X, T.Bytes()>, l: C.Links(), t: C.Table, m: Tr.Tree<Maybe<&2, T.Bytes()>>, rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>, -g: G.Env(X),
  by: {Maybe.map(&2, C.Changed, G.Env(X), x => M.changed(~X, ~T.Bytes(), M.Env{p, l, M.Mail{t, m}, rs, seen}, x), r) == Some{g} : Maybe<&2, G.Env(X)>}, hr: D.Changed.fine(r), h: F.Fine(X, sized, M.Env{p, l, M.Mail{t, m}, rs, seen})) ->
  F.Fine(X, sized, g):
  match r p hr h:
    case None{} _ _ _:
      K.none.some(G.Env(X), F.Fine(X, sized, g), g, by)
    case Some{C.Changed{t2, ls}} M.Plan{r1, r2, r3, r4, r5, r6} Tuple{ht, _} Tuple{roles, _}:
      %K.some.inj(G.Env(X), M.Env{M.Plan{r1, r2, r3, r4, r5, r6}, l, M.Mail{t2, C.Tree.release(~T.Bytes(), ls, m)}, rs, seen}, g, by) : F.Fine(X, sized, _)
      Tuple{roles, ht}

def table.of(-X: Data, -sized: X -> Data, p: M.Plan<X, T.Bytes()>, -t: C.Table, -m: Tr.Tree<Maybe<&2, T.Bytes()>>, h: F.Core.fine(X, sized, G.Core{p, M.Mail{t, m}})) -> F.Table.fine(t):
  match p h:
    case M.Plan{_, _, _, _, _, _} Tuple{_, ht}:
      ht

def change.keeps(~X: Data, -sized: X -> Data, e: G.Env(X), +c: H.Change, -g: G.Env(X), by: {M.change(~X, ~T.Bytes(), e, c) == Some{g} : Maybe<&2, G.Env(X)>}, +h: F.Fine(X, sized, e)) -> F.Fine(X, sized, g):
  match e:
    case M.Env{+p, l, M.Mail{+t, +m}, rs, seen}:
      changed.fine(~X, sized, C.Table.change(t, c), p, l, t, m, rs, seen, g, by, D.change.fine(t, c, table.of(X, sized, p, t, m, h)), h)

# LAW: each request keeps Fine. This is Table.keeps
def keeps(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~restore: X -> Nat -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> O.Outcome, -sized: X -> Data,
  +e: G.Env(X), +g: G.Env(X), m: Moved(~X, ~read, ~restore, e, g), h: F.Fine(X, sized, e)) -> F.Fine(X, sized, g):
  match m:
    case S.Moved.change{+c, by}:
      change.keeps(~X, sized, e, c, g, by, h)
    case S.Moved.ask{+bs, a, by}:
      grown.fine(X, sized, G.Lone, G.Env.core(X, e), G.Env.core(X, g), h, grown.to(X, G.Lone, G.Env.core(X, e), B.ask(~X, e, bs), g, a, by, G.ask(~X, e, bs)))
    case S.Moved.other{+q, a, by}:
      grown.fine(X, sized, G.Lone, G.Env.core(X, e), G.Env.core(X, g), h, grown.to(X, G.Lone, G.Env.core(X, e), B.external(~X, ~restore, e, q), g, a, by, G.external(~X, ~restore, e, q)))
    case S.Moved.publish{+k, +ps, +p, a, by}:
      grown.fine(X, sized, G.Shown(X, read, k, p), G.Env.core(X, e), G.Env.core(X, g), h, grown.to(X, G.Shown(X, read, k, p), G.Env.core(X, e), B.publish(~X, ~read, e, k, ps, p), g, a, by, G.publish(~X, ~read, e, k, ps, p)))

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
  Turn{slot: Nat, pulse: H.Pulse<X>}

def Turn.ok(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, z: Turn<X>, p: G.Put) -> Data:
  match z:
    case Turn{k, q}:
      G.Shown(X, read, k, q, p)

def Turn.adds(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, z: Turn<X>, o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  match z o:
    case Turn{_, _} None{}:
      Unit
    case Turn{k, q} Some{j}:
      K.P2({j == k : Nat}, Fa.Pulse.shows(X, read, q, a, n))

def shows.part(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~closed: Rd.Closed(X, read), q: H.Pulse<X>, +a: Nat, +n: Nat, +off: Nat, +size: Nat, h: Fa.Pulse.shows(X, read, q, a, n), fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) ->
  Fa.Pulse.shows(X, read, q, Nat.add(a, off), size):
  match q h:
    case H.Pulse.reply{+x, _} Tuple{+bs, eq}:
      closed(x)(a)(n)(off)(size)(bs)(eq)(fits)
    case H.Pulse.end{_, _} no:
      no

def turn.adds(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~closed: Rd.Closed(X, read), +z: Turn<X>, +p: G.Put, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: K.P2(Unit, Turn.ok(X, read, z, p)), part: Part(p, o, a, n)) -> Turn.adds(X, read, z, o, a, n):
  match z p h part:
    case Turn{_, _} G.Put{None{}, _, _, _} _ eo:
      %eo : Turn.adds(X, read, z, _, a, n)
      Unit{}
    case Turn{+k, +q} G.Put{Some{+j}, +a0, +n0, _} Tuple{_, Tuple{ej, shows}} Tuple{eo, Tuple{+off, Tuple{ea, fits}}}:
      %eo : Turn.adds(X, read, Turn{k, q}, _, a, n)
      %ea : K.P2({j == k : Nat}, Fa.Pulse.shows(X, read, q, _, n))
      Tuple{ej, shows.part(~X, ~read, ~closed, q, a0, n0, off, n, shows, fits)}

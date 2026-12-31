# The input of a launch is the bytes of its ranges
# ================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M

# the image m has the bytes r, and its views are the ranges bs
def Reads(m: M.MI(), +r: M.MB(), +bs: List<&2, Maybe<&2, H.Backing>>) -> Data:
  match m:
    case Some{H.InputImage{_, b, _, pins}}:
      K.P2({r == Some{b} : M.MB()}, F.Pins.are(pins, bs))
    case None{}:
      Unit

def joined(-x: T.Bytes(), -r: M.MB(), -y: T.Bytes(), e: {r == Some{y} : M.MB()}) -> {F.Input.join(Some{x}, r) == Some{List.append(&2, Word(8n), x, y)} : M.MB()}:
  %Equal.sym(M.MB(), r, Some{y}, e) : {F.Input.join(Some{x}, _) == Some{List.append(&2, Word(8n), x, y)} : M.MB()}
  {==}

def add.reads(-x: T.Bytes(), m: M.MI(), +r: M.MB(), -bs: List<&2, Maybe<&2, H.Backing>>, h: Reads(m, r, bs)) -> Reads(H.InputImage.add(x, m), F.Input.join(Some{x}, r), bs):
  match m:
    case Some{H.InputImage{_, +b, _, _}}:
      (e, p) = h
      (joined(x, r, b, e), p)
    case None{}:
      h

def bind.reads(w: M.MB(), +m: M.MI(), +r: M.MB(), -bs: List<&2, Maybe<&2, H.Backing>>, h: Reads(m, r, bs)) -> Reads(Maybe.bind(&2, T.Bytes(), H.InputImage, w, x => H.InputImage.add(x, m)), F.Input.join(w, r), bs):
  match w:
    case Some{+x}:
      add.reads(x, m, r, bs, h)
    case None{}:
      Unit{}

def view.reads(w: M.MB(), +o: Nat, +v: Nat, +a: Nat, +n: Nat, -flag: Bool, -ms: H.Ports(), +pins: List<&2, H.Pin>, +rest: T.Bytes(), +r: M.MB(), -bs: List<&2, Maybe<&2, H.Backing>>, e: {r == Some{rest} : M.MB()}, p: F.Pins.are(pins, bs)) ->
  Reads(Maybe.map(&2, T.Bytes(), H.InputImage, x => H.InputImage{True{}, List.append(&2, Word(8n), x, rest), ms, Con{H.Pin{o, a, n, flag}, pins}}, w), F.Input.join(w, r), Con{Some{H.Backing{Some{o}, v, a, n}}, bs}):
  match w:
    case Some{+x}:
      (joined(x, r, rest, e), ((v, {==}), p))
    case None{}:
      Unit{}

def copy.reads(w: M.MB(), -mapped: Bool, -ms: H.Ports(), +pins: List<&2, H.Pin>, +rest: T.Bytes(), +r: M.MB(), -bs: List<&2, Maybe<&2, H.Backing>>, e: {r == Some{rest} : M.MB()}, p: F.Pins.are(pins, bs)) ->
  Reads(Maybe.map(&2, T.Bytes(), H.InputImage, x => H.InputImage{mapped, List.append(&2, Word(8n), x, rest), ms, pins}, w), F.Input.join(w, r), bs):
  match w:
    case Some{+x}:
      (joined(x, r, rest, e), p)
    case None{}:
      Unit{}

# the ranges bs, and the range b in front if it is bound
def Bind(mode: Bool, b: Maybe<&2, H.Backing>, bs: List<&2, Maybe<&2, H.Backing>>) -> List<&2, Maybe<&2, H.Backing>>:
  match mode:
    case True{}:
      Con{b, bs}
    case False{}:
      bs

def use.reads(m: Maybe<&2, R.Reach>, mode: Bool, q: S.MP(), +o: Nat, +v: Nat, +a: Nat, +n: Nat, -ms: H.Ports(), +pins: List<&2, H.Pin>, -mapped: Bool, +rest: T.Bytes(), +r: M.MB(), -bs: List<&2, Maybe<&2, H.Backing>>, +w: M.MB(), -look: Maybe<&2, Nat> -> Nat -> Nat -> M.MB(),
  s: {w == look(Some{o})(a)(n) : M.MB()}, e: {r == Some{rest} : M.MB()}, p: F.Pins.are(pins, bs)) -> Reads(H.InputImage.use(a, n, o, m, mode, ms, pins, mapped, rest, q, look), F.Input.join(w, r), Bind(mode, Some{H.Backing{Some{o}, v, a, n}}, bs)):
  match m mode q:
    case None{} _ _:
      Unit{}
    case Some{R.Reach.between{}} True{} Some{H.Port.idle{+c}}:
      %s : Reads(Maybe.map(&2, T.Bytes(), H.InputImage, x => H.InputImage{True{}, List.append(&2, Word(8n), x, rest), Tn.Tree.nat.add(~H.Port, ms, o, H.Port.idle{1n+c}), Con{H.Pin{o, a, n, True{}}, pins}}, _), F.Input.join(w, r), Con{Some{H.Backing{Some{o}, v, a, n}}, bs})
      view.reads(w, o, v, a, n, True{}, Tn.Tree.nat.add(~H.Port, ms, o, H.Port.idle{1n+c}), pins, rest, r, bs, e, p)
    case Some{R.Reach.between{}} True{} Some{H.Port.running{_}}:
      Unit{}
    case Some{R.Reach.between{}} True{} None{}:
      Unit{}
    case Some{R.Reach.between{}} False{} _:
      Unit{}
    case Some{R.Reach.always{}} True{} Some{_}:
      %s : Reads(Maybe.map(&2, T.Bytes(), H.InputImage, x => H.InputImage{True{}, List.append(&2, Word(8n), x, rest), ms, Con{H.Pin{o, a, n, False{}}, pins}}, _), F.Input.join(w, r), Con{Some{H.Backing{Some{o}, v, a, n}}, bs})
      view.reads(w, o, v, a, n, False{}, ms, pins, rest, r, bs, e, p)
    case Some{R.Reach.always{}} True{} None{}:
      Unit{}
    case Some{R.Reach.always{}} False{} _:
      Unit{}
    case Some{R.Reach.never{}} False{} Some{H.Port.idle{_}}:
      %s : Reads(Maybe.map(&2, T.Bytes(), H.InputImage, x => H.InputImage{mapped, List.append(&2, Word(8n), x, rest), ms, pins}, _), F.Input.join(w, r), bs)
      copy.reads(w, mapped, ms, pins, rest, r, bs, e, p)
    case Some{R.Reach.never{}} False{} Some{H.Port.running{_}}:
      Unit{}
    case Some{R.Reach.never{}} False{} None{}:
      Unit{}
    case Some{R.Reach.never{}} True{} _:
      Unit{}

def part.reads(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> M.MB(), ~local: E -> Nat -> Nat -> M.MB(), s: Maybe<&2, H.Backing>, mode: Bool, m: M.MI(), +e: E, +xs: S.Actors(X), +k: Nat, route: Nat -> Nat -> Maybe<&2, R.Reach>, +r: M.MB(), +bs: List<&2, Maybe<&2, H.Backing>>, h: Reads(m, r, bs)) ->
  Reads(H.InputImage.part(k, s, mode, m, owner => a => n => H.Host.read(~X, xs, read, local(e), owner, a, n), route), F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, s), r), Bind(mode, s, bs)):
  match s mode m:
    case None{} _ _:
      Unit{}
    case Some{H.Backing{None{}, _, _, _}} True{} _:
      Unit{}
    case Some{H.Backing{None{}, _, +a, +n}} False{} +m0:
      bind.reads(local(e)(a)(n), m0, r, bs, h)
    case Some{H.Backing{Some{_}, _, _, _}} _ None{}:
      Unit{}
    case Some{H.Backing{Some{+o}, +v, +a, +n}} +w Some{H.InputImage{+mapped, +rest, +ms, +pins}}:
      (eq, p) = h
      use.reads(Bool.pick(Maybe<&2, R.Reach>, Nat.is_eq(k, o), None{}, route(o)(k)), w, S.port(ms, o), o, v, a, n, ms, pins, mapped, rest, r, bs, H.Host.read(~X, xs, read, local(e), Some{o}, a, n), owner => a => n => H.Host.read(~X, xs, read, local(e), owner, a, n), {==}, eq, p)

def input.reads(~E: Data, ~X: Data, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> M.MB(), ~local: E -> Nat -> Nat -> M.MB(), +e: E, +xs: S.Actors(X), i: H.Input, +k: Nat, +ps: H.Ports(), +t: H.Regions()) ->
  Reads(H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, i, k, ps, t), F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, i), F.Input.binds(t, i)):
  match i:
    case H.Input.end{}:
      ({==}, Unit{})
    case H.Input.byte{+b, +tail}:
      add.reads([b], H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail), F.Input.binds(t, tail), input.reads(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t))
    case H.Input.bind{+r, +tail}:
      part.reads(~E, ~X, ~read, ~local, H.Range.lookup(r, t), True{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), e, xs, k, route(e), F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail), F.Input.binds(t, tail), input.reads(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t))
    case H.Input.copy{+r, +tail}:
      part.reads(~E, ~X, ~read, ~local, H.Range.lookup(r, t), False{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), e, xs, k, route(e), F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail), F.Input.binds(t, tail), input.reads(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t))

# LEMMA 1c: the input of a launch is the bytes of its ranges where they are now, in the order of the input, and each range that is bound has a view
def launch.reads(~E: Data, ~X: Data, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> M.MB(), ~local: E -> Nat -> Nat -> M.MB(), +e: E, +xs: S.Actors(X), +i: H.Input, +k: Nat, +ps: H.Ports(), +t: H.Regions(), +w: Bool, +bs: T.Bytes(), +qs: H.Ports(), +pins: List<&2, H.Pin>,
  got: {H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, i, k, ps, t) == Some{H.InputImage{w, bs, qs, pins}} : M.MI()}) -> K.P2({F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, i) == Some{bs} : M.MB()}, F.Pins.are(pins, F.Input.binds(t, i))):
  (%got : Reads(_, F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, i), F.Input.binds(t, i)); input.reads(~E, ~X, ~route, ~read, ~local, e, xs, i, k, ps, t) : Reads(Some{H.InputImage{w, bs, qs, pins}}, F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, i), F.Input.binds(t, i)))

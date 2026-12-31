# The count of an idle port is the number of its readers
# ======================================================

import Base
import ../../../../Shared/path.bend as Pa
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Shared/proofs/tree_nat.bend as Np
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M

# Sums
# ----

def swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c)) : {_ == Nat.add(Nat.add(a, c), b) : Nat}
  %Equal.sym(Nat, Nat.add(b, c), Nat.add(c, b), K.add.comm(b, c)) : {Nat.add(a, _) == Nat.add(Nat.add(a, c), b) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), K.add.assoc(a, c, b))

def turn(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(c, b), a) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(a, c), b), swap(a, b, c)) : {_ == Nat.add(Nat.add(c, b), a) : Nat}
  %Equal.sym(Nat, Nat.add(a, c), Nat.add(c, a), K.add.comm(a, c)) : {Nat.add(_, b) == Nat.add(Nat.add(c, b), a) : Nat}
  swap(c, a, b)

# one part of a sum changes
def part.lo(+y: Nat, +s: Nat, +r: Nat, +w: Nat, +l: Nat, +x: Nat, h: {Nat.add(s, w) == Nat.add(l, x) : Nat}) ->
  {Nat.add(Nat.add(y, Nat.add(s, r)), w) == Nat.add(Nat.add(y, Nat.add(l, r)), x) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(y, Nat.add(s, r)), w), Nat.add(y, Nat.add(Nat.add(s, r), w)), K.add.assoc(y, Nat.add(s, r), w)) : {_ == Nat.add(Nat.add(y, Nat.add(l, r)), x) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(y, Nat.add(l, r)), x), Nat.add(y, Nat.add(Nat.add(l, r), x)), K.add.assoc(y, Nat.add(l, r), x)) : {Nat.add(y, Nat.add(Nat.add(s, r), w)) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(s, r), w), Nat.add(Nat.add(s, w), r), swap(s, r, w)) : {Nat.add(y, _) == Nat.add(y, Nat.add(Nat.add(l, r), x)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(l, r), x), Nat.add(Nat.add(l, x), r), swap(l, r, x)) : {Nat.add(y, Nat.add(Nat.add(s, w), r)) == Nat.add(y, _) : Nat}
  %h : {Nat.add(y, Nat.add(Nat.add(s, w), r)) == Nat.add(y, Nat.add(_, r)) : Nat}
  {==}

def part.hi(+y: Nat, +s: Nat, +l: Nat, +w: Nat, +r: Nat, +x: Nat, h: {Nat.add(s, w) == Nat.add(r, x) : Nat}) ->
  {Nat.add(Nat.add(y, Nat.add(l, s)), w) == Nat.add(Nat.add(y, Nat.add(l, r)), x) : Nat}:
  %Equal.sym(Nat, Nat.add(l, s), Nat.add(s, l), K.add.comm(l, s)) : {Nat.add(Nat.add(y, _), w) == Nat.add(Nat.add(y, Nat.add(l, r)), x) : Nat}
  %Equal.sym(Nat, Nat.add(l, r), Nat.add(r, l), K.add.comm(l, r)) : {Nat.add(Nat.add(y, Nat.add(s, l)), w) == Nat.add(Nat.add(y, _), x) : Nat}
  part.lo(y, s, l, w, r, x, h)

# The readers of a table
# ----------------------

def Swap(+w: Pa.Path, +t: H.Ports(), +x: S.MP(), +o: Nat) -> Data:
  {Nat.add(F.Ports.readers(Tp.set(S.MP(), w, t, x, None{}), o), F.Port.readers(Tp.at(S.MP(), w, t, None{}), o)) == Nat.add(F.Ports.readers(t, o), F.Port.readers(x, o)) : Nat}

def part.zero(+a: Nat) -> {Nat.add(Nat.add(a, 0n), 0n) == a : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, 0n), 0n), Nat.add(a, 0n), a, K.add.zero(Nat.add(a, 0n)), K.add.zero(a))

def none.swap(+w: Pa.Path, +x: S.MP(), +o: Nat, h: Swap(w, Tr.Tree.none{}, x, o)) -> {Nat.add(F.Ports.readers(Tp.set(S.MP(), w, Tr.Tree.none{}, x, None{}), o), 0n) == F.Port.readers(x, o) : Nat}:
  %Tp.at.none(S.MP(), w, None{}) : {Nat.add(F.Ports.readers(Tp.set(S.MP(), w, Tr.Tree.none{}, x, None{}), o), F.Port.readers(_, o)) == F.Port.readers(x, o) : Nat}
  h

def swaps(w: Pa.Path, t: H.Ports(), +x: S.MP(), +o: Nat) -> Swap(w, t, x, o):
  match w t:
    case Pa.Path.here{} Tr.Tree.none{}:
      part.zero(F.Port.readers(x, o))
    case Pa.Path.here{} Tr.Tree.node{+y, +l, +r}:
      turn(F.Port.readers(x, o), Nat.add(F.Ports.readers(l, o), F.Ports.readers(r, o)), F.Port.readers(y, o))
    case Pa.Path.lo{+v} Tr.Tree.none{}:
      part.lo(0n, F.Ports.readers(Tp.set(S.MP(), v, Tr.Tree.none{}, x, None{}), o), 0n, 0n, 0n, F.Port.readers(x, o), none.swap(v, x, o, swaps(v, Tr.Tree.none{}, x, o)))
    case Pa.Path.hi{+v} Tr.Tree.none{}:
      part.hi(0n, F.Ports.readers(Tp.set(S.MP(), v, Tr.Tree.none{}, x, None{}), o), 0n, 0n, 0n, F.Port.readers(x, o), none.swap(v, x, o, swaps(v, Tr.Tree.none{}, x, o)))
    case Pa.Path.lo{+v} Tr.Tree.node{+y, +l, +r}:
      part.lo(F.Port.readers(y, o), F.Ports.readers(Tp.set(S.MP(), v, l, x, None{}), o), F.Ports.readers(r, o), F.Port.readers(Tp.at(S.MP(), v, l, None{}), o), F.Ports.readers(l, o), F.Port.readers(x, o), swaps(v, l, x, o))
    case Pa.Path.hi{+v} Tr.Tree.node{+y, +l, +r}:
      part.hi(F.Port.readers(y, o), F.Ports.readers(Tp.set(S.MP(), v, r, x, None{}), o), F.Ports.readers(l, o), F.Port.readers(Tp.at(S.MP(), v, r, None{}), o), F.Ports.readers(r, o), F.Port.readers(x, o), swaps(v, r, x, o))

# a new port in the slot k
def readers.add(+ps: H.Ports(), +k: Nat, +p: H.Port, +o: Nat) ->
  {Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o), F.Port.readers(S.port(ps, k), o)) == Nat.add(F.Ports.readers(ps, o), F.Port.readers(Some{p}, o)) : Nat}:
  %Equal.sym(H.Ports(), Tn.Tree.nat.add(~H.Port, ps, k, p), Tp.set(S.MP(), Np.way(1n+k, k), ps, Some{p}, None{}), Np.set.of(~S.MP(), ~None{}, ps, k, Some{p})) :
    {Nat.add(F.Ports.readers(_, o), F.Port.readers(S.port(ps, k), o)) == Nat.add(F.Ports.readers(ps, o), F.Port.readers(Some{p}, o)) : Nat}
  %Equal.sym(S.MP(), S.port(ps, k), Tp.at(S.MP(), Np.way(1n+k, k), ps, None{}), Np.at.of(~S.MP(), ~None{}, ps, k)) :
    {Nat.add(F.Ports.readers(Tp.set(S.MP(), Np.way(1n+k, k), ps, Some{p}, None{}), o), F.Port.readers(_, o)) == Nat.add(F.Ports.readers(ps, o), F.Port.readers(Some{p}, o)) : Nat}
  swaps(Np.way(1n+k, k), ps, Some{p}, o)

# an old port q with no readers
def readers.on(+ps: H.Ports(), +k: Nat, +p: H.Port, +o: Nat, q: S.MP(), e: {S.port(ps, k) == q : S.MP()}, z: {F.Port.readers(q, o) == 0n : Nat}) ->
  {F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o) == Nat.add(F.Ports.readers(ps, o), F.Port.readers(Some{p}, o)) : Nat}:
  %readers.add(ps, k, p, o) : {F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o) == _ : Nat}
  %Equal.sym(S.MP(), S.port(ps, k), q, e) : {F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o) == Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o), F.Port.readers(_, o)) : Nat}
  %Equal.sym(Nat, F.Port.readers(q, o), 0n, z) : {F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o) == Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o), _) : Nat}
  Equal.sym(Nat, Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o), 0n), F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o), K.add.zero(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, p), o)))

# an idle port in the place of one with no readers
def readers.idle(+ps: H.Ports(), +k: Nat, +c: Nat, +o: Nat, q: S.MP(), e: {S.port(ps, k) == q : S.MP()}, z: {F.Port.readers(q, o) == 0n : Nat}) ->
  {F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{c}), o) == F.Ports.readers(ps, o) : Nat}:
  Equal.trans(Nat, F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{c}), o), Nat.add(F.Ports.readers(ps, o), 0n), F.Ports.readers(ps, o),
    readers.on(ps, k, H.Port.idle{c}, o, q, e, z), K.add.zero(F.Ports.readers(ps, o)))

# The views of a launch
# ---------------------

def eq.flip(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+c 1n+d:
      eq.flip(c, d)

def ne.flip(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  %eq.flip(a, b) : {_ == False{} : Bool}
  h

# the port q is the port p with n readers more
def Raised(p: S.MP(), q: S.MP(), +n: Nat) -> Data:
  match p q:
    case Some{H.Port.idle{c}} Some{H.Port.idle{d}}:
      {d == Nat.add(n, c) : Nat}
    case Some{H.Port.running{a}} Some{H.Port.running{b}}:
      K.P2({a == b : List<&2, H.Pin>}, {n == 0n : Nat})
    case None{} None{}:
      {n == 0n : Nat}
    case _ _:
      Empty

def raised.refl(p: S.MP()) -> Raised(p, p, 0n):
  match p:
    case Some{H.Port.idle{_}}:
      {==}
    case Some{H.Port.running{_}}:
      ({==}, {==})
    case None{}:
      {==}

def raised.next(p: S.MP(), +c: Nat, +n: Nat, h: Raised(p, Some{H.Port.idle{c}}, n)) -> Raised(p, Some{H.Port.idle{1n+c}}, 1n+n):
  match p:
    case Some{H.Port.idle{+d}}:
      Equal.cong(Nat, Nat, z => 1n+z, c, Nat.add(n, d), h)
    case Some{H.Port.running{_}}:
      Empty.absurd(Empty, h)
    case None{}:
      Empty.absurd(Empty, h)

def raised.no(x: H.Port, -n: Nat, h: Raised(None{}, Some{x}, n)) -> Empty:
  match x:
    case H.Port.idle{_}:
      h
    case H.Port.running{_}:
      h

def raised.none(+x: H.Port, h: Raised(None{}, Some{x}, 0n)) -> {None{} == Some{x} : S.MP()}:
  Empty.absurd({None{} == Some{x} : S.MP()}, raised.no(x, 0n, h))

def raised.runs(+a: List<&2, H.Pin>, +b: List<&2, H.Pin>, h: K.P2({a == b : List<&2, H.Pin>}, {0n == 0n : Nat})) -> {Some{H.Port.running{a}} == Some{H.Port.running{b}} : S.MP()}:
  %K.p2.fst({a == b : List<&2, H.Pin>}, {0n == 0n : Nat}, h) : {Some{H.Port.running{a}} == Some{H.Port.running{_}} : S.MP()}
  {==}

def raised.none.count(+n: Nat, +r: Nat, h: {n == 0n : Nat}, c: {0n == r : Nat}) -> {0n == Nat.add(r, n) : Nat}:
  %Equal.sym(Nat, n, 0n, h) : {0n == Nat.add(r, _) : Nat}
  %c : {0n == Nat.add(_, 0n) : Nat}
  {==}

def raised.zero(p: S.MP(), q: S.MP(), h: Raised(p, q, 0n)) -> {p == q : S.MP()}:
  match p q:
    case Some{H.Port.idle{+c}} Some{H.Port.idle{+d}}:
      %h : {Some{H.Port.idle{_}} == Some{H.Port.idle{d}} : S.MP()}
      {==}
    case Some{H.Port.running{+a}} Some{H.Port.running{+b}}:
      raised.runs(a, b, h)
    case None{} None{}:
      {==}
    case Some{H.Port.idle{+c}} Some{H.Port.running{+b}}:
      Empty.absurd({Some{H.Port.idle{c}} == Some{H.Port.running{b}} : S.MP()}, h)
    case Some{H.Port.idle{+c}} None{}:
      Empty.absurd({Some{H.Port.idle{c}} == None{} : S.MP()}, h)
    case Some{H.Port.running{+a}} Some{H.Port.idle{+d}}:
      Empty.absurd({Some{H.Port.running{a}} == Some{H.Port.idle{d}} : S.MP()}, h)
    case Some{H.Port.running{+a}} None{}:
      Empty.absurd({Some{H.Port.running{a}} == None{} : S.MP()}, h)
    case None{} Some{+x}:
      raised.none(x, h)

def raised.count(p: S.MP(), q: S.MP(), +n: Nat, +r: Nat, h: Raised(p, q, n), c: F.Port.counts(p, r)) -> F.Port.counts(q, Nat.add(r, n)):
  match p q:
    case Some{H.Port.idle{+a}} Some{H.Port.idle{+d}}:
      %c : {d == Nat.add(_, n) : Nat}
      Equal.trans(Nat, d, Nat.add(n, a), Nat.add(a, n), h, K.add.comm(n, a))
    case Some{H.Port.running{+a}} Some{H.Port.running{+b}}:
      raised.none.count(n, r, K.p2.snd({a == b : List<&2, H.Pin>}, {n == 0n : Nat}, h), c)
    case None{} None{}:
      raised.none.count(n, r, h, c)
    case Some{H.Port.idle{+a}} Some{H.Port.running{+b}}:
      Empty.absurd({0n == Nat.add(r, n) : Nat}, h)
    case Some{H.Port.idle{+a}} None{}:
      Empty.absurd({0n == Nat.add(r, n) : Nat}, h)
    case Some{H.Port.running{+a}} Some{H.Port.idle{+d}}:
      Empty.absurd({d == Nat.add(r, n) : Nat}, h)
    case Some{H.Port.running{+a}} None{}:
      Empty.absurd({0n == Nat.add(r, n) : Nat}, h)
    case None{} Some{+x}:
      Empty.absurd(F.Port.counts(Some{x}, Nat.add(r, n)), raised.no(x, n, h))

def bound.pin(b: Bool, +p: S.MP(), +ms: H.Ports(), +j: Nat, +c: Nat, +o: Nat, +n: Nat, eb: {Nat.is_eq(j, o) == b : Bool}, e: {S.port(ms, j) == Some{H.Port.idle{c}} : S.MP()}, h: Raised(p, S.port(ms, o), n)) ->
  Raised(p, S.port(Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), o), Nat.add(Bool.pick(Nat, b, 1n, 0n), n)):
  match b:
    case True{}:
      +q = K.eq.nat(j, o, eb)
      %q : Raised(p, S.port(Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), _), 1n+n)
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), j), Some{H.Port.idle{1n+c}}, Np.get.same(~H.Port, ms, j, H.Port.idle{1n+c})) : Raised(p, _, 1n+n)
      raised.next(p, c, n, (%e : Raised(p, _, n); (%Equal.sym(Nat, j, o, q) : Raised(p, S.port(ms, _), n); h)))
    case False{}:
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), o), S.port(ms, o), Np.get.other(~H.Port, ms, j, o, H.Port.idle{1n+c}, eb)) : Raised(p, _, n)
      h

def bound.port(pins: List<&2, H.Pin>, +t: H.Regions(), +k: Nat, +ps: H.Ports(), +qs: H.Ports(), +o: Nat, h: S.Bound(t, k, ps, pins, qs)) -> Raised(S.port(ps, o), S.port(qs, o), F.Pins.readers(pins, o)):
  match pins:
    case Nil{}:
      %h : Raised(S.port(ps, o), S.port(_, o), 0n)
      raised.refl(S.port(ps, o))
    case Con{H.Pin{+j, +a, +n, True{}}, +rest}:
      (+ms, (+c, (+h0, (_, (_, (e, q)))))) = h
      %Equal.sym(H.Ports(), qs, Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), q) : Raised(S.port(ps, o), S.port(_, o), Nat.add(Bool.pick(Nat, Nat.is_eq(j, o), 1n, 0n), F.Pins.readers(rest, o)))
      bound.pin(Nat.is_eq(j, o), S.port(ps, o), ms, j, c, o, F.Pins.readers(rest, o), {==}, e, bound.port(rest, t, k, ps, ms, o, h0))
    case Con{H.Pin{+j, +a, +n, False{}}, +rest}:
      (+h0, _) = h
      bound.port(rest, t, k, ps, qs, o, h0)

def bound.readers(pins: List<&2, H.Pin>, +t: H.Regions(), +k: Nat, +ps: H.Ports(), +qs: H.Ports(), +o: Nat, h: S.Bound(t, k, ps, pins, qs)) -> {F.Ports.readers(qs, o) == F.Ports.readers(ps, o) : Nat}:
  match pins:
    case Nil{}:
      %h : {F.Ports.readers(_, o) == F.Ports.readers(ps, o) : Nat}
      {==}
    case Con{H.Pin{+j, +a, +n, True{}}, +rest}:
      (+ms, (+c, (+h0, (_, (_, (e, q)))))) = h
      %Equal.sym(H.Ports(), qs, Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), q) : {F.Ports.readers(_, o) == F.Ports.readers(ps, o) : Nat}
      Equal.trans(Nat, F.Ports.readers(Tn.Tree.nat.add(~H.Port, ms, j, H.Port.idle{1n+c}), o), F.Ports.readers(ms, o), F.Ports.readers(ps, o),
        readers.idle(ms, j, 1n+c, o, Some{H.Port.idle{c}}, e, {==}), bound.readers(rest, t, k, ps, ms, o, h0))
    case Con{H.Pin{+j, +a, +n, False{}}, +rest}:
      (+h0, _) = h
      bound.readers(rest, t, k, ps, qs, o, h0)

# a slice has no view of its own slot
def bound.own(pins: List<&2, H.Pin>, +t: H.Regions(), +k: Nat, +ps: H.Ports(), +qs: H.Ports(), h: S.Bound(t, k, ps, pins, qs)) -> {F.Pins.readers(pins, k) == 0n : Nat}:
  match pins:
    case Nil{}:
      {==}
    case Con{H.Pin{+j, +a, +n, True{}}, +rest}:
      (+ms, (+c, (+h0, (_, (+ne, (_, _)))))) = h
      %Equal.sym(Bool, Nat.is_eq(j, k), False{}, ne.flip(k, j, ne)) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), F.Pins.readers(rest, k)) == 0n : Nat}
      bound.own(rest, t, k, ps, ms, h0)
    case Con{H.Pin{+j, +a, +n, False{}}, +rest}:
      (+h0, _) = h
      bound.own(rest, t, k, ps, qs, h0)

# The end of a slice
# ------------------

# the number n of an idle port with one more
def one.more(p: S.MP(), +n: Nat, h: F.Port.counts(p, 1n+n)) -> {p == Some{H.Port.idle{1n+n}} : S.MP()}:
  match p:
    case Some{H.Port.idle{+c}}:
      %h : {Some{H.Port.idle{c}} == Some{H.Port.idle{_}} : S.MP()}
      {==}
    case Some{H.Port.running{+a}}:
      K.zero.succ({Some{H.Port.running{a}} == Some{H.Port.idle{1n+n}} : S.MP()}, n, h)
    case None{}:
      K.zero.succ({None{} == Some{H.Port.idle{1n+n}} : S.MP()}, n, h)

# the port of o counts the readers of the table and those of the views pins, that are not free yet
def Owes(+ps: H.Ports(), +pins: List<&2, H.Pin>, +o: Nat) -> Data:
  F.Port.counts(S.port(ps, o), Nat.add(F.Ports.readers(ps, o), F.Pins.readers(pins, o)))

def owes.pin(b: Bool, +ps: H.Ports(), +j: Nat, +c: Nat, +o: Nat, +r: Nat, +n: Nat, eb: {Nat.is_eq(j, o) == b : Bool}, e: {S.port(ps, j) == Some{H.Port.idle{1n+c}} : S.MP()}, h: F.Port.counts(S.port(ps, o), Nat.add(r, Nat.add(Bool.pick(Nat, b, 1n, 0n), n)))) ->
  F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), o), Nat.add(r, n)):
  match b:
    case True{}:
      +q = K.eq.nat(j, o, eb)
      %q : F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), _), Nat.add(r, n))
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), j), Some{H.Port.idle{c}}, Np.get.same(~H.Port, ps, j, H.Port.idle{c})) : F.Port.counts(_, Nat.add(r, n))
      K.succ.inj(c, Nat.add(r, n), (%K.add.succ(r, n) : {1n+c == _ : Nat}; (%e : F.Port.counts(_, Nat.add(r, 1n+n)); (%Equal.sym(Nat, j, o, q) : F.Port.counts(S.port(ps, _), Nat.add(r, 1n+n)); h))))
    case False{}:
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), o), S.port(ps, o), Np.get.other(~H.Port, ps, j, o, H.Port.idle{c}, eb)) : F.Port.counts(_, Nat.add(r, n))
      h

# one view is freed
def owes.next(+ps: H.Ports(), +rest: List<&2, H.Pin>, +j: Nat, -a: Nat, -n: Nat, +c: Nat, +o: Nat, +e: {S.port(ps, j) == Some{H.Port.idle{1n+c}} : S.MP()}, h: Owes(ps, Con{H.Pin{j, a, n, True{}}, rest}, o)) ->
  Owes(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), rest, o):
  %Equal.sym(Nat, F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), o), F.Ports.readers(ps, o), readers.idle(ps, j, c, o, Some{H.Port.idle{1n+c}}, e, {==})) :
    F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), o), Nat.add(_, F.Pins.readers(rest, o)))
  owes.pin(Nat.is_eq(j, o), ps, j, c, o, F.Ports.readers(ps, o), F.Pins.readers(rest, o), {==}, e, h)

def Count(+ps: H.Ports(), +o: Nat) -> Data:
  F.Port.counts(S.port(ps, o), F.Ports.readers(ps, o))

def freed.count(pins: List<&2, H.Pin>, +ps: H.Ports(), +qs: H.Ports(), +o: Nat, f: S.Freed(pins, ps, qs), h: Owes(ps, pins, o)) -> Count(qs, o):
  match pins:
    case Nil{}:
      %f : Count(_, o)
      %K.add.zero(F.Ports.readers(ps, o)) : F.Port.counts(S.port(ps, o), _)
      h
    case Con{H.Pin{+j, +a, +n, False{}}, +rest}:
      freed.count(rest, ps, qs, o, f, h)
    case Con{H.Pin{+j, +a, +n, True{}}, +rest}:
      (+c, (+e, g)) = f
      freed.count(rest, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), qs, o, g, owes.next(ps, rest, j, a, n, c, o, e, h))

# the slot k stops to run: its views are not free yet
def readers.run(+ps: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}) ->
  {Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), F.Pins.readers(pins, o)) == F.Ports.readers(ps, o) : Nat}:
  Equal.trans(Nat, Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), F.Pins.readers(pins, o)), Nat.add(F.Ports.readers(ps, o), 0n), F.Ports.readers(ps, o),
    (%runs : {Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), F.Port.readers(_, o)) == Nat.add(F.Ports.readers(ps, o), 0n) : Nat}; readers.add(ps, k, H.Port.idle{0n}, o)),
    K.add.zero(F.Ports.readers(ps, o)))

def owes.stop(b: Bool, +ps: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, eb: {Nat.is_eq(k, o) == b : Bool}, +runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, h: Count(ps, o)) ->
  F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), F.Ports.readers(ps, o)):
  match b:
    case True{}:
      +q = K.eq.nat(k, o, eb)
      %q : F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), _), F.Ports.readers(ps, _))
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), k), Some{H.Port.idle{0n}}, Np.get.same(~H.Port, ps, k, H.Port.idle{0n})) : F.Port.counts(_, F.Ports.readers(ps, k))
      (%runs : F.Port.counts(_, F.Ports.readers(ps, k)); (%Equal.sym(Nat, k, o, q) : F.Port.counts(S.port(ps, _), F.Ports.readers(ps, _)); h))
    case False{}:
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), S.port(ps, o), Np.get.other(~H.Port, ps, k, o, H.Port.idle{0n}, eb)) : F.Port.counts(_, F.Ports.readers(ps, o))
      h

def owes.start(+ps: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, +runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, h: Count(ps, o)) -> Owes(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), pins, o):
  %Equal.sym(Nat, Nat.add(F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), F.Pins.readers(pins, o)), F.Ports.readers(ps, o), readers.run(ps, k, pins, o, runs)) :
    F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), _)
  owes.stop(Nat.is_eq(k, o), ps, k, pins, o, {==}, runs, h)

# One request
# -----------

def open.count(b: Bool, +ps: H.Ports(), +k: Nat, +o: Nat, eb: {Nat.is_eq(k, o) == b : Bool}, no: {S.port(ps, k) == None{} : S.MP()}, h: Count(ps, o)) ->
  F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), F.Ports.readers(ps, o)):
  match b:
    case True{}:
      +q = K.eq.nat(k, o, eb)
      %q : F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), _), F.Ports.readers(ps, _))
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), k), Some{H.Port.idle{0n}}, Np.get.same(~H.Port, ps, k, H.Port.idle{0n})) : F.Port.counts(_, F.Ports.readers(ps, k))
      (%no : F.Port.counts(_, F.Ports.readers(ps, k)); (%Equal.sym(Nat, k, o, q) : F.Port.counts(S.port(ps, _), F.Ports.readers(ps, _)); h))
    case False{}:
      %Equal.sym(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), S.port(ps, o), Np.get.other(~H.Port, ps, k, o, H.Port.idle{0n}, eb)) : F.Port.counts(_, F.Ports.readers(ps, o))
      h

def opened.count(+ps: H.Ports(), +k: Nat, +o: Nat, +no: {S.port(ps, k) == None{} : S.MP()}, h: Count(ps, o)) -> Count(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o):
  %Equal.sym(Nat, F.Ports.readers(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), F.Ports.readers(ps, o), readers.idle(ps, k, 0n, o, None{}, no, {==})) :
    F.Port.counts(S.port(Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), o), _)
  open.count(Nat.is_eq(k, o), ps, k, o, {==}, no, h)

def Run(ps: H.Ports(), k: Nat, pins: List<&2, H.Pin>) -> H.Ports():
  Tn.Tree.nat.add(~H.Port, ps, k, H.Port.running{pins})

def launch.count(b: Bool, +t: H.Regions(), +ps: H.Ports(), +qs: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, eb: {Nat.is_eq(k, o) == b : Bool}, idle: {S.port(ps, k) == Some{H.Port.idle{0n}} : S.MP()}, +bound: S.Bound(t, k, ps, pins, qs), h: Count(ps, o)) ->
  F.Port.counts(S.port(Run(qs, k, pins), o), Nat.add(F.Ports.readers(ps, o), F.Pins.readers(pins, o))):
  match b:
    case True{}:
      +q = K.eq.nat(k, o, eb)
      %q : F.Port.counts(S.port(Run(qs, k, pins), _), Nat.add(F.Ports.readers(ps, _), F.Pins.readers(pins, _)))
      %Equal.sym(S.MP(), S.port(Run(qs, k, pins), k), Some{H.Port.running{pins}}, Np.get.same(~H.Port, qs, k, H.Port.running{pins})) : F.Port.counts(_, Nat.add(F.Ports.readers(ps, k), F.Pins.readers(pins, k)))
      raised.none.count(F.Pins.readers(pins, k), F.Ports.readers(ps, k), bound.own(pins, t, k, ps, qs, bound), (%idle : F.Port.counts(_, F.Ports.readers(ps, k)); (%Equal.sym(Nat, k, o, q) : F.Port.counts(S.port(ps, _), F.Ports.readers(ps, _)); h)))
    case False{}:
      %Equal.sym(S.MP(), S.port(Run(qs, k, pins), o), S.port(qs, o), Np.get.other(~H.Port, qs, k, o, H.Port.running{pins}, eb)) : F.Port.counts(_, Nat.add(F.Ports.readers(ps, o), F.Pins.readers(pins, o)))
      raised.count(S.port(ps, o), S.port(qs, o), F.Pins.readers(pins, o), F.Ports.readers(ps, o), bound.port(pins, t, k, ps, qs, o, bound), h)

# the slot of a launch is still idle after its views
def bound.idle(+t: H.Regions(), +ps: H.Ports(), +qs: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, idle: {S.port(ps, k) == Some{H.Port.idle{0n}} : S.MP()}, +bound: S.Bound(t, k, ps, pins, qs)) -> {S.port(qs, k) == Some{H.Port.idle{0n}} : S.MP()}:
  Equal.trans(S.MP(), S.port(qs, k), S.port(ps, k), Some{H.Port.idle{0n}}, Equal.sym(S.MP(), S.port(ps, k), S.port(qs, k), raised.zero(S.port(ps, k), S.port(qs, k),
    (%bound.own(pins, t, k, ps, qs, bound) : Raised(S.port(ps, k), S.port(qs, k), _); bound.port(pins, t, k, ps, qs, k, bound)))), idle)

def launched.count(+t: H.Regions(), +ps: H.Ports(), +qs: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, +o: Nat, +idle: {S.port(ps, k) == Some{H.Port.idle{0n}} : S.MP()}, +bound: S.Bound(t, k, ps, pins, qs), h: Count(ps, o)) -> Count(Run(qs, k, pins), o):
  %Equal.sym(Nat, F.Ports.readers(Run(qs, k, pins), o), Nat.add(F.Ports.readers(qs, o), F.Pins.readers(pins, o)), readers.on(qs, k, H.Port.running{pins}, o, Some{H.Port.idle{0n}}, bound.idle(t, ps, qs, k, pins, idle, bound), {==})) :
    F.Port.counts(S.port(Run(qs, k, pins), o), _)
  %Equal.sym(Nat, F.Ports.readers(qs, o), F.Ports.readers(ps, o), bound.readers(pins, t, k, ps, qs, o, bound)) : F.Port.counts(S.port(Run(qs, k, pins), o), Nat.add(_, F.Pins.readers(pins, o)))
  launch.count(Nat.is_eq(k, o), t, ps, qs, k, pins, o, {==}, idle, bound, h)

def RH(-E: Data, -X: Data, r: H.Response<H.Host<E, X>>) -> H.Ports():
  S.Host.ports(E, X, S.Response.host(H.Host<E, X>, r))

def move.count(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: H.Response<H.Host<E, X>>, m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +o: Nat, h: Count(ps, o)) -> Count(RH(E, X, r), o):
  match m:
    case S.Move.none{+a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, xs}, a}, er) : Count(RH(E, X, _), o)
      h
    case S.Move.env{_, +g, +a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, ps, xs}, a}, er) : Count(RH(E, X, _), o)
      h
    case S.Move.open{_, +k, +x, _, +no, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor{x, None{}})}, H.Answer.ok{}}, er) : Count(RH(E, X, _), o)
      opened.count(ps, k, o, no, h)
    case S.Move.lost{_, +k, +no, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : Count(RH(E, X, _), o)
      opened.count(ps, k, o, no, h)
    case S.Move.launch{+k, _, _, _, +e1, +e2, +x, +p, _, _, +pins, +qs, _, _, +idle, _, +bound, _, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e2, Run(qs, k, pins), Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor{x, Some{p}})}, H.Answer.ok{}}, er) : Count(RH(E, X, _), o)
      launched.count(registry(e1), ps, qs, k, pins, o, idle, bound, h)
    case S.Move.collect{_, +k, _, +x, +p, +pins, +qs, +g, +a, _, +runs, freed, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, k, x, p, S.Answer.is_lost(a))}, a}, er) : Count(RH(E, X, _), o)
      freed.count(pins, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), qs, o, freed, owes.start(ps, k, pins, o, runs, h))
    case S.Move.stop{_, +k, _, _, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, k)}, H.Answer.ok{}}, er) : Count(RH(E, X, _), o)
      h

def step.count(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +q: H.Request, +o: Nat, c: Count(S.Host.ports(E, X, h), o)) -> Count(S.Host.ports(E, X, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)), o):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.count(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), o, c)

# LEMMA 2a: the count of an idle port is the number of the between-views on it. A port that runs has no reader
def ports.count(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, qs: List<&2, H.Request>, +o: Nat) -> Count(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), o):
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +before}:
      step.count(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, o, ports.count(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, before, o))

# Each view is freed once
# -----------------------

def owners(pins: List<&2, H.Pin>) -> List<&2, Nat>:
  match pins:
    case Nil{}:
      Nil{}
    case Con{H.Pin{o, _, _, True{}}, rest}:
      Con{o, owners(rest)}
    case Con{H.Pin{_, _, _, False{}}, rest}:
      owners(rest)

def All(+ps: H.Ports(), +pins: List<&2, H.Pin>, os: List<&2, Nat>) -> Data:
  match os:
    case Nil{}:
      Unit
    case Con{+o, rest}:
      K.P2(Owes(ps, pins, o), All(ps, pins, rest))

def all.skip(os: List<&2, Nat>, +ps: H.Ports(), +rest: List<&2, H.Pin>, +j: Nat, +a: Nat, +n: Nat, h: All(ps, Con{H.Pin{j, a, n, False{}}, rest}, os)) -> All(ps, rest, os):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +more}:
      (x, y) = h
      (x, all.skip(more, ps, rest, j, a, n, y))

def all.next(os: List<&2, Nat>, +ps: H.Ports(), +rest: List<&2, H.Pin>, +j: Nat, +a: Nat, +n: Nat, +c: Nat, +e: {S.port(ps, j) == Some{H.Port.idle{1n+c}} : S.MP()}, h: All(ps, Con{H.Pin{j, a, n, True{}}, rest}, os)) ->
  All(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), rest, os):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +more}:
      (x, y) = h
      (owes.next(ps, rest, j, a, n, c, o, e, x), all.next(more, ps, rest, j, a, n, c, e, y))

def Frees(+pins: List<&2, H.Pin>, +ps: H.Ports()) -> Data:
  S.Ex(H.Ports(), qs => {H.Ports.release(pins, ps) == Some{qs} : Maybe<&2, H.Ports()>})

# the owner of the first view has a reader
def owes.first(+ps: H.Ports(), +rest: List<&2, H.Pin>, +j: Nat, -a: Nat, -n: Nat, h: Owes(ps, Con{H.Pin{j, a, n, True{}}, rest}, j)) ->
  {S.port(ps, j) == Some{H.Port.idle{1n+Nat.add(F.Ports.readers(ps, j), F.Pins.readers(rest, j))}} : S.MP()}:
  one.more(S.port(ps, j), Nat.add(F.Ports.readers(ps, j), F.Pins.readers(rest, j)),
    (%K.add.succ(F.Ports.readers(ps, j), F.Pins.readers(rest, j)) : F.Port.counts(S.port(ps, j), _);
     (%K.eq.refl(j) : F.Port.counts(S.port(ps, j), Nat.add(F.Ports.readers(ps, j), Nat.add(Bool.pick(Nat, _, 1n, 0n), F.Pins.readers(rest, j)))); h)))

def frees.at(+p: S.MP(), +rest: List<&2, H.Pin>, +ps: H.Ports(), +j: Nat, +c: Nat, e: {p == Some{H.Port.idle{1n+c}} : S.MP()}, h: Frees(rest, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}))) ->
  S.Ex(H.Ports(), qs => {Maybe.bind(&2, H.Port, H.Ports(), p, x => Maybe.bind(&2, H.Port, H.Ports(), H.Port.release(x), idle => H.Ports.release(rest, Tn.Tree.nat.add(~H.Port, ps, j, idle)))) == Some{qs} : Maybe<&2, H.Ports()>}):
  %Equal.sym(S.MP(), p, Some{H.Port.idle{1n+c}}, e) :
    S.Ex(H.Ports(), qs => {Maybe.bind(&2, H.Port, H.Ports(), _, x => Maybe.bind(&2, H.Port, H.Ports(), H.Port.release(x), idle => H.Ports.release(rest, Tn.Tree.nat.add(~H.Port, ps, j, idle)))) == Some{qs} : Maybe<&2, H.Ports()>})
  h

def frees.first(+ps: H.Ports(), +rest: List<&2, H.Pin>, +j: Nat, +a: Nat, +n: Nat, +e: {S.port(ps, j) == Some{H.Port.idle{1n+Nat.add(F.Ports.readers(ps, j), F.Pins.readers(rest, j))}} : S.MP()}, y: All(ps, Con{H.Pin{j, a, n, True{}}, rest}, owners(rest)),
  go: @+zs: H.Ports() -> All(zs, rest, owners(rest)) -> Frees(rest, zs)) -> Frees(Con{H.Pin{j, a, n, True{}}, rest}, ps):
  +c = Nat.add(F.Ports.readers(ps, j), F.Pins.readers(rest, j))
  frees.at(S.port(ps, j), rest, ps, j, c, e, go(Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}))(all.next(owners(rest), ps, rest, j, a, n, c, e, y)))

def frees(pins: List<&2, H.Pin>, +ps: H.Ports(), h: All(ps, pins, owners(pins))) -> Frees(pins, ps):
  match pins:
    case Nil{}:
      (ps, {==})
    case Con{H.Pin{+j, +a, +n, False{}}, +rest}:
      frees(rest, ps, all.skip(owners(rest), ps, rest, j, a, n, h))
    case Con{H.Pin{+j, +a, +n, True{}}, +rest}:
      (x, y) = h
      frees.first(ps, rest, j, a, n, owes.first(ps, rest, j, a, n, x), y, +zs => g => frees(rest, zs, g))

def all.start(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +qs: List<&2, H.Request>, os: List<&2, Nat>, +k: Nat, +pins: List<&2, H.Pin>, +runs: {S.port(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), k) == Some{H.Port.running{pins}} : S.MP()}) ->
  All(Tn.Tree.nat.add(~H.Port, S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), k, H.Port.idle{0n}), pins, os):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +more}:
      (owes.start(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), k, pins, o, runs, ports.count(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs, o)), all.start(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs, more, k, pins, runs))

def Stops(+ps: H.Ports(), +k: Nat) -> Data:
  S.Ex(H.Ports(), qs => {H.Ports.stop(ps, k) == Some{qs} : Maybe<&2, H.Ports()>})

def stops.at(+p: S.MP(), +ps: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, e: {p == Some{H.Port.running{pins}} : S.MP()}, h: Frees(pins, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}))) ->
  S.Ex(H.Ports(), qs => {Maybe.bind(&2, H.Port, H.Ports(), p, x => Maybe.bind(&2, List<&2, H.Pin>, H.Ports(), H.Port.pins(x), ys => H.Ports.release(ys, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n})))) == Some{qs} : Maybe<&2, H.Ports()>}):
  %Equal.sym(S.MP(), p, Some{H.Port.running{pins}}, e) :
    S.Ex(H.Ports(), qs => {Maybe.bind(&2, H.Port, H.Ports(), _, x => Maybe.bind(&2, List<&2, H.Pin>, H.Ports(), H.Port.pins(x), ys => H.Ports.release(ys, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n})))) == Some{qs} : Maybe<&2, H.Ports()>})
  h

# LEMMA 2b: the end of a slice frees each of its views, and never one that is free already
def stop.frees(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +qs: List<&2, H.Request>, +k: Nat, +pins: List<&2, H.Pin>, +runs: {S.port(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), k) == Some{H.Port.running{pins}} : S.MP()}) ->
  Stops(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), k):
  +ps = S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs))
  stops.at(S.port(ps, k), ps, k, pins, runs, frees(pins, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), all.start(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs, owners(pins), k, pins, runs)))

def launch.none(~X: Data, +p: S.MP(), +n: Nat, +k: Nat, i: Maybe<&2, H.InputImage>, step: Bool -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, e: {p == Some{H.Port.idle{1n+n}} : S.MP()}) -> {H.Port.launch(~X, k, p, i, step) == None{} : Maybe<&2, H.Launch<X>>}:
  %Equal.sym(S.MP(), p, Some{H.Port.idle{1n+n}}, e) : {H.Port.launch(~X, k, _, i, step) == None{} : Maybe<&2, H.Launch<X>>}
  {==}

# LEMMA 2c: no launch on a slot with a reader, whatever the input
def read.is_idle(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +qs: List<&2, H.Request>, +k: Nat, +n: Nat, i: Maybe<&2, H.InputImage>, step: Bool -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  r: {F.Ports.readers(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), k) == 1n+n : Nat}) ->
  {H.Port.launch(~X, k, S.port(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs)), k), i, step) == None{} : Maybe<&2, H.Launch<X>>}:
  +ps = S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs))
  launch.none(~X, S.port(ps, k), n, k, i, step, one.more(S.port(ps, k), n, (%r : F.Port.counts(S.port(ps, k), _); ports.count(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, qs, k))))

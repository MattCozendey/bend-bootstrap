# Drive: the blocks of a world that grows
# =======================================
#
# A world only gets new blocks, each with a larger number: so what it says of a number
# stays true.

import Base
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# Worlds
# ------

def grows.refl(-w: Dr.World) -> W.World.grows(w, w):
  Tuple{[], {==}}

def append.assoc(as: List<&2, Dr.Todo>, -bs: List<&2, Dr.Todo>, -cs: List<&2, Dr.Todo>) ->
  {List.append(&2, Dr.Todo, as, Te.append.of3(bs, cs)) == List.append(&2, Dr.Todo, Te.append.of3(as, bs), cs) : List<&2, Dr.Todo>}:
  match as:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(List<&2, Dr.Todo>, List.append(&2, Dr.Todo, tail, Te.append.of3(bs, cs)), List.append(&2, Dr.Todo, Te.append.of3(tail, bs), cs), append.assoc(tail, bs, cs)) : {head <> _ == List.append(&2, Dr.Todo, List.append(&2, Dr.Todo, head <> tail, bs), cs) : List<&2, Dr.Todo>}; {==}

def grows.trans(-a: Dr.World, -b: Dr.World, -c: Dr.World, h: W.World.grows(a, b), k: W.World.grows(b, c)) -> W.World.grows(a, c):
  (+p, e) = h
  (+q, f) = k
  -t1 = List.append(&2, Dr.Todo, q, W.World.todos(b))
  (Te.append.of3(q, p), (%append.assoc(q, p, W.World.todos(a)) : {W.World.todos(c) == _ : List<&2, Dr.Todo>}; Equal.trans(List<&2, Dr.Todo>, W.World.todos(c), t1, List.append(&2, Dr.Todo, q, List.append(&2, Dr.Todo, p, W.World.todos(a))), f, (%e : {t1 == List.append(&2, Dr.Todo, q, _) : List<&2, Dr.Todo>}; {==}))))

# Numbers
# -------

# the blocks have numbers below u
def find.less(td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +n: Nat, +t: Dr.Tpl, +d: K1.Yes(W.Todos.go_down(td, u, lo)), e: {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}) -> K1.Yes(Nat.is_lt(n, u)):
  match td:
    case Nil{}:
      K1.none.some(Dr.Tpl, K1.Yes(Nat.is_lt(n, u)), t, e)
    case Con{Dr.Todo{+v, +t2}, +rest}:
      %Equal.sym(Nat, u, 1n+v, K1.eq.nat(u, 1n+v, K1.and.l(Nat.is_eq(u, 1n+v), W.Todos.go_down(rest, v, lo), d))) : K1.Yes(Nat.is_lt(n, _))
      {\{True: e3 => q2 => ih2 => (%K1.eq.nat(v, n, q2) : K1.Yes(Nat.is_lt(_, 1n+v)); A.lt.next(v)); \{False: e3 => q2 => ih2 => K1.lt.succ(n, v, ih2(e3)); \{}}} : @b2: Bool -> @e3: {W.Todos.find.if(b2, t2, z => W.Todos.find(rest, n)) == Some{t} : Maybe<&2, Dr.Tpl>} -> @q2: {Nat.is_eq(v, n) == b2 : Bool} -> @ih2: (@e3: {W.Todos.find(rest, n) == Some{t} : Maybe<&2, Dr.Tpl>} -> K1.Yes(Nat.is_lt(n, v))) -> K1.Yes(Nat.is_lt(n, 1n+v))}(Nat.is_eq(v, n), e, {==}, e2 => find.less(rest, v, lo, n, t, K1.and.r(Nat.is_eq(u, 1n+v), W.Todos.go_down(rest, v, lo), d), e2))

# the block n of td is not one of the new ones
def find.append(new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +n: Nat, +t: Dr.Tpl, +d: K1.Yes(W.Todos.go_down(Te.append.of3(new, td), u, lo)), +e: {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  {W.Todos.find(Te.append.of3(new, td), n) == Some{t} : Maybe<&2, Dr.Tpl>}:
  match new:
    case Nil{}:
      e
    case Con{Dr.Todo{+v, +t2}, +rest}:
      +t1 = Te.append.of3(rest, td)
      +d2 = K1.and.r(Nat.is_eq(u, 1n+v), W.Todos.go_down(t1, v, lo), d)
      +ih = find.append(rest, td, v, lo, n, t, d2, e)
      %Equal.sym(Bool, Nat.is_eq(v, n), False{}, K1.not.back(n, v, find.less(t1, v, lo, n, t, d2, ih))) : {W.Todos.find.if(_, t2, z => W.Todos.find(t1, n)) == Some{t} : Maybe<&2, Dr.Tpl>}
      ih

# what w says of the number n stays true in w2, which has all blocks of w
def find.more(+w: Dr.World, +w2: Dr.World, +lo: Nat, +n: Nat, +t: Dr.Tpl, h: W.World.grows(w, w2), +d: W.Yes.go_down(w2, lo), +e: {W.find.todos(w, n) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  {W.find.todos(w2, n) == Some{t} : Maybe<&2, Dr.Tpl>}:
  Ki.sig.use(List<&2, Dr.Todo>, p => {W.World.todos(w2) == List.append(&2, Dr.Todo, p, W.World.todos(w)) : List<&2, Dr.Todo>}, {W.find.todos(w2, n) == Some{t} : Maybe<&2, Dr.Tpl>}, h,
    +p => +f => (%Equal.sym(List<&2, Dr.Todo>, W.World.todos(w2), List.append(&2, Dr.Todo, p, W.World.todos(w)), f) : {W.Todos.find(_, n) == Some{t} : Maybe<&2, Dr.Tpl>}; find.append(p, W.World.todos(w), Dr.World.count(w2), lo, n, t, (%f : K1.Yes(W.Todos.go_down(_, Dr.World.count(w2), lo)); d), e)))

# The blocks that E has
# ---------------------

def own.append(new: List<&2, Dr.Todo>, -td: List<&2, Dr.Todo>, -cx: Dr.Ctx, -E: D.Env, h: W.Todos.own(Te.append.of3(new, td), cx, E)) -> W.Todos.own(td, cx, E):
  match new:
    case Nil{}:
      h
    case Con{head, tail}:
      match head:
        case Dr.Todo{_, _}:
          match h:
            case Tuple{_, snd}:
              own.append(tail, td, cx, E, snd)

def own.less(-w: Dr.World, -w2: Dr.World, -cx: Dr.Ctx, -E: D.Env, h: W.World.grows(w, w2), k: W.Todos.own(W.World.todos(w2), cx, E)) -> W.Todos.own(W.World.todos(w), cx, E):
  (p, f) = h
  own.append(p, W.World.todos(w), cx, E, (%f : W.Todos.own(_, cx, E); k))

# the block n of td is one of E
def own.find(td: List<&2, Dr.Todo>, +n: Nat, -t: Dr.Tpl, -cx: Dr.Ctx, -E: D.Env, e: {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}, h: W.Todos.own(td, cx, E)) -> W.Own(E, Dr.Ctx.fn(cx, n), t):
  match td:
    case Nil{}:
      K1.none.some(Dr.Tpl, W.Own(E, Dr.Ctx.fn(cx, n), t), t, e)
    case Con{Dr.Todo{+v, +t2}, +rest}:
      (o, os) = h
      {\{True: e3 => q2 => k2 => (%K1.some.inj(Dr.Tpl, t2, t, e3) : W.Own(E, Dr.Ctx.fn(cx, n), _); %K1.eq.nat(v, n, q2) : W.Own(E, Dr.Ctx.fn(cx, _), t2); o); \{False: e3 => q2 => k2 => k2(e3); \{}}} : @b2: Bool -> @e3: {W.Todos.find.if(b2, t2, z => W.Todos.find(rest, n)) == Some{t} : Maybe<&2, Dr.Tpl>} -> @q2: {Nat.is_eq(v, n) == b2 : Bool} -> @k2: (@e3: {W.Todos.find(rest, n) == Some{t} : Maybe<&2, Dr.Tpl>} -> W.Own(E, Dr.Ctx.fn(cx, n), t)) -> W.Own(E, Dr.Ctx.fn(cx, n), t)}(Nat.is_eq(v, n), e, {==}, e2 => own.find(rest, n, t, cx, E, e2, os))

# Numbers
# -------

def nat.eq(m: Nat, n: Nat, h: R.True(Nat.is_eq(m, n))) -> {m == n : Nat}:
  match m:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+np:
          Empty.absurd({0n == 1n+np : Nat}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case 1n+mp:
      match n:
        case 0n:
          Empty.absurd({1n+mp == 0n : Nat}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+np:
          (%nat.eq(mp, np, h) : {1n+mp == 1n+_ : Nat}; {==})

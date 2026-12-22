# Drive: the blocks of a world that grows
# =======================================
#
# A world only gets new blocks, each with a larger number: so what it says of a number
# stays true.

import Base
import ../../Native/impl.bend as Nt
import ../../Naive/proofs/kit.bend as K
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
import ./code_kit.bend as Ki

# Worlds
# ------

def grows.refl(-w: Dr.World) -> W.World.grows(w, w):
  Tuple{[], {==}}

def append.assoc(as: List<&2, Dr.Todo>, -bs: List<&2, Dr.Todo>, -cs: List<&2, Dr.Todo>) ->
  {List.append(&2, Dr.Todo, as, List.append(&2, Dr.Todo, bs, cs)) == List.append(&2, Dr.Todo, List.append(&2, Dr.Todo, as, bs), cs) : List<&2, Dr.Todo>}:
  match as:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(List<&2, Dr.Todo>, List.append(&2, Dr.Todo, tail, List.append(&2, Dr.Todo, bs, cs)), List.append(&2, Dr.Todo, List.append(&2, Dr.Todo, tail, bs), cs), append.assoc(tail, bs, cs)) : {head <> _ == List.append(&2, Dr.Todo, List.append(&2, Dr.Todo, head <> tail, bs), cs) : List<&2, Dr.Todo>}; {==}

def append.trans(+p: List<&2, Dr.Todo>, +q: List<&2, Dr.Todo>, -a: List<&2, Dr.Todo>, -b: List<&2, Dr.Todo>, -c: List<&2, Dr.Todo>, h: {b == List.append(&2, Dr.Todo, p, a) : List<&2, Dr.Todo>}, k: {c == List.append(&2, Dr.Todo, q, b) : List<&2, Dr.Todo>}) ->
  {c == List.append(&2, Dr.Todo, List.append(&2, Dr.Todo, q, p), a) : List<&2, Dr.Todo>}:
  %append.assoc(q, p, a) :
    {c == _ : List<&2, Dr.Todo>}
  Equal.trans(List<&2, Dr.Todo>, c, List.append(&2, Dr.Todo, q, b), List.append(&2, Dr.Todo, q, List.append(&2, Dr.Todo, p, a)), k, (%h : {List.append(&2, Dr.Todo, q, b) == List.append(&2, Dr.Todo, q, _) : List<&2, Dr.Todo>}; {==}))

def grows.trans(-a: Dr.World, -b: Dr.World, -c: Dr.World, h: W.World.grows(a, b), k: W.World.grows(b, c)) -> W.World.grows(a, c):
  (+p, e) = h
  (+q, f) = k
  (List.append(&2, Dr.Todo, q, p), append.trans(p, q, W.World.todos(a), W.World.todos(b), W.World.todos(c), e, f))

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

def lt.up(m: Nat, n: Nat, h: R.True(Nat.is_lt(m, n))) -> R.True(Nat.is_lt(m, 1n+n)):
  match m:
    case 0n:
      {==}
    case 1n+mp:
      match n:
        case 0n:
          Empty.absurd(R.True(Nat.is_lt(1n+mp, 1n)), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+np:
          lt.up(mp, np, h)

def lt.self(n: Nat) -> R.True(Nat.is_lt(n, 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p)

def lt.not(m: Nat, n: Nat, h: R.True(Nat.is_lt(m, n))) -> {Nat.is_eq(n, m) == False{} : Bool}:
  match m:
    case 0n:
      match n:
        case 0n:
          Equal.sym(Bool, False{}, True{}, h)
        case 1n+np:
          {==}
    case 1n+mp:
      match n:
        case 0n:
          {==}
        case 1n+np:
          lt.not(mp, np, h)

# Blocks
# ------

def less.if(b: Bool, +v: Nat, +n: Nat, -t2: Dr.Tpl, -t: Dr.Tpl, -r: Maybe<&2, Dr.Tpl>, e: {W.Todos.find.if(b, t2, z => r) == Some{t} : Maybe<&2, Dr.Tpl>}, q: {Nat.is_eq(v, n) == b : Bool}, ih: @e: {r == Some{t} : Maybe<&2, Dr.Tpl>} -> R.True(Nat.is_lt(n, v))) ->
  R.True(Nat.is_lt(n, 1n+v)):
  match b:
    case True{}:
      %nat.eq(v, n, q) : R.True(Nat.is_lt(_, 1n+v))
      lt.self(v)
    case False{}:
      lt.up(n, v, ih(e))

# the blocks have numbers below u
def find.less(td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +n: Nat, +t: Dr.Tpl, +d: R.True(W.Todos.go_down(td, u, lo)), e: {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}) -> R.True(Nat.is_lt(n, u)):
  match td:
    case Nil{}:
      Ki.none.some(Dr.Tpl, R.True(Nat.is_lt(n, u)), t, e)
    case Con{Dr.Todo{+v, +t2}, +rest}:
      %Equal.sym(Nat, u, 1n+v, nat.eq(u, 1n+v, K.and.l(Nat.is_eq(u, 1n+v), W.Todos.go_down(rest, v, lo), d))) : R.True(Nat.is_lt(n, _))
      less.if(Nat.is_eq(v, n), v, n, t2, t, W.Todos.find(rest, n), e, {==}, e2 => find.less(rest, v, lo, n, t, K.and.r(Nat.is_eq(u, 1n+v), W.Todos.go_down(rest, v, lo), d), e2))

# the block n of td is not one of the new ones
def find.append(new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +n: Nat, +t: Dr.Tpl, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), +e: {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  {W.Todos.find(List.append(&2, Dr.Todo, new, td), n) == Some{t} : Maybe<&2, Dr.Tpl>}:
  match new:
    case Nil{}:
      e
    case Con{Dr.Todo{+v, +t2}, +rest}:
      +d2 = K.and.r(Nat.is_eq(u, 1n+v), W.Todos.go_down(List.append(&2, Dr.Todo, rest, td), v, lo), d)
      +ih = find.append(rest, td, v, lo, n, t, d2, e)
      %Equal.sym(Bool, Nat.is_eq(v, n), False{}, lt.not(n, v, find.less(List.append(&2, Dr.Todo, rest, td), v, lo, n, t, d2, ih))) : {W.Todos.find.if(_, t2, z => W.Todos.find(List.append(&2, Dr.Todo, rest, td), n)) == Some{t} : Maybe<&2, Dr.Tpl>}
      ih

def more.of(+p: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, -td2: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +n: Nat, +t: Dr.Tpl, +f: {td2 == List.append(&2, Dr.Todo, p, td) : List<&2, Dr.Todo>}, d: R.True(W.Todos.go_down(td2, u, lo)),
  e: {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}) -> {W.Todos.find(td2, n) == Some{t} : Maybe<&2, Dr.Tpl>}:
  %Equal.sym(List<&2, Dr.Todo>, td2, List.append(&2, Dr.Todo, p, td), f) : {W.Todos.find(_, n) == Some{t} : Maybe<&2, Dr.Tpl>}
  find.append(p, td, u, lo, n, t, (%f : R.True(W.Todos.go_down(_, u, lo)); d), e)

# the numbers of a world that says the truth go down to lo
def fits.down(w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      match f:
        case Tuple{fst, snd}:
          fst

# what w says of the number n stays true in w2, which has all blocks of w
def find.more(+w: Dr.World, +w2: Dr.World, +lo: Nat, +n: Nat, +t: Dr.Tpl, h: W.World.grows(w, w2), +d: R.True(W.Todos.go_down(W.World.todos(w2), Dr.World.count(w2), lo)), +e: {W.Todos.find(W.World.todos(w), n) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  {W.Todos.find(W.World.todos(w2), n) == Some{t} : Maybe<&2, Dr.Tpl>}:
  Ki.sig.use(List<&2, Dr.Todo>, p => {W.World.todos(w2) == List.append(&2, Dr.Todo, p, W.World.todos(w)) : List<&2, Dr.Todo>}, {W.Todos.find(W.World.todos(w2), n) == Some{t} : Maybe<&2, Dr.Tpl>}, h,
    p => f => more.of(p, W.World.todos(w), W.World.todos(w2), Dr.World.count(w2), lo, n, t, f, d, e))

# The blocks that E has
# ---------------------

def own.append(new: List<&2, Dr.Todo>, -td: List<&2, Dr.Todo>, -cx: Dr.Ctx, -E: D.Env, h: W.Todos.own(List.append(&2, Dr.Todo, new, td), cx, E)) -> W.Todos.own(td, cx, E):
  match new:
    case Nil{}:
      h
    case Con{head, tail}:
      match head:
        case Dr.Todo{u, t}:
          match h:
            case Tuple{fst, snd}:
              own.append(tail, td, cx, E, snd)

def own.less(-w: Dr.World, -w2: Dr.World, -cx: Dr.Ctx, -E: D.Env, h: W.World.grows(w, w2), k: W.Todos.own(W.World.todos(w2), cx, E)) -> W.Todos.own(W.World.todos(w), cx, E):
  (p, f) = h
  own.append(p, W.World.todos(w), cx, E, (%f : W.Todos.own(_, cx, E); k))

def own.if(b: Bool, +v: Nat, +n: Nat, -t2: Dr.Tpl, -t: Dr.Tpl, -r: Maybe<&2, Dr.Tpl>, -cx: Dr.Ctx, -E: D.Env, e: {W.Todos.find.if(b, t2, z => r) == Some{t} : Maybe<&2, Dr.Tpl>}, q: {Nat.is_eq(v, n) == b : Bool},
  o: W.Own(E, Dr.Ctx.fn(cx, v), t2), k: @e: {r == Some{t} : Maybe<&2, Dr.Tpl>} -> W.Own(E, Dr.Ctx.fn(cx, n), t)) -> W.Own(E, Dr.Ctx.fn(cx, n), t):
  match b:
    case True{}:
      %Ki.some.inj(Dr.Tpl, t2, t, e) : W.Own(E, Dr.Ctx.fn(cx, n), _)
      %nat.eq(v, n, q) : W.Own(E, Dr.Ctx.fn(cx, _), t2)
      o
    case False{}:
      k(e)

# the block n of td is one of E
def own.find(td: List<&2, Dr.Todo>, +n: Nat, -t: Dr.Tpl, -cx: Dr.Ctx, -E: D.Env, e: {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}, h: W.Todos.own(td, cx, E)) -> W.Own(E, Dr.Ctx.fn(cx, n), t):
  match td:
    case Nil{}:
      Ki.none.some(Dr.Tpl, W.Own(E, Dr.Ctx.fn(cx, n), t), t, e)
    case Con{Dr.Todo{+v, +t2}, +rest}:
      (o, os) = h
      own.if(Nat.is_eq(v, n), v, n, t2, t, W.Todos.find(rest, n), cx, E, e, {==}, o, e2 => own.find(rest, n, t, cx, E, e2, os))

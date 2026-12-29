# Drive proofs: shared Pick / dispatch combinators
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K

# Pick one arm where a Bool predicate holds; all other arms reduce to False{}
def Pick(hit: Bool, -b: Bool, -G: Type) -> Type:
  match hit:
    case True{}:
      @+t: {b == True{} : Bool} -> G
    case False{}:
      {b == False{} : Bool}

def pick(hit: Bool, -b: Bool, -G: Type, h: {b == True{} : Bool}, a: Pick(hit, b, G)) -> G:
  match hit:
    case True{}:
      a(h)
    case False{}:
      K.ff(G, (%a : {_ == True{} : Bool}; h))

# Pick one arm where a Maybe equals Some{w}; all other arms reduce to None{}
def PickM(hit: Bool, -A: Data, -m: Maybe<&2, A>, -w: A, -G: Type) -> Type:
  match hit:
    case True{}:
      @h: {m == Some{w} : Maybe<&2, A>} -> G
    case False{}:
      {m == None{} : Maybe<&2, A>}

def pick.m(hit: Bool, -A: Data, -m: Maybe<&2, A>, -w: A, -G: Type, h: {m == Some{w} : Maybe<&2, A>}, a: PickM(hit, A, m, w, G)) -> G:
  match hit:
    case True{}:
      a(h)
    case False{}:
      K.none.some(A, G, w, (%a : {_ == Some{w} : Maybe<&2, A>}; h))

# Pick one arm where a function f(v) differs from a default d(v); all other arms reduce to f(v) == d(v)
def PickF(hit: Bool, -R: Type, -x: R, -d: R, G: Type) -> Type:
  match hit:
    case True{}:
      G
    case False{}:
      {x == d : R}

def pick.f(hit: Bool, -R: Type, -x: R, -d: R, -G: R -> Type, hd: G(d), a: PickF(hit, R, x, d, G(x))) -> G(x):
  match hit:
    case True{}:
      a
    case False{}:
      %Equal.sym(R, x, d, a) : G(_)
      hd

# Single-hit Bool mask: returns False{} when hit is True{}, else b
def mask.b(hit: Bool, b: Bool) -> Bool:
  match hit:
    case True{}:
      False{}
    case False{}:
      b

def at.b.go(+idx: Nat, +k: Nat, b: Bool, eb: {Nat.is_eq(idx, k) == b : Bool},
  -pr_x: Bool, -G: Type, -Hit: Nat -> Type,
  h: {pr_x == True{} : Bool},
  ec: {mask.b(Nat.is_eq(idx, k), pr_x) == False{} : Bool},
  hit: Hit(idx),
  use: Hit(k) -> {pr_x == True{} : Bool} -> G) -> G:
  match b:
    case True{}:
      use((%K.eq.nat(idx, k, eb) : Hit(_); hit), h)
    case False{}:
      e1 = {(%eb : {mask.b(_, pr_x) == False{} : Bool}; ec) : {pr_x == False{} : Bool}}
      K.ff(G, (%e1 : {_ == True{} : Bool}; h))

def at.b(+idx: Nat, +k: Nat, -pr_x: Bool, -G: Type, -Hit: Nat -> Type,
  h: {pr_x == True{} : Bool},
  ec: {mask.b(Nat.is_eq(idx, k), pr_x) == False{} : Bool},
  hit: Hit(idx),
  use: Hit(k) -> {pr_x == True{} : Bool} -> G) -> G:
  at.b.go(idx, k, Nat.is_eq(idx, k), {==}, pr_x, G, Hit, h, ec, hit, use)

# Single-hit function mask: returns d when hit is True{}, else x
def mask.f(hit: Bool, -R: Type, x: R, d: R) -> R:
  match hit:
    case True{}:
      d
    case False{}:
      x

def at.f.go(+idx: Nat, +k: Nat, b: Bool, eb: {Nat.is_eq(idx, k) == b : Bool},
  -R: Type, -x: R, -d: R, -G: R -> Type, -Hit: Nat -> Type,
  hd: G(d),
  ec: {mask.f(Nat.is_eq(idx, k), R, x, d) == d : R},
  hit: Hit(idx),
  use: Hit(k) -> G(x)) -> G(x):
  match b:
    case True{}:
      use((%K.eq.nat(idx, k, eb) : Hit(_); hit))
    case False{}:
      e1 = {(%eb : {mask.f(_, R, x, d) == d : R}; ec) : {x == d : R}}
      %Equal.sym(R, x, d, e1) : G(_)
      hd

def at.f(+idx: Nat, +k: Nat, -R: Type, -x: R, -d: R, -G: R -> Type, -Hit: Nat -> Type,
  hd: G(d),
  ec: {mask.f(Nat.is_eq(idx, k), R, x, d) == d : R},
  hit: Hit(idx),
  use: Hit(k) -> G(x)) -> G(x):
  at.f.go(idx, k, Nat.is_eq(idx, k), {==}, R, x, d, G, Hit, hd, ec, hit, use)

def at.f2.go(+i0: Nat, +i1: Nat, +k: Nat, b0: Bool, eb0: {Nat.is_eq(i0, k) == b0 : Bool},
  b1: Bool, eb1: {Nat.is_eq(i1, k) == b1 : Bool},
  -R: Type, -x: R, -d: R, -G: R -> Type, -Hit: Nat -> Type,
  hd: G(d),
  ec: {mask.f(Bool.or(Nat.is_eq(i0, k), Nat.is_eq(i1, k)), R, x, d) == d : R},
  h0: Hit(i0), h1: Hit(i1),
  use: Hit(k) -> G(x)) -> G(x):
  match b0:
    case True{}:
      use((%K.eq.nat(i0, k, eb0) : Hit(_); h0))
    case False{}:
      match b1:
        case True{}:
          use((%K.eq.nat(i1, k, eb1) : Hit(_); h1))
        case False{}:
          e1 = {(%eb0 : {mask.f(Bool.or(_, Nat.is_eq(i1, k)), R, x, d) == d : R}; ec) : {mask.f(Nat.is_eq(i1, k), R, x, d) == d : R}}
          e2 = {(%eb1 : {mask.f(_, R, x, d) == d : R}; e1) : {x == d : R}}
          %Equal.sym(R, x, d, e2) : G(_)
          hd

def at.f2(+i0: Nat, +i1: Nat, +k: Nat, -R: Type, -x: R, -d: R, -G: R -> Type, -Hit: Nat -> Type,
  hd: G(d),
  ec: {mask.f(Bool.or(Nat.is_eq(i0, k), Nat.is_eq(i1, k)), R, x, d) == d : R},
  h0: Hit(i0), h1: Hit(i1),
  use: Hit(k) -> G(x)) -> G(x):
  at.f2.go(i0, i1, k, Nat.is_eq(i0, k), {==}, Nat.is_eq(i1, k), {==}, R, x, d, G, Hit, hd, ec, h0, h1, use)

# Single-hit Nat literal function dispatch (for match n: case K: ...; case _: ...)
def nat.def_f(k: Nat, -R: Type, d: Nat -> R) -> Nat -> R:
  match k:
    case 0n: \{Zero: d(0n); \{Succ: +p => d(1n+p); \{}}}
    case 1n+k1: \{Zero: d(0n); \{Succ: +p => nat.def_f(k1, R, x => d(1n+x))(p); \{}}}

def nat.mask_f(k: Nat, -R: Type, f: Nat -> R, d: Nat -> R) -> Nat -> R:
  match k:
    case 0n: \{Zero: d(0n); \{Succ: +p => f(1n+p); \{}}}
    case 1n+k1: \{Zero: f(0n); \{Succ: +p => nat.mask_f(k1, R, x => f(1n+x), x => d(1n+x))(p); \{}}}

def nat.at.f(k: Nat, -R: Type, n: Nat, -f: Nat -> R, -d: Nat -> R, -G: Nat -> R -> Type,
  hd: @+m: Nat -> G(m, d(m)),
  e: {nat.mask_f(k, R, f, d) == nat.def_f(k, R, d) : Nat -> R},
  h: G(k, f(k))) -> G(n, f(n)):
  match k n:
    case 0n 0n: h
    case 0n 1n+(+p):
      %Equal.sym(R, f(1n+p), d(1n+p), Equal.cong(Nat -> R, R, g => g(1n+p), nat.mask_f(0n, R, f, d), nat.def_f(0n, R, d), e)) : G(1n+p, _)
      hd(1n+p)
    case 1n+(+k1) 0n:
      %Equal.sym(R, f(0n), d(0n), Equal.cong(Nat -> R, R, g => g(0n), nat.mask_f(1n+k1, R, f, d), nat.def_f(1n+k1, R, d), e)) : G(0n, _)
      hd(0n)
    case 1n+(+k1) 1n+(+p):
      nat.at.f(k1, R, p, x => f(1n+x), x => d(1n+x), x => r => G(1n+x, r), m => hd(1n+m),
        Equal.cong(Nat -> R, Nat -> R, g => x => g(1n+x), nat.mask_f(1n+k1, R, f, d), nat.def_f(1n+k1, R, d), e), h)

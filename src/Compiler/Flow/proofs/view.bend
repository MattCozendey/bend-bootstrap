# Flow proofs: structural views and eliminators for Flow IR
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../impl.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/view_pick.bend as P
import ../../../Shared/proofs/nums.bend as Nu

# Single-hit predicate dispatch on Fl.Val (13 constructors)
# 0:lab 1:rfl 2:opq 3:tup 4:ctor 5:nat 6:u32 7:word 8:odd 9:fun 10:exp 11:nil 12:con

def val.sees(-R: Type, -d: Fl.Val -> R) -> Fl.Val -> R -> Type:
  P.cases(Fl.Val -> R -> Type,
    \{Fl.Val.lab: k => P.Mark(R, d(Fl.Val.lab{k})); \{Fl.Val.rfl: P.Mark(R, d(Fl.Val.rfl{})); \{Fl.Val.opq: P.Mark(R, d(Fl.Val.opq{}));
    \{Fl.Val.tup: q => a => b => P.Mark(R, d(Fl.Val.tup{q, a, b})); \{Fl.Val.ctor: k => vs => P.Mark(R, d(Fl.Val.ctor{k, vs}));
    \{Fl.Val.nat: n => P.Mark(R, d(Fl.Val.nat{n})); \{Fl.Val.u32: \{U32: w => P.Mark(R, d(Fl.Val.u32{U32{w}})); \{}};
    \{Fl.Val.word: n => w => P.Mark(R, d(Fl.Val.word{n, w})); \{Fl.Val.odd: k => P.Mark(R, d(Fl.Val.odd{k}));
    \{Fl.Val.fun: f => vs => P.Mark(R, d(Fl.Val.fun{f, vs})); \{Fl.Val.exp: f => vs => P.Mark(R, d(Fl.Val.exp{f, vs}));
    \{Fl.Val.nil: P.Mark(R, d(Fl.Val.nil{})); \{Fl.Val.con: a => b => P.Mark(R, d(Fl.Val.con{a, b})); \{}}}}}}}}}}}}}})

def val.no() -> Fl.Val -> Bool:
  \{Fl.Val.lab: k => False{}; \{Fl.Val.rfl: False{}; \{Fl.Val.opq: False{};
  \{Fl.Val.tup: q => a => b => False{}; \{Fl.Val.ctor: k => vs => False{};
  \{Fl.Val.nat: n => False{}; \{Fl.Val.u32: \{U32: w => False{}; \{}};
  \{Fl.Val.word: n => w => False{}; \{Fl.Val.odd: k => False{};
  \{Fl.Val.fun: f => vs => False{}; \{Fl.Val.exp: f => vs => False{};
  \{Fl.Val.nil: False{}; \{Fl.Val.con: a => b => False{}; \{}}}}}}}}}}}}}}

def val.mask(+idx: Nat, pr: Fl.Val -> Bool) -> Fl.Val -> Bool:
  \{Fl.Val.lab: k => P.mask.b(Nat.is_eq(idx, 0n), pr(Fl.Val.lab{k}));
  \{Fl.Val.rfl: P.mask.b(Nat.is_eq(idx, 1n), pr(Fl.Val.rfl{}));
  \{Fl.Val.opq: P.mask.b(Nat.is_eq(idx, 2n), pr(Fl.Val.opq{}));
  \{Fl.Val.tup: q => a => b => P.mask.b(Nat.is_eq(idx, 3n), pr(Fl.Val.tup{q, a, b}));
  \{Fl.Val.ctor: k => vs => P.mask.b(Nat.is_eq(idx, 4n), pr(Fl.Val.ctor{k, vs}));
  \{Fl.Val.nat: n => P.mask.b(Nat.is_eq(idx, 5n), pr(Fl.Val.nat{n}));
  \{Fl.Val.u32: \{U32: w => P.mask.b(Nat.is_eq(idx, 6n), pr(Fl.Val.u32{U32{w}})); \{}};
  \{Fl.Val.word: n => w => P.mask.b(Nat.is_eq(idx, 7n), pr(Fl.Val.word{n, w}));
  \{Fl.Val.odd: k => P.mask.b(Nat.is_eq(idx, 8n), pr(Fl.Val.odd{k}));
  \{Fl.Val.fun: f => vs => P.mask.b(Nat.is_eq(idx, 9n), pr(Fl.Val.fun{f, vs}));
  \{Fl.Val.exp: f => vs => P.mask.b(Nat.is_eq(idx, 10n), pr(Fl.Val.exp{f, vs}));
  \{Fl.Val.nil: P.mask.b(Nat.is_eq(idx, 11n), pr(Fl.Val.nil{}));
  \{Fl.Val.con: a => b => P.mask.b(Nat.is_eq(idx, 12n), pr(Fl.Val.con{a, b})); \{}}}}}}}}}}}}}}

def Val.Hit(idx: Nat, -pr: Fl.Val -> Bool, -G: Fl.Val -> Type) -> Type:
  match idx:
    case 0n: @+k: List<&2, Word(8n)> -> {pr(Fl.Val.lab{k}) == True{} : Bool} -> G(Fl.Val.lab{k})
    case 1n: {pr(Fl.Val.rfl{}) == True{} : Bool} -> G(Fl.Val.rfl{})
    case 2n: {pr(Fl.Val.opq{}) == True{} : Bool} -> G(Fl.Val.opq{})
    case 3n: @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> {pr(Fl.Val.tup{q, a, b}) == True{} : Bool} -> G(Fl.Val.tup{q, a, b})
    case 4n: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> {pr(Fl.Val.ctor{k, vs}) == True{} : Bool} -> G(Fl.Val.ctor{k, vs})
    case 5n: @+n: Nat -> {pr(Fl.Val.nat{n}) == True{} : Bool} -> G(Fl.Val.nat{n})
    case 6n: @+x: U32 -> {pr(Fl.Val.u32{x}) == True{} : Bool} -> G(Fl.Val.u32{x})
    case 7n: @+n: Nat -> @+w: Word(n) -> {pr(Fl.Val.word{n, w}) == True{} : Bool} -> G(Fl.Val.word{n, w})
    case 8n: @+k: List<&2, Word(8n)> -> {pr(Fl.Val.odd{k}) == True{} : Bool} -> G(Fl.Val.odd{k})
    case 9n: @+f: Nt.Fn -> @+vs: Fl.Val -> {pr(Fl.Val.fun{f, vs}) == True{} : Bool} -> G(Fl.Val.fun{f, vs})
    case 10n: @+f: Nt.Fn -> @+vs: Fl.Val -> {pr(Fl.Val.exp{f, vs}) == True{} : Bool} -> G(Fl.Val.exp{f, vs})
    case 11n: {pr(Fl.Val.nil{}) == True{} : Bool} -> G(Fl.Val.nil{})
    case 12n: @+a: Fl.Val -> @+b: Fl.Val -> {pr(Fl.Val.con{a, b}) == True{} : Bool} -> G(Fl.Val.con{a, b})
    case _: Unit

def val.at(+idx: Nat, v: Fl.Val, -pr: Fl.Val -> Bool, -G: Fl.Val -> Type,
  h: {pr(v) == True{} : Bool},
  e: {val.sees(Bool, val.mask(idx, pr)) == val.sees(Bool, val.no()) : Fl.Val -> Bool -> Type},
  hit: Val.Hit(idx, pr, G)) -> G(v):
  match v:
    case Fl.Val.lab{+k}:
      P.at.b(idx, 0n, pr(Fl.Val.lab{k}), G(Fl.Val.lab{k}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.lab{k}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(k, h0))
    case Fl.Val.rfl{}:
      P.at.b(idx, 1n, pr(Fl.Val.rfl{}), G(Fl.Val.rfl{}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.rfl{}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Fl.Val.opq{}:
      P.at.b(idx, 2n, pr(Fl.Val.opq{}), G(Fl.Val.opq{}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.opq{}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Fl.Val.tup{+q, +a, +b}:
      P.at.b(idx, 3n, pr(Fl.Val.tup{q, a, b}), G(Fl.Val.tup{q, a, b}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.tup{q, a, b}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(q, a, b, h0))
    case Fl.Val.ctor{+k, +vs}:
      P.at.b(idx, 4n, pr(Fl.Val.ctor{k, vs}), G(Fl.Val.ctor{k, vs}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.ctor{k, vs}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(k, vs, h0))
    case Fl.Val.nat{+n}:
      P.at.b(idx, 5n, pr(Fl.Val.nat{n}), G(Fl.Val.nat{n}), n0 => Val.Hit(n0, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.nat{n}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(n, h0))
    case Fl.Val.u32{U32{+w}}:
      P.at.b(idx, 6n, pr(Fl.Val.u32{U32{w}}), G(Fl.Val.u32{U32{w}}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.u32{U32{w}}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(U32{w}, h0))
    case Fl.Val.word{+n, +w}:
      P.at.b(idx, 7n, pr(Fl.Val.word{n, w}), G(Fl.Val.word{n, w}), n0 => Val.Hit(n0, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.word{n, w}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(n, w, h0))
    case Fl.Val.odd{+k}:
      P.at.b(idx, 8n, pr(Fl.Val.odd{k}), G(Fl.Val.odd{k}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.odd{k}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(k, h0))
    case Fl.Val.fun{+fn, +vs}:
      P.at.b(idx, 9n, pr(Fl.Val.fun{fn, vs}), G(Fl.Val.fun{fn, vs}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.fun{fn, vs}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(fn, vs, h0))
    case Fl.Val.exp{+fn, +vs}:
      P.at.b(idx, 10n, pr(Fl.Val.exp{fn, vs}), G(Fl.Val.exp{fn, vs}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.exp{fn, vs}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(fn, vs, h0))
    case Fl.Val.nil{}:
      P.at.b(idx, 11n, pr(Fl.Val.nil{}), G(Fl.Val.nil{}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.nil{}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Fl.Val.con{+a, +b}:
      P.at.b(idx, 12n, pr(Fl.Val.con{a, b}), G(Fl.Val.con{a, b}), n => Val.Hit(n, pr, G), h, P.point(Fl.Val, Bool, Fl.Val.con{a, b}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(a, b, h0))

# Single-hit function dispatch on Fl.Val (13 constructors)

def val.def_f(-R: Type, d: Fl.Val -> R) -> Fl.Val -> R:
  \{Fl.Val.lab: k => d(Fl.Val.lab{k}); \{Fl.Val.rfl: d(Fl.Val.rfl{}); \{Fl.Val.opq: d(Fl.Val.opq{});
  \{Fl.Val.tup: q => a => b => d(Fl.Val.tup{q, a, b}); \{Fl.Val.ctor: k => vs => d(Fl.Val.ctor{k, vs});
  \{Fl.Val.nat: n => d(Fl.Val.nat{n}); \{Fl.Val.u32: \{U32: w => d(Fl.Val.u32{U32{w}}); \{}};
  \{Fl.Val.word: n => w => d(Fl.Val.word{n, w}); \{Fl.Val.odd: k => d(Fl.Val.odd{k});
  \{Fl.Val.fun: f => vs => d(Fl.Val.fun{f, vs}); \{Fl.Val.exp: f => vs => d(Fl.Val.exp{f, vs});
  \{Fl.Val.nil: d(Fl.Val.nil{}); \{Fl.Val.con: a => b => d(Fl.Val.con{a, b}); \{}}}}}}}}}}}}}}

def val.mask_f(+idx: Nat, -R: Type, f: Fl.Val -> R, d: Fl.Val -> R) -> Fl.Val -> R:
  \{Fl.Val.lab: +k => P.mask.f(Nat.is_eq(idx, 0n), R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}));
  \{Fl.Val.rfl: P.mask.f(Nat.is_eq(idx, 1n), R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}));
  \{Fl.Val.opq: P.mask.f(Nat.is_eq(idx, 2n), R, f(Fl.Val.opq{}), d(Fl.Val.opq{}));
  \{Fl.Val.tup: +q => +a => +b => P.mask.f(Nat.is_eq(idx, 3n), R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}));
  \{Fl.Val.ctor: +k => +vs => P.mask.f(Nat.is_eq(idx, 4n), R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}));
  \{Fl.Val.nat: +n => P.mask.f(Nat.is_eq(idx, 5n), R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}));
  \{Fl.Val.u32: \{U32: +w => P.mask.f(Nat.is_eq(idx, 6n), R, f(Fl.Val.u32{U32{w}}), d(Fl.Val.u32{U32{w}})); \{}};
  \{Fl.Val.word: +n => +w => P.mask.f(Nat.is_eq(idx, 7n), R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}));
  \{Fl.Val.odd: +k => P.mask.f(Nat.is_eq(idx, 8n), R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}));
  \{Fl.Val.fun: +fn => +vs => P.mask.f(Nat.is_eq(idx, 9n), R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}));
  \{Fl.Val.exp: +fn => +vs => P.mask.f(Nat.is_eq(idx, 10n), R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}));
  \{Fl.Val.nil: P.mask.f(Nat.is_eq(idx, 11n), R, f(Fl.Val.nil{}), d(Fl.Val.nil{}));
  \{Fl.Val.con: +a => +b => P.mask.f(Nat.is_eq(idx, 12n), R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b})); \{}}}}}}}}}}}}}}

def Val.HitF(idx: Nat, -R: Type, f: Fl.Val -> R, G: Fl.Val -> R -> Type) -> Type:
  match idx:
    case 0n: @+k: List<&2, Word(8n)> -> G(Fl.Val.lab{k}, P.applied(Fl.Val, R, f, Fl.Val.lab{k}))
    case 1n: G(Fl.Val.rfl{}, P.applied(Fl.Val, R, f, Fl.Val.rfl{}))
    case 2n: G(Fl.Val.opq{}, P.applied(Fl.Val, R, f, Fl.Val.opq{}))
    case 3n: @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.tup{q, a, b}, P.applied(Fl.Val, R, f, Fl.Val.tup{q, a, b}))
    case 4n: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> G(Fl.Val.ctor{k, vs}, P.applied(Fl.Val, R, f, Fl.Val.ctor{k, vs}))
    case 5n: @+n: Nat -> G(Fl.Val.nat{n}, P.applied(Fl.Val, R, f, Fl.Val.nat{n}))
    case 6n: @+x: U32 -> G(Fl.Val.u32{x}, P.applied(Fl.Val, R, f, Fl.Val.u32{x}))
    case 7n: @+n: Nat -> @+w: Word(n) -> G(Fl.Val.word{n, w}, P.applied(Fl.Val, R, f, Fl.Val.word{n, w}))
    case 8n: @+k: List<&2, Word(8n)> -> G(Fl.Val.odd{k}, P.applied(Fl.Val, R, f, Fl.Val.odd{k}))
    case 9n: @+fn: Nt.Fn -> @+vs: Fl.Val -> G(Fl.Val.fun{fn, vs}, P.applied(Fl.Val, R, f, Fl.Val.fun{fn, vs}))
    case 10n: @+fn: Nt.Fn -> @+vs: Fl.Val -> G(Fl.Val.exp{fn, vs}, P.applied(Fl.Val, R, f, Fl.Val.exp{fn, vs}))
    case 11n: G(Fl.Val.nil{}, P.applied(Fl.Val, R, f, Fl.Val.nil{}))
    case 12n: @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.con{a, b}, P.applied(Fl.Val, R, f, Fl.Val.con{a, b}))
    case _: Unit

def val.at.f(+idx: Nat, -R: Type, v: Fl.Val, -f: Fl.Val -> R, -d: Fl.Val -> R, -G: Fl.Val -> R -> Type,
  hd: @+x: Fl.Val -> G(x, d(x)),
  e: {val.sees(R, val.mask_f(idx, R, f, d)) == val.sees(R, val.def_f(R, d)) : Fl.Val -> R -> Type},
  hit: Val.HitF(idx, R, f, G)) -> G(v, f(v)):
  match v:
    case Fl.Val.lab{+k}:
      P.at.f(idx, 0n, R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), r => G(Fl.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.lab{k}), P.point(Fl.Val, R, Fl.Val.lab{k}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.lab{k}), {==}), hit, h => h(k))
    case Fl.Val.rfl{}:
      P.at.f(idx, 1n, R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), r => G(Fl.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.rfl{}), P.point(Fl.Val, R, Fl.Val.rfl{}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.rfl{}), {==}), hit, h => h)
    case Fl.Val.opq{}:
      P.at.f(idx, 2n, R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), r => G(Fl.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.opq{}), P.point(Fl.Val, R, Fl.Val.opq{}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.opq{}), {==}), hit, h => h)
    case Fl.Val.tup{+q, +a, +b}:
      P.at.f(idx, 3n, R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), r => G(Fl.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.tup{q, a, b}), P.point(Fl.Val, R, Fl.Val.tup{q, a, b}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.tup{q, a, b}), {==}), hit, h => h(q, a, b))
    case Fl.Val.ctor{+k, +vs}:
      P.at.f(idx, 4n, R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), r => G(Fl.Val.ctor{k, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.ctor{k, vs}), P.point(Fl.Val, R, Fl.Val.ctor{k, vs}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.ctor{k, vs}), {==}), hit, h => h(k, vs))
    case Fl.Val.nat{+n}:
      P.at.f(idx, 5n, R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), r => G(Fl.Val.nat{n}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.nat{n}), P.point(Fl.Val, R, Fl.Val.nat{n}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.nat{n}), {==}), hit, h => h(n))
    case Fl.Val.u32{U32{+w}}:
      P.at.f(idx, 6n, R, f(Fl.Val.u32{U32{w}}), d(Fl.Val.u32{U32{w}}), r => G(Fl.Val.u32{U32{w}}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.u32{U32{w}}), P.point(Fl.Val, R, Fl.Val.u32{U32{w}}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.u32{U32{w}}), {==}), hit, h => h(U32{w}))
    case Fl.Val.word{+n, +w}:
      P.at.f(idx, 7n, R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), r => G(Fl.Val.word{n, w}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.word{n, w}), P.point(Fl.Val, R, Fl.Val.word{n, w}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.word{n, w}), {==}), hit, h => h(n, w))
    case Fl.Val.odd{+k}:
      P.at.f(idx, 8n, R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), r => G(Fl.Val.odd{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.odd{k}), P.point(Fl.Val, R, Fl.Val.odd{k}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.odd{k}), {==}), hit, h => h(k))
    case Fl.Val.fun{+fn, +vs}:
      P.at.f(idx, 9n, R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), r => G(Fl.Val.fun{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.fun{fn, vs}), P.point(Fl.Val, R, Fl.Val.fun{fn, vs}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.fun{fn, vs}), {==}), hit, h => h(fn, vs))
    case Fl.Val.exp{+fn, +vs}:
      P.at.f(idx, 10n, R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), r => G(Fl.Val.exp{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.exp{fn, vs}), P.point(Fl.Val, R, Fl.Val.exp{fn, vs}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.exp{fn, vs}), {==}), hit, h => h(fn, vs))
    case Fl.Val.nil{}:
      P.at.f(idx, 11n, R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), r => G(Fl.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.nil{}), P.point(Fl.Val, R, Fl.Val.nil{}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.nil{}), {==}), hit, h => h)
    case Fl.Val.con{+a, +b}:
      P.at.f(idx, 12n, R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), r => G(Fl.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.con{a, b}), P.point(Fl.Val, R, Fl.Val.con{a, b}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.con{a, b}), {==}), hit, h => h(a, b))

def val.eq(-R: Type, v: Fl.Val, -f: Fl.Val -> R, -g: Fl.Val -> R,
  e: {val.sees(R, val.def_f(R, f)) == val.sees(R, val.def_f(R, g)) : Fl.Val -> R -> Type}) -> {f(v) == g(v) : R}:
  val.at.f(13n, R, v, f, g, x => y => {y == g(x) : R}, _ => {==}, e, Unit{})


# Two-hit function dispatch on Fl.Val (13 constructors)
def val.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Fl.Val -> R, d: Fl.Val -> R) -> Fl.Val -> R:
  \{Fl.Val.lab: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}));
  \{Fl.Val.rfl: P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}));
  \{Fl.Val.opq: P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Fl.Val.opq{}), d(Fl.Val.opq{}));
  \{Fl.Val.tup: +q => +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}));
  \{Fl.Val.ctor: +k => +vs => P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}));
  \{Fl.Val.nat: +n => P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}));
  \{Fl.Val.u32: \{U32: +w => P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Fl.Val.u32{U32{w}}), d(Fl.Val.u32{U32{w}})); \{}};
  \{Fl.Val.word: +n => +w => P.mask.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}));
  \{Fl.Val.odd: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}));
  \{Fl.Val.fun: +fn => +vs => P.mask.f(Bool.or(Nat.is_eq(i0, 9n), Nat.is_eq(i1, 9n)), R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}));
  \{Fl.Val.exp: +fn => +vs => P.mask.f(Bool.or(Nat.is_eq(i0, 10n), Nat.is_eq(i1, 10n)), R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}));
  \{Fl.Val.nil: P.mask.f(Bool.or(Nat.is_eq(i0, 11n), Nat.is_eq(i1, 11n)), R, f(Fl.Val.nil{}), d(Fl.Val.nil{}));
  \{Fl.Val.con: +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 12n), Nat.is_eq(i1, 12n)), R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b})); \{}}}}}}}}}}}}}}

def val.at.f2(+i0: Nat, +i1: Nat, -R: Type, v: Fl.Val, -f: Fl.Val -> R, -d: Fl.Val -> R, -G: Fl.Val -> R -> Type,
  hd: @+x: Fl.Val -> G(x, d(x)),
  e: {val.sees(R, val.mask_f2(i0, i1, R, f, d)) == val.sees(R, val.def_f(R, d)) : Fl.Val -> R -> Type},
  h0: Val.HitF(i0, R, f, G),
  h1: Val.HitF(i1, R, f, G)) -> G(v, f(v)):
  match v:
    case Fl.Val.lab{+k}:
      P.at.f2(i0, i1, 0n, R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), r => G(Fl.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.lab{k}), P.point(Fl.Val, R, Fl.Val.lab{k}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.lab{k}), {==}), h0, h1, h => h(k))
    case Fl.Val.rfl{}:
      P.at.f2(i0, i1, 1n, R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), r => G(Fl.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.rfl{}), P.point(Fl.Val, R, Fl.Val.rfl{}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.rfl{}), {==}), h0, h1, h => h)
    case Fl.Val.opq{}:
      P.at.f2(i0, i1, 2n, R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), r => G(Fl.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.opq{}), P.point(Fl.Val, R, Fl.Val.opq{}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.opq{}), {==}), h0, h1, h => h)
    case Fl.Val.tup{+q, +a, +b}:
      P.at.f2(i0, i1, 3n, R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), r => G(Fl.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.tup{q, a, b}), P.point(Fl.Val, R, Fl.Val.tup{q, a, b}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.tup{q, a, b}), {==}), h0, h1, h => h(q, a, b))
    case Fl.Val.ctor{+k, +vs}:
      P.at.f2(i0, i1, 4n, R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), r => G(Fl.Val.ctor{k, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.ctor{k, vs}), P.point(Fl.Val, R, Fl.Val.ctor{k, vs}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.ctor{k, vs}), {==}), h0, h1, h => h(k, vs))
    case Fl.Val.nat{+n}:
      P.at.f2(i0, i1, 5n, R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), r => G(Fl.Val.nat{n}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.nat{n}), P.point(Fl.Val, R, Fl.Val.nat{n}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.nat{n}), {==}), h0, h1, h => h(n))
    case Fl.Val.u32{U32{+w}}:
      P.at.f2(i0, i1, 6n, R, f(Fl.Val.u32{U32{w}}), d(Fl.Val.u32{U32{w}}), r => G(Fl.Val.u32{U32{w}}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.u32{U32{w}}), P.point(Fl.Val, R, Fl.Val.u32{U32{w}}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.u32{U32{w}}), {==}), h0, h1, h => h(U32{w}))
    case Fl.Val.word{+n, +w}:
      P.at.f2(i0, i1, 7n, R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), r => G(Fl.Val.word{n, w}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.word{n, w}), P.point(Fl.Val, R, Fl.Val.word{n, w}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.word{n, w}), {==}), h0, h1, h => h(n, w))
    case Fl.Val.odd{+k}:
      P.at.f2(i0, i1, 8n, R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), r => G(Fl.Val.odd{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.odd{k}), P.point(Fl.Val, R, Fl.Val.odd{k}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.odd{k}), {==}), h0, h1, h => h(k))
    case Fl.Val.fun{+fn, +vs}:
      P.at.f2(i0, i1, 9n, R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), r => G(Fl.Val.fun{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.fun{fn, vs}), P.point(Fl.Val, R, Fl.Val.fun{fn, vs}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.fun{fn, vs}), {==}), h0, h1, h => h(fn, vs))
    case Fl.Val.exp{+fn, +vs}:
      P.at.f2(i0, i1, 10n, R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), r => G(Fl.Val.exp{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.exp{fn, vs}), P.point(Fl.Val, R, Fl.Val.exp{fn, vs}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.exp{fn, vs}), {==}), h0, h1, h => h(fn, vs))
    case Fl.Val.nil{}:
      P.at.f2(i0, i1, 11n, R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), r => G(Fl.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.nil{}), P.point(Fl.Val, R, Fl.Val.nil{}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.nil{}), {==}), h0, h1, h => h)
    case Fl.Val.con{+a, +b}:
      P.at.f2(i0, i1, 12n, R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), r => G(Fl.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.con{a, b}), P.point(Fl.Val, R, Fl.Val.con{a, b}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.con{a, b}), {==}), h0, h1, h => h(a, b))

# Derived predicate & Maybe eliminators on Fl.Val (built on val.at.f / val.at.f2)

def val.at2(+i0: Nat, +i1: Nat, v: Fl.Val, -pr: Fl.Val -> Bool, -G: Fl.Val -> Type,
  +h: {pr(v) == True{} : Bool},
  e: {val.sees(Bool, val.mask_f2(i0, i1, Bool, pr, _ => False{})) == val.sees(Bool, val.def_f(Bool, _ => False{})) : Fl.Val -> Bool -> Type},
  h0: Val.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Val.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(v):
  val.at.f2(i0, i1, Bool, v, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def val.list_elim(v: Fl.Val, -pr: Fl.Val -> Bool, -G: Fl.Val -> Type,
  +h: {pr(v) == True{} : Bool},
  e: {val.sees(Bool, val.mask_f2(11n, 12n, Bool, pr, _ => False{})) == val.sees(Bool, val.def_f(Bool, _ => False{})) : Fl.Val -> Bool -> Type},
  h_nil: @+e0: {pr(Fl.Val.nil{}) == True{} : Bool} -> G(Fl.Val.nil{}),
  h_con: @+a: Fl.Val -> @+b: Fl.Val -> @+e0: {pr(Fl.Val.con{a, b}) == True{} : Bool} -> G(Fl.Val.con{a, b})) -> G(v):
  val.at2(11n, 12n, v, pr, G, h, e, h_nil, h_con)

def val.at.m(+idx: Nat, -A: Data, v: Fl.Val, -pr: Fl.Val -> Maybe<&2, A>, -w: A, -G: Fl.Val -> Type,
  +h: {pr(v) == Some{w} : Maybe<&2, A>},
  e: {val.sees(Maybe<&2, A>, val.mask_f(idx, Maybe<&2, A>, pr, _ => None{})) == val.sees(Maybe<&2, A>, val.def_f(Maybe<&2, A>, _ => None{})) : Fl.Val -> Maybe<&2, A> -> Type},
  hit: Val.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(v):
  val.at.f(idx, Maybe<&2, A>, v, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

# Eliminator for non-term Fl.Val (Fl.Val.is_term(v) == False{} -> odd / nil / con)
def val.nonterm.elim(v: Fl.Val, -G: Fl.Val -> Type,
  h: {Fl.Val.is_term(v) == False{} : Bool},
  h_odd: @+k: List<&2, Word(8n)> -> G(Fl.Val.odd{k}),
  h_nil: G(Fl.Val.nil{}),
  h_con: @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.con{a, b})) -> G(v):
  match v:
    case Fl.Val.odd{+k}: h_odd(k)
    case Fl.Val.nil{}: h_nil
    case Fl.Val.con{+a, +b}: h_con(a, b)
    case Fl.Val.lab{+k}: K.ft(G(Fl.Val.lab{k}), h)
    case Fl.Val.rfl{}: K.ft(G(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}: K.ft(G(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q, +a, +b}: K.ft(G(Fl.Val.tup{q, a, b}), h)
    case Fl.Val.ctor{+k, +vs}: K.ft(G(Fl.Val.ctor{k, vs}), h)
    case Fl.Val.nat{+n}: K.ft(G(Fl.Val.nat{n}), h)
    case Fl.Val.u32{U32{+w}}: K.ft(G(Fl.Val.u32{U32{w}}), h)
    case Fl.Val.word{+n, +w}: K.ft(G(Fl.Val.word{n, w}), h)
    case Fl.Val.fun{+fn, +vs}: K.ft(G(Fl.Val.fun{fn, vs}), h)
    case Fl.Val.exp{+fn, +vs}: K.ft(G(Fl.Val.exp{fn, vs}), h)

# Function dispatch for non-number Fl.Val (Fl.Val.number(v) == None{} -> f(v) == d(v) on all 10 non-number ctors)
def val.mask_num(-R: Type, f: Fl.Val -> R, d: Fl.Val -> R) -> Fl.Val -> R:
  \{Fl.Val.lab: +k => f(Fl.Val.lab{k});
  \{Fl.Val.rfl: f(Fl.Val.rfl{});
  \{Fl.Val.opq: f(Fl.Val.opq{});
  \{Fl.Val.tup: +q => +a => +b => f(Fl.Val.tup{q, a, b});
  \{Fl.Val.ctor: +k => +vs => f(Fl.Val.ctor{k, vs});
  \{Fl.Val.nat: +n => d(Fl.Val.nat{n});
  \{Fl.Val.u32: \{U32: +w => d(Fl.Val.u32{U32{w}}); \{}};
  \{Fl.Val.word: +n => +w => d(Fl.Val.word{n, w});
  \{Fl.Val.odd: +k => f(Fl.Val.odd{k});
  \{Fl.Val.fun: +fn => +vs => f(Fl.Val.fun{fn, vs});
  \{Fl.Val.exp: +fn => +vs => f(Fl.Val.exp{fn, vs});
  \{Fl.Val.nil: f(Fl.Val.nil{});
  \{Fl.Val.con: +a => +b => f(Fl.Val.con{a, b}); \{}}}}}}}}}}}}}}

def val.nonnum.f(-R: Type, v: Fl.Val, -f: Fl.Val -> R, -d: Fl.Val -> R, -G: Fl.Val -> R -> Type,
  h: {Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>},
  hd: @+x: Fl.Val -> G(x, d(x)),
  e: {val.sees(R, val.mask_num(R, f, d)) == val.sees(R, val.def_f(R, d)) : Fl.Val -> R -> Type}) -> G(v, f(v)):
  match v:
    case Fl.Val.nat{+n}:
      K.none.some(Nt.Number, G(Fl.Val.nat{n}, f(Fl.Val.nat{n})), Nt.Number.nat{n}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{n}}, None{}, h))
    case Fl.Val.u32{U32{+w}}:
      K.none.some(Nt.Number, G(Fl.Val.u32{U32{w}}, f(Fl.Val.u32{U32{w}})), Nt.Number.u32{U32{w}}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{U32{w}}}, None{}, h))
    case Fl.Val.word{+n, +w}:
      K.none.some(Nt.Number, G(Fl.Val.word{n, w}, f(Fl.Val.word{n, w})), Nt.Number.word{n, w}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{n, w}}, None{}, h))
    case Fl.Val.lab{+k}:
      %Equal.sym(R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), P.point(Fl.Val, R, Fl.Val.lab{k}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.lab{k}), {==})) : G(Fl.Val.lab{k}, _)
      hd(Fl.Val.lab{k})
    case Fl.Val.rfl{}:
      %Equal.sym(R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), P.point(Fl.Val, R, Fl.Val.rfl{}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.rfl{}), {==})) : G(Fl.Val.rfl{}, _)
      hd(Fl.Val.rfl{})
    case Fl.Val.opq{}:
      %Equal.sym(R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), P.point(Fl.Val, R, Fl.Val.opq{}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.opq{}), {==})) : G(Fl.Val.opq{}, _)
      hd(Fl.Val.opq{})
    case Fl.Val.tup{+q, +a, +b}:
      %Equal.sym(R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), P.point(Fl.Val, R, Fl.Val.tup{q, a, b}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.tup{q, a, b}), {==})) : G(Fl.Val.tup{q, a, b}, _)
      hd(Fl.Val.tup{q, a, b})
    case Fl.Val.ctor{+k, +vs}:
      %Equal.sym(R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), P.point(Fl.Val, R, Fl.Val.ctor{k, vs}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.ctor{k, vs}), {==})) : G(Fl.Val.ctor{k, vs}, _)
      hd(Fl.Val.ctor{k, vs})
    case Fl.Val.odd{+k}:
      %Equal.sym(R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), P.point(Fl.Val, R, Fl.Val.odd{k}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.odd{k}), {==})) : G(Fl.Val.odd{k}, _)
      hd(Fl.Val.odd{k})
    case Fl.Val.fun{+fn, +vs}:
      %Equal.sym(R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), P.point(Fl.Val, R, Fl.Val.fun{fn, vs}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.fun{fn, vs}), {==})) : G(Fl.Val.fun{fn, vs}, _)
      hd(Fl.Val.fun{fn, vs})
    case Fl.Val.exp{+fn, +vs}:
      %Equal.sym(R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), P.point(Fl.Val, R, Fl.Val.exp{fn, vs}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.exp{fn, vs}), {==})) : G(Fl.Val.exp{fn, vs}, _)
      hd(Fl.Val.exp{fn, vs})
    case Fl.Val.nil{}:
      %Equal.sym(R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), P.point(Fl.Val, R, Fl.Val.nil{}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.nil{}), {==})) : G(Fl.Val.nil{}, _)
      hd(Fl.Val.nil{})
    case Fl.Val.con{+a, +b}:
      %Equal.sym(R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), P.point(Fl.Val, R, Fl.Val.con{a, b}, val.sees(R, val.mask_num(R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Fl.Val.con{a, b}), {==})) : G(Fl.Val.con{a, b}, _)
      hd(Fl.Val.con{a, b})

# Eliminator for Fl.Pack.u32 (the 32n check, written once; also supplies Nat.is_eq(m, 32n) == False{})
def pack.u32.elim(n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, -vs: @+m: Nat -> @+u: Word(m) -> Fl.Val, -G: @+m: Nat -> @+u: Word(m) -> Fl.Val -> Type,
  h32: @+u: Word(Nu.n32()) -> G(Nu.n32(), u, Fl.Val.u32{U32{u}}),
  h_other: @+m: Nat -> @+u: Word(m) -> {Nat.is_eq(m, Nu.n32()) == False{} : Bool} -> G(m, u, Fl.Val.ctor{k, vs(m, u)})) -> G(n, w, Fl.Pack.u32(n, w, k, vs(n, w))):
  match n:
    case 32n: h32(w)
    case 0n: h_other(0n, w, {==})
    case 1n: h_other(1n, w, {==})
    case 2n: h_other(2n, w, {==})
    case 3n: h_other(3n, w, {==})
    case 4n: h_other(4n, w, {==})
    case 5n: h_other(5n, w, {==})
    case 6n: h_other(6n, w, {==})
    case 7n: h_other(7n, w, {==})
    case 8n: h_other(8n, w, {==})
    case 9n: h_other(9n, w, {==})
    case 10n: h_other(10n, w, {==})
    case 11n: h_other(11n, w, {==})
    case 12n: h_other(12n, w, {==})
    case 13n: h_other(13n, w, {==})
    case 14n: h_other(14n, w, {==})
    case 15n: h_other(15n, w, {==})
    case 16n: h_other(Nu.n16(), w, {==})
    case 17n: h_other(Nu.n17(), w, {==})
    case 18n: h_other(Nu.n18(), w, {==})
    case 19n: h_other(Nu.n19(), w, {==})
    case 20n: h_other(Nu.n20(), w, {==})
    case 21n: h_other(Nu.n21(), w, {==})
    case 22n: h_other(Nu.n22(), w, {==})
    case 23n: h_other(Nu.n23(), w, {==})
    case 24n: h_other(Nu.n24(), w, {==})
    case 25n: h_other(Nu.n25(), w, {==})
    case 26n: h_other(Nu.n26(), w, {==})
    case 27n: h_other(Nu.n27(), w, {==})
    case 28n: h_other(Nu.n28(), w, {==})
    case 29n: h_other(Nu.n29(), w, {==})
    case 30n: h_other(Nu.n30(), w, {==})
    case 31n: h_other(Nu.n31(), w, {==})
    case 33n+(+p): h_other(33n+p, w, {==})

# Eliminator for Fl.Val.pack.of: 5 special shapes + 1 uniform fallback
def PackOther(s: Nt.Special, -k: List<&2, Word(8n)>, -G: Nt.Special -> Fl.Val -> Fl.Val -> Type) -> Type:
  @+u: Fl.Val -> G(s, u, Fl.Val.ctor{k, u})

def pack.elim(s: Nt.Special, +k: List<&2, Word(8n)>, vs: Fl.Val, -G: Nt.Special -> Fl.Val -> Fl.Val -> Type,
  h_zero: G(Nt.Special.zero{}, Fl.Val.nil{}, Fl.Val.nat{0n}),
  h_succ: @+n: Nat -> G(Nt.Special.succ{}, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, Fl.Pack.nat(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}})),
  h_wnil: G(Nt.Special.wnil{}, Fl.Val.nil{}, Fl.Val.word{0n, WNil{}}),
  h_wcon: @+h: List<&2, Word(8n)> -> @+n: Nat -> @+w: Word(n) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, Fl.Pack.con(Nat.is_lt(n, Nu.n32()), h, n, w, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}})),
  h_u32: @+n: Nat -> @+w: Word(n) -> G(Nt.Special.u32{}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}, Fl.Pack.u32(n, w, k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}})),
  h_other: @+s0: Nt.Special -> @+u: Fl.Val -> G(s0, u, Fl.Val.ctor{k, u})) -> G(s, vs, Fl.Val.pack.of(s, k, vs)):
  match s:
    case Nt.Special.zero{}:
      val.at.f(11n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.zero{}, k, u), u => Fl.Val.ctor{k, u}, u => r => G(Nt.Special.zero{}, u, r), u => h_other(Nt.Special.zero{}, u), {==}, h_zero)
    case Nt.Special.succ{}:
      val.at.f(12n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.succ{}, k, u), u => Fl.Val.ctor{k, u}, u => r => PackOther(Nt.Special.succ{}, k, G) -> G(Nt.Special.succ{}, u, r), u => ho => ho(u), {==},
        a => b => val.at.f(5n, Fl.Val, a, x => Fl.Val.pack.of(Nt.Special.succ{}, k, Fl.Val.con{x, b}), x => Fl.Val.ctor{k, Fl.Val.con{x, b}}, x => r => PackOther(Nt.Special.succ{}, k, G) -> G(Nt.Special.succ{}, Fl.Val.con{x, b}, r), x => ho => ho(Fl.Val.con{x, b}), {==},
          n => val.at.f(11n, Fl.Val, b, y => Fl.Val.pack.of(Nt.Special.succ{}, k, Fl.Val.con{Fl.Val.nat{n}, y}), y => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.nat{n}, y}}, y => r => PackOther(Nt.Special.succ{}, k, G) -> G(Nt.Special.succ{}, Fl.Val.con{Fl.Val.nat{n}, y}, r), y => ho => ho(Fl.Val.con{Fl.Val.nat{n}, y}), {==},
            _ => h_succ(n))))(u => h_other(Nt.Special.succ{}, u))
    case Nt.Special.wnil{}:
      val.at.f(11n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.wnil{}, k, u), u => Fl.Val.ctor{k, u}, u => r => G(Nt.Special.wnil{}, u, r), u => h_other(Nt.Special.wnil{}, u), {==}, h_wnil)
    case Nt.Special.wcon{}:
      val.at.f(12n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.wcon{}, k, u), u => Fl.Val.ctor{k, u}, u => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, u, r), u => ho => ho(u), {==},
        a => b => val.at.f(4n, Fl.Val, a, x => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{x, b}), x => Fl.Val.ctor{k, Fl.Val.con{x, b}}, x => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{x, b}, r), x => ho => ho(Fl.Val.con{x, b}), {==},
          h => t => val.at.f(11n, Fl.Val, t, z => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, z}, b}), z => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, z}, b}}, z => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, z}, b}, r), z => ho => ho(Fl.Val.con{Fl.Val.ctor{h, z}, b}), {==},
            val.at.f(12n, Fl.Val, b, y => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}), y => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}}, y => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}, r), y => ho => ho(Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}), {==},
              c => d => val.at.f(7n, Fl.Val, c, p => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}), p => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}}, p => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}, r), p => ho => ho(Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}), {==},
                n => w => val.at.f(11n, Fl.Val, d, q => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}), q => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}}, q => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}, r), q => ho => ho(Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}), {==},
                  _ => h_wcon(h, n, w)))))))(u => h_other(Nt.Special.wcon{}, u))
    case Nt.Special.u32{}:
      val.at.f(12n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.u32{}, k, u), u => Fl.Val.ctor{k, u}, u => r => PackOther(Nt.Special.u32{}, k, G) -> G(Nt.Special.u32{}, u, r), u => ho => ho(u), {==},
        a => b => val.at.f(7n, Fl.Val, a, x => Fl.Val.pack.of(Nt.Special.u32{}, k, Fl.Val.con{x, b}), x => Fl.Val.ctor{k, Fl.Val.con{x, b}}, x => r => PackOther(Nt.Special.u32{}, k, G) -> G(Nt.Special.u32{}, Fl.Val.con{x, b}, r), x => ho => ho(Fl.Val.con{x, b}), {==},
          n => w => val.at.f(11n, Fl.Val, b, y => Fl.Val.pack.of(Nt.Special.u32{}, k, Fl.Val.con{Fl.Val.word{n, w}, y}), y => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.word{n, w}, y}}, y => r => PackOther(Nt.Special.u32{}, k, G) -> G(Nt.Special.u32{}, Fl.Val.con{Fl.Val.word{n, w}, y}, r), y => ho => ho(Fl.Val.con{Fl.Val.word{n, w}, y}), {==},
            _ => h_u32(n, w))))(u => h_other(Nt.Special.u32{}, u))
    case Nt.Special.none{}:
      val.at.f(13n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.none{}, k, u), u => Fl.Val.ctor{k, u}, u => r => G(Nt.Special.none{}, u, r), u => h_other(Nt.Special.none{}, u), {==}, Unit{})

# Eliminator for any Fl.Val -> Maybe<&2, A> returning None{} outside 1-field (leaf) and 2-field (node) ctors
def TreeNone(-A: Data, -G: Fl.Val -> Maybe<&2, A> -> Type) -> Type:
  @+u: Fl.Val -> G(u, None{})

def val.tree.elim(-A: Data, v: Fl.Val, -f: Fl.Val -> Maybe<&2, A>, -G: Fl.Val -> Maybe<&2, A> -> Type,
  e0: {val.sees(Maybe<&2, A>, val.mask_f(4n, Maybe<&2, A>, f, _ => None{})) == val.sees(Maybe<&2, A>, val.def_f(Maybe<&2, A>, _ => None{})) : Fl.Val -> Maybe<&2, A> -> Type},
  e1: @+k: List<&2, Word(8n)> -> {val.sees(Maybe<&2, A>, val.mask_f(12n, Maybe<&2, A>, u => f(Fl.Val.ctor{k, u}), _ => None{})) == val.sees(Maybe<&2, A>, val.def_f(Maybe<&2, A>, _ => None{})) : Fl.Val -> Maybe<&2, A> -> Type},
  e2: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> {val.sees(Maybe<&2, A>, val.mask_f2(11n, 12n, Maybe<&2, A>, u => f(Fl.Val.ctor{k, Fl.Val.con{a, u}}), _ => None{})) == val.sees(Maybe<&2, A>, val.def_f(Maybe<&2, A>, _ => None{})) : Fl.Val -> Maybe<&2, A> -> Type},
  e3: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> {val.sees(Maybe<&2, A>, val.mask_f(11n, Maybe<&2, A>, u => f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}), _ => None{})) == val.sees(Maybe<&2, A>, val.def_f(Maybe<&2, A>, _ => None{})) : Fl.Val -> Maybe<&2, A> -> Type},
  h_leaf: @+k: List<&2, Word(8n)> -> @+x: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}}, f(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}})),
  h_node: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}})),
  h_none: TreeNone(A, G)) -> G(v, f(v)):
  val.at.f(4n, Maybe<&2, A>, v, f, _ => None{}, u => r => TreeNone(A, G) -> G(u, r), u => hn => hn(u), e0,
    k => vs => val.at.f(12n, Maybe<&2, A>, vs, u => f(Fl.Val.ctor{k, u}), _ => None{}, u => r => TreeNone(A, G) -> G(Fl.Val.ctor{k, u}, r), u => hn => hn(Fl.Val.ctor{k, u}), e1(k),
      a => rest => val.at.f2(11n, 12n, Maybe<&2, A>, rest, u => f(Fl.Val.ctor{k, Fl.Val.con{a, u}}), _ => None{}, u => r => TreeNone(A, G) -> G(Fl.Val.ctor{k, Fl.Val.con{a, u}}, r), u => hn => hn(Fl.Val.ctor{k, Fl.Val.con{a, u}}), e2(k, a),
        _ => h_leaf(k, a),
        b => tail => val.at.f(11n, Maybe<&2, A>, tail, u => f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}), _ => None{}, u => r => TreeNone(A, G) -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}, r), u => hn => hn(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}), e3(k, a, b),
          _ => h_node(k, a, b)))))(h_none)

# Eliminators for Fl.Val.look, Fl.Val.write, Fl.Val.depth (leaf / node / None)
def look.elim(v: Fl.Val, +n: Nat, +i: Nat, -G: Fl.Val -> Maybe<&2, Fl.Val> -> Type,
  h_leaf: @+k: List<&2, Word(8n)> -> @+x: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}}, Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}}, n, i)),
  h_node: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i)),
  h_none: TreeNone(Fl.Val, G)) -> G(v, Fl.Val.look(v, n, i)):
  val.tree.elim(Fl.Val, v, u => Fl.Val.look(u, n, i), G, {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, h_leaf, h_node, h_none)

def write.elim(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, -G: Fl.Val -> Maybe<&2, Fl.Val> -> Type,
  h_leaf: @+k: List<&2, Word(8n)> -> @+y: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{y, Fl.Val.nil{}}}, Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{y, Fl.Val.nil{}}}, n, i, x)),
  h_node: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i, x)),
  h_none: TreeNone(Fl.Val, G)) -> G(v, Fl.Val.write(v, n, i, x)):
  val.tree.elim(Fl.Val, v, u => Fl.Val.write(u, n, i, x), G, {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, h_leaf, h_node, h_none)

def depth.elim(v: Fl.Val, -G: Fl.Val -> Maybe<&2, Nat> -> Type,
  h_leaf: @+k: List<&2, Word(8n)> -> @+x: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}}, Fl.Val.depth(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}})),
  h_node: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, Fl.Val.depth(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}})),
  h_none: TreeNone(Nat, G)) -> G(v, Fl.Val.depth(v)):
  val.tree.elim(Nat, v, u => Fl.Val.depth(u), G, {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, h_leaf, h_node, h_none)

# Structural list-recursor on Fl.Val (recurses on tail b of Fl.Val.con{a, b}, uniform fallback for other 12 constructors)
def val.con.rec(~C: Data, ~R: Type, ~f: C -> Fl.Val -> R, ~d: C -> Fl.Val -> R, ~G: C -> Fl.Val -> R -> Type,
  ~hd: @+c: C -> @+x: Fl.Val -> G(c, x, d(c, x)),
  ~h_con: @+c: C -> @+a: Fl.Val -> @+b: Fl.Val -> G(c, b, f(c, b)) -> G(c, Fl.Val.con{a, b}, f(c, Fl.Val.con{a, b})),
  ~e: @+c: C -> {val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))) == val.sees(R, val.def_f(R, u => d(c, u))) : Fl.Val -> R -> Type},
  +c: C, v: Fl.Val) -> G(c, v, f(c, v)):
  match v:
    case Fl.Val.con{+a, +b}:
      h_con(c, a, b, val.con.rec(~C, ~R, ~f, ~d, ~G, ~hd, ~h_con, ~e, c, b))
    case Fl.Val.lab{+k}:
      %Equal.sym(R, f(c, Fl.Val.lab{k}), d(c, Fl.Val.lab{k}), P.point(Fl.Val, R, Fl.Val.lab{k}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.lab{k}), {==})) : G(c, Fl.Val.lab{k}, _)
      hd(c, Fl.Val.lab{k})
    case Fl.Val.rfl{}:
      %Equal.sym(R, f(c, Fl.Val.rfl{}), d(c, Fl.Val.rfl{}), P.point(Fl.Val, R, Fl.Val.rfl{}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.rfl{}), {==})) : G(c, Fl.Val.rfl{}, _)
      hd(c, Fl.Val.rfl{})
    case Fl.Val.opq{}:
      %Equal.sym(R, f(c, Fl.Val.opq{}), d(c, Fl.Val.opq{}), P.point(Fl.Val, R, Fl.Val.opq{}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.opq{}), {==})) : G(c, Fl.Val.opq{}, _)
      hd(c, Fl.Val.opq{})
    case Fl.Val.tup{+q, +a, +b}:
      %Equal.sym(R, f(c, Fl.Val.tup{q, a, b}), d(c, Fl.Val.tup{q, a, b}), P.point(Fl.Val, R, Fl.Val.tup{q, a, b}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.tup{q, a, b}), {==})) : G(c, Fl.Val.tup{q, a, b}, _)
      hd(c, Fl.Val.tup{q, a, b})
    case Fl.Val.ctor{+k, +vs}:
      %Equal.sym(R, f(c, Fl.Val.ctor{k, vs}), d(c, Fl.Val.ctor{k, vs}), P.point(Fl.Val, R, Fl.Val.ctor{k, vs}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.ctor{k, vs}), {==})) : G(c, Fl.Val.ctor{k, vs}, _)
      hd(c, Fl.Val.ctor{k, vs})
    case Fl.Val.nat{+n}:
      %Equal.sym(R, f(c, Fl.Val.nat{n}), d(c, Fl.Val.nat{n}), P.point(Fl.Val, R, Fl.Val.nat{n}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.nat{n}), {==})) : G(c, Fl.Val.nat{n}, _)
      hd(c, Fl.Val.nat{n})
    case Fl.Val.u32{U32{+w}}:
      %Equal.sym(R, f(c, Fl.Val.u32{U32{w}}), d(c, Fl.Val.u32{U32{w}}), P.point(Fl.Val, R, Fl.Val.u32{U32{w}}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.u32{U32{w}}), {==})) : G(c, Fl.Val.u32{U32{w}}, _)
      hd(c, Fl.Val.u32{U32{w}})
    case Fl.Val.word{+n, +w}:
      %Equal.sym(R, f(c, Fl.Val.word{n, w}), d(c, Fl.Val.word{n, w}), P.point(Fl.Val, R, Fl.Val.word{n, w}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.word{n, w}), {==})) : G(c, Fl.Val.word{n, w}, _)
      hd(c, Fl.Val.word{n, w})
    case Fl.Val.odd{+k}:
      %Equal.sym(R, f(c, Fl.Val.odd{k}), d(c, Fl.Val.odd{k}), P.point(Fl.Val, R, Fl.Val.odd{k}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.odd{k}), {==})) : G(c, Fl.Val.odd{k}, _)
      hd(c, Fl.Val.odd{k})
    case Fl.Val.fun{+fn, +vs}:
      %Equal.sym(R, f(c, Fl.Val.fun{fn, vs}), d(c, Fl.Val.fun{fn, vs}), P.point(Fl.Val, R, Fl.Val.fun{fn, vs}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.fun{fn, vs}), {==})) : G(c, Fl.Val.fun{fn, vs}, _)
      hd(c, Fl.Val.fun{fn, vs})
    case Fl.Val.exp{+fn, +vs}:
      %Equal.sym(R, f(c, Fl.Val.exp{fn, vs}), d(c, Fl.Val.exp{fn, vs}), P.point(Fl.Val, R, Fl.Val.exp{fn, vs}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.exp{fn, vs}), {==})) : G(c, Fl.Val.exp{fn, vs}, _)
      hd(c, Fl.Val.exp{fn, vs})
    case Fl.Val.nil{}:
      %Equal.sym(R, f(c, Fl.Val.nil{}), d(c, Fl.Val.nil{}), P.point(Fl.Val, R, Fl.Val.nil{}, val.sees(R, val.mask_f(12n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Fl.Val.nil{}), {==})) : G(c, Fl.Val.nil{}, _)
      hd(c, Fl.Val.nil{})

def val.con.ind(~C: Data, ~G: C -> Fl.Val -> Data, ~D: C -> Data,
  ~hd: @+c: C -> D(c),
  ~h_con: @+c: C -> @+a: Fl.Val -> @+b: Fl.Val -> G(c, b) -> G(c, Fl.Val.con{a, b}),
  ~e: @+c: C -> {val.sees(Data, val.mask_f(12n, Data, u => G(c, u), _ => D(c))) == val.sees(Data, val.def_f(Data, _ => D(c))) : Fl.Val -> Data -> Type},
  +c: C, v: Fl.Val) -> G(c, v):
  val.con.rec(~C, ~Data, ~G, ~(c0 => _ => D(c0)), ~(_ => _ => r => r), ~(+c0 => +_ => hd(c0)), ~h_con, ~e, c, v)

# Structural list-recursor on Fl.Val gated by a nil/con Bool predicate (allows context c to vary on tail b)
def val.list.rec(~C: Data, ~pr: C -> Fl.Val -> Bool, ~G: C -> Fl.Val -> Type,
  ~e: @+c: C -> {val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})) == val.sees(Bool, val.def_f(Bool, _ => False{})) : Fl.Val -> Bool -> Type},
  ~h_nil: @+c: C -> @+h: {pr(c, Fl.Val.nil{}) == True{} : Bool} -> G(c, Fl.Val.nil{}),
  ~h_con: @+c: C -> @+a: Fl.Val -> @+b: Fl.Val -> @+h: {pr(c, Fl.Val.con{a, b}) == True{} : Bool} ->
    (@+c1: C -> @+h1: {pr(c1, b) == True{} : Bool} -> G(c1, b)) -> G(c, Fl.Val.con{a, b}),
  v: Fl.Val, +c: C, +h: {pr(c, v) == True{} : Bool}) -> G(c, v):
  match v:
    case Fl.Val.nil{}: h_nil(c, h)
    case Fl.Val.con{+a, +b}: h_con(c, a, b, h, c1 => h1 => val.list.rec(~C, ~pr, ~G, ~e, ~h_nil, ~h_con, b, c1, h1))
    case Fl.Val.lab{+k}: K.ff(G(c, Fl.Val.lab{k}), Equal.trans(Bool, False{}, pr(c, Fl.Val.lab{k}), True{}, Equal.sym(Bool, pr(c, Fl.Val.lab{k}), False{}, P.point(Fl.Val, Bool, Fl.Val.lab{k}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.rfl{}: K.ff(G(c, Fl.Val.rfl{}), Equal.trans(Bool, False{}, pr(c, Fl.Val.rfl{}), True{}, Equal.sym(Bool, pr(c, Fl.Val.rfl{}), False{}, P.point(Fl.Val, Bool, Fl.Val.rfl{}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.opq{}: K.ff(G(c, Fl.Val.opq{}), Equal.trans(Bool, False{}, pr(c, Fl.Val.opq{}), True{}, Equal.sym(Bool, pr(c, Fl.Val.opq{}), False{}, P.point(Fl.Val, Bool, Fl.Val.opq{}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.tup{+q, +a, +b}: K.ff(G(c, Fl.Val.tup{q, a, b}), Equal.trans(Bool, False{}, pr(c, Fl.Val.tup{q, a, b}), True{}, Equal.sym(Bool, pr(c, Fl.Val.tup{q, a, b}), False{}, P.point(Fl.Val, Bool, Fl.Val.tup{q, a, b}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.ctor{+k, +vs}: K.ff(G(c, Fl.Val.ctor{k, vs}), Equal.trans(Bool, False{}, pr(c, Fl.Val.ctor{k, vs}), True{}, Equal.sym(Bool, pr(c, Fl.Val.ctor{k, vs}), False{}, P.point(Fl.Val, Bool, Fl.Val.ctor{k, vs}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.nat{+n}: K.ff(G(c, Fl.Val.nat{n}), Equal.trans(Bool, False{}, pr(c, Fl.Val.nat{n}), True{}, Equal.sym(Bool, pr(c, Fl.Val.nat{n}), False{}, P.point(Fl.Val, Bool, Fl.Val.nat{n}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.u32{U32{+w}}: K.ff(G(c, Fl.Val.u32{U32{w}}), Equal.trans(Bool, False{}, pr(c, Fl.Val.u32{U32{w}}), True{}, Equal.sym(Bool, pr(c, Fl.Val.u32{U32{w}}), False{}, P.point(Fl.Val, Bool, Fl.Val.u32{U32{w}}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.word{+n, +w}: K.ff(G(c, Fl.Val.word{n, w}), Equal.trans(Bool, False{}, pr(c, Fl.Val.word{n, w}), True{}, Equal.sym(Bool, pr(c, Fl.Val.word{n, w}), False{}, P.point(Fl.Val, Bool, Fl.Val.word{n, w}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.odd{+k}: K.ff(G(c, Fl.Val.odd{k}), Equal.trans(Bool, False{}, pr(c, Fl.Val.odd{k}), True{}, Equal.sym(Bool, pr(c, Fl.Val.odd{k}), False{}, P.point(Fl.Val, Bool, Fl.Val.odd{k}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.fun{+fn, +vs}: K.ff(G(c, Fl.Val.fun{fn, vs}), Equal.trans(Bool, False{}, pr(c, Fl.Val.fun{fn, vs}), True{}, Equal.sym(Bool, pr(c, Fl.Val.fun{fn, vs}), False{}, P.point(Fl.Val, Bool, Fl.Val.fun{fn, vs}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))
    case Fl.Val.exp{+fn, +vs}: K.ff(G(c, Fl.Val.exp{fn, vs}), Equal.trans(Bool, False{}, pr(c, Fl.Val.exp{fn, vs}), True{}, Equal.sym(Bool, pr(c, Fl.Val.exp{fn, vs}), False{}, P.point(Fl.Val, Bool, Fl.Val.exp{fn, vs}, val.sees(Bool, val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{})), val.sees(Bool, val.def_f(Bool, _ => False{})), e(c), False{}, {==})), h))

# Course-of-values recursion on Fl.Val (gives G on arbitrary sub-constructors inside ctor/con)
def Both(-A: Type, -B: Type) -> Type:
  @-R: Type -> (A -> B -> R) -> R

def both(-A: Type, -B: Type, a: A, b: B) -> Both(A, B):
  R => k => k(a, b)

def Sub(-G: Fl.Val -> Type, v: Fl.Val) -> Type:
  match v:
    case Fl.Val.ctor{_, +vs}:
      Both(G(vs), Sub(G, vs))
    case Fl.Val.con{+a, +b}:
      Both(Both(G(a), Sub(G, a)), Both(G(b), Sub(G, b)))
    case _:
      Unit

def val.sub(~G: Fl.Val -> Type, ~step: @+u: Fl.Val -> Sub(G, u) -> G(u), v: Fl.Val) -> Sub(G, v):
  match v:
    case Fl.Val.ctor{_, +vs}:
      both(G(vs), Sub(G, vs), step(vs, val.sub(~G, ~step, vs)), val.sub(~G, ~step, vs))
    case Fl.Val.con{+a, +b}:
      both(Both(G(a), Sub(G, a)), Both(G(b), Sub(G, b)),
        both(G(a), Sub(G, a), step(a, val.sub(~G, ~step, a)), val.sub(~G, ~step, a)),
        both(G(b), Sub(G, b), step(b, val.sub(~G, ~step, b)), val.sub(~G, ~step, b)))
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}
    case Fl.Val.nat{_}: Unit{}
    case Fl.Val.u32{_}: Unit{}
    case Fl.Val.word{_, _}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.nil{}: Unit{}

def val.ind(~G: Fl.Val -> Type, ~step: @+u: Fl.Val -> Sub(G, u) -> G(u), +v: Fl.Val) -> G(v):
  step(v, val.sub(~G, ~step, v))

# Extract G(a) and G(b) from Sub(G, Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}})
def sub.node(~G: Fl.Val -> Type, -k: List<&2, Word(8n)>, -a: Fl.Val, -b: Fl.Val, -R: Type,
  s: Sub(G, Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}), f: G(a) -> G(b) -> R) -> R:
  s(R, _ => s1 => s1(R, pa => pb => pa(R, ga => _ => pb(R, _ => s2 => s2(R, pb2 => _ => pb2(R, gb => _ => f(ga, gb)))))))

# Single-hit dispatch on Fl.Op (8 constructors)
# 0:tup 1:con 2:ctor 3:fun 4:exp 5:prim 6:pick 7:whole

def op.sees(-R: Type, -d: Fl.Op -> R) -> Fl.Op -> R -> Type:
  P.cases(Fl.Op -> R -> Type,
    \{Fl.Op.tup: q => a => b => P.Mark(R, d(Fl.Op.tup{q, a, b}));
    \{Fl.Op.con: a => b => P.Mark(R, d(Fl.Op.con{a, b}));
    \{Fl.Op.ctor: k => as => P.Mark(R, d(Fl.Op.ctor{k, as}));
    \{Fl.Op.fun: f => as => P.Mark(R, d(Fl.Op.fun{f, as}));
    \{Fl.Op.exp: f => as => P.Mark(R, d(Fl.Op.exp{f, as}));
    \{Fl.Op.prim: p => a => b => P.Mark(R, d(Fl.Op.prim{p, a, b}));
    \{Fl.Op.pick: r => a => b => x => y => P.Mark(R, d(Fl.Op.pick{r, a, b, x, y}));
    \{Fl.Op.whole: x => P.Mark(R, d(Fl.Op.whole{x})); \{}}}}}}}}})

def op.def_f(-R: Type, d: Fl.Op -> R) -> Fl.Op -> R:
  \{Fl.Op.tup: q => a => b => d(Fl.Op.tup{q, a, b});
  \{Fl.Op.con: a => b => d(Fl.Op.con{a, b});
  \{Fl.Op.ctor: k => as => d(Fl.Op.ctor{k, as});
  \{Fl.Op.fun: f => as => d(Fl.Op.fun{f, as});
  \{Fl.Op.exp: f => as => d(Fl.Op.exp{f, as});
  \{Fl.Op.prim: p => a => b => d(Fl.Op.prim{p, a, b});
  \{Fl.Op.pick: r => a => b => x => y => d(Fl.Op.pick{r, a, b, x, y});
  \{Fl.Op.whole: x => d(Fl.Op.whole{x}); \{}}}}}}}}}

def op.mask_f(+idx: Nat, -R: Type, f: Fl.Op -> R, d: Fl.Op -> R) -> Fl.Op -> R:
  \{Fl.Op.tup: +q => +a => +b => P.mask.f(Nat.is_eq(idx, 0n), R, f(Fl.Op.tup{q, a, b}), d(Fl.Op.tup{q, a, b}));
  \{Fl.Op.con: +a => +b => P.mask.f(Nat.is_eq(idx, 1n), R, f(Fl.Op.con{a, b}), d(Fl.Op.con{a, b}));
  \{Fl.Op.ctor: +k => +as => P.mask.f(Nat.is_eq(idx, 2n), R, f(Fl.Op.ctor{k, as}), d(Fl.Op.ctor{k, as}));
  \{Fl.Op.fun: +fn => +as => P.mask.f(Nat.is_eq(idx, 3n), R, f(Fl.Op.fun{fn, as}), d(Fl.Op.fun{fn, as}));
  \{Fl.Op.exp: +fn => +as => P.mask.f(Nat.is_eq(idx, 4n), R, f(Fl.Op.exp{fn, as}), d(Fl.Op.exp{fn, as}));
  \{Fl.Op.prim: +p => +a => +b => P.mask.f(Nat.is_eq(idx, 5n), R, f(Fl.Op.prim{p, a, b}), d(Fl.Op.prim{p, a, b}));
  \{Fl.Op.pick: +r => +a => +b => +x => +y => P.mask.f(Nat.is_eq(idx, 6n), R, f(Fl.Op.pick{r, a, b, x, y}), d(Fl.Op.pick{r, a, b, x, y}));
  \{Fl.Op.whole: +x => P.mask.f(Nat.is_eq(idx, 7n), R, f(Fl.Op.whole{x}), d(Fl.Op.whole{x})); \{}}}}}}}}}

def Op.HitF(idx: Nat, -R: Type, f: Fl.Op -> R, G: Fl.Op -> R -> Type) -> Type:
  match idx:
    case 0n: @+q: Bk.Quan -> @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Op.tup{q, a, b}, P.applied(Fl.Op, R, f, Fl.Op.tup{q, a, b}))
    case 1n: @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Op.con{a, b}, P.applied(Fl.Op, R, f, Fl.Op.con{a, b}))
    case 2n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Fl.Atom> -> G(Fl.Op.ctor{k, as}, P.applied(Fl.Op, R, f, Fl.Op.ctor{k, as}))
    case 3n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> G(Fl.Op.fun{fn, as}, P.applied(Fl.Op, R, f, Fl.Op.fun{fn, as}))
    case 4n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> G(Fl.Op.exp{fn, as}, P.applied(Fl.Op, R, f, Fl.Op.exp{fn, as}))
    case 5n: @+p: Nt.Prim -> @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Op.prim{p, a, b}, P.applied(Fl.Op, R, f, Fl.Op.prim{p, a, b}))
    case 6n: @+r: Nt.Rel -> @+a: Fl.Atom -> @+b: Fl.Atom -> @+x: Fl.Atom -> @+y: Fl.Atom -> G(Fl.Op.pick{r, a, b, x, y}, P.applied(Fl.Op, R, f, Fl.Op.pick{r, a, b, x, y}))
    case 7n: @+x: Fl.Atom -> G(Fl.Op.whole{x}, P.applied(Fl.Op, R, f, Fl.Op.whole{x}))
    case _: Unit

def op.at.f(+idx: Nat, -R: Type, o: Fl.Op, -f: Fl.Op -> R, -d: Fl.Op -> R, -G: Fl.Op -> R -> Type,
  hd: @+x: Fl.Op -> G(x, d(x)),
  e: {op.sees(R, op.mask_f(idx, R, f, d)) == op.sees(R, op.def_f(R, d)) : Fl.Op -> R -> Type},
  hit: Op.HitF(idx, R, f, G)) -> G(o, f(o)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      P.at.f(idx, 0n, R, f(Fl.Op.tup{q, a, b}), d(Fl.Op.tup{q, a, b}), r => G(Fl.Op.tup{q, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.tup{q, a, b}), P.point(Fl.Op, R, Fl.Op.tup{q, a, b}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.tup{q, a, b}), {==}), hit, h => h(q, a, b))
    case Fl.Op.con{+a, +b}:
      P.at.f(idx, 1n, R, f(Fl.Op.con{a, b}), d(Fl.Op.con{a, b}), r => G(Fl.Op.con{a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.con{a, b}), P.point(Fl.Op, R, Fl.Op.con{a, b}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.con{a, b}), {==}), hit, h => h(a, b))
    case Fl.Op.ctor{+k, +as}:
      P.at.f(idx, 2n, R, f(Fl.Op.ctor{k, as}), d(Fl.Op.ctor{k, as}), r => G(Fl.Op.ctor{k, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.ctor{k, as}), P.point(Fl.Op, R, Fl.Op.ctor{k, as}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.ctor{k, as}), {==}), hit, h => h(k, as))
    case Fl.Op.fun{+fn, +as}:
      P.at.f(idx, 3n, R, f(Fl.Op.fun{fn, as}), d(Fl.Op.fun{fn, as}), r => G(Fl.Op.fun{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.fun{fn, as}), P.point(Fl.Op, R, Fl.Op.fun{fn, as}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.fun{fn, as}), {==}), hit, h => h(fn, as))
    case Fl.Op.exp{+fn, +as}:
      P.at.f(idx, 4n, R, f(Fl.Op.exp{fn, as}), d(Fl.Op.exp{fn, as}), r => G(Fl.Op.exp{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.exp{fn, as}), P.point(Fl.Op, R, Fl.Op.exp{fn, as}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.exp{fn, as}), {==}), hit, h => h(fn, as))
    case Fl.Op.prim{+p, +a, +b}:
      P.at.f(idx, 5n, R, f(Fl.Op.prim{p, a, b}), d(Fl.Op.prim{p, a, b}), r => G(Fl.Op.prim{p, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.prim{p, a, b}), P.point(Fl.Op, R, Fl.Op.prim{p, a, b}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.prim{p, a, b}), {==}), hit, h => h(p, a, b))
    case Fl.Op.pick{+r, +a, +b, +x, +y}:
      P.at.f(idx, 6n, R, f(Fl.Op.pick{r, a, b, x, y}), d(Fl.Op.pick{r, a, b, x, y}), r0 => G(Fl.Op.pick{r, a, b, x, y}, r0), n => Op.HitF(n, R, f, G), hd(Fl.Op.pick{r, a, b, x, y}), P.point(Fl.Op, R, Fl.Op.pick{r, a, b, x, y}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.pick{r, a, b, x, y}), {==}), hit, h => h(r, a, b, x, y))
    case Fl.Op.whole{+x}:
      P.at.f(idx, 7n, R, f(Fl.Op.whole{x}), d(Fl.Op.whole{x}), r => G(Fl.Op.whole{x}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.whole{x}), P.point(Fl.Op, R, Fl.Op.whole{x}, op.sees(R, op.mask_f(idx, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.whole{x}), {==}), hit, h => h(x))

def op.at(+idx: Nat, o: Fl.Op, -pr: Fl.Op -> Bool, -G: Fl.Op -> Type,
  +h: {pr(o) == True{} : Bool},
  e: {op.sees(Bool, op.mask_f(idx, Bool, pr, _ => False{})) == op.sees(Bool, op.def_f(Bool, _ => False{})) : Fl.Op -> Bool -> Type},
  hit: Op.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(o):
  op.at.f(idx, Bool, o, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# Single-hit dispatch on Fl.Code (24 constructors)
# 0:op 1:push 2:open 3:split 4:unpair 5:pair 6:data 7:rfl 8:mat 9:norm 10:arm 11:more
# 12:num 13:test 14:len 15:at 16:put 17:ret 18:eval 19:app 20:apply 21:jump 22:min 23:stuck

def code.sees(-R: Type, -d: Fl.Code -> R) -> Fl.Code -> R -> Type:
  P.cases(Fl.Code -> R -> Type,
    \{Fl.Code.op: o => c => P.Mark(R, d(Fl.Code.op{o, c}));
    \{Fl.Code.push: f => as => c => P.Mark(R, d(Fl.Code.push{f, as, c}));
    \{Fl.Code.open: a => c => P.Mark(R, d(Fl.Code.open{a, c}));
    \{Fl.Code.split: b => a => c => P.Mark(R, d(Fl.Code.split{b, a, c}));
    \{Fl.Code.unpair: a => c => P.Mark(R, d(Fl.Code.unpair{a, c}));
    \{Fl.Code.pair: b => a => c => P.Mark(R, d(Fl.Code.pair{b, a, c}));
    \{Fl.Code.data: a => c => P.Mark(R, d(Fl.Code.data{a, c}));
    \{Fl.Code.rfl: a => c => P.Mark(R, d(Fl.Code.rfl{a, c}));
    \{Fl.Code.mat: a => k => h => m => P.Mark(R, d(Fl.Code.mat{a, k, h, m}));
    \{Fl.Code.norm: a => c => P.Mark(R, d(Fl.Code.norm{a, c}));
    \{Fl.Code.arm: a => k => n => h => o => m => P.Mark(R, d(Fl.Code.arm{a, k, n, h, o, m}));
    \{Fl.Code.more: a => h => m => P.Mark(R, d(Fl.Code.more{a, h, m}));
    \{Fl.Code.num: t => a => h => m => P.Mark(R, d(Fl.Code.num{t, a, h, m}));
    \{Fl.Code.test: r => a => b => h => m => P.Mark(R, d(Fl.Code.test{r, a, b, h, m}));
    \{Fl.Code.len: a => h => m => P.Mark(R, d(Fl.Code.len{a, h, m}));
    \{Fl.Code.at: a => n => i => h => m => P.Mark(R, d(Fl.Code.at{a, n, i, h, m}));
    \{Fl.Code.put: a => n => i => x => h => m => P.Mark(R, d(Fl.Code.put{a, n, i, x, h, m}));
    \{Fl.Code.ret: a => P.Mark(R, d(Fl.Code.ret{a}));
    \{Fl.Code.eval: a => P.Mark(R, d(Fl.Code.eval{a}));
    \{Fl.Code.app: b => f => x => P.Mark(R, d(Fl.Code.app{b, f, x}));
    \{Fl.Code.apply: t => f => p => P.Mark(R, d(Fl.Code.apply{t, f, p}));
    \{Fl.Code.jump: f => as => P.Mark(R, d(Fl.Code.jump{f, as}));
    \{Fl.Code.min: a => b => P.Mark(R, d(Fl.Code.min{a, b}));
    \{Fl.Code.stuck: P.Mark(R, d(Fl.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}})

def code.def_f(-R: Type, d: Fl.Code -> R) -> Fl.Code -> R:
  \{Fl.Code.op: o => c => d(Fl.Code.op{o, c});
  \{Fl.Code.push: f => as => c => d(Fl.Code.push{f, as, c});
  \{Fl.Code.open: a => c => d(Fl.Code.open{a, c});
  \{Fl.Code.split: b => a => c => d(Fl.Code.split{b, a, c});
  \{Fl.Code.unpair: a => c => d(Fl.Code.unpair{a, c});
  \{Fl.Code.pair: b => a => c => d(Fl.Code.pair{b, a, c});
  \{Fl.Code.data: a => c => d(Fl.Code.data{a, c});
  \{Fl.Code.rfl: a => c => d(Fl.Code.rfl{a, c});
  \{Fl.Code.mat: a => k => h => m => d(Fl.Code.mat{a, k, h, m});
  \{Fl.Code.norm: a => c => d(Fl.Code.norm{a, c});
  \{Fl.Code.arm: a => k => n => h => o => m => d(Fl.Code.arm{a, k, n, h, o, m});
  \{Fl.Code.more: a => h => m => d(Fl.Code.more{a, h, m});
  \{Fl.Code.num: t => a => h => m => d(Fl.Code.num{t, a, h, m});
  \{Fl.Code.test: r => a => b => h => m => d(Fl.Code.test{r, a, b, h, m});
  \{Fl.Code.len: a => h => m => d(Fl.Code.len{a, h, m});
  \{Fl.Code.at: a => n => i => h => m => d(Fl.Code.at{a, n, i, h, m});
  \{Fl.Code.put: a => n => i => x => h => m => d(Fl.Code.put{a, n, i, x, h, m});
  \{Fl.Code.ret: a => d(Fl.Code.ret{a});
  \{Fl.Code.eval: a => d(Fl.Code.eval{a});
  \{Fl.Code.app: b => f => x => d(Fl.Code.app{b, f, x});
  \{Fl.Code.apply: t => f => p => d(Fl.Code.apply{t, f, p});
  \{Fl.Code.jump: f => as => d(Fl.Code.jump{f, as});
  \{Fl.Code.min: a => b => d(Fl.Code.min{a, b});
  \{Fl.Code.stuck: d(Fl.Code.stuck{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.mask_f(+idx: Nat, -R: Type, f: Fl.Code -> R, d: Fl.Code -> R) -> Fl.Code -> R:
  \{Fl.Code.op: +o => +c => P.mask.f(Nat.is_eq(idx, 0n), R, f(Fl.Code.op{o, c}), d(Fl.Code.op{o, c}));
  \{Fl.Code.push: +fn => +as => +c => P.mask.f(Nat.is_eq(idx, 1n), R, f(Fl.Code.push{fn, as, c}), d(Fl.Code.push{fn, as, c}));
  \{Fl.Code.open: +a => +c => P.mask.f(Nat.is_eq(idx, 2n), R, f(Fl.Code.open{a, c}), d(Fl.Code.open{a, c}));
  \{Fl.Code.split: +b => +a => +c => P.mask.f(Nat.is_eq(idx, 3n), R, f(Fl.Code.split{b, a, c}), d(Fl.Code.split{b, a, c}));
  \{Fl.Code.unpair: +a => +c => P.mask.f(Nat.is_eq(idx, 4n), R, f(Fl.Code.unpair{a, c}), d(Fl.Code.unpair{a, c}));
  \{Fl.Code.pair: +b => +a => +c => P.mask.f(Nat.is_eq(idx, 5n), R, f(Fl.Code.pair{b, a, c}), d(Fl.Code.pair{b, a, c}));
  \{Fl.Code.data: +a => +c => P.mask.f(Nat.is_eq(idx, 6n), R, f(Fl.Code.data{a, c}), d(Fl.Code.data{a, c}));
  \{Fl.Code.rfl: +a => +c => P.mask.f(Nat.is_eq(idx, 7n), R, f(Fl.Code.rfl{a, c}), d(Fl.Code.rfl{a, c}));
  \{Fl.Code.mat: +a => +k => +h => +m => P.mask.f(Nat.is_eq(idx, 8n), R, f(Fl.Code.mat{a, k, h, m}), d(Fl.Code.mat{a, k, h, m}));
  \{Fl.Code.norm: +a => +c => P.mask.f(Nat.is_eq(idx, 9n), R, f(Fl.Code.norm{a, c}), d(Fl.Code.norm{a, c}));
  \{Fl.Code.arm: +a => +k => +n => +h => +o => +m => P.mask.f(Nat.is_eq(idx, 10n), R, f(Fl.Code.arm{a, k, n, h, o, m}), d(Fl.Code.arm{a, k, n, h, o, m}));
  \{Fl.Code.more: +a => +h => +m => P.mask.f(Nat.is_eq(idx, 11n), R, f(Fl.Code.more{a, h, m}), d(Fl.Code.more{a, h, m}));
  \{Fl.Code.num: +t => +a => +h => +m => P.mask.f(Nat.is_eq(idx, 12n), R, f(Fl.Code.num{t, a, h, m}), d(Fl.Code.num{t, a, h, m}));
  \{Fl.Code.test: +r => +a => +b => +h => +m => P.mask.f(Nat.is_eq(idx, 13n), R, f(Fl.Code.test{r, a, b, h, m}), d(Fl.Code.test{r, a, b, h, m}));
  \{Fl.Code.len: +a => +h => +m => P.mask.f(Nat.is_eq(idx, 14n), R, f(Fl.Code.len{a, h, m}), d(Fl.Code.len{a, h, m}));
  \{Fl.Code.at: +a => +n => +i => +h => +m => P.mask.f(Nat.is_eq(idx, 15n), R, f(Fl.Code.at{a, n, i, h, m}), d(Fl.Code.at{a, n, i, h, m}));
  \{Fl.Code.put: +a => +n => +i => +x => +h => +m => P.mask.f(Nat.is_eq(idx, Nu.n16()), R, f(Fl.Code.put{a, n, i, x, h, m}), d(Fl.Code.put{a, n, i, x, h, m}));
  \{Fl.Code.ret: +a => P.mask.f(Nat.is_eq(idx, Nu.n17()), R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}));
  \{Fl.Code.eval: +a => P.mask.f(Nat.is_eq(idx, Nu.n18()), R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}));
  \{Fl.Code.app: +b => +fn => +x => P.mask.f(Nat.is_eq(idx, Nu.n19()), R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}));
  \{Fl.Code.apply: +t => +fn => +p => P.mask.f(Nat.is_eq(idx, Nu.n20()), R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}));
  \{Fl.Code.jump: +fn => +as => P.mask.f(Nat.is_eq(idx, Nu.n21()), R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}));
  \{Fl.Code.min: +a => +b => P.mask.f(Nat.is_eq(idx, Nu.n22()), R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}));
  \{Fl.Code.stuck: P.mask.f(Nat.is_eq(idx, Nu.n23()), R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def Code.HitF(idx: Nat, -R: Type, f: Fl.Code -> R, G: Fl.Code -> R -> Type) -> Type:
  match idx:
    case 0n: @+o: Fl.Op -> @+c: Fl.Code -> G(Fl.Code.op{o, c}, P.applied(Fl.Code, R, f, Fl.Code.op{o, c}))
    case 1n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> @+c: Fl.Code -> G(Fl.Code.push{fn, as, c}, P.applied(Fl.Code, R, f, Fl.Code.push{fn, as, c}))
    case 2n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.open{a, c}, P.applied(Fl.Code, R, f, Fl.Code.open{a, c}))
    case 3n: @+b: Bool -> @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.split{b, a, c}, P.applied(Fl.Code, R, f, Fl.Code.split{b, a, c}))
    case 4n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.unpair{a, c}, P.applied(Fl.Code, R, f, Fl.Code.unpair{a, c}))
    case 5n: @+b: Bool -> @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.pair{b, a, c}, P.applied(Fl.Code, R, f, Fl.Code.pair{b, a, c}))
    case 6n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.data{a, c}, P.applied(Fl.Code, R, f, Fl.Code.data{a, c}))
    case 7n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.rfl{a, c}, P.applied(Fl.Code, R, f, Fl.Code.rfl{a, c}))
    case 8n: @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.mat{a, k, h, m}, P.applied(Fl.Code, R, f, Fl.Code.mat{a, k, h, m}))
    case 9n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.norm{a, c}, P.applied(Fl.Code, R, f, Fl.Code.norm{a, c}))
    case 10n: @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h: Fl.Code -> @+o: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.arm{a, k, n, h, o, m}, P.applied(Fl.Code, R, f, Fl.Code.arm{a, k, n, h, o, m}))
    case 11n: @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.more{a, h, m}, P.applied(Fl.Code, R, f, Fl.Code.more{a, h, m}))
    case 12n: @+t: Nt.Num -> @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.num{t, a, h, m}, P.applied(Fl.Code, R, f, Fl.Code.num{t, a, h, m}))
    case 13n: @+r: Nt.Rel -> @+a: Fl.Atom -> @+b: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.test{r, a, b, h, m}, P.applied(Fl.Code, R, f, Fl.Code.test{r, a, b, h, m}))
    case 14n: @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.len{a, h, m}, P.applied(Fl.Code, R, f, Fl.Code.len{a, h, m}))
    case 15n: @+a: Fl.Atom -> @+n: Fl.Atom -> @+i: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.at{a, n, i, h, m}, P.applied(Fl.Code, R, f, Fl.Code.at{a, n, i, h, m}))
    case 16n: @+a: Fl.Atom -> @+n: Fl.Atom -> @+i: Fl.Atom -> @+x: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.put{a, n, i, x, h, m}, P.applied(Fl.Code, R, f, Fl.Code.put{a, n, i, x, h, m}))
    case 17n: @+a: Fl.Atom -> G(Fl.Code.ret{a}, P.applied(Fl.Code, R, f, Fl.Code.ret{a}))
    case 18n: @+a: Fl.Atom -> G(Fl.Code.eval{a}, P.applied(Fl.Code, R, f, Fl.Code.eval{a}))
    case 19n: @+b: Bool -> @+fn: Fl.Atom -> @+x: Fl.Atom -> G(Fl.Code.app{b, fn, x}, P.applied(Fl.Code, R, f, Fl.Code.app{b, fn, x}))
    case 20n: @+t: Bool -> @+fn: Fl.Atom -> @+p: Fl.Atom -> G(Fl.Code.apply{t, fn, p}, P.applied(Fl.Code, R, f, Fl.Code.apply{t, fn, p}))
    case 21n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> G(Fl.Code.jump{fn, as}, P.applied(Fl.Code, R, f, Fl.Code.jump{fn, as}))
    case 22n: @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Code.min{a, b}, P.applied(Fl.Code, R, f, Fl.Code.min{a, b}))
    case 23n: G(Fl.Code.stuck{}, P.applied(Fl.Code, R, f, Fl.Code.stuck{}))
    case _: Unit

def code.at.f(+idx: Nat, -R: Type, c: Fl.Code, -f: Fl.Code -> R, -d: Fl.Code -> R, -G: Fl.Code -> R -> Type,
  hd: @+x: Fl.Code -> G(x, d(x)),
  e: {code.sees(R, code.mask_f(idx, R, f, d)) == code.sees(R, code.def_f(R, d)) : Fl.Code -> R -> Type},
  hit: Code.HitF(idx, R, f, G)) -> G(c, f(c)):
  match c:
    case Fl.Code.op{+o, +c0}:
      P.at.f(idx, 0n, R, f(Fl.Code.op{o, c0}), d(Fl.Code.op{o, c0}), r => G(Fl.Code.op{o, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.op{o, c0}), P.point(Fl.Code, R, Fl.Code.op{o, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.op{o, c0}), {==}), hit, h => h(o, c0))
    case Fl.Code.push{+fn, +as, +c0}:
      P.at.f(idx, 1n, R, f(Fl.Code.push{fn, as, c0}), d(Fl.Code.push{fn, as, c0}), r => G(Fl.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.push{fn, as, c0}), P.point(Fl.Code, R, Fl.Code.push{fn, as, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.push{fn, as, c0}), {==}), hit, h => h(fn, as, c0))
    case Fl.Code.open{+a, +c0}:
      P.at.f(idx, 2n, R, f(Fl.Code.open{a, c0}), d(Fl.Code.open{a, c0}), r => G(Fl.Code.open{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.open{a, c0}), P.point(Fl.Code, R, Fl.Code.open{a, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.open{a, c0}), {==}), hit, h => h(a, c0))
    case Fl.Code.split{+b, +a, +c0}:
      P.at.f(idx, 3n, R, f(Fl.Code.split{b, a, c0}), d(Fl.Code.split{b, a, c0}), r => G(Fl.Code.split{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.split{b, a, c0}), P.point(Fl.Code, R, Fl.Code.split{b, a, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.split{b, a, c0}), {==}), hit, h => h(b, a, c0))
    case Fl.Code.unpair{+a, +c0}:
      P.at.f(idx, 4n, R, f(Fl.Code.unpair{a, c0}), d(Fl.Code.unpair{a, c0}), r => G(Fl.Code.unpair{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.unpair{a, c0}), P.point(Fl.Code, R, Fl.Code.unpair{a, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.unpair{a, c0}), {==}), hit, h => h(a, c0))
    case Fl.Code.pair{+b, +a, +c0}:
      P.at.f(idx, 5n, R, f(Fl.Code.pair{b, a, c0}), d(Fl.Code.pair{b, a, c0}), r => G(Fl.Code.pair{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.pair{b, a, c0}), P.point(Fl.Code, R, Fl.Code.pair{b, a, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.pair{b, a, c0}), {==}), hit, h => h(b, a, c0))
    case Fl.Code.data{+a, +c0}:
      P.at.f(idx, 6n, R, f(Fl.Code.data{a, c0}), d(Fl.Code.data{a, c0}), r => G(Fl.Code.data{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.data{a, c0}), P.point(Fl.Code, R, Fl.Code.data{a, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.data{a, c0}), {==}), hit, h => h(a, c0))
    case Fl.Code.rfl{+a, +c0}:
      P.at.f(idx, 7n, R, f(Fl.Code.rfl{a, c0}), d(Fl.Code.rfl{a, c0}), r => G(Fl.Code.rfl{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.rfl{a, c0}), P.point(Fl.Code, R, Fl.Code.rfl{a, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.rfl{a, c0}), {==}), hit, h => h(a, c0))
    case Fl.Code.mat{+a, +k, +h0, +m}:
      P.at.f(idx, 8n, R, f(Fl.Code.mat{a, k, h0, m}), d(Fl.Code.mat{a, k, h0, m}), r => G(Fl.Code.mat{a, k, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.mat{a, k, h0, m}), P.point(Fl.Code, R, Fl.Code.mat{a, k, h0, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.mat{a, k, h0, m}), {==}), hit, h => h(a, k, h0, m))
    case Fl.Code.norm{+a, +c0}:
      P.at.f(idx, 9n, R, f(Fl.Code.norm{a, c0}), d(Fl.Code.norm{a, c0}), r => G(Fl.Code.norm{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.norm{a, c0}), P.point(Fl.Code, R, Fl.Code.norm{a, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.norm{a, c0}), {==}), hit, h => h(a, c0))
    case Fl.Code.arm{+a, +k, +n, +h0, +o, +m}:
      P.at.f(idx, 10n, R, f(Fl.Code.arm{a, k, n, h0, o, m}), d(Fl.Code.arm{a, k, n, h0, o, m}), r => G(Fl.Code.arm{a, k, n, h0, o, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.arm{a, k, n, h0, o, m}), P.point(Fl.Code, R, Fl.Code.arm{a, k, n, h0, o, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.arm{a, k, n, h0, o, m}), {==}), hit, h => h(a, k, n, h0, o, m))
    case Fl.Code.more{+a, +h0, +m}:
      P.at.f(idx, 11n, R, f(Fl.Code.more{a, h0, m}), d(Fl.Code.more{a, h0, m}), r => G(Fl.Code.more{a, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.more{a, h0, m}), P.point(Fl.Code, R, Fl.Code.more{a, h0, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.more{a, h0, m}), {==}), hit, h => h(a, h0, m))
    case Fl.Code.num{+t, +a, +h0, +m}:
      P.at.f(idx, 12n, R, f(Fl.Code.num{t, a, h0, m}), d(Fl.Code.num{t, a, h0, m}), r => G(Fl.Code.num{t, a, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.num{t, a, h0, m}), P.point(Fl.Code, R, Fl.Code.num{t, a, h0, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.num{t, a, h0, m}), {==}), hit, h => h(t, a, h0, m))
    case Fl.Code.test{+r, +a, +b, +h0, +m}:
      P.at.f(idx, 13n, R, f(Fl.Code.test{r, a, b, h0, m}), d(Fl.Code.test{r, a, b, h0, m}), r0 => G(Fl.Code.test{r, a, b, h0, m}, r0), n => Code.HitF(n, R, f, G), hd(Fl.Code.test{r, a, b, h0, m}), P.point(Fl.Code, R, Fl.Code.test{r, a, b, h0, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.test{r, a, b, h0, m}), {==}), hit, h => h(r, a, b, h0, m))
    case Fl.Code.len{+a, +h0, +m}:
      P.at.f(idx, 14n, R, f(Fl.Code.len{a, h0, m}), d(Fl.Code.len{a, h0, m}), r => G(Fl.Code.len{a, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.len{a, h0, m}), P.point(Fl.Code, R, Fl.Code.len{a, h0, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.len{a, h0, m}), {==}), hit, h => h(a, h0, m))
    case Fl.Code.at{+a, +n, +i, +h0, +m}:
      P.at.f(idx, 15n, R, f(Fl.Code.at{a, n, i, h0, m}), d(Fl.Code.at{a, n, i, h0, m}), r => G(Fl.Code.at{a, n, i, h0, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.at{a, n, i, h0, m}), P.point(Fl.Code, R, Fl.Code.at{a, n, i, h0, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.at{a, n, i, h0, m}), {==}), hit, h => h(a, n, i, h0, m))
    case Fl.Code.put{+a, +n, +i, +x, +h0, +m}:
      P.at.f(idx, Nu.n16(), R, f(Fl.Code.put{a, n, i, x, h0, m}), d(Fl.Code.put{a, n, i, x, h0, m}), r => G(Fl.Code.put{a, n, i, x, h0, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.put{a, n, i, x, h0, m}), P.point(Fl.Code, R, Fl.Code.put{a, n, i, x, h0, m}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.put{a, n, i, x, h0, m}), {==}), hit, h => h(a, n, i, x, h0, m))
    case Fl.Code.ret{+a}:
      P.at.f(idx, Nu.n17(), R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}), r => G(Fl.Code.ret{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.ret{a}), P.point(Fl.Code, R, Fl.Code.ret{a}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.ret{a}), {==}), hit, h => h(a))
    case Fl.Code.eval{+a}:
      P.at.f(idx, Nu.n18(), R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}), r => G(Fl.Code.eval{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.eval{a}), P.point(Fl.Code, R, Fl.Code.eval{a}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.eval{a}), {==}), hit, h => h(a))
    case Fl.Code.app{+b, +fn, +x}:
      P.at.f(idx, Nu.n19(), R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}), r => G(Fl.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.app{b, fn, x}), P.point(Fl.Code, R, Fl.Code.app{b, fn, x}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.app{b, fn, x}), {==}), hit, h => h(b, fn, x))
    case Fl.Code.apply{+t, +fn, +p}:
      P.at.f(idx, Nu.n20(), R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}), r => G(Fl.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.apply{t, fn, p}), P.point(Fl.Code, R, Fl.Code.apply{t, fn, p}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.apply{t, fn, p}), {==}), hit, h => h(t, fn, p))
    case Fl.Code.jump{+fn, +as}:
      P.at.f(idx, Nu.n21(), R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}), r => G(Fl.Code.jump{fn, as}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.jump{fn, as}), P.point(Fl.Code, R, Fl.Code.jump{fn, as}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.jump{fn, as}), {==}), hit, h => h(fn, as))
    case Fl.Code.min{+a, +b}:
      P.at.f(idx, Nu.n22(), R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}), r => G(Fl.Code.min{a, b}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.min{a, b}), P.point(Fl.Code, R, Fl.Code.min{a, b}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.min{a, b}), {==}), hit, h => h(a, b))
    case Fl.Code.stuck{}:
      P.at.f(idx, Nu.n23(), R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{}), r => G(Fl.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.stuck{}), P.point(Fl.Code, R, Fl.Code.stuck{}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.stuck{}), {==}), hit, h => h)

def code.at(+idx: Nat, c: Fl.Code, -pr: Fl.Code -> Bool, -G: Fl.Code -> Type,
  +h: {pr(c) == True{} : Bool},
  e: {code.sees(Bool, code.mask_f(idx, Bool, pr, _ => False{})) == code.sees(Bool, code.def_f(Bool, _ => False{})) : Fl.Code -> Bool -> Type},
  hit: Code.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(c):
  code.at.f(idx, Bool, c, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

def code.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Fl.Code -> R, d: Fl.Code -> R) -> Fl.Code -> R:
  \{Fl.Code.op: +o => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Fl.Code.op{o, c0}), d(Fl.Code.op{o, c0}));
  \{Fl.Code.push: +fn => +as => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Fl.Code.push{fn, as, c0}), d(Fl.Code.push{fn, as, c0}));
  \{Fl.Code.open: +a => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Fl.Code.open{a, c0}), d(Fl.Code.open{a, c0}));
  \{Fl.Code.split: +b => +a => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Fl.Code.split{b, a, c0}), d(Fl.Code.split{b, a, c0}));
  \{Fl.Code.unpair: +a => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Fl.Code.unpair{a, c0}), d(Fl.Code.unpair{a, c0}));
  \{Fl.Code.pair: +b => +a => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Fl.Code.pair{b, a, c0}), d(Fl.Code.pair{b, a, c0}));
  \{Fl.Code.data: +a => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Fl.Code.data{a, c0}), d(Fl.Code.data{a, c0}));
  \{Fl.Code.rfl: +a => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Fl.Code.rfl{a, c0}), d(Fl.Code.rfl{a, c0}));
  \{Fl.Code.mat: +a => +k => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Fl.Code.mat{a, k, h, m}), d(Fl.Code.mat{a, k, h, m}));
  \{Fl.Code.norm: +a => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 9n), Nat.is_eq(i1, 9n)), R, f(Fl.Code.norm{a, c0}), d(Fl.Code.norm{a, c0}));
  \{Fl.Code.arm: +a => +k => +n => +h => +o => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 10n), Nat.is_eq(i1, 10n)), R, f(Fl.Code.arm{a, k, n, h, o, m}), d(Fl.Code.arm{a, k, n, h, o, m}));
  \{Fl.Code.more: +a => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 11n), Nat.is_eq(i1, 11n)), R, f(Fl.Code.more{a, h, m}), d(Fl.Code.more{a, h, m}));
  \{Fl.Code.num: +t => +a => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 12n), Nat.is_eq(i1, 12n)), R, f(Fl.Code.num{t, a, h, m}), d(Fl.Code.num{t, a, h, m}));
  \{Fl.Code.test: +r => +a => +b => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 13n), Nat.is_eq(i1, 13n)), R, f(Fl.Code.test{r, a, b, h, m}), d(Fl.Code.test{r, a, b, h, m}));
  \{Fl.Code.len: +a => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 14n), Nat.is_eq(i1, 14n)), R, f(Fl.Code.len{a, h, m}), d(Fl.Code.len{a, h, m}));
  \{Fl.Code.at: +a => +n => +i => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 15n), Nat.is_eq(i1, 15n)), R, f(Fl.Code.at{a, n, i, h, m}), d(Fl.Code.at{a, n, i, h, m}));
  \{Fl.Code.put: +a => +n => +i => +x => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n16()), Nat.is_eq(i1, Nu.n16())), R, f(Fl.Code.put{a, n, i, x, h, m}), d(Fl.Code.put{a, n, i, x, h, m}));
  \{Fl.Code.ret: +a => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n17()), Nat.is_eq(i1, Nu.n17())), R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}));
  \{Fl.Code.eval: +a => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n18()), Nat.is_eq(i1, Nu.n18())), R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}));
  \{Fl.Code.app: +b => +fn => +x => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n19()), Nat.is_eq(i1, Nu.n19())), R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}));
  \{Fl.Code.apply: +t => +fn => +p => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n20()), Nat.is_eq(i1, Nu.n20())), R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}));
  \{Fl.Code.jump: +fn => +as => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n21()), Nat.is_eq(i1, Nu.n21())), R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}));
  \{Fl.Code.min: +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n22()), Nat.is_eq(i1, Nu.n22())), R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}));
  \{Fl.Code.stuck: P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n23()), Nat.is_eq(i1, Nu.n23())), R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.at.f2(+i0: Nat, +i1: Nat, -R: Type, c: Fl.Code, -f: Fl.Code -> R, -d: Fl.Code -> R, -G: Fl.Code -> R -> Type,
  hd: @+x: Fl.Code -> G(x, d(x)),
  e: {code.sees(R, code.mask_f2(i0, i1, R, f, d)) == code.sees(R, code.def_f(R, d)) : Fl.Code -> R -> Type},
  h0: Code.HitF(i0, R, f, G),
  h1: Code.HitF(i1, R, f, G)) -> G(c, f(c)):
  match c:
    case Fl.Code.op{+o, +c0}: P.at.f2(i0, i1, 0n, R, f(Fl.Code.op{o, c0}), d(Fl.Code.op{o, c0}), r => G(Fl.Code.op{o, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.op{o, c0}), P.point(Fl.Code, R, Fl.Code.op{o, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.op{o, c0}), {==}), h0, h1, h => h(o, c0))
    case Fl.Code.push{+fn, +as, +c0}: P.at.f2(i0, i1, 1n, R, f(Fl.Code.push{fn, as, c0}), d(Fl.Code.push{fn, as, c0}), r => G(Fl.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.push{fn, as, c0}), P.point(Fl.Code, R, Fl.Code.push{fn, as, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.push{fn, as, c0}), {==}), h0, h1, h => h(fn, as, c0))
    case Fl.Code.open{+a, +c0}: P.at.f2(i0, i1, 2n, R, f(Fl.Code.open{a, c0}), d(Fl.Code.open{a, c0}), r => G(Fl.Code.open{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.open{a, c0}), P.point(Fl.Code, R, Fl.Code.open{a, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.open{a, c0}), {==}), h0, h1, h => h(a, c0))
    case Fl.Code.split{+b, +a, +c0}: P.at.f2(i0, i1, 3n, R, f(Fl.Code.split{b, a, c0}), d(Fl.Code.split{b, a, c0}), r => G(Fl.Code.split{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.split{b, a, c0}), P.point(Fl.Code, R, Fl.Code.split{b, a, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.split{b, a, c0}), {==}), h0, h1, h => h(b, a, c0))
    case Fl.Code.unpair{+a, +c0}: P.at.f2(i0, i1, 4n, R, f(Fl.Code.unpair{a, c0}), d(Fl.Code.unpair{a, c0}), r => G(Fl.Code.unpair{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.unpair{a, c0}), P.point(Fl.Code, R, Fl.Code.unpair{a, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.unpair{a, c0}), {==}), h0, h1, h => h(a, c0))
    case Fl.Code.pair{+b, +a, +c0}: P.at.f2(i0, i1, 5n, R, f(Fl.Code.pair{b, a, c0}), d(Fl.Code.pair{b, a, c0}), r => G(Fl.Code.pair{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.pair{b, a, c0}), P.point(Fl.Code, R, Fl.Code.pair{b, a, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.pair{b, a, c0}), {==}), h0, h1, h => h(b, a, c0))
    case Fl.Code.data{+a, +c0}: P.at.f2(i0, i1, 6n, R, f(Fl.Code.data{a, c0}), d(Fl.Code.data{a, c0}), r => G(Fl.Code.data{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.data{a, c0}), P.point(Fl.Code, R, Fl.Code.data{a, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.data{a, c0}), {==}), h0, h1, h => h(a, c0))
    case Fl.Code.rfl{+a, +c0}: P.at.f2(i0, i1, 7n, R, f(Fl.Code.rfl{a, c0}), d(Fl.Code.rfl{a, c0}), r => G(Fl.Code.rfl{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.rfl{a, c0}), P.point(Fl.Code, R, Fl.Code.rfl{a, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.rfl{a, c0}), {==}), h0, h1, h => h(a, c0))
    case Fl.Code.mat{+a, +k, +h00, +m}: P.at.f2(i0, i1, 8n, R, f(Fl.Code.mat{a, k, h00, m}), d(Fl.Code.mat{a, k, h00, m}), r => G(Fl.Code.mat{a, k, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.mat{a, k, h00, m}), P.point(Fl.Code, R, Fl.Code.mat{a, k, h00, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.mat{a, k, h00, m}), {==}), h0, h1, h => h(a, k, h00, m))
    case Fl.Code.norm{+a, +c0}: P.at.f2(i0, i1, 9n, R, f(Fl.Code.norm{a, c0}), d(Fl.Code.norm{a, c0}), r => G(Fl.Code.norm{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.norm{a, c0}), P.point(Fl.Code, R, Fl.Code.norm{a, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.norm{a, c0}), {==}), h0, h1, h => h(a, c0))
    case Fl.Code.arm{+a, +k, +n, +h00, +o, +m}: P.at.f2(i0, i1, 10n, R, f(Fl.Code.arm{a, k, n, h00, o, m}), d(Fl.Code.arm{a, k, n, h00, o, m}), r => G(Fl.Code.arm{a, k, n, h00, o, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.arm{a, k, n, h00, o, m}), P.point(Fl.Code, R, Fl.Code.arm{a, k, n, h00, o, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.arm{a, k, n, h00, o, m}), {==}), h0, h1, h => h(a, k, n, h00, o, m))
    case Fl.Code.more{+a, +h00, +m}: P.at.f2(i0, i1, 11n, R, f(Fl.Code.more{a, h00, m}), d(Fl.Code.more{a, h00, m}), r => G(Fl.Code.more{a, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.more{a, h00, m}), P.point(Fl.Code, R, Fl.Code.more{a, h00, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.more{a, h00, m}), {==}), h0, h1, h => h(a, h00, m))
    case Fl.Code.num{+t, +a, +h00, +m}: P.at.f2(i0, i1, 12n, R, f(Fl.Code.num{t, a, h00, m}), d(Fl.Code.num{t, a, h00, m}), r => G(Fl.Code.num{t, a, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.num{t, a, h00, m}), P.point(Fl.Code, R, Fl.Code.num{t, a, h00, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.num{t, a, h00, m}), {==}), h0, h1, h => h(t, a, h00, m))
    case Fl.Code.test{+r, +a, +b, +h00, +m}: P.at.f2(i0, i1, 13n, R, f(Fl.Code.test{r, a, b, h00, m}), d(Fl.Code.test{r, a, b, h00, m}), r0 => G(Fl.Code.test{r, a, b, h00, m}, r0), n => Code.HitF(n, R, f, G), hd(Fl.Code.test{r, a, b, h00, m}), P.point(Fl.Code, R, Fl.Code.test{r, a, b, h00, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.test{r, a, b, h00, m}), {==}), h0, h1, h => h(r, a, b, h00, m))
    case Fl.Code.len{+a, +h00, +m}: P.at.f2(i0, i1, 14n, R, f(Fl.Code.len{a, h00, m}), d(Fl.Code.len{a, h00, m}), r => G(Fl.Code.len{a, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.len{a, h00, m}), P.point(Fl.Code, R, Fl.Code.len{a, h00, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.len{a, h00, m}), {==}), h0, h1, h => h(a, h00, m))
    case Fl.Code.at{+a, +n, +i, +h00, +m}: P.at.f2(i0, i1, 15n, R, f(Fl.Code.at{a, n, i, h00, m}), d(Fl.Code.at{a, n, i, h00, m}), r => G(Fl.Code.at{a, n, i, h00, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.at{a, n, i, h00, m}), P.point(Fl.Code, R, Fl.Code.at{a, n, i, h00, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.at{a, n, i, h00, m}), {==}), h0, h1, h => h(a, n, i, h00, m))
    case Fl.Code.put{+a, +n, +i, +x, +h00, +m}: P.at.f2(i0, i1, Nu.n16(), R, f(Fl.Code.put{a, n, i, x, h00, m}), d(Fl.Code.put{a, n, i, x, h00, m}), r => G(Fl.Code.put{a, n, i, x, h00, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.put{a, n, i, x, h00, m}), P.point(Fl.Code, R, Fl.Code.put{a, n, i, x, h00, m}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.put{a, n, i, x, h00, m}), {==}), h0, h1, h => h(a, n, i, x, h00, m))
    case Fl.Code.ret{+a}: P.at.f2(i0, i1, Nu.n17(), R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}), r => G(Fl.Code.ret{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.ret{a}), P.point(Fl.Code, R, Fl.Code.ret{a}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.ret{a}), {==}), h0, h1, h => h(a))
    case Fl.Code.eval{+a}: P.at.f2(i0, i1, Nu.n18(), R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}), r => G(Fl.Code.eval{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.eval{a}), P.point(Fl.Code, R, Fl.Code.eval{a}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.eval{a}), {==}), h0, h1, h => h(a))
    case Fl.Code.app{+b, +fn, +x}: P.at.f2(i0, i1, Nu.n19(), R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}), r => G(Fl.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.app{b, fn, x}), P.point(Fl.Code, R, Fl.Code.app{b, fn, x}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.app{b, fn, x}), {==}), h0, h1, h => h(b, fn, x))
    case Fl.Code.apply{+t, +fn, +p}: P.at.f2(i0, i1, Nu.n20(), R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}), r => G(Fl.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.apply{t, fn, p}), P.point(Fl.Code, R, Fl.Code.apply{t, fn, p}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.apply{t, fn, p}), {==}), h0, h1, h => h(t, fn, p))
    case Fl.Code.jump{+fn, +as}: P.at.f2(i0, i1, Nu.n21(), R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}), r => G(Fl.Code.jump{fn, as}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.jump{fn, as}), P.point(Fl.Code, R, Fl.Code.jump{fn, as}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.jump{fn, as}), {==}), h0, h1, h => h(fn, as))
    case Fl.Code.min{+a, +b}: P.at.f2(i0, i1, Nu.n22(), R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}), r => G(Fl.Code.min{a, b}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.min{a, b}), P.point(Fl.Code, R, Fl.Code.min{a, b}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.min{a, b}), {==}), h0, h1, h => h(a, b))
    case Fl.Code.stuck{}: P.at.f2(i0, i1, Nu.n23(), R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{}), r => G(Fl.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.stuck{}), P.point(Fl.Code, R, Fl.Code.stuck{}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Fl.Code.stuck{}), {==}), h0, h1, h => h)

def code.at2(+i0: Nat, +i1: Nat, c: Fl.Code, -pr: Fl.Code -> Bool, -G: Fl.Code -> Type,
  +h: {pr(c) == True{} : Bool},
  e: {code.sees(Bool, code.mask_f2(i0, i1, Bool, pr, _ => False{})) == code.sees(Bool, code.def_f(Bool, _ => False{})) : Fl.Code -> Bool -> Type},
  h0: Code.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Code.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(c):
  code.at.f2(i0, i1, Bool, c, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def code.at.m(+idx: Nat, -A: Data, c: Fl.Code, -pr: Fl.Code -> Maybe<&2, A>, -w: A, -G: Fl.Code -> Type,
  +h: {pr(c) == Some{w} : Maybe<&2, A>},
  e: {code.sees(Maybe<&2, A>, code.mask_f(idx, Maybe<&2, A>, pr, _ => None{})) == code.sees(Maybe<&2, A>, code.def_f(Maybe<&2, A>, _ => None{})) : Fl.Code -> Maybe<&2, A> -> Type},
  hit: Code.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(c):
  code.at.f(idx, Maybe<&2, A>, c, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

def code.at.m2(+i0: Nat, +i1: Nat, -A: Data, c: Fl.Code, -pr: Fl.Code -> Maybe<&2, A>, -w: A, -G: Fl.Code -> Type,
  +h: {pr(c) == Some{w} : Maybe<&2, A>},
  e: {code.sees(Maybe<&2, A>, code.mask_f2(i0, i1, Maybe<&2, A>, pr, _ => None{})) == code.sees(Maybe<&2, A>, code.def_f(Maybe<&2, A>, _ => None{})) : Fl.Code -> Maybe<&2, A> -> Type},
  h0: Code.HitF(i0, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u)),
  h1: Code.HitF(i1, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(c):
  code.at.f2(i0, i1, Maybe<&2, A>, c, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, h0, h1)(h)

# Structural induction on Fl.Val, grouping the leaves.

type Val.K0 is Data:
  VK0.lab{k: List<&2, Word(8n)>}
  VK0.rfl{}
  VK0.opq{}
  VK0.nat{n: Nat}
  VK0.u32{x: U32}
  VK0.word{n: Nat, w: Word(n)}
  VK0.odd{k: List<&2, Word(8n)>}
  VK0.nil{}

def Val.K0.val(k: Val.K0) -> Fl.Val:
  match k:
    case VK0.lab{nm}: Fl.Val.lab{nm}
    case VK0.rfl{}: Fl.Val.rfl{}
    case VK0.opq{}: Fl.Val.opq{}
    case VK0.nat{n}: Fl.Val.nat{n}
    case VK0.u32{x}: Fl.Val.u32{x}
    case VK0.word{n, w}: Fl.Val.word{n, w}
    case VK0.odd{nm}: Fl.Val.odd{nm}
    case VK0.nil{}: Fl.Val.nil{}

def val.shape_ind(~C: Data, ~G: C -> Fl.Val -> Type,
  ~hk0: @+c: C -> @+k: Val.K0 -> G(c, Val.K0.val(k)),
  ~htup: @+c: C -> @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> G(c, a) -> G(c, b) -> G(c, Fl.Val.tup{q, a, b}),
  ~hctor: @+c: C -> @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> G(c, vs) -> G(c, Fl.Val.ctor{k, vs}),
  ~hfun: @+c: C -> @+fn: Nt.Fn -> @+vs: Fl.Val -> G(c, vs) -> G(c, Fl.Val.fun{fn, vs}),
  ~hexp: @+c: C -> @+fn: Nt.Fn -> @+vs: Fl.Val -> G(c, vs) -> G(c, Fl.Val.exp{fn, vs}),
  ~hcon: @+c: C -> @+a: Fl.Val -> @+b: Fl.Val -> G(c, a) -> G(c, b) -> G(c, Fl.Val.con{a, b}),
  v: Fl.Val, +c: C) -> G(c, v):
  match v:
    case Fl.Val.lab{+k}: hk0(c, VK0.lab{k})
    case Fl.Val.rfl{}: hk0(c, VK0.rfl{})
    case Fl.Val.opq{}: hk0(c, VK0.opq{})
    case Fl.Val.nat{+n}: hk0(c, VK0.nat{n})
    case Fl.Val.u32{U32{+w}}: hk0(c, VK0.u32{U32{w}})
    case Fl.Val.word{+n, +w}: hk0(c, VK0.word{n, w})
    case Fl.Val.odd{+k}: hk0(c, VK0.odd{k})
    case Fl.Val.nil{}: hk0(c, VK0.nil{})
    case Fl.Val.tup{+q, +a, +b}: htup(c, q, a, b, val.shape_ind(~C, ~G, ~hk0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, a, c), val.shape_ind(~C, ~G, ~hk0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, b, c))
    case Fl.Val.ctor{+k, +vs}: hctor(c, k, vs, val.shape_ind(~C, ~G, ~hk0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c))
    case Fl.Val.fun{+fn, +vs}: hfun(c, fn, vs, val.shape_ind(~C, ~G, ~hk0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c))
    case Fl.Val.exp{+fn, +vs}: hexp(c, fn, vs, val.shape_ind(~C, ~G, ~hk0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c))
    case Fl.Val.con{+a, +b}: hcon(c, a, b, val.shape_ind(~C, ~G, ~hk0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, a, c), val.shape_ind(~C, ~G, ~hk0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, b, c))

# Two-hit, Maybe & 8x8 diagonal eliminators on Fl.Op (8 constructors)
# -------------------------------------------------------------------

def op.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Fl.Op -> R, d: Fl.Op -> R) -> Fl.Op -> R:
  \{Fl.Op.tup: +q => +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Fl.Op.tup{q, a, b}), d(Fl.Op.tup{q, a, b}));
  \{Fl.Op.con: +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Fl.Op.con{a, b}), d(Fl.Op.con{a, b}));
  \{Fl.Op.ctor: +k => +as => P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Fl.Op.ctor{k, as}), d(Fl.Op.ctor{k, as}));
  \{Fl.Op.fun: +fn => +as => P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Fl.Op.fun{fn, as}), d(Fl.Op.fun{fn, as}));
  \{Fl.Op.exp: +fn => +as => P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Fl.Op.exp{fn, as}), d(Fl.Op.exp{fn, as}));
  \{Fl.Op.prim: +p => +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Fl.Op.prim{p, a, b}), d(Fl.Op.prim{p, a, b}));
  \{Fl.Op.pick: +r => +a => +b => +x => +y => P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Fl.Op.pick{r, a, b, x, y}), d(Fl.Op.pick{r, a, b, x, y}));
  \{Fl.Op.whole: +x => P.mask.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Fl.Op.whole{x}), d(Fl.Op.whole{x})); \{}}}}}}}}}

def op.at.f2(+i0: Nat, +i1: Nat, -R: Type, o: Fl.Op, -f: Fl.Op -> R, -d: Fl.Op -> R, -G: Fl.Op -> R -> Type,
  hd: @+x: Fl.Op -> G(x, d(x)),
  e: {op.sees(R, op.mask_f2(i0, i1, R, f, d)) == op.sees(R, op.def_f(R, d)) : Fl.Op -> R -> Type},
  h0: Op.HitF(i0, R, f, G),
  h1: Op.HitF(i1, R, f, G)) -> G(o, f(o)):
  match o:
    case Fl.Op.tup{+q, +a, +b}: P.at.f2(i0, i1, 0n, R, f(Fl.Op.tup{q, a, b}), d(Fl.Op.tup{q, a, b}), r => G(Fl.Op.tup{q, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.tup{q, a, b}), P.point(Fl.Op, R, Fl.Op.tup{q, a, b}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.tup{q, a, b}), {==}), h0, h1, h => h(q, a, b))
    case Fl.Op.con{+a, +b}: P.at.f2(i0, i1, 1n, R, f(Fl.Op.con{a, b}), d(Fl.Op.con{a, b}), r => G(Fl.Op.con{a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.con{a, b}), P.point(Fl.Op, R, Fl.Op.con{a, b}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.con{a, b}), {==}), h0, h1, h => h(a, b))
    case Fl.Op.ctor{+k, +as}: P.at.f2(i0, i1, 2n, R, f(Fl.Op.ctor{k, as}), d(Fl.Op.ctor{k, as}), r => G(Fl.Op.ctor{k, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.ctor{k, as}), P.point(Fl.Op, R, Fl.Op.ctor{k, as}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.ctor{k, as}), {==}), h0, h1, h => h(k, as))
    case Fl.Op.fun{+fn, +as}: P.at.f2(i0, i1, 3n, R, f(Fl.Op.fun{fn, as}), d(Fl.Op.fun{fn, as}), r => G(Fl.Op.fun{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.fun{fn, as}), P.point(Fl.Op, R, Fl.Op.fun{fn, as}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.fun{fn, as}), {==}), h0, h1, h => h(fn, as))
    case Fl.Op.exp{+fn, +as}: P.at.f2(i0, i1, 4n, R, f(Fl.Op.exp{fn, as}), d(Fl.Op.exp{fn, as}), r => G(Fl.Op.exp{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.exp{fn, as}), P.point(Fl.Op, R, Fl.Op.exp{fn, as}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.exp{fn, as}), {==}), h0, h1, h => h(fn, as))
    case Fl.Op.prim{+p, +a, +b}: P.at.f2(i0, i1, 5n, R, f(Fl.Op.prim{p, a, b}), d(Fl.Op.prim{p, a, b}), r => G(Fl.Op.prim{p, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.prim{p, a, b}), P.point(Fl.Op, R, Fl.Op.prim{p, a, b}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.prim{p, a, b}), {==}), h0, h1, h => h(p, a, b))
    case Fl.Op.pick{+r, +a, +b, +x, +y}: P.at.f2(i0, i1, 6n, R, f(Fl.Op.pick{r, a, b, x, y}), d(Fl.Op.pick{r, a, b, x, y}), r0 => G(Fl.Op.pick{r, a, b, x, y}, r0), n => Op.HitF(n, R, f, G), hd(Fl.Op.pick{r, a, b, x, y}), P.point(Fl.Op, R, Fl.Op.pick{r, a, b, x, y}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.pick{r, a, b, x, y}), {==}), h0, h1, h => h(r, a, b, x, y))
    case Fl.Op.whole{+x}: P.at.f2(i0, i1, 7n, R, f(Fl.Op.whole{x}), d(Fl.Op.whole{x}), r => G(Fl.Op.whole{x}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.whole{x}), P.point(Fl.Op, R, Fl.Op.whole{x}, op.sees(R, op.mask_f2(i0, i1, R, f, d)), op.sees(R, op.def_f(R, d)), e, d(Fl.Op.whole{x}), {==}), h0, h1, h => h(x))

def op.at2(+i0: Nat, +i1: Nat, o: Fl.Op, -pr: Fl.Op -> Bool, -G: Fl.Op -> Type,
  +h: {pr(o) == True{} : Bool},
  e: {op.sees(Bool, op.mask_f2(i0, i1, Bool, pr, _ => False{})) == op.sees(Bool, op.def_f(Bool, _ => False{})) : Fl.Op -> Bool -> Type},
  h0: Op.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Op.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(o):
  op.at.f2(i0, i1, Bool, o, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def op.no2() -> Fl.Op -> Fl.Op -> Bool:
  \{Fl.Op.tup: _ => _ => _ => op.def_f(Bool, _ => False{});
  \{Fl.Op.con: _ => _ => op.def_f(Bool, _ => False{});
  \{Fl.Op.ctor: _ => _ => op.def_f(Bool, _ => False{});
  \{Fl.Op.fun: _ => _ => op.def_f(Bool, _ => False{});
  \{Fl.Op.exp: _ => _ => op.def_f(Bool, _ => False{});
  \{Fl.Op.prim: _ => _ => _ => op.def_f(Bool, _ => False{});
  \{Fl.Op.pick: _ => _ => _ => _ => _ => op.def_f(Bool, _ => False{});
  \{Fl.Op.whole: _ => op.def_f(Bool, _ => False{}); \{}}}}}}}}}

def op.mask_diag(pr: Fl.Op -> Fl.Op -> Bool) -> Fl.Op -> Fl.Op -> Bool:
  \{Fl.Op.tup: +q => +a => +b => op.mask_f(0n, Bool, p => pr(Fl.Op.tup{q, a, b}, p), _ => False{});
  \{Fl.Op.con: +a => +b => op.mask_f(1n, Bool, p => pr(Fl.Op.con{a, b}, p), _ => False{});
  \{Fl.Op.ctor: +k => +as => op.mask_f(2n, Bool, p => pr(Fl.Op.ctor{k, as}, p), _ => False{});
  \{Fl.Op.fun: +fn => +as => op.mask_f(3n, Bool, p => pr(Fl.Op.fun{fn, as}, p), _ => False{});
  \{Fl.Op.exp: +fn => +as => op.mask_f(4n, Bool, p => pr(Fl.Op.exp{fn, as}, p), _ => False{});
  \{Fl.Op.prim: +pm => +a => +b => op.mask_f(5n, Bool, p => pr(Fl.Op.prim{pm, a, b}, p), _ => False{});
  \{Fl.Op.pick: +r => +a => +b => +x => +y => op.mask_f(6n, Bool, p => pr(Fl.Op.pick{r, a, b, x, y}, p), _ => False{});
  \{Fl.Op.whole: +x => op.mask_f(7n, Bool, p => pr(Fl.Op.whole{x}, p), _ => False{}); \{}}}}}}}}}

def op.table(-f: Fl.Op -> Fl.Op -> Bool) -> Fl.Op -> (Fl.Op -> Bool -> Type) -> Type:
  op.sees(Fl.Op -> Bool -> Type, o => op.sees(Bool, f(o)))

def op.diag(o: Fl.Op, p: Fl.Op, -pr: Fl.Op -> Fl.Op -> Bool, -G: Fl.Op -> Fl.Op -> Type,
  +h: {pr(o, p) == True{} : Bool},
  e: {op.table(op.mask_diag(pr)) == op.table(op.no2()) : Fl.Op -> (Fl.Op -> Bool -> Type) -> Type},
  h0: @+q1: Bk.Quan -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+q2: Bk.Quan -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+e0: {pr(Fl.Op.tup{q1, a1, b1}, Fl.Op.tup{q2, a2, b2}) == True{} : Bool} -> G(Fl.Op.tup{q1, a1, b1}, Fl.Op.tup{q2, a2, b2}),
  h1: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+e0: {pr(Fl.Op.con{a1, b1}, Fl.Op.con{a2, b2}) == True{} : Bool} -> G(Fl.Op.con{a1, b1}, Fl.Op.con{a2, b2}),
  h2: @+k1: List<&2, Word(8n)> -> @+as1: List<&2, Fl.Atom> -> @+k2: List<&2, Word(8n)> -> @+as2: List<&2, Fl.Atom> -> @+e0: {pr(Fl.Op.ctor{k1, as1}, Fl.Op.ctor{k2, as2}) == True{} : Bool} -> G(Fl.Op.ctor{k1, as1}, Fl.Op.ctor{k2, as2}),
  h3: @+f1: Nt.Fn -> @+as1: List<&2, Fl.Atom> -> @+f2: Nt.Fn -> @+as2: List<&2, Fl.Atom> -> @+e0: {pr(Fl.Op.fun{f1, as1}, Fl.Op.fun{f2, as2}) == True{} : Bool} -> G(Fl.Op.fun{f1, as1}, Fl.Op.fun{f2, as2}),
  h4: @+f1: Nt.Fn -> @+as1: List<&2, Fl.Atom> -> @+f2: Nt.Fn -> @+as2: List<&2, Fl.Atom> -> @+e0: {pr(Fl.Op.exp{f1, as1}, Fl.Op.exp{f2, as2}) == True{} : Bool} -> G(Fl.Op.exp{f1, as1}, Fl.Op.exp{f2, as2}),
  h5: @+p1: Nt.Prim -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+p2: Nt.Prim -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+e0: {pr(Fl.Op.prim{p1, a1, b1}, Fl.Op.prim{p2, a2, b2}) == True{} : Bool} -> G(Fl.Op.prim{p1, a1, b1}, Fl.Op.prim{p2, a2, b2}),
  h6: @+r1: Nt.Rel -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+x1: Fl.Atom -> @+y1: Fl.Atom -> @+r2: Nt.Rel -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+x2: Fl.Atom -> @+y2: Fl.Atom -> @+e0: {pr(Fl.Op.pick{r1, a1, b1, x1, y1}, Fl.Op.pick{r2, a2, b2, x2, y2}) == True{} : Bool} -> G(Fl.Op.pick{r1, a1, b1, x1, y1}, Fl.Op.pick{r2, a2, b2, x2, y2}),
  h7: @+x1: Fl.Atom -> @+x2: Fl.Atom -> @+e0: {pr(Fl.Op.whole{x1}, Fl.Op.whole{x2}) == True{} : Bool} -> G(Fl.Op.whole{x1}, Fl.Op.whole{x2})) -> G(o, p):
  match o:
    case Fl.Op.tup{+q1, +a1, +b1}: op.at(0n, p, q => pr(Fl.Op.tup{q1, a1, b1}, q), q => G(Fl.Op.tup{q1, a1, b1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.tup{q1, a1, b1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h0(q1, a1, b1))
    case Fl.Op.con{+a1, +b1}: op.at(1n, p, q => pr(Fl.Op.con{a1, b1}, q), q => G(Fl.Op.con{a1, b1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.con{a1, b1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h1(a1, b1))
    case Fl.Op.ctor{+k1, +as1}: op.at(2n, p, q => pr(Fl.Op.ctor{k1, as1}, q), q => G(Fl.Op.ctor{k1, as1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.ctor{k1, as1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h2(k1, as1))
    case Fl.Op.fun{+f1, +as1}: op.at(3n, p, q => pr(Fl.Op.fun{f1, as1}, q), q => G(Fl.Op.fun{f1, as1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.fun{f1, as1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h3(f1, as1))
    case Fl.Op.exp{+f1, +as1}: op.at(4n, p, q => pr(Fl.Op.exp{f1, as1}, q), q => G(Fl.Op.exp{f1, as1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.exp{f1, as1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h4(f1, as1))
    case Fl.Op.prim{+p1, +a1, +b1}: op.at(5n, p, q => pr(Fl.Op.prim{p1, a1, b1}, q), q => G(Fl.Op.prim{p1, a1, b1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.prim{p1, a1, b1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h5(p1, a1, b1))
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}: op.at(6n, p, q => pr(Fl.Op.pick{r1, a1, b1, x1, y1}, q), q => G(Fl.Op.pick{r1, a1, b1, x1, y1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.pick{r1, a1, b1, x1, y1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h6(r1, a1, b1, x1, y1))
    case Fl.Op.whole{+x1}: op.at(7n, p, q => pr(Fl.Op.whole{x1}, q), q => G(Fl.Op.whole{x1}, q), h, P.point(Fl.Op, Fl.Op -> Bool -> Type, Fl.Op.whole{x1}, op.table(op.mask_diag(pr)), op.table(op.no2()), e, op.sees(Bool, op.def_f(Bool, _ => False{})), {==}), h7(x1))

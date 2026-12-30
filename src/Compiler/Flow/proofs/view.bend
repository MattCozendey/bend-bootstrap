# Flow proofs: structural views and eliminators for Flow IR
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../impl.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/view_pick.bend as P

# Single-hit predicate dispatch on Fl.Val (13 constructors)
# 0:lab 1:rfl 2:opq 3:tup 4:ctor 5:nat 6:u32 7:word 8:odd 9:fun 10:exp 11:nil 12:con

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
  e: {val.mask(idx, pr) == val.no() : Fl.Val -> Bool},
  hit: Val.Hit(idx, pr, G)) -> G(v):
  match v:
    case Fl.Val.lab{+k}:
      P.at.b(idx, 0n, pr(Fl.Val.lab{k}), G(Fl.Val.lab{k}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.lab{k}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(k, h0))
    case Fl.Val.rfl{}:
      P.at.b(idx, 1n, pr(Fl.Val.rfl{}), G(Fl.Val.rfl{}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.rfl{}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(h0))
    case Fl.Val.opq{}:
      P.at.b(idx, 2n, pr(Fl.Val.opq{}), G(Fl.Val.opq{}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.opq{}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(h0))
    case Fl.Val.tup{+q, +a, +b}:
      P.at.b(idx, 3n, pr(Fl.Val.tup{q, a, b}), G(Fl.Val.tup{q, a, b}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.tup{q, a, b}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(q, a, b, h0))
    case Fl.Val.ctor{+k, +vs}:
      P.at.b(idx, 4n, pr(Fl.Val.ctor{k, vs}), G(Fl.Val.ctor{k, vs}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.ctor{k, vs}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(k, vs, h0))
    case Fl.Val.nat{+n}:
      P.at.b(idx, 5n, pr(Fl.Val.nat{n}), G(Fl.Val.nat{n}), n0 => Val.Hit(n0, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.nat{n}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(n, h0))
    case Fl.Val.u32{U32{+w}}:
      P.at.b(idx, 6n, pr(Fl.Val.u32{U32{w}}), G(Fl.Val.u32{U32{w}}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.u32{U32{w}}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(U32{w}, h0))
    case Fl.Val.word{+n, +w}:
      P.at.b(idx, 7n, pr(Fl.Val.word{n, w}), G(Fl.Val.word{n, w}), n0 => Val.Hit(n0, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.word{n, w}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(n, w, h0))
    case Fl.Val.odd{+k}:
      P.at.b(idx, 8n, pr(Fl.Val.odd{k}), G(Fl.Val.odd{k}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.odd{k}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(k, h0))
    case Fl.Val.fun{+fn, +vs}:
      P.at.b(idx, 9n, pr(Fl.Val.fun{fn, vs}), G(Fl.Val.fun{fn, vs}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.fun{fn, vs}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(fn, vs, h0))
    case Fl.Val.exp{+fn, +vs}:
      P.at.b(idx, 10n, pr(Fl.Val.exp{fn, vs}), G(Fl.Val.exp{fn, vs}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.exp{fn, vs}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(fn, vs, h0))
    case Fl.Val.nil{}:
      P.at.b(idx, 11n, pr(Fl.Val.nil{}), G(Fl.Val.nil{}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.nil{}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(h0))
    case Fl.Val.con{+a, +b}:
      P.at.b(idx, 12n, pr(Fl.Val.con{a, b}), G(Fl.Val.con{a, b}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.con{a, b}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(a, b, h0))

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
    case 0n: @+k: List<&2, Word(8n)> -> G(Fl.Val.lab{k}, f(Fl.Val.lab{k}))
    case 1n: G(Fl.Val.rfl{}, f(Fl.Val.rfl{}))
    case 2n: G(Fl.Val.opq{}, f(Fl.Val.opq{}))
    case 3n: @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.tup{q, a, b}, f(Fl.Val.tup{q, a, b}))
    case 4n: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> G(Fl.Val.ctor{k, vs}, f(Fl.Val.ctor{k, vs}))
    case 5n: @+n: Nat -> G(Fl.Val.nat{n}, f(Fl.Val.nat{n}))
    case 6n: @+x: U32 -> G(Fl.Val.u32{x}, f(Fl.Val.u32{x}))
    case 7n: @+n: Nat -> @+w: Word(n) -> G(Fl.Val.word{n, w}, f(Fl.Val.word{n, w}))
    case 8n: @+k: List<&2, Word(8n)> -> G(Fl.Val.odd{k}, f(Fl.Val.odd{k}))
    case 9n: @+fn: Nt.Fn -> @+vs: Fl.Val -> G(Fl.Val.fun{fn, vs}, f(Fl.Val.fun{fn, vs}))
    case 10n: @+fn: Nt.Fn -> @+vs: Fl.Val -> G(Fl.Val.exp{fn, vs}, f(Fl.Val.exp{fn, vs}))
    case 11n: G(Fl.Val.nil{}, f(Fl.Val.nil{}))
    case 12n: @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.con{a, b}, f(Fl.Val.con{a, b}))
    case _: Unit

def val.at.f(+idx: Nat, -R: Type, v: Fl.Val, -f: Fl.Val -> R, -d: Fl.Val -> R, -G: Fl.Val -> R -> Type,
  hd: @+x: Fl.Val -> G(x, d(x)),
  e: {val.mask_f(idx, R, f, d) == val.def_f(R, d) : Fl.Val -> R},
  hit: Val.HitF(idx, R, f, G)) -> G(v, f(v)):
  match v:
    case Fl.Val.lab{+k}:
      P.at.f(idx, 0n, R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), r => G(Fl.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.lab{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.lab{k}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(k))
    case Fl.Val.rfl{}:
      P.at.f(idx, 1n, R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), r => G(Fl.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.rfl{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.rfl{}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h)
    case Fl.Val.opq{}:
      P.at.f(idx, 2n, R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), r => G(Fl.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.opq{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.opq{}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h)
    case Fl.Val.tup{+q, +a, +b}:
      P.at.f(idx, 3n, R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), r => G(Fl.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.tup{q, a, b}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.tup{q, a, b}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(q, a, b))
    case Fl.Val.ctor{+k, +vs}:
      P.at.f(idx, 4n, R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), r => G(Fl.Val.ctor{k, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.ctor{k, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.ctor{k, vs}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(k, vs))
    case Fl.Val.nat{+n}:
      P.at.f(idx, 5n, R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), r => G(Fl.Val.nat{n}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.nat{n}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.nat{n}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(n))
    case Fl.Val.u32{U32{+w}}:
      P.at.f(idx, 6n, R, f(Fl.Val.u32{U32{w}}), d(Fl.Val.u32{U32{w}}), r => G(Fl.Val.u32{U32{w}}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.u32{U32{w}}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.u32{U32{w}}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(U32{w}))
    case Fl.Val.word{+n, +w}:
      P.at.f(idx, 7n, R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), r => G(Fl.Val.word{n, w}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.word{n, w}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.word{n, w}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(n, w))
    case Fl.Val.odd{+k}:
      P.at.f(idx, 8n, R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), r => G(Fl.Val.odd{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.odd{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.odd{k}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(k))
    case Fl.Val.fun{+fn, +vs}:
      P.at.f(idx, 9n, R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), r => G(Fl.Val.fun{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.fun{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.fun{fn, vs}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(fn, vs))
    case Fl.Val.exp{+fn, +vs}:
      P.at.f(idx, 10n, R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), r => G(Fl.Val.exp{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.exp{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.exp{fn, vs}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(fn, vs))
    case Fl.Val.nil{}:
      P.at.f(idx, 11n, R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), r => G(Fl.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.nil{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.nil{}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h)
    case Fl.Val.con{+a, +b}:
      P.at.f(idx, 12n, R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), r => G(Fl.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.con{a, b}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.con{a, b}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(a, b))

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
  e: {val.mask_f2(i0, i1, R, f, d) == val.def_f(R, d) : Fl.Val -> R},
  h0: Val.HitF(i0, R, f, G),
  h1: Val.HitF(i1, R, f, G)) -> G(v, f(v)):
  match v:
    case Fl.Val.lab{+k}:
      P.at.f2(i0, i1, 0n, R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), r => G(Fl.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.lab{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.lab{k}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(k))
    case Fl.Val.rfl{}:
      P.at.f2(i0, i1, 1n, R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), r => G(Fl.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.rfl{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.rfl{}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h)
    case Fl.Val.opq{}:
      P.at.f2(i0, i1, 2n, R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), r => G(Fl.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.opq{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.opq{}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h)
    case Fl.Val.tup{+q, +a, +b}:
      P.at.f2(i0, i1, 3n, R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), r => G(Fl.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.tup{q, a, b}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.tup{q, a, b}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(q, a, b))
    case Fl.Val.ctor{+k, +vs}:
      P.at.f2(i0, i1, 4n, R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), r => G(Fl.Val.ctor{k, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.ctor{k, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.ctor{k, vs}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(k, vs))
    case Fl.Val.nat{+n}:
      P.at.f2(i0, i1, 5n, R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), r => G(Fl.Val.nat{n}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.nat{n}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.nat{n}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(n))
    case Fl.Val.u32{U32{+w}}:
      P.at.f2(i0, i1, 6n, R, f(Fl.Val.u32{U32{w}}), d(Fl.Val.u32{U32{w}}), r => G(Fl.Val.u32{U32{w}}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.u32{U32{w}}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.u32{U32{w}}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(U32{w}))
    case Fl.Val.word{+n, +w}:
      P.at.f2(i0, i1, 7n, R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), r => G(Fl.Val.word{n, w}, r), n0 => Val.HitF(n0, R, f, G), hd(Fl.Val.word{n, w}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.word{n, w}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(n, w))
    case Fl.Val.odd{+k}:
      P.at.f2(i0, i1, 8n, R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), r => G(Fl.Val.odd{k}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.odd{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.odd{k}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(k))
    case Fl.Val.fun{+fn, +vs}:
      P.at.f2(i0, i1, 9n, R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), r => G(Fl.Val.fun{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.fun{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.fun{fn, vs}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(fn, vs))
    case Fl.Val.exp{+fn, +vs}:
      P.at.f2(i0, i1, 10n, R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), r => G(Fl.Val.exp{fn, vs}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.exp{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.exp{fn, vs}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(fn, vs))
    case Fl.Val.nil{}:
      P.at.f2(i0, i1, 11n, R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), r => G(Fl.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.nil{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.nil{}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h)
    case Fl.Val.con{+a, +b}:
      P.at.f2(i0, i1, 12n, R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), r => G(Fl.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.con{a, b}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.con{a, b}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(a, b))

# Derived predicate & Maybe eliminators on Fl.Val (built on val.at.f / val.at.f2)

def val.at2(+i0: Nat, +i1: Nat, v: Fl.Val, -pr: Fl.Val -> Bool, -G: Fl.Val -> Type,
  +h: {pr(v) == True{} : Bool},
  e: {val.mask_f2(i0, i1, Bool, pr, _ => False{}) == val.def_f(Bool, _ => False{}) : Fl.Val -> Bool},
  h0: Val.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Val.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(v):
  val.at.f2(i0, i1, Bool, v, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def val.list_elim(v: Fl.Val, -pr: Fl.Val -> Bool, -G: Fl.Val -> Type,
  +h: {pr(v) == True{} : Bool},
  e: {val.mask_f2(11n, 12n, Bool, pr, _ => False{}) == val.def_f(Bool, _ => False{}) : Fl.Val -> Bool},
  h_nil: @+e0: {pr(Fl.Val.nil{}) == True{} : Bool} -> G(Fl.Val.nil{}),
  h_con: @+a: Fl.Val -> @+b: Fl.Val -> @+e0: {pr(Fl.Val.con{a, b}) == True{} : Bool} -> G(Fl.Val.con{a, b})) -> G(v):
  val.at2(11n, 12n, v, pr, G, h, e, h_nil, h_con)

def val.at.m(+idx: Nat, -A: Data, v: Fl.Val, -pr: Fl.Val -> Maybe<&2, A>, -w: A, -G: Fl.Val -> Type,
  +h: {pr(v) == Some{w} : Maybe<&2, A>},
  e: {val.mask_f(idx, Maybe<&2, A>, pr, _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Fl.Val -> Maybe<&2, A>},
  hit: Val.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(v):
  val.at.f(idx, Maybe<&2, A>, v, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

def val.at.m2(+i0: Nat, +i1: Nat, -A: Data, v: Fl.Val, -pr: Fl.Val -> Maybe<&2, A>, -w: A, -G: Fl.Val -> Type,
  +h: {pr(v) == Some{w} : Maybe<&2, A>},
  e: {val.mask_f2(i0, i1, Maybe<&2, A>, pr, _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Fl.Val -> Maybe<&2, A>},
  h0: Val.HitF(i0, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u)),
  h1: Val.HitF(i1, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(v):
  val.at.f2(i0, i1, Maybe<&2, A>, v, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, h0, h1)(h)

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
  e: {val.mask_num(R, f, d) == val.def_f(R, d) : Fl.Val -> R}) -> G(v, f(v)):
  match v:
    case Fl.Val.nat{+n}:
      K.none.some(Nt.Number, G(Fl.Val.nat{n}, f(Fl.Val.nat{n})), Nt.Number.nat{n}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.nat{n}}, None{}, h))
    case Fl.Val.u32{U32{+w}}:
      K.none.some(Nt.Number, G(Fl.Val.u32{U32{w}}, f(Fl.Val.u32{U32{w}})), Nt.Number.u32{U32{w}}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.u32{U32{w}}}, None{}, h))
    case Fl.Val.word{+n, +w}:
      K.none.some(Nt.Number, G(Fl.Val.word{n, w}, f(Fl.Val.word{n, w})), Nt.Number.word{n, w}, Equal.sym(Maybe<&2, Nt.Number>, Some{Nt.Number.word{n, w}}, None{}, h))
    case Fl.Val.lab{+k}:
      %Equal.sym(R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.lab{k}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.lab{k}, _)
      hd(Fl.Val.lab{k})
    case Fl.Val.rfl{}:
      %Equal.sym(R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.rfl{}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.rfl{}, _)
      hd(Fl.Val.rfl{})
    case Fl.Val.opq{}:
      %Equal.sym(R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.opq{}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.opq{}, _)
      hd(Fl.Val.opq{})
    case Fl.Val.tup{+q, +a, +b}:
      %Equal.sym(R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.tup{q, a, b}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.tup{q, a, b}, _)
      hd(Fl.Val.tup{q, a, b})
    case Fl.Val.ctor{+k, +vs}:
      %Equal.sym(R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.ctor{k, vs}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.ctor{k, vs}, _)
      hd(Fl.Val.ctor{k, vs})
    case Fl.Val.odd{+k}:
      %Equal.sym(R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.odd{k}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.odd{k}, _)
      hd(Fl.Val.odd{k})
    case Fl.Val.fun{+fn, +vs}:
      %Equal.sym(R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.fun{fn, vs}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.fun{fn, vs}, _)
      hd(Fl.Val.fun{fn, vs})
    case Fl.Val.exp{+fn, +vs}:
      %Equal.sym(R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.exp{fn, vs}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.exp{fn, vs}, _)
      hd(Fl.Val.exp{fn, vs})
    case Fl.Val.nil{}:
      %Equal.sym(R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.nil{}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.nil{}, _)
      hd(Fl.Val.nil{})
    case Fl.Val.con{+a, +b}:
      %Equal.sym(R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.con{a, b}), val.mask_num(R, f, d), val.def_f(R, d), e)) : G(Fl.Val.con{a, b}, _)
      hd(Fl.Val.con{a, b})

# Eliminator for Fl.Pack.u32 (the 32n check, written once; also supplies Nat.is_eq(m, 32n) == False{})
def pack.u32.elim(n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, -vs: @+m: Nat -> @+u: Word(m) -> Fl.Val, -G: @+m: Nat -> @+u: Word(m) -> Fl.Val -> Type,
  h32: @+u: Word(32n) -> G(32n, u, Fl.Val.u32{U32{u}}),
  h_other: @+m: Nat -> @+u: Word(m) -> {Nat.is_eq(m, 32n) == False{} : Bool} -> G(m, u, Fl.Val.ctor{k, vs(m, u)})) -> G(n, w, Fl.Pack.u32(n, w, k, vs(n, w))):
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
    case 16n: h_other(16n, w, {==})
    case 17n: h_other(17n, w, {==})
    case 18n: h_other(18n, w, {==})
    case 19n: h_other(19n, w, {==})
    case 20n: h_other(20n, w, {==})
    case 21n: h_other(21n, w, {==})
    case 22n: h_other(22n, w, {==})
    case 23n: h_other(23n, w, {==})
    case 24n: h_other(24n, w, {==})
    case 25n: h_other(25n, w, {==})
    case 26n: h_other(26n, w, {==})
    case 27n: h_other(27n, w, {==})
    case 28n: h_other(28n, w, {==})
    case 29n: h_other(29n, w, {==})
    case 30n: h_other(30n, w, {==})
    case 31n: h_other(31n, w, {==})
    case 33n+(+p): h_other(33n+p, w, {==})

# Eliminator for Fl.Val.pack.of: 5 special shapes + 1 uniform fallback
def PackOther(s: Nt.Special, -k: List<&2, Word(8n)>, -G: Nt.Special -> Fl.Val -> Fl.Val -> Type) -> Type:
  @+u: Fl.Val -> G(s, u, Fl.Val.ctor{k, u})

def pack.elim(s: Nt.Special, +k: List<&2, Word(8n)>, vs: Fl.Val, -G: Nt.Special -> Fl.Val -> Fl.Val -> Type,
  h_zero: G(Nt.Special.zero{}, Fl.Val.nil{}, Fl.Val.nat{0n}),
  h_succ: @+n: Nat -> G(Nt.Special.succ{}, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, Fl.Pack.nat(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}})),
  h_wnil: G(Nt.Special.wnil{}, Fl.Val.nil{}, Fl.Val.word{0n, WNil{}}),
  h_wcon: @+h: List<&2, Word(8n)> -> @+n: Nat -> @+w: Word(n) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, Fl.Pack.con(Nat.is_lt(n, 32n), h, n, w, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}})),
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
  e0: {val.mask_f(4n, Maybe<&2, A>, f, _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Fl.Val -> Maybe<&2, A>},
  e1: @+k: List<&2, Word(8n)> -> {val.mask_f(12n, Maybe<&2, A>, u => f(Fl.Val.ctor{k, u}), _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Fl.Val -> Maybe<&2, A>},
  e2: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> {val.mask_f2(11n, 12n, Maybe<&2, A>, u => f(Fl.Val.ctor{k, Fl.Val.con{a, u}}), _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Fl.Val -> Maybe<&2, A>},
  e3: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> {val.mask_f(11n, Maybe<&2, A>, u => f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}), _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Fl.Val -> Maybe<&2, A>},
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
  ~e: @+c: C -> {val.mask_f(12n, R, u => f(c, u), u => d(c, u)) == val.def_f(R, u => d(c, u)) : Fl.Val -> R},
  +c: C, v: Fl.Val) -> G(c, v, f(c, v)):
  match v:
    case Fl.Val.con{+a, +b}:
      h_con(c, a, b, val.con.rec(~C, ~R, ~f, ~d, ~G, ~hd, ~h_con, ~e, c, b))
    case Fl.Val.lab{+k}:
      %Equal.sym(R, f(c, Fl.Val.lab{k}), d(c, Fl.Val.lab{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.lab{k}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.lab{k}, _)
      hd(c, Fl.Val.lab{k})
    case Fl.Val.rfl{}:
      %Equal.sym(R, f(c, Fl.Val.rfl{}), d(c, Fl.Val.rfl{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.rfl{}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.rfl{}, _)
      hd(c, Fl.Val.rfl{})
    case Fl.Val.opq{}:
      %Equal.sym(R, f(c, Fl.Val.opq{}), d(c, Fl.Val.opq{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.opq{}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.opq{}, _)
      hd(c, Fl.Val.opq{})
    case Fl.Val.tup{+q, +a, +b}:
      %Equal.sym(R, f(c, Fl.Val.tup{q, a, b}), d(c, Fl.Val.tup{q, a, b}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.tup{q, a, b}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.tup{q, a, b}, _)
      hd(c, Fl.Val.tup{q, a, b})
    case Fl.Val.ctor{+k, +vs}:
      %Equal.sym(R, f(c, Fl.Val.ctor{k, vs}), d(c, Fl.Val.ctor{k, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.ctor{k, vs}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.ctor{k, vs}, _)
      hd(c, Fl.Val.ctor{k, vs})
    case Fl.Val.nat{+n}:
      %Equal.sym(R, f(c, Fl.Val.nat{n}), d(c, Fl.Val.nat{n}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.nat{n}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.nat{n}, _)
      hd(c, Fl.Val.nat{n})
    case Fl.Val.u32{U32{+w}}:
      %Equal.sym(R, f(c, Fl.Val.u32{U32{w}}), d(c, Fl.Val.u32{U32{w}}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.u32{U32{w}}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.u32{U32{w}}, _)
      hd(c, Fl.Val.u32{U32{w}})
    case Fl.Val.word{+n, +w}:
      %Equal.sym(R, f(c, Fl.Val.word{n, w}), d(c, Fl.Val.word{n, w}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.word{n, w}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.word{n, w}, _)
      hd(c, Fl.Val.word{n, w})
    case Fl.Val.odd{+k}:
      %Equal.sym(R, f(c, Fl.Val.odd{k}), d(c, Fl.Val.odd{k}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.odd{k}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.odd{k}, _)
      hd(c, Fl.Val.odd{k})
    case Fl.Val.fun{+fn, +vs}:
      %Equal.sym(R, f(c, Fl.Val.fun{fn, vs}), d(c, Fl.Val.fun{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.fun{fn, vs}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.fun{fn, vs}, _)
      hd(c, Fl.Val.fun{fn, vs})
    case Fl.Val.exp{+fn, +vs}:
      %Equal.sym(R, f(c, Fl.Val.exp{fn, vs}), d(c, Fl.Val.exp{fn, vs}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.exp{fn, vs}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.exp{fn, vs}, _)
      hd(c, Fl.Val.exp{fn, vs})
    case Fl.Val.nil{}:
      %Equal.sym(R, f(c, Fl.Val.nil{}), d(c, Fl.Val.nil{}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.nil{}), val.mask_f(12n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Fl.Val.nil{}, _)
      hd(c, Fl.Val.nil{})

def val.con.ind(~C: Data, ~G: C -> Fl.Val -> Data, ~D: C -> Data,
  ~hd: @+c: C -> D(c),
  ~h_con: @+c: C -> @+a: Fl.Val -> @+b: Fl.Val -> G(c, b) -> G(c, Fl.Val.con{a, b}),
  ~e: @+c: C -> {val.mask_f(12n, Data, u => G(c, u), _ => D(c)) == val.def_f(Data, _ => D(c)) : Fl.Val -> Data},
  +c: C, v: Fl.Val) -> G(c, v):
  val.con.rec(~C, ~Data, ~G, ~(c0 => _ => D(c0)), ~(_ => _ => r => r), ~(c0 => _ => hd(c0)), ~h_con, ~e, c, v)

# Structural list-recursor on Fl.Val gated by a nil/con Bool predicate (allows context c to vary on tail b)
def val.list.rec(~C: Data, ~pr: C -> Fl.Val -> Bool, ~G: C -> Fl.Val -> Type,
  ~e: @+c: C -> {val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}) == val.def_f(Bool, _ => False{}) : Fl.Val -> Bool},
  ~h_nil: @+c: C -> @+h: {pr(c, Fl.Val.nil{}) == True{} : Bool} -> G(c, Fl.Val.nil{}),
  ~h_con: @+c: C -> @+a: Fl.Val -> @+b: Fl.Val -> @+h: {pr(c, Fl.Val.con{a, b}) == True{} : Bool} ->
    (@+c1: C -> @+h1: {pr(c1, b) == True{} : Bool} -> G(c1, b)) -> G(c, Fl.Val.con{a, b}),
  v: Fl.Val, +c: C, +h: {pr(c, v) == True{} : Bool}) -> G(c, v):
  match v:
    case Fl.Val.nil{}: h_nil(c, h)
    case Fl.Val.con{+a, +b}: h_con(c, a, b, h, c1 => h1 => val.list.rec(~C, ~pr, ~G, ~e, ~h_nil, ~h_con, b, c1, h1))
    case Fl.Val.lab{+k}: K.ff(G(c, Fl.Val.lab{k}), Equal.trans(Bool, False{}, pr(c, Fl.Val.lab{k}), True{}, Equal.sym(Bool, pr(c, Fl.Val.lab{k}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.lab{k}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.rfl{}: K.ff(G(c, Fl.Val.rfl{}), Equal.trans(Bool, False{}, pr(c, Fl.Val.rfl{}), True{}, Equal.sym(Bool, pr(c, Fl.Val.rfl{}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.rfl{}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.opq{}: K.ff(G(c, Fl.Val.opq{}), Equal.trans(Bool, False{}, pr(c, Fl.Val.opq{}), True{}, Equal.sym(Bool, pr(c, Fl.Val.opq{}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.opq{}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.tup{+q, +a, +b}: K.ff(G(c, Fl.Val.tup{q, a, b}), Equal.trans(Bool, False{}, pr(c, Fl.Val.tup{q, a, b}), True{}, Equal.sym(Bool, pr(c, Fl.Val.tup{q, a, b}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.tup{q, a, b}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.ctor{+k, +vs}: K.ff(G(c, Fl.Val.ctor{k, vs}), Equal.trans(Bool, False{}, pr(c, Fl.Val.ctor{k, vs}), True{}, Equal.sym(Bool, pr(c, Fl.Val.ctor{k, vs}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.ctor{k, vs}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.nat{+n}: K.ff(G(c, Fl.Val.nat{n}), Equal.trans(Bool, False{}, pr(c, Fl.Val.nat{n}), True{}, Equal.sym(Bool, pr(c, Fl.Val.nat{n}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.nat{n}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.u32{U32{+w}}: K.ff(G(c, Fl.Val.u32{U32{w}}), Equal.trans(Bool, False{}, pr(c, Fl.Val.u32{U32{w}}), True{}, Equal.sym(Bool, pr(c, Fl.Val.u32{U32{w}}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.u32{U32{w}}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.word{+n, +w}: K.ff(G(c, Fl.Val.word{n, w}), Equal.trans(Bool, False{}, pr(c, Fl.Val.word{n, w}), True{}, Equal.sym(Bool, pr(c, Fl.Val.word{n, w}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.word{n, w}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.odd{+k}: K.ff(G(c, Fl.Val.odd{k}), Equal.trans(Bool, False{}, pr(c, Fl.Val.odd{k}), True{}, Equal.sym(Bool, pr(c, Fl.Val.odd{k}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.odd{k}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.fun{+fn, +vs}: K.ff(G(c, Fl.Val.fun{fn, vs}), Equal.trans(Bool, False{}, pr(c, Fl.Val.fun{fn, vs}), True{}, Equal.sym(Bool, pr(c, Fl.Val.fun{fn, vs}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.fun{fn, vs}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))
    case Fl.Val.exp{+fn, +vs}: K.ff(G(c, Fl.Val.exp{fn, vs}), Equal.trans(Bool, False{}, pr(c, Fl.Val.exp{fn, vs}), True{}, Equal.sym(Bool, pr(c, Fl.Val.exp{fn, vs}), False{}, Equal.cong(Fl.Val -> Bool, Bool, g => g(Fl.Val.exp{fn, vs}), val.mask_f2(11n, 12n, Bool, u => pr(c, u), _ => False{}), val.def_f(Bool, _ => False{}), e(c))), h))

# Course-of-values recursion on Fl.Val (gives G on arbitrary sub-constructors inside ctor/con)
def Both(A: Type, B: Type) -> Type:
  @-R: Type -> (A -> B -> R) -> R

def both(-A: Type, -B: Type, a: A, b: B) -> Both(A, B):
  R => k => k(a, b)

def Sub(~G: Fl.Val -> Type, v: Fl.Val) -> Type:
  match v:
    case Fl.Val.ctor{_, +vs}:
      Both(G(vs), Sub(~G, vs))
    case Fl.Val.con{+a, +b}:
      Both(Both(G(a), Sub(~G, a)), Both(G(b), Sub(~G, b)))
    case _:
      Unit

def val.sub(~G: Fl.Val -> Type, ~step: @+u: Fl.Val -> Sub(~G, u) -> G(u), v: Fl.Val) -> Sub(~G, v):
  match v:
    case Fl.Val.ctor{_, +vs}:
      both(G(vs), Sub(~G, vs), step(vs, val.sub(~G, ~step, vs)), val.sub(~G, ~step, vs))
    case Fl.Val.con{+a, +b}:
      both(Both(G(a), Sub(~G, a)), Both(G(b), Sub(~G, b)),
        both(G(a), Sub(~G, a), step(a, val.sub(~G, ~step, a)), val.sub(~G, ~step, a)),
        both(G(b), Sub(~G, b), step(b, val.sub(~G, ~step, b)), val.sub(~G, ~step, b)))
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

def val.ind(~G: Fl.Val -> Type, ~step: @+u: Fl.Val -> Sub(~G, u) -> G(u), +v: Fl.Val) -> G(v):
  step(v, val.sub(~G, ~step, v))

# Extract G(a) and G(b) from Sub(~G, Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}})
def sub.node(~G: Fl.Val -> Type, -k: List<&2, Word(8n)>, -a: Fl.Val, -b: Fl.Val, -R: Type,
  s: Sub(~G, Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}), f: G(a) -> G(b) -> R) -> R:
  s(R, _ => s1 => s1(R, pa => pb => pa(R, ga => _ => pb(R, _ => s2 => s2(R, pb2 => _ => pb2(R, gb => _ => f(ga, gb)))))))

# Single-hit dispatch on Fl.Op (8 constructors)
# 0:tup 1:con 2:ctor 3:fun 4:exp 5:prim 6:pick 7:whole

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
    case 0n: @+q: Bk.Quan -> @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Op.tup{q, a, b}, f(Fl.Op.tup{q, a, b}))
    case 1n: @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Op.con{a, b}, f(Fl.Op.con{a, b}))
    case 2n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Fl.Atom> -> G(Fl.Op.ctor{k, as}, f(Fl.Op.ctor{k, as}))
    case 3n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> G(Fl.Op.fun{fn, as}, f(Fl.Op.fun{fn, as}))
    case 4n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> G(Fl.Op.exp{fn, as}, f(Fl.Op.exp{fn, as}))
    case 5n: @+p: Nt.Prim -> @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Op.prim{p, a, b}, f(Fl.Op.prim{p, a, b}))
    case 6n: @+r: Nt.Rel -> @+a: Fl.Atom -> @+b: Fl.Atom -> @+x: Fl.Atom -> @+y: Fl.Atom -> G(Fl.Op.pick{r, a, b, x, y}, f(Fl.Op.pick{r, a, b, x, y}))
    case 7n: @+x: Fl.Atom -> G(Fl.Op.whole{x}, f(Fl.Op.whole{x}))
    case _: Unit

def op.at.f(+idx: Nat, -R: Type, o: Fl.Op, -f: Fl.Op -> R, -d: Fl.Op -> R, -G: Fl.Op -> R -> Type,
  hd: @+x: Fl.Op -> G(x, d(x)),
  e: {op.mask_f(idx, R, f, d) == op.def_f(R, d) : Fl.Op -> R},
  hit: Op.HitF(idx, R, f, G)) -> G(o, f(o)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      P.at.f(idx, 0n, R, f(Fl.Op.tup{q, a, b}), d(Fl.Op.tup{q, a, b}), r => G(Fl.Op.tup{q, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.tup{q, a, b}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.tup{q, a, b}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(q, a, b))
    case Fl.Op.con{+a, +b}:
      P.at.f(idx, 1n, R, f(Fl.Op.con{a, b}), d(Fl.Op.con{a, b}), r => G(Fl.Op.con{a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.con{a, b}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.con{a, b}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(a, b))
    case Fl.Op.ctor{+k, +as}:
      P.at.f(idx, 2n, R, f(Fl.Op.ctor{k, as}), d(Fl.Op.ctor{k, as}), r => G(Fl.Op.ctor{k, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.ctor{k, as}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.ctor{k, as}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(k, as))
    case Fl.Op.fun{+fn, +as}:
      P.at.f(idx, 3n, R, f(Fl.Op.fun{fn, as}), d(Fl.Op.fun{fn, as}), r => G(Fl.Op.fun{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.fun{fn, as}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.fun{fn, as}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(fn, as))
    case Fl.Op.exp{+fn, +as}:
      P.at.f(idx, 4n, R, f(Fl.Op.exp{fn, as}), d(Fl.Op.exp{fn, as}), r => G(Fl.Op.exp{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.exp{fn, as}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.exp{fn, as}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(fn, as))
    case Fl.Op.prim{+p, +a, +b}:
      P.at.f(idx, 5n, R, f(Fl.Op.prim{p, a, b}), d(Fl.Op.prim{p, a, b}), r => G(Fl.Op.prim{p, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.prim{p, a, b}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.prim{p, a, b}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(p, a, b))
    case Fl.Op.pick{+r, +a, +b, +x, +y}:
      P.at.f(idx, 6n, R, f(Fl.Op.pick{r, a, b, x, y}), d(Fl.Op.pick{r, a, b, x, y}), r0 => G(Fl.Op.pick{r, a, b, x, y}, r0), n => Op.HitF(n, R, f, G), hd(Fl.Op.pick{r, a, b, x, y}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.pick{r, a, b, x, y}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(r, a, b, x, y))
    case Fl.Op.whole{+x}:
      P.at.f(idx, 7n, R, f(Fl.Op.whole{x}), d(Fl.Op.whole{x}), r => G(Fl.Op.whole{x}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.whole{x}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.whole{x}), op.mask_f(idx, R, f, d), op.def_f(R, d), e), hit, h => h(x))

def op.at(+idx: Nat, o: Fl.Op, -pr: Fl.Op -> Bool, -G: Fl.Op -> Type,
  +h: {pr(o) == True{} : Bool},
  e: {op.mask_f(idx, Bool, pr, _ => False{}) == op.def_f(Bool, _ => False{}) : Fl.Op -> Bool},
  hit: Op.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(o):
  op.at.f(idx, Bool, o, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

# Single-hit dispatch on Fl.Code (24 constructors)
# 0:op 1:push 2:open 3:split 4:unpair 5:pair 6:data 7:rfl 8:mat 9:norm 10:arm 11:more
# 12:num 13:test 14:len 15:at 16:put 17:ret 18:eval 19:app 20:apply 21:jump 22:min 23:stuck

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
  \{Fl.Code.put: +a => +n => +i => +x => +h => +m => P.mask.f(Nat.is_eq(idx, 16n), R, f(Fl.Code.put{a, n, i, x, h, m}), d(Fl.Code.put{a, n, i, x, h, m}));
  \{Fl.Code.ret: +a => P.mask.f(Nat.is_eq(idx, 17n), R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}));
  \{Fl.Code.eval: +a => P.mask.f(Nat.is_eq(idx, 18n), R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}));
  \{Fl.Code.app: +b => +fn => +x => P.mask.f(Nat.is_eq(idx, 19n), R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}));
  \{Fl.Code.apply: +t => +fn => +p => P.mask.f(Nat.is_eq(idx, 20n), R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}));
  \{Fl.Code.jump: +fn => +as => P.mask.f(Nat.is_eq(idx, 21n), R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}));
  \{Fl.Code.min: +a => +b => P.mask.f(Nat.is_eq(idx, 22n), R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}));
  \{Fl.Code.stuck: P.mask.f(Nat.is_eq(idx, 23n), R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def Code.HitF(idx: Nat, -R: Type, f: Fl.Code -> R, G: Fl.Code -> R -> Type) -> Type:
  match idx:
    case 0n: @+o: Fl.Op -> @+c: Fl.Code -> G(Fl.Code.op{o, c}, f(Fl.Code.op{o, c}))
    case 1n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> @+c: Fl.Code -> G(Fl.Code.push{fn, as, c}, f(Fl.Code.push{fn, as, c}))
    case 2n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.open{a, c}, f(Fl.Code.open{a, c}))
    case 3n: @+b: Bool -> @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.split{b, a, c}, f(Fl.Code.split{b, a, c}))
    case 4n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.unpair{a, c}, f(Fl.Code.unpair{a, c}))
    case 5n: @+b: Bool -> @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.pair{b, a, c}, f(Fl.Code.pair{b, a, c}))
    case 6n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.data{a, c}, f(Fl.Code.data{a, c}))
    case 7n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.rfl{a, c}, f(Fl.Code.rfl{a, c}))
    case 8n: @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.mat{a, k, h, m}, f(Fl.Code.mat{a, k, h, m}))
    case 9n: @+a: Fl.Atom -> @+c: Fl.Code -> G(Fl.Code.norm{a, c}, f(Fl.Code.norm{a, c}))
    case 10n: @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h: Fl.Code -> @+o: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.arm{a, k, n, h, o, m}, f(Fl.Code.arm{a, k, n, h, o, m}))
    case 11n: @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.more{a, h, m}, f(Fl.Code.more{a, h, m}))
    case 12n: @+t: Nt.Num -> @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.num{t, a, h, m}, f(Fl.Code.num{t, a, h, m}))
    case 13n: @+r: Nt.Rel -> @+a: Fl.Atom -> @+b: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.test{r, a, b, h, m}, f(Fl.Code.test{r, a, b, h, m}))
    case 14n: @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.len{a, h, m}, f(Fl.Code.len{a, h, m}))
    case 15n: @+a: Fl.Atom -> @+n: Fl.Atom -> @+i: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.at{a, n, i, h, m}, f(Fl.Code.at{a, n, i, h, m}))
    case 16n: @+a: Fl.Atom -> @+n: Fl.Atom -> @+i: Fl.Atom -> @+x: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> G(Fl.Code.put{a, n, i, x, h, m}, f(Fl.Code.put{a, n, i, x, h, m}))
    case 17n: @+a: Fl.Atom -> G(Fl.Code.ret{a}, f(Fl.Code.ret{a}))
    case 18n: @+a: Fl.Atom -> G(Fl.Code.eval{a}, f(Fl.Code.eval{a}))
    case 19n: @+b: Bool -> @+fn: Fl.Atom -> @+x: Fl.Atom -> G(Fl.Code.app{b, fn, x}, f(Fl.Code.app{b, fn, x}))
    case 20n: @+t: Bool -> @+fn: Fl.Atom -> @+p: Fl.Atom -> G(Fl.Code.apply{t, fn, p}, f(Fl.Code.apply{t, fn, p}))
    case 21n: @+fn: Nt.Fn -> @+as: List<&2, Fl.Atom> -> G(Fl.Code.jump{fn, as}, f(Fl.Code.jump{fn, as}))
    case 22n: @+a: Fl.Atom -> @+b: Fl.Atom -> G(Fl.Code.min{a, b}, f(Fl.Code.min{a, b}))
    case 23n: G(Fl.Code.stuck{}, f(Fl.Code.stuck{}))
    case _: Unit

def code.at.f(+idx: Nat, -R: Type, c: Fl.Code, -f: Fl.Code -> R, -d: Fl.Code -> R, -G: Fl.Code -> R -> Type,
  hd: @+x: Fl.Code -> G(x, d(x)),
  e: {code.mask_f(idx, R, f, d) == code.def_f(R, d) : Fl.Code -> R},
  hit: Code.HitF(idx, R, f, G)) -> G(c, f(c)):
  match c:
    case Fl.Code.op{+o, +c0}:
      P.at.f(idx, 0n, R, f(Fl.Code.op{o, c0}), d(Fl.Code.op{o, c0}), r => G(Fl.Code.op{o, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.op{o, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.op{o, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(o, c0))
    case Fl.Code.push{+fn, +as, +c0}:
      P.at.f(idx, 1n, R, f(Fl.Code.push{fn, as, c0}), d(Fl.Code.push{fn, as, c0}), r => G(Fl.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.push{fn, as, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.push{fn, as, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(fn, as, c0))
    case Fl.Code.open{+a, +c0}:
      P.at.f(idx, 2n, R, f(Fl.Code.open{a, c0}), d(Fl.Code.open{a, c0}), r => G(Fl.Code.open{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.open{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.open{a, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, c0))
    case Fl.Code.split{+b, +a, +c0}:
      P.at.f(idx, 3n, R, f(Fl.Code.split{b, a, c0}), d(Fl.Code.split{b, a, c0}), r => G(Fl.Code.split{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.split{b, a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.split{b, a, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(b, a, c0))
    case Fl.Code.unpair{+a, +c0}:
      P.at.f(idx, 4n, R, f(Fl.Code.unpair{a, c0}), d(Fl.Code.unpair{a, c0}), r => G(Fl.Code.unpair{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.unpair{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.unpair{a, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, c0))
    case Fl.Code.pair{+b, +a, +c0}:
      P.at.f(idx, 5n, R, f(Fl.Code.pair{b, a, c0}), d(Fl.Code.pair{b, a, c0}), r => G(Fl.Code.pair{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.pair{b, a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.pair{b, a, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(b, a, c0))
    case Fl.Code.data{+a, +c0}:
      P.at.f(idx, 6n, R, f(Fl.Code.data{a, c0}), d(Fl.Code.data{a, c0}), r => G(Fl.Code.data{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.data{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.data{a, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, c0))
    case Fl.Code.rfl{+a, +c0}:
      P.at.f(idx, 7n, R, f(Fl.Code.rfl{a, c0}), d(Fl.Code.rfl{a, c0}), r => G(Fl.Code.rfl{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.rfl{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.rfl{a, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, c0))
    case Fl.Code.mat{+a, +k, +h0, +m}:
      P.at.f(idx, 8n, R, f(Fl.Code.mat{a, k, h0, m}), d(Fl.Code.mat{a, k, h0, m}), r => G(Fl.Code.mat{a, k, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.mat{a, k, h0, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.mat{a, k, h0, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, k, h0, m))
    case Fl.Code.norm{+a, +c0}:
      P.at.f(idx, 9n, R, f(Fl.Code.norm{a, c0}), d(Fl.Code.norm{a, c0}), r => G(Fl.Code.norm{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.norm{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.norm{a, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, c0))
    case Fl.Code.arm{+a, +k, +n, +h0, +o, +m}:
      P.at.f(idx, 10n, R, f(Fl.Code.arm{a, k, n, h0, o, m}), d(Fl.Code.arm{a, k, n, h0, o, m}), r => G(Fl.Code.arm{a, k, n, h0, o, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.arm{a, k, n, h0, o, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.arm{a, k, n, h0, o, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, k, n, h0, o, m))
    case Fl.Code.more{+a, +h0, +m}:
      P.at.f(idx, 11n, R, f(Fl.Code.more{a, h0, m}), d(Fl.Code.more{a, h0, m}), r => G(Fl.Code.more{a, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.more{a, h0, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.more{a, h0, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, h0, m))
    case Fl.Code.num{+t, +a, +h0, +m}:
      P.at.f(idx, 12n, R, f(Fl.Code.num{t, a, h0, m}), d(Fl.Code.num{t, a, h0, m}), r => G(Fl.Code.num{t, a, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.num{t, a, h0, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.num{t, a, h0, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(t, a, h0, m))
    case Fl.Code.test{+r, +a, +b, +h0, +m}:
      P.at.f(idx, 13n, R, f(Fl.Code.test{r, a, b, h0, m}), d(Fl.Code.test{r, a, b, h0, m}), r0 => G(Fl.Code.test{r, a, b, h0, m}, r0), n => Code.HitF(n, R, f, G), hd(Fl.Code.test{r, a, b, h0, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.test{r, a, b, h0, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(r, a, b, h0, m))
    case Fl.Code.len{+a, +h0, +m}:
      P.at.f(idx, 14n, R, f(Fl.Code.len{a, h0, m}), d(Fl.Code.len{a, h0, m}), r => G(Fl.Code.len{a, h0, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.len{a, h0, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.len{a, h0, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, h0, m))
    case Fl.Code.at{+a, +n, +i, +h0, +m}:
      P.at.f(idx, 15n, R, f(Fl.Code.at{a, n, i, h0, m}), d(Fl.Code.at{a, n, i, h0, m}), r => G(Fl.Code.at{a, n, i, h0, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.at{a, n, i, h0, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.at{a, n, i, h0, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, n, i, h0, m))
    case Fl.Code.put{+a, +n, +i, +x, +h0, +m}:
      P.at.f(idx, 16n, R, f(Fl.Code.put{a, n, i, x, h0, m}), d(Fl.Code.put{a, n, i, x, h0, m}), r => G(Fl.Code.put{a, n, i, x, h0, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.put{a, n, i, x, h0, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.put{a, n, i, x, h0, m}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, n, i, x, h0, m))
    case Fl.Code.ret{+a}:
      P.at.f(idx, 17n, R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}), r => G(Fl.Code.ret{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.ret{a}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.ret{a}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a))
    case Fl.Code.eval{+a}:
      P.at.f(idx, 18n, R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}), r => G(Fl.Code.eval{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.eval{a}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.eval{a}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a))
    case Fl.Code.app{+b, +fn, +x}:
      P.at.f(idx, 19n, R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}), r => G(Fl.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.app{b, fn, x}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.app{b, fn, x}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(b, fn, x))
    case Fl.Code.apply{+t, +fn, +p}:
      P.at.f(idx, 20n, R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}), r => G(Fl.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.apply{t, fn, p}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.apply{t, fn, p}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(t, fn, p))
    case Fl.Code.jump{+fn, +as}:
      P.at.f(idx, 21n, R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}), r => G(Fl.Code.jump{fn, as}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.jump{fn, as}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.jump{fn, as}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(fn, as))
    case Fl.Code.min{+a, +b}:
      P.at.f(idx, 22n, R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}), r => G(Fl.Code.min{a, b}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.min{a, b}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.min{a, b}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(a, b))
    case Fl.Code.stuck{}:
      P.at.f(idx, 23n, R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{}), r => G(Fl.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.stuck{}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.stuck{}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h)

def code.at(+idx: Nat, c: Fl.Code, -pr: Fl.Code -> Bool, -G: Fl.Code -> Type,
  +h: {pr(c) == True{} : Bool},
  e: {code.mask_f(idx, Bool, pr, _ => False{}) == code.def_f(Bool, _ => False{}) : Fl.Code -> Bool},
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
  \{Fl.Code.put: +a => +n => +i => +x => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 16n), Nat.is_eq(i1, 16n)), R, f(Fl.Code.put{a, n, i, x, h, m}), d(Fl.Code.put{a, n, i, x, h, m}));
  \{Fl.Code.ret: +a => P.mask.f(Bool.or(Nat.is_eq(i0, 17n), Nat.is_eq(i1, 17n)), R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}));
  \{Fl.Code.eval: +a => P.mask.f(Bool.or(Nat.is_eq(i0, 18n), Nat.is_eq(i1, 18n)), R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}));
  \{Fl.Code.app: +b => +fn => +x => P.mask.f(Bool.or(Nat.is_eq(i0, 19n), Nat.is_eq(i1, 19n)), R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}));
  \{Fl.Code.apply: +t => +fn => +p => P.mask.f(Bool.or(Nat.is_eq(i0, 20n), Nat.is_eq(i1, 20n)), R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}));
  \{Fl.Code.jump: +fn => +as => P.mask.f(Bool.or(Nat.is_eq(i0, 21n), Nat.is_eq(i1, 21n)), R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}));
  \{Fl.Code.min: +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 22n), Nat.is_eq(i1, 22n)), R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}));
  \{Fl.Code.stuck: P.mask.f(Bool.or(Nat.is_eq(i0, 23n), Nat.is_eq(i1, 23n)), R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.at.f2(+i0: Nat, +i1: Nat, -R: Type, c: Fl.Code, -f: Fl.Code -> R, -d: Fl.Code -> R, -G: Fl.Code -> R -> Type,
  hd: @+x: Fl.Code -> G(x, d(x)),
  e: {code.mask_f2(i0, i1, R, f, d) == code.def_f(R, d) : Fl.Code -> R},
  h0: Code.HitF(i0, R, f, G),
  h1: Code.HitF(i1, R, f, G)) -> G(c, f(c)):
  match c:
    case Fl.Code.op{+o, +c0}: P.at.f2(i0, i1, 0n, R, f(Fl.Code.op{o, c0}), d(Fl.Code.op{o, c0}), r => G(Fl.Code.op{o, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.op{o, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.op{o, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(o, c0))
    case Fl.Code.push{+fn, +as, +c0}: P.at.f2(i0, i1, 1n, R, f(Fl.Code.push{fn, as, c0}), d(Fl.Code.push{fn, as, c0}), r => G(Fl.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.push{fn, as, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.push{fn, as, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(fn, as, c0))
    case Fl.Code.open{+a, +c0}: P.at.f2(i0, i1, 2n, R, f(Fl.Code.open{a, c0}), d(Fl.Code.open{a, c0}), r => G(Fl.Code.open{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.open{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.open{a, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, c0))
    case Fl.Code.split{+b, +a, +c0}: P.at.f2(i0, i1, 3n, R, f(Fl.Code.split{b, a, c0}), d(Fl.Code.split{b, a, c0}), r => G(Fl.Code.split{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.split{b, a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.split{b, a, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(b, a, c0))
    case Fl.Code.unpair{+a, +c0}: P.at.f2(i0, i1, 4n, R, f(Fl.Code.unpair{a, c0}), d(Fl.Code.unpair{a, c0}), r => G(Fl.Code.unpair{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.unpair{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.unpair{a, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, c0))
    case Fl.Code.pair{+b, +a, +c0}: P.at.f2(i0, i1, 5n, R, f(Fl.Code.pair{b, a, c0}), d(Fl.Code.pair{b, a, c0}), r => G(Fl.Code.pair{b, a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.pair{b, a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.pair{b, a, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(b, a, c0))
    case Fl.Code.data{+a, +c0}: P.at.f2(i0, i1, 6n, R, f(Fl.Code.data{a, c0}), d(Fl.Code.data{a, c0}), r => G(Fl.Code.data{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.data{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.data{a, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, c0))
    case Fl.Code.rfl{+a, +c0}: P.at.f2(i0, i1, 7n, R, f(Fl.Code.rfl{a, c0}), d(Fl.Code.rfl{a, c0}), r => G(Fl.Code.rfl{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.rfl{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.rfl{a, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, c0))
    case Fl.Code.mat{+a, +k, +h00, +m}: P.at.f2(i0, i1, 8n, R, f(Fl.Code.mat{a, k, h00, m}), d(Fl.Code.mat{a, k, h00, m}), r => G(Fl.Code.mat{a, k, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.mat{a, k, h00, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.mat{a, k, h00, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, k, h00, m))
    case Fl.Code.norm{+a, +c0}: P.at.f2(i0, i1, 9n, R, f(Fl.Code.norm{a, c0}), d(Fl.Code.norm{a, c0}), r => G(Fl.Code.norm{a, c0}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.norm{a, c0}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.norm{a, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, c0))
    case Fl.Code.arm{+a, +k, +n, +h00, +o, +m}: P.at.f2(i0, i1, 10n, R, f(Fl.Code.arm{a, k, n, h00, o, m}), d(Fl.Code.arm{a, k, n, h00, o, m}), r => G(Fl.Code.arm{a, k, n, h00, o, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.arm{a, k, n, h00, o, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.arm{a, k, n, h00, o, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, k, n, h00, o, m))
    case Fl.Code.more{+a, +h00, +m}: P.at.f2(i0, i1, 11n, R, f(Fl.Code.more{a, h00, m}), d(Fl.Code.more{a, h00, m}), r => G(Fl.Code.more{a, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.more{a, h00, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.more{a, h00, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, h00, m))
    case Fl.Code.num{+t, +a, +h00, +m}: P.at.f2(i0, i1, 12n, R, f(Fl.Code.num{t, a, h00, m}), d(Fl.Code.num{t, a, h00, m}), r => G(Fl.Code.num{t, a, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.num{t, a, h00, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.num{t, a, h00, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(t, a, h00, m))
    case Fl.Code.test{+r, +a, +b, +h00, +m}: P.at.f2(i0, i1, 13n, R, f(Fl.Code.test{r, a, b, h00, m}), d(Fl.Code.test{r, a, b, h00, m}), r0 => G(Fl.Code.test{r, a, b, h00, m}, r0), n => Code.HitF(n, R, f, G), hd(Fl.Code.test{r, a, b, h00, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.test{r, a, b, h00, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(r, a, b, h00, m))
    case Fl.Code.len{+a, +h00, +m}: P.at.f2(i0, i1, 14n, R, f(Fl.Code.len{a, h00, m}), d(Fl.Code.len{a, h00, m}), r => G(Fl.Code.len{a, h00, m}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.len{a, h00, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.len{a, h00, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, h00, m))
    case Fl.Code.at{+a, +n, +i, +h00, +m}: P.at.f2(i0, i1, 15n, R, f(Fl.Code.at{a, n, i, h00, m}), d(Fl.Code.at{a, n, i, h00, m}), r => G(Fl.Code.at{a, n, i, h00, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.at{a, n, i, h00, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.at{a, n, i, h00, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, n, i, h00, m))
    case Fl.Code.put{+a, +n, +i, +x, +h00, +m}: P.at.f2(i0, i1, 16n, R, f(Fl.Code.put{a, n, i, x, h00, m}), d(Fl.Code.put{a, n, i, x, h00, m}), r => G(Fl.Code.put{a, n, i, x, h00, m}, r), n0 => Code.HitF(n0, R, f, G), hd(Fl.Code.put{a, n, i, x, h00, m}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.put{a, n, i, x, h00, m}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, n, i, x, h00, m))
    case Fl.Code.ret{+a}: P.at.f2(i0, i1, 17n, R, f(Fl.Code.ret{a}), d(Fl.Code.ret{a}), r => G(Fl.Code.ret{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.ret{a}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.ret{a}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a))
    case Fl.Code.eval{+a}: P.at.f2(i0, i1, 18n, R, f(Fl.Code.eval{a}), d(Fl.Code.eval{a}), r => G(Fl.Code.eval{a}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.eval{a}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.eval{a}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a))
    case Fl.Code.app{+b, +fn, +x}: P.at.f2(i0, i1, 19n, R, f(Fl.Code.app{b, fn, x}), d(Fl.Code.app{b, fn, x}), r => G(Fl.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.app{b, fn, x}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.app{b, fn, x}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(b, fn, x))
    case Fl.Code.apply{+t, +fn, +p}: P.at.f2(i0, i1, 20n, R, f(Fl.Code.apply{t, fn, p}), d(Fl.Code.apply{t, fn, p}), r => G(Fl.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.apply{t, fn, p}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.apply{t, fn, p}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(t, fn, p))
    case Fl.Code.jump{+fn, +as}: P.at.f2(i0, i1, 21n, R, f(Fl.Code.jump{fn, as}), d(Fl.Code.jump{fn, as}), r => G(Fl.Code.jump{fn, as}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.jump{fn, as}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.jump{fn, as}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(fn, as))
    case Fl.Code.min{+a, +b}: P.at.f2(i0, i1, 22n, R, f(Fl.Code.min{a, b}), d(Fl.Code.min{a, b}), r => G(Fl.Code.min{a, b}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.min{a, b}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.min{a, b}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(a, b))
    case Fl.Code.stuck{}: P.at.f2(i0, i1, 23n, R, f(Fl.Code.stuck{}), d(Fl.Code.stuck{}), r => G(Fl.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Fl.Code.stuck{}), Equal.cong(Fl.Code -> R, R, g => g(Fl.Code.stuck{}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h)

def code.at2(+i0: Nat, +i1: Nat, c: Fl.Code, -pr: Fl.Code -> Bool, -G: Fl.Code -> Type,
  +h: {pr(c) == True{} : Bool},
  e: {code.mask_f2(i0, i1, Bool, pr, _ => False{}) == code.def_f(Bool, _ => False{}) : Fl.Code -> Bool},
  h0: Code.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Code.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(c):
  code.at.f2(i0, i1, Bool, c, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def code.at.m(+idx: Nat, -A: Data, c: Fl.Code, -pr: Fl.Code -> Maybe<&2, A>, -w: A, -G: Fl.Code -> Type,
  +h: {pr(c) == Some{w} : Maybe<&2, A>},
  e: {code.mask_f(idx, Maybe<&2, A>, pr, _ => None{}) == code.def_f(Maybe<&2, A>, _ => None{}) : Fl.Code -> Maybe<&2, A>},
  hit: Code.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(c):
  code.at.f(idx, Maybe<&2, A>, c, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

def code.at.m2(+i0: Nat, +i1: Nat, -A: Data, c: Fl.Code, -pr: Fl.Code -> Maybe<&2, A>, -w: A, -G: Fl.Code -> Type,
  +h: {pr(c) == Some{w} : Maybe<&2, A>},
  e: {code.mask_f2(i0, i1, Maybe<&2, A>, pr, _ => None{}) == code.def_f(Maybe<&2, A>, _ => None{}) : Fl.Code -> Maybe<&2, A>},
  h0: Code.HitF(i0, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u)),
  h1: Code.HitF(i1, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(c):
  code.at.f2(i0, i1, Maybe<&2, A>, c, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, h0, h1)(h)

# Eliminators for Fl.Val.view (6 Some shapes + 1 uniform None fallback on 9 ctors)
# ---------------------------------------------------------------------------------

def val.view.elim(v: Fl.Val, -G: Fl.Val -> Maybe<&2, Fl.View> -> Type,
  h_ctor: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> G(Fl.Val.ctor{k, vs}, Some{Fl.View{k, vs}}),
  h_zero: G(Fl.Val.nat{0n}, Some{Fl.View{Nt.Name.zero(), Fl.Val.nil{}}}),
  h_succ: @+n: Nat -> G(Fl.Val.nat{1n+n}, Some{Fl.View{Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}}}),
  h_u32: @+w: Word(32n) -> G(Fl.Val.u32{U32{w}}, Some{Fl.View{Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, w}, Fl.Val.nil{}}}}),
  h_wnil: G(Fl.Val.word{0n, WNil{}}, Some{Fl.View{Pg.Program.name.wnil(), Fl.Val.nil{}}}),
  h_wcon: @+n: Nat -> @+b: Bool -> @+w: Word(n) -> G(Fl.Val.word{1n+n, WCon{b, w}}, Some{Fl.View{Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}}}),
  h_none: @+u: Fl.Val -> G(u, None{})) -> G(v, Fl.Val.view(v)):
  match v:
    case Fl.Val.ctor{+k, +vs}: h_ctor(k, vs)
    case Fl.Val.nat{0n}: h_zero
    case Fl.Val.nat{1n+(+n)}: h_succ(n)
    case Fl.Val.u32{U32{+w}}: h_u32(w)
    case Fl.Val.word{0n, WNil{}}: h_wnil
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}: h_wcon(n, b, w)
    case Fl.Val.lab{+k}: h_none(Fl.Val.lab{k})
    case Fl.Val.rfl{}: h_none(Fl.Val.rfl{})
    case Fl.Val.opq{}: h_none(Fl.Val.opq{})
    case Fl.Val.tup{+q, +a, +b}: h_none(Fl.Val.tup{q, a, b})
    case Fl.Val.odd{+k}: h_none(Fl.Val.odd{k})
    case Fl.Val.fun{+fn, +vs}: h_none(Fl.Val.fun{fn, vs})
    case Fl.Val.exp{+fn, +vs}: h_none(Fl.Val.exp{fn, vs})
    case Fl.Val.nil{}: h_none(Fl.Val.nil{})
    case Fl.Val.con{+a, +b}: h_none(Fl.Val.con{a, b})

def val.view.some(v: Fl.Val, -w: Fl.View, -G: Fl.Val -> Type,
  +h: {Fl.Val.view(v) == Some{w} : Maybe<&2, Fl.View>},
  h_ctor: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> @+e: {Some{Fl.View{k, vs}} == Some{w} : Maybe<&2, Fl.View>} -> G(Fl.Val.ctor{k, vs}),
  h_zero: @+e: {Some{Fl.View{Nt.Name.zero(), Fl.Val.nil{}}} == Some{w} : Maybe<&2, Fl.View>} -> G(Fl.Val.nat{0n}),
  h_succ: @+n: Nat -> @+e: {Some{Fl.View{Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}}} == Some{w} : Maybe<&2, Fl.View>} -> G(Fl.Val.nat{1n+n}),
  h_u32: @+u: Word(32n) -> @+e: {Some{Fl.View{Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, u}, Fl.Val.nil{}}}} == Some{w} : Maybe<&2, Fl.View>} -> G(Fl.Val.u32{U32{u}}),
  h_wnil: @+e: {Some{Fl.View{Pg.Program.name.wnil(), Fl.Val.nil{}}} == Some{w} : Maybe<&2, Fl.View>} -> G(Fl.Val.word{0n, WNil{}}),
  h_wcon: @+n: Nat -> @+b: Bool -> @+u: Word(n) -> @+e: {Some{Fl.View{Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{n, u}, Fl.Val.nil{}}}}} == Some{w} : Maybe<&2, Fl.View>} -> G(Fl.Val.word{1n+n, WCon{b, u}})) -> G(v):
  val.view.elim(v, u => m => @+e: {m == Some{w} : Maybe<&2, Fl.View>} -> G(u),
    h_ctor, h_zero, h_succ, h_u32, h_wnil, h_wcon,
    u => hm => K.none.some(Fl.View, G(u), w, hm))(h)

# Shared relation/accumulator cast helpers
# ----------------------------------------

def rel_cast(-R1: Type, -R2: Type, -Rel: R1 -> R2 -> Type, -l: R1, -ls: R1, -r: R2, -rs: R2,
  el: {l == ls : R1}, er: {r == rs : R2}, h: Rel(ls, rs)) -> Rel(l, r):
  %Equal.sym(R1, l, ls, el) : Rel(_, r)
  %Equal.sym(R2, r, rs, er) : Rel(ls, _)
  h

def acc_cast(-A: Data, -G: A -> Type, -x: A, -y: A, e: {x == y : A}, h: G(y)) -> G(x):
  %Equal.sym(A, x, y, e) : G(_)
  h

def p2_map(-A: Data, -B: Data, -A2: Data, -B2: Data, fa: A -> A2, fb: B -> B2, p: K.P2(A, B)) -> K.P2(A2, B2):
  (a, b) = p
  (fa(a), fb(b))

def p3_map(-A: Data, -B: Data, -D: Data, -A2: Data, -B2: Data, -D2: Data, fa: A -> A2, fb: B -> B2, fd: D -> D2, p: K.P2(A, K.P2(B, D))) -> K.P2(A2, K.P2(B2, D2)):
  (a, (b, d)) = p
  (fa(a), (fb(b), fd(d)))

def p4_map(-A: Data, -B: Data, -D: Data, -E: Data, -A2: Data, -B2: Data, -D2: Data, -E2: Data,
  fa: A -> A2, fb: B -> B2, fd: D -> D2, fe: E -> E2, p: K.P2(A, K.P2(B, K.P2(D, E)))) -> K.P2(A2, K.P2(B2, K.P2(D2, E2))):
  (a, (b, (d, e))) = p
  (fa(a), (fb(b), (fd(d), fe(e))))

# Structural shape, catamorphism & accumulator kit for Fl.Val (13 ctors)
# ----------------------------------------------------------------------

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

def val.cata_step(~C: Data, ~R: Type,
  ~f0: C -> Val.K0 -> R,
  ~ftup: C -> Bk.Quan -> R -> R -> R,
  ~fctor: C -> List<&2, Word(8n)> -> R -> R,
  ~ffun: C -> Nt.Fn -> R -> R,
  ~fexp: C -> Nt.Fn -> R -> R,
  ~fcon: C -> R -> R -> R,
  ~F: C -> Fl.Val -> R, +c: C) -> Fl.Val -> R:
  \{Fl.Val.lab: k => f0(c, VK0.lab{k});
  \{Fl.Val.rfl: f0(c, VK0.rfl{});
  \{Fl.Val.opq: f0(c, VK0.opq{});
  \{Fl.Val.tup: q => a => b => ftup(c, q, F(c, a), F(c, b));
  \{Fl.Val.ctor: k => vs => fctor(c, k, F(c, vs));
  \{Fl.Val.nat: n => f0(c, VK0.nat{n});
  \{Fl.Val.u32: \{U32: w => f0(c, VK0.u32{U32{w}}); \{}};
  \{Fl.Val.word: n => w => f0(c, VK0.word{n, w});
  \{Fl.Val.odd: k => f0(c, VK0.odd{k});
  \{Fl.Val.fun: fn => vs => ffun(c, fn, F(c, vs));
  \{Fl.Val.exp: fn => vs => fexp(c, fn, F(c, vs));
  \{Fl.Val.nil: f0(c, VK0.nil{});
  \{Fl.Val.con: a => b => fcon(c, F(c, a), F(c, b)); \{}}}}}}}}}}}}}}

def val.cata_rel(~C: Data, ~R1: Type, ~R2: Type, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Val.K0 -> R1, ~g0: C -> Val.K0 -> R2,
  ~ftup: C -> Bk.Quan -> R1 -> R1 -> R1, ~gtup: C -> Bk.Quan -> R2 -> R2 -> R2,
  ~fctor: C -> List<&2, Word(8n)> -> R1 -> R1, ~gctor: C -> List<&2, Word(8n)> -> R2 -> R2,
  ~ffun: C -> Nt.Fn -> R1 -> R1, ~gfun: C -> Nt.Fn -> R2 -> R2,
  ~fexp: C -> Nt.Fn -> R1 -> R1, ~gexp: C -> Nt.Fn -> R2 -> R2,
  ~fcon: C -> R1 -> R1 -> R1, ~gcon: C -> R2 -> R2 -> R2,
  ~F: C -> Fl.Val -> R1, ~G: C -> Fl.Val -> R2,
  ~eF: @+c: C -> {val.def_f(R1, F(c)) == val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c) : Fl.Val -> R1},
  ~eG: @+c: C -> {val.def_f(R2, G(c)) == val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c) : Fl.Val -> R2},
  ~h0: @+c: C -> @+k: Val.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~htup: @+c: C -> @+q: Bk.Quan -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, ftup(c, q, x1, y1), gtup(c, q, x2, y2)),
  ~hctor: @+c: C -> @+k: List<&2, Word(8n)> -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, fctor(c, k, x1), gctor(c, k, x2)),
  ~hfun: @+c: C -> @+fn: Nt.Fn -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, ffun(c, fn, x1), gfun(c, fn, x2)),
  ~hexp: @+c: C -> @+fn: Nt.Fn -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, fexp(c, fn, x1), gexp(c, fn, x2)),
  ~hcon: @+c: C -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, fcon(c, x1, y1), gcon(c, x2, y2)),
  v: Fl.Val, +c: C) -> Rel(c, F(c, v), G(c, v)):
  match v:
    case Fl.Val.lab{+k}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.lab{k}), f0(c, VK0.lab{k}), G(c, Fl.Val.lab{k}), g0(c, VK0.lab{k}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.lab{k}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.lab{k}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.lab{k}))
    case Fl.Val.rfl{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.rfl{}), f0(c, VK0.rfl{}), G(c, Fl.Val.rfl{}), g0(c, VK0.rfl{}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.rfl{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.rfl{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.rfl{}))
    case Fl.Val.opq{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.opq{}), f0(c, VK0.opq{}), G(c, Fl.Val.opq{}), g0(c, VK0.opq{}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.opq{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.opq{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.opq{}))
    case Fl.Val.nat{+n}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.nat{n}), f0(c, VK0.nat{n}), G(c, Fl.Val.nat{n}), g0(c, VK0.nat{n}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.nat{n}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.nat{n}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.nat{n}))
    case Fl.Val.u32{U32{+w}}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.u32{U32{w}}), f0(c, VK0.u32{U32{w}}), G(c, Fl.Val.u32{U32{w}}), g0(c, VK0.u32{U32{w}}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.u32{U32{w}}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.u32{U32{w}}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.u32{U32{w}}))
    case Fl.Val.word{+n, +w}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.word{n, w}), f0(c, VK0.word{n, w}), G(c, Fl.Val.word{n, w}), g0(c, VK0.word{n, w}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.word{n, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.word{n, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.word{n, w}))
    case Fl.Val.odd{+k}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.odd{k}), f0(c, VK0.odd{k}), G(c, Fl.Val.odd{k}), g0(c, VK0.odd{k}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.odd{k}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.odd{k}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.odd{k}))
    case Fl.Val.nil{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.nil{}), f0(c, VK0.nil{}), G(c, Fl.Val.nil{}), g0(c, VK0.nil{}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.nil{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.nil{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.nil{}))
    case Fl.Val.tup{+q, +a, +b}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.tup{q, a, b}), ftup(c, q, F(c, a), F(c, b)), G(c, Fl.Val.tup{q, a, b}), gtup(c, q, G(c, a), G(c, b)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.tup{q, a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.tup{q, a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), htup(c, q, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, a, c), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, b, c)))
    case Fl.Val.ctor{+k, +vs}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.ctor{k, vs}), fctor(c, k, F(c, vs)), G(c, Fl.Val.ctor{k, vs}), gctor(c, k, G(c, vs)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.ctor{k, vs}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.ctor{k, vs}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hctor(c, k, F(c, vs), G(c, vs), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c)))
    case Fl.Val.fun{+fn, +vs}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.fun{fn, vs}), ffun(c, fn, F(c, vs)), G(c, Fl.Val.fun{fn, vs}), gfun(c, fn, G(c, vs)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.fun{fn, vs}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.fun{fn, vs}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hfun(c, fn, F(c, vs), G(c, vs), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c)))
    case Fl.Val.exp{+fn, +vs}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.exp{fn, vs}), fexp(c, fn, F(c, vs)), G(c, Fl.Val.exp{fn, vs}), gexp(c, fn, G(c, vs)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.exp{fn, vs}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.exp{fn, vs}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hexp(c, fn, F(c, vs), G(c, vs), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c)))
    case Fl.Val.con{+a, +b}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.con{a, b}), fcon(c, F(c, a), F(c, b)), G(c, Fl.Val.con{a, b}), gcon(c, G(c, a), G(c, b)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.con{a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.con{a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hcon(c, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, a, c), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, b, c)))

def val.cata_drel(~C: Data, ~R1: Data, ~R2: Data, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Val.K0 -> R1, ~g0: C -> Val.K0 -> R2,
  ~ftup: C -> Bk.Quan -> R1 -> R1 -> R1, ~gtup: C -> Bk.Quan -> R2 -> R2 -> R2,
  ~fctor: C -> List<&2, Word(8n)> -> R1 -> R1, ~gctor: C -> List<&2, Word(8n)> -> R2 -> R2,
  ~ffun: C -> Nt.Fn -> R1 -> R1, ~gfun: C -> Nt.Fn -> R2 -> R2,
  ~fexp: C -> Nt.Fn -> R1 -> R1, ~gexp: C -> Nt.Fn -> R2 -> R2,
  ~fcon: C -> R1 -> R1 -> R1, ~gcon: C -> R2 -> R2 -> R2,
  ~F: C -> Fl.Val -> R1, ~G: C -> Fl.Val -> R2,
  ~eF: @+c: C -> {val.def_f(R1, F(c)) == val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c) : Fl.Val -> R1},
  ~eG: @+c: C -> {val.def_f(R2, G(c)) == val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c) : Fl.Val -> R2},
  ~h0: @+c: C -> @+k: Val.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~htup: @+c: C -> @+q: Bk.Quan -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, ftup(c, q, x1, y1), gtup(c, q, x2, y2)),
  ~hctor: @+c: C -> @+k: List<&2, Word(8n)> -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, fctor(c, k, x1), gctor(c, k, x2)),
  ~hfun: @+c: C -> @+fn: Nt.Fn -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, ffun(c, fn, x1), gfun(c, fn, x2)),
  ~hexp: @+c: C -> @+fn: Nt.Fn -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, fexp(c, fn, x1), gexp(c, fn, x2)),
  ~hcon: @+c: C -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, fcon(c, x1, y1), gcon(c, x2, y2)),
  v: Fl.Val, +c: C) -> Rel(c, F(c, v), G(c, v)):
  match v:
    case Fl.Val.lab{+k}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.lab{k}), f0(c, VK0.lab{k}), G(c, Fl.Val.lab{k}), g0(c, VK0.lab{k}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.lab{k}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.lab{k}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.lab{k}))
    case Fl.Val.rfl{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.rfl{}), f0(c, VK0.rfl{}), G(c, Fl.Val.rfl{}), g0(c, VK0.rfl{}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.rfl{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.rfl{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.rfl{}))
    case Fl.Val.opq{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.opq{}), f0(c, VK0.opq{}), G(c, Fl.Val.opq{}), g0(c, VK0.opq{}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.opq{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.opq{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.opq{}))
    case Fl.Val.nat{+n}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.nat{n}), f0(c, VK0.nat{n}), G(c, Fl.Val.nat{n}), g0(c, VK0.nat{n}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.nat{n}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.nat{n}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.nat{n}))
    case Fl.Val.u32{U32{+w}}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.u32{U32{w}}), f0(c, VK0.u32{U32{w}}), G(c, Fl.Val.u32{U32{w}}), g0(c, VK0.u32{U32{w}}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.u32{U32{w}}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.u32{U32{w}}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.u32{U32{w}}))
    case Fl.Val.word{+n, +w}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.word{n, w}), f0(c, VK0.word{n, w}), G(c, Fl.Val.word{n, w}), g0(c, VK0.word{n, w}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.word{n, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.word{n, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.word{n, w}))
    case Fl.Val.odd{+k}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.odd{k}), f0(c, VK0.odd{k}), G(c, Fl.Val.odd{k}), g0(c, VK0.odd{k}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.odd{k}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.odd{k}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.odd{k}))
    case Fl.Val.nil{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.nil{}), f0(c, VK0.nil{}), G(c, Fl.Val.nil{}), g0(c, VK0.nil{}), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.nil{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.nil{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), h0(c, VK0.nil{}))
    case Fl.Val.tup{+q, +a, +b}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.tup{q, a, b}), ftup(c, q, F(c, a), F(c, b)), G(c, Fl.Val.tup{q, a, b}), gtup(c, q, G(c, a), G(c, b)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.tup{q, a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.tup{q, a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), htup(c, q, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, a, c), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, b, c)))
    case Fl.Val.ctor{+k, +vs}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.ctor{k, vs}), fctor(c, k, F(c, vs)), G(c, Fl.Val.ctor{k, vs}), gctor(c, k, G(c, vs)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.ctor{k, vs}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.ctor{k, vs}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hctor(c, k, F(c, vs), G(c, vs), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c)))
    case Fl.Val.fun{+fn, +vs}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.fun{fn, vs}), ffun(c, fn, F(c, vs)), G(c, Fl.Val.fun{fn, vs}), gfun(c, fn, G(c, vs)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.fun{fn, vs}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.fun{fn, vs}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hfun(c, fn, F(c, vs), G(c, vs), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c)))
    case Fl.Val.exp{+fn, +vs}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.exp{fn, vs}), fexp(c, fn, F(c, vs)), G(c, Fl.Val.exp{fn, vs}), gexp(c, fn, G(c, vs)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.exp{fn, vs}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.exp{fn, vs}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hexp(c, fn, F(c, vs), G(c, vs), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, vs, c)))
    case Fl.Val.con{+a, +b}: rel_cast(R1, R2, Rel(c), F(c, Fl.Val.con{a, b}), fcon(c, F(c, a), F(c, b)), G(c, Fl.Val.con{a, b}), gcon(c, G(c, a), G(c, b)), Equal.cong(Fl.Val -> R1, R1, f => f(Fl.Val.con{a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c), eF(c)), Equal.cong(Fl.Val -> R2, R2, f => f(Fl.Val.con{a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c), eG(c)), hcon(c, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, a, c), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, b, c)))

def val.cata_eq(~C: Data, ~R: Type,
  ~f0: C -> Val.K0 -> R, ~g0: C -> Val.K0 -> R,
  ~ftup: C -> Bk.Quan -> R -> R -> R, ~gtup: C -> Bk.Quan -> R -> R -> R,
  ~fctor: C -> List<&2, Word(8n)> -> R -> R, ~gctor: C -> List<&2, Word(8n)> -> R -> R,
  ~ffun: C -> Nt.Fn -> R -> R, ~gfun: C -> Nt.Fn -> R -> R,
  ~fexp: C -> Nt.Fn -> R -> R, ~gexp: C -> Nt.Fn -> R -> R,
  ~fcon: C -> R -> R -> R, ~gcon: C -> R -> R -> R,
  ~F: C -> Fl.Val -> R, ~G: C -> Fl.Val -> R,
  ~eF: @+c: C -> {val.def_f(R, F(c)) == val.cata_step(~C, ~R, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~F, c) : Fl.Val -> R},
  ~eG: @+c: C -> {val.def_f(R, G(c)) == val.cata_step(~C, ~R, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~G, c) : Fl.Val -> R},
  ~h0: @+c: C -> @+k: Val.K0 -> {f0(c, k) == g0(c, k) : R},
  ~htup: @+c: C -> @+q: Bk.Quan -> @-x: R -> @-y: R -> {ftup(c, q, x, y) == gtup(c, q, x, y) : R},
  ~hctor: @+c: C -> @+k: List<&2, Word(8n)> -> @-x: R -> {fctor(c, k, x) == gctor(c, k, x) : R},
  ~hfun: @+c: C -> @+fn: Nt.Fn -> @-x: R -> {ffun(c, fn, x) == gfun(c, fn, x) : R},
  ~hexp: @+c: C -> @+fn: Nt.Fn -> @-x: R -> {fexp(c, fn, x) == gexp(c, fn, x) : R},
  ~hcon: @+c: C -> @-x: R -> @-y: R -> {fcon(c, x, y) == gcon(c, x, y) : R},
  v: Fl.Val, +c: C) -> {F(c, v) == G(c, v) : R}:
  val.cata_rel(~C, ~R, ~R, ~(_ => a => b => {a == b : R}), ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0,
    ~(c0 => q => x1 => x2 => y1 => y2 => ex => ey => (%Equal.sym(R, x1, x2, ex) : {ftup(c0, q, _, y1) == gtup(c0, q, x2, y2) : R}; %Equal.sym(R, y1, y2, ey) : {ftup(c0, q, x2, _) == gtup(c0, q, x2, y2) : R}; htup(c0, q, x2, y2))),
    ~(c0 => k => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {fctor(c0, k, _) == gctor(c0, k, x2) : R}; hctor(c0, k, x2))),
    ~(c0 => fn => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {ffun(c0, fn, _) == gfun(c0, fn, x2) : R}; hfun(c0, fn, x2))),
    ~(c0 => fn => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {fexp(c0, fn, _) == gexp(c0, fn, x2) : R}; hexp(c0, fn, x2))),
    ~(c0 => x1 => x2 => y1 => y2 => ex => ey => (%Equal.sym(R, x1, x2, ex) : {fcon(c0, _, y1) == gcon(c0, x2, y2) : R}; %Equal.sym(R, y1, y2, ey) : {fcon(c0, x2, _) == gcon(c0, x2, y2) : R}; hcon(c0, x2, y2))),
    v, c)

def val.bool_imp(~C: Data,
  ~f0: C -> Val.K0 -> Bool, ~g0: C -> Val.K0 -> Bool,
  ~ftup: C -> Bk.Quan -> Bool -> Bool -> Bool, ~gtup: C -> Bk.Quan -> Bool -> Bool -> Bool,
  ~fctor: C -> List<&2, Word(8n)> -> Bool -> Bool, ~gctor: C -> List<&2, Word(8n)> -> Bool -> Bool,
  ~ffun: C -> Nt.Fn -> Bool -> Bool, ~gfun: C -> Nt.Fn -> Bool -> Bool,
  ~fexp: C -> Nt.Fn -> Bool -> Bool, ~gexp: C -> Nt.Fn -> Bool -> Bool,
  ~fcon: C -> Bool -> Bool -> Bool, ~gcon: C -> Bool -> Bool -> Bool,
  ~P: C -> Fl.Val -> Bool, ~Q: C -> Fl.Val -> Bool,
  ~eP: @+c: C -> {val.def_f(Bool, P(c)) == val.cata_step(~C, ~Bool, ~f0, ~ftup, ~fctor, ~ffun, ~fexp, ~fcon, ~P, c) : Fl.Val -> Bool},
  ~eQ: @+c: C -> {val.def_f(Bool, Q(c)) == val.cata_step(~C, ~Bool, ~g0, ~gtup, ~gctor, ~gfun, ~gexp, ~gcon, ~Q, c) : Fl.Val -> Bool},
  ~h0: @+c: C -> @+k: Val.K0 -> {f0(c, k) == True{} : Bool} -> {g0(c, k) == True{} : Bool},
  ~htup: @+c: C -> @+q: Bk.Quan -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> {ftup(c, q, x1, y1) == True{} : Bool} -> {gtup(c, q, x2, y2) == True{} : Bool},
  ~hctor: @+c: C -> @+k: List<&2, Word(8n)> -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {fctor(c, k, x1) == True{} : Bool} -> {gctor(c, k, x2) == True{} : Bool},
  ~hfun: @+c: C -> @+fn: Nt.Fn -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {ffun(c, fn, x1) == True{} : Bool} -> {gfun(c, fn, x2) == True{} : Bool},
  ~hexp: @+c: C -> @+fn: Nt.Fn -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {fexp(c, fn, x1) == True{} : Bool} -> {gexp(c, fn, x2) == True{} : Bool},
  ~hcon: @+c: C -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> {fcon(c, x1, y1) == True{} : Bool} -> {gcon(c, x2, y2) == True{} : Bool},
  v: Fl.Val, +c: C, h: {P(c, v) == True{} : Bool}) -> {Q(c, v) == True{} : Bool}:
  val.cata_drel(~C, ~Bool, ~Bool, ~(_ => a => b => {a == True{} : Bool} -> {b == True{} : Bool}),
    ~f0, ~g0, ~ftup, ~gtup, ~fctor, ~gctor, ~ffun, ~gfun, ~fexp, ~gexp, ~fcon, ~gcon,
    ~P, ~Q, ~eP, ~eQ, ~h0, ~htup, ~hctor, ~hfun, ~hexp, ~hcon, v, c)(h)

def val.acc_step(~C: Data, ~A: Data,
  ~f0: C -> Val.K0 -> A -> A,
  ~fctor: C -> List<&2, Word(8n)> -> A -> A,
  ~ffn: C -> Nt.Fn -> A -> A,
  ~F: C -> Fl.Val -> A -> A, +c: C, +a: A) -> Fl.Val -> A:
  \{Fl.Val.lab: k => f0(c, VK0.lab{k}, a);
  \{Fl.Val.rfl: f0(c, VK0.rfl{}, a);
  \{Fl.Val.opq: f0(c, VK0.opq{}, a);
  \{Fl.Val.tup: _ => x => y => F(c, x, F(c, y, a));
  \{Fl.Val.ctor: k => vs => fctor(c, k, F(c, vs, a));
  \{Fl.Val.nat: n => f0(c, VK0.nat{n}, a);
  \{Fl.Val.u32: \{U32: w => f0(c, VK0.u32{U32{w}}, a); \{}};
  \{Fl.Val.word: n => w => f0(c, VK0.word{n, w}, a);
  \{Fl.Val.odd: k => f0(c, VK0.odd{k}, a);
  \{Fl.Val.fun: fn => vs => ffn(c, fn, F(c, vs, a));
  \{Fl.Val.exp: fn => vs => ffn(c, fn, F(c, vs, a));
  \{Fl.Val.nil: f0(c, VK0.nil{}, a);
  \{Fl.Val.con: x => y => F(c, x, F(c, y, a)); \{}}}}}}}}}}}}}}

def val.acc_ind(~C: Data, ~A: Data,
  ~f0: C -> Val.K0 -> A -> A,
  ~fctor: C -> List<&2, Word(8n)> -> A -> A,
  ~ffn: C -> Nt.Fn -> A -> A,
  ~F: C -> Fl.Val -> A -> A,
  ~G: C -> A -> A -> Type,
  ~eF: @+c: C -> @+a: A -> {val.def_f(A, v => F(c, v, a)) == val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a) : Fl.Val -> A},
  ~h0: @+c: C -> @+k: Val.K0 -> @+a: A -> G(c, a, f0(c, k, a)),
  ~hctor: @+c: C -> @+k: List<&2, Word(8n)> -> @+a: A -> G(c, a, fctor(c, k, a)),
  ~hfn: @+c: C -> @+fn: Nt.Fn -> @+a: A -> G(c, a, ffn(c, fn, a)),
  ~ht: @+c: C -> @+a: A -> @+b: A -> @+d: A -> G(c, a, b) -> G(c, b, d) -> G(c, a, d),
  v: Fl.Val, +c: C, +a: A) -> G(c, a, F(c, v, a)):
  match v:
    case Fl.Val.lab{+k}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.lab{k}, a), f0(c, VK0.lab{k}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.lab{k}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.lab{k}, a))
    case Fl.Val.rfl{}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.rfl{}, a), f0(c, VK0.rfl{}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.rfl{}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.rfl{}, a))
    case Fl.Val.opq{}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.opq{}, a), f0(c, VK0.opq{}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.opq{}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.opq{}, a))
    case Fl.Val.nat{+n}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.nat{n}, a), f0(c, VK0.nat{n}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.nat{n}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.nat{n}, a))
    case Fl.Val.u32{U32{+w}}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.u32{U32{w}}, a), f0(c, VK0.u32{U32{w}}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.u32{U32{w}}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.u32{U32{w}}, a))
    case Fl.Val.word{+n, +w}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.word{n, w}, a), f0(c, VK0.word{n, w}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.word{n, w}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.word{n, w}, a))
    case Fl.Val.odd{+k}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.odd{k}, a), f0(c, VK0.odd{k}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.odd{k}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.odd{k}, a))
    case Fl.Val.nil{}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.nil{}, a), f0(c, VK0.nil{}, a), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.nil{}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), h0(c, VK0.nil{}, a))
    case Fl.Val.tup{+q, +x, +y}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.tup{q, x, y}, a), F(c, x, F(c, y, a)), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.tup{q, x, y}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), ht(c, a, F(c, y, a), F(c, x, F(c, y, a)), val.acc_ind(~C, ~A, ~f0, ~fctor, ~ffn, ~F, ~G, ~eF, ~h0, ~hctor, ~hfn, ~ht, y, c, a), val.acc_ind(~C, ~A, ~f0, ~fctor, ~ffn, ~F, ~G, ~eF, ~h0, ~hctor, ~hfn, ~ht, x, c, F(c, y, a))))
    case Fl.Val.ctor{+k, +vs}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.ctor{k, vs}, a), fctor(c, k, F(c, vs, a)), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.ctor{k, vs}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), ht(c, a, F(c, vs, a), fctor(c, k, F(c, vs, a)), val.acc_ind(~C, ~A, ~f0, ~fctor, ~ffn, ~F, ~G, ~eF, ~h0, ~hctor, ~hfn, ~ht, vs, c, a), hctor(c, k, F(c, vs, a))))
    case Fl.Val.fun{+fn, +vs}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.fun{fn, vs}, a), ffn(c, fn, F(c, vs, a)), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.fun{fn, vs}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), ht(c, a, F(c, vs, a), ffn(c, fn, F(c, vs, a)), val.acc_ind(~C, ~A, ~f0, ~fctor, ~ffn, ~F, ~G, ~eF, ~h0, ~hctor, ~hfn, ~ht, vs, c, a), hfn(c, fn, F(c, vs, a))))
    case Fl.Val.exp{+fn, +vs}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.exp{fn, vs}, a), ffn(c, fn, F(c, vs, a)), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.exp{fn, vs}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), ht(c, a, F(c, vs, a), ffn(c, fn, F(c, vs, a)), val.acc_ind(~C, ~A, ~f0, ~fctor, ~ffn, ~F, ~G, ~eF, ~h0, ~hctor, ~hfn, ~ht, vs, c, a), hfn(c, fn, F(c, vs, a))))
    case Fl.Val.con{+x, +y}: acc_cast(A, r => G(c, a, r), F(c, Fl.Val.con{x, y}, a), F(c, x, F(c, y, a)), Equal.cong(Fl.Val -> A, A, f => f(Fl.Val.con{x, y}), val.def_f(A, u => F(c, u, a)), val.acc_step(~C, ~A, ~f0, ~fctor, ~ffn, ~F, c, a), eF(c, a)), ht(c, a, F(c, y, a), F(c, x, F(c, y, a)), val.acc_ind(~C, ~A, ~f0, ~fctor, ~ffn, ~F, ~G, ~eF, ~h0, ~hctor, ~hfn, ~ht, y, c, a), val.acc_ind(~C, ~A, ~f0, ~fctor, ~ffn, ~F, ~G, ~eF, ~h0, ~hctor, ~hfn, ~ht, x, c, F(c, y, a))))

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
  e: {op.mask_f2(i0, i1, R, f, d) == op.def_f(R, d) : Fl.Op -> R},
  h0: Op.HitF(i0, R, f, G),
  h1: Op.HitF(i1, R, f, G)) -> G(o, f(o)):
  match o:
    case Fl.Op.tup{+q, +a, +b}: P.at.f2(i0, i1, 0n, R, f(Fl.Op.tup{q, a, b}), d(Fl.Op.tup{q, a, b}), r => G(Fl.Op.tup{q, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.tup{q, a, b}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.tup{q, a, b}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(q, a, b))
    case Fl.Op.con{+a, +b}: P.at.f2(i0, i1, 1n, R, f(Fl.Op.con{a, b}), d(Fl.Op.con{a, b}), r => G(Fl.Op.con{a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.con{a, b}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.con{a, b}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(a, b))
    case Fl.Op.ctor{+k, +as}: P.at.f2(i0, i1, 2n, R, f(Fl.Op.ctor{k, as}), d(Fl.Op.ctor{k, as}), r => G(Fl.Op.ctor{k, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.ctor{k, as}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.ctor{k, as}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(k, as))
    case Fl.Op.fun{+fn, +as}: P.at.f2(i0, i1, 3n, R, f(Fl.Op.fun{fn, as}), d(Fl.Op.fun{fn, as}), r => G(Fl.Op.fun{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.fun{fn, as}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.fun{fn, as}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(fn, as))
    case Fl.Op.exp{+fn, +as}: P.at.f2(i0, i1, 4n, R, f(Fl.Op.exp{fn, as}), d(Fl.Op.exp{fn, as}), r => G(Fl.Op.exp{fn, as}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.exp{fn, as}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.exp{fn, as}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(fn, as))
    case Fl.Op.prim{+p, +a, +b}: P.at.f2(i0, i1, 5n, R, f(Fl.Op.prim{p, a, b}), d(Fl.Op.prim{p, a, b}), r => G(Fl.Op.prim{p, a, b}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.prim{p, a, b}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.prim{p, a, b}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(p, a, b))
    case Fl.Op.pick{+r, +a, +b, +x, +y}: P.at.f2(i0, i1, 6n, R, f(Fl.Op.pick{r, a, b, x, y}), d(Fl.Op.pick{r, a, b, x, y}), r0 => G(Fl.Op.pick{r, a, b, x, y}, r0), n => Op.HitF(n, R, f, G), hd(Fl.Op.pick{r, a, b, x, y}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.pick{r, a, b, x, y}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(r, a, b, x, y))
    case Fl.Op.whole{+x}: P.at.f2(i0, i1, 7n, R, f(Fl.Op.whole{x}), d(Fl.Op.whole{x}), r => G(Fl.Op.whole{x}, r), n => Op.HitF(n, R, f, G), hd(Fl.Op.whole{x}), Equal.cong(Fl.Op -> R, R, g => g(Fl.Op.whole{x}), op.mask_f2(i0, i1, R, f, d), op.def_f(R, d), e), h0, h1, h => h(x))

def op.at2(+i0: Nat, +i1: Nat, o: Fl.Op, -pr: Fl.Op -> Bool, -G: Fl.Op -> Type,
  +h: {pr(o) == True{} : Bool},
  e: {op.mask_f2(i0, i1, Bool, pr, _ => False{}) == op.def_f(Bool, _ => False{}) : Fl.Op -> Bool},
  h0: Op.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Op.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(o):
  op.at.f2(i0, i1, Bool, o, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def op.at.m(+idx: Nat, -A: Data, o: Fl.Op, -pr: Fl.Op -> Maybe<&2, A>, -w: A, -G: Fl.Op -> Type,
  +h: {pr(o) == Some{w} : Maybe<&2, A>},
  e: {op.mask_f(idx, Maybe<&2, A>, pr, _ => None{}) == op.def_f(Maybe<&2, A>, _ => None{}) : Fl.Op -> Maybe<&2, A>},
  hit: Op.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(o):
  op.at.f(idx, Maybe<&2, A>, o, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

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

def op.diag(o: Fl.Op, p: Fl.Op, -pr: Fl.Op -> Fl.Op -> Bool, -G: Fl.Op -> Fl.Op -> Type,
  +h: {pr(o, p) == True{} : Bool},
  e: {op.mask_diag(pr) == op.no2() : Fl.Op -> Fl.Op -> Bool},
  h0: @+q1: Bk.Quan -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+q2: Bk.Quan -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+e0: {pr(Fl.Op.tup{q1, a1, b1}, Fl.Op.tup{q2, a2, b2}) == True{} : Bool} -> G(Fl.Op.tup{q1, a1, b1}, Fl.Op.tup{q2, a2, b2}),
  h1: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+e0: {pr(Fl.Op.con{a1, b1}, Fl.Op.con{a2, b2}) == True{} : Bool} -> G(Fl.Op.con{a1, b1}, Fl.Op.con{a2, b2}),
  h2: @+k1: List<&2, Word(8n)> -> @+as1: List<&2, Fl.Atom> -> @+k2: List<&2, Word(8n)> -> @+as2: List<&2, Fl.Atom> -> @+e0: {pr(Fl.Op.ctor{k1, as1}, Fl.Op.ctor{k2, as2}) == True{} : Bool} -> G(Fl.Op.ctor{k1, as1}, Fl.Op.ctor{k2, as2}),
  h3: @+f1: Nt.Fn -> @+as1: List<&2, Fl.Atom> -> @+f2: Nt.Fn -> @+as2: List<&2, Fl.Atom> -> @+e0: {pr(Fl.Op.fun{f1, as1}, Fl.Op.fun{f2, as2}) == True{} : Bool} -> G(Fl.Op.fun{f1, as1}, Fl.Op.fun{f2, as2}),
  h4: @+f1: Nt.Fn -> @+as1: List<&2, Fl.Atom> -> @+f2: Nt.Fn -> @+as2: List<&2, Fl.Atom> -> @+e0: {pr(Fl.Op.exp{f1, as1}, Fl.Op.exp{f2, as2}) == True{} : Bool} -> G(Fl.Op.exp{f1, as1}, Fl.Op.exp{f2, as2}),
  h5: @+p1: Nt.Prim -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+p2: Nt.Prim -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+e0: {pr(Fl.Op.prim{p1, a1, b1}, Fl.Op.prim{p2, a2, b2}) == True{} : Bool} -> G(Fl.Op.prim{p1, a1, b1}, Fl.Op.prim{p2, a2, b2}),
  h6: @+r1: Nt.Rel -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+x1: Fl.Atom -> @+y1: Fl.Atom -> @+r2: Nt.Rel -> @+a2: Fl.Atom -> @+b2: Fl.Atom -> @+x2: Fl.Atom -> @+y2: Fl.Atom -> @+e0: {pr(Fl.Op.pick{r1, a1, b1, x1, y1}, Fl.Op.pick{r2, a2, b2, x2, y2}) == True{} : Bool} -> G(Fl.Op.pick{r1, a1, b1, x1, y1}, Fl.Op.pick{r2, a2, b2, x2, y2}),
  h7: @+x1: Fl.Atom -> @+x2: Fl.Atom -> @+e0: {pr(Fl.Op.whole{x1}, Fl.Op.whole{x2}) == True{} : Bool} -> G(Fl.Op.whole{x1}, Fl.Op.whole{x2})) -> G(o, p):
  match o:
    case Fl.Op.tup{+q1, +a1, +b1}: op.at(0n, p, q => pr(Fl.Op.tup{q1, a1, b1}, q), q => G(Fl.Op.tup{q1, a1, b1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.tup{q1, a1, b1}), op.mask_diag(pr), op.no2(), e), h0(q1, a1, b1))
    case Fl.Op.con{+a1, +b1}: op.at(1n, p, q => pr(Fl.Op.con{a1, b1}, q), q => G(Fl.Op.con{a1, b1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.con{a1, b1}), op.mask_diag(pr), op.no2(), e), h1(a1, b1))
    case Fl.Op.ctor{+k1, +as1}: op.at(2n, p, q => pr(Fl.Op.ctor{k1, as1}, q), q => G(Fl.Op.ctor{k1, as1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.ctor{k1, as1}), op.mask_diag(pr), op.no2(), e), h2(k1, as1))
    case Fl.Op.fun{+f1, +as1}: op.at(3n, p, q => pr(Fl.Op.fun{f1, as1}, q), q => G(Fl.Op.fun{f1, as1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.fun{f1, as1}), op.mask_diag(pr), op.no2(), e), h3(f1, as1))
    case Fl.Op.exp{+f1, +as1}: op.at(4n, p, q => pr(Fl.Op.exp{f1, as1}, q), q => G(Fl.Op.exp{f1, as1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.exp{f1, as1}), op.mask_diag(pr), op.no2(), e), h4(f1, as1))
    case Fl.Op.prim{+p1, +a1, +b1}: op.at(5n, p, q => pr(Fl.Op.prim{p1, a1, b1}, q), q => G(Fl.Op.prim{p1, a1, b1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.prim{p1, a1, b1}), op.mask_diag(pr), op.no2(), e), h5(p1, a1, b1))
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}: op.at(6n, p, q => pr(Fl.Op.pick{r1, a1, b1, x1, y1}, q), q => G(Fl.Op.pick{r1, a1, b1, x1, y1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.pick{r1, a1, b1, x1, y1}), op.mask_diag(pr), op.no2(), e), h6(r1, a1, b1, x1, y1))
    case Fl.Op.whole{+x1}: op.at(7n, p, q => pr(Fl.Op.whole{x1}, q), q => G(Fl.Op.whole{x1}, q), h, Equal.cong(Fl.Op -> Fl.Op -> Bool, Fl.Op -> Bool, f => f(Fl.Op.whole{x1}), op.mask_diag(pr), op.no2(), e), h7(x1))

# Structural shape, catamorphism & accumulator kit for Fl.Code (24 ctors)
# -----------------------------------------------------------------------
# 7 leaves (K0), 9 1-child (K1), 7 2-child (K2), 1 3-child (arm)

type Code.K0 is Data:
  FK0.ret{a: Fl.Atom}
  FK0.eval{a: Fl.Atom}
  FK0.app{b: Bool, fn: Fl.Atom, x: Fl.Atom}
  FK0.apply{t: Bool, fn: Fl.Atom, p: Fl.Atom}
  FK0.jump{fn: Nt.Fn, as: List<&2, Fl.Atom>}
  FK0.min{a: Fl.Atom, b: Fl.Atom}
  FK0.stuck{}

def Code.K0.code(k: Code.K0) -> Fl.Code:
  match k:
    case FK0.ret{a}: Fl.Code.ret{a}
    case FK0.eval{a}: Fl.Code.eval{a}
    case FK0.app{b, fn, x}: Fl.Code.app{b, fn, x}
    case FK0.apply{t, fn, p}: Fl.Code.apply{t, fn, p}
    case FK0.jump{fn, as}: Fl.Code.jump{fn, as}
    case FK0.min{a, b}: Fl.Code.min{a, b}
    case FK0.stuck{}: Fl.Code.stuck{}

def k0.by(-R: Type, fn0: R, fa1: Fl.Atom -> R, fa2: Fl.Atom -> Fl.Atom -> R, ffn: Nt.Fn -> List<&2, Fl.Atom> -> R, k: Code.K0) -> R:
  match k:
    case FK0.ret{a}: fa1(a)
    case FK0.eval{a}: fa1(a)
    case FK0.app{_, f, x}: fa2(f, x)
    case FK0.apply{_, f, p}: fa2(f, p)
    case FK0.jump{f, as}: ffn(f, as)
    case FK0.min{a, b}: fa2(a, b)
    case FK0.stuck{}: fn0

type Code.K1 is Data:
  FK1.op{o: Fl.Op}
  FK1.push{fn: Nt.Fn, as: List<&2, Fl.Atom>}
  FK1.open{a: Fl.Atom}
  FK1.split{b: Bool, a: Fl.Atom}
  FK1.unpair{a: Fl.Atom}
  FK1.pair{b: Bool, a: Fl.Atom}
  FK1.data{a: Fl.Atom}
  FK1.rfl{a: Fl.Atom}
  FK1.norm{a: Fl.Atom}

def Code.K1.code(k: Code.K1, c: Fl.Code) -> Fl.Code:
  match k:
    case FK1.op{o}: Fl.Code.op{o, c}
    case FK1.push{fn, as}: Fl.Code.push{fn, as, c}
    case FK1.open{a}: Fl.Code.open{a, c}
    case FK1.split{b, a}: Fl.Code.split{b, a, c}
    case FK1.unpair{a}: Fl.Code.unpair{a, c}
    case FK1.pair{b, a}: Fl.Code.pair{b, a, c}
    case FK1.data{a}: Fl.Code.data{a, c}
    case FK1.rfl{a}: Fl.Code.rfl{a, c}
    case FK1.norm{a}: Fl.Code.norm{a, c}

def k1.by(-R: Type, fop: Fl.Op -> R, fpush: Nt.Fn -> List<&2, Fl.Atom> -> R, fa1: Fl.Atom -> R, k: Code.K1) -> R:
  match k:
    case FK1.op{o}: fop(o)
    case FK1.push{f, as}: fpush(f, as)
    case FK1.open{a}: fa1(a)
    case FK1.split{_, a}: fa1(a)
    case FK1.unpair{a}: fa1(a)
    case FK1.pair{_, a}: fa1(a)
    case FK1.data{a}: fa1(a)
    case FK1.rfl{a}: fa1(a)
    case FK1.norm{a}: fa1(a)

type Code.K2 is Data:
  FK2.mat{a: Fl.Atom, k: List<&2, Word(8n)>}
  FK2.more{a: Fl.Atom}
  FK2.num{t: Nt.Num, a: Fl.Atom}
  FK2.test{r: Nt.Rel, a: Fl.Atom, b: Fl.Atom}
  FK2.len{a: Fl.Atom}
  FK2.at{a: Fl.Atom, n: Fl.Atom, i: Fl.Atom}
  FK2.put{a: Fl.Atom, n: Fl.Atom, i: Fl.Atom, x: Fl.Atom}

def Code.K2.code(k: Code.K2, h: Fl.Code, m: Fl.Code) -> Fl.Code:
  match k:
    case FK2.mat{a, nm}: Fl.Code.mat{a, nm, h, m}
    case FK2.more{a}: Fl.Code.more{a, h, m}
    case FK2.num{t, a}: Fl.Code.num{t, a, h, m}
    case FK2.test{r, a, b}: Fl.Code.test{r, a, b, h, m}
    case FK2.len{a}: Fl.Code.len{a, h, m}
    case FK2.at{a, n, i}: Fl.Code.at{a, n, i, h, m}
    case FK2.put{a, n, i, x}: Fl.Code.put{a, n, i, x, h, m}

def k2.atoms(-R: Type, fa1: Fl.Atom -> R, fa2: Fl.Atom -> Fl.Atom -> R, fa3: Fl.Atom -> Fl.Atom -> Fl.Atom -> R, fa4: Fl.Atom -> Fl.Atom -> Fl.Atom -> Fl.Atom -> R, k: Code.K2) -> R:
  match k:
    case FK2.mat{a, _}: fa1(a)
    case FK2.more{a}: fa1(a)
    case FK2.num{_, a}: fa1(a)
    case FK2.test{_, a, b}: fa2(a, b)
    case FK2.len{a}: fa1(a)
    case FK2.at{a, n, i}: fa3(a, n, i)
    case FK2.put{a, n, i, x}: fa4(a, n, i, x)

def code.shape_ind(~C: Data, ~G: C -> Fl.Code -> Type,
  ~h0: @+c: C -> @+k: Code.K0 -> G(c, Code.K0.code(k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @+d: Fl.Code -> G(c, d) -> G(c, Code.K1.code(k, d)),
  ~h2: @+c: C -> @+k: Code.K2 -> @+h: Fl.Code -> @+m: Fl.Code -> G(c, h) -> G(c, m) -> G(c, Code.K2.code(k, h, m)),
  ~harm: @+c: C -> @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h: Fl.Code -> @+o: Fl.Code -> @+m: Fl.Code -> G(c, h) -> G(c, o) -> G(c, m) -> G(c, Fl.Code.arm{a, k, n, h, o, m}),
  cd: Fl.Code, +c: C) -> G(c, cd):
  match cd:
    case Fl.Code.ret{+a}: h0(c, FK0.ret{a})
    case Fl.Code.eval{+a}: h0(c, FK0.eval{a})
    case Fl.Code.app{+b, +fn, +x}: h0(c, FK0.app{b, fn, x})
    case Fl.Code.apply{+t, +fn, +p}: h0(c, FK0.apply{t, fn, p})
    case Fl.Code.jump{+fn, +as}: h0(c, FK0.jump{fn, as})
    case Fl.Code.min{+a, +b}: h0(c, FK0.min{a, b})
    case Fl.Code.stuck{}: h0(c, FK0.stuck{})
    case Fl.Code.op{+o, +d}: h1(c, FK1.op{o}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.push{+fn, +as, +d}: h1(c, FK1.push{fn, as}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.open{+a, +d}: h1(c, FK1.open{a}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.split{+b, +a, +d}: h1(c, FK1.split{b, a}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.unpair{+a, +d}: h1(c, FK1.unpair{a}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.pair{+b, +a, +d}: h1(c, FK1.pair{b, a}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.data{+a, +d}: h1(c, FK1.data{a}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.rfl{+a, +d}: h1(c, FK1.rfl{a}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.norm{+a, +d}: h1(c, FK1.norm{a}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, d, c))
    case Fl.Code.mat{+a, +k, +h, +m}: h2(c, FK2.mat{a, k}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))
    case Fl.Code.more{+a, +h, +m}: h2(c, FK2.more{a}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))
    case Fl.Code.num{+t, +a, +h, +m}: h2(c, FK2.num{t, a}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))
    case Fl.Code.test{+r, +a, +b, +h, +m}: h2(c, FK2.test{r, a, b}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))
    case Fl.Code.len{+a, +h, +m}: h2(c, FK2.len{a}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))
    case Fl.Code.at{+a, +n, +i, +h, +m}: h2(c, FK2.at{a, n, i}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}: h2(c, FK2.put{a, n, i, x}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}: harm(c, a, k, n, h, o, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, o, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~harm, m, c))

def code.cata_step(~C: Data, ~R: Type,
  ~f0: C -> Code.K0 -> R,
  ~f1: C -> Code.K1 -> R -> R,
  ~f2: C -> Code.K2 -> R -> R -> R,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R -> R -> R -> R,
  ~F: C -> Fl.Code -> R, +c: C) -> Fl.Code -> R:
  \{Fl.Code.op: o => d => f1(c, FK1.op{o}, F(c, d));
  \{Fl.Code.push: fn => as => d => f1(c, FK1.push{fn, as}, F(c, d));
  \{Fl.Code.open: a => d => f1(c, FK1.open{a}, F(c, d));
  \{Fl.Code.split: b => a => d => f1(c, FK1.split{b, a}, F(c, d));
  \{Fl.Code.unpair: a => d => f1(c, FK1.unpair{a}, F(c, d));
  \{Fl.Code.pair: b => a => d => f1(c, FK1.pair{b, a}, F(c, d));
  \{Fl.Code.data: a => d => f1(c, FK1.data{a}, F(c, d));
  \{Fl.Code.rfl: a => d => f1(c, FK1.rfl{a}, F(c, d));
  \{Fl.Code.mat: a => k => h => m => f2(c, FK2.mat{a, k}, F(c, h), F(c, m));
  \{Fl.Code.norm: a => d => f1(c, FK1.norm{a}, F(c, d));
  \{Fl.Code.arm: a => k => n => h => o => m => farm(c, a, k, n, F(c, h), F(c, o), F(c, m));
  \{Fl.Code.more: a => h => m => f2(c, FK2.more{a}, F(c, h), F(c, m));
  \{Fl.Code.num: t => a => h => m => f2(c, FK2.num{t, a}, F(c, h), F(c, m));
  \{Fl.Code.test: r => a => b => h => m => f2(c, FK2.test{r, a, b}, F(c, h), F(c, m));
  \{Fl.Code.len: a => h => m => f2(c, FK2.len{a}, F(c, h), F(c, m));
  \{Fl.Code.at: a => n => i => h => m => f2(c, FK2.at{a, n, i}, F(c, h), F(c, m));
  \{Fl.Code.put: a => n => i => x => h => m => f2(c, FK2.put{a, n, i, x}, F(c, h), F(c, m));
  \{Fl.Code.ret: a => f0(c, FK0.ret{a});
  \{Fl.Code.eval: a => f0(c, FK0.eval{a});
  \{Fl.Code.app: b => fn => x => f0(c, FK0.app{b, fn, x});
  \{Fl.Code.apply: t => fn => p => f0(c, FK0.apply{t, fn, p});
  \{Fl.Code.jump: fn => as => f0(c, FK0.jump{fn, as});
  \{Fl.Code.min: a => b => f0(c, FK0.min{a, b});
  \{Fl.Code.stuck: f0(c, FK0.stuck{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.cata_rel(~C: Data, ~R1: Type, ~R2: Type, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Code.K0 -> R1, ~g0: C -> Code.K0 -> R2,
  ~f1: C -> Code.K1 -> R1 -> R1, ~g1: C -> Code.K1 -> R2 -> R2,
  ~f2: C -> Code.K2 -> R1 -> R1 -> R1, ~g2: C -> Code.K2 -> R2 -> R2 -> R2,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R1 -> R1 -> R1 -> R1,
  ~garm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R2 -> R2 -> R2 -> R2,
  ~F: C -> Fl.Code -> R1, ~G: C -> Fl.Code -> R2,
  ~eF: @+c: C -> {code.def_f(R1, F(c)) == code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c) : Fl.Code -> R1},
  ~eG: @+c: C -> {code.def_f(R2, G(c)) == code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c) : Fl.Code -> R2},
  ~h0: @+c: C -> @+k: Code.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, f1(c, k, x1), g1(c, k, x2)),
  ~h2: @+c: C -> @+k: Code.K2 -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, f2(c, k, x1, y1), g2(c, k, x2, y2)),
  ~harm: @+c: C -> @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> @-z1: R1 -> @-z2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, z1, z2) -> Rel(c, farm(c, a, k, n, x1, y1, z1), garm(c, a, k, n, x2, y2, z2)),
  cd: Fl.Code, +c: C) -> Rel(c, F(c, cd), G(c, cd)):
  match cd:
    case Fl.Code.ret{+a}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.ret{a}), f0(c, FK0.ret{a}), G(c, Fl.Code.ret{a}), g0(c, FK0.ret{a}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.ret{a}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.ret{a}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.ret{a}))
    case Fl.Code.eval{+a}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.eval{a}), f0(c, FK0.eval{a}), G(c, Fl.Code.eval{a}), g0(c, FK0.eval{a}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.eval{a}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.eval{a}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.eval{a}))
    case Fl.Code.app{+b, +fn, +x}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.app{b, fn, x}), f0(c, FK0.app{b, fn, x}), G(c, Fl.Code.app{b, fn, x}), g0(c, FK0.app{b, fn, x}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.app{b, fn, x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.app{b, fn, x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.app{b, fn, x}))
    case Fl.Code.apply{+t, +fn, +p}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.apply{t, fn, p}), f0(c, FK0.apply{t, fn, p}), G(c, Fl.Code.apply{t, fn, p}), g0(c, FK0.apply{t, fn, p}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.apply{t, fn, p}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.apply{t, fn, p}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.apply{t, fn, p}))
    case Fl.Code.jump{+fn, +as}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.jump{fn, as}), f0(c, FK0.jump{fn, as}), G(c, Fl.Code.jump{fn, as}), g0(c, FK0.jump{fn, as}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.jump{fn, as}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.jump{fn, as}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.jump{fn, as}))
    case Fl.Code.min{+a, +b}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.min{a, b}), f0(c, FK0.min{a, b}), G(c, Fl.Code.min{a, b}), g0(c, FK0.min{a, b}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.min{a, b}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.min{a, b}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.min{a, b}))
    case Fl.Code.stuck{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.stuck{}), f0(c, FK0.stuck{}), G(c, Fl.Code.stuck{}), g0(c, FK0.stuck{}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.stuck{}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.stuck{}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.stuck{}))
    case Fl.Code.op{+o, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.op{o, d}), f1(c, FK1.op{o}, F(c, d)), G(c, Fl.Code.op{o, d}), g1(c, FK1.op{o}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.op{o, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.op{o, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.op{o}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.push{+fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.push{fn, as, d}), f1(c, FK1.push{fn, as}, F(c, d)), G(c, Fl.Code.push{fn, as, d}), g1(c, FK1.push{fn, as}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.push{fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.push{fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.push{fn, as}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.open{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.open{a, d}), f1(c, FK1.open{a}, F(c, d)), G(c, Fl.Code.open{a, d}), g1(c, FK1.open{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.open{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.open{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.open{a}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.split{+b, +a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.split{b, a, d}), f1(c, FK1.split{b, a}, F(c, d)), G(c, Fl.Code.split{b, a, d}), g1(c, FK1.split{b, a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.split{b, a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.split{b, a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.split{b, a}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.unpair{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.unpair{a, d}), f1(c, FK1.unpair{a}, F(c, d)), G(c, Fl.Code.unpair{a, d}), g1(c, FK1.unpair{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.unpair{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.unpair{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.unpair{a}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.pair{+b, +a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.pair{b, a, d}), f1(c, FK1.pair{b, a}, F(c, d)), G(c, Fl.Code.pair{b, a, d}), g1(c, FK1.pair{b, a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.pair{b, a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.pair{b, a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.pair{b, a}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.data{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.data{a, d}), f1(c, FK1.data{a}, F(c, d)), G(c, Fl.Code.data{a, d}), g1(c, FK1.data{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.data{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.data{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.data{a}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.rfl{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.rfl{a, d}), f1(c, FK1.rfl{a}, F(c, d)), G(c, Fl.Code.rfl{a, d}), g1(c, FK1.rfl{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.rfl{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.rfl{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.rfl{a}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.norm{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.norm{a, d}), f1(c, FK1.norm{a}, F(c, d)), G(c, Fl.Code.norm{a, d}), g1(c, FK1.norm{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.norm{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.norm{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.norm{a}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.mat{+a, +k, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.mat{a, k, h, m}), f2(c, FK2.mat{a, k}, F(c, h), F(c, m)), G(c, Fl.Code.mat{a, k, h, m}), g2(c, FK2.mat{a, k}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.mat{a, k, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.mat{a, k, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.mat{a, k}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.more{+a, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.more{a, h, m}), f2(c, FK2.more{a}, F(c, h), F(c, m)), G(c, Fl.Code.more{a, h, m}), g2(c, FK2.more{a}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.more{a, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.more{a, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.more{a}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.num{+t, +a, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.num{t, a, h, m}), f2(c, FK2.num{t, a}, F(c, h), F(c, m)), G(c, Fl.Code.num{t, a, h, m}), g2(c, FK2.num{t, a}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.num{t, a, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.num{t, a, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.num{t, a}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.test{+r, +a, +b, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.test{r, a, b, h, m}), f2(c, FK2.test{r, a, b}, F(c, h), F(c, m)), G(c, Fl.Code.test{r, a, b, h, m}), g2(c, FK2.test{r, a, b}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.test{r, a, b, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.test{r, a, b, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.test{r, a, b}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.len{+a, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.len{a, h, m}), f2(c, FK2.len{a}, F(c, h), F(c, m)), G(c, Fl.Code.len{a, h, m}), g2(c, FK2.len{a}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.len{a, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.len{a, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.len{a}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.at{+a, +n, +i, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.at{a, n, i, h, m}), f2(c, FK2.at{a, n, i}, F(c, h), F(c, m)), G(c, Fl.Code.at{a, n, i, h, m}), g2(c, FK2.at{a, n, i}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.at{a, n, i, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.at{a, n, i, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.at{a, n, i}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.put{a, n, i, x, h, m}), f2(c, FK2.put{a, n, i, x}, F(c, h), F(c, m)), G(c, Fl.Code.put{a, n, i, x, h, m}), g2(c, FK2.put{a, n, i, x}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.put{a, n, i, x, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.put{a, n, i, x, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.put{a, n, i, x}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.arm{a, k, n, h, o, m}), farm(c, a, k, n, F(c, h), F(c, o), F(c, m)), G(c, Fl.Code.arm{a, k, n, h, o, m}), garm(c, a, k, n, G(c, h), G(c, o), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.arm{a, k, n, h, o, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.arm{a, k, n, h, o, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), harm(c, a, k, n, F(c, h), G(c, h), F(c, o), G(c, o), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, o, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))

def code.cata_drel(~C: Data, ~R1: Data, ~R2: Data, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Code.K0 -> R1, ~g0: C -> Code.K0 -> R2,
  ~f1: C -> Code.K1 -> R1 -> R1, ~g1: C -> Code.K1 -> R2 -> R2,
  ~f2: C -> Code.K2 -> R1 -> R1 -> R1, ~g2: C -> Code.K2 -> R2 -> R2 -> R2,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R1 -> R1 -> R1 -> R1,
  ~garm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R2 -> R2 -> R2 -> R2,
  ~F: C -> Fl.Code -> R1, ~G: C -> Fl.Code -> R2,
  ~eF: @+c: C -> {code.def_f(R1, F(c)) == code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c) : Fl.Code -> R1},
  ~eG: @+c: C -> {code.def_f(R2, G(c)) == code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c) : Fl.Code -> R2},
  ~h0: @+c: C -> @+k: Code.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, f1(c, k, x1), g1(c, k, x2)),
  ~h2: @+c: C -> @+k: Code.K2 -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, f2(c, k, x1, y1), g2(c, k, x2, y2)),
  ~harm: @+c: C -> @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> @+z1: R1 -> @+z2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, z1, z2) -> Rel(c, farm(c, a, k, n, x1, y1, z1), garm(c, a, k, n, x2, y2, z2)),
  cd: Fl.Code, +c: C) -> Rel(c, F(c, cd), G(c, cd)):
  match cd:
    case Fl.Code.ret{+a}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.ret{a}), f0(c, FK0.ret{a}), G(c, Fl.Code.ret{a}), g0(c, FK0.ret{a}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.ret{a}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.ret{a}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.ret{a}))
    case Fl.Code.eval{+a}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.eval{a}), f0(c, FK0.eval{a}), G(c, Fl.Code.eval{a}), g0(c, FK0.eval{a}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.eval{a}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.eval{a}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.eval{a}))
    case Fl.Code.app{+b, +fn, +x}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.app{b, fn, x}), f0(c, FK0.app{b, fn, x}), G(c, Fl.Code.app{b, fn, x}), g0(c, FK0.app{b, fn, x}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.app{b, fn, x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.app{b, fn, x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.app{b, fn, x}))
    case Fl.Code.apply{+t, +fn, +p}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.apply{t, fn, p}), f0(c, FK0.apply{t, fn, p}), G(c, Fl.Code.apply{t, fn, p}), g0(c, FK0.apply{t, fn, p}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.apply{t, fn, p}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.apply{t, fn, p}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.apply{t, fn, p}))
    case Fl.Code.jump{+fn, +as}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.jump{fn, as}), f0(c, FK0.jump{fn, as}), G(c, Fl.Code.jump{fn, as}), g0(c, FK0.jump{fn, as}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.jump{fn, as}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.jump{fn, as}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.jump{fn, as}))
    case Fl.Code.min{+a, +b}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.min{a, b}), f0(c, FK0.min{a, b}), G(c, Fl.Code.min{a, b}), g0(c, FK0.min{a, b}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.min{a, b}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.min{a, b}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.min{a, b}))
    case Fl.Code.stuck{}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.stuck{}), f0(c, FK0.stuck{}), G(c, Fl.Code.stuck{}), g0(c, FK0.stuck{}), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.stuck{}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.stuck{}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h0(c, FK0.stuck{}))
    case Fl.Code.op{+o, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.op{o, d}), f1(c, FK1.op{o}, F(c, d)), G(c, Fl.Code.op{o, d}), g1(c, FK1.op{o}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.op{o, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.op{o, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.op{o}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.push{+fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.push{fn, as, d}), f1(c, FK1.push{fn, as}, F(c, d)), G(c, Fl.Code.push{fn, as, d}), g1(c, FK1.push{fn, as}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.push{fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.push{fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.push{fn, as}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.open{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.open{a, d}), f1(c, FK1.open{a}, F(c, d)), G(c, Fl.Code.open{a, d}), g1(c, FK1.open{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.open{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.open{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.open{a}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.split{+b, +a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.split{b, a, d}), f1(c, FK1.split{b, a}, F(c, d)), G(c, Fl.Code.split{b, a, d}), g1(c, FK1.split{b, a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.split{b, a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.split{b, a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.split{b, a}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.unpair{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.unpair{a, d}), f1(c, FK1.unpair{a}, F(c, d)), G(c, Fl.Code.unpair{a, d}), g1(c, FK1.unpair{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.unpair{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.unpair{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.unpair{a}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.pair{+b, +a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.pair{b, a, d}), f1(c, FK1.pair{b, a}, F(c, d)), G(c, Fl.Code.pair{b, a, d}), g1(c, FK1.pair{b, a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.pair{b, a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.pair{b, a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.pair{b, a}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.data{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.data{a, d}), f1(c, FK1.data{a}, F(c, d)), G(c, Fl.Code.data{a, d}), g1(c, FK1.data{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.data{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.data{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.data{a}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.rfl{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.rfl{a, d}), f1(c, FK1.rfl{a}, F(c, d)), G(c, Fl.Code.rfl{a, d}), g1(c, FK1.rfl{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.rfl{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.rfl{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.rfl{a}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.norm{+a, +d}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.norm{a, d}), f1(c, FK1.norm{a}, F(c, d)), G(c, Fl.Code.norm{a, d}), g1(c, FK1.norm{a}, G(c, d)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.norm{a, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.norm{a, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h1(c, FK1.norm{a}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, d, c)))
    case Fl.Code.mat{+a, +k, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.mat{a, k, h, m}), f2(c, FK2.mat{a, k}, F(c, h), F(c, m)), G(c, Fl.Code.mat{a, k, h, m}), g2(c, FK2.mat{a, k}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.mat{a, k, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.mat{a, k, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.mat{a, k}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.more{+a, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.more{a, h, m}), f2(c, FK2.more{a}, F(c, h), F(c, m)), G(c, Fl.Code.more{a, h, m}), g2(c, FK2.more{a}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.more{a, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.more{a, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.more{a}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.num{+t, +a, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.num{t, a, h, m}), f2(c, FK2.num{t, a}, F(c, h), F(c, m)), G(c, Fl.Code.num{t, a, h, m}), g2(c, FK2.num{t, a}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.num{t, a, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.num{t, a, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.num{t, a}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.test{+r, +a, +b, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.test{r, a, b, h, m}), f2(c, FK2.test{r, a, b}, F(c, h), F(c, m)), G(c, Fl.Code.test{r, a, b, h, m}), g2(c, FK2.test{r, a, b}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.test{r, a, b, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.test{r, a, b, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.test{r, a, b}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.len{+a, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.len{a, h, m}), f2(c, FK2.len{a}, F(c, h), F(c, m)), G(c, Fl.Code.len{a, h, m}), g2(c, FK2.len{a}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.len{a, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.len{a, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.len{a}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.at{+a, +n, +i, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.at{a, n, i, h, m}), f2(c, FK2.at{a, n, i}, F(c, h), F(c, m)), G(c, Fl.Code.at{a, n, i, h, m}), g2(c, FK2.at{a, n, i}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.at{a, n, i, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.at{a, n, i, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.at{a, n, i}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.put{a, n, i, x, h, m}), f2(c, FK2.put{a, n, i, x}, F(c, h), F(c, m)), G(c, Fl.Code.put{a, n, i, x, h, m}), g2(c, FK2.put{a, n, i, x}, G(c, h), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.put{a, n, i, x, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.put{a, n, i, x, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), h2(c, FK2.put{a, n, i, x}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}: rel_cast(R1, R2, Rel(c), F(c, Fl.Code.arm{a, k, n, h, o, m}), farm(c, a, k, n, F(c, h), F(c, o), F(c, m)), G(c, Fl.Code.arm{a, k, n, h, o, m}), garm(c, a, k, n, G(c, h), G(c, o), G(c, m)), Equal.cong(Fl.Code -> R1, R1, f => f(Fl.Code.arm{a, k, n, h, o, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~farm, ~F, c), eF(c)), Equal.cong(Fl.Code -> R2, R2, f => f(Fl.Code.arm{a, k, n, h, o, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~garm, ~G, c), eG(c)), harm(c, a, k, n, F(c, h), G(c, h), F(c, o), G(c, o), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, o, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~harm, m, c)))

def code.cata_eq(~C: Data, ~R: Type,
  ~f0: C -> Code.K0 -> R, ~g0: C -> Code.K0 -> R,
  ~f1: C -> Code.K1 -> R -> R, ~g1: C -> Code.K1 -> R -> R,
  ~f2: C -> Code.K2 -> R -> R -> R, ~g2: C -> Code.K2 -> R -> R -> R,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R -> R -> R -> R,
  ~garm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R -> R -> R -> R,
  ~F: C -> Fl.Code -> R, ~G: C -> Fl.Code -> R,
  ~eF: @+c: C -> {code.def_f(R, F(c)) == code.cata_step(~C, ~R, ~f0, ~f1, ~f2, ~farm, ~F, c) : Fl.Code -> R},
  ~eG: @+c: C -> {code.def_f(R, G(c)) == code.cata_step(~C, ~R, ~g0, ~g1, ~g2, ~garm, ~G, c) : Fl.Code -> R},
  ~h0: @+c: C -> @+k: Code.K0 -> {f0(c, k) == g0(c, k) : R},
  ~h1: @+c: C -> @+k: Code.K1 -> @-x: R -> {f1(c, k, x) == g1(c, k, x) : R},
  ~h2: @+c: C -> @+k: Code.K2 -> @-x: R -> @-y: R -> {f2(c, k, x, y) == g2(c, k, x, y) : R},
  ~harm: @+c: C -> @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @-x: R -> @-y: R -> @-z: R -> {farm(c, a, k, n, x, y, z) == garm(c, a, k, n, x, y, z) : R},
  cd: Fl.Code, +c: C) -> {F(c, cd) == G(c, cd) : R}:
  code.cata_rel(~C, ~R, ~R, ~(_ => a => b => {a == b : R}), ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~F, ~G, ~eF, ~eG, ~h0,
    ~(c0 => k => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {f1(c0, k, _) == g1(c0, k, x2) : R}; h1(c0, k, x2))),
    ~(c0 => k => x1 => x2 => y1 => y2 => ex => ey => (%Equal.sym(R, x1, x2, ex) : {f2(c0, k, _, y1) == g2(c0, k, x2, y2) : R}; %Equal.sym(R, y1, y2, ey) : {f2(c0, k, x2, _) == g2(c0, k, x2, y2) : R}; h2(c0, k, x2, y2))),
    ~(c0 => a => k => n => x1 => x2 => y1 => y2 => z1 => z2 => ex => ey => ez => (%Equal.sym(R, x1, x2, ex) : {farm(c0, a, k, n, _, y1, z1) == garm(c0, a, k, n, x2, y2, z2) : R}; %Equal.sym(R, y1, y2, ey) : {farm(c0, a, k, n, x2, _, z1) == garm(c0, a, k, n, x2, y2, z2) : R}; %Equal.sym(R, z1, z2, ez) : {farm(c0, a, k, n, x2, y2, _) == garm(c0, a, k, n, x2, y2, z2) : R}; harm(c0, a, k, n, x2, y2, z2))),
    cd, c)

def code.cata_one(~C: Data, ~R: Data, ~P: C -> R -> Type,
  ~f0: C -> Code.K0 -> R, ~f1: C -> Code.K1 -> R -> R, ~f2: C -> Code.K2 -> R -> R -> R,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> R -> R -> R -> R, ~F: C -> Fl.Code -> R,
  ~eF: @+c: C -> {code.def_f(R, F(c)) == code.cata_step(~C, ~R, ~f0, ~f1, ~f2, ~farm, ~F, c) : Fl.Code -> R},
  ~h0: @+c: C -> @+k: Code.K0 -> P(c, f0(c, k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @+x: R -> P(c, x) -> P(c, f1(c, k, x)),
  ~h2: @+c: C -> @+k: Code.K2 -> @+x: R -> @+y: R -> P(c, x) -> P(c, y) -> P(c, f2(c, k, x, y)),
  ~harm: @+c: C -> @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+x: R -> @+y: R -> @+z: R -> P(c, x) -> P(c, y) -> P(c, z) -> P(c, farm(c, a, k, n, x, y, z)),
  cd: Fl.Code, +c: C) -> P(c, F(c, cd)):
  code.cata_drel(~C, ~R, ~Unit, ~(c0 => r => _ => P(c0, r)), ~f0, ~(_ => _ => Unit{}), ~f1, ~(_ => _ => _ => Unit{}),
    ~f2, ~(_ => _ => _ => _ => Unit{}), ~farm, ~(_ => _ => _ => _ => _ => _ => _ => Unit{}), ~F, ~(_ => _ => Unit{}),
    ~eF, ~(_ => {==}), ~h0, ~(c0 => k => x => _ => ih => h1(c0, k, x, ih)),
    ~(c0 => k => x => _ => y => _ => ih1 => ih2 => h2(c0, k, x, y, ih1, ih2)),
    ~(c0 => a => k => n => x => _ => y => _ => z => _ => ih1 => ih2 => ih3 => harm(c0, a, k, n, x, y, z, ih1, ih2, ih3)), cd, c)

def code.bool_imp(~C: Data,
  ~f0: C -> Code.K0 -> Bool, ~g0: C -> Code.K0 -> Bool,
  ~f1: C -> Code.K1 -> Bool -> Bool, ~g1: C -> Code.K1 -> Bool -> Bool,
  ~f2: C -> Code.K2 -> Bool -> Bool -> Bool, ~g2: C -> Code.K2 -> Bool -> Bool -> Bool,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> Bool -> Bool -> Bool -> Bool,
  ~garm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> Bool -> Bool -> Bool -> Bool,
  ~P: C -> Fl.Code -> Bool, ~Q: C -> Fl.Code -> Bool,
  ~eP: @+c: C -> {code.def_f(Bool, P(c)) == code.cata_step(~C, ~Bool, ~f0, ~f1, ~f2, ~farm, ~P, c) : Fl.Code -> Bool},
  ~eQ: @+c: C -> {code.def_f(Bool, Q(c)) == code.cata_step(~C, ~Bool, ~g0, ~g1, ~g2, ~garm, ~Q, c) : Fl.Code -> Bool},
  ~h0: @+c: C -> @+k: Code.K0 -> {f0(c, k) == True{} : Bool} -> {g0(c, k) == True{} : Bool},
  ~h1: @+c: C -> @+k: Code.K1 -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {f1(c, k, x1) == True{} : Bool} -> {g1(c, k, x2) == True{} : Bool},
  ~h2: @+c: C -> @+k: Code.K2 -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> {f2(c, k, x1, y1) == True{} : Bool} -> {g2(c, k, x2, y2) == True{} : Bool},
  ~harm: @+c: C -> @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> @+z1: Bool -> @+z2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> ({z1 == True{} : Bool} -> {z2 == True{} : Bool}) -> {farm(c, a, k, n, x1, y1, z1) == True{} : Bool} -> {garm(c, a, k, n, x2, y2, z2) == True{} : Bool},
  cd: Fl.Code, +c: C, h: {P(c, cd) == True{} : Bool}) -> {Q(c, cd) == True{} : Bool}:
  code.cata_drel(~C, ~Bool, ~Bool, ~(_ => a => b => {a == True{} : Bool} -> {b == True{} : Bool}),
    ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~farm, ~garm, ~P, ~Q, ~eP, ~eQ, ~h0, ~h1, ~h2, ~harm, cd, c)(h)

def code.data_imp(~C: Data,
  ~f0: C -> Code.K0 -> Data, ~g0: C -> Code.K0 -> Data,
  ~f1: C -> Code.K1 -> Data, ~g1: C -> Code.K1 -> Data,
  ~f2: C -> Code.K2 -> Data, ~g2: C -> Code.K2 -> Data,
  ~fa: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> Data,
  ~ga: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> Data,
  ~P: C -> Fl.Code -> Data, ~Q: C -> Fl.Code -> Data,
  ~eP: @+c: C -> {code.def_f(Data, P(c)) == code.cata_step(~C, ~Data, ~f0, ~(c0 => k => x => K.P2(f1(c0, k), x)), ~(c0 => k => x => y => K.P2(f2(c0, k), K.P2(x, y))), ~(c0 => a => k => n => x => y => z => K.P2(fa(c0, a, k, n), K.P2(x, K.P2(y, z)))), ~P, c) : Fl.Code -> Data},
  ~eQ: @+c: C -> {code.def_f(Data, Q(c)) == code.cata_step(~C, ~Data, ~g0, ~(c0 => k => x => K.P2(g1(c0, k), x)), ~(c0 => k => x => y => K.P2(g2(c0, k), K.P2(x, y))), ~(c0 => a => k => n => x => y => z => K.P2(ga(c0, a, k, n), K.P2(x, K.P2(y, z)))), ~Q, c) : Fl.Code -> Data},
  ~h0: @+c: C -> @+k: Code.K0 -> f0(c, k) -> g0(c, k),
  ~h1: @+c: C -> @+k: Code.K1 -> f1(c, k) -> g1(c, k),
  ~h2: @+c: C -> @+k: Code.K2 -> f2(c, k) -> g2(c, k),
  ~ha: @+c: C -> @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> fa(c, a, k, n) -> ga(c, a, k, n),
  cd: Fl.Code, +c: C, h: P(c, cd)) -> Q(c, cd):
  code.cata_rel(~C, ~Data, ~Data, ~(_ => A => B => A -> B),
    ~f0, ~g0, ~(c0 => k => x => K.P2(f1(c0, k), x)), ~(c0 => k => x => K.P2(g1(c0, k), x)),
    ~(c0 => k => x => y => K.P2(f2(c0, k), K.P2(x, y))), ~(c0 => k => x => y => K.P2(g2(c0, k), K.P2(x, y))),
    ~(c0 => a => k => n => x => y => z => K.P2(fa(c0, a, k, n), K.P2(x, K.P2(y, z)))),
    ~(c0 => a => k => n => x => y => z => K.P2(ga(c0, a, k, n), K.P2(x, K.P2(y, z)))),
    ~P, ~Q, ~eP, ~eQ, ~h0,
    ~(c0 => k => x1 => x2 => ih => p => p2_map(f1(c0, k), x1, g1(c0, k), x2, u => h1(c0, k, u), ih, p)),
    ~(c0 => k => x1 => x2 => y1 => y2 => ih1 => ih2 => p => p3_map(f2(c0, k), x1, y1, g2(c0, k), x2, y2, u => h2(c0, k, u), ih1, ih2, p)),
    ~(c0 => a => k => n => x1 => x2 => y1 => y2 => z1 => z2 => ih1 => ih2 => ih3 => p => p4_map(fa(c0, a, k, n), x1, y1, z1, ga(c0, a, k, n), x2, y2, z2, u => ha(c0, a, k, n, u), ih1, ih2, ih3, p)),
    cd, c)(h)

def code.acc_step(~C: Data, ~A: Data,
  ~f0: C -> Code.K0 -> A -> A,
  ~f1: C -> Code.K1 -> A -> A,
  ~f2: C -> Code.K2 -> A -> A,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> A -> A,
  ~F: C -> Fl.Code -> A -> A, +c: C, +a: A) -> Fl.Code -> A:
  \{Fl.Code.op: o => d => f1(c, FK1.op{o}, F(c, d, a));
  \{Fl.Code.push: fn => as => d => f1(c, FK1.push{fn, as}, F(c, d, a));
  \{Fl.Code.open: x => d => f1(c, FK1.open{x}, F(c, d, a));
  \{Fl.Code.split: b => x => d => f1(c, FK1.split{b, x}, F(c, d, a));
  \{Fl.Code.unpair: x => d => f1(c, FK1.unpair{x}, F(c, d, a));
  \{Fl.Code.pair: b => x => d => f1(c, FK1.pair{b, x}, F(c, d, a));
  \{Fl.Code.data: x => d => f1(c, FK1.data{x}, F(c, d, a));
  \{Fl.Code.rfl: x => d => f1(c, FK1.rfl{x}, F(c, d, a));
  \{Fl.Code.mat: x => k => h => m => f2(c, FK2.mat{x, k}, F(c, h, F(c, m, a)));
  \{Fl.Code.norm: x => d => f1(c, FK1.norm{x}, F(c, d, a));
  \{Fl.Code.arm: x => k => n => h => o => m => farm(c, x, k, n, F(c, h, F(c, o, F(c, m, a))));
  \{Fl.Code.more: x => h => m => f2(c, FK2.more{x}, F(c, h, F(c, m, a)));
  \{Fl.Code.num: t => x => h => m => f2(c, FK2.num{t, x}, F(c, h, F(c, m, a)));
  \{Fl.Code.test: r => x => y => h => m => f2(c, FK2.test{r, x, y}, F(c, h, F(c, m, a)));
  \{Fl.Code.len: x => h => m => f2(c, FK2.len{x}, F(c, h, F(c, m, a)));
  \{Fl.Code.at: x => n => i => h => m => f2(c, FK2.at{x, n, i}, F(c, h, F(c, m, a)));
  \{Fl.Code.put: x => n => i => y => h => m => f2(c, FK2.put{x, n, i, y}, F(c, h, F(c, m, a)));
  \{Fl.Code.ret: x => f0(c, FK0.ret{x}, a);
  \{Fl.Code.eval: x => f0(c, FK0.eval{x}, a);
  \{Fl.Code.app: b => fn => x => f0(c, FK0.app{b, fn, x}, a);
  \{Fl.Code.apply: t => fn => p => f0(c, FK0.apply{t, fn, p}, a);
  \{Fl.Code.jump: fn => as => f0(c, FK0.jump{fn, as}, a);
  \{Fl.Code.min: x => y => f0(c, FK0.min{x, y}, a);
  \{Fl.Code.stuck: f0(c, FK0.stuck{}, a); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.acc_ind(~C: Data, ~A: Data,
  ~f0: C -> Code.K0 -> A -> A,
  ~f1: C -> Code.K1 -> A -> A,
  ~f2: C -> Code.K2 -> A -> A,
  ~farm: C -> Fl.Atom -> List<&2, Word(8n)> -> Nat -> A -> A,
  ~F: C -> Fl.Code -> A -> A,
  ~G: C -> A -> A -> Type,
  ~eF: @+c: C -> @+a: A -> {code.def_f(A, cd => F(c, cd, a)) == code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a) : Fl.Code -> A},
  ~h0: @+c: C -> @+k: Code.K0 -> @+a: A -> G(c, a, f0(c, k, a)),
  ~h1: @+c: C -> @+k: Code.K1 -> @+a: A -> G(c, a, f1(c, k, a)),
  ~h2: @+c: C -> @+k: Code.K2 -> @+a: A -> G(c, a, f2(c, k, a)),
  ~harm: @+c: C -> @+x: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+a: A -> G(c, a, farm(c, x, k, n, a)),
  ~ht: @+c: C -> @+a: A -> @+b: A -> @+d: A -> G(c, a, b) -> G(c, b, d) -> G(c, a, d),
  cd: Fl.Code, +c: C, +a: A) -> G(c, a, F(c, cd, a)):
  match cd:
    case Fl.Code.ret{+x}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.ret{x}, a), f0(c, FK0.ret{x}, a), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.ret{x}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), h0(c, FK0.ret{x}, a))
    case Fl.Code.eval{+x}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.eval{x}, a), f0(c, FK0.eval{x}, a), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.eval{x}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), h0(c, FK0.eval{x}, a))
    case Fl.Code.app{+b, +fn, +x}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.app{b, fn, x}, a), f0(c, FK0.app{b, fn, x}, a), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.app{b, fn, x}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), h0(c, FK0.app{b, fn, x}, a))
    case Fl.Code.apply{+t, +fn, +p}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.apply{t, fn, p}, a), f0(c, FK0.apply{t, fn, p}, a), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.apply{t, fn, p}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), h0(c, FK0.apply{t, fn, p}, a))
    case Fl.Code.jump{+fn, +as}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.jump{fn, as}, a), f0(c, FK0.jump{fn, as}, a), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.jump{fn, as}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), h0(c, FK0.jump{fn, as}, a))
    case Fl.Code.min{+x, +y}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.min{x, y}, a), f0(c, FK0.min{x, y}, a), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.min{x, y}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), h0(c, FK0.min{x, y}, a))
    case Fl.Code.stuck{}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.stuck{}, a), f0(c, FK0.stuck{}, a), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.stuck{}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), h0(c, FK0.stuck{}, a))
    case Fl.Code.op{+o, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.op{o, d}, a), f1(c, FK1.op{o}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.op{o, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.op{o}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.op{o}, F(c, d, a))))
    case Fl.Code.push{+fn, +as, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.push{fn, as, d}, a), f1(c, FK1.push{fn, as}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.push{fn, as, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.push{fn, as}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.push{fn, as}, F(c, d, a))))
    case Fl.Code.open{+x, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.open{x, d}, a), f1(c, FK1.open{x}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.open{x, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.open{x}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.open{x}, F(c, d, a))))
    case Fl.Code.split{+b, +x, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.split{b, x, d}, a), f1(c, FK1.split{b, x}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.split{b, x, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.split{b, x}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.split{b, x}, F(c, d, a))))
    case Fl.Code.unpair{+x, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.unpair{x, d}, a), f1(c, FK1.unpair{x}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.unpair{x, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.unpair{x}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.unpair{x}, F(c, d, a))))
    case Fl.Code.pair{+b, +x, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.pair{b, x, d}, a), f1(c, FK1.pair{b, x}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.pair{b, x, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.pair{b, x}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.pair{b, x}, F(c, d, a))))
    case Fl.Code.data{+x, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.data{x, d}, a), f1(c, FK1.data{x}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.data{x, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.data{x}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.data{x}, F(c, d, a))))
    case Fl.Code.rfl{+x, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.rfl{x, d}, a), f1(c, FK1.rfl{x}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.rfl{x, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.rfl{x}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.rfl{x}, F(c, d, a))))
    case Fl.Code.norm{+x, +d}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.norm{x, d}, a), f1(c, FK1.norm{x}, F(c, d, a)), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.norm{x, d}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, d, a), f1(c, FK1.norm{x}, F(c, d, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, d, c, a), h1(c, FK1.norm{x}, F(c, d, a))))
    case Fl.Code.mat{+x, +k, +h, +m}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.mat{x, k, h, m}, a), f2(c, FK2.mat{x, k}, F(c, h, F(c, m, a))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.mat{x, k, h, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, m, a)), f2(c, FK2.mat{x, k}, F(c, h, F(c, m, a))), ht(c, a, F(c, m, a), F(c, h, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, m, a))), h2(c, FK2.mat{x, k}, F(c, h, F(c, m, a)))))
    case Fl.Code.more{+x, +h, +m}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.more{x, h, m}, a), f2(c, FK2.more{x}, F(c, h, F(c, m, a))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.more{x, h, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, m, a)), f2(c, FK2.more{x}, F(c, h, F(c, m, a))), ht(c, a, F(c, m, a), F(c, h, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, m, a))), h2(c, FK2.more{x}, F(c, h, F(c, m, a)))))
    case Fl.Code.num{+t, +x, +h, +m}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.num{t, x, h, m}, a), f2(c, FK2.num{t, x}, F(c, h, F(c, m, a))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.num{t, x, h, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, m, a)), f2(c, FK2.num{t, x}, F(c, h, F(c, m, a))), ht(c, a, F(c, m, a), F(c, h, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, m, a))), h2(c, FK2.num{t, x}, F(c, h, F(c, m, a)))))
    case Fl.Code.test{+r, +x, +y, +h, +m}: acc_cast(A, r0 => G(c, a, r0), F(c, Fl.Code.test{r, x, y, h, m}, a), f2(c, FK2.test{r, x, y}, F(c, h, F(c, m, a))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.test{r, x, y, h, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, m, a)), f2(c, FK2.test{r, x, y}, F(c, h, F(c, m, a))), ht(c, a, F(c, m, a), F(c, h, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, m, a))), h2(c, FK2.test{r, x, y}, F(c, h, F(c, m, a)))))
    case Fl.Code.len{+x, +h, +m}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.len{x, h, m}, a), f2(c, FK2.len{x}, F(c, h, F(c, m, a))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.len{x, h, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, m, a)), f2(c, FK2.len{x}, F(c, h, F(c, m, a))), ht(c, a, F(c, m, a), F(c, h, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, m, a))), h2(c, FK2.len{x}, F(c, h, F(c, m, a)))))
    case Fl.Code.at{+x, +n, +i, +h, +m}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.at{x, n, i, h, m}, a), f2(c, FK2.at{x, n, i}, F(c, h, F(c, m, a))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.at{x, n, i, h, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, m, a)), f2(c, FK2.at{x, n, i}, F(c, h, F(c, m, a))), ht(c, a, F(c, m, a), F(c, h, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, m, a))), h2(c, FK2.at{x, n, i}, F(c, h, F(c, m, a)))))
    case Fl.Code.put{+x, +n, +i, +y, +h, +m}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.put{x, n, i, y, h, m}, a), f2(c, FK2.put{x, n, i, y}, F(c, h, F(c, m, a))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.put{x, n, i, y, h, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, m, a)), f2(c, FK2.put{x, n, i, y}, F(c, h, F(c, m, a))), ht(c, a, F(c, m, a), F(c, h, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, m, a))), h2(c, FK2.put{x, n, i, y}, F(c, h, F(c, m, a)))))
    case Fl.Code.arm{+x, +k, +n, +h, +o, +m}: acc_cast(A, r => G(c, a, r), F(c, Fl.Code.arm{x, k, n, h, o, m}, a), farm(c, x, k, n, F(c, h, F(c, o, F(c, m, a)))), Equal.cong(Fl.Code -> A, A, f => f(Fl.Code.arm{x, k, n, h, o, m}), code.def_f(A, u => F(c, u, a)), code.acc_step(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, c, a), eF(c, a)), ht(c, a, F(c, h, F(c, o, F(c, m, a))), farm(c, x, k, n, F(c, h, F(c, o, F(c, m, a)))), ht(c, a, F(c, o, F(c, m, a)), F(c, h, F(c, o, F(c, m, a))), ht(c, a, F(c, m, a), F(c, o, F(c, m, a)), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, m, c, a), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, o, c, F(c, m, a))), code.acc_ind(~C, ~A, ~f0, ~f1, ~f2, ~farm, ~F, ~G, ~eF, ~h0, ~h1, ~h2, ~harm, ~ht, h, c, F(c, o, F(c, m, a)))), harm(c, x, k, n, F(c, h, F(c, o, F(c, m, a))))))


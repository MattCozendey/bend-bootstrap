# Flow proofs: structural views and eliminators for Flow values
# =============================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../impl.bend as Fl
import ../../../Shared/proofs/view_pick.bend as P

# Single-hit predicate dispatch on Fl.Val (13 constructors)
# 0:lab 1:rfl 2:opq 3:tup 4:ctor 5:nat 6:u32 7:word 8:odd 9:fun 10:exp 11:nil 12:con

def val.no() -> Fl.Val -> Bool:
  \{Fl.Val.lab: k => False{}; \{Fl.Val.rfl: False{}; \{Fl.Val.opq: False{};
  \{Fl.Val.tup: q => a => b => False{}; \{Fl.Val.ctor: k => vs => False{};
  \{Fl.Val.nat: n => False{}; \{Fl.Val.u32: x => False{};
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
  \{Fl.Val.u32: x => P.mask.b(Nat.is_eq(idx, 6n), pr(Fl.Val.u32{x}));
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
    case Fl.Val.u32{+x}:
      P.at.b(idx, 6n, pr(Fl.Val.u32{x}), G(Fl.Val.u32{x}), n => Val.Hit(n, pr, G), h, Equal.cong(Fl.Val -> Bool, Bool, f => f(Fl.Val.u32{x}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(x, h0))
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
  \{Fl.Val.nat: n => d(Fl.Val.nat{n}); \{Fl.Val.u32: x => d(Fl.Val.u32{x});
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
  \{Fl.Val.u32: +x => P.mask.f(Nat.is_eq(idx, 6n), R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}));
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
    case Fl.Val.u32{+x}:
      P.at.f(idx, 6n, R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}), r => G(Fl.Val.u32{x}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.u32{x}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.u32{x}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(x))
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
  \{Fl.Val.u32: +x => P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}));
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
    case Fl.Val.u32{+x}:
      P.at.f2(i0, i1, 6n, R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}), r => G(Fl.Val.u32{x}, r), n => Val.HitF(n, R, f, G), hd(Fl.Val.u32{x}), Equal.cong(Fl.Val -> R, R, g => g(Fl.Val.u32{x}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(x))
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

# Value/function dispatch on Fl.Val: one special constructor, uniform fallback for the other 12
def val.by_f(idx: Nat, -R: Type, v: Fl.Val, -f: Fl.Val -> R, -d: Fl.Val -> R, -G: Fl.Val -> R -> Type,
  hd: @+x: Fl.Val -> G(x, d(x)),
  a0: @+k: List<&2, Word(8n)> -> P.PickF(Nat.is_eq(idx, 0n), R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), G(Fl.Val.lab{k}, f(Fl.Val.lab{k}))),
  a1: P.PickF(Nat.is_eq(idx, 1n), R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), G(Fl.Val.rfl{}, f(Fl.Val.rfl{}))),
  a2: P.PickF(Nat.is_eq(idx, 2n), R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), G(Fl.Val.opq{}, f(Fl.Val.opq{}))),
  a3: @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> P.PickF(Nat.is_eq(idx, 3n), R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), G(Fl.Val.tup{q, a, b}, f(Fl.Val.tup{q, a, b}))),
  a4: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> P.PickF(Nat.is_eq(idx, 4n), R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), G(Fl.Val.ctor{k, vs}, f(Fl.Val.ctor{k, vs}))),
  a5: @+n: Nat -> P.PickF(Nat.is_eq(idx, 5n), R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), G(Fl.Val.nat{n}, f(Fl.Val.nat{n}))),
  a6: @+x: U32 -> P.PickF(Nat.is_eq(idx, 6n), R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}), G(Fl.Val.u32{x}, f(Fl.Val.u32{x}))),
  a7: @+n: Nat -> @+w: Word(n) -> P.PickF(Nat.is_eq(idx, 7n), R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), G(Fl.Val.word{n, w}, f(Fl.Val.word{n, w}))),
  a8: @+k: List<&2, Word(8n)> -> P.PickF(Nat.is_eq(idx, 8n), R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), G(Fl.Val.odd{k}, f(Fl.Val.odd{k}))),
  a9: @+fn: Nt.Fn -> @+vs: Fl.Val -> P.PickF(Nat.is_eq(idx, 9n), R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), G(Fl.Val.fun{fn, vs}, f(Fl.Val.fun{fn, vs}))),
  a10: @+fn: Nt.Fn -> @+vs: Fl.Val -> P.PickF(Nat.is_eq(idx, 10n), R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), G(Fl.Val.exp{fn, vs}, f(Fl.Val.exp{fn, vs}))),
  a11: P.PickF(Nat.is_eq(idx, 11n), R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), G(Fl.Val.nil{}, f(Fl.Val.nil{}))),
  a12: @+a: Fl.Val -> @+b: Fl.Val -> P.PickF(Nat.is_eq(idx, 12n), R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), G(Fl.Val.con{a, b}, f(Fl.Val.con{a, b})))) -> G(v, f(v)):
  match v:
    case Fl.Val.lab{+k}:
      P.pick.f(Nat.is_eq(idx, 0n), R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), r => G(Fl.Val.lab{k}, r), hd(Fl.Val.lab{k}), a0(k))
    case Fl.Val.rfl{}:
      P.pick.f(Nat.is_eq(idx, 1n), R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), r => G(Fl.Val.rfl{}, r), hd(Fl.Val.rfl{}), a1)
    case Fl.Val.opq{}:
      P.pick.f(Nat.is_eq(idx, 2n), R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), r => G(Fl.Val.opq{}, r), hd(Fl.Val.opq{}), a2)
    case Fl.Val.tup{+q, +a, +b}:
      P.pick.f(Nat.is_eq(idx, 3n), R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), r => G(Fl.Val.tup{q, a, b}, r), hd(Fl.Val.tup{q, a, b}), a3(q, a, b))
    case Fl.Val.ctor{+k, +vs}:
      P.pick.f(Nat.is_eq(idx, 4n), R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), r => G(Fl.Val.ctor{k, vs}, r), hd(Fl.Val.ctor{k, vs}), a4(k, vs))
    case Fl.Val.nat{+n}:
      P.pick.f(Nat.is_eq(idx, 5n), R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), r => G(Fl.Val.nat{n}, r), hd(Fl.Val.nat{n}), a5(n))
    case Fl.Val.u32{+x}:
      P.pick.f(Nat.is_eq(idx, 6n), R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}), r => G(Fl.Val.u32{x}, r), hd(Fl.Val.u32{x}), a6(x))
    case Fl.Val.word{+n, +w}:
      P.pick.f(Nat.is_eq(idx, 7n), R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), r => G(Fl.Val.word{n, w}, r), hd(Fl.Val.word{n, w}), a7(n, w))
    case Fl.Val.odd{+k}:
      P.pick.f(Nat.is_eq(idx, 8n), R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), r => G(Fl.Val.odd{k}, r), hd(Fl.Val.odd{k}), a8(k))
    case Fl.Val.fun{+fn, +vs}:
      P.pick.f(Nat.is_eq(idx, 9n), R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), r => G(Fl.Val.fun{fn, vs}, r), hd(Fl.Val.fun{fn, vs}), a9(fn, vs))
    case Fl.Val.exp{+fn, +vs}:
      P.pick.f(Nat.is_eq(idx, 10n), R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), r => G(Fl.Val.exp{fn, vs}, r), hd(Fl.Val.exp{fn, vs}), a10(fn, vs))
    case Fl.Val.nil{}:
      P.pick.f(Nat.is_eq(idx, 11n), R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), r => G(Fl.Val.nil{}, r), hd(Fl.Val.nil{}), a11)
    case Fl.Val.con{+a, +b}:
      P.pick.f(Nat.is_eq(idx, 12n), R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), r => G(Fl.Val.con{a, b}, r), hd(Fl.Val.con{a, b}), a12(a, b))

# Eliminator for Fl.Pack.u32 (the 32n check, written once)
def pack.u32.elim(n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, -vs: @+m: Nat -> @+u: Word(m) -> Fl.Val, -G: @+m: Nat -> @+u: Word(m) -> Fl.Val -> Type,
  h32: @+u: Word(32n) -> G(32n, u, Fl.Val.u32{U32{u}}),
  h_other: @+m: Nat -> @+u: Word(m) -> G(m, u, Fl.Val.ctor{k, vs(m, u)})) -> G(n, w, Fl.Pack.u32(n, w, k, vs(n, w))):
  match n:
    case 32n:
      h32(w)
    case 0n:
      h_other(0n, w)
    case 1n:
      h_other(1n, w)
    case 2n:
      h_other(2n, w)
    case 3n:
      h_other(3n, w)
    case 4n:
      h_other(4n, w)
    case 5n:
      h_other(5n, w)
    case 6n:
      h_other(6n, w)
    case 7n:
      h_other(7n, w)
    case 8n:
      h_other(8n, w)
    case 9n:
      h_other(9n, w)
    case 10n:
      h_other(10n, w)
    case 11n:
      h_other(11n, w)
    case 12n:
      h_other(12n, w)
    case 13n:
      h_other(13n, w)
    case 14n:
      h_other(14n, w)
    case 15n:
      h_other(15n, w)
    case 16n:
      h_other(16n, w)
    case 17n:
      h_other(17n, w)
    case 18n:
      h_other(18n, w)
    case 19n:
      h_other(19n, w)
    case 20n:
      h_other(20n, w)
    case 21n:
      h_other(21n, w)
    case 22n:
      h_other(22n, w)
    case 23n:
      h_other(23n, w)
    case 24n:
      h_other(24n, w)
    case 25n:
      h_other(25n, w)
    case 26n:
      h_other(26n, w)
    case 27n:
      h_other(27n, w)
    case 28n:
      h_other(28n, w)
    case 29n:
      h_other(29n, w)
    case 30n:
      h_other(30n, w)
    case 31n:
      h_other(31n, w)
    case 33n+(+p):
      h_other(33n+p, w)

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
      val.by_f(11n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.zero{}, k, u), u => Fl.Val.ctor{k, u}, u => r => G(Nt.Special.zero{}, u, r), u => h_other(Nt.Special.zero{}, u),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, h_zero, _ => _ => {==})
    case Nt.Special.succ{}:
      val.by_f(12n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.succ{}, k, u), u => Fl.Val.ctor{k, u}, u => r => PackOther(Nt.Special.succ{}, k, G) -> G(Nt.Special.succ{}, u, r), u => ho => ho(u),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
        a => b => val.by_f(5n, Fl.Val, a, x => Fl.Val.pack.of(Nt.Special.succ{}, k, Fl.Val.con{x, b}), x => Fl.Val.ctor{k, Fl.Val.con{x, b}}, x => r => PackOther(Nt.Special.succ{}, k, G) -> G(Nt.Special.succ{}, Fl.Val.con{x, b}, r), x => ho => ho(Fl.Val.con{x, b}),
          _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==},
          n => val.by_f(11n, Fl.Val, b, y => Fl.Val.pack.of(Nt.Special.succ{}, k, Fl.Val.con{Fl.Val.nat{n}, y}), y => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.nat{n}, y}}, y => r => PackOther(Nt.Special.succ{}, k, G) -> G(Nt.Special.succ{}, Fl.Val.con{Fl.Val.nat{n}, y}, r), y => ho => ho(Fl.Val.con{Fl.Val.nat{n}, y}),
            _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => h_succ(n), _ => _ => {==}),
          _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==}))(u => h_other(Nt.Special.succ{}, u))
    case Nt.Special.wnil{}:
      val.by_f(11n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.wnil{}, k, u), u => Fl.Val.ctor{k, u}, u => r => G(Nt.Special.wnil{}, u, r), u => h_other(Nt.Special.wnil{}, u),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, h_wnil, _ => _ => {==})
    case Nt.Special.wcon{}:
      val.by_f(12n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.wcon{}, k, u), u => Fl.Val.ctor{k, u}, u => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, u, r), u => ho => ho(u),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
        a => b => val.by_f(4n, Fl.Val, a, x => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{x, b}), x => Fl.Val.ctor{k, Fl.Val.con{x, b}}, x => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{x, b}, r), x => ho => ho(Fl.Val.con{x, b}),
          _ => {==}, {==}, {==}, _ => _ => _ => {==},
          h => t => val.by_f(11n, Fl.Val, t, z => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, z}, b}), z => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, z}, b}}, z => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, z}, b}, r), z => ho => ho(Fl.Val.con{Fl.Val.ctor{h, z}, b}),
            _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==},
            val.by_f(12n, Fl.Val, b, y => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}), y => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}}, y => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}, r), y => ho => ho(Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, y}),
              _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
              c => d => val.by_f(7n, Fl.Val, c, p => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}), p => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}}, p => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}, r), p => ho => ho(Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{p, d}}),
                _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==},
                n => w => val.by_f(11n, Fl.Val, d, q => Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}), q => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}}, q => r => PackOther(Nt.Special.wcon{}, k, G) -> G(Nt.Special.wcon{}, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}, r), q => ho => ho(Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, q}}),
                  _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => h_wcon(h, n, w), _ => _ => {==}),
                _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})),
            _ => _ => {==}),
          _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==}))(u => h_other(Nt.Special.wcon{}, u))
    case Nt.Special.u32{}:
      val.by_f(12n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.u32{}, k, u), u => Fl.Val.ctor{k, u}, u => r => PackOther(Nt.Special.u32{}, k, G) -> G(Nt.Special.u32{}, u, r), u => ho => ho(u),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
        a => b => val.by_f(7n, Fl.Val, a, x => Fl.Val.pack.of(Nt.Special.u32{}, k, Fl.Val.con{x, b}), x => Fl.Val.ctor{k, Fl.Val.con{x, b}}, x => r => PackOther(Nt.Special.u32{}, k, G) -> G(Nt.Special.u32{}, Fl.Val.con{x, b}, r), x => ho => ho(Fl.Val.con{x, b}),
          _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==},
          n => w => val.by_f(11n, Fl.Val, b, y => Fl.Val.pack.of(Nt.Special.u32{}, k, Fl.Val.con{Fl.Val.word{n, w}, y}), y => Fl.Val.ctor{k, Fl.Val.con{Fl.Val.word{n, w}, y}}, y => r => PackOther(Nt.Special.u32{}, k, G) -> G(Nt.Special.u32{}, Fl.Val.con{Fl.Val.word{n, w}, y}, r), y => ho => ho(Fl.Val.con{Fl.Val.word{n, w}, y}),
            _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => h_u32(n, w), _ => _ => {==}),
          _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==}))(u => h_other(Nt.Special.u32{}, u))
    case Nt.Special.none{}:
      val.by_f(13n, Fl.Val, vs, u => Fl.Val.pack.of(Nt.Special.none{}, k, u), u => Fl.Val.ctor{k, u}, u => r => G(Nt.Special.none{}, u, r), u => h_other(Nt.Special.none{}, u),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})

# Maybe dispatch on Fl.Val (13 constructors)
def val.by_m(idx: Nat, -A: Data, v: Fl.Val, -pr: Fl.Val -> Maybe<&2, A>, -w: A, -G: Fl.Val -> Type, h: {pr(v) == Some{w} : Maybe<&2, A>},
  a0: @+k: List<&2, Word(8n)> -> P.PickM(Nat.is_eq(idx, 0n), A, pr(Fl.Val.lab{k}), w, G(Fl.Val.lab{k})),
  a1: P.PickM(Nat.is_eq(idx, 1n), A, pr(Fl.Val.rfl{}), w, G(Fl.Val.rfl{})),
  a2: P.PickM(Nat.is_eq(idx, 2n), A, pr(Fl.Val.opq{}), w, G(Fl.Val.opq{})),
  a3: @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> P.PickM(Nat.is_eq(idx, 3n), A, pr(Fl.Val.tup{q, a, b}), w, G(Fl.Val.tup{q, a, b})),
  a4: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> P.PickM(Nat.is_eq(idx, 4n), A, pr(Fl.Val.ctor{k, vs}), w, G(Fl.Val.ctor{k, vs})),
  a5: @+n: Nat -> P.PickM(Nat.is_eq(idx, 5n), A, pr(Fl.Val.nat{n}), w, G(Fl.Val.nat{n})),
  a6: @+x: U32 -> P.PickM(Nat.is_eq(idx, 6n), A, pr(Fl.Val.u32{x}), w, G(Fl.Val.u32{x})),
  a7: @+n: Nat -> @+w0: Word(n) -> P.PickM(Nat.is_eq(idx, 7n), A, pr(Fl.Val.word{n, w0}), w, G(Fl.Val.word{n, w0})),
  a8: @+k: List<&2, Word(8n)> -> P.PickM(Nat.is_eq(idx, 8n), A, pr(Fl.Val.odd{k}), w, G(Fl.Val.odd{k})),
  a9: @+fn: Nt.Fn -> @+vs: Fl.Val -> P.PickM(Nat.is_eq(idx, 9n), A, pr(Fl.Val.fun{fn, vs}), w, G(Fl.Val.fun{fn, vs})),
  a10: @+fn: Nt.Fn -> @+vs: Fl.Val -> P.PickM(Nat.is_eq(idx, 10n), A, pr(Fl.Val.exp{fn, vs}), w, G(Fl.Val.exp{fn, vs})),
  a11: P.PickM(Nat.is_eq(idx, 11n), A, pr(Fl.Val.nil{}), w, G(Fl.Val.nil{})),
  a12: @+a: Fl.Val -> @+b: Fl.Val -> P.PickM(Nat.is_eq(idx, 12n), A, pr(Fl.Val.con{a, b}), w, G(Fl.Val.con{a, b}))) -> G(v):
  match v:
    case Fl.Val.lab{+k}:
      P.pick.m(Nat.is_eq(idx, 0n), A, pr(Fl.Val.lab{k}), w, G(Fl.Val.lab{k}), h, a0(k))
    case Fl.Val.rfl{}:
      P.pick.m(Nat.is_eq(idx, 1n), A, pr(Fl.Val.rfl{}), w, G(Fl.Val.rfl{}), h, a1)
    case Fl.Val.opq{}:
      P.pick.m(Nat.is_eq(idx, 2n), A, pr(Fl.Val.opq{}), w, G(Fl.Val.opq{}), h, a2)
    case Fl.Val.tup{+q, +a, +b}:
      P.pick.m(Nat.is_eq(idx, 3n), A, pr(Fl.Val.tup{q, a, b}), w, G(Fl.Val.tup{q, a, b}), h, a3(q, a, b))
    case Fl.Val.ctor{+k, +vs}:
      P.pick.m(Nat.is_eq(idx, 4n), A, pr(Fl.Val.ctor{k, vs}), w, G(Fl.Val.ctor{k, vs}), h, a4(k, vs))
    case Fl.Val.nat{+n}:
      P.pick.m(Nat.is_eq(idx, 5n), A, pr(Fl.Val.nat{n}), w, G(Fl.Val.nat{n}), h, a5(n))
    case Fl.Val.u32{+x}:
      P.pick.m(Nat.is_eq(idx, 6n), A, pr(Fl.Val.u32{x}), w, G(Fl.Val.u32{x}), h, a6(x))
    case Fl.Val.word{+n, +w0}:
      P.pick.m(Nat.is_eq(idx, 7n), A, pr(Fl.Val.word{n, w0}), w, G(Fl.Val.word{n, w0}), h, a7(n, w0))
    case Fl.Val.odd{+k}:
      P.pick.m(Nat.is_eq(idx, 8n), A, pr(Fl.Val.odd{k}), w, G(Fl.Val.odd{k}), h, a8(k))
    case Fl.Val.fun{+fn, +vs}:
      P.pick.m(Nat.is_eq(idx, 9n), A, pr(Fl.Val.fun{fn, vs}), w, G(Fl.Val.fun{fn, vs}), h, a9(fn, vs))
    case Fl.Val.exp{+fn, +vs}:
      P.pick.m(Nat.is_eq(idx, 10n), A, pr(Fl.Val.exp{fn, vs}), w, G(Fl.Val.exp{fn, vs}), h, a10(fn, vs))
    case Fl.Val.nil{}:
      P.pick.m(Nat.is_eq(idx, 11n), A, pr(Fl.Val.nil{}), w, G(Fl.Val.nil{}), h, a11)
    case Fl.Val.con{+a, +b}:
      P.pick.m(Nat.is_eq(idx, 12n), A, pr(Fl.Val.con{a, b}), w, G(Fl.Val.con{a, b}), h, a12(a, b))

# Two-index function dispatch on Fl.Val
def val.by_f2(+i0: Nat, +i1: Nat, -R: Type, v: Fl.Val, -f: Fl.Val -> R, -d: Fl.Val -> R, -G: Fl.Val -> R -> Type,
  hd: @+x: Fl.Val -> G(x, d(x)),
  a0: @+k: List<&2, Word(8n)> -> P.PickF(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), G(Fl.Val.lab{k}, f(Fl.Val.lab{k}))),
  a1: P.PickF(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), G(Fl.Val.rfl{}, f(Fl.Val.rfl{}))),
  a2: P.PickF(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), G(Fl.Val.opq{}, f(Fl.Val.opq{}))),
  a3: @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> P.PickF(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), G(Fl.Val.tup{q, a, b}, f(Fl.Val.tup{q, a, b}))),
  a4: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> P.PickF(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), G(Fl.Val.ctor{k, vs}, f(Fl.Val.ctor{k, vs}))),
  a5: @+n: Nat -> P.PickF(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), G(Fl.Val.nat{n}, f(Fl.Val.nat{n}))),
  a6: @+x: U32 -> P.PickF(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}), G(Fl.Val.u32{x}, f(Fl.Val.u32{x}))),
  a7: @+n: Nat -> @+w: Word(n) -> P.PickF(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), G(Fl.Val.word{n, w}, f(Fl.Val.word{n, w}))),
  a8: @+k: List<&2, Word(8n)> -> P.PickF(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), G(Fl.Val.odd{k}, f(Fl.Val.odd{k}))),
  a9: @+fn: Nt.Fn -> @+vs: Fl.Val -> P.PickF(Bool.or(Nat.is_eq(i0, 9n), Nat.is_eq(i1, 9n)), R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), G(Fl.Val.fun{fn, vs}, f(Fl.Val.fun{fn, vs}))),
  a10: @+fn: Nt.Fn -> @+vs: Fl.Val -> P.PickF(Bool.or(Nat.is_eq(i0, 10n), Nat.is_eq(i1, 10n)), R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), G(Fl.Val.exp{fn, vs}, f(Fl.Val.exp{fn, vs}))),
  a11: P.PickF(Bool.or(Nat.is_eq(i0, 11n), Nat.is_eq(i1, 11n)), R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), G(Fl.Val.nil{}, f(Fl.Val.nil{}))),
  a12: @+a: Fl.Val -> @+b: Fl.Val -> P.PickF(Bool.or(Nat.is_eq(i0, 12n), Nat.is_eq(i1, 12n)), R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), G(Fl.Val.con{a, b}, f(Fl.Val.con{a, b})))) -> G(v, f(v)):
  match v:
    case Fl.Val.lab{+k}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Fl.Val.lab{k}), d(Fl.Val.lab{k}), r => G(Fl.Val.lab{k}, r), hd(Fl.Val.lab{k}), a0(k))
    case Fl.Val.rfl{}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Fl.Val.rfl{}), d(Fl.Val.rfl{}), r => G(Fl.Val.rfl{}, r), hd(Fl.Val.rfl{}), a1)
    case Fl.Val.opq{}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Fl.Val.opq{}), d(Fl.Val.opq{}), r => G(Fl.Val.opq{}, r), hd(Fl.Val.opq{}), a2)
    case Fl.Val.tup{+q, +a, +b}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Fl.Val.tup{q, a, b}), d(Fl.Val.tup{q, a, b}), r => G(Fl.Val.tup{q, a, b}, r), hd(Fl.Val.tup{q, a, b}), a3(q, a, b))
    case Fl.Val.ctor{+k, +vs}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Fl.Val.ctor{k, vs}), d(Fl.Val.ctor{k, vs}), r => G(Fl.Val.ctor{k, vs}, r), hd(Fl.Val.ctor{k, vs}), a4(k, vs))
    case Fl.Val.nat{+n}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Fl.Val.nat{n}), d(Fl.Val.nat{n}), r => G(Fl.Val.nat{n}, r), hd(Fl.Val.nat{n}), a5(n))
    case Fl.Val.u32{+x}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Fl.Val.u32{x}), d(Fl.Val.u32{x}), r => G(Fl.Val.u32{x}, r), hd(Fl.Val.u32{x}), a6(x))
    case Fl.Val.word{+n, +w}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Fl.Val.word{n, w}), d(Fl.Val.word{n, w}), r => G(Fl.Val.word{n, w}, r), hd(Fl.Val.word{n, w}), a7(n, w))
    case Fl.Val.odd{+k}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Fl.Val.odd{k}), d(Fl.Val.odd{k}), r => G(Fl.Val.odd{k}, r), hd(Fl.Val.odd{k}), a8(k))
    case Fl.Val.fun{+fn, +vs}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 9n), Nat.is_eq(i1, 9n)), R, f(Fl.Val.fun{fn, vs}), d(Fl.Val.fun{fn, vs}), r => G(Fl.Val.fun{fn, vs}, r), hd(Fl.Val.fun{fn, vs}), a9(fn, vs))
    case Fl.Val.exp{+fn, +vs}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 10n), Nat.is_eq(i1, 10n)), R, f(Fl.Val.exp{fn, vs}), d(Fl.Val.exp{fn, vs}), r => G(Fl.Val.exp{fn, vs}, r), hd(Fl.Val.exp{fn, vs}), a10(fn, vs))
    case Fl.Val.nil{}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 11n), Nat.is_eq(i1, 11n)), R, f(Fl.Val.nil{}), d(Fl.Val.nil{}), r => G(Fl.Val.nil{}, r), hd(Fl.Val.nil{}), a11)
    case Fl.Val.con{+a, +b}:
      P.pick.f(Bool.or(Nat.is_eq(i0, 12n), Nat.is_eq(i1, 12n)), R, f(Fl.Val.con{a, b}), d(Fl.Val.con{a, b}), r => G(Fl.Val.con{a, b}, r), hd(Fl.Val.con{a, b}), a12(a, b))

# Eliminator for Fl.Val.look (leaf / node / None)
def ArrNone(-G: Fl.Val -> Maybe<&2, Fl.Val> -> Type) -> Type:
  @+u: Fl.Val -> G(u, None{})

def look.elim(v: Fl.Val, +n: Nat, +i: Nat, -G: Fl.Val -> Maybe<&2, Fl.Val> -> Type,
  h_leaf: @+k: List<&2, Word(8n)> -> @+x: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}}, Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{x, Fl.Val.nil{}}}, n, i)),
  h_node: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i)),
  h_none: ArrNone(G)) -> G(v, Fl.Val.look(v, n, i)):
  val.by_f(4n, Maybe<&2, Fl.Val>, v, u => Fl.Val.look(u, n, i), _ => None{}, u => r => ArrNone(G) -> G(u, r), u => hn => hn(u),
    _ => {==}, {==}, {==}, _ => _ => _ => {==},
    k => vs => val.by_f(12n, Maybe<&2, Fl.Val>, vs, u => Fl.Val.look(Fl.Val.ctor{k, u}, n, i), _ => None{}, u => r => ArrNone(G) -> G(Fl.Val.ctor{k, u}, r), u => hn => hn(Fl.Val.ctor{k, u}),
      _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
      a => rest => val.by_f2(11n, 12n, Maybe<&2, Fl.Val>, rest, u => Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, u}}, n, i), _ => None{}, u => r => ArrNone(G) -> G(Fl.Val.ctor{k, Fl.Val.con{a, u}}, r), u => hn => hn(Fl.Val.ctor{k, Fl.Val.con{a, u}}),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==},
        _ => h_leaf(k, a),
        b => tail => val.by_f(11n, Maybe<&2, Fl.Val>, tail, u => Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}, n, i), _ => None{}, u => r => ArrNone(G) -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}, r), u => hn => hn(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}),
          _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==},
          _ => h_node(k, a, b), _ => _ => {==}))),
    _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h_none)

# Eliminator for Fl.Val.write (leaf / node / None)
def write.elim(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, -G: Fl.Val -> Maybe<&2, Fl.Val> -> Type,
  h_leaf: @+k: List<&2, Word(8n)> -> @+y: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{y, Fl.Val.nil{}}}, Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{y, Fl.Val.nil{}}}, n, i, x)),
  h_node: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}, n, i, x)),
  h_none: ArrNone(G)) -> G(v, Fl.Val.write(v, n, i, x)):
  val.by_f(4n, Maybe<&2, Fl.Val>, v, u => Fl.Val.write(u, n, i, x), _ => None{}, u => r => ArrNone(G) -> G(u, r), u => hn => hn(u),
    _ => {==}, {==}, {==}, _ => _ => _ => {==},
    k => vs => val.by_f(12n, Maybe<&2, Fl.Val>, vs, u => Fl.Val.write(Fl.Val.ctor{k, u}, n, i, x), _ => None{}, u => r => ArrNone(G) -> G(Fl.Val.ctor{k, u}, r), u => hn => hn(Fl.Val.ctor{k, u}),
      _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==},
      a => rest => val.by_f2(11n, 12n, Maybe<&2, Fl.Val>, rest, u => Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, u}}, n, i, x), _ => None{}, u => r => ArrNone(G) -> G(Fl.Val.ctor{k, Fl.Val.con{a, u}}, r), u => hn => hn(Fl.Val.ctor{k, Fl.Val.con{a, u}}),
        _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==},
        _ => h_leaf(k, a),
        b => tail => val.by_f(11n, Maybe<&2, Fl.Val>, tail, u => Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}, n, i, x), _ => None{}, u => r => ArrNone(G) -> G(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}, r), u => hn => hn(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}),
          _ => {==}, {==}, {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==},
          _ => h_node(k, a, b), _ => _ => {==}))),
    _ => {==}, _ => {==}, _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => {==}, {==}, _ => _ => {==})(h_none)

# Structural list-recursor on Fl.Val (recurses on tail b of Fl.Val.con{a, b}, uniform fallback for other 12 constructors)
def val.con.rec(~C: Data, ~R: Type, ~f: C -> Fl.Val -> R, ~d: C -> Fl.Val -> R, ~G: C -> Fl.Val -> R -> Type,
  ~hd: @+c: C -> @+x: Fl.Val -> G(c, x, d(c, x)),
  ~h_con: @+c: C -> @+a: Fl.Val -> @+b: Fl.Val -> G(c, b, f(c, b)) -> G(c, Fl.Val.con{a, b}, f(c, Fl.Val.con{a, b})),
  ~a0: @+c: C -> @+k: List<&2, Word(8n)> -> {f(c, Fl.Val.lab{k}) == d(c, Fl.Val.lab{k}) : R},
  ~a1: @+c: C -> {f(c, Fl.Val.rfl{}) == d(c, Fl.Val.rfl{}) : R},
  ~a2: @+c: C -> {f(c, Fl.Val.opq{}) == d(c, Fl.Val.opq{}) : R},
  ~a3: @+c: C -> @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> {f(c, Fl.Val.tup{q, a, b}) == d(c, Fl.Val.tup{q, a, b}) : R},
  ~a4: @+c: C -> @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> {f(c, Fl.Val.ctor{k, vs}) == d(c, Fl.Val.ctor{k, vs}) : R},
  ~a5: @+c: C -> @+n: Nat -> {f(c, Fl.Val.nat{n}) == d(c, Fl.Val.nat{n}) : R},
  ~a6: @+c: C -> @+x: U32 -> {f(c, Fl.Val.u32{x}) == d(c, Fl.Val.u32{x}) : R},
  ~a7: @+c: C -> @+n: Nat -> @+w: Word(n) -> {f(c, Fl.Val.word{n, w}) == d(c, Fl.Val.word{n, w}) : R},
  ~a8: @+c: C -> @+k: List<&2, Word(8n)> -> {f(c, Fl.Val.odd{k}) == d(c, Fl.Val.odd{k}) : R},
  ~a9: @+c: C -> @+fn: Nt.Fn -> @+vs: Fl.Val -> {f(c, Fl.Val.fun{fn, vs}) == d(c, Fl.Val.fun{fn, vs}) : R},
  ~a10: @+c: C -> @+fn: Nt.Fn -> @+vs: Fl.Val -> {f(c, Fl.Val.exp{fn, vs}) == d(c, Fl.Val.exp{fn, vs}) : R},
  ~a11: @+c: C -> {f(c, Fl.Val.nil{}) == d(c, Fl.Val.nil{}) : R},
  +c: C, v: Fl.Val) -> G(c, v, f(c, v)):
  match v:
    case Fl.Val.con{+a, +b}:
      h_con(c, a, b, val.con.rec(~C, ~R, ~f, ~d, ~G, ~hd, ~h_con, ~a0, ~a1, ~a2, ~a3, ~a4, ~a5, ~a6, ~a7, ~a8, ~a9, ~a10, ~a11, c, b))
    case Fl.Val.lab{+k}:
      %Equal.sym(R, f(c, Fl.Val.lab{k}), d(c, Fl.Val.lab{k}), a0(c, k)) : G(c, Fl.Val.lab{k}, _)
      hd(c, Fl.Val.lab{k})
    case Fl.Val.rfl{}:
      %Equal.sym(R, f(c, Fl.Val.rfl{}), d(c, Fl.Val.rfl{}), a1(c)) : G(c, Fl.Val.rfl{}, _)
      hd(c, Fl.Val.rfl{})
    case Fl.Val.opq{}:
      %Equal.sym(R, f(c, Fl.Val.opq{}), d(c, Fl.Val.opq{}), a2(c)) : G(c, Fl.Val.opq{}, _)
      hd(c, Fl.Val.opq{})
    case Fl.Val.tup{+q, +a, +b}:
      %Equal.sym(R, f(c, Fl.Val.tup{q, a, b}), d(c, Fl.Val.tup{q, a, b}), a3(c, q, a, b)) : G(c, Fl.Val.tup{q, a, b}, _)
      hd(c, Fl.Val.tup{q, a, b})
    case Fl.Val.ctor{+k, +vs}:
      %Equal.sym(R, f(c, Fl.Val.ctor{k, vs}), d(c, Fl.Val.ctor{k, vs}), a4(c, k, vs)) : G(c, Fl.Val.ctor{k, vs}, _)
      hd(c, Fl.Val.ctor{k, vs})
    case Fl.Val.nat{+n}:
      %Equal.sym(R, f(c, Fl.Val.nat{n}), d(c, Fl.Val.nat{n}), a5(c, n)) : G(c, Fl.Val.nat{n}, _)
      hd(c, Fl.Val.nat{n})
    case Fl.Val.u32{+x}:
      %Equal.sym(R, f(c, Fl.Val.u32{x}), d(c, Fl.Val.u32{x}), a6(c, x)) : G(c, Fl.Val.u32{x}, _)
      hd(c, Fl.Val.u32{x})
    case Fl.Val.word{+n, +w}:
      %Equal.sym(R, f(c, Fl.Val.word{n, w}), d(c, Fl.Val.word{n, w}), a7(c, n, w)) : G(c, Fl.Val.word{n, w}, _)
      hd(c, Fl.Val.word{n, w})
    case Fl.Val.odd{+k}:
      %Equal.sym(R, f(c, Fl.Val.odd{k}), d(c, Fl.Val.odd{k}), a8(c, k)) : G(c, Fl.Val.odd{k}, _)
      hd(c, Fl.Val.odd{k})
    case Fl.Val.fun{+fn, +vs}:
      %Equal.sym(R, f(c, Fl.Val.fun{fn, vs}), d(c, Fl.Val.fun{fn, vs}), a9(c, fn, vs)) : G(c, Fl.Val.fun{fn, vs}, _)
      hd(c, Fl.Val.fun{fn, vs})
    case Fl.Val.exp{+fn, +vs}:
      %Equal.sym(R, f(c, Fl.Val.exp{fn, vs}), d(c, Fl.Val.exp{fn, vs}), a10(c, fn, vs)) : G(c, Fl.Val.exp{fn, vs}, _)
      hd(c, Fl.Val.exp{fn, vs})
    case Fl.Val.nil{}:
      %Equal.sym(R, f(c, Fl.Val.nil{}), d(c, Fl.Val.nil{}), a11(c)) : G(c, Fl.Val.nil{}, _)
      hd(c, Fl.Val.nil{})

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
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def val.ind(~G: Fl.Val -> Type, ~step: @+u: Fl.Val -> Sub(~G, u) -> G(u), +v: Fl.Val) -> G(v):
  step(v, val.sub(~G, ~step, v))

# Extract G(a) and G(b) from Sub(~G, Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}})
def sub.node(~G: Fl.Val -> Type, -k: List<&2, Word(8n)>, -a: Fl.Val, -b: Fl.Val, -R: Type,
  s: Sub(~G, Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}), f: G(a) -> G(b) -> R) -> R:
  s(R, _ => s1 => s1(R, pa => pb => pa(R, ga => _ => pb(R, _ => s2 => s2(R, pb2 => _ => pb2(R, gb => _ => f(ga, gb)))))))

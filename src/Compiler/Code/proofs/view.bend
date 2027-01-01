# Code proofs: structural views and eliminators for Code types
# ============================================================

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/view_pick.bend as P
import ../../../Shared/proofs/nums.bend as Nu

# Single-hit predicate dispatch on Cd.Atom (7 constructors)
# 0:loc 1:lab 2:rfl 3:opq 4:nil 5:glo 6:bad

def atom.sees(-R: Type, -d: Cd.Atom -> R) -> Cd.Atom -> R -> Type:
  P.cases(Cd.Atom -> R -> Type,
    \{Cd.Atom.loc: i => P.Mark(R, d(Cd.Atom.loc{i})); \{Cd.Atom.lab: k => P.Mark(R, d(Cd.Atom.lab{k}));
    \{Cd.Atom.rfl: P.Mark(R, d(Cd.Atom.rfl{})); \{Cd.Atom.opq: P.Mark(R, d(Cd.Atom.opq{}));
    \{Cd.Atom.nil: P.Mark(R, d(Cd.Atom.nil{})); \{Cd.Atom.glo: k => P.Mark(R, d(Cd.Atom.glo{k}));
    \{Cd.Atom.bad: P.Mark(R, d(Cd.Atom.bad{})); \{}}}}}}}})

def atom.no() -> Cd.Atom -> Bool:
  \{Cd.Atom.loc: i => False{}; \{Cd.Atom.lab: k => False{}; \{Cd.Atom.rfl: False{}; \{Cd.Atom.opq: False{}; \{Cd.Atom.nil: False{}; \{Cd.Atom.glo: k => False{}; \{Cd.Atom.bad: False{}; \{}}}}}}}}

def atom.mask(+idx: Nat, pr: Cd.Atom -> Bool) -> Cd.Atom -> Bool:
  \{Cd.Atom.loc: i => P.mask.b(Nat.is_eq(idx, 0n), pr(Cd.Atom.loc{i}));
  \{Cd.Atom.lab: k => P.mask.b(Nat.is_eq(idx, 1n), pr(Cd.Atom.lab{k}));
  \{Cd.Atom.rfl: P.mask.b(Nat.is_eq(idx, 2n), pr(Cd.Atom.rfl{}));
  \{Cd.Atom.opq: P.mask.b(Nat.is_eq(idx, 3n), pr(Cd.Atom.opq{}));
  \{Cd.Atom.nil: P.mask.b(Nat.is_eq(idx, 4n), pr(Cd.Atom.nil{}));
  \{Cd.Atom.glo: k => P.mask.b(Nat.is_eq(idx, 5n), pr(Cd.Atom.glo{k}));
  \{Cd.Atom.bad: P.mask.b(Nat.is_eq(idx, 6n), pr(Cd.Atom.bad{})); \{}}}}}}}}

def Atom.Hit(idx: Nat, -pr: Cd.Atom -> Bool, -G: Cd.Atom -> Type) -> Type:
  match idx:
    case 0n: @+i: Nat -> {pr(Cd.Atom.loc{i}) == True{} : Bool} -> G(Cd.Atom.loc{i})
    case 1n: @+k: List<&2, Word(8n)> -> {pr(Cd.Atom.lab{k}) == True{} : Bool} -> G(Cd.Atom.lab{k})
    case 2n: {pr(Cd.Atom.rfl{}) == True{} : Bool} -> G(Cd.Atom.rfl{})
    case 3n: {pr(Cd.Atom.opq{}) == True{} : Bool} -> G(Cd.Atom.opq{})
    case 4n: {pr(Cd.Atom.nil{}) == True{} : Bool} -> G(Cd.Atom.nil{})
    case 5n: @+k: List<&2, Word(8n)> -> {pr(Cd.Atom.glo{k}) == True{} : Bool} -> G(Cd.Atom.glo{k})
    case 6n: {pr(Cd.Atom.bad{}) == True{} : Bool} -> G(Cd.Atom.bad{})
    case _: Unit

def atom.at(+idx: Nat, a: Cd.Atom, -pr: Cd.Atom -> Bool, -G: Cd.Atom -> Type,
  h: {pr(a) == True{} : Bool},
  e: {atom.sees(Bool, atom.mask(idx, pr)) == atom.sees(Bool, atom.no()) : Cd.Atom -> Bool -> Type},
  hit: Atom.Hit(idx, pr, G)) -> G(a):
  match a:
    case Cd.Atom.loc{+i}:
      P.at.b(idx, 0n, pr(Cd.Atom.loc{i}), G(Cd.Atom.loc{i}), n => Atom.Hit(n, pr, G), h, P.point(Cd.Atom, Bool, Cd.Atom.loc{i}, atom.sees(Bool, atom.mask(idx, pr)), atom.sees(Bool, atom.no()), e, False{}, {==}), hit, f => h0 => f(i, h0))
    case Cd.Atom.lab{+k}:
      P.at.b(idx, 1n, pr(Cd.Atom.lab{k}), G(Cd.Atom.lab{k}), n => Atom.Hit(n, pr, G), h, P.point(Cd.Atom, Bool, Cd.Atom.lab{k}, atom.sees(Bool, atom.mask(idx, pr)), atom.sees(Bool, atom.no()), e, False{}, {==}), hit, f => h0 => f(k, h0))
    case Cd.Atom.rfl{}:
      P.at.b(idx, 2n, pr(Cd.Atom.rfl{}), G(Cd.Atom.rfl{}), n => Atom.Hit(n, pr, G), h, P.point(Cd.Atom, Bool, Cd.Atom.rfl{}, atom.sees(Bool, atom.mask(idx, pr)), atom.sees(Bool, atom.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Cd.Atom.opq{}:
      P.at.b(idx, 3n, pr(Cd.Atom.opq{}), G(Cd.Atom.opq{}), n => Atom.Hit(n, pr, G), h, P.point(Cd.Atom, Bool, Cd.Atom.opq{}, atom.sees(Bool, atom.mask(idx, pr)), atom.sees(Bool, atom.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Cd.Atom.nil{}:
      P.at.b(idx, 4n, pr(Cd.Atom.nil{}), G(Cd.Atom.nil{}), n => Atom.Hit(n, pr, G), h, P.point(Cd.Atom, Bool, Cd.Atom.nil{}, atom.sees(Bool, atom.mask(idx, pr)), atom.sees(Bool, atom.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Cd.Atom.glo{+k}:
      P.at.b(idx, 5n, pr(Cd.Atom.glo{k}), G(Cd.Atom.glo{k}), n => Atom.Hit(n, pr, G), h, P.point(Cd.Atom, Bool, Cd.Atom.glo{k}, atom.sees(Bool, atom.mask(idx, pr)), atom.sees(Bool, atom.no()), e, False{}, {==}), hit, f => h0 => f(k, h0))
    case Cd.Atom.bad{}:
      P.at.b(idx, 6n, pr(Cd.Atom.bad{}), G(Cd.Atom.bad{}), n => Atom.Hit(n, pr, G), h, P.point(Cd.Atom, Bool, Cd.Atom.bad{}, atom.sees(Bool, atom.mask(idx, pr)), atom.sees(Bool, atom.no()), e, False{}, {==}), hit, f => h0 => f(h0))

# Single-hit predicate dispatch on Cd.Val (9 constructors)
# 0:lab 1:rfl 2:opq 3:tup 4:fun 5:exp 6:pap 7:nil 8:con

def val.sees(-R: Type, -d: Cd.Val -> R) -> Cd.Val -> R -> Type:
  P.cases(Cd.Val -> R -> Type,
    \{Cd.Val.lab: k => P.Mark(R, d(Cd.Val.lab{k})); \{Cd.Val.rfl: P.Mark(R, d(Cd.Val.rfl{})); \{Cd.Val.opq: P.Mark(R, d(Cd.Val.opq{}));
    \{Cd.Val.tup: q => a => b => P.Mark(R, d(Cd.Val.tup{q, a, b})); \{Cd.Val.fun: d0 => f => w => P.Mark(R, d(Cd.Val.fun{d0, f, w}));
    \{Cd.Val.exp: f => w => P.Mark(R, d(Cd.Val.exp{f, w})); \{Cd.Val.pap: k => d0 => w => P.Mark(R, d(Cd.Val.pap{k, d0, w}));
    \{Cd.Val.nil: P.Mark(R, d(Cd.Val.nil{})); \{Cd.Val.con: a => b => P.Mark(R, d(Cd.Val.con{a, b})); \{}}}}}}}}}})

def val.no() -> Cd.Val -> Bool:
  \{Cd.Val.lab: k => False{}; \{Cd.Val.rfl: False{}; \{Cd.Val.opq: False{};
  \{Cd.Val.tup: q => a => b => False{}; \{Cd.Val.fun: d => f => w => False{};
  \{Cd.Val.exp: f => w => False{}; \{Cd.Val.pap: k => d => w => False{};
  \{Cd.Val.nil: False{}; \{Cd.Val.con: a => b => False{}; \{}}}}}}}}}}

def val.mask(+idx: Nat, pr: Cd.Val -> Bool) -> Cd.Val -> Bool:
  \{Cd.Val.lab: k => P.mask.b(Nat.is_eq(idx, 0n), pr(Cd.Val.lab{k}));
  \{Cd.Val.rfl: P.mask.b(Nat.is_eq(idx, 1n), pr(Cd.Val.rfl{}));
  \{Cd.Val.opq: P.mask.b(Nat.is_eq(idx, 2n), pr(Cd.Val.opq{}));
  \{Cd.Val.tup: q => a => b => P.mask.b(Nat.is_eq(idx, 3n), pr(Cd.Val.tup{q, a, b}));
  \{Cd.Val.fun: d => f => w => P.mask.b(Nat.is_eq(idx, 4n), pr(Cd.Val.fun{d, f, w}));
  \{Cd.Val.exp: f => w => P.mask.b(Nat.is_eq(idx, 5n), pr(Cd.Val.exp{f, w}));
  \{Cd.Val.pap: k => d => w => P.mask.b(Nat.is_eq(idx, 6n), pr(Cd.Val.pap{k, d, w}));
  \{Cd.Val.nil: P.mask.b(Nat.is_eq(idx, 7n), pr(Cd.Val.nil{}));
  \{Cd.Val.con: a => b => P.mask.b(Nat.is_eq(idx, 8n), pr(Cd.Val.con{a, b})); \{}}}}}}}}}}

def Val.Hit(idx: Nat, -pr: Cd.Val -> Bool, -G: Cd.Val -> Type) -> Type:
  match idx:
    case 0n: @+k: List<&2, Word(8n)> -> {pr(Cd.Val.lab{k}) == True{} : Bool} -> G(Cd.Val.lab{k})
    case 1n: {pr(Cd.Val.rfl{}) == True{} : Bool} -> G(Cd.Val.rfl{})
    case 2n: {pr(Cd.Val.opq{}) == True{} : Bool} -> G(Cd.Val.opq{})
    case 3n: @+q: Bk.Quan -> @+a: Cd.Val -> @+b: Cd.Val -> {pr(Cd.Val.tup{q, a, b}) == True{} : Bool} -> G(Cd.Val.tup{q, a, b})
    case 4n: @+d: Bool -> @+f: Cd.Code -> @+w: Cd.Val -> {pr(Cd.Val.fun{d, f, w}) == True{} : Bool} -> G(Cd.Val.fun{d, f, w})
    case 5n: @+f: Cd.Code -> @+w: Cd.Val -> {pr(Cd.Val.exp{f, w}) == True{} : Bool} -> G(Cd.Val.exp{f, w})
    case 6n: @+k: List<&2, Word(8n)> -> @+d: Bool -> @+w: Cd.Val -> {pr(Cd.Val.pap{k, d, w}) == True{} : Bool} -> G(Cd.Val.pap{k, d, w})
    case 7n: {pr(Cd.Val.nil{}) == True{} : Bool} -> G(Cd.Val.nil{})
    case 8n: @+a: Cd.Val -> @+b: Cd.Val -> {pr(Cd.Val.con{a, b}) == True{} : Bool} -> G(Cd.Val.con{a, b})
    case _: Unit

def val.at(+idx: Nat, v: Cd.Val, -pr: Cd.Val -> Bool, -G: Cd.Val -> Type,
  h: {pr(v) == True{} : Bool},
  e: {val.sees(Bool, val.mask(idx, pr)) == val.sees(Bool, val.no()) : Cd.Val -> Bool -> Type},
  hit: Val.Hit(idx, pr, G)) -> G(v):
  match v:
    case Cd.Val.lab{+k}:
      P.at.b(idx, 0n, pr(Cd.Val.lab{k}), G(Cd.Val.lab{k}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.lab{k}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(k, h0))
    case Cd.Val.rfl{}:
      P.at.b(idx, 1n, pr(Cd.Val.rfl{}), G(Cd.Val.rfl{}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.rfl{}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Cd.Val.opq{}:
      P.at.b(idx, 2n, pr(Cd.Val.opq{}), G(Cd.Val.opq{}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.opq{}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Cd.Val.tup{+q, +a, +b}:
      P.at.b(idx, 3n, pr(Cd.Val.tup{q, a, b}), G(Cd.Val.tup{q, a, b}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.tup{q, a, b}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(q, a, b, h0))
    case Cd.Val.fun{+d, +fn, +w}:
      P.at.b(idx, 4n, pr(Cd.Val.fun{d, fn, w}), G(Cd.Val.fun{d, fn, w}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.fun{d, fn, w}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(d, fn, w, h0))
    case Cd.Val.exp{+fn, +w}:
      P.at.b(idx, 5n, pr(Cd.Val.exp{fn, w}), G(Cd.Val.exp{fn, w}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.exp{fn, w}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(fn, w, h0))
    case Cd.Val.pap{+k, +d, +w}:
      P.at.b(idx, 6n, pr(Cd.Val.pap{k, d, w}), G(Cd.Val.pap{k, d, w}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.pap{k, d, w}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(k, d, w, h0))
    case Cd.Val.nil{}:
      P.at.b(idx, 7n, pr(Cd.Val.nil{}), G(Cd.Val.nil{}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.nil{}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Cd.Val.con{+a, +b}:
      P.at.b(idx, 8n, pr(Cd.Val.con{a, b}), G(Cd.Val.con{a, b}), n => Val.Hit(n, pr, G), h, P.point(Cd.Val, Bool, Cd.Val.con{a, b}, val.sees(Bool, val.mask(idx, pr)), val.sees(Bool, val.no()), e, False{}, {==}), hit, f => h0 => f(a, b, h0))

# Single-hit predicate dispatch on Cd.Code (24 constructors)
# 0:ret 1:lit 2:eval 3:app 4:apply 5:call 6:jump 7:push 8:tup 9:con 10:clo 11:exp
# 12:pap 13:open 14:split 15:unpair 16:data 17:mat 18:case 19:rfl 20:min 21:cut 22:more 23:stuck

def code.sees(-R: Type, -d: Cd.Code -> R) -> Cd.Code -> R -> Type:
  P.cases(Cd.Code -> R -> Type,
    \{Cd.Code.ret: x => P.Mark(R, d(Cd.Code.ret{x})); \{Cd.Code.lit: v => P.Mark(R, d(Cd.Code.lit{v})); \{Cd.Code.eval: x => P.Mark(R, d(Cd.Code.eval{x}));
    \{Cd.Code.app: b => f => x => P.Mark(R, d(Cd.Code.app{b, f, x})); \{Cd.Code.apply: t => f => p => P.Mark(R, d(Cd.Code.apply{t, f, p}));
    \{Cd.Code.call: k => as => P.Mark(R, d(Cd.Code.call{k, as})); \{Cd.Code.jump: k => P.Mark(R, d(Cd.Code.jump{k}));
    \{Cd.Code.push: f => as => c0 => P.Mark(R, d(Cd.Code.push{f, as, c0})); \{Cd.Code.tup: q => x => y => c0 => P.Mark(R, d(Cd.Code.tup{q, x, y, c0}));
    \{Cd.Code.con: x => y => c0 => P.Mark(R, d(Cd.Code.con{x, y, c0})); \{Cd.Code.clo: b => f => as => c0 => P.Mark(R, d(Cd.Code.clo{b, f, as, c0}));
    \{Cd.Code.exp: f => as => c0 => P.Mark(R, d(Cd.Code.exp{f, as, c0})); \{Cd.Code.pap: k => b => x => c0 => P.Mark(R, d(Cd.Code.pap{k, b, x, c0}));
    \{Cd.Code.open: x => c0 => P.Mark(R, d(Cd.Code.open{x, c0})); \{Cd.Code.split: b => x => c0 => P.Mark(R, d(Cd.Code.split{b, x, c0}));
    \{Cd.Code.unpair: x => c0 => P.Mark(R, d(Cd.Code.unpair{x, c0})); \{Cd.Code.data: x => c0 => P.Mark(R, d(Cd.Code.data{x, c0}));
    \{Cd.Code.mat: x => k => h0 => m0 => P.Mark(R, d(Cd.Code.mat{x, k, h0, m0})); \{Cd.Code.case: x => k => n => h0 => m0 => P.Mark(R, d(Cd.Code.case{x, k, n, h0, m0}));
    \{Cd.Code.rfl: x => c0 => P.Mark(R, d(Cd.Code.rfl{x, c0})); \{Cd.Code.min: x => y => P.Mark(R, d(Cd.Code.min{x, y}));
    \{Cd.Code.cut: as => c0 => P.Mark(R, d(Cd.Code.cut{as, c0})); \{Cd.Code.more: x => h0 => m0 => P.Mark(R, d(Cd.Code.more{x, h0, m0}));
    \{Cd.Code.stuck: P.Mark(R, d(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}})

def code.no() -> Cd.Code -> Bool:
  \{Cd.Code.ret: x => False{}; \{Cd.Code.lit: v => False{}; \{Cd.Code.eval: x => False{};
  \{Cd.Code.app: d => f => x => False{}; \{Cd.Code.apply: t => f => p => False{};
  \{Cd.Code.call: k => as => False{}; \{Cd.Code.jump: k => False{};
  \{Cd.Code.push: f => as => c0 => False{}; \{Cd.Code.tup: q => x => y => c0 => False{};
  \{Cd.Code.con: x => y => c0 => False{}; \{Cd.Code.clo: d => f => as => c0 => False{};
  \{Cd.Code.exp: f => as => c0 => False{}; \{Cd.Code.pap: k => d => x => c0 => False{};
  \{Cd.Code.open: x => c0 => False{}; \{Cd.Code.split: d => x => c0 => False{};
  \{Cd.Code.unpair: x => c0 => False{}; \{Cd.Code.data: x => c0 => False{};
  \{Cd.Code.mat: x => k => h0 => m0 => False{}; \{Cd.Code.case: x => k => n => h0 => m0 => False{};
  \{Cd.Code.rfl: x => c0 => False{}; \{Cd.Code.min: x => y => False{};
  \{Cd.Code.cut: as => c0 => False{}; \{Cd.Code.more: x => h0 => m0 => False{};
  \{Cd.Code.stuck: False{}; \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.mask(+idx: Nat, pr: Cd.Code -> Bool) -> Cd.Code -> Bool:
  \{Cd.Code.ret: x => P.mask.b(Nat.is_eq(idx, 0n), pr(Cd.Code.ret{x}));
  \{Cd.Code.lit: v => P.mask.b(Nat.is_eq(idx, 1n), pr(Cd.Code.lit{v}));
  \{Cd.Code.eval: x => P.mask.b(Nat.is_eq(idx, 2n), pr(Cd.Code.eval{x}));
  \{Cd.Code.app: d => f => x => P.mask.b(Nat.is_eq(idx, 3n), pr(Cd.Code.app{d, f, x}));
  \{Cd.Code.apply: t => f => p => P.mask.b(Nat.is_eq(idx, 4n), pr(Cd.Code.apply{t, f, p}));
  \{Cd.Code.call: k => as => P.mask.b(Nat.is_eq(idx, 5n), pr(Cd.Code.call{k, as}));
  \{Cd.Code.jump: k => P.mask.b(Nat.is_eq(idx, 6n), pr(Cd.Code.jump{k}));
  \{Cd.Code.push: f => as => c0 => P.mask.b(Nat.is_eq(idx, 7n), pr(Cd.Code.push{f, as, c0}));
  \{Cd.Code.tup: q => x => y => c0 => P.mask.b(Nat.is_eq(idx, 8n), pr(Cd.Code.tup{q, x, y, c0}));
  \{Cd.Code.con: x => y => c0 => P.mask.b(Nat.is_eq(idx, 9n), pr(Cd.Code.con{x, y, c0}));
  \{Cd.Code.clo: d => f => as => c0 => P.mask.b(Nat.is_eq(idx, 10n), pr(Cd.Code.clo{d, f, as, c0}));
  \{Cd.Code.exp: f => as => c0 => P.mask.b(Nat.is_eq(idx, 11n), pr(Cd.Code.exp{f, as, c0}));
  \{Cd.Code.pap: k => d => x => c0 => P.mask.b(Nat.is_eq(idx, 12n), pr(Cd.Code.pap{k, d, x, c0}));
  \{Cd.Code.open: x => c0 => P.mask.b(Nat.is_eq(idx, 13n), pr(Cd.Code.open{x, c0}));
  \{Cd.Code.split: d => x => c0 => P.mask.b(Nat.is_eq(idx, 14n), pr(Cd.Code.split{d, x, c0}));
  \{Cd.Code.unpair: x => c0 => P.mask.b(Nat.is_eq(idx, 15n), pr(Cd.Code.unpair{x, c0}));
  \{Cd.Code.data: x => c0 => P.mask.b(Nat.is_eq(idx, Nu.n16()), pr(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: x => k => h0 => m0 => P.mask.b(Nat.is_eq(idx, Nu.n17()), pr(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: x => k => n => h0 => m0 => P.mask.b(Nat.is_eq(idx, Nu.n18()), pr(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: x => c0 => P.mask.b(Nat.is_eq(idx, Nu.n19()), pr(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: x => y => P.mask.b(Nat.is_eq(idx, Nu.n20()), pr(Cd.Code.min{x, y}));
  \{Cd.Code.cut: as => c0 => P.mask.b(Nat.is_eq(idx, Nu.n21()), pr(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: x => h0 => m0 => P.mask.b(Nat.is_eq(idx, Nu.n22()), pr(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.b(Nat.is_eq(idx, Nu.n23()), pr(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def Code.Hit(idx: Nat, -pr: Cd.Code -> Bool, -G: Cd.Code -> Type) -> Type:
  match idx:
    case 0n: @+x: Cd.Atom -> {pr(Cd.Code.ret{x}) == True{} : Bool} -> G(Cd.Code.ret{x})
    case 1n: @+v: Cd.Val -> {pr(Cd.Code.lit{v}) == True{} : Bool} -> G(Cd.Code.lit{v})
    case 2n: @+x: Cd.Atom -> {pr(Cd.Code.eval{x}) == True{} : Bool} -> G(Cd.Code.eval{x})
    case 3n: @+d: Bool -> @+f: Cd.Atom -> @+x: Cd.Atom -> {pr(Cd.Code.app{d, f, x}) == True{} : Bool} -> G(Cd.Code.app{d, f, x})
    case 4n: @+t: Bool -> @+f: Cd.Atom -> @+p: Cd.Atom -> {pr(Cd.Code.apply{t, f, p}) == True{} : Bool} -> G(Cd.Code.apply{t, f, p})
    case 5n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Cd.Atom> -> {pr(Cd.Code.call{k, as}) == True{} : Bool} -> G(Cd.Code.call{k, as})
    case 6n: @+k: List<&2, Word(8n)> -> {pr(Cd.Code.jump{k}) == True{} : Bool} -> G(Cd.Code.jump{k})
    case 7n: @+f: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> {pr(Cd.Code.push{f, as, c0}) == True{} : Bool} -> G(Cd.Code.push{f, as, c0})
    case 8n: @+q: Bk.Quan -> @+x: Cd.Atom -> @+y: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.tup{q, x, y, c0}) == True{} : Bool} -> G(Cd.Code.tup{q, x, y, c0})
    case 9n: @+x: Cd.Atom -> @+y: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.con{x, y, c0}) == True{} : Bool} -> G(Cd.Code.con{x, y, c0})
    case 10n: @+d: Bool -> @+f: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> {pr(Cd.Code.clo{d, f, as, c0}) == True{} : Bool} -> G(Cd.Code.clo{d, f, as, c0})
    case 11n: @+f: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> {pr(Cd.Code.exp{f, as, c0}) == True{} : Bool} -> G(Cd.Code.exp{f, as, c0})
    case 12n: @+k: List<&2, Word(8n)> -> @+d: Bool -> @+x: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.pap{k, d, x, c0}) == True{} : Bool} -> G(Cd.Code.pap{k, d, x, c0})
    case 13n: @+x: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.open{x, c0}) == True{} : Bool} -> G(Cd.Code.open{x, c0})
    case 14n: @+d: Bool -> @+x: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.split{d, x, c0}) == True{} : Bool} -> G(Cd.Code.split{d, x, c0})
    case 15n: @+x: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.unpair{x, c0}) == True{} : Bool} -> G(Cd.Code.unpair{x, c0})
    case 16n: @+x: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.data{x, c0}) == True{} : Bool} -> G(Cd.Code.data{x, c0})
    case 17n: @+x: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+h0: Cd.Code -> @+m0: Cd.Code -> {pr(Cd.Code.mat{x, k, h0, m0}) == True{} : Bool} -> G(Cd.Code.mat{x, k, h0, m0})
    case 18n: @+x: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h0: Cd.Code -> @+m0: Cd.Code -> {pr(Cd.Code.case{x, k, n, h0, m0}) == True{} : Bool} -> G(Cd.Code.case{x, k, n, h0, m0})
    case 19n: @+x: Cd.Atom -> @+c0: Cd.Code -> {pr(Cd.Code.rfl{x, c0}) == True{} : Bool} -> G(Cd.Code.rfl{x, c0})
    case 20n: @+x: Cd.Atom -> @+y: Cd.Atom -> {pr(Cd.Code.min{x, y}) == True{} : Bool} -> G(Cd.Code.min{x, y})
    case 21n: @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> {pr(Cd.Code.cut{as, c0}) == True{} : Bool} -> G(Cd.Code.cut{as, c0})
    case 22n: @+x: Cd.Atom -> @+h0: Cd.Code -> @+m0: Cd.Code -> {pr(Cd.Code.more{x, h0, m0}) == True{} : Bool} -> G(Cd.Code.more{x, h0, m0})
    case 23n: {pr(Cd.Code.stuck{}) == True{} : Bool} -> G(Cd.Code.stuck{})
    case _: Unit

def code.at(+idx: Nat, c: Cd.Code, -pr: Cd.Code -> Bool, -G: Cd.Code -> Type,
  h: {pr(c) == True{} : Bool},
  e: {code.sees(Bool, code.mask(idx, pr)) == code.sees(Bool, code.no()) : Cd.Code -> Bool -> Type},
  hit: Code.Hit(idx, pr, G)) -> G(c):
  match c:
    case Cd.Code.ret{+x}:
      P.at.b(idx, 0n, pr(Cd.Code.ret{x}), G(Cd.Code.ret{x}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.ret{x}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, h0))
    case Cd.Code.lit{+v}:
      P.at.b(idx, 1n, pr(Cd.Code.lit{v}), G(Cd.Code.lit{v}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.lit{v}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(v, h0))
    case Cd.Code.eval{+x}:
      P.at.b(idx, 2n, pr(Cd.Code.eval{x}), G(Cd.Code.eval{x}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.eval{x}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, h0))
    case Cd.Code.app{+d, +fn, +x}:
      P.at.b(idx, 3n, pr(Cd.Code.app{d, fn, x}), G(Cd.Code.app{d, fn, x}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.app{d, fn, x}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(d, fn, x, h0))
    case Cd.Code.apply{+t, +fn, +p}:
      P.at.b(idx, 4n, pr(Cd.Code.apply{t, fn, p}), G(Cd.Code.apply{t, fn, p}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.apply{t, fn, p}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(t, fn, p, h0))
    case Cd.Code.call{+k, +as}:
      P.at.b(idx, 5n, pr(Cd.Code.call{k, as}), G(Cd.Code.call{k, as}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.call{k, as}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(k, as, h0))
    case Cd.Code.jump{+k}:
      P.at.b(idx, 6n, pr(Cd.Code.jump{k}), G(Cd.Code.jump{k}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.jump{k}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(k, h0))
    case Cd.Code.push{+fn, +as, +c0}:
      P.at.b(idx, 7n, pr(Cd.Code.push{fn, as, c0}), G(Cd.Code.push{fn, as, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.push{fn, as, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(fn, as, c0, h0))
    case Cd.Code.tup{+q, +x, +y, +c0}:
      P.at.b(idx, 8n, pr(Cd.Code.tup{q, x, y, c0}), G(Cd.Code.tup{q, x, y, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.tup{q, x, y, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(q, x, y, c0, h0))
    case Cd.Code.con{+x, +y, +c0}:
      P.at.b(idx, 9n, pr(Cd.Code.con{x, y, c0}), G(Cd.Code.con{x, y, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.con{x, y, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, y, c0, h0))
    case Cd.Code.clo{+d, +fn, +as, +c0}:
      P.at.b(idx, 10n, pr(Cd.Code.clo{d, fn, as, c0}), G(Cd.Code.clo{d, fn, as, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.clo{d, fn, as, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(d, fn, as, c0, h0))
    case Cd.Code.exp{+fn, +as, +c0}:
      P.at.b(idx, 11n, pr(Cd.Code.exp{fn, as, c0}), G(Cd.Code.exp{fn, as, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.exp{fn, as, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(fn, as, c0, h0))
    case Cd.Code.pap{+k, +d, +x, +c0}:
      P.at.b(idx, 12n, pr(Cd.Code.pap{k, d, x, c0}), G(Cd.Code.pap{k, d, x, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.pap{k, d, x, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(k, d, x, c0, h0))
    case Cd.Code.open{+x, +c0}:
      P.at.b(idx, 13n, pr(Cd.Code.open{x, c0}), G(Cd.Code.open{x, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.open{x, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.split{+d, +x, +c0}:
      P.at.b(idx, 14n, pr(Cd.Code.split{d, x, c0}), G(Cd.Code.split{d, x, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.split{d, x, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(d, x, c0, h0))
    case Cd.Code.unpair{+x, +c0}:
      P.at.b(idx, 15n, pr(Cd.Code.unpair{x, c0}), G(Cd.Code.unpair{x, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.unpair{x, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.data{+x, +c0}:
      P.at.b(idx, Nu.n16(), pr(Cd.Code.data{x, c0}), G(Cd.Code.data{x, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.data{x, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.mat{+x, +k, +h0, +m0}:
      P.at.b(idx, Nu.n17(), pr(Cd.Code.mat{x, k, h0, m0}), G(Cd.Code.mat{x, k, h0, m0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.mat{x, k, h0, m0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h1 => f(x, k, h0, m0, h1))
    case Cd.Code.case{+x, +k, +n, +h0, +m0}:
      P.at.b(idx, Nu.n18(), pr(Cd.Code.case{x, k, n, h0, m0}), G(Cd.Code.case{x, k, n, h0, m0}), n0 => Code.Hit(n0, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.case{x, k, n, h0, m0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h1 => f(x, k, n, h0, m0, h1))
    case Cd.Code.rfl{+x, +c0}:
      P.at.b(idx, Nu.n19(), pr(Cd.Code.rfl{x, c0}), G(Cd.Code.rfl{x, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.rfl{x, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.min{+x, +y}:
      P.at.b(idx, Nu.n20(), pr(Cd.Code.min{x, y}), G(Cd.Code.min{x, y}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.min{x, y}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(x, y, h0))
    case Cd.Code.cut{+as, +c0}:
      P.at.b(idx, Nu.n21(), pr(Cd.Code.cut{as, c0}), G(Cd.Code.cut{as, c0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.cut{as, c0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(as, c0, h0))
    case Cd.Code.more{+x, +h0, +m0}:
      P.at.b(idx, Nu.n22(), pr(Cd.Code.more{x, h0, m0}), G(Cd.Code.more{x, h0, m0}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.more{x, h0, m0}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h1 => f(x, h0, m0, h1))
    case Cd.Code.stuck{}:
      P.at.b(idx, Nu.n23(), pr(Cd.Code.stuck{}), G(Cd.Code.stuck{}), n => Code.Hit(n, pr, G), h, P.point(Cd.Code, Bool, Cd.Code.stuck{}, code.sees(Bool, code.mask(idx, pr)), code.sees(Bool, code.no()), e, False{}, {==}), hit, f => h0 => f(h0))

# Single-hit function dispatch on Cd.Val (9 constructors)
# 0:lab 1:rfl 2:opq 3:tup 4:fun 5:exp 6:pap 7:nil 8:con

def val.def_f(-R: Type, d: Cd.Val -> R) -> Cd.Val -> R:
  \{Cd.Val.lab: k => d(Cd.Val.lab{k}); \{Cd.Val.rfl: d(Cd.Val.rfl{}); \{Cd.Val.opq: d(Cd.Val.opq{});
  \{Cd.Val.tup: q => a => b => d(Cd.Val.tup{q, a, b}); \{Cd.Val.fun: d0 => f => w => d(Cd.Val.fun{d0, f, w});
  \{Cd.Val.exp: f => w => d(Cd.Val.exp{f, w}); \{Cd.Val.pap: k => d0 => w => d(Cd.Val.pap{k, d0, w});
  \{Cd.Val.nil: d(Cd.Val.nil{}); \{Cd.Val.con: a => b => d(Cd.Val.con{a, b}); \{}}}}}}}}}}

def val.mask_f(+idx: Nat, -R: Type, f: Cd.Val -> R, d: Cd.Val -> R) -> Cd.Val -> R:
  \{Cd.Val.lab: +k => P.mask.f(Nat.is_eq(idx, 0n), R, f(Cd.Val.lab{k}), d(Cd.Val.lab{k}));
  \{Cd.Val.rfl: P.mask.f(Nat.is_eq(idx, 1n), R, f(Cd.Val.rfl{}), d(Cd.Val.rfl{}));
  \{Cd.Val.opq: P.mask.f(Nat.is_eq(idx, 2n), R, f(Cd.Val.opq{}), d(Cd.Val.opq{}));
  \{Cd.Val.tup: +q => +a => +b => P.mask.f(Nat.is_eq(idx, 3n), R, f(Cd.Val.tup{q, a, b}), d(Cd.Val.tup{q, a, b}));
  \{Cd.Val.fun: +d0 => +fn => +w => P.mask.f(Nat.is_eq(idx, 4n), R, f(Cd.Val.fun{d0, fn, w}), d(Cd.Val.fun{d0, fn, w}));
  \{Cd.Val.exp: +fn => +w => P.mask.f(Nat.is_eq(idx, 5n), R, f(Cd.Val.exp{fn, w}), d(Cd.Val.exp{fn, w}));
  \{Cd.Val.pap: +k => +d0 => +w => P.mask.f(Nat.is_eq(idx, 6n), R, f(Cd.Val.pap{k, d0, w}), d(Cd.Val.pap{k, d0, w}));
  \{Cd.Val.nil: P.mask.f(Nat.is_eq(idx, 7n), R, f(Cd.Val.nil{}), d(Cd.Val.nil{}));
  \{Cd.Val.con: +a => +b => P.mask.f(Nat.is_eq(idx, 8n), R, f(Cd.Val.con{a, b}), d(Cd.Val.con{a, b})); \{}}}}}}}}}}

def Val.HitF(idx: Nat, -R: Type, f: Cd.Val -> R, G: Cd.Val -> R -> Type) -> Type:
  match idx:
    case 0n: @+k: List<&2, Word(8n)> -> G(Cd.Val.lab{k}, P.applied(Cd.Val, R, f, Cd.Val.lab{k}))
    case 1n: G(Cd.Val.rfl{}, P.applied(Cd.Val, R, f, Cd.Val.rfl{}))
    case 2n: G(Cd.Val.opq{}, P.applied(Cd.Val, R, f, Cd.Val.opq{}))
    case 3n: @+q: Bk.Quan -> @+a: Cd.Val -> @+b: Cd.Val -> G(Cd.Val.tup{q, a, b}, P.applied(Cd.Val, R, f, Cd.Val.tup{q, a, b}))
    case 4n: @+d0: Bool -> @+fn: Cd.Code -> @+w: Cd.Val -> G(Cd.Val.fun{d0, fn, w}, P.applied(Cd.Val, R, f, Cd.Val.fun{d0, fn, w}))
    case 5n: @+fn: Cd.Code -> @+w: Cd.Val -> G(Cd.Val.exp{fn, w}, P.applied(Cd.Val, R, f, Cd.Val.exp{fn, w}))
    case 6n: @+k: List<&2, Word(8n)> -> @+d0: Bool -> @+w: Cd.Val -> G(Cd.Val.pap{k, d0, w}, P.applied(Cd.Val, R, f, Cd.Val.pap{k, d0, w}))
    case 7n: G(Cd.Val.nil{}, P.applied(Cd.Val, R, f, Cd.Val.nil{}))
    case 8n: @+a: Cd.Val -> @+b: Cd.Val -> G(Cd.Val.con{a, b}, P.applied(Cd.Val, R, f, Cd.Val.con{a, b}))
    case _: Unit

def val.at.f(+idx: Nat, -R: Type, v: Cd.Val, -f: Cd.Val -> R, -d: Cd.Val -> R, -G: Cd.Val -> R -> Type,
  hd: @+x: Cd.Val -> G(x, d(x)),
  e: {val.sees(R, val.mask_f(idx, R, f, d)) == val.sees(R, val.def_f(R, d)) : Cd.Val -> R -> Type},
  hit: Val.HitF(idx, R, f, G)) -> G(v, f(v)):
  match v:
    case Cd.Val.lab{+k}:
      P.at.f(idx, 0n, R, f(Cd.Val.lab{k}), d(Cd.Val.lab{k}), r => G(Cd.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.lab{k}), P.point(Cd.Val, R, Cd.Val.lab{k}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.lab{k}), {==}), hit, h => h(k))
    case Cd.Val.rfl{}:
      P.at.f(idx, 1n, R, f(Cd.Val.rfl{}), d(Cd.Val.rfl{}), r => G(Cd.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.rfl{}), P.point(Cd.Val, R, Cd.Val.rfl{}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.rfl{}), {==}), hit, h => h)
    case Cd.Val.opq{}:
      P.at.f(idx, 2n, R, f(Cd.Val.opq{}), d(Cd.Val.opq{}), r => G(Cd.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.opq{}), P.point(Cd.Val, R, Cd.Val.opq{}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.opq{}), {==}), hit, h => h)
    case Cd.Val.tup{+q, +a, +b}:
      P.at.f(idx, 3n, R, f(Cd.Val.tup{q, a, b}), d(Cd.Val.tup{q, a, b}), r => G(Cd.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.tup{q, a, b}), P.point(Cd.Val, R, Cd.Val.tup{q, a, b}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.tup{q, a, b}), {==}), hit, h => h(q, a, b))
    case Cd.Val.fun{+d0, +fn, +w}:
      P.at.f(idx, 4n, R, f(Cd.Val.fun{d0, fn, w}), d(Cd.Val.fun{d0, fn, w}), r => G(Cd.Val.fun{d0, fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.fun{d0, fn, w}), P.point(Cd.Val, R, Cd.Val.fun{d0, fn, w}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.fun{d0, fn, w}), {==}), hit, h => h(d0, fn, w))
    case Cd.Val.exp{+fn, +w}:
      P.at.f(idx, 5n, R, f(Cd.Val.exp{fn, w}), d(Cd.Val.exp{fn, w}), r => G(Cd.Val.exp{fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.exp{fn, w}), P.point(Cd.Val, R, Cd.Val.exp{fn, w}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.exp{fn, w}), {==}), hit, h => h(fn, w))
    case Cd.Val.pap{+k, +d0, +w}:
      P.at.f(idx, 6n, R, f(Cd.Val.pap{k, d0, w}), d(Cd.Val.pap{k, d0, w}), r => G(Cd.Val.pap{k, d0, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.pap{k, d0, w}), P.point(Cd.Val, R, Cd.Val.pap{k, d0, w}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.pap{k, d0, w}), {==}), hit, h => h(k, d0, w))
    case Cd.Val.nil{}:
      P.at.f(idx, 7n, R, f(Cd.Val.nil{}), d(Cd.Val.nil{}), r => G(Cd.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.nil{}), P.point(Cd.Val, R, Cd.Val.nil{}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.nil{}), {==}), hit, h => h)
    case Cd.Val.con{+a, +b}:
      P.at.f(idx, 8n, R, f(Cd.Val.con{a, b}), d(Cd.Val.con{a, b}), r => G(Cd.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.con{a, b}), P.point(Cd.Val, R, Cd.Val.con{a, b}, val.sees(R, val.mask_f(idx, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.con{a, b}), {==}), hit, h => h(a, b))

def val.except(+idx: Nat, -R: Type, v: Cd.Val, -f: Cd.Val -> R, -g: Cd.Val -> R,
  e: {val.sees(R, val.mask_f(idx, R, f, g)) == val.sees(R, val.def_f(R, g)) : Cd.Val -> R -> Type},
  hit: Val.HitF(idx, R, f, x => y => {y == g(x) : R})) -> {f(v) == g(v) : R}:
  val.at.f(idx, R, v, f, g, x => y => {y == g(x) : R}, _ => {==}, e, hit)


def val.eq(-R: Type, v: Cd.Val, -f: Cd.Val -> R, -g: Cd.Val -> R,
  e: {val.sees(R, val.def_f(R, f)) == val.sees(R, val.def_f(R, g)) : Cd.Val -> R -> Type}) -> {f(v) == g(v) : R}:
  val.at.f(9n, R, v, f, g, x => y => {y == g(x) : R}, _ => {==}, e, Unit{})


def val.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Cd.Val -> R, d: Cd.Val -> R) -> Cd.Val -> R:
  \{Cd.Val.lab: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Cd.Val.lab{k}), d(Cd.Val.lab{k}));
  \{Cd.Val.rfl: P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Cd.Val.rfl{}), d(Cd.Val.rfl{}));
  \{Cd.Val.opq: P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Cd.Val.opq{}), d(Cd.Val.opq{}));
  \{Cd.Val.tup: +q => +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Cd.Val.tup{q, a, b}), d(Cd.Val.tup{q, a, b}));
  \{Cd.Val.fun: +d0 => +fn => +w => P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Cd.Val.fun{d0, fn, w}), d(Cd.Val.fun{d0, fn, w}));
  \{Cd.Val.exp: +fn => +w => P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Cd.Val.exp{fn, w}), d(Cd.Val.exp{fn, w}));
  \{Cd.Val.pap: +k => +d0 => +w => P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Cd.Val.pap{k, d0, w}), d(Cd.Val.pap{k, d0, w}));
  \{Cd.Val.nil: P.mask.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Cd.Val.nil{}), d(Cd.Val.nil{}));
  \{Cd.Val.con: +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Cd.Val.con{a, b}), d(Cd.Val.con{a, b})); \{}}}}}}}}}}

def val.at.f2(+i0: Nat, +i1: Nat, -R: Type, v: Cd.Val, -f: Cd.Val -> R, -d: Cd.Val -> R, -G: Cd.Val -> R -> Type,
  hd: @+x: Cd.Val -> G(x, d(x)),
  e: {val.sees(R, val.mask_f2(i0, i1, R, f, d)) == val.sees(R, val.def_f(R, d)) : Cd.Val -> R -> Type},
  h0: Val.HitF(i0, R, f, G), h1: Val.HitF(i1, R, f, G)) -> G(v, f(v)):
  match v:
    case Cd.Val.lab{+k}:
      P.at.f2(i0, i1, 0n, R, f(Cd.Val.lab{k}), d(Cd.Val.lab{k}), r => G(Cd.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.lab{k}), P.point(Cd.Val, R, Cd.Val.lab{k}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.lab{k}), {==}), h0, h1, h => h(k))
    case Cd.Val.rfl{}:
      P.at.f2(i0, i1, 1n, R, f(Cd.Val.rfl{}), d(Cd.Val.rfl{}), r => G(Cd.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.rfl{}), P.point(Cd.Val, R, Cd.Val.rfl{}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.rfl{}), {==}), h0, h1, h => h)
    case Cd.Val.opq{}:
      P.at.f2(i0, i1, 2n, R, f(Cd.Val.opq{}), d(Cd.Val.opq{}), r => G(Cd.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.opq{}), P.point(Cd.Val, R, Cd.Val.opq{}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.opq{}), {==}), h0, h1, h => h)
    case Cd.Val.tup{+q, +a, +b}:
      P.at.f2(i0, i1, 3n, R, f(Cd.Val.tup{q, a, b}), d(Cd.Val.tup{q, a, b}), r => G(Cd.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.tup{q, a, b}), P.point(Cd.Val, R, Cd.Val.tup{q, a, b}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.tup{q, a, b}), {==}), h0, h1, h => h(q, a, b))
    case Cd.Val.fun{+d0, +fn, +w}:
      P.at.f2(i0, i1, 4n, R, f(Cd.Val.fun{d0, fn, w}), d(Cd.Val.fun{d0, fn, w}), r => G(Cd.Val.fun{d0, fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.fun{d0, fn, w}), P.point(Cd.Val, R, Cd.Val.fun{d0, fn, w}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.fun{d0, fn, w}), {==}), h0, h1, h => h(d0, fn, w))
    case Cd.Val.exp{+fn, +w}:
      P.at.f2(i0, i1, 5n, R, f(Cd.Val.exp{fn, w}), d(Cd.Val.exp{fn, w}), r => G(Cd.Val.exp{fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.exp{fn, w}), P.point(Cd.Val, R, Cd.Val.exp{fn, w}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.exp{fn, w}), {==}), h0, h1, h => h(fn, w))
    case Cd.Val.pap{+k, +d0, +w}:
      P.at.f2(i0, i1, 6n, R, f(Cd.Val.pap{k, d0, w}), d(Cd.Val.pap{k, d0, w}), r => G(Cd.Val.pap{k, d0, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.pap{k, d0, w}), P.point(Cd.Val, R, Cd.Val.pap{k, d0, w}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.pap{k, d0, w}), {==}), h0, h1, h => h(k, d0, w))
    case Cd.Val.nil{}:
      P.at.f2(i0, i1, 7n, R, f(Cd.Val.nil{}), d(Cd.Val.nil{}), r => G(Cd.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.nil{}), P.point(Cd.Val, R, Cd.Val.nil{}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.nil{}), {==}), h0, h1, h => h)
    case Cd.Val.con{+a, +b}:
      P.at.f2(i0, i1, 8n, R, f(Cd.Val.con{a, b}), d(Cd.Val.con{a, b}), r => G(Cd.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.con{a, b}), P.point(Cd.Val, R, Cd.Val.con{a, b}, val.sees(R, val.mask_f2(i0, i1, R, f, d)), val.sees(R, val.def_f(R, d)), e, d(Cd.Val.con{a, b}), {==}), h0, h1, h => h(a, b))

# Single/two-hit function & Maybe dispatch on Cd.Atom (7 constructors)
# --------------------------------------------------------------------

def atom.def_f(-R: Type, d: Cd.Atom -> R) -> Cd.Atom -> R:
  \{Cd.Atom.loc: i => d(Cd.Atom.loc{i}); \{Cd.Atom.lab: k => d(Cd.Atom.lab{k});
  \{Cd.Atom.rfl: d(Cd.Atom.rfl{}); \{Cd.Atom.opq: d(Cd.Atom.opq{});
  \{Cd.Atom.nil: d(Cd.Atom.nil{}); \{Cd.Atom.glo: k => d(Cd.Atom.glo{k});
  \{Cd.Atom.bad: d(Cd.Atom.bad{}); \{}}}}}}}}

def atom.mask_f(+idx: Nat, -R: Type, f: Cd.Atom -> R, d: Cd.Atom -> R) -> Cd.Atom -> R:
  \{Cd.Atom.loc: +i => P.mask.f(Nat.is_eq(idx, 0n), R, f(Cd.Atom.loc{i}), d(Cd.Atom.loc{i}));
  \{Cd.Atom.lab: +k => P.mask.f(Nat.is_eq(idx, 1n), R, f(Cd.Atom.lab{k}), d(Cd.Atom.lab{k}));
  \{Cd.Atom.rfl: P.mask.f(Nat.is_eq(idx, 2n), R, f(Cd.Atom.rfl{}), d(Cd.Atom.rfl{}));
  \{Cd.Atom.opq: P.mask.f(Nat.is_eq(idx, 3n), R, f(Cd.Atom.opq{}), d(Cd.Atom.opq{}));
  \{Cd.Atom.nil: P.mask.f(Nat.is_eq(idx, 4n), R, f(Cd.Atom.nil{}), d(Cd.Atom.nil{}));
  \{Cd.Atom.glo: +k => P.mask.f(Nat.is_eq(idx, 5n), R, f(Cd.Atom.glo{k}), d(Cd.Atom.glo{k}));
  \{Cd.Atom.bad: P.mask.f(Nat.is_eq(idx, 6n), R, f(Cd.Atom.bad{}), d(Cd.Atom.bad{})); \{}}}}}}}}

def Atom.HitF(idx: Nat, -R: Type, f: Cd.Atom -> R, G: Cd.Atom -> R -> Type) -> Type:
  match idx:
    case 0n: @+i: Nat -> G(Cd.Atom.loc{i}, P.applied(Cd.Atom, R, f, Cd.Atom.loc{i}))
    case 1n: @+k: List<&2, Word(8n)> -> G(Cd.Atom.lab{k}, P.applied(Cd.Atom, R, f, Cd.Atom.lab{k}))
    case 2n: G(Cd.Atom.rfl{}, P.applied(Cd.Atom, R, f, Cd.Atom.rfl{}))
    case 3n: G(Cd.Atom.opq{}, P.applied(Cd.Atom, R, f, Cd.Atom.opq{}))
    case 4n: G(Cd.Atom.nil{}, P.applied(Cd.Atom, R, f, Cd.Atom.nil{}))
    case 5n: @+k: List<&2, Word(8n)> -> G(Cd.Atom.glo{k}, P.applied(Cd.Atom, R, f, Cd.Atom.glo{k}))
    case 6n: G(Cd.Atom.bad{}, P.applied(Cd.Atom, R, f, Cd.Atom.bad{}))
    case _: Unit

def atom.at.f(+idx: Nat, -R: Type, a: Cd.Atom, -f: Cd.Atom -> R, -d: Cd.Atom -> R, -G: Cd.Atom -> R -> Type,
  hd: @+x: Cd.Atom -> G(x, d(x)),
  e: {atom.sees(R, atom.mask_f(idx, R, f, d)) == atom.sees(R, atom.def_f(R, d)) : Cd.Atom -> R -> Type},
  hit: Atom.HitF(idx, R, f, G)) -> G(a, f(a)):
  match a:
    case Cd.Atom.loc{+i}: P.at.f(idx, 0n, R, f(Cd.Atom.loc{i}), d(Cd.Atom.loc{i}), r => G(Cd.Atom.loc{i}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.loc{i}), P.point(Cd.Atom, R, Cd.Atom.loc{i}, atom.sees(R, atom.mask_f(idx, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.loc{i}), {==}), hit, h => h(i))
    case Cd.Atom.lab{+k}: P.at.f(idx, 1n, R, f(Cd.Atom.lab{k}), d(Cd.Atom.lab{k}), r => G(Cd.Atom.lab{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.lab{k}), P.point(Cd.Atom, R, Cd.Atom.lab{k}, atom.sees(R, atom.mask_f(idx, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.lab{k}), {==}), hit, h => h(k))
    case Cd.Atom.rfl{}: P.at.f(idx, 2n, R, f(Cd.Atom.rfl{}), d(Cd.Atom.rfl{}), r => G(Cd.Atom.rfl{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.rfl{}), P.point(Cd.Atom, R, Cd.Atom.rfl{}, atom.sees(R, atom.mask_f(idx, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.rfl{}), {==}), hit, h => h)
    case Cd.Atom.opq{}: P.at.f(idx, 3n, R, f(Cd.Atom.opq{}), d(Cd.Atom.opq{}), r => G(Cd.Atom.opq{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.opq{}), P.point(Cd.Atom, R, Cd.Atom.opq{}, atom.sees(R, atom.mask_f(idx, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.opq{}), {==}), hit, h => h)
    case Cd.Atom.nil{}: P.at.f(idx, 4n, R, f(Cd.Atom.nil{}), d(Cd.Atom.nil{}), r => G(Cd.Atom.nil{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.nil{}), P.point(Cd.Atom, R, Cd.Atom.nil{}, atom.sees(R, atom.mask_f(idx, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.nil{}), {==}), hit, h => h)
    case Cd.Atom.glo{+k}: P.at.f(idx, 5n, R, f(Cd.Atom.glo{k}), d(Cd.Atom.glo{k}), r => G(Cd.Atom.glo{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.glo{k}), P.point(Cd.Atom, R, Cd.Atom.glo{k}, atom.sees(R, atom.mask_f(idx, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.glo{k}), {==}), hit, h => h(k))
    case Cd.Atom.bad{}: P.at.f(idx, 6n, R, f(Cd.Atom.bad{}), d(Cd.Atom.bad{}), r => G(Cd.Atom.bad{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.bad{}), P.point(Cd.Atom, R, Cd.Atom.bad{}, atom.sees(R, atom.mask_f(idx, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.bad{}), {==}), hit, h => h)

def atom.except(+idx: Nat, -R: Type, v: Cd.Atom, -f: Cd.Atom -> R, -g: Cd.Atom -> R,
  e: {atom.sees(R, atom.mask_f(idx, R, f, g)) == atom.sees(R, atom.def_f(R, g)) : Cd.Atom -> R -> Type},
  hit: Atom.HitF(idx, R, f, x => y => {y == g(x) : R})) -> {f(v) == g(v) : R}:
  atom.at.f(idx, R, v, f, g, x => y => {y == g(x) : R}, _ => {==}, e, hit)


def atom.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Cd.Atom -> R, d: Cd.Atom -> R) -> Cd.Atom -> R:
  \{Cd.Atom.loc: +i => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Cd.Atom.loc{i}), d(Cd.Atom.loc{i}));
  \{Cd.Atom.lab: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Cd.Atom.lab{k}), d(Cd.Atom.lab{k}));
  \{Cd.Atom.rfl: P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Cd.Atom.rfl{}), d(Cd.Atom.rfl{}));
  \{Cd.Atom.opq: P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Cd.Atom.opq{}), d(Cd.Atom.opq{}));
  \{Cd.Atom.nil: P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Cd.Atom.nil{}), d(Cd.Atom.nil{}));
  \{Cd.Atom.glo: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Cd.Atom.glo{k}), d(Cd.Atom.glo{k}));
  \{Cd.Atom.bad: P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Cd.Atom.bad{}), d(Cd.Atom.bad{})); \{}}}}}}}}

def atom.at.f2(+i0: Nat, +i1: Nat, -R: Type, a: Cd.Atom, -f: Cd.Atom -> R, -d: Cd.Atom -> R, -G: Cd.Atom -> R -> Type,
  hd: @+x: Cd.Atom -> G(x, d(x)),
  e: {atom.sees(R, atom.mask_f2(i0, i1, R, f, d)) == atom.sees(R, atom.def_f(R, d)) : Cd.Atom -> R -> Type},
  h0: Atom.HitF(i0, R, f, G), h1: Atom.HitF(i1, R, f, G)) -> G(a, f(a)):
  match a:
    case Cd.Atom.loc{+i}: P.at.f2(i0, i1, 0n, R, f(Cd.Atom.loc{i}), d(Cd.Atom.loc{i}), r => G(Cd.Atom.loc{i}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.loc{i}), P.point(Cd.Atom, R, Cd.Atom.loc{i}, atom.sees(R, atom.mask_f2(i0, i1, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.loc{i}), {==}), h0, h1, h => h(i))
    case Cd.Atom.lab{+k}: P.at.f2(i0, i1, 1n, R, f(Cd.Atom.lab{k}), d(Cd.Atom.lab{k}), r => G(Cd.Atom.lab{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.lab{k}), P.point(Cd.Atom, R, Cd.Atom.lab{k}, atom.sees(R, atom.mask_f2(i0, i1, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.lab{k}), {==}), h0, h1, h => h(k))
    case Cd.Atom.rfl{}: P.at.f2(i0, i1, 2n, R, f(Cd.Atom.rfl{}), d(Cd.Atom.rfl{}), r => G(Cd.Atom.rfl{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.rfl{}), P.point(Cd.Atom, R, Cd.Atom.rfl{}, atom.sees(R, atom.mask_f2(i0, i1, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.rfl{}), {==}), h0, h1, h => h)
    case Cd.Atom.opq{}: P.at.f2(i0, i1, 3n, R, f(Cd.Atom.opq{}), d(Cd.Atom.opq{}), r => G(Cd.Atom.opq{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.opq{}), P.point(Cd.Atom, R, Cd.Atom.opq{}, atom.sees(R, atom.mask_f2(i0, i1, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.opq{}), {==}), h0, h1, h => h)
    case Cd.Atom.nil{}: P.at.f2(i0, i1, 4n, R, f(Cd.Atom.nil{}), d(Cd.Atom.nil{}), r => G(Cd.Atom.nil{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.nil{}), P.point(Cd.Atom, R, Cd.Atom.nil{}, atom.sees(R, atom.mask_f2(i0, i1, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.nil{}), {==}), h0, h1, h => h)
    case Cd.Atom.glo{+k}: P.at.f2(i0, i1, 5n, R, f(Cd.Atom.glo{k}), d(Cd.Atom.glo{k}), r => G(Cd.Atom.glo{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.glo{k}), P.point(Cd.Atom, R, Cd.Atom.glo{k}, atom.sees(R, atom.mask_f2(i0, i1, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.glo{k}), {==}), h0, h1, h => h(k))
    case Cd.Atom.bad{}: P.at.f2(i0, i1, 6n, R, f(Cd.Atom.bad{}), d(Cd.Atom.bad{}), r => G(Cd.Atom.bad{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.bad{}), P.point(Cd.Atom, R, Cd.Atom.bad{}, atom.sees(R, atom.mask_f2(i0, i1, R, f, d)), atom.sees(R, atom.def_f(R, d)), e, d(Cd.Atom.bad{}), {==}), h0, h1, h => h)

# Derived predicate, Maybe & list-recursor eliminators on Cd.Val
# --------------------------------------------------------------

def val.con.rec(~C: Data, ~R: Type, ~f: C -> Cd.Val -> R, ~d: C -> Cd.Val -> R, ~G: C -> Cd.Val -> R -> Type,
  ~hd: @+c: C -> @+x: Cd.Val -> G(c, x, d(c, x)),
  ~h_con: @+c: C -> @+a: Cd.Val -> @+b: Cd.Val -> G(c, b, f(c, b)) -> G(c, Cd.Val.con{a, b}, f(c, Cd.Val.con{a, b})),
  ~e: @+c: C -> {val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))) == val.sees(R, val.def_f(R, u => d(c, u))) : Cd.Val -> R -> Type},
  +c: C, v: Cd.Val) -> G(c, v, f(c, v)):
  match v:
    case Cd.Val.con{+a, +b}:
      h_con(c, a, b, val.con.rec(~C, ~R, ~f, ~d, ~G, ~hd, ~h_con, ~e, c, b))
    case Cd.Val.lab{+k}:
      %Equal.sym(R, f(c, Cd.Val.lab{k}), d(c, Cd.Val.lab{k}), P.point(Cd.Val, R, Cd.Val.lab{k}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.lab{k}), {==})) : G(c, Cd.Val.lab{k}, _)
      hd(c, Cd.Val.lab{k})
    case Cd.Val.rfl{}:
      %Equal.sym(R, f(c, Cd.Val.rfl{}), d(c, Cd.Val.rfl{}), P.point(Cd.Val, R, Cd.Val.rfl{}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.rfl{}), {==})) : G(c, Cd.Val.rfl{}, _)
      hd(c, Cd.Val.rfl{})
    case Cd.Val.opq{}:
      %Equal.sym(R, f(c, Cd.Val.opq{}), d(c, Cd.Val.opq{}), P.point(Cd.Val, R, Cd.Val.opq{}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.opq{}), {==})) : G(c, Cd.Val.opq{}, _)
      hd(c, Cd.Val.opq{})
    case Cd.Val.tup{+q, +a, +b}:
      %Equal.sym(R, f(c, Cd.Val.tup{q, a, b}), d(c, Cd.Val.tup{q, a, b}), P.point(Cd.Val, R, Cd.Val.tup{q, a, b}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.tup{q, a, b}), {==})) : G(c, Cd.Val.tup{q, a, b}, _)
      hd(c, Cd.Val.tup{q, a, b})
    case Cd.Val.fun{+d0, +fn, +w}:
      %Equal.sym(R, f(c, Cd.Val.fun{d0, fn, w}), d(c, Cd.Val.fun{d0, fn, w}), P.point(Cd.Val, R, Cd.Val.fun{d0, fn, w}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.fun{d0, fn, w}), {==})) : G(c, Cd.Val.fun{d0, fn, w}, _)
      hd(c, Cd.Val.fun{d0, fn, w})
    case Cd.Val.exp{+fn, +w}:
      %Equal.sym(R, f(c, Cd.Val.exp{fn, w}), d(c, Cd.Val.exp{fn, w}), P.point(Cd.Val, R, Cd.Val.exp{fn, w}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.exp{fn, w}), {==})) : G(c, Cd.Val.exp{fn, w}, _)
      hd(c, Cd.Val.exp{fn, w})
    case Cd.Val.pap{+k, +d0, +w}:
      %Equal.sym(R, f(c, Cd.Val.pap{k, d0, w}), d(c, Cd.Val.pap{k, d0, w}), P.point(Cd.Val, R, Cd.Val.pap{k, d0, w}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.pap{k, d0, w}), {==})) : G(c, Cd.Val.pap{k, d0, w}, _)
      hd(c, Cd.Val.pap{k, d0, w})
    case Cd.Val.nil{}:
      %Equal.sym(R, f(c, Cd.Val.nil{}), d(c, Cd.Val.nil{}), P.point(Cd.Val, R, Cd.Val.nil{}, val.sees(R, val.mask_f(8n, R, u => f(c, u), u => d(c, u))), val.sees(R, val.def_f(R, u => d(c, u))), e(c), d(c, Cd.Val.nil{}), {==})) : G(c, Cd.Val.nil{}, _)
      hd(c, Cd.Val.nil{})

# Single/two/four-hit function & Maybe dispatch on Cd.Code (24 constructors)
# --------------------------------------------------------------------------

def code.def_f(-R: Type, d: Cd.Code -> R) -> Cd.Code -> R:
  \{Cd.Code.ret: x => d(Cd.Code.ret{x}); \{Cd.Code.lit: v => d(Cd.Code.lit{v}); \{Cd.Code.eval: x => d(Cd.Code.eval{x});
  \{Cd.Code.app: b => f => x => d(Cd.Code.app{b, f, x}); \{Cd.Code.apply: t => f => p => d(Cd.Code.apply{t, f, p});
  \{Cd.Code.call: k => as => d(Cd.Code.call{k, as}); \{Cd.Code.jump: k => d(Cd.Code.jump{k});
  \{Cd.Code.push: f => as => c0 => d(Cd.Code.push{f, as, c0}); \{Cd.Code.tup: q => x => y => c0 => d(Cd.Code.tup{q, x, y, c0});
  \{Cd.Code.con: x => y => c0 => d(Cd.Code.con{x, y, c0}); \{Cd.Code.clo: b => f => as => c0 => d(Cd.Code.clo{b, f, as, c0});
  \{Cd.Code.exp: f => as => c0 => d(Cd.Code.exp{f, as, c0}); \{Cd.Code.pap: k => b => x => c0 => d(Cd.Code.pap{k, b, x, c0});
  \{Cd.Code.open: x => c0 => d(Cd.Code.open{x, c0}); \{Cd.Code.split: b => x => c0 => d(Cd.Code.split{b, x, c0});
  \{Cd.Code.unpair: x => c0 => d(Cd.Code.unpair{x, c0}); \{Cd.Code.data: x => c0 => d(Cd.Code.data{x, c0});
  \{Cd.Code.mat: x => k => h0 => m0 => d(Cd.Code.mat{x, k, h0, m0}); \{Cd.Code.case: x => k => n => h0 => m0 => d(Cd.Code.case{x, k, n, h0, m0});
  \{Cd.Code.rfl: x => c0 => d(Cd.Code.rfl{x, c0}); \{Cd.Code.min: x => y => d(Cd.Code.min{x, y});
  \{Cd.Code.cut: as => c0 => d(Cd.Code.cut{as, c0}); \{Cd.Code.more: x => h0 => m0 => d(Cd.Code.more{x, h0, m0});
  \{Cd.Code.stuck: d(Cd.Code.stuck{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.mask_f(+idx: Nat, -R: Type, f: Cd.Code -> R, d: Cd.Code -> R) -> Cd.Code -> R:
  \{Cd.Code.ret: +x => P.mask.f(Nat.is_eq(idx, 0n), R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}));
  \{Cd.Code.lit: +v => P.mask.f(Nat.is_eq(idx, 1n), R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}));
  \{Cd.Code.eval: +x => P.mask.f(Nat.is_eq(idx, 2n), R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}));
  \{Cd.Code.app: +b => +fn => +x => P.mask.f(Nat.is_eq(idx, 3n), R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}));
  \{Cd.Code.apply: +t => +fn => +p => P.mask.f(Nat.is_eq(idx, 4n), R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}));
  \{Cd.Code.call: +k => +as => P.mask.f(Nat.is_eq(idx, 5n), R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}));
  \{Cd.Code.jump: +k => P.mask.f(Nat.is_eq(idx, 6n), R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}));
  \{Cd.Code.push: +fn => +as => +c0 => P.mask.f(Nat.is_eq(idx, 7n), R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}));
  \{Cd.Code.tup: +q => +x => +y => +c0 => P.mask.f(Nat.is_eq(idx, 8n), R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}));
  \{Cd.Code.con: +x => +y => +c0 => P.mask.f(Nat.is_eq(idx, 9n), R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}));
  \{Cd.Code.clo: +b => +fn => +as => +c0 => P.mask.f(Nat.is_eq(idx, 10n), R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}));
  \{Cd.Code.exp: +fn => +as => +c0 => P.mask.f(Nat.is_eq(idx, 11n), R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}));
  \{Cd.Code.pap: +k => +b => +x => +c0 => P.mask.f(Nat.is_eq(idx, 12n), R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}));
  \{Cd.Code.open: +x => +c0 => P.mask.f(Nat.is_eq(idx, 13n), R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}));
  \{Cd.Code.split: +b => +x => +c0 => P.mask.f(Nat.is_eq(idx, 14n), R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}));
  \{Cd.Code.unpair: +x => +c0 => P.mask.f(Nat.is_eq(idx, 15n), R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}));
  \{Cd.Code.data: +x => +c0 => P.mask.f(Nat.is_eq(idx, Nu.n16()), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: +x => +k => +h0 => +m0 => P.mask.f(Nat.is_eq(idx, Nu.n17()), R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: +x => +k => +n => +h0 => +m0 => P.mask.f(Nat.is_eq(idx, Nu.n18()), R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: +x => +c0 => P.mask.f(Nat.is_eq(idx, Nu.n19()), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: +x => +y => P.mask.f(Nat.is_eq(idx, Nu.n20()), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}));
  \{Cd.Code.cut: +as => +c0 => P.mask.f(Nat.is_eq(idx, Nu.n21()), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: +x => +h0 => +m0 => P.mask.f(Nat.is_eq(idx, Nu.n22()), R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.f(Nat.is_eq(idx, Nu.n23()), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def Code.HitF(idx: Nat, -R: Type, f: Cd.Code -> R, G: Cd.Code -> R -> Type) -> Type:
  match idx:
    case 0n: @+x: Cd.Atom -> G(Cd.Code.ret{x}, P.applied(Cd.Code, R, f, Cd.Code.ret{x}))
    case 1n: @+v: Cd.Val -> G(Cd.Code.lit{v}, P.applied(Cd.Code, R, f, Cd.Code.lit{v}))
    case 2n: @+x: Cd.Atom -> G(Cd.Code.eval{x}, P.applied(Cd.Code, R, f, Cd.Code.eval{x}))
    case 3n: @+b: Bool -> @+fn: Cd.Atom -> @+x: Cd.Atom -> G(Cd.Code.app{b, fn, x}, P.applied(Cd.Code, R, f, Cd.Code.app{b, fn, x}))
    case 4n: @+t: Bool -> @+fn: Cd.Atom -> @+p: Cd.Atom -> G(Cd.Code.apply{t, fn, p}, P.applied(Cd.Code, R, f, Cd.Code.apply{t, fn, p}))
    case 5n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Cd.Atom> -> G(Cd.Code.call{k, as}, P.applied(Cd.Code, R, f, Cd.Code.call{k, as}))
    case 6n: @+k: List<&2, Word(8n)> -> G(Cd.Code.jump{k}, P.applied(Cd.Code, R, f, Cd.Code.jump{k}))
    case 7n: @+fn: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.push{fn, as, c0}, P.applied(Cd.Code, R, f, Cd.Code.push{fn, as, c0}))
    case 8n: @+q: Bk.Quan -> @+x: Cd.Atom -> @+y: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.tup{q, x, y, c0}, P.applied(Cd.Code, R, f, Cd.Code.tup{q, x, y, c0}))
    case 9n: @+x: Cd.Atom -> @+y: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.con{x, y, c0}, P.applied(Cd.Code, R, f, Cd.Code.con{x, y, c0}))
    case 10n: @+b: Bool -> @+fn: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.clo{b, fn, as, c0}, P.applied(Cd.Code, R, f, Cd.Code.clo{b, fn, as, c0}))
    case 11n: @+fn: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.exp{fn, as, c0}, P.applied(Cd.Code, R, f, Cd.Code.exp{fn, as, c0}))
    case 12n: @+k: List<&2, Word(8n)> -> @+b: Bool -> @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.pap{k, b, x, c0}, P.applied(Cd.Code, R, f, Cd.Code.pap{k, b, x, c0}))
    case 13n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.open{x, c0}, P.applied(Cd.Code, R, f, Cd.Code.open{x, c0}))
    case 14n: @+b: Bool -> @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.split{b, x, c0}, P.applied(Cd.Code, R, f, Cd.Code.split{b, x, c0}))
    case 15n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.unpair{x, c0}, P.applied(Cd.Code, R, f, Cd.Code.unpair{x, c0}))
    case 16n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.data{x, c0}, P.applied(Cd.Code, R, f, Cd.Code.data{x, c0}))
    case 17n: @+x: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+h0: Cd.Code -> @+m0: Cd.Code -> G(Cd.Code.mat{x, k, h0, m0}, P.applied(Cd.Code, R, f, Cd.Code.mat{x, k, h0, m0}))
    case 18n: @+x: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h0: Cd.Code -> @+m0: Cd.Code -> G(Cd.Code.case{x, k, n, h0, m0}, P.applied(Cd.Code, R, f, Cd.Code.case{x, k, n, h0, m0}))
    case 19n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.rfl{x, c0}, P.applied(Cd.Code, R, f, Cd.Code.rfl{x, c0}))
    case 20n: @+x: Cd.Atom -> @+y: Cd.Atom -> G(Cd.Code.min{x, y}, P.applied(Cd.Code, R, f, Cd.Code.min{x, y}))
    case 21n: @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.cut{as, c0}, P.applied(Cd.Code, R, f, Cd.Code.cut{as, c0}))
    case 22n: @+x: Cd.Atom -> @+h0: Cd.Code -> @+m0: Cd.Code -> G(Cd.Code.more{x, h0, m0}, P.applied(Cd.Code, R, f, Cd.Code.more{x, h0, m0}))
    case 23n: G(Cd.Code.stuck{}, P.applied(Cd.Code, R, f, Cd.Code.stuck{}))
    case _: Unit

def code.at.f(+idx: Nat, -R: Type, c: Cd.Code, -f: Cd.Code -> R, -d: Cd.Code -> R, -G: Cd.Code -> R -> Type,
  hd: @+x: Cd.Code -> G(x, d(x)),
  e: {code.sees(R, code.mask_f(idx, R, f, d)) == code.sees(R, code.def_f(R, d)) : Cd.Code -> R -> Type},
  hit: Code.HitF(idx, R, f, G)) -> G(c, f(c)):
  match c:
    case Cd.Code.ret{+x}: P.at.f(idx, 0n, R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}), r => G(Cd.Code.ret{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.ret{x}), P.point(Cd.Code, R, Cd.Code.ret{x}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.ret{x}), {==}), hit, h => h(x))
    case Cd.Code.lit{+v}: P.at.f(idx, 1n, R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}), r => G(Cd.Code.lit{v}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.lit{v}), P.point(Cd.Code, R, Cd.Code.lit{v}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.lit{v}), {==}), hit, h => h(v))
    case Cd.Code.eval{+x}: P.at.f(idx, 2n, R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}), r => G(Cd.Code.eval{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.eval{x}), P.point(Cd.Code, R, Cd.Code.eval{x}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.eval{x}), {==}), hit, h => h(x))
    case Cd.Code.app{+b, +fn, +x}: P.at.f(idx, 3n, R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}), r => G(Cd.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.app{b, fn, x}), P.point(Cd.Code, R, Cd.Code.app{b, fn, x}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.app{b, fn, x}), {==}), hit, h => h(b, fn, x))
    case Cd.Code.apply{+t, +fn, +p}: P.at.f(idx, 4n, R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}), r => G(Cd.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.apply{t, fn, p}), P.point(Cd.Code, R, Cd.Code.apply{t, fn, p}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.apply{t, fn, p}), {==}), hit, h => h(t, fn, p))
    case Cd.Code.call{+k, +as}: P.at.f(idx, 5n, R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}), r => G(Cd.Code.call{k, as}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.call{k, as}), P.point(Cd.Code, R, Cd.Code.call{k, as}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.call{k, as}), {==}), hit, h => h(k, as))
    case Cd.Code.jump{+k}: P.at.f(idx, 6n, R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}), r => G(Cd.Code.jump{k}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.jump{k}), P.point(Cd.Code, R, Cd.Code.jump{k}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.jump{k}), {==}), hit, h => h(k))
    case Cd.Code.push{+fn, +as, +c0}: P.at.f(idx, 7n, R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}), r => G(Cd.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.push{fn, as, c0}), P.point(Cd.Code, R, Cd.Code.push{fn, as, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.push{fn, as, c0}), {==}), hit, h => h(fn, as, c0))
    case Cd.Code.tup{+q, +x, +y, +c0}: P.at.f(idx, 8n, R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}), r => G(Cd.Code.tup{q, x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.tup{q, x, y, c0}), P.point(Cd.Code, R, Cd.Code.tup{q, x, y, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.tup{q, x, y, c0}), {==}), hit, h => h(q, x, y, c0))
    case Cd.Code.con{+x, +y, +c0}: P.at.f(idx, 9n, R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}), r => G(Cd.Code.con{x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.con{x, y, c0}), P.point(Cd.Code, R, Cd.Code.con{x, y, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.con{x, y, c0}), {==}), hit, h => h(x, y, c0))
    case Cd.Code.clo{+b, +fn, +as, +c0}: P.at.f(idx, 10n, R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}), r => G(Cd.Code.clo{b, fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.clo{b, fn, as, c0}), P.point(Cd.Code, R, Cd.Code.clo{b, fn, as, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.clo{b, fn, as, c0}), {==}), hit, h => h(b, fn, as, c0))
    case Cd.Code.exp{+fn, +as, +c0}: P.at.f(idx, 11n, R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}), r => G(Cd.Code.exp{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.exp{fn, as, c0}), P.point(Cd.Code, R, Cd.Code.exp{fn, as, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.exp{fn, as, c0}), {==}), hit, h => h(fn, as, c0))
    case Cd.Code.pap{+k, +b, +x, +c0}: P.at.f(idx, 12n, R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}), r => G(Cd.Code.pap{k, b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.pap{k, b, x, c0}), P.point(Cd.Code, R, Cd.Code.pap{k, b, x, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.pap{k, b, x, c0}), {==}), hit, h => h(k, b, x, c0))
    case Cd.Code.open{+x, +c0}: P.at.f(idx, 13n, R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}), r => G(Cd.Code.open{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.open{x, c0}), P.point(Cd.Code, R, Cd.Code.open{x, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.open{x, c0}), {==}), hit, h => h(x, c0))
    case Cd.Code.split{+b, +x, +c0}: P.at.f(idx, 14n, R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}), r => G(Cd.Code.split{b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.split{b, x, c0}), P.point(Cd.Code, R, Cd.Code.split{b, x, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.split{b, x, c0}), {==}), hit, h => h(b, x, c0))
    case Cd.Code.unpair{+x, +c0}: P.at.f(idx, 15n, R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}), r => G(Cd.Code.unpair{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.unpair{x, c0}), P.point(Cd.Code, R, Cd.Code.unpair{x, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.unpair{x, c0}), {==}), hit, h => h(x, c0))
    case Cd.Code.data{+x, +c0}: P.at.f(idx, Nu.n16(), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}), r => G(Cd.Code.data{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.data{x, c0}), P.point(Cd.Code, R, Cd.Code.data{x, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.data{x, c0}), {==}), hit, h => h(x, c0))
    case Cd.Code.mat{+x, +k, +h0, +m0}: P.at.f(idx, Nu.n17(), R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}), r => G(Cd.Code.mat{x, k, h0, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.mat{x, k, h0, m0}), P.point(Cd.Code, R, Cd.Code.mat{x, k, h0, m0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.mat{x, k, h0, m0}), {==}), hit, h => h(x, k, h0, m0))
    case Cd.Code.case{+x, +k, +n, +h0, +m0}: P.at.f(idx, Nu.n18(), R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}), r => G(Cd.Code.case{x, k, n, h0, m0}, r), n0 => Code.HitF(n0, R, f, G), hd(Cd.Code.case{x, k, n, h0, m0}), P.point(Cd.Code, R, Cd.Code.case{x, k, n, h0, m0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.case{x, k, n, h0, m0}), {==}), hit, h => h(x, k, n, h0, m0))
    case Cd.Code.rfl{+x, +c0}: P.at.f(idx, Nu.n19(), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}), r => G(Cd.Code.rfl{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.rfl{x, c0}), P.point(Cd.Code, R, Cd.Code.rfl{x, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.rfl{x, c0}), {==}), hit, h => h(x, c0))
    case Cd.Code.min{+x, +y}: P.at.f(idx, Nu.n20(), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}), r => G(Cd.Code.min{x, y}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.min{x, y}), P.point(Cd.Code, R, Cd.Code.min{x, y}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.min{x, y}), {==}), hit, h => h(x, y))
    case Cd.Code.cut{+as, +c0}: P.at.f(idx, Nu.n21(), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}), r => G(Cd.Code.cut{as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.cut{as, c0}), P.point(Cd.Code, R, Cd.Code.cut{as, c0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.cut{as, c0}), {==}), hit, h => h(as, c0))
    case Cd.Code.more{+x, +h0, +m0}: P.at.f(idx, Nu.n22(), R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}), r => G(Cd.Code.more{x, h0, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.more{x, h0, m0}), P.point(Cd.Code, R, Cd.Code.more{x, h0, m0}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.more{x, h0, m0}), {==}), hit, h => h(x, h0, m0))
    case Cd.Code.stuck{}: P.at.f(idx, Nu.n23(), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{}), r => G(Cd.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.stuck{}), P.point(Cd.Code, R, Cd.Code.stuck{}, code.sees(R, code.mask_f(idx, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.stuck{}), {==}), hit, h => h)

def code.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Cd.Code -> R, d: Cd.Code -> R) -> Cd.Code -> R:
  \{Cd.Code.ret: +x => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}));
  \{Cd.Code.lit: +v => P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}));
  \{Cd.Code.eval: +x => P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}));
  \{Cd.Code.app: +b => +fn => +x => P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}));
  \{Cd.Code.apply: +t => +fn => +p => P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}));
  \{Cd.Code.call: +k => +as => P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}));
  \{Cd.Code.jump: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}));
  \{Cd.Code.push: +fn => +as => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}));
  \{Cd.Code.tup: +q => +x => +y => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}));
  \{Cd.Code.con: +x => +y => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 9n), Nat.is_eq(i1, 9n)), R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}));
  \{Cd.Code.clo: +b => +fn => +as => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 10n), Nat.is_eq(i1, 10n)), R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}));
  \{Cd.Code.exp: +fn => +as => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 11n), Nat.is_eq(i1, 11n)), R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}));
  \{Cd.Code.pap: +k => +b => +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 12n), Nat.is_eq(i1, 12n)), R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}));
  \{Cd.Code.open: +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 13n), Nat.is_eq(i1, 13n)), R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}));
  \{Cd.Code.split: +b => +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 14n), Nat.is_eq(i1, 14n)), R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}));
  \{Cd.Code.unpair: +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 15n), Nat.is_eq(i1, 15n)), R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}));
  \{Cd.Code.data: +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n16()), Nat.is_eq(i1, Nu.n16())), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: +x => +k => +h0 => +m0 => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n17()), Nat.is_eq(i1, Nu.n17())), R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: +x => +k => +n => +h0 => +m0 => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n18()), Nat.is_eq(i1, Nu.n18())), R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n19()), Nat.is_eq(i1, Nu.n19())), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: +x => +y => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n20()), Nat.is_eq(i1, Nu.n20())), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}));
  \{Cd.Code.cut: +as => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n21()), Nat.is_eq(i1, Nu.n21())), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: +x => +h0 => +m0 => P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n22()), Nat.is_eq(i1, Nu.n22())), R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.f(Bool.or(Nat.is_eq(i0, Nu.n23()), Nat.is_eq(i1, Nu.n23())), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.at.f2(+i0: Nat, +i1: Nat, -R: Type, c: Cd.Code, -f: Cd.Code -> R, -d: Cd.Code -> R, -G: Cd.Code -> R -> Type,
  hd: @+x: Cd.Code -> G(x, d(x)),
  e: {code.sees(R, code.mask_f2(i0, i1, R, f, d)) == code.sees(R, code.def_f(R, d)) : Cd.Code -> R -> Type},
  h0: Code.HitF(i0, R, f, G), h1: Code.HitF(i1, R, f, G)) -> G(c, f(c)):
  match c:
    case Cd.Code.ret{+x}: P.at.f2(i0, i1, 0n, R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}), r => G(Cd.Code.ret{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.ret{x}), P.point(Cd.Code, R, Cd.Code.ret{x}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.ret{x}), {==}), h0, h1, h => h(x))
    case Cd.Code.lit{+v}: P.at.f2(i0, i1, 1n, R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}), r => G(Cd.Code.lit{v}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.lit{v}), P.point(Cd.Code, R, Cd.Code.lit{v}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.lit{v}), {==}), h0, h1, h => h(v))
    case Cd.Code.eval{+x}: P.at.f2(i0, i1, 2n, R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}), r => G(Cd.Code.eval{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.eval{x}), P.point(Cd.Code, R, Cd.Code.eval{x}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.eval{x}), {==}), h0, h1, h => h(x))
    case Cd.Code.app{+b, +fn, +x}: P.at.f2(i0, i1, 3n, R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}), r => G(Cd.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.app{b, fn, x}), P.point(Cd.Code, R, Cd.Code.app{b, fn, x}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.app{b, fn, x}), {==}), h0, h1, h => h(b, fn, x))
    case Cd.Code.apply{+t, +fn, +p}: P.at.f2(i0, i1, 4n, R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}), r => G(Cd.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.apply{t, fn, p}), P.point(Cd.Code, R, Cd.Code.apply{t, fn, p}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.apply{t, fn, p}), {==}), h0, h1, h => h(t, fn, p))
    case Cd.Code.call{+k, +as}: P.at.f2(i0, i1, 5n, R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}), r => G(Cd.Code.call{k, as}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.call{k, as}), P.point(Cd.Code, R, Cd.Code.call{k, as}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.call{k, as}), {==}), h0, h1, h => h(k, as))
    case Cd.Code.jump{+k}: P.at.f2(i0, i1, 6n, R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}), r => G(Cd.Code.jump{k}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.jump{k}), P.point(Cd.Code, R, Cd.Code.jump{k}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.jump{k}), {==}), h0, h1, h => h(k))
    case Cd.Code.push{+fn, +as, +c0}: P.at.f2(i0, i1, 7n, R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}), r => G(Cd.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.push{fn, as, c0}), P.point(Cd.Code, R, Cd.Code.push{fn, as, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.push{fn, as, c0}), {==}), h0, h1, h => h(fn, as, c0))
    case Cd.Code.tup{+q, +x, +y, +c0}: P.at.f2(i0, i1, 8n, R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}), r => G(Cd.Code.tup{q, x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.tup{q, x, y, c0}), P.point(Cd.Code, R, Cd.Code.tup{q, x, y, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.tup{q, x, y, c0}), {==}), h0, h1, h => h(q, x, y, c0))
    case Cd.Code.con{+x, +y, +c0}: P.at.f2(i0, i1, 9n, R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}), r => G(Cd.Code.con{x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.con{x, y, c0}), P.point(Cd.Code, R, Cd.Code.con{x, y, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.con{x, y, c0}), {==}), h0, h1, h => h(x, y, c0))
    case Cd.Code.clo{+b, +fn, +as, +c0}: P.at.f2(i0, i1, 10n, R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}), r => G(Cd.Code.clo{b, fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.clo{b, fn, as, c0}), P.point(Cd.Code, R, Cd.Code.clo{b, fn, as, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.clo{b, fn, as, c0}), {==}), h0, h1, h => h(b, fn, as, c0))
    case Cd.Code.exp{+fn, +as, +c0}: P.at.f2(i0, i1, 11n, R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}), r => G(Cd.Code.exp{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.exp{fn, as, c0}), P.point(Cd.Code, R, Cd.Code.exp{fn, as, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.exp{fn, as, c0}), {==}), h0, h1, h => h(fn, as, c0))
    case Cd.Code.pap{+k, +b, +x, +c0}: P.at.f2(i0, i1, 12n, R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}), r => G(Cd.Code.pap{k, b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.pap{k, b, x, c0}), P.point(Cd.Code, R, Cd.Code.pap{k, b, x, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.pap{k, b, x, c0}), {==}), h0, h1, h => h(k, b, x, c0))
    case Cd.Code.open{+x, +c0}: P.at.f2(i0, i1, 13n, R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}), r => G(Cd.Code.open{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.open{x, c0}), P.point(Cd.Code, R, Cd.Code.open{x, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.open{x, c0}), {==}), h0, h1, h => h(x, c0))
    case Cd.Code.split{+b, +x, +c0}: P.at.f2(i0, i1, 14n, R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}), r => G(Cd.Code.split{b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.split{b, x, c0}), P.point(Cd.Code, R, Cd.Code.split{b, x, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.split{b, x, c0}), {==}), h0, h1, h => h(b, x, c0))
    case Cd.Code.unpair{+x, +c0}: P.at.f2(i0, i1, 15n, R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}), r => G(Cd.Code.unpair{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.unpair{x, c0}), P.point(Cd.Code, R, Cd.Code.unpair{x, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.unpair{x, c0}), {==}), h0, h1, h => h(x, c0))
    case Cd.Code.data{+x, +c0}: P.at.f2(i0, i1, Nu.n16(), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}), r => G(Cd.Code.data{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.data{x, c0}), P.point(Cd.Code, R, Cd.Code.data{x, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.data{x, c0}), {==}), h0, h1, h => h(x, c0))
    case Cd.Code.mat{+x, +k, +h00, +m0}: P.at.f2(i0, i1, Nu.n17(), R, f(Cd.Code.mat{x, k, h00, m0}), d(Cd.Code.mat{x, k, h00, m0}), r => G(Cd.Code.mat{x, k, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.mat{x, k, h00, m0}), P.point(Cd.Code, R, Cd.Code.mat{x, k, h00, m0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.mat{x, k, h00, m0}), {==}), h0, h1, h => h(x, k, h00, m0))
    case Cd.Code.case{+x, +k, +n, +h00, +m0}: P.at.f2(i0, i1, Nu.n18(), R, f(Cd.Code.case{x, k, n, h00, m0}), d(Cd.Code.case{x, k, n, h00, m0}), r => G(Cd.Code.case{x, k, n, h00, m0}, r), n0 => Code.HitF(n0, R, f, G), hd(Cd.Code.case{x, k, n, h00, m0}), P.point(Cd.Code, R, Cd.Code.case{x, k, n, h00, m0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.case{x, k, n, h00, m0}), {==}), h0, h1, h => h(x, k, n, h00, m0))
    case Cd.Code.rfl{+x, +c0}: P.at.f2(i0, i1, Nu.n19(), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}), r => G(Cd.Code.rfl{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.rfl{x, c0}), P.point(Cd.Code, R, Cd.Code.rfl{x, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.rfl{x, c0}), {==}), h0, h1, h => h(x, c0))
    case Cd.Code.min{+x, +y}: P.at.f2(i0, i1, Nu.n20(), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}), r => G(Cd.Code.min{x, y}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.min{x, y}), P.point(Cd.Code, R, Cd.Code.min{x, y}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.min{x, y}), {==}), h0, h1, h => h(x, y))
    case Cd.Code.cut{+as, +c0}: P.at.f2(i0, i1, Nu.n21(), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}), r => G(Cd.Code.cut{as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.cut{as, c0}), P.point(Cd.Code, R, Cd.Code.cut{as, c0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.cut{as, c0}), {==}), h0, h1, h => h(as, c0))
    case Cd.Code.more{+x, +h00, +m0}: P.at.f2(i0, i1, Nu.n22(), R, f(Cd.Code.more{x, h00, m0}), d(Cd.Code.more{x, h00, m0}), r => G(Cd.Code.more{x, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.more{x, h00, m0}), P.point(Cd.Code, R, Cd.Code.more{x, h00, m0}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.more{x, h00, m0}), {==}), h0, h1, h => h(x, h00, m0))
    case Cd.Code.stuck{}: P.at.f2(i0, i1, Nu.n23(), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{}), r => G(Cd.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.stuck{}), P.point(Cd.Code, R, Cd.Code.stuck{}, code.sees(R, code.mask_f2(i0, i1, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.stuck{}), {==}), h0, h1, h => h)

def code.at2(+i0: Nat, +i1: Nat, c: Cd.Code, -pr: Cd.Code -> Bool, -G: Cd.Code -> Type,
  +h: {pr(c) == True{} : Bool},
  e: {code.sees(Bool, code.mask_f2(i0, i1, Bool, pr, _ => False{})) == code.sees(Bool, code.def_f(Bool, _ => False{})) : Cd.Code -> Bool -> Type},
  h0: Code.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Code.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(c):
  code.at.f2(i0, i1, Bool, c, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def hit4(+i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, +k: Nat) -> Bool:
  Bool.or(Bool.or(Nat.is_eq(i0, k), Nat.is_eq(i1, k)), Bool.or(Nat.is_eq(i2, k), Nat.is_eq(i3, k)))

def at_f4_go(b0: Bool, b1: Bool, b2: Bool, b3: Bool, +i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, +k: Nat,
  -R: Type, -fx: R, -dx: R, -G: R -> Type, -H: Nat -> Type,
  e0: {Nat.is_eq(i0, k) == b0 : Bool}, e1: {Nat.is_eq(i1, k) == b1 : Bool},
  e2: {Nat.is_eq(i2, k) == b2 : Bool}, e3: {Nat.is_eq(i3, k) == b3 : Bool},
  hd: G(dx), e: {P.mask.f(Bool.or(Bool.or(b0, b1), Bool.or(b2, b3)), R, fx, dx) == dx : R},
  h0: H(i0), h1: H(i1), h2: H(i2), h3: H(i3), app: H(k) -> G(fx)) -> G(fx):
  match b0:
    case True{}: app((%K.eq.nat(i0, k, e0) : H(_); h0))
    case False{}:
      match b1:
        case True{}: app((%K.eq.nat(i1, k, e1) : H(_); h1))
        case False{}:
          match b2:
            case True{}: app((%K.eq.nat(i2, k, e2) : H(_); h2))
            case False{}:
              match b3:
                case True{}: app((%K.eq.nat(i3, k, e3) : H(_); h3))
                case False{}:
                  %Equal.sym(R, fx, dx, e) : G(_)
                  hd

def at_f4(+i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, +k: Nat, -R: Type, -fx: R, -dx: R, -G: R -> Type, -H: Nat -> Type,
  hd: G(dx), e: {P.mask.f(hit4(i0, i1, i2, i3, k), R, fx, dx) == dx : R},
  h0: H(i0), h1: H(i1), h2: H(i2), h3: H(i3), app: H(k) -> G(fx)) -> G(fx):
  at_f4_go(Nat.is_eq(i0, k), Nat.is_eq(i1, k), Nat.is_eq(i2, k), Nat.is_eq(i3, k), i0, i1, i2, i3, k, R, fx, dx, G, H, {==}, {==}, {==}, {==}, hd, e, h0, h1, h2, h3, app)

def code.mask_f4(+i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, -R: Type, f: Cd.Code -> R, d: Cd.Code -> R) -> Cd.Code -> R:
  \{Cd.Code.ret: +x => P.mask.f(hit4(i0, i1, i2, i3, 0n), R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}));
  \{Cd.Code.lit: +v => P.mask.f(hit4(i0, i1, i2, i3, 1n), R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}));
  \{Cd.Code.eval: +x => P.mask.f(hit4(i0, i1, i2, i3, 2n), R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}));
  \{Cd.Code.app: +b => +fn => +x => P.mask.f(hit4(i0, i1, i2, i3, 3n), R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}));
  \{Cd.Code.apply: +t => +fn => +p => P.mask.f(hit4(i0, i1, i2, i3, 4n), R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}));
  \{Cd.Code.call: +k => +as => P.mask.f(hit4(i0, i1, i2, i3, 5n), R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}));
  \{Cd.Code.jump: +k => P.mask.f(hit4(i0, i1, i2, i3, 6n), R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}));
  \{Cd.Code.push: +fn => +as => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 7n), R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}));
  \{Cd.Code.tup: +q => +x => +y => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 8n), R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}));
  \{Cd.Code.con: +x => +y => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 9n), R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}));
  \{Cd.Code.clo: +b => +fn => +as => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 10n), R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}));
  \{Cd.Code.exp: +fn => +as => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 11n), R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}));
  \{Cd.Code.pap: +k => +b => +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 12n), R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}));
  \{Cd.Code.open: +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 13n), R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}));
  \{Cd.Code.split: +b => +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 14n), R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}));
  \{Cd.Code.unpair: +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 15n), R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}));
  \{Cd.Code.data: +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, Nu.n16()), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: +x => +k => +h0 => +m0 => P.mask.f(hit4(i0, i1, i2, i3, Nu.n17()), R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: +x => +k => +n => +h0 => +m0 => P.mask.f(hit4(i0, i1, i2, i3, Nu.n18()), R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, Nu.n19()), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: +x => +y => P.mask.f(hit4(i0, i1, i2, i3, Nu.n20()), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}));
  \{Cd.Code.cut: +as => +c0 => P.mask.f(hit4(i0, i1, i2, i3, Nu.n21()), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: +x => +h0 => +m0 => P.mask.f(hit4(i0, i1, i2, i3, Nu.n22()), R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.f(hit4(i0, i1, i2, i3, Nu.n23()), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.at.f4(+i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, -R: Type, c: Cd.Code, -f: Cd.Code -> R, -d: Cd.Code -> R, -G: Cd.Code -> R -> Type,
  hd: @+x: Cd.Code -> G(x, d(x)),
  e: {code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)) == code.sees(R, code.def_f(R, d)) : Cd.Code -> R -> Type},
  h0: Code.HitF(i0, R, f, G), h1: Code.HitF(i1, R, f, G),
  h2: Code.HitF(i2, R, f, G), h3: Code.HitF(i3, R, f, G)) -> G(c, f(c)):
  match c:
    case Cd.Code.ret{+x}: at_f4(i0, i1, i2, i3, 0n, R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}), r => G(Cd.Code.ret{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.ret{x}), P.point(Cd.Code, R, Cd.Code.ret{x}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.ret{x}), {==}), h0, h1, h2, h3, h => h(x))
    case Cd.Code.lit{+v}: at_f4(i0, i1, i2, i3, 1n, R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}), r => G(Cd.Code.lit{v}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.lit{v}), P.point(Cd.Code, R, Cd.Code.lit{v}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.lit{v}), {==}), h0, h1, h2, h3, h => h(v))
    case Cd.Code.eval{+x}: at_f4(i0, i1, i2, i3, 2n, R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}), r => G(Cd.Code.eval{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.eval{x}), P.point(Cd.Code, R, Cd.Code.eval{x}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.eval{x}), {==}), h0, h1, h2, h3, h => h(x))
    case Cd.Code.app{+b, +fn, +x}: at_f4(i0, i1, i2, i3, 3n, R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}), r => G(Cd.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.app{b, fn, x}), P.point(Cd.Code, R, Cd.Code.app{b, fn, x}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.app{b, fn, x}), {==}), h0, h1, h2, h3, h => h(b, fn, x))
    case Cd.Code.apply{+t, +fn, +p}: at_f4(i0, i1, i2, i3, 4n, R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}), r => G(Cd.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.apply{t, fn, p}), P.point(Cd.Code, R, Cd.Code.apply{t, fn, p}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.apply{t, fn, p}), {==}), h0, h1, h2, h3, h => h(t, fn, p))
    case Cd.Code.call{+k, +as}: at_f4(i0, i1, i2, i3, 5n, R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}), r => G(Cd.Code.call{k, as}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.call{k, as}), P.point(Cd.Code, R, Cd.Code.call{k, as}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.call{k, as}), {==}), h0, h1, h2, h3, h => h(k, as))
    case Cd.Code.jump{+k}: at_f4(i0, i1, i2, i3, 6n, R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}), r => G(Cd.Code.jump{k}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.jump{k}), P.point(Cd.Code, R, Cd.Code.jump{k}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.jump{k}), {==}), h0, h1, h2, h3, h => h(k))
    case Cd.Code.push{+fn, +as, +c0}: at_f4(i0, i1, i2, i3, 7n, R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}), r => G(Cd.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.push{fn, as, c0}), P.point(Cd.Code, R, Cd.Code.push{fn, as, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.push{fn, as, c0}), {==}), h0, h1, h2, h3, h => h(fn, as, c0))
    case Cd.Code.tup{+q, +x, +y, +c0}: at_f4(i0, i1, i2, i3, 8n, R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}), r => G(Cd.Code.tup{q, x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.tup{q, x, y, c0}), P.point(Cd.Code, R, Cd.Code.tup{q, x, y, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.tup{q, x, y, c0}), {==}), h0, h1, h2, h3, h => h(q, x, y, c0))
    case Cd.Code.con{+x, +y, +c0}: at_f4(i0, i1, i2, i3, 9n, R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}), r => G(Cd.Code.con{x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.con{x, y, c0}), P.point(Cd.Code, R, Cd.Code.con{x, y, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.con{x, y, c0}), {==}), h0, h1, h2, h3, h => h(x, y, c0))
    case Cd.Code.clo{+b, +fn, +as, +c0}: at_f4(i0, i1, i2, i3, 10n, R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}), r => G(Cd.Code.clo{b, fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.clo{b, fn, as, c0}), P.point(Cd.Code, R, Cd.Code.clo{b, fn, as, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.clo{b, fn, as, c0}), {==}), h0, h1, h2, h3, h => h(b, fn, as, c0))
    case Cd.Code.exp{+fn, +as, +c0}: at_f4(i0, i1, i2, i3, 11n, R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}), r => G(Cd.Code.exp{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.exp{fn, as, c0}), P.point(Cd.Code, R, Cd.Code.exp{fn, as, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.exp{fn, as, c0}), {==}), h0, h1, h2, h3, h => h(fn, as, c0))
    case Cd.Code.pap{+k, +b, +x, +c0}: at_f4(i0, i1, i2, i3, 12n, R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}), r => G(Cd.Code.pap{k, b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.pap{k, b, x, c0}), P.point(Cd.Code, R, Cd.Code.pap{k, b, x, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.pap{k, b, x, c0}), {==}), h0, h1, h2, h3, h => h(k, b, x, c0))
    case Cd.Code.open{+x, +c0}: at_f4(i0, i1, i2, i3, 13n, R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}), r => G(Cd.Code.open{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.open{x, c0}), P.point(Cd.Code, R, Cd.Code.open{x, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.open{x, c0}), {==}), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.split{+b, +x, +c0}: at_f4(i0, i1, i2, i3, 14n, R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}), r => G(Cd.Code.split{b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.split{b, x, c0}), P.point(Cd.Code, R, Cd.Code.split{b, x, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.split{b, x, c0}), {==}), h0, h1, h2, h3, h => h(b, x, c0))
    case Cd.Code.unpair{+x, +c0}: at_f4(i0, i1, i2, i3, 15n, R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}), r => G(Cd.Code.unpair{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.unpair{x, c0}), P.point(Cd.Code, R, Cd.Code.unpair{x, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.unpair{x, c0}), {==}), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.data{+x, +c0}: at_f4(i0, i1, i2, i3, Nu.n16(), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}), r => G(Cd.Code.data{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.data{x, c0}), P.point(Cd.Code, R, Cd.Code.data{x, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.data{x, c0}), {==}), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.mat{+x, +k, +h00, +m0}: at_f4(i0, i1, i2, i3, Nu.n17(), R, f(Cd.Code.mat{x, k, h00, m0}), d(Cd.Code.mat{x, k, h00, m0}), r => G(Cd.Code.mat{x, k, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.mat{x, k, h00, m0}), P.point(Cd.Code, R, Cd.Code.mat{x, k, h00, m0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.mat{x, k, h00, m0}), {==}), h0, h1, h2, h3, h => h(x, k, h00, m0))
    case Cd.Code.case{+x, +k, +n, +h00, +m0}: at_f4(i0, i1, i2, i3, Nu.n18(), R, f(Cd.Code.case{x, k, n, h00, m0}), d(Cd.Code.case{x, k, n, h00, m0}), r => G(Cd.Code.case{x, k, n, h00, m0}, r), n0 => Code.HitF(n0, R, f, G), hd(Cd.Code.case{x, k, n, h00, m0}), P.point(Cd.Code, R, Cd.Code.case{x, k, n, h00, m0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.case{x, k, n, h00, m0}), {==}), h0, h1, h2, h3, h => h(x, k, n, h00, m0))
    case Cd.Code.rfl{+x, +c0}: at_f4(i0, i1, i2, i3, Nu.n19(), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}), r => G(Cd.Code.rfl{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.rfl{x, c0}), P.point(Cd.Code, R, Cd.Code.rfl{x, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.rfl{x, c0}), {==}), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.min{+x, +y}: at_f4(i0, i1, i2, i3, Nu.n20(), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}), r => G(Cd.Code.min{x, y}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.min{x, y}), P.point(Cd.Code, R, Cd.Code.min{x, y}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.min{x, y}), {==}), h0, h1, h2, h3, h => h(x, y))
    case Cd.Code.cut{+as, +c0}: at_f4(i0, i1, i2, i3, Nu.n21(), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}), r => G(Cd.Code.cut{as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.cut{as, c0}), P.point(Cd.Code, R, Cd.Code.cut{as, c0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.cut{as, c0}), {==}), h0, h1, h2, h3, h => h(as, c0))
    case Cd.Code.more{+x, +h00, +m0}: at_f4(i0, i1, i2, i3, Nu.n22(), R, f(Cd.Code.more{x, h00, m0}), d(Cd.Code.more{x, h00, m0}), r => G(Cd.Code.more{x, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.more{x, h00, m0}), P.point(Cd.Code, R, Cd.Code.more{x, h00, m0}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.more{x, h00, m0}), {==}), h0, h1, h2, h3, h => h(x, h00, m0))
    case Cd.Code.stuck{}: at_f4(i0, i1, i2, i3, Nu.n23(), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{}), r => G(Cd.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.stuck{}), P.point(Cd.Code, R, Cd.Code.stuck{}, code.sees(R, code.mask_f4(i0, i1, i2, i3, R, f, d)), code.sees(R, code.def_f(R, d)), e, d(Cd.Code.stuck{}), {==}), h0, h1, h2, h3, h => h)

# Structural induction on the four child shapes of Cd.Code (24 ctors)
# -------------------------------------------------------------------------
# Group 0 (9 leaves): ret, lit, eval, app, apply, call, jump, min, stuck
# Group 1 (9 seq 1-code): tup, con, pap, open, split, unpair, data, rfl, cut
# Group 2 (3 branch 2-code): mat, case, more
# Group 3 (3 block 2-code): push, clo, exp

type Code.K0 is Data:
  CK0.ret{a: Cd.Atom}
  CK0.lit{v: Cd.Val}
  CK0.eval{a: Cd.Atom}
  CK0.app{d: Bool, f: Cd.Atom, x: Cd.Atom}
  CK0.apply{t: Bool, f: Cd.Atom, p: Cd.Atom}
  CK0.call{k: List<&2, Word(8n)>, as: List<&2, Cd.Atom>}
  CK0.jump{k: List<&2, Word(8n)>}
  CK0.min{a: Cd.Atom, b: Cd.Atom}
  CK0.stuck{}

def Code.K0.code(k: Code.K0) -> Cd.Code:
  match k:
    case CK0.ret{a}: Cd.Code.ret{a}
    case CK0.lit{v}: Cd.Code.lit{v}
    case CK0.eval{a}: Cd.Code.eval{a}
    case CK0.app{d, f, x}: Cd.Code.app{d, f, x}
    case CK0.apply{t, f, p}: Cd.Code.apply{t, f, p}
    case CK0.call{k0, as}: Cd.Code.call{k0, as}
    case CK0.jump{k0}: Cd.Code.jump{k0}
    case CK0.min{a, b}: Cd.Code.min{a, b}
    case CK0.stuck{}: Cd.Code.stuck{}

type Code.K1 is Data:
  CK1.tup{q: Bk.Quan, a: Cd.Atom, b: Cd.Atom}
  CK1.con{a: Cd.Atom, b: Cd.Atom}
  CK1.pap{k: List<&2, Word(8n)>, d: Bool, a: Cd.Atom}
  CK1.open{a: Cd.Atom}
  CK1.split{d: Bool, a: Cd.Atom}
  CK1.unpair{a: Cd.Atom}
  CK1.data{a: Cd.Atom}
  CK1.rfl{a: Cd.Atom}
  CK1.cut{as: List<&2, Cd.Atom>}

def Code.K1.code(k: Code.K1, c: Cd.Code) -> Cd.Code:
  match k:
    case CK1.tup{q, a, b}: Cd.Code.tup{q, a, b, c}
    case CK1.con{a, b}: Cd.Code.con{a, b, c}
    case CK1.pap{k0, d, a}: Cd.Code.pap{k0, d, a, c}
    case CK1.open{a}: Cd.Code.open{a, c}
    case CK1.split{d, a}: Cd.Code.split{d, a, c}
    case CK1.unpair{a}: Cd.Code.unpair{a, c}
    case CK1.data{a}: Cd.Code.data{a, c}
    case CK1.rfl{a}: Cd.Code.rfl{a, c}
    case CK1.cut{as}: Cd.Code.cut{as, c}

type Code.K2 is Data:
  CK2.mat{a: Cd.Atom, k: List<&2, Word(8n)>}
  CK2.case{a: Cd.Atom, k: List<&2, Word(8n)>, n: Nat}
  CK2.more{a: Cd.Atom}

def Code.K2.code(k: Code.K2, h: Cd.Code, m: Cd.Code) -> Cd.Code:
  match k:
    case CK2.mat{a, k0}: Cd.Code.mat{a, k0, h, m}
    case CK2.case{a, k0, n}: Cd.Code.case{a, k0, n, h, m}
    case CK2.more{a}: Cd.Code.more{a, h, m}

type Code.Blk is Data:
  CBlk.push{as: List<&2, Cd.Atom>}
  CBlk.clo{d: Bool, as: List<&2, Cd.Atom>}
  CBlk.exp{as: List<&2, Cd.Atom>}

def Code.Blk.code(k: Code.Blk, f: Cd.Code, c: Cd.Code) -> Cd.Code:
  match k:
    case CBlk.push{as}: Cd.Code.push{f, as, c}
    case CBlk.clo{d, as}: Cd.Code.clo{d, f, as, c}
    case CBlk.exp{as}: Cd.Code.exp{f, as, c}

def code.shape_ind(~C: Data, ~G: C -> Cd.Code -> Type,
  ~h0: @+c: C -> @+k: Code.K0 -> G(c, Code.K0.code(k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @+d: Cd.Code -> G(c, d) -> G(c, Code.K1.code(k, d)),
  ~h2: @+c: C -> @+k: Code.K2 -> @+h: Cd.Code -> @+m: Cd.Code -> G(c, h) -> G(c, m) -> G(c, Code.K2.code(k, h, m)),
  ~hblk: @+c: C -> @+k: Code.Blk -> @+fn: Cd.Code -> @+d: Cd.Code -> G(c, fn) -> G(c, d) -> G(c, Code.Blk.code(k, fn, d)),
  cd: Cd.Code, +c: C) -> G(c, cd):
  match cd:
    case Cd.Code.ret{+x}: h0(c, CK0.ret{x})
    case Cd.Code.lit{+v}: h0(c, CK0.lit{v})
    case Cd.Code.eval{+x}: h0(c, CK0.eval{x})
    case Cd.Code.app{+b, +fn, +x}: h0(c, CK0.app{b, fn, x})
    case Cd.Code.apply{+t, +fn, +p}: h0(c, CK0.apply{t, fn, p})
    case Cd.Code.call{+k, +as}: h0(c, CK0.call{k, as})
    case Cd.Code.jump{+k}: h0(c, CK0.jump{k})
    case Cd.Code.min{+x, +y}: h0(c, CK0.min{x, y})
    case Cd.Code.stuck{}: h0(c, CK0.stuck{})
    case Cd.Code.tup{+q, +x, +y, +d}: h1(c, CK1.tup{q, x, y}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.con{+x, +y, +d}: h1(c, CK1.con{x, y}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.pap{+k, +b, +x, +d}: h1(c, CK1.pap{k, b, x}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.open{+x, +d}: h1(c, CK1.open{x}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.split{+b, +x, +d}: h1(c, CK1.split{b, x}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.unpair{+x, +d}: h1(c, CK1.unpair{x}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.data{+x, +d}: h1(c, CK1.data{x}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.rfl{+x, +d}: h1(c, CK1.rfl{x}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.cut{+as, +d}: h1(c, CK1.cut{as}, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.mat{+x, +k, +h, +m}: h2(c, CK2.mat{x, k}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, m, c))
    case Cd.Code.case{+x, +k, +n, +h, +m}: h2(c, CK2.case{x, k, n}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, m, c))
    case Cd.Code.more{+x, +h, +m}: h2(c, CK2.more{x}, h, m, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, h, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, m, c))
    case Cd.Code.push{+fn, +as, +d}: hblk(c, CBlk.push{as}, fn, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, fn, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.clo{+b, +fn, +as, +d}: hblk(c, CBlk.clo{b, as}, fn, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, fn, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))
    case Cd.Code.exp{+fn, +as, +d}: hblk(c, CBlk.exp{as}, fn, d, code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, fn, c), code.shape_ind(~C, ~G, ~h0, ~h1, ~h2, ~hblk, d, c))

def p2_map(-A: Data, -B: Data, -A2: Data, -B2: Data, fa: A -> A2, fb: B -> B2, p: K.P2(A, B)) -> K.P2(A2, B2):
  (a, b) = p
  (fa(a), fb(b))

def p3_map(-A: Data, -B: Data, -D: Data, -A2: Data, -B2: Data, -D2: Data, fa: A -> A2, fb: B -> B2, fd: D -> D2, p: K.P2(A, K.P2(B, D))) -> K.P2(A2, K.P2(B2, D2)):
  (a, (b, d)) = p
  (fa(a), (fb(b), fd(d)))

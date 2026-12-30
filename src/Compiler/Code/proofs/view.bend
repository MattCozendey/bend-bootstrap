# Code proofs: structural views and eliminators for Code types
# ============================================================

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/view_pick.bend as P

# Single-hit predicate dispatch on Cd.Atom (7 constructors)
# 0:loc 1:lab 2:rfl 3:opq 4:nil 5:glo 6:bad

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
  e: {atom.mask(idx, pr) == atom.no() : Cd.Atom -> Bool},
  hit: Atom.Hit(idx, pr, G)) -> G(a):
  match a:
    case Cd.Atom.loc{+i}:
      P.at.b(idx, 0n, pr(Cd.Atom.loc{i}), G(Cd.Atom.loc{i}), n => Atom.Hit(n, pr, G), h, Equal.cong(Cd.Atom -> Bool, Bool, f => f(Cd.Atom.loc{i}), atom.mask(idx, pr), atom.no(), e), hit, f => h0 => f(i, h0))
    case Cd.Atom.lab{+k}:
      P.at.b(idx, 1n, pr(Cd.Atom.lab{k}), G(Cd.Atom.lab{k}), n => Atom.Hit(n, pr, G), h, Equal.cong(Cd.Atom -> Bool, Bool, f => f(Cd.Atom.lab{k}), atom.mask(idx, pr), atom.no(), e), hit, f => h0 => f(k, h0))
    case Cd.Atom.rfl{}:
      P.at.b(idx, 2n, pr(Cd.Atom.rfl{}), G(Cd.Atom.rfl{}), n => Atom.Hit(n, pr, G), h, Equal.cong(Cd.Atom -> Bool, Bool, f => f(Cd.Atom.rfl{}), atom.mask(idx, pr), atom.no(), e), hit, f => h0 => f(h0))
    case Cd.Atom.opq{}:
      P.at.b(idx, 3n, pr(Cd.Atom.opq{}), G(Cd.Atom.opq{}), n => Atom.Hit(n, pr, G), h, Equal.cong(Cd.Atom -> Bool, Bool, f => f(Cd.Atom.opq{}), atom.mask(idx, pr), atom.no(), e), hit, f => h0 => f(h0))
    case Cd.Atom.nil{}:
      P.at.b(idx, 4n, pr(Cd.Atom.nil{}), G(Cd.Atom.nil{}), n => Atom.Hit(n, pr, G), h, Equal.cong(Cd.Atom -> Bool, Bool, f => f(Cd.Atom.nil{}), atom.mask(idx, pr), atom.no(), e), hit, f => h0 => f(h0))
    case Cd.Atom.glo{+k}:
      P.at.b(idx, 5n, pr(Cd.Atom.glo{k}), G(Cd.Atom.glo{k}), n => Atom.Hit(n, pr, G), h, Equal.cong(Cd.Atom -> Bool, Bool, f => f(Cd.Atom.glo{k}), atom.mask(idx, pr), atom.no(), e), hit, f => h0 => f(k, h0))
    case Cd.Atom.bad{}:
      P.at.b(idx, 6n, pr(Cd.Atom.bad{}), G(Cd.Atom.bad{}), n => Atom.Hit(n, pr, G), h, Equal.cong(Cd.Atom -> Bool, Bool, f => f(Cd.Atom.bad{}), atom.mask(idx, pr), atom.no(), e), hit, f => h0 => f(h0))

# Single-hit predicate dispatch on Cd.Val (9 constructors)
# 0:lab 1:rfl 2:opq 3:tup 4:fun 5:exp 6:pap 7:nil 8:con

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
  e: {val.mask(idx, pr) == val.no() : Cd.Val -> Bool},
  hit: Val.Hit(idx, pr, G)) -> G(v):
  match v:
    case Cd.Val.lab{+k}:
      P.at.b(idx, 0n, pr(Cd.Val.lab{k}), G(Cd.Val.lab{k}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.lab{k}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(k, h0))
    case Cd.Val.rfl{}:
      P.at.b(idx, 1n, pr(Cd.Val.rfl{}), G(Cd.Val.rfl{}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.rfl{}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(h0))
    case Cd.Val.opq{}:
      P.at.b(idx, 2n, pr(Cd.Val.opq{}), G(Cd.Val.opq{}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.opq{}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(h0))
    case Cd.Val.tup{+q, +a, +b}:
      P.at.b(idx, 3n, pr(Cd.Val.tup{q, a, b}), G(Cd.Val.tup{q, a, b}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.tup{q, a, b}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(q, a, b, h0))
    case Cd.Val.fun{+d, +fn, +w}:
      P.at.b(idx, 4n, pr(Cd.Val.fun{d, fn, w}), G(Cd.Val.fun{d, fn, w}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.fun{d, fn, w}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(d, fn, w, h0))
    case Cd.Val.exp{+fn, +w}:
      P.at.b(idx, 5n, pr(Cd.Val.exp{fn, w}), G(Cd.Val.exp{fn, w}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.exp{fn, w}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(fn, w, h0))
    case Cd.Val.pap{+k, +d, +w}:
      P.at.b(idx, 6n, pr(Cd.Val.pap{k, d, w}), G(Cd.Val.pap{k, d, w}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.pap{k, d, w}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(k, d, w, h0))
    case Cd.Val.nil{}:
      P.at.b(idx, 7n, pr(Cd.Val.nil{}), G(Cd.Val.nil{}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.nil{}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(h0))
    case Cd.Val.con{+a, +b}:
      P.at.b(idx, 8n, pr(Cd.Val.con{a, b}), G(Cd.Val.con{a, b}), n => Val.Hit(n, pr, G), h, Equal.cong(Cd.Val -> Bool, Bool, f => f(Cd.Val.con{a, b}), val.mask(idx, pr), val.no(), e), hit, f => h0 => f(a, b, h0))

# Single-hit predicate dispatch on Cd.Code (24 constructors)
# 0:ret 1:lit 2:eval 3:app 4:apply 5:call 6:jump 7:push 8:tup 9:con 10:clo 11:exp
# 12:pap 13:open 14:split 15:unpair 16:data 17:mat 18:case 19:rfl 20:min 21:cut 22:more 23:stuck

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
  \{Cd.Code.data: x => c0 => P.mask.b(Nat.is_eq(idx, 16n), pr(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: x => k => h0 => m0 => P.mask.b(Nat.is_eq(idx, 17n), pr(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: x => k => n => h0 => m0 => P.mask.b(Nat.is_eq(idx, 18n), pr(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: x => c0 => P.mask.b(Nat.is_eq(idx, 19n), pr(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: x => y => P.mask.b(Nat.is_eq(idx, 20n), pr(Cd.Code.min{x, y}));
  \{Cd.Code.cut: as => c0 => P.mask.b(Nat.is_eq(idx, 21n), pr(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: x => h0 => m0 => P.mask.b(Nat.is_eq(idx, 22n), pr(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.b(Nat.is_eq(idx, 23n), pr(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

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
  e: {code.mask(idx, pr) == code.no() : Cd.Code -> Bool},
  hit: Code.Hit(idx, pr, G)) -> G(c):
  match c:
    case Cd.Code.ret{+x}:
      P.at.b(idx, 0n, pr(Cd.Code.ret{x}), G(Cd.Code.ret{x}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.ret{x}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, h0))
    case Cd.Code.lit{+v}:
      P.at.b(idx, 1n, pr(Cd.Code.lit{v}), G(Cd.Code.lit{v}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.lit{v}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(v, h0))
    case Cd.Code.eval{+x}:
      P.at.b(idx, 2n, pr(Cd.Code.eval{x}), G(Cd.Code.eval{x}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.eval{x}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, h0))
    case Cd.Code.app{+d, +fn, +x}:
      P.at.b(idx, 3n, pr(Cd.Code.app{d, fn, x}), G(Cd.Code.app{d, fn, x}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.app{d, fn, x}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(d, fn, x, h0))
    case Cd.Code.apply{+t, +fn, +p}:
      P.at.b(idx, 4n, pr(Cd.Code.apply{t, fn, p}), G(Cd.Code.apply{t, fn, p}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.apply{t, fn, p}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(t, fn, p, h0))
    case Cd.Code.call{+k, +as}:
      P.at.b(idx, 5n, pr(Cd.Code.call{k, as}), G(Cd.Code.call{k, as}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.call{k, as}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(k, as, h0))
    case Cd.Code.jump{+k}:
      P.at.b(idx, 6n, pr(Cd.Code.jump{k}), G(Cd.Code.jump{k}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.jump{k}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(k, h0))
    case Cd.Code.push{+fn, +as, +c0}:
      P.at.b(idx, 7n, pr(Cd.Code.push{fn, as, c0}), G(Cd.Code.push{fn, as, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.push{fn, as, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(fn, as, c0, h0))
    case Cd.Code.tup{+q, +x, +y, +c0}:
      P.at.b(idx, 8n, pr(Cd.Code.tup{q, x, y, c0}), G(Cd.Code.tup{q, x, y, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.tup{q, x, y, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(q, x, y, c0, h0))
    case Cd.Code.con{+x, +y, +c0}:
      P.at.b(idx, 9n, pr(Cd.Code.con{x, y, c0}), G(Cd.Code.con{x, y, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.con{x, y, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, y, c0, h0))
    case Cd.Code.clo{+d, +fn, +as, +c0}:
      P.at.b(idx, 10n, pr(Cd.Code.clo{d, fn, as, c0}), G(Cd.Code.clo{d, fn, as, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.clo{d, fn, as, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(d, fn, as, c0, h0))
    case Cd.Code.exp{+fn, +as, +c0}:
      P.at.b(idx, 11n, pr(Cd.Code.exp{fn, as, c0}), G(Cd.Code.exp{fn, as, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.exp{fn, as, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(fn, as, c0, h0))
    case Cd.Code.pap{+k, +d, +x, +c0}:
      P.at.b(idx, 12n, pr(Cd.Code.pap{k, d, x, c0}), G(Cd.Code.pap{k, d, x, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.pap{k, d, x, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(k, d, x, c0, h0))
    case Cd.Code.open{+x, +c0}:
      P.at.b(idx, 13n, pr(Cd.Code.open{x, c0}), G(Cd.Code.open{x, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.open{x, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.split{+d, +x, +c0}:
      P.at.b(idx, 14n, pr(Cd.Code.split{d, x, c0}), G(Cd.Code.split{d, x, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.split{d, x, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(d, x, c0, h0))
    case Cd.Code.unpair{+x, +c0}:
      P.at.b(idx, 15n, pr(Cd.Code.unpair{x, c0}), G(Cd.Code.unpair{x, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.unpair{x, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.data{+x, +c0}:
      P.at.b(idx, 16n, pr(Cd.Code.data{x, c0}), G(Cd.Code.data{x, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.data{x, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.mat{+x, +k, +h0, +m0}:
      P.at.b(idx, 17n, pr(Cd.Code.mat{x, k, h0, m0}), G(Cd.Code.mat{x, k, h0, m0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.mat{x, k, h0, m0}), code.mask(idx, pr), code.no(), e), hit, f => h1 => f(x, k, h0, m0, h1))
    case Cd.Code.case{+x, +k, +n, +h0, +m0}:
      P.at.b(idx, 18n, pr(Cd.Code.case{x, k, n, h0, m0}), G(Cd.Code.case{x, k, n, h0, m0}), n0 => Code.Hit(n0, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.case{x, k, n, h0, m0}), code.mask(idx, pr), code.no(), e), hit, f => h1 => f(x, k, n, h0, m0, h1))
    case Cd.Code.rfl{+x, +c0}:
      P.at.b(idx, 19n, pr(Cd.Code.rfl{x, c0}), G(Cd.Code.rfl{x, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.rfl{x, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, c0, h0))
    case Cd.Code.min{+x, +y}:
      P.at.b(idx, 20n, pr(Cd.Code.min{x, y}), G(Cd.Code.min{x, y}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.min{x, y}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(x, y, h0))
    case Cd.Code.cut{+as, +c0}:
      P.at.b(idx, 21n, pr(Cd.Code.cut{as, c0}), G(Cd.Code.cut{as, c0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.cut{as, c0}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(as, c0, h0))
    case Cd.Code.more{+x, +h0, +m0}:
      P.at.b(idx, 22n, pr(Cd.Code.more{x, h0, m0}), G(Cd.Code.more{x, h0, m0}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.more{x, h0, m0}), code.mask(idx, pr), code.no(), e), hit, f => h1 => f(x, h0, m0, h1))
    case Cd.Code.stuck{}:
      P.at.b(idx, 23n, pr(Cd.Code.stuck{}), G(Cd.Code.stuck{}), n => Code.Hit(n, pr, G), h, Equal.cong(Cd.Code -> Bool, Bool, f => f(Cd.Code.stuck{}), code.mask(idx, pr), code.no(), e), hit, f => h0 => f(h0))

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
    case 0n: @+k: List<&2, Word(8n)> -> G(Cd.Val.lab{k}, f(Cd.Val.lab{k}))
    case 1n: G(Cd.Val.rfl{}, f(Cd.Val.rfl{}))
    case 2n: G(Cd.Val.opq{}, f(Cd.Val.opq{}))
    case 3n: @+q: Bk.Quan -> @+a: Cd.Val -> @+b: Cd.Val -> G(Cd.Val.tup{q, a, b}, f(Cd.Val.tup{q, a, b}))
    case 4n: @+d0: Bool -> @+fn: Cd.Code -> @+w: Cd.Val -> G(Cd.Val.fun{d0, fn, w}, f(Cd.Val.fun{d0, fn, w}))
    case 5n: @+fn: Cd.Code -> @+w: Cd.Val -> G(Cd.Val.exp{fn, w}, f(Cd.Val.exp{fn, w}))
    case 6n: @+k: List<&2, Word(8n)> -> @+d0: Bool -> @+w: Cd.Val -> G(Cd.Val.pap{k, d0, w}, f(Cd.Val.pap{k, d0, w}))
    case 7n: G(Cd.Val.nil{}, f(Cd.Val.nil{}))
    case 8n: @+a: Cd.Val -> @+b: Cd.Val -> G(Cd.Val.con{a, b}, f(Cd.Val.con{a, b}))
    case _: Unit

def val.at.f(+idx: Nat, -R: Type, v: Cd.Val, -f: Cd.Val -> R, -d: Cd.Val -> R, -G: Cd.Val -> R -> Type,
  hd: @+x: Cd.Val -> G(x, d(x)),
  e: {val.mask_f(idx, R, f, d) == val.def_f(R, d) : Cd.Val -> R},
  hit: Val.HitF(idx, R, f, G)) -> G(v, f(v)):
  match v:
    case Cd.Val.lab{+k}:
      P.at.f(idx, 0n, R, f(Cd.Val.lab{k}), d(Cd.Val.lab{k}), r => G(Cd.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.lab{k}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.lab{k}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(k))
    case Cd.Val.rfl{}:
      P.at.f(idx, 1n, R, f(Cd.Val.rfl{}), d(Cd.Val.rfl{}), r => G(Cd.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.rfl{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.rfl{}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h)
    case Cd.Val.opq{}:
      P.at.f(idx, 2n, R, f(Cd.Val.opq{}), d(Cd.Val.opq{}), r => G(Cd.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.opq{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.opq{}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h)
    case Cd.Val.tup{+q, +a, +b}:
      P.at.f(idx, 3n, R, f(Cd.Val.tup{q, a, b}), d(Cd.Val.tup{q, a, b}), r => G(Cd.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.tup{q, a, b}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.tup{q, a, b}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(q, a, b))
    case Cd.Val.fun{+d0, +fn, +w}:
      P.at.f(idx, 4n, R, f(Cd.Val.fun{d0, fn, w}), d(Cd.Val.fun{d0, fn, w}), r => G(Cd.Val.fun{d0, fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.fun{d0, fn, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.fun{d0, fn, w}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(d0, fn, w))
    case Cd.Val.exp{+fn, +w}:
      P.at.f(idx, 5n, R, f(Cd.Val.exp{fn, w}), d(Cd.Val.exp{fn, w}), r => G(Cd.Val.exp{fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.exp{fn, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.exp{fn, w}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(fn, w))
    case Cd.Val.pap{+k, +d0, +w}:
      P.at.f(idx, 6n, R, f(Cd.Val.pap{k, d0, w}), d(Cd.Val.pap{k, d0, w}), r => G(Cd.Val.pap{k, d0, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.pap{k, d0, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.pap{k, d0, w}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(k, d0, w))
    case Cd.Val.nil{}:
      P.at.f(idx, 7n, R, f(Cd.Val.nil{}), d(Cd.Val.nil{}), r => G(Cd.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.nil{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.nil{}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h)
    case Cd.Val.con{+a, +b}:
      P.at.f(idx, 8n, R, f(Cd.Val.con{a, b}), d(Cd.Val.con{a, b}), r => G(Cd.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.con{a, b}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.con{a, b}), val.mask_f(idx, R, f, d), val.def_f(R, d), e), hit, h => h(a, b))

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
  e: {val.mask_f2(i0, i1, R, f, d) == val.def_f(R, d) : Cd.Val -> R},
  h0: Val.HitF(i0, R, f, G), h1: Val.HitF(i1, R, f, G)) -> G(v, f(v)):
  match v:
    case Cd.Val.lab{+k}:
      P.at.f2(i0, i1, 0n, R, f(Cd.Val.lab{k}), d(Cd.Val.lab{k}), r => G(Cd.Val.lab{k}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.lab{k}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.lab{k}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(k))
    case Cd.Val.rfl{}:
      P.at.f2(i0, i1, 1n, R, f(Cd.Val.rfl{}), d(Cd.Val.rfl{}), r => G(Cd.Val.rfl{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.rfl{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.rfl{}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h)
    case Cd.Val.opq{}:
      P.at.f2(i0, i1, 2n, R, f(Cd.Val.opq{}), d(Cd.Val.opq{}), r => G(Cd.Val.opq{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.opq{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.opq{}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h)
    case Cd.Val.tup{+q, +a, +b}:
      P.at.f2(i0, i1, 3n, R, f(Cd.Val.tup{q, a, b}), d(Cd.Val.tup{q, a, b}), r => G(Cd.Val.tup{q, a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.tup{q, a, b}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.tup{q, a, b}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(q, a, b))
    case Cd.Val.fun{+d0, +fn, +w}:
      P.at.f2(i0, i1, 4n, R, f(Cd.Val.fun{d0, fn, w}), d(Cd.Val.fun{d0, fn, w}), r => G(Cd.Val.fun{d0, fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.fun{d0, fn, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.fun{d0, fn, w}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(d0, fn, w))
    case Cd.Val.exp{+fn, +w}:
      P.at.f2(i0, i1, 5n, R, f(Cd.Val.exp{fn, w}), d(Cd.Val.exp{fn, w}), r => G(Cd.Val.exp{fn, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.exp{fn, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.exp{fn, w}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(fn, w))
    case Cd.Val.pap{+k, +d0, +w}:
      P.at.f2(i0, i1, 6n, R, f(Cd.Val.pap{k, d0, w}), d(Cd.Val.pap{k, d0, w}), r => G(Cd.Val.pap{k, d0, w}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.pap{k, d0, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.pap{k, d0, w}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(k, d0, w))
    case Cd.Val.nil{}:
      P.at.f2(i0, i1, 7n, R, f(Cd.Val.nil{}), d(Cd.Val.nil{}), r => G(Cd.Val.nil{}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.nil{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.nil{}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h)
    case Cd.Val.con{+a, +b}:
      P.at.f2(i0, i1, 8n, R, f(Cd.Val.con{a, b}), d(Cd.Val.con{a, b}), r => G(Cd.Val.con{a, b}, r), n => Val.HitF(n, R, f, G), hd(Cd.Val.con{a, b}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.con{a, b}), val.mask_f2(i0, i1, R, f, d), val.def_f(R, d), e), h0, h1, h => h(a, b))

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
    case 0n: @+i: Nat -> G(Cd.Atom.loc{i}, f(Cd.Atom.loc{i}))
    case 1n: @+k: List<&2, Word(8n)> -> G(Cd.Atom.lab{k}, f(Cd.Atom.lab{k}))
    case 2n: G(Cd.Atom.rfl{}, f(Cd.Atom.rfl{}))
    case 3n: G(Cd.Atom.opq{}, f(Cd.Atom.opq{}))
    case 4n: G(Cd.Atom.nil{}, f(Cd.Atom.nil{}))
    case 5n: @+k: List<&2, Word(8n)> -> G(Cd.Atom.glo{k}, f(Cd.Atom.glo{k}))
    case 6n: G(Cd.Atom.bad{}, f(Cd.Atom.bad{}))
    case _: Unit

def atom.at.f(+idx: Nat, -R: Type, a: Cd.Atom, -f: Cd.Atom -> R, -d: Cd.Atom -> R, -G: Cd.Atom -> R -> Type,
  hd: @+x: Cd.Atom -> G(x, d(x)),
  e: {atom.mask_f(idx, R, f, d) == atom.def_f(R, d) : Cd.Atom -> R},
  hit: Atom.HitF(idx, R, f, G)) -> G(a, f(a)):
  match a:
    case Cd.Atom.loc{+i}: P.at.f(idx, 0n, R, f(Cd.Atom.loc{i}), d(Cd.Atom.loc{i}), r => G(Cd.Atom.loc{i}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.loc{i}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.loc{i}), atom.mask_f(idx, R, f, d), atom.def_f(R, d), e), hit, h => h(i))
    case Cd.Atom.lab{+k}: P.at.f(idx, 1n, R, f(Cd.Atom.lab{k}), d(Cd.Atom.lab{k}), r => G(Cd.Atom.lab{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.lab{k}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.lab{k}), atom.mask_f(idx, R, f, d), atom.def_f(R, d), e), hit, h => h(k))
    case Cd.Atom.rfl{}: P.at.f(idx, 2n, R, f(Cd.Atom.rfl{}), d(Cd.Atom.rfl{}), r => G(Cd.Atom.rfl{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.rfl{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.rfl{}), atom.mask_f(idx, R, f, d), atom.def_f(R, d), e), hit, h => h)
    case Cd.Atom.opq{}: P.at.f(idx, 3n, R, f(Cd.Atom.opq{}), d(Cd.Atom.opq{}), r => G(Cd.Atom.opq{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.opq{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.opq{}), atom.mask_f(idx, R, f, d), atom.def_f(R, d), e), hit, h => h)
    case Cd.Atom.nil{}: P.at.f(idx, 4n, R, f(Cd.Atom.nil{}), d(Cd.Atom.nil{}), r => G(Cd.Atom.nil{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.nil{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.nil{}), atom.mask_f(idx, R, f, d), atom.def_f(R, d), e), hit, h => h)
    case Cd.Atom.glo{+k}: P.at.f(idx, 5n, R, f(Cd.Atom.glo{k}), d(Cd.Atom.glo{k}), r => G(Cd.Atom.glo{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.glo{k}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.glo{k}), atom.mask_f(idx, R, f, d), atom.def_f(R, d), e), hit, h => h(k))
    case Cd.Atom.bad{}: P.at.f(idx, 6n, R, f(Cd.Atom.bad{}), d(Cd.Atom.bad{}), r => G(Cd.Atom.bad{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.bad{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.bad{}), atom.mask_f(idx, R, f, d), atom.def_f(R, d), e), hit, h => h)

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
  e: {atom.mask_f2(i0, i1, R, f, d) == atom.def_f(R, d) : Cd.Atom -> R},
  h0: Atom.HitF(i0, R, f, G), h1: Atom.HitF(i1, R, f, G)) -> G(a, f(a)):
  match a:
    case Cd.Atom.loc{+i}: P.at.f2(i0, i1, 0n, R, f(Cd.Atom.loc{i}), d(Cd.Atom.loc{i}), r => G(Cd.Atom.loc{i}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.loc{i}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.loc{i}), atom.mask_f2(i0, i1, R, f, d), atom.def_f(R, d), e), h0, h1, h => h(i))
    case Cd.Atom.lab{+k}: P.at.f2(i0, i1, 1n, R, f(Cd.Atom.lab{k}), d(Cd.Atom.lab{k}), r => G(Cd.Atom.lab{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.lab{k}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.lab{k}), atom.mask_f2(i0, i1, R, f, d), atom.def_f(R, d), e), h0, h1, h => h(k))
    case Cd.Atom.rfl{}: P.at.f2(i0, i1, 2n, R, f(Cd.Atom.rfl{}), d(Cd.Atom.rfl{}), r => G(Cd.Atom.rfl{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.rfl{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.rfl{}), atom.mask_f2(i0, i1, R, f, d), atom.def_f(R, d), e), h0, h1, h => h)
    case Cd.Atom.opq{}: P.at.f2(i0, i1, 3n, R, f(Cd.Atom.opq{}), d(Cd.Atom.opq{}), r => G(Cd.Atom.opq{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.opq{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.opq{}), atom.mask_f2(i0, i1, R, f, d), atom.def_f(R, d), e), h0, h1, h => h)
    case Cd.Atom.nil{}: P.at.f2(i0, i1, 4n, R, f(Cd.Atom.nil{}), d(Cd.Atom.nil{}), r => G(Cd.Atom.nil{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.nil{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.nil{}), atom.mask_f2(i0, i1, R, f, d), atom.def_f(R, d), e), h0, h1, h => h)
    case Cd.Atom.glo{+k}: P.at.f2(i0, i1, 5n, R, f(Cd.Atom.glo{k}), d(Cd.Atom.glo{k}), r => G(Cd.Atom.glo{k}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.glo{k}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.glo{k}), atom.mask_f2(i0, i1, R, f, d), atom.def_f(R, d), e), h0, h1, h => h(k))
    case Cd.Atom.bad{}: P.at.f2(i0, i1, 6n, R, f(Cd.Atom.bad{}), d(Cd.Atom.bad{}), r => G(Cd.Atom.bad{}, r), n => Atom.HitF(n, R, f, G), hd(Cd.Atom.bad{}), Equal.cong(Cd.Atom -> R, R, g => g(Cd.Atom.bad{}), atom.mask_f2(i0, i1, R, f, d), atom.def_f(R, d), e), h0, h1, h => h)

def atom.at2(+i0: Nat, +i1: Nat, a: Cd.Atom, -pr: Cd.Atom -> Bool, -G: Cd.Atom -> Type,
  +h: {pr(a) == True{} : Bool},
  e: {atom.mask_f2(i0, i1, Bool, pr, _ => False{}) == atom.def_f(Bool, _ => False{}) : Cd.Atom -> Bool},
  h0: Atom.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Atom.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(a):
  atom.at.f2(i0, i1, Bool, a, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def atom.at.m(+idx: Nat, -A: Data, a: Cd.Atom, -pr: Cd.Atom -> Maybe<&2, A>, -w: A, -G: Cd.Atom -> Type,
  +h: {pr(a) == Some{w} : Maybe<&2, A>},
  e: {atom.mask_f(idx, Maybe<&2, A>, pr, _ => None{}) == atom.def_f(Maybe<&2, A>, _ => None{}) : Cd.Atom -> Maybe<&2, A>},
  hit: Atom.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(a):
  atom.at.f(idx, Maybe<&2, A>, a, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

# Derived predicate, Maybe & list-recursor eliminators on Cd.Val
# --------------------------------------------------------------

def val.at2(+i0: Nat, +i1: Nat, v: Cd.Val, -pr: Cd.Val -> Bool, -G: Cd.Val -> Type,
  +h: {pr(v) == True{} : Bool},
  e: {val.mask_f2(i0, i1, Bool, pr, _ => False{}) == val.def_f(Bool, _ => False{}) : Cd.Val -> Bool},
  h0: Val.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Val.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(v):
  val.at.f2(i0, i1, Bool, v, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def val.list_elim(v: Cd.Val, -pr: Cd.Val -> Bool, -G: Cd.Val -> Type,
  +h: {pr(v) == True{} : Bool},
  e: {val.mask_f2(7n, 8n, Bool, pr, _ => False{}) == val.def_f(Bool, _ => False{}) : Cd.Val -> Bool},
  h_nil: @+e0: {pr(Cd.Val.nil{}) == True{} : Bool} -> G(Cd.Val.nil{}),
  h_con: @+a: Cd.Val -> @+b: Cd.Val -> @+e0: {pr(Cd.Val.con{a, b}) == True{} : Bool} -> G(Cd.Val.con{a, b})) -> G(v):
  val.at2(7n, 8n, v, pr, G, h, e, h_nil, h_con)

def val.at.m(+idx: Nat, -A: Data, v: Cd.Val, -pr: Cd.Val -> Maybe<&2, A>, -w: A, -G: Cd.Val -> Type,
  +h: {pr(v) == Some{w} : Maybe<&2, A>},
  e: {val.mask_f(idx, Maybe<&2, A>, pr, _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Cd.Val -> Maybe<&2, A>},
  hit: Val.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(v):
  val.at.f(idx, Maybe<&2, A>, v, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

def val.at.m2(+i0: Nat, +i1: Nat, -A: Data, v: Cd.Val, -pr: Cd.Val -> Maybe<&2, A>, -w: A, -G: Cd.Val -> Type,
  +h: {pr(v) == Some{w} : Maybe<&2, A>},
  e: {val.mask_f2(i0, i1, Maybe<&2, A>, pr, _ => None{}) == val.def_f(Maybe<&2, A>, _ => None{}) : Cd.Val -> Maybe<&2, A>},
  h0: Val.HitF(i0, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u)),
  h1: Val.HitF(i1, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(v):
  val.at.f2(i0, i1, Maybe<&2, A>, v, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, h0, h1)(h)

def val.con.rec(~C: Data, ~R: Type, ~f: C -> Cd.Val -> R, ~d: C -> Cd.Val -> R, ~G: C -> Cd.Val -> R -> Type,
  ~hd: @+c: C -> @+x: Cd.Val -> G(c, x, d(c, x)),
  ~h_con: @+c: C -> @+a: Cd.Val -> @+b: Cd.Val -> G(c, b, f(c, b)) -> G(c, Cd.Val.con{a, b}, f(c, Cd.Val.con{a, b})),
  ~e: @+c: C -> {val.mask_f(8n, R, u => f(c, u), u => d(c, u)) == val.def_f(R, u => d(c, u)) : Cd.Val -> R},
  +c: C, v: Cd.Val) -> G(c, v, f(c, v)):
  match v:
    case Cd.Val.con{+a, +b}:
      h_con(c, a, b, val.con.rec(~C, ~R, ~f, ~d, ~G, ~hd, ~h_con, ~e, c, b))
    case Cd.Val.lab{+k}:
      %Equal.sym(R, f(c, Cd.Val.lab{k}), d(c, Cd.Val.lab{k}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.lab{k}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.lab{k}, _)
      hd(c, Cd.Val.lab{k})
    case Cd.Val.rfl{}:
      %Equal.sym(R, f(c, Cd.Val.rfl{}), d(c, Cd.Val.rfl{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.rfl{}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.rfl{}, _)
      hd(c, Cd.Val.rfl{})
    case Cd.Val.opq{}:
      %Equal.sym(R, f(c, Cd.Val.opq{}), d(c, Cd.Val.opq{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.opq{}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.opq{}, _)
      hd(c, Cd.Val.opq{})
    case Cd.Val.tup{+q, +a, +b}:
      %Equal.sym(R, f(c, Cd.Val.tup{q, a, b}), d(c, Cd.Val.tup{q, a, b}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.tup{q, a, b}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.tup{q, a, b}, _)
      hd(c, Cd.Val.tup{q, a, b})
    case Cd.Val.fun{+d0, +fn, +w}:
      %Equal.sym(R, f(c, Cd.Val.fun{d0, fn, w}), d(c, Cd.Val.fun{d0, fn, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.fun{d0, fn, w}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.fun{d0, fn, w}, _)
      hd(c, Cd.Val.fun{d0, fn, w})
    case Cd.Val.exp{+fn, +w}:
      %Equal.sym(R, f(c, Cd.Val.exp{fn, w}), d(c, Cd.Val.exp{fn, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.exp{fn, w}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.exp{fn, w}, _)
      hd(c, Cd.Val.exp{fn, w})
    case Cd.Val.pap{+k, +d0, +w}:
      %Equal.sym(R, f(c, Cd.Val.pap{k, d0, w}), d(c, Cd.Val.pap{k, d0, w}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.pap{k, d0, w}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.pap{k, d0, w}, _)
      hd(c, Cd.Val.pap{k, d0, w})
    case Cd.Val.nil{}:
      %Equal.sym(R, f(c, Cd.Val.nil{}), d(c, Cd.Val.nil{}), Equal.cong(Cd.Val -> R, R, g => g(Cd.Val.nil{}), val.mask_f(8n, R, u => f(c, u), u => d(c, u)), val.def_f(R, u => d(c, u)), e(c))) : G(c, Cd.Val.nil{}, _)
      hd(c, Cd.Val.nil{})

def val.con.ind(~C: Data, ~G: C -> Cd.Val -> Data, ~D: C -> Data,
  ~hd: @+c: C -> D(c),
  ~h_con: @+c: C -> @+a: Cd.Val -> @+b: Cd.Val -> G(c, b) -> G(c, Cd.Val.con{a, b}),
  ~e: @+c: C -> {val.mask_f(8n, Data, u => G(c, u), _ => D(c)) == val.def_f(Data, _ => D(c)) : Cd.Val -> Data},
  +c: C, v: Cd.Val) -> G(c, v):
  val.con.rec(~C, ~Data, ~G, ~(c0 => _ => D(c0)), ~(_ => _ => r => r), ~(c0 => _ => hd(c0)), ~h_con, ~e, c, v)

# Structural shape induction & parametric catamorphisms on Cd.Val (9 ctors)
# -------------------------------------------------------------------------

type Val.K0 is Data:
  VK0.lab{k: List<&2, Word(8n)>}
  VK0.rfl{}
  VK0.opq{}
  VK0.nil{}

def Val.K0.val(k: Val.K0) -> Cd.Val:
  match k:
    case VK0.lab{n}: Cd.Val.lab{n}
    case VK0.rfl{}: Cd.Val.rfl{}
    case VK0.opq{}: Cd.Val.opq{}
    case VK0.nil{}: Cd.Val.nil{}

def val.shape_ind(~C: Data, ~G: C -> Cd.Val -> Type,
  ~hk0: @+c: C -> @+k: Val.K0 -> G(c, Val.K0.val(k)),
  ~hpap: @+c: C -> @+k: List<&2, Word(8n)> -> @+d: Bool -> @+vs: Cd.Val -> G(c, vs) -> G(c, Cd.Val.pap{k, d, vs}),
  ~hfun: @+c: C -> @+d: Bool -> @+f: Cd.Code -> @+vs: Cd.Val -> G(c, vs) -> G(c, Cd.Val.fun{d, f, vs}),
  ~hexp: @+c: C -> @+f: Cd.Code -> @+vs: Cd.Val -> G(c, vs) -> G(c, Cd.Val.exp{f, vs}),
  ~h2: @+c: C -> @+a: Cd.Val -> @+b: Cd.Val -> @-mk: (Cd.Val -> Cd.Val -> Cd.Val) -> G(c, a) -> G(c, b) -> G(c, mk(a, b)),
  v: Cd.Val, +c: C) -> G(c, v):
  match v:
    case Cd.Val.lab{+k}: hk0(c, VK0.lab{k})
    case Cd.Val.rfl{}: hk0(c, VK0.rfl{})
    case Cd.Val.opq{}: hk0(c, VK0.opq{})
    case Cd.Val.nil{}: hk0(c, VK0.nil{})
    case Cd.Val.pap{+k, +d, +vs}: hpap(c, k, d, vs, val.shape_ind(~C, ~G, ~hk0, ~hpap, ~hfun, ~hexp, ~h2, vs, c))
    case Cd.Val.fun{+d, +f, +vs}: hfun(c, d, f, vs, val.shape_ind(~C, ~G, ~hk0, ~hpap, ~hfun, ~hexp, ~h2, vs, c))
    case Cd.Val.exp{+f, +vs}: hexp(c, f, vs, val.shape_ind(~C, ~G, ~hk0, ~hpap, ~hfun, ~hexp, ~h2, vs, c))
    case Cd.Val.tup{+q, +a, +b}: h2(c, a, b, u => w => Cd.Val.tup{q, u, w}, val.shape_ind(~C, ~G, ~hk0, ~hpap, ~hfun, ~hexp, ~h2, a, c), val.shape_ind(~C, ~G, ~hk0, ~hpap, ~hfun, ~hexp, ~h2, b, c))
    case Cd.Val.con{+a, +b}: h2(c, a, b, u => w => Cd.Val.con{u, w}, val.shape_ind(~C, ~G, ~hk0, ~hpap, ~hfun, ~hexp, ~h2, a, c), val.shape_ind(~C, ~G, ~hk0, ~hpap, ~hfun, ~hexp, ~h2, b, c))

def rel_cast(-R1: Type, -R2: Type, -Rel: R1 -> R2 -> Type, -l: R1, -ls: R1, -r: R2, -rs: R2,
  el: {l == ls : R1}, er: {r == rs : R2}, h: Rel(ls, rs)) -> Rel(l, r):
  %Equal.sym(R1, l, ls, el) : Rel(_, r)
  %Equal.sym(R2, r, rs, er) : Rel(ls, _)
  h

def val.cata_step(~C: Data, ~R: Type,
  ~f0: C -> Val.K0 -> R,
  ~ftup: C -> Bk.Quan -> R -> R -> R,
  ~ffun: C -> Bool -> Cd.Code -> R -> R,
  ~fexp: C -> Cd.Code -> R -> R,
  ~fpap: C -> List<&2, Word(8n)> -> Bool -> R -> R,
  ~fcon: C -> R -> R -> R,
  ~F: C -> Cd.Val -> R, +c: C) -> Cd.Val -> R:
  \{Cd.Val.lab: k => f0(c, VK0.lab{k});
  \{Cd.Val.rfl: f0(c, VK0.rfl{});
  \{Cd.Val.opq: f0(c, VK0.opq{});
  \{Cd.Val.tup: q => a => b => ftup(c, q, F(c, a), F(c, b));
  \{Cd.Val.fun: d => fn => w => ffun(c, d, fn, F(c, w));
  \{Cd.Val.exp: fn => w => fexp(c, fn, F(c, w));
  \{Cd.Val.pap: k => d => w => fpap(c, k, d, F(c, w));
  \{Cd.Val.nil: f0(c, VK0.nil{});
  \{Cd.Val.con: a => b => fcon(c, F(c, a), F(c, b)); \{}}}}}}}}}}

def val.cata_rel(~C: Data, ~R1: Type, ~R2: Type, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Val.K0 -> R1, ~g0: C -> Val.K0 -> R2,
  ~ftup: C -> Bk.Quan -> R1 -> R1 -> R1, ~gtup: C -> Bk.Quan -> R2 -> R2 -> R2,
  ~ffun: C -> Bool -> Cd.Code -> R1 -> R1, ~gfun: C -> Bool -> Cd.Code -> R2 -> R2,
  ~fexp: C -> Cd.Code -> R1 -> R1, ~gexp: C -> Cd.Code -> R2 -> R2,
  ~fpap: C -> List<&2, Word(8n)> -> Bool -> R1 -> R1, ~gpap: C -> List<&2, Word(8n)> -> Bool -> R2 -> R2,
  ~fcon: C -> R1 -> R1 -> R1, ~gcon: C -> R2 -> R2 -> R2,
  ~F: C -> Cd.Val -> R1, ~G: C -> Cd.Val -> R2,
  ~eF: @+c: C -> {val.def_f(R1, F(c)) == val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c) : Cd.Val -> R1},
  ~eG: @+c: C -> {val.def_f(R2, G(c)) == val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c) : Cd.Val -> R2},
  ~h0: @+c: C -> @+k: Val.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~htup: @+c: C -> @+q: Bk.Quan -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, ftup(c, q, x1, y1), gtup(c, q, x2, y2)),
  ~hfun: @+c: C -> @+d: Bool -> @+fn: Cd.Code -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, ffun(c, d, fn, x1), gfun(c, d, fn, x2)),
  ~hexp: @+c: C -> @+fn: Cd.Code -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, fexp(c, fn, x1), gexp(c, fn, x2)),
  ~hpap: @+c: C -> @+k: List<&2, Word(8n)> -> @+d: Bool -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, fpap(c, k, d, x1), gpap(c, k, d, x2)),
  ~hcon: @+c: C -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, fcon(c, x1, y1), gcon(c, x2, y2)),
  v: Cd.Val, +c: C) -> Rel(c, F(c, v), G(c, v)):
  match v:
    case Cd.Val.lab{+k}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.lab{k}), f0(c, VK0.lab{k}), G(c, Cd.Val.lab{k}), g0(c, VK0.lab{k}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.lab{k}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.lab{k}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.lab{k}))
    case Cd.Val.rfl{}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.rfl{}), f0(c, VK0.rfl{}), G(c, Cd.Val.rfl{}), g0(c, VK0.rfl{}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.rfl{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.rfl{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.rfl{}))
    case Cd.Val.opq{}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.opq{}), f0(c, VK0.opq{}), G(c, Cd.Val.opq{}), g0(c, VK0.opq{}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.opq{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.opq{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.opq{}))
    case Cd.Val.nil{}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.nil{}), f0(c, VK0.nil{}), G(c, Cd.Val.nil{}), g0(c, VK0.nil{}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.nil{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.nil{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.nil{}))
    case Cd.Val.tup{+q, +a, +b}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.tup{q, a, b}), ftup(c, q, F(c, a), F(c, b)), G(c, Cd.Val.tup{q, a, b}), gtup(c, q, G(c, a), G(c, b)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.tup{q, a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.tup{q, a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), htup(c, q, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, a, c), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, b, c)))
    case Cd.Val.fun{+d, +fn, +w}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.fun{d, fn, w}), ffun(c, d, fn, F(c, w)), G(c, Cd.Val.fun{d, fn, w}), gfun(c, d, fn, G(c, w)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.fun{d, fn, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.fun{d, fn, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hfun(c, d, fn, F(c, w), G(c, w), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, w, c)))
    case Cd.Val.exp{+fn, +w}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.exp{fn, w}), fexp(c, fn, F(c, w)), G(c, Cd.Val.exp{fn, w}), gexp(c, fn, G(c, w)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.exp{fn, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.exp{fn, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hexp(c, fn, F(c, w), G(c, w), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, w, c)))
    case Cd.Val.pap{+k, +d, +w}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.pap{k, d, w}), fpap(c, k, d, F(c, w)), G(c, Cd.Val.pap{k, d, w}), gpap(c, k, d, G(c, w)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.pap{k, d, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.pap{k, d, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hpap(c, k, d, F(c, w), G(c, w), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, w, c)))
    case Cd.Val.con{+a, +b}:
      rel_cast(R1, R2, Rel(c), F(c, Cd.Val.con{a, b}), fcon(c, F(c, a), F(c, b)), G(c, Cd.Val.con{a, b}), gcon(c, G(c, a), G(c, b)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.con{a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.con{a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hcon(c, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, a, c), val.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, b, c)))

def val.cata_drel(~C: Data, ~R1: Data, ~R2: Data, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Val.K0 -> R1, ~g0: C -> Val.K0 -> R2,
  ~ftup: C -> Bk.Quan -> R1 -> R1 -> R1, ~gtup: C -> Bk.Quan -> R2 -> R2 -> R2,
  ~ffun: C -> Bool -> Cd.Code -> R1 -> R1, ~gfun: C -> Bool -> Cd.Code -> R2 -> R2,
  ~fexp: C -> Cd.Code -> R1 -> R1, ~gexp: C -> Cd.Code -> R2 -> R2,
  ~fpap: C -> List<&2, Word(8n)> -> Bool -> R1 -> R1, ~gpap: C -> List<&2, Word(8n)> -> Bool -> R2 -> R2,
  ~fcon: C -> R1 -> R1 -> R1, ~gcon: C -> R2 -> R2 -> R2,
  ~F: C -> Cd.Val -> R1, ~G: C -> Cd.Val -> R2,
  ~eF: @+c: C -> {val.def_f(R1, F(c)) == val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c) : Cd.Val -> R1},
  ~eG: @+c: C -> {val.def_f(R2, G(c)) == val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c) : Cd.Val -> R2},
  ~h0: @+c: C -> @+k: Val.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~htup: @+c: C -> @+q: Bk.Quan -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, ftup(c, q, x1, y1), gtup(c, q, x2, y2)),
  ~hfun: @+c: C -> @+d: Bool -> @+fn: Cd.Code -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, ffun(c, d, fn, x1), gfun(c, d, fn, x2)),
  ~hexp: @+c: C -> @+fn: Cd.Code -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, fexp(c, fn, x1), gexp(c, fn, x2)),
  ~hpap: @+c: C -> @+k: List<&2, Word(8n)> -> @+d: Bool -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, fpap(c, k, d, x1), gpap(c, k, d, x2)),
  ~hcon: @+c: C -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, fcon(c, x1, y1), gcon(c, x2, y2)),
  v: Cd.Val, +c: C) -> Rel(c, F(c, v), G(c, v)):
  match v:
    case Cd.Val.lab{+k}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.lab{k}), f0(c, VK0.lab{k}), G(c, Cd.Val.lab{k}), g0(c, VK0.lab{k}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.lab{k}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.lab{k}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.lab{k}))
    case Cd.Val.rfl{}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.rfl{}), f0(c, VK0.rfl{}), G(c, Cd.Val.rfl{}), g0(c, VK0.rfl{}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.rfl{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.rfl{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.rfl{}))
    case Cd.Val.opq{}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.opq{}), f0(c, VK0.opq{}), G(c, Cd.Val.opq{}), g0(c, VK0.opq{}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.opq{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.opq{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.opq{}))
    case Cd.Val.nil{}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.nil{}), f0(c, VK0.nil{}), G(c, Cd.Val.nil{}), g0(c, VK0.nil{}), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.nil{}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.nil{}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), h0(c, VK0.nil{}))
    case Cd.Val.tup{+q, +a, +b}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.tup{q, a, b}), ftup(c, q, F(c, a), F(c, b)), G(c, Cd.Val.tup{q, a, b}), gtup(c, q, G(c, a), G(c, b)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.tup{q, a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.tup{q, a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), htup(c, q, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, a, c), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, b, c)))
    case Cd.Val.fun{+d, +fn, +w}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.fun{d, fn, w}), ffun(c, d, fn, F(c, w)), G(c, Cd.Val.fun{d, fn, w}), gfun(c, d, fn, G(c, w)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.fun{d, fn, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.fun{d, fn, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hfun(c, d, fn, F(c, w), G(c, w), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, w, c)))
    case Cd.Val.exp{+fn, +w}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.exp{fn, w}), fexp(c, fn, F(c, w)), G(c, Cd.Val.exp{fn, w}), gexp(c, fn, G(c, w)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.exp{fn, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.exp{fn, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hexp(c, fn, F(c, w), G(c, w), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, w, c)))
    case Cd.Val.pap{+k, +d, +w}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.pap{k, d, w}), fpap(c, k, d, F(c, w)), G(c, Cd.Val.pap{k, d, w}), gpap(c, k, d, G(c, w)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.pap{k, d, w}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.pap{k, d, w}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hpap(c, k, d, F(c, w), G(c, w), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, w, c)))
    case Cd.Val.con{+a, +b}: rel_cast(R1, R2, Rel(c), F(c, Cd.Val.con{a, b}), fcon(c, F(c, a), F(c, b)), G(c, Cd.Val.con{a, b}), gcon(c, G(c, a), G(c, b)), Equal.cong(Cd.Val -> R1, R1, f => f(Cd.Val.con{a, b}), val.def_f(R1, F(c)), val.cata_step(~C, ~R1, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c), eF(c)), Equal.cong(Cd.Val -> R2, R2, f => f(Cd.Val.con{a, b}), val.def_f(R2, G(c)), val.cata_step(~C, ~R2, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c), eG(c)), hcon(c, F(c, a), G(c, a), F(c, b), G(c, b), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, a, c), val.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, b, c)))

def val.cata_one(~C: Data, ~R: Data, ~P: C -> R -> Type,
  ~f0: C -> Val.K0 -> R, ~ftup: C -> Bk.Quan -> R -> R -> R, ~ffun: C -> Bool -> Cd.Code -> R -> R,
  ~fexp: C -> Cd.Code -> R -> R, ~fpap: C -> List<&2, Word(8n)> -> Bool -> R -> R, ~fcon: C -> R -> R -> R,
  ~F: C -> Cd.Val -> R,
  ~eF: @+c: C -> {val.def_f(R, F(c)) == val.cata_step(~C, ~R, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c) : Cd.Val -> R},
  ~h0: @+c: C -> @+k: Val.K0 -> P(c, f0(c, k)),
  ~htup: @+c: C -> @+q: Bk.Quan -> @+x: R -> @+y: R -> P(c, x) -> P(c, y) -> P(c, ftup(c, q, x, y)),
  ~hfun: @+c: C -> @+d: Bool -> @+fn: Cd.Code -> @+x: R -> P(c, x) -> P(c, ffun(c, d, fn, x)),
  ~hexp: @+c: C -> @+fn: Cd.Code -> @+x: R -> P(c, x) -> P(c, fexp(c, fn, x)),
  ~hpap: @+c: C -> @+k: List<&2, Word(8n)> -> @+d: Bool -> @+x: R -> P(c, x) -> P(c, fpap(c, k, d, x)),
  ~hcon: @+c: C -> @+x: R -> @+y: R -> P(c, x) -> P(c, y) -> P(c, fcon(c, x, y)),
  v: Cd.Val, +c: C) -> P(c, F(c, v)):
  val.cata_drel(~C, ~R, ~Unit, ~(c0 => r => _ => P(c0, r)), ~f0, ~(_ => _ => Unit{}),
    ~ftup, ~(_ => _ => _ => _ => Unit{}), ~ffun, ~(_ => _ => _ => _ => Unit{}),
    ~fexp, ~(_ => _ => _ => Unit{}), ~fpap, ~(_ => _ => _ => _ => Unit{}),
    ~fcon, ~(_ => _ => _ => Unit{}), ~F, ~(_ => _ => Unit{}), ~eF, ~(_ => {==}), ~h0,
    ~(c0 => q => x => _ => y => _ => ih1 => ih2 => htup(c0, q, x, y, ih1, ih2)),
    ~(c0 => d => fn => x => _ => ih => hfun(c0, d, fn, x, ih)),
    ~(c0 => fn => x => _ => ih => hexp(c0, fn, x, ih)),
    ~(c0 => k => d => x => _ => ih => hpap(c0, k, d, x, ih)),
    ~(c0 => x => _ => y => _ => ih1 => ih2 => hcon(c0, x, y, ih1, ih2)), v, c)

def val.bool_imp(~C: Data,
  ~f0: C -> Val.K0 -> Bool, ~g0: C -> Val.K0 -> Bool,
  ~ftup: C -> Bk.Quan -> Bool -> Bool -> Bool, ~gtup: C -> Bk.Quan -> Bool -> Bool -> Bool,
  ~ffun: C -> Bool -> Cd.Code -> Bool -> Bool, ~gfun: C -> Bool -> Cd.Code -> Bool -> Bool,
  ~fexp: C -> Cd.Code -> Bool -> Bool, ~gexp: C -> Cd.Code -> Bool -> Bool,
  ~fpap: C -> List<&2, Word(8n)> -> Bool -> Bool -> Bool, ~gpap: C -> List<&2, Word(8n)> -> Bool -> Bool -> Bool,
  ~fcon: C -> Bool -> Bool -> Bool, ~gcon: C -> Bool -> Bool -> Bool,
  ~P: C -> Cd.Val -> Bool, ~Q: C -> Cd.Val -> Bool,
  ~eP: @+c: C -> {val.def_f(Bool, P(c)) == val.cata_step(~C, ~Bool, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~P, c) : Cd.Val -> Bool},
  ~eQ: @+c: C -> {val.def_f(Bool, Q(c)) == val.cata_step(~C, ~Bool, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~Q, c) : Cd.Val -> Bool},
  ~h0: @+c: C -> @+k: Val.K0 -> {f0(c, k) == True{} : Bool} -> {g0(c, k) == True{} : Bool},
  ~htup: @+c: C -> @+q: Bk.Quan -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> {ftup(c, q, x1, y1) == True{} : Bool} -> {gtup(c, q, x2, y2) == True{} : Bool},
  ~hfun: @+c: C -> @+d: Bool -> @+fn: Cd.Code -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {ffun(c, d, fn, x1) == True{} : Bool} -> {gfun(c, d, fn, x2) == True{} : Bool},
  ~hexp: @+c: C -> @+fn: Cd.Code -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {fexp(c, fn, x1) == True{} : Bool} -> {gexp(c, fn, x2) == True{} : Bool},
  ~hpap: @+c: C -> @+k: List<&2, Word(8n)> -> @+d: Bool -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {fpap(c, k, d, x1) == True{} : Bool} -> {gpap(c, k, d, x2) == True{} : Bool},
  ~hcon: @+c: C -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> {fcon(c, x1, y1) == True{} : Bool} -> {gcon(c, x2, y2) == True{} : Bool},
  v: Cd.Val, +c: C, h: {P(c, v) == True{} : Bool}) -> {Q(c, v) == True{} : Bool}:
  val.cata_drel(~C, ~Bool, ~Bool, ~(_ => a => b => {a == True{} : Bool} -> {b == True{} : Bool}),
    ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon,
    ~P, ~Q, ~eP, ~eQ, ~h0, ~htup, ~hfun, ~hexp, ~hpap, ~hcon, v, c)(h)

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
  \{Cd.Code.data: +x => +c0 => P.mask.f(Nat.is_eq(idx, 16n), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: +x => +k => +h0 => +m0 => P.mask.f(Nat.is_eq(idx, 17n), R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: +x => +k => +n => +h0 => +m0 => P.mask.f(Nat.is_eq(idx, 18n), R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: +x => +c0 => P.mask.f(Nat.is_eq(idx, 19n), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: +x => +y => P.mask.f(Nat.is_eq(idx, 20n), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}));
  \{Cd.Code.cut: +as => +c0 => P.mask.f(Nat.is_eq(idx, 21n), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: +x => +h0 => +m0 => P.mask.f(Nat.is_eq(idx, 22n), R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.f(Nat.is_eq(idx, 23n), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def Code.HitF(idx: Nat, -R: Type, f: Cd.Code -> R, G: Cd.Code -> R -> Type) -> Type:
  match idx:
    case 0n: @+x: Cd.Atom -> G(Cd.Code.ret{x}, f(Cd.Code.ret{x}))
    case 1n: @+v: Cd.Val -> G(Cd.Code.lit{v}, f(Cd.Code.lit{v}))
    case 2n: @+x: Cd.Atom -> G(Cd.Code.eval{x}, f(Cd.Code.eval{x}))
    case 3n: @+b: Bool -> @+fn: Cd.Atom -> @+x: Cd.Atom -> G(Cd.Code.app{b, fn, x}, f(Cd.Code.app{b, fn, x}))
    case 4n: @+t: Bool -> @+fn: Cd.Atom -> @+p: Cd.Atom -> G(Cd.Code.apply{t, fn, p}, f(Cd.Code.apply{t, fn, p}))
    case 5n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Cd.Atom> -> G(Cd.Code.call{k, as}, f(Cd.Code.call{k, as}))
    case 6n: @+k: List<&2, Word(8n)> -> G(Cd.Code.jump{k}, f(Cd.Code.jump{k}))
    case 7n: @+fn: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.push{fn, as, c0}, f(Cd.Code.push{fn, as, c0}))
    case 8n: @+q: Bk.Quan -> @+x: Cd.Atom -> @+y: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.tup{q, x, y, c0}, f(Cd.Code.tup{q, x, y, c0}))
    case 9n: @+x: Cd.Atom -> @+y: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.con{x, y, c0}, f(Cd.Code.con{x, y, c0}))
    case 10n: @+b: Bool -> @+fn: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.clo{b, fn, as, c0}, f(Cd.Code.clo{b, fn, as, c0}))
    case 11n: @+fn: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.exp{fn, as, c0}, f(Cd.Code.exp{fn, as, c0}))
    case 12n: @+k: List<&2, Word(8n)> -> @+b: Bool -> @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.pap{k, b, x, c0}, f(Cd.Code.pap{k, b, x, c0}))
    case 13n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.open{x, c0}, f(Cd.Code.open{x, c0}))
    case 14n: @+b: Bool -> @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.split{b, x, c0}, f(Cd.Code.split{b, x, c0}))
    case 15n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.unpair{x, c0}, f(Cd.Code.unpair{x, c0}))
    case 16n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.data{x, c0}, f(Cd.Code.data{x, c0}))
    case 17n: @+x: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+h0: Cd.Code -> @+m0: Cd.Code -> G(Cd.Code.mat{x, k, h0, m0}, f(Cd.Code.mat{x, k, h0, m0}))
    case 18n: @+x: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h0: Cd.Code -> @+m0: Cd.Code -> G(Cd.Code.case{x, k, n, h0, m0}, f(Cd.Code.case{x, k, n, h0, m0}))
    case 19n: @+x: Cd.Atom -> @+c0: Cd.Code -> G(Cd.Code.rfl{x, c0}, f(Cd.Code.rfl{x, c0}))
    case 20n: @+x: Cd.Atom -> @+y: Cd.Atom -> G(Cd.Code.min{x, y}, f(Cd.Code.min{x, y}))
    case 21n: @+as: List<&2, Cd.Atom> -> @+c0: Cd.Code -> G(Cd.Code.cut{as, c0}, f(Cd.Code.cut{as, c0}))
    case 22n: @+x: Cd.Atom -> @+h0: Cd.Code -> @+m0: Cd.Code -> G(Cd.Code.more{x, h0, m0}, f(Cd.Code.more{x, h0, m0}))
    case 23n: G(Cd.Code.stuck{}, f(Cd.Code.stuck{}))
    case _: Unit

def code.at.f(+idx: Nat, -R: Type, c: Cd.Code, -f: Cd.Code -> R, -d: Cd.Code -> R, -G: Cd.Code -> R -> Type,
  hd: @+x: Cd.Code -> G(x, d(x)),
  e: {code.mask_f(idx, R, f, d) == code.def_f(R, d) : Cd.Code -> R},
  hit: Code.HitF(idx, R, f, G)) -> G(c, f(c)):
  match c:
    case Cd.Code.ret{+x}: P.at.f(idx, 0n, R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}), r => G(Cd.Code.ret{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.ret{x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.ret{x}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x))
    case Cd.Code.lit{+v}: P.at.f(idx, 1n, R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}), r => G(Cd.Code.lit{v}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.lit{v}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.lit{v}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(v))
    case Cd.Code.eval{+x}: P.at.f(idx, 2n, R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}), r => G(Cd.Code.eval{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.eval{x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.eval{x}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x))
    case Cd.Code.app{+b, +fn, +x}: P.at.f(idx, 3n, R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}), r => G(Cd.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.app{b, fn, x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.app{b, fn, x}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(b, fn, x))
    case Cd.Code.apply{+t, +fn, +p}: P.at.f(idx, 4n, R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}), r => G(Cd.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.apply{t, fn, p}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.apply{t, fn, p}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(t, fn, p))
    case Cd.Code.call{+k, +as}: P.at.f(idx, 5n, R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}), r => G(Cd.Code.call{k, as}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.call{k, as}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.call{k, as}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(k, as))
    case Cd.Code.jump{+k}: P.at.f(idx, 6n, R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}), r => G(Cd.Code.jump{k}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.jump{k}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.jump{k}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(k))
    case Cd.Code.push{+fn, +as, +c0}: P.at.f(idx, 7n, R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}), r => G(Cd.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.push{fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.push{fn, as, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(fn, as, c0))
    case Cd.Code.tup{+q, +x, +y, +c0}: P.at.f(idx, 8n, R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}), r => G(Cd.Code.tup{q, x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.tup{q, x, y, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.tup{q, x, y, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(q, x, y, c0))
    case Cd.Code.con{+x, +y, +c0}: P.at.f(idx, 9n, R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}), r => G(Cd.Code.con{x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.con{x, y, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.con{x, y, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, y, c0))
    case Cd.Code.clo{+b, +fn, +as, +c0}: P.at.f(idx, 10n, R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}), r => G(Cd.Code.clo{b, fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.clo{b, fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.clo{b, fn, as, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(b, fn, as, c0))
    case Cd.Code.exp{+fn, +as, +c0}: P.at.f(idx, 11n, R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}), r => G(Cd.Code.exp{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.exp{fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.exp{fn, as, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(fn, as, c0))
    case Cd.Code.pap{+k, +b, +x, +c0}: P.at.f(idx, 12n, R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}), r => G(Cd.Code.pap{k, b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.pap{k, b, x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.pap{k, b, x, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(k, b, x, c0))
    case Cd.Code.open{+x, +c0}: P.at.f(idx, 13n, R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}), r => G(Cd.Code.open{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.open{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.open{x, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, c0))
    case Cd.Code.split{+b, +x, +c0}: P.at.f(idx, 14n, R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}), r => G(Cd.Code.split{b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.split{b, x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.split{b, x, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(b, x, c0))
    case Cd.Code.unpair{+x, +c0}: P.at.f(idx, 15n, R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}), r => G(Cd.Code.unpair{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.unpair{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.unpair{x, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, c0))
    case Cd.Code.data{+x, +c0}: P.at.f(idx, 16n, R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}), r => G(Cd.Code.data{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.data{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.data{x, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, c0))
    case Cd.Code.mat{+x, +k, +h0, +m0}: P.at.f(idx, 17n, R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}), r => G(Cd.Code.mat{x, k, h0, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.mat{x, k, h0, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.mat{x, k, h0, m0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, k, h0, m0))
    case Cd.Code.case{+x, +k, +n, +h0, +m0}: P.at.f(idx, 18n, R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}), r => G(Cd.Code.case{x, k, n, h0, m0}, r), n0 => Code.HitF(n0, R, f, G), hd(Cd.Code.case{x, k, n, h0, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.case{x, k, n, h0, m0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, k, n, h0, m0))
    case Cd.Code.rfl{+x, +c0}: P.at.f(idx, 19n, R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}), r => G(Cd.Code.rfl{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.rfl{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.rfl{x, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, c0))
    case Cd.Code.min{+x, +y}: P.at.f(idx, 20n, R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}), r => G(Cd.Code.min{x, y}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.min{x, y}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.min{x, y}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, y))
    case Cd.Code.cut{+as, +c0}: P.at.f(idx, 21n, R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}), r => G(Cd.Code.cut{as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.cut{as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.cut{as, c0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(as, c0))
    case Cd.Code.more{+x, +h0, +m0}: P.at.f(idx, 22n, R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}), r => G(Cd.Code.more{x, h0, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.more{x, h0, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.more{x, h0, m0}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h(x, h0, m0))
    case Cd.Code.stuck{}: P.at.f(idx, 23n, R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{}), r => G(Cd.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.stuck{}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.stuck{}), code.mask_f(idx, R, f, d), code.def_f(R, d), e), hit, h => h)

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
  \{Cd.Code.data: +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 16n), Nat.is_eq(i1, 16n)), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: +x => +k => +h0 => +m0 => P.mask.f(Bool.or(Nat.is_eq(i0, 17n), Nat.is_eq(i1, 17n)), R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: +x => +k => +n => +h0 => +m0 => P.mask.f(Bool.or(Nat.is_eq(i0, 18n), Nat.is_eq(i1, 18n)), R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: +x => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 19n), Nat.is_eq(i1, 19n)), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: +x => +y => P.mask.f(Bool.or(Nat.is_eq(i0, 20n), Nat.is_eq(i1, 20n)), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}));
  \{Cd.Code.cut: +as => +c0 => P.mask.f(Bool.or(Nat.is_eq(i0, 21n), Nat.is_eq(i1, 21n)), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: +x => +h0 => +m0 => P.mask.f(Bool.or(Nat.is_eq(i0, 22n), Nat.is_eq(i1, 22n)), R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.f(Bool.or(Nat.is_eq(i0, 23n), Nat.is_eq(i1, 23n)), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.at.f2(+i0: Nat, +i1: Nat, -R: Type, c: Cd.Code, -f: Cd.Code -> R, -d: Cd.Code -> R, -G: Cd.Code -> R -> Type,
  hd: @+x: Cd.Code -> G(x, d(x)),
  e: {code.mask_f2(i0, i1, R, f, d) == code.def_f(R, d) : Cd.Code -> R},
  h0: Code.HitF(i0, R, f, G), h1: Code.HitF(i1, R, f, G)) -> G(c, f(c)):
  match c:
    case Cd.Code.ret{+x}: P.at.f2(i0, i1, 0n, R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}), r => G(Cd.Code.ret{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.ret{x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.ret{x}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x))
    case Cd.Code.lit{+v}: P.at.f2(i0, i1, 1n, R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}), r => G(Cd.Code.lit{v}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.lit{v}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.lit{v}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(v))
    case Cd.Code.eval{+x}: P.at.f2(i0, i1, 2n, R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}), r => G(Cd.Code.eval{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.eval{x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.eval{x}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x))
    case Cd.Code.app{+b, +fn, +x}: P.at.f2(i0, i1, 3n, R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}), r => G(Cd.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.app{b, fn, x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.app{b, fn, x}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(b, fn, x))
    case Cd.Code.apply{+t, +fn, +p}: P.at.f2(i0, i1, 4n, R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}), r => G(Cd.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.apply{t, fn, p}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.apply{t, fn, p}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(t, fn, p))
    case Cd.Code.call{+k, +as}: P.at.f2(i0, i1, 5n, R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}), r => G(Cd.Code.call{k, as}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.call{k, as}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.call{k, as}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(k, as))
    case Cd.Code.jump{+k}: P.at.f2(i0, i1, 6n, R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}), r => G(Cd.Code.jump{k}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.jump{k}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.jump{k}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(k))
    case Cd.Code.push{+fn, +as, +c0}: P.at.f2(i0, i1, 7n, R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}), r => G(Cd.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.push{fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.push{fn, as, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(fn, as, c0))
    case Cd.Code.tup{+q, +x, +y, +c0}: P.at.f2(i0, i1, 8n, R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}), r => G(Cd.Code.tup{q, x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.tup{q, x, y, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.tup{q, x, y, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(q, x, y, c0))
    case Cd.Code.con{+x, +y, +c0}: P.at.f2(i0, i1, 9n, R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}), r => G(Cd.Code.con{x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.con{x, y, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.con{x, y, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, y, c0))
    case Cd.Code.clo{+b, +fn, +as, +c0}: P.at.f2(i0, i1, 10n, R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}), r => G(Cd.Code.clo{b, fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.clo{b, fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.clo{b, fn, as, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(b, fn, as, c0))
    case Cd.Code.exp{+fn, +as, +c0}: P.at.f2(i0, i1, 11n, R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}), r => G(Cd.Code.exp{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.exp{fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.exp{fn, as, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(fn, as, c0))
    case Cd.Code.pap{+k, +b, +x, +c0}: P.at.f2(i0, i1, 12n, R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}), r => G(Cd.Code.pap{k, b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.pap{k, b, x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.pap{k, b, x, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(k, b, x, c0))
    case Cd.Code.open{+x, +c0}: P.at.f2(i0, i1, 13n, R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}), r => G(Cd.Code.open{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.open{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.open{x, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, c0))
    case Cd.Code.split{+b, +x, +c0}: P.at.f2(i0, i1, 14n, R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}), r => G(Cd.Code.split{b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.split{b, x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.split{b, x, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(b, x, c0))
    case Cd.Code.unpair{+x, +c0}: P.at.f2(i0, i1, 15n, R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}), r => G(Cd.Code.unpair{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.unpair{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.unpair{x, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, c0))
    case Cd.Code.data{+x, +c0}: P.at.f2(i0, i1, 16n, R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}), r => G(Cd.Code.data{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.data{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.data{x, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, c0))
    case Cd.Code.mat{+x, +k, +h00, +m0}: P.at.f2(i0, i1, 17n, R, f(Cd.Code.mat{x, k, h00, m0}), d(Cd.Code.mat{x, k, h00, m0}), r => G(Cd.Code.mat{x, k, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.mat{x, k, h00, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.mat{x, k, h00, m0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, k, h00, m0))
    case Cd.Code.case{+x, +k, +n, +h00, +m0}: P.at.f2(i0, i1, 18n, R, f(Cd.Code.case{x, k, n, h00, m0}), d(Cd.Code.case{x, k, n, h00, m0}), r => G(Cd.Code.case{x, k, n, h00, m0}, r), n0 => Code.HitF(n0, R, f, G), hd(Cd.Code.case{x, k, n, h00, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.case{x, k, n, h00, m0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, k, n, h00, m0))
    case Cd.Code.rfl{+x, +c0}: P.at.f2(i0, i1, 19n, R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}), r => G(Cd.Code.rfl{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.rfl{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.rfl{x, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, c0))
    case Cd.Code.min{+x, +y}: P.at.f2(i0, i1, 20n, R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}), r => G(Cd.Code.min{x, y}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.min{x, y}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.min{x, y}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, y))
    case Cd.Code.cut{+as, +c0}: P.at.f2(i0, i1, 21n, R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}), r => G(Cd.Code.cut{as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.cut{as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.cut{as, c0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(as, c0))
    case Cd.Code.more{+x, +h00, +m0}: P.at.f2(i0, i1, 22n, R, f(Cd.Code.more{x, h00, m0}), d(Cd.Code.more{x, h00, m0}), r => G(Cd.Code.more{x, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.more{x, h00, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.more{x, h00, m0}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h(x, h00, m0))
    case Cd.Code.stuck{}: P.at.f2(i0, i1, 23n, R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{}), r => G(Cd.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.stuck{}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.stuck{}), code.mask_f2(i0, i1, R, f, d), code.def_f(R, d), e), h0, h1, h => h)

def code.at2(+i0: Nat, +i1: Nat, c: Cd.Code, -pr: Cd.Code -> Bool, -G: Cd.Code -> Type,
  +h: {pr(c) == True{} : Bool},
  e: {code.mask_f2(i0, i1, Bool, pr, _ => False{}) == code.def_f(Bool, _ => False{}) : Cd.Code -> Bool},
  h0: Code.HitF(i0, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u)),
  h1: Code.HitF(i1, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(c):
  code.at.f2(i0, i1, Bool, c, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, h0, h1)(h)

def code.at.m(+idx: Nat, -A: Data, c: Cd.Code, -pr: Cd.Code -> Maybe<&2, A>, -w: A, -G: Cd.Code -> Type,
  +h: {pr(c) == Some{w} : Maybe<&2, A>},
  e: {code.mask_f(idx, Maybe<&2, A>, pr, _ => None{}) == code.def_f(Maybe<&2, A>, _ => None{}) : Cd.Code -> Maybe<&2, A>},
  hit: Code.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(c):
  code.at.f(idx, Maybe<&2, A>, c, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

def code.at.m2(+i0: Nat, +i1: Nat, -A: Data, c: Cd.Code, -pr: Cd.Code -> Maybe<&2, A>, -w: A, -G: Cd.Code -> Type,
  +h: {pr(c) == Some{w} : Maybe<&2, A>},
  e: {code.mask_f2(i0, i1, Maybe<&2, A>, pr, _ => None{}) == code.def_f(Maybe<&2, A>, _ => None{}) : Cd.Code -> Maybe<&2, A>},
  h0: Code.HitF(i0, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u)),
  h1: Code.HitF(i1, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(c):
  code.at.f2(i0, i1, Maybe<&2, A>, c, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, h0, h1)(h)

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
  \{Cd.Code.data: +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 16n), R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}));
  \{Cd.Code.mat: +x => +k => +h0 => +m0 => P.mask.f(hit4(i0, i1, i2, i3, 17n), R, f(Cd.Code.mat{x, k, h0, m0}), d(Cd.Code.mat{x, k, h0, m0}));
  \{Cd.Code.case: +x => +k => +n => +h0 => +m0 => P.mask.f(hit4(i0, i1, i2, i3, 18n), R, f(Cd.Code.case{x, k, n, h0, m0}), d(Cd.Code.case{x, k, n, h0, m0}));
  \{Cd.Code.rfl: +x => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 19n), R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}));
  \{Cd.Code.min: +x => +y => P.mask.f(hit4(i0, i1, i2, i3, 20n), R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}));
  \{Cd.Code.cut: +as => +c0 => P.mask.f(hit4(i0, i1, i2, i3, 21n), R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}));
  \{Cd.Code.more: +x => +h0 => +m0 => P.mask.f(hit4(i0, i1, i2, i3, 22n), R, f(Cd.Code.more{x, h0, m0}), d(Cd.Code.more{x, h0, m0}));
  \{Cd.Code.stuck: P.mask.f(hit4(i0, i1, i2, i3, 23n), R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.at.f4(+i0: Nat, +i1: Nat, +i2: Nat, +i3: Nat, -R: Type, c: Cd.Code, -f: Cd.Code -> R, -d: Cd.Code -> R, -G: Cd.Code -> R -> Type,
  hd: @+x: Cd.Code -> G(x, d(x)),
  e: {code.mask_f4(i0, i1, i2, i3, R, f, d) == code.def_f(R, d) : Cd.Code -> R},
  h0: Code.HitF(i0, R, f, G), h1: Code.HitF(i1, R, f, G),
  h2: Code.HitF(i2, R, f, G), h3: Code.HitF(i3, R, f, G)) -> G(c, f(c)):
  match c:
    case Cd.Code.ret{+x}: at_f4(i0, i1, i2, i3, 0n, R, f(Cd.Code.ret{x}), d(Cd.Code.ret{x}), r => G(Cd.Code.ret{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.ret{x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.ret{x}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x))
    case Cd.Code.lit{+v}: at_f4(i0, i1, i2, i3, 1n, R, f(Cd.Code.lit{v}), d(Cd.Code.lit{v}), r => G(Cd.Code.lit{v}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.lit{v}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.lit{v}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(v))
    case Cd.Code.eval{+x}: at_f4(i0, i1, i2, i3, 2n, R, f(Cd.Code.eval{x}), d(Cd.Code.eval{x}), r => G(Cd.Code.eval{x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.eval{x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.eval{x}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x))
    case Cd.Code.app{+b, +fn, +x}: at_f4(i0, i1, i2, i3, 3n, R, f(Cd.Code.app{b, fn, x}), d(Cd.Code.app{b, fn, x}), r => G(Cd.Code.app{b, fn, x}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.app{b, fn, x}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.app{b, fn, x}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(b, fn, x))
    case Cd.Code.apply{+t, +fn, +p}: at_f4(i0, i1, i2, i3, 4n, R, f(Cd.Code.apply{t, fn, p}), d(Cd.Code.apply{t, fn, p}), r => G(Cd.Code.apply{t, fn, p}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.apply{t, fn, p}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.apply{t, fn, p}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(t, fn, p))
    case Cd.Code.call{+k, +as}: at_f4(i0, i1, i2, i3, 5n, R, f(Cd.Code.call{k, as}), d(Cd.Code.call{k, as}), r => G(Cd.Code.call{k, as}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.call{k, as}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.call{k, as}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(k, as))
    case Cd.Code.jump{+k}: at_f4(i0, i1, i2, i3, 6n, R, f(Cd.Code.jump{k}), d(Cd.Code.jump{k}), r => G(Cd.Code.jump{k}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.jump{k}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.jump{k}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(k))
    case Cd.Code.push{+fn, +as, +c0}: at_f4(i0, i1, i2, i3, 7n, R, f(Cd.Code.push{fn, as, c0}), d(Cd.Code.push{fn, as, c0}), r => G(Cd.Code.push{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.push{fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.push{fn, as, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(fn, as, c0))
    case Cd.Code.tup{+q, +x, +y, +c0}: at_f4(i0, i1, i2, i3, 8n, R, f(Cd.Code.tup{q, x, y, c0}), d(Cd.Code.tup{q, x, y, c0}), r => G(Cd.Code.tup{q, x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.tup{q, x, y, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.tup{q, x, y, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(q, x, y, c0))
    case Cd.Code.con{+x, +y, +c0}: at_f4(i0, i1, i2, i3, 9n, R, f(Cd.Code.con{x, y, c0}), d(Cd.Code.con{x, y, c0}), r => G(Cd.Code.con{x, y, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.con{x, y, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.con{x, y, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, y, c0))
    case Cd.Code.clo{+b, +fn, +as, +c0}: at_f4(i0, i1, i2, i3, 10n, R, f(Cd.Code.clo{b, fn, as, c0}), d(Cd.Code.clo{b, fn, as, c0}), r => G(Cd.Code.clo{b, fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.clo{b, fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.clo{b, fn, as, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(b, fn, as, c0))
    case Cd.Code.exp{+fn, +as, +c0}: at_f4(i0, i1, i2, i3, 11n, R, f(Cd.Code.exp{fn, as, c0}), d(Cd.Code.exp{fn, as, c0}), r => G(Cd.Code.exp{fn, as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.exp{fn, as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.exp{fn, as, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(fn, as, c0))
    case Cd.Code.pap{+k, +b, +x, +c0}: at_f4(i0, i1, i2, i3, 12n, R, f(Cd.Code.pap{k, b, x, c0}), d(Cd.Code.pap{k, b, x, c0}), r => G(Cd.Code.pap{k, b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.pap{k, b, x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.pap{k, b, x, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(k, b, x, c0))
    case Cd.Code.open{+x, +c0}: at_f4(i0, i1, i2, i3, 13n, R, f(Cd.Code.open{x, c0}), d(Cd.Code.open{x, c0}), r => G(Cd.Code.open{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.open{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.open{x, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.split{+b, +x, +c0}: at_f4(i0, i1, i2, i3, 14n, R, f(Cd.Code.split{b, x, c0}), d(Cd.Code.split{b, x, c0}), r => G(Cd.Code.split{b, x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.split{b, x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.split{b, x, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(b, x, c0))
    case Cd.Code.unpair{+x, +c0}: at_f4(i0, i1, i2, i3, 15n, R, f(Cd.Code.unpair{x, c0}), d(Cd.Code.unpair{x, c0}), r => G(Cd.Code.unpair{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.unpair{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.unpair{x, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.data{+x, +c0}: at_f4(i0, i1, i2, i3, 16n, R, f(Cd.Code.data{x, c0}), d(Cd.Code.data{x, c0}), r => G(Cd.Code.data{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.data{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.data{x, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.mat{+x, +k, +h00, +m0}: at_f4(i0, i1, i2, i3, 17n, R, f(Cd.Code.mat{x, k, h00, m0}), d(Cd.Code.mat{x, k, h00, m0}), r => G(Cd.Code.mat{x, k, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.mat{x, k, h00, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.mat{x, k, h00, m0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, k, h00, m0))
    case Cd.Code.case{+x, +k, +n, +h00, +m0}: at_f4(i0, i1, i2, i3, 18n, R, f(Cd.Code.case{x, k, n, h00, m0}), d(Cd.Code.case{x, k, n, h00, m0}), r => G(Cd.Code.case{x, k, n, h00, m0}, r), n0 => Code.HitF(n0, R, f, G), hd(Cd.Code.case{x, k, n, h00, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.case{x, k, n, h00, m0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, k, n, h00, m0))
    case Cd.Code.rfl{+x, +c0}: at_f4(i0, i1, i2, i3, 19n, R, f(Cd.Code.rfl{x, c0}), d(Cd.Code.rfl{x, c0}), r => G(Cd.Code.rfl{x, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.rfl{x, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.rfl{x, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, c0))
    case Cd.Code.min{+x, +y}: at_f4(i0, i1, i2, i3, 20n, R, f(Cd.Code.min{x, y}), d(Cd.Code.min{x, y}), r => G(Cd.Code.min{x, y}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.min{x, y}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.min{x, y}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, y))
    case Cd.Code.cut{+as, +c0}: at_f4(i0, i1, i2, i3, 21n, R, f(Cd.Code.cut{as, c0}), d(Cd.Code.cut{as, c0}), r => G(Cd.Code.cut{as, c0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.cut{as, c0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.cut{as, c0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(as, c0))
    case Cd.Code.more{+x, +h00, +m0}: at_f4(i0, i1, i2, i3, 22n, R, f(Cd.Code.more{x, h00, m0}), d(Cd.Code.more{x, h00, m0}), r => G(Cd.Code.more{x, h00, m0}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.more{x, h00, m0}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.more{x, h00, m0}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h(x, h00, m0))
    case Cd.Code.stuck{}: at_f4(i0, i1, i2, i3, 23n, R, f(Cd.Code.stuck{}), d(Cd.Code.stuck{}), r => G(Cd.Code.stuck{}, r), n => Code.HitF(n, R, f, G), hd(Cd.Code.stuck{}), Equal.cong(Cd.Code -> R, R, g => g(Cd.Code.stuck{}), code.mask_f4(i0, i1, i2, i3, R, f, d), code.def_f(R, d), e), h0, h1, h2, h3, h => h)

# 4-group child-shape view & parametric catamorphisms on Cd.Code (24 ctors)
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

def code.cata_step(~C: Data, ~R: Type,
  ~f0: C -> Code.K0 -> R,
  ~f1: C -> Code.K1 -> R -> R,
  ~f2: C -> Code.K2 -> R -> R -> R,
  ~fblk: C -> Code.Blk -> Cd.Code -> R -> R -> R,
  ~F: C -> Cd.Code -> R, +c: C) -> Cd.Code -> R:
  \{Cd.Code.ret: x => f0(c, CK0.ret{x});
  \{Cd.Code.lit: v => f0(c, CK0.lit{v});
  \{Cd.Code.eval: x => f0(c, CK0.eval{x});
  \{Cd.Code.app: b => fn => x => f0(c, CK0.app{b, fn, x});
  \{Cd.Code.apply: t => fn => p => f0(c, CK0.apply{t, fn, p});
  \{Cd.Code.call: k => as => f0(c, CK0.call{k, as});
  \{Cd.Code.jump: k => f0(c, CK0.jump{k});
  \{Cd.Code.push: +fn => as => d => fblk(c, CBlk.push{as}, fn, F(c, fn), F(c, d));
  \{Cd.Code.tup: q => x => y => d => f1(c, CK1.tup{q, x, y}, F(c, d));
  \{Cd.Code.con: x => y => d => f1(c, CK1.con{x, y}, F(c, d));
  \{Cd.Code.clo: b => +fn => as => d => fblk(c, CBlk.clo{b, as}, fn, F(c, fn), F(c, d));
  \{Cd.Code.exp: +fn => as => d => fblk(c, CBlk.exp{as}, fn, F(c, fn), F(c, d));
  \{Cd.Code.pap: k => b => x => d => f1(c, CK1.pap{k, b, x}, F(c, d));
  \{Cd.Code.open: x => d => f1(c, CK1.open{x}, F(c, d));
  \{Cd.Code.split: b => x => d => f1(c, CK1.split{b, x}, F(c, d));
  \{Cd.Code.unpair: x => d => f1(c, CK1.unpair{x}, F(c, d));
  \{Cd.Code.data: x => d => f1(c, CK1.data{x}, F(c, d));
  \{Cd.Code.mat: x => k => h => m => f2(c, CK2.mat{x, k}, F(c, h), F(c, m));
  \{Cd.Code.case: x => k => n => h => m => f2(c, CK2.case{x, k, n}, F(c, h), F(c, m));
  \{Cd.Code.rfl: x => d => f1(c, CK1.rfl{x}, F(c, d));
  \{Cd.Code.min: x => y => f0(c, CK0.min{x, y});
  \{Cd.Code.cut: as => d => f1(c, CK1.cut{as}, F(c, d));
  \{Cd.Code.more: x => h => m => f2(c, CK2.more{x}, F(c, h), F(c, m));
  \{Cd.Code.stuck: f0(c, CK0.stuck{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}

def code.cata_rel(~C: Data, ~R1: Type, ~R2: Type, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Code.K0 -> R1, ~g0: C -> Code.K0 -> R2,
  ~f1: C -> Code.K1 -> R1 -> R1, ~g1: C -> Code.K1 -> R2 -> R2,
  ~f2: C -> Code.K2 -> R1 -> R1 -> R1, ~g2: C -> Code.K2 -> R2 -> R2 -> R2,
  ~fblk: C -> Code.Blk -> Cd.Code -> R1 -> R1 -> R1, ~gblk: C -> Code.Blk -> Cd.Code -> R2 -> R2 -> R2,
  ~F: C -> Cd.Code -> R1, ~G: C -> Cd.Code -> R2,
  ~eF: @+c: C -> {code.def_f(R1, F(c)) == code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c) : Cd.Code -> R1},
  ~eG: @+c: C -> {code.def_f(R2, G(c)) == code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c) : Cd.Code -> R2},
  ~h0: @+c: C -> @+k: Code.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @-x1: R1 -> @-x2: R2 -> Rel(c, x1, x2) -> Rel(c, f1(c, k, x1), g1(c, k, x2)),
  ~h2: @+c: C -> @+k: Code.K2 -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, f2(c, k, x1, y1), g2(c, k, x2, y2)),
  ~hblk: @+c: C -> @+k: Code.Blk -> @+fn: Cd.Code -> @-x1: R1 -> @-x2: R2 -> @-y1: R1 -> @-y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, fblk(c, k, fn, x1, y1), gblk(c, k, fn, x2, y2)),
  cd: Cd.Code, +c: C) -> Rel(c, F(c, cd), G(c, cd)):
  match cd:
    case Cd.Code.ret{+x}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.ret{x}), f0(c, CK0.ret{x}), G(c, Cd.Code.ret{x}), g0(c, CK0.ret{x}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.ret{x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.ret{x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.ret{x}))
    case Cd.Code.lit{+v}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.lit{v}), f0(c, CK0.lit{v}), G(c, Cd.Code.lit{v}), g0(c, CK0.lit{v}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.lit{v}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.lit{v}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.lit{v}))
    case Cd.Code.eval{+x}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.eval{x}), f0(c, CK0.eval{x}), G(c, Cd.Code.eval{x}), g0(c, CK0.eval{x}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.eval{x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.eval{x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.eval{x}))
    case Cd.Code.app{+b, +fn, +x}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.app{b, fn, x}), f0(c, CK0.app{b, fn, x}), G(c, Cd.Code.app{b, fn, x}), g0(c, CK0.app{b, fn, x}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.app{b, fn, x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.app{b, fn, x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.app{b, fn, x}))
    case Cd.Code.apply{+t, +fn, +p}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.apply{t, fn, p}), f0(c, CK0.apply{t, fn, p}), G(c, Cd.Code.apply{t, fn, p}), g0(c, CK0.apply{t, fn, p}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.apply{t, fn, p}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.apply{t, fn, p}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.apply{t, fn, p}))
    case Cd.Code.call{+k, +as}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.call{k, as}), f0(c, CK0.call{k, as}), G(c, Cd.Code.call{k, as}), g0(c, CK0.call{k, as}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.call{k, as}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.call{k, as}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.call{k, as}))
    case Cd.Code.jump{+k}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.jump{k}), f0(c, CK0.jump{k}), G(c, Cd.Code.jump{k}), g0(c, CK0.jump{k}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.jump{k}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.jump{k}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.jump{k}))
    case Cd.Code.min{+x, +y}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.min{x, y}), f0(c, CK0.min{x, y}), G(c, Cd.Code.min{x, y}), g0(c, CK0.min{x, y}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.min{x, y}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.min{x, y}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.min{x, y}))
    case Cd.Code.stuck{}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.stuck{}), f0(c, CK0.stuck{}), G(c, Cd.Code.stuck{}), g0(c, CK0.stuck{}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.stuck{}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.stuck{}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.stuck{}))
    case Cd.Code.tup{+q, +x, +y, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.tup{q, x, y, d}), f1(c, CK1.tup{q, x, y}, F(c, d)), G(c, Cd.Code.tup{q, x, y, d}), g1(c, CK1.tup{q, x, y}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.tup{q, x, y, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.tup{q, x, y, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.tup{q, x, y}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.con{+x, +y, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.con{x, y, d}), f1(c, CK1.con{x, y}, F(c, d)), G(c, Cd.Code.con{x, y, d}), g1(c, CK1.con{x, y}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.con{x, y, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.con{x, y, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.con{x, y}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.pap{+k, +b, +x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.pap{k, b, x, d}), f1(c, CK1.pap{k, b, x}, F(c, d)), G(c, Cd.Code.pap{k, b, x, d}), g1(c, CK1.pap{k, b, x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.pap{k, b, x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.pap{k, b, x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.pap{k, b, x}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.open{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.open{x, d}), f1(c, CK1.open{x}, F(c, d)), G(c, Cd.Code.open{x, d}), g1(c, CK1.open{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.open{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.open{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.open{x}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.split{+b, +x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.split{b, x, d}), f1(c, CK1.split{b, x}, F(c, d)), G(c, Cd.Code.split{b, x, d}), g1(c, CK1.split{b, x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.split{b, x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.split{b, x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.split{b, x}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.unpair{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.unpair{x, d}), f1(c, CK1.unpair{x}, F(c, d)), G(c, Cd.Code.unpair{x, d}), g1(c, CK1.unpair{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.unpair{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.unpair{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.unpair{x}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.data{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.data{x, d}), f1(c, CK1.data{x}, F(c, d)), G(c, Cd.Code.data{x, d}), g1(c, CK1.data{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.data{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.data{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.data{x}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.rfl{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.rfl{x, d}), f1(c, CK1.rfl{x}, F(c, d)), G(c, Cd.Code.rfl{x, d}), g1(c, CK1.rfl{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.rfl{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.rfl{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.rfl{x}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.cut{+as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.cut{as, d}), f1(c, CK1.cut{as}, F(c, d)), G(c, Cd.Code.cut{as, d}), g1(c, CK1.cut{as}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.cut{as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.cut{as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.cut{as}, F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.mat{+x, +k, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.mat{x, k, h, m}), f2(c, CK2.mat{x, k}, F(c, h), F(c, m)), G(c, Cd.Code.mat{x, k, h, m}), g2(c, CK2.mat{x, k}, G(c, h), G(c, m)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.mat{x, k, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.mat{x, k, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h2(c, CK2.mat{x, k}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, m, c)))
    case Cd.Code.case{+x, +k, +n, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.case{x, k, n, h, m}), f2(c, CK2.case{x, k, n}, F(c, h), F(c, m)), G(c, Cd.Code.case{x, k, n, h, m}), g2(c, CK2.case{x, k, n}, G(c, h), G(c, m)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.case{x, k, n, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.case{x, k, n, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h2(c, CK2.case{x, k, n}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, m, c)))
    case Cd.Code.more{+x, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.more{x, h, m}), f2(c, CK2.more{x}, F(c, h), F(c, m)), G(c, Cd.Code.more{x, h, m}), g2(c, CK2.more{x}, G(c, h), G(c, m)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.more{x, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.more{x, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h2(c, CK2.more{x}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, h, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, m, c)))
    case Cd.Code.push{+fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.push{fn, as, d}), fblk(c, CBlk.push{as}, fn, F(c, fn), F(c, d)), G(c, Cd.Code.push{fn, as, d}), gblk(c, CBlk.push{as}, fn, G(c, fn), G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.push{fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.push{fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), hblk(c, CBlk.push{as}, fn, F(c, fn), G(c, fn), F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, fn, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.clo{+b, +fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.clo{b, fn, as, d}), fblk(c, CBlk.clo{b, as}, fn, F(c, fn), F(c, d)), G(c, Cd.Code.clo{b, fn, as, d}), gblk(c, CBlk.clo{b, as}, fn, G(c, fn), G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.clo{b, fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.clo{b, fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), hblk(c, CBlk.clo{b, as}, fn, F(c, fn), G(c, fn), F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, fn, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.exp{+fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.exp{fn, as, d}), fblk(c, CBlk.exp{as}, fn, F(c, fn), F(c, d)), G(c, Cd.Code.exp{fn, as, d}), gblk(c, CBlk.exp{as}, fn, G(c, fn), G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.exp{fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.exp{fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), hblk(c, CBlk.exp{as}, fn, F(c, fn), G(c, fn), F(c, d), G(c, d), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, fn, c), code.cata_rel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))

def code.cata_drel(~C: Data, ~R1: Data, ~R2: Data, ~Rel: C -> R1 -> R2 -> Type,
  ~f0: C -> Code.K0 -> R1, ~g0: C -> Code.K0 -> R2,
  ~f1: C -> Code.K1 -> R1 -> R1, ~g1: C -> Code.K1 -> R2 -> R2,
  ~f2: C -> Code.K2 -> R1 -> R1 -> R1, ~g2: C -> Code.K2 -> R2 -> R2 -> R2,
  ~fblk: C -> Code.Blk -> Cd.Code -> R1 -> R1 -> R1, ~gblk: C -> Code.Blk -> Cd.Code -> R2 -> R2 -> R2,
  ~F: C -> Cd.Code -> R1, ~G: C -> Cd.Code -> R2,
  ~eF: @+c: C -> {code.def_f(R1, F(c)) == code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c) : Cd.Code -> R1},
  ~eG: @+c: C -> {code.def_f(R2, G(c)) == code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c) : Cd.Code -> R2},
  ~h0: @+c: C -> @+k: Code.K0 -> Rel(c, f0(c, k), g0(c, k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @+x1: R1 -> @+x2: R2 -> Rel(c, x1, x2) -> Rel(c, f1(c, k, x1), g1(c, k, x2)),
  ~h2: @+c: C -> @+k: Code.K2 -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, f2(c, k, x1, y1), g2(c, k, x2, y2)),
  ~hblk: @+c: C -> @+k: Code.Blk -> @+fn: Cd.Code -> @+x1: R1 -> @+x2: R2 -> @+y1: R1 -> @+y2: R2 -> Rel(c, x1, x2) -> Rel(c, y1, y2) -> Rel(c, fblk(c, k, fn, x1, y1), gblk(c, k, fn, x2, y2)),
  cd: Cd.Code, +c: C) -> Rel(c, F(c, cd), G(c, cd)):
  match cd:
    case Cd.Code.ret{+x}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.ret{x}), f0(c, CK0.ret{x}), G(c, Cd.Code.ret{x}), g0(c, CK0.ret{x}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.ret{x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.ret{x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.ret{x}))
    case Cd.Code.lit{+v}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.lit{v}), f0(c, CK0.lit{v}), G(c, Cd.Code.lit{v}), g0(c, CK0.lit{v}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.lit{v}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.lit{v}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.lit{v}))
    case Cd.Code.eval{+x}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.eval{x}), f0(c, CK0.eval{x}), G(c, Cd.Code.eval{x}), g0(c, CK0.eval{x}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.eval{x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.eval{x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.eval{x}))
    case Cd.Code.app{+b, +fn, +x}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.app{b, fn, x}), f0(c, CK0.app{b, fn, x}), G(c, Cd.Code.app{b, fn, x}), g0(c, CK0.app{b, fn, x}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.app{b, fn, x}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.app{b, fn, x}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.app{b, fn, x}))
    case Cd.Code.apply{+t, +fn, +p}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.apply{t, fn, p}), f0(c, CK0.apply{t, fn, p}), G(c, Cd.Code.apply{t, fn, p}), g0(c, CK0.apply{t, fn, p}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.apply{t, fn, p}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.apply{t, fn, p}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.apply{t, fn, p}))
    case Cd.Code.call{+k, +as}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.call{k, as}), f0(c, CK0.call{k, as}), G(c, Cd.Code.call{k, as}), g0(c, CK0.call{k, as}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.call{k, as}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.call{k, as}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.call{k, as}))
    case Cd.Code.jump{+k}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.jump{k}), f0(c, CK0.jump{k}), G(c, Cd.Code.jump{k}), g0(c, CK0.jump{k}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.jump{k}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.jump{k}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.jump{k}))
    case Cd.Code.min{+x, +y}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.min{x, y}), f0(c, CK0.min{x, y}), G(c, Cd.Code.min{x, y}), g0(c, CK0.min{x, y}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.min{x, y}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.min{x, y}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.min{x, y}))
    case Cd.Code.stuck{}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.stuck{}), f0(c, CK0.stuck{}), G(c, Cd.Code.stuck{}), g0(c, CK0.stuck{}), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.stuck{}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.stuck{}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h0(c, CK0.stuck{}))
    case Cd.Code.tup{+q, +x, +y, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.tup{q, x, y, d}), f1(c, CK1.tup{q, x, y}, F(c, d)), G(c, Cd.Code.tup{q, x, y, d}), g1(c, CK1.tup{q, x, y}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.tup{q, x, y, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.tup{q, x, y, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.tup{q, x, y}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.con{+x, +y, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.con{x, y, d}), f1(c, CK1.con{x, y}, F(c, d)), G(c, Cd.Code.con{x, y, d}), g1(c, CK1.con{x, y}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.con{x, y, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.con{x, y, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.con{x, y}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.pap{+k, +b, +x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.pap{k, b, x, d}), f1(c, CK1.pap{k, b, x}, F(c, d)), G(c, Cd.Code.pap{k, b, x, d}), g1(c, CK1.pap{k, b, x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.pap{k, b, x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.pap{k, b, x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.pap{k, b, x}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.open{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.open{x, d}), f1(c, CK1.open{x}, F(c, d)), G(c, Cd.Code.open{x, d}), g1(c, CK1.open{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.open{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.open{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.open{x}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.split{+b, +x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.split{b, x, d}), f1(c, CK1.split{b, x}, F(c, d)), G(c, Cd.Code.split{b, x, d}), g1(c, CK1.split{b, x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.split{b, x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.split{b, x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.split{b, x}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.unpair{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.unpair{x, d}), f1(c, CK1.unpair{x}, F(c, d)), G(c, Cd.Code.unpair{x, d}), g1(c, CK1.unpair{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.unpair{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.unpair{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.unpair{x}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.data{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.data{x, d}), f1(c, CK1.data{x}, F(c, d)), G(c, Cd.Code.data{x, d}), g1(c, CK1.data{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.data{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.data{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.data{x}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.rfl{+x, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.rfl{x, d}), f1(c, CK1.rfl{x}, F(c, d)), G(c, Cd.Code.rfl{x, d}), g1(c, CK1.rfl{x}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.rfl{x, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.rfl{x, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.rfl{x}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.cut{+as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.cut{as, d}), f1(c, CK1.cut{as}, F(c, d)), G(c, Cd.Code.cut{as, d}), g1(c, CK1.cut{as}, G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.cut{as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.cut{as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h1(c, CK1.cut{as}, F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.mat{+x, +k, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.mat{x, k, h, m}), f2(c, CK2.mat{x, k}, F(c, h), F(c, m)), G(c, Cd.Code.mat{x, k, h, m}), g2(c, CK2.mat{x, k}, G(c, h), G(c, m)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.mat{x, k, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.mat{x, k, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h2(c, CK2.mat{x, k}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, m, c)))
    case Cd.Code.case{+x, +k, +n, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.case{x, k, n, h, m}), f2(c, CK2.case{x, k, n}, F(c, h), F(c, m)), G(c, Cd.Code.case{x, k, n, h, m}), g2(c, CK2.case{x, k, n}, G(c, h), G(c, m)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.case{x, k, n, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.case{x, k, n, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h2(c, CK2.case{x, k, n}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, m, c)))
    case Cd.Code.more{+x, +h, +m}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.more{x, h, m}), f2(c, CK2.more{x}, F(c, h), F(c, m)), G(c, Cd.Code.more{x, h, m}), g2(c, CK2.more{x}, G(c, h), G(c, m)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.more{x, h, m}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.more{x, h, m}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), h2(c, CK2.more{x}, F(c, h), G(c, h), F(c, m), G(c, m), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, h, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, m, c)))
    case Cd.Code.push{+fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.push{fn, as, d}), fblk(c, CBlk.push{as}, fn, F(c, fn), F(c, d)), G(c, Cd.Code.push{fn, as, d}), gblk(c, CBlk.push{as}, fn, G(c, fn), G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.push{fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.push{fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), hblk(c, CBlk.push{as}, fn, F(c, fn), G(c, fn), F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, fn, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.clo{+b, +fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.clo{b, fn, as, d}), fblk(c, CBlk.clo{b, as}, fn, F(c, fn), F(c, d)), G(c, Cd.Code.clo{b, fn, as, d}), gblk(c, CBlk.clo{b, as}, fn, G(c, fn), G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.clo{b, fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.clo{b, fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), hblk(c, CBlk.clo{b, as}, fn, F(c, fn), G(c, fn), F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, fn, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))
    case Cd.Code.exp{+fn, +as, +d}: rel_cast(R1, R2, Rel(c), F(c, Cd.Code.exp{fn, as, d}), fblk(c, CBlk.exp{as}, fn, F(c, fn), F(c, d)), G(c, Cd.Code.exp{fn, as, d}), gblk(c, CBlk.exp{as}, fn, G(c, fn), G(c, d)), Equal.cong(Cd.Code -> R1, R1, f => f(Cd.Code.exp{fn, as, d}), code.def_f(R1, F(c)), code.cata_step(~C, ~R1, ~f0, ~f1, ~f2, ~fblk, ~F, c), eF(c)), Equal.cong(Cd.Code -> R2, R2, f => f(Cd.Code.exp{fn, as, d}), code.def_f(R2, G(c)), code.cata_step(~C, ~R2, ~g0, ~g1, ~g2, ~gblk, ~G, c), eG(c)), hblk(c, CBlk.exp{as}, fn, F(c, fn), G(c, fn), F(c, d), G(c, d), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, fn, c), code.cata_drel(~C, ~R1, ~R2, ~Rel, ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0, ~h1, ~h2, ~hblk, d, c)))

def code.cata_eq(~C: Data, ~R: Type,
  ~f0: C -> Code.K0 -> R, ~g0: C -> Code.K0 -> R,
  ~f1: C -> Code.K1 -> R -> R, ~g1: C -> Code.K1 -> R -> R,
  ~f2: C -> Code.K2 -> R -> R -> R, ~g2: C -> Code.K2 -> R -> R -> R,
  ~fblk: C -> Code.Blk -> Cd.Code -> R -> R -> R, ~gblk: C -> Code.Blk -> Cd.Code -> R -> R -> R,
  ~F: C -> Cd.Code -> R, ~G: C -> Cd.Code -> R,
  ~eF: @+c: C -> {code.def_f(R, F(c)) == code.cata_step(~C, ~R, ~f0, ~f1, ~f2, ~fblk, ~F, c) : Cd.Code -> R},
  ~eG: @+c: C -> {code.def_f(R, G(c)) == code.cata_step(~C, ~R, ~g0, ~g1, ~g2, ~gblk, ~G, c) : Cd.Code -> R},
  ~h0: @+c: C -> @+k: Code.K0 -> {f0(c, k) == g0(c, k) : R},
  ~h1: @+c: C -> @+k: Code.K1 -> @-x: R -> {f1(c, k, x) == g1(c, k, x) : R},
  ~h2: @+c: C -> @+k: Code.K2 -> @-x: R -> @-y: R -> {f2(c, k, x, y) == g2(c, k, x, y) : R},
  ~hblk: @+c: C -> @+k: Code.Blk -> @+fn: Cd.Code -> @-x: R -> @-y: R -> {fblk(c, k, fn, x, y) == gblk(c, k, fn, x, y) : R},
  cd: Cd.Code, +c: C) -> {F(c, cd) == G(c, cd) : R}:
  code.cata_rel(~C, ~R, ~R, ~(_ => a => b => {a == b : R}), ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~F, ~G, ~eF, ~eG, ~h0,
    ~(c0 => k => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {f1(c0, k, _) == g1(c0, k, x2) : R}; h1(c0, k, x2))),
    ~(c0 => k => x1 => x2 => y1 => y2 => ex => ey => (%Equal.sym(R, x1, x2, ex) : {f2(c0, k, _, y1) == g2(c0, k, x2, y2) : R}; %Equal.sym(R, y1, y2, ey) : {f2(c0, k, x2, _) == g2(c0, k, x2, y2) : R}; h2(c0, k, x2, y2))),
    ~(c0 => k => fn => x1 => x2 => y1 => y2 => ex => ey => (%Equal.sym(R, x1, x2, ex) : {fblk(c0, k, fn, _, y1) == gblk(c0, k, fn, x2, y2) : R}; %Equal.sym(R, y1, y2, ey) : {fblk(c0, k, fn, x2, _) == gblk(c0, k, fn, x2, y2) : R}; hblk(c0, k, fn, x2, y2))),
    cd, c)

# Derived equality, Bool-implication & Data-invariant combinators
# ---------------------------------------------------------------

def val.cata_eq(~C: Data, ~R: Type,
  ~f0: C -> Val.K0 -> R, ~g0: C -> Val.K0 -> R,
  ~ftup: C -> Bk.Quan -> R -> R -> R, ~gtup: C -> Bk.Quan -> R -> R -> R,
  ~ffun: C -> Bool -> Cd.Code -> R -> R, ~gfun: C -> Bool -> Cd.Code -> R -> R,
  ~fexp: C -> Cd.Code -> R -> R, ~gexp: C -> Cd.Code -> R -> R,
  ~fpap: C -> List<&2, Word(8n)> -> Bool -> R -> R, ~gpap: C -> List<&2, Word(8n)> -> Bool -> R -> R,
  ~fcon: C -> R -> R -> R, ~gcon: C -> R -> R -> R,
  ~F: C -> Cd.Val -> R, ~G: C -> Cd.Val -> R,
  ~eF: @+c: C -> {val.def_f(R, F(c)) == val.cata_step(~C, ~R, ~f0, ~ftup, ~ffun, ~fexp, ~fpap, ~fcon, ~F, c) : Cd.Val -> R},
  ~eG: @+c: C -> {val.def_f(R, G(c)) == val.cata_step(~C, ~R, ~g0, ~gtup, ~gfun, ~gexp, ~gpap, ~gcon, ~G, c) : Cd.Val -> R},
  ~h0: @+c: C -> @+k: Val.K0 -> {f0(c, k) == g0(c, k) : R},
  ~htup: @+c: C -> @+q: Bk.Quan -> @-x: R -> @-y: R -> {ftup(c, q, x, y) == gtup(c, q, x, y) : R},
  ~hfun: @+c: C -> @+d: Bool -> @+fn: Cd.Code -> @-x: R -> {ffun(c, d, fn, x) == gfun(c, d, fn, x) : R},
  ~hexp: @+c: C -> @+fn: Cd.Code -> @-x: R -> {fexp(c, fn, x) == gexp(c, fn, x) : R},
  ~hpap: @+c: C -> @+k: List<&2, Word(8n)> -> @+d: Bool -> @-x: R -> {fpap(c, k, d, x) == gpap(c, k, d, x) : R},
  ~hcon: @+c: C -> @-x: R -> @-y: R -> {fcon(c, x, y) == gcon(c, x, y) : R},
  v: Cd.Val, +c: C) -> {F(c, v) == G(c, v) : R}:
  val.cata_rel(~C, ~R, ~R, ~(_ => a => b => {a == b : R}), ~f0, ~g0, ~ftup, ~gtup, ~ffun, ~gfun, ~fexp, ~gexp, ~fpap, ~gpap, ~fcon, ~gcon, ~F, ~G, ~eF, ~eG, ~h0,
    ~(c0 => q => x1 => x2 => y1 => y2 => ex => ey => (%Equal.sym(R, x1, x2, ex) : {ftup(c0, q, _, y1) == gtup(c0, q, x2, y2) : R}; %Equal.sym(R, y1, y2, ey) : {ftup(c0, q, x2, _) == gtup(c0, q, x2, y2) : R}; htup(c0, q, x2, y2))),
    ~(c0 => d => fn => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {ffun(c0, d, fn, _) == gfun(c0, d, fn, x2) : R}; hfun(c0, d, fn, x2))),
    ~(c0 => fn => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {fexp(c0, fn, _) == gexp(c0, fn, x2) : R}; hexp(c0, fn, x2))),
    ~(c0 => k => d => x1 => x2 => ex => (%Equal.sym(R, x1, x2, ex) : {fpap(c0, k, d, _) == gpap(c0, k, d, x2) : R}; hpap(c0, k, d, x2))),
    ~(c0 => x1 => x2 => y1 => y2 => ex => ey => (%Equal.sym(R, x1, x2, ex) : {fcon(c0, _, y1) == gcon(c0, x2, y2) : R}; %Equal.sym(R, y1, y2, ey) : {fcon(c0, x2, _) == gcon(c0, x2, y2) : R}; hcon(c0, x2, y2))),
    v, c)

def code.cata_one(~C: Data, ~R: Data, ~P: C -> R -> Type,
  ~f0: C -> Code.K0 -> R, ~f1: C -> Code.K1 -> R -> R, ~f2: C -> Code.K2 -> R -> R -> R,
  ~fblk: C -> Code.Blk -> Cd.Code -> R -> R -> R, ~F: C -> Cd.Code -> R,
  ~eF: @+c: C -> {code.def_f(R, F(c)) == code.cata_step(~C, ~R, ~f0, ~f1, ~f2, ~fblk, ~F, c) : Cd.Code -> R},
  ~h0: @+c: C -> @+k: Code.K0 -> P(c, f0(c, k)),
  ~h1: @+c: C -> @+k: Code.K1 -> @+x: R -> P(c, x) -> P(c, f1(c, k, x)),
  ~h2: @+c: C -> @+k: Code.K2 -> @+x: R -> @+y: R -> P(c, x) -> P(c, y) -> P(c, f2(c, k, x, y)),
  ~hblk: @+c: C -> @+k: Code.Blk -> @+fn: Cd.Code -> @+x: R -> @+y: R -> P(c, x) -> P(c, y) -> P(c, fblk(c, k, fn, x, y)),
  cd: Cd.Code, +c: C) -> P(c, F(c, cd)):
  code.cata_drel(~C, ~R, ~Unit, ~(c0 => r => _ => P(c0, r)), ~f0, ~(_ => _ => Unit{}), ~f1, ~(_ => _ => _ => Unit{}),
    ~f2, ~(_ => _ => _ => _ => Unit{}), ~fblk, ~(_ => _ => _ => _ => _ => Unit{}), ~F, ~(_ => _ => Unit{}),
    ~eF, ~(_ => {==}), ~h0, ~(c0 => k => x => _ => ih => h1(c0, k, x, ih)),
    ~(c0 => k => x => _ => y => _ => ih1 => ih2 => h2(c0, k, x, y, ih1, ih2)),
    ~(c0 => k => fn => x => _ => y => _ => ih1 => ih2 => hblk(c0, k, fn, x, y, ih1, ih2)), cd, c)

def p2_map(-A: Data, -B: Data, -A2: Data, -B2: Data, fa: A -> A2, fb: B -> B2, p: K.P2(A, B)) -> K.P2(A2, B2):
  (a, b) = p
  (fa(a), fb(b))

def p3_map(-A: Data, -B: Data, -D: Data, -A2: Data, -B2: Data, -D2: Data, fa: A -> A2, fb: B -> B2, fd: D -> D2, p: K.P2(A, K.P2(B, D))) -> K.P2(A2, K.P2(B2, D2)):
  (a, (b, d)) = p
  (fa(a), (fb(b), fd(d)))

# Data-level invariant implication on Cd.Code (for G.Calm, Under, Saves, Slim, Only, etc.)
def code.data_imp(~C: Data,
  ~f0: C -> Code.K0 -> Data, ~g0: C -> Code.K0 -> Data,
  ~fb: C -> Code.Blk -> Cd.Code -> Data, ~gb: C -> Code.Blk -> Cd.Code -> Data,
  ~P: C -> Cd.Code -> Data, ~Q: C -> Cd.Code -> Data,
  ~eP: @+c: C -> {code.def_f(Data, P(c)) == code.cata_step(~C, ~Data, ~f0, ~(_ => _ => x => x), ~(_ => _ => x => y => K.P2(x, y)), ~(c0 => k => fn => x => y => K.P2(fb(c0, k, fn), K.P2(x, y))), ~P, c) : Cd.Code -> Data},
  ~eQ: @+c: C -> {code.def_f(Data, Q(c)) == code.cata_step(~C, ~Data, ~g0, ~(_ => _ => x => x), ~(_ => _ => x => y => K.P2(x, y)), ~(c0 => k => fn => x => y => K.P2(gb(c0, k, fn), K.P2(x, y))), ~Q, c) : Cd.Code -> Data},
  ~h0: @+c: C -> @+k: Code.K0 -> f0(c, k) -> g0(c, k),
  ~hb: @+c: C -> @+k: Code.Blk -> @+fn: Cd.Code -> fb(c, k, fn) -> gb(c, k, fn),
  cd: Cd.Code, +c: C, h: P(c, cd)) -> Q(c, cd):
  code.cata_rel(~C, ~Data, ~Data, ~(_ => A => B => A -> B),
    ~f0, ~g0, ~(_ => _ => x => x), ~(_ => _ => x => x),
    ~(_ => _ => x => y => K.P2(x, y)), ~(_ => _ => x => y => K.P2(x, y)),
    ~(c0 => k => fn => x => y => K.P2(fb(c0, k, fn), K.P2(x, y))),
    ~(c0 => k => fn => x => y => K.P2(gb(c0, k, fn), K.P2(x, y))),
    ~P, ~Q, ~eP, ~eQ, ~h0,
    ~(_ => _ => _ => _ => ih => ih),
    ~(_ => _ => x1 => x2 => y1 => y2 => ih1 => ih2 => p => p2_map(x1, y1, x2, y2, ih1, ih2, p)),
    ~(c0 => k => fn => x1 => x2 => y1 => y2 => ih1 => ih2 => p => p3_map(fb(c0, k, fn), x1, y1, gb(c0, k, fn), x2, y2, a => hb(c0, k, fn, a), ih1, ih2, p)),
    cd, c)(h)

def code.bool_imp(~C: Data,
  ~f0: C -> Code.K0 -> Bool, ~g0: C -> Code.K0 -> Bool,
  ~f1: C -> Code.K1 -> Bool -> Bool, ~g1: C -> Code.K1 -> Bool -> Bool,
  ~f2: C -> Code.K2 -> Bool -> Bool -> Bool, ~g2: C -> Code.K2 -> Bool -> Bool -> Bool,
  ~fblk: C -> Code.Blk -> Cd.Code -> Bool -> Bool -> Bool, ~gblk: C -> Code.Blk -> Cd.Code -> Bool -> Bool -> Bool,
  ~P: C -> Cd.Code -> Bool, ~Q: C -> Cd.Code -> Bool,
  ~eP: @+c: C -> {code.def_f(Bool, P(c)) == code.cata_step(~C, ~Bool, ~f0, ~f1, ~f2, ~fblk, ~P, c) : Cd.Code -> Bool},
  ~eQ: @+c: C -> {code.def_f(Bool, Q(c)) == code.cata_step(~C, ~Bool, ~g0, ~g1, ~g2, ~gblk, ~Q, c) : Cd.Code -> Bool},
  ~h0: @+c: C -> @+k: Code.K0 -> {f0(c, k) == True{} : Bool} -> {g0(c, k) == True{} : Bool},
  ~h1: @+c: C -> @+k: Code.K1 -> @+x1: Bool -> @+x2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> {f1(c, k, x1) == True{} : Bool} -> {g1(c, k, x2) == True{} : Bool},
  ~h2: @+c: C -> @+k: Code.K2 -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> {f2(c, k, x1, y1) == True{} : Bool} -> {g2(c, k, x2, y2) == True{} : Bool},
  ~hblk: @+c: C -> @+k: Code.Blk -> @+fn: Cd.Code -> @+x1: Bool -> @+x2: Bool -> @+y1: Bool -> @+y2: Bool -> ({x1 == True{} : Bool} -> {x2 == True{} : Bool}) -> ({y1 == True{} : Bool} -> {y2 == True{} : Bool}) -> {fblk(c, k, fn, x1, y1) == True{} : Bool} -> {gblk(c, k, fn, x2, y2) == True{} : Bool},
  cd: Cd.Code, +c: C, h: {P(c, cd) == True{} : Bool}) -> {Q(c, cd) == True{} : Bool}:
  code.cata_drel(~C, ~Bool, ~Bool, ~(_ => a => b => {a == True{} : Bool} -> {b == True{} : Bool}),
    ~f0, ~g0, ~f1, ~g1, ~f2, ~g2, ~fblk, ~gblk, ~P, ~Q, ~eP, ~eQ, ~h0, ~h1, ~h2, ~hblk, cd, c)(h)

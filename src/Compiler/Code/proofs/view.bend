# Code proofs: structural views and eliminators for Code types
# ============================================================

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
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


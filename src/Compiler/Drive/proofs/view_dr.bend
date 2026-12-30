# Drive proofs: structural views and eliminators for Drive types
# ==============================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ../../../Shared/proofs/view_pick.bend as P

# Single-hit predicate dispatch on Dr.Node (16 constructors)
# 0:any 1:tup 2:row 3:ctor 4:norm 5:view 6:two 7:fun
# 8:pap 9:exp 10:part 11:rest 12:tail 13:open 14:prim 15:pick

def node.sees(-R: Type, -d: Dr.Node -> R) -> Dr.Node -> R -> Type:
  P.cases(Dr.Node -> R -> Type,
    \{Dr.Node.any: P.Mark(R, d(Dr.Node.any{})); \{Dr.Node.tup: q => a => b => P.Mark(R, d(Dr.Node.tup{q, a, b}));
    \{Dr.Node.row: as => P.Mark(R, d(Dr.Node.row{as})); \{Dr.Node.ctor: k => as => P.Mark(R, d(Dr.Node.ctor{k, as}));
    \{Dr.Node.norm: a => P.Mark(R, d(Dr.Node.norm{a})); \{Dr.Node.view: k => as => P.Mark(R, d(Dr.Node.view{k, as}));
    \{Dr.Node.two: l => a => b => P.Mark(R, d(Dr.Node.two{l, a, b})); \{Dr.Node.fun: d0 => f => vs => P.Mark(R, d(Dr.Node.fun{d0, f, vs}));
    \{Dr.Node.pap: k => d0 => p => P.Mark(R, d(Dr.Node.pap{k, d0, p})); \{Dr.Node.exp: f => vs => P.Mark(R, d(Dr.Node.exp{f, vs}));
    \{Dr.Node.part: x => fst => j => P.Mark(R, d(Dr.Node.part{x, fst, j})); \{Dr.Node.rest: x => i => P.Mark(R, d(Dr.Node.rest{x, i}));
    \{Dr.Node.tail: x => i => as => P.Mark(R, d(Dr.Node.tail{x, i, as})); \{Dr.Node.open: i => P.Mark(R, d(Dr.Node.open{i}));
    \{Dr.Node.prim: p => a => b => P.Mark(R, d(Dr.Node.prim{p, a, b})); \{Dr.Node.pick: r => a => b => x => y => P.Mark(R, d(Dr.Node.pick{r, a, b, x, y})); \{}}}}}}}}}}}}}}}}})

def node.no() -> Dr.Node -> Bool:
  \{Dr.Node.any: False{}; \{Dr.Node.tup: q => a => b => False{};
  \{Dr.Node.row: as => False{}; \{Dr.Node.ctor: k => as => False{};
  \{Dr.Node.norm: a => False{}; \{Dr.Node.view: k => as => False{};
  \{Dr.Node.two: l => a => b => False{}; \{Dr.Node.fun: d => f => vs => False{};
  \{Dr.Node.pap: k => d => p => False{}; \{Dr.Node.exp: f => vs => False{};
  \{Dr.Node.part: x => fst => j => False{}; \{Dr.Node.rest: x => i => False{};
  \{Dr.Node.tail: x => i => as => False{}; \{Dr.Node.open: i => False{};
  \{Dr.Node.prim: p => a => b => False{}; \{Dr.Node.pick: r => a => b => x => y => False{}; \{}}}}}}}}}}}}}}}}}

def node.mask(+idx: Nat, pr: Dr.Node -> Bool) -> Dr.Node -> Bool:
  \{Dr.Node.any: P.mask.b(Nat.is_eq(idx, 0n), pr(Dr.Node.any{}));
  \{Dr.Node.tup: q => a => b => P.mask.b(Nat.is_eq(idx, 1n), pr(Dr.Node.tup{q, a, b}));
  \{Dr.Node.row: as => P.mask.b(Nat.is_eq(idx, 2n), pr(Dr.Node.row{as}));
  \{Dr.Node.ctor: k => as => P.mask.b(Nat.is_eq(idx, 3n), pr(Dr.Node.ctor{k, as}));
  \{Dr.Node.norm: a => P.mask.b(Nat.is_eq(idx, 4n), pr(Dr.Node.norm{a}));
  \{Dr.Node.view: k => as => P.mask.b(Nat.is_eq(idx, 5n), pr(Dr.Node.view{k, as}));
  \{Dr.Node.two: l => a => b => P.mask.b(Nat.is_eq(idx, 6n), pr(Dr.Node.two{l, a, b}));
  \{Dr.Node.fun: d => f => vs => P.mask.b(Nat.is_eq(idx, 7n), pr(Dr.Node.fun{d, f, vs}));
  \{Dr.Node.pap: k => d => p => P.mask.b(Nat.is_eq(idx, 8n), pr(Dr.Node.pap{k, d, p}));
  \{Dr.Node.exp: f => vs => P.mask.b(Nat.is_eq(idx, 9n), pr(Dr.Node.exp{f, vs}));
  \{Dr.Node.part: x => fst => j => P.mask.b(Nat.is_eq(idx, 10n), pr(Dr.Node.part{x, fst, j}));
  \{Dr.Node.rest: x => i => P.mask.b(Nat.is_eq(idx, 11n), pr(Dr.Node.rest{x, i}));
  \{Dr.Node.tail: x => i => as => P.mask.b(Nat.is_eq(idx, 12n), pr(Dr.Node.tail{x, i, as}));
  \{Dr.Node.open: i => P.mask.b(Nat.is_eq(idx, 13n), pr(Dr.Node.open{i}));
  \{Dr.Node.prim: p => a => b => P.mask.b(Nat.is_eq(idx, 14n), pr(Dr.Node.prim{p, a, b}));
  \{Dr.Node.pick: r => a => b => x => y => P.mask.b(Nat.is_eq(idx, 15n), pr(Dr.Node.pick{r, a, b, x, y})); \{}}}}}}}}}}}}}}}}}

def Node.Hit(idx: Nat, -pr: Dr.Node -> Bool, -G: Dr.Node -> Type) -> Type:
  match idx:
    case 0n: {pr(Dr.Node.any{}) == True{} : Bool} -> G(Dr.Node.any{})
    case 1n: @+q: Bk.Quan -> @+a: Dr.Sym -> @+b: Dr.Sym -> {pr(Dr.Node.tup{q, a, b}) == True{} : Bool} -> G(Dr.Node.tup{q, a, b})
    case 2n: @+as: List<&2, Dr.Sym> -> {pr(Dr.Node.row{as}) == True{} : Bool} -> G(Dr.Node.row{as})
    case 3n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Dr.Sym> -> {pr(Dr.Node.ctor{k, as}) == True{} : Bool} -> G(Dr.Node.ctor{k, as})
    case 4n: @+a: Fl.Atom -> {pr(Dr.Node.norm{a}) == True{} : Bool} -> G(Dr.Node.norm{a})
    case 5n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Dr.Sym> -> {pr(Dr.Node.view{k, as}) == True{} : Bool} -> G(Dr.Node.view{k, as})
    case 6n: @+l: Dr.Sym -> @+a: Dr.Sym -> @+b: Dr.Sym -> {pr(Dr.Node.two{l, a, b}) == True{} : Bool} -> G(Dr.Node.two{l, a, b})
    case 7n: @+d: Bool -> @+f: Cd.Code -> @+vs: List<&2, Dr.Sym> -> {pr(Dr.Node.fun{d, f, vs}) == True{} : Bool} -> G(Dr.Node.fun{d, f, vs})
    case 8n: @+k: List<&2, Word(8n)> -> @+d: Bool -> @+p: Dr.Sym -> {pr(Dr.Node.pap{k, d, p}) == True{} : Bool} -> G(Dr.Node.pap{k, d, p})
    case 9n: @+f: Cd.Code -> @+vs: List<&2, Dr.Sym> -> {pr(Dr.Node.exp{f, vs}) == True{} : Bool} -> G(Dr.Node.exp{f, vs})
    case 10n: @+x: Dr.Sym -> @+fst: Bool -> @+j: Maybe<&2, Nat> -> {pr(Dr.Node.part{x, fst, j}) == True{} : Bool} -> G(Dr.Node.part{x, fst, j})
    case 11n: @+x: Dr.Sym -> @+i: Nat -> {pr(Dr.Node.rest{x, i}) == True{} : Bool} -> G(Dr.Node.rest{x, i})
    case 12n: @+x: Dr.Sym -> @+i: Nat -> @+as: List<&2, Dr.Sym> -> {pr(Dr.Node.tail{x, i, as}) == True{} : Bool} -> G(Dr.Node.tail{x, i, as})
    case 13n: @+i: Nat -> {pr(Dr.Node.open{i}) == True{} : Bool} -> G(Dr.Node.open{i})
    case 14n: @+p: Nt.Prim -> @+a: Dr.Sym -> @+b: Dr.Sym -> {pr(Dr.Node.prim{p, a, b}) == True{} : Bool} -> G(Dr.Node.prim{p, a, b})
    case 15n: @+r: Nt.Rel -> @+a: Dr.Sym -> @+b: Dr.Sym -> @+x: Dr.Sym -> @+y: Dr.Sym -> {pr(Dr.Node.pick{r, a, b, x, y}) == True{} : Bool} -> G(Dr.Node.pick{r, a, b, x, y})
    case _: Unit

def node.at(+idx: Nat, nd: Dr.Node, -pr: Dr.Node -> Bool, -G: Dr.Node -> Type,
  h: {pr(nd) == True{} : Bool},
  e: {node.sees(Bool, node.mask(idx, pr)) == node.sees(Bool, node.no()) : Dr.Node -> Bool -> Type},
  hit: Node.Hit(idx, pr, G)) -> G(nd):
  match nd:
    case Dr.Node.any{}:
      P.at.b(idx, 0n, pr(Dr.Node.any{}), G(Dr.Node.any{}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.any{}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(h0))
    case Dr.Node.tup{+q, +a, +b}:
      P.at.b(idx, 1n, pr(Dr.Node.tup{q, a, b}), G(Dr.Node.tup{q, a, b}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.tup{q, a, b}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(q, a, b, h0))
    case Dr.Node.row{+as}:
      P.at.b(idx, 2n, pr(Dr.Node.row{as}), G(Dr.Node.row{as}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.row{as}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(as, h0))
    case Dr.Node.ctor{+k, +as}:
      P.at.b(idx, 3n, pr(Dr.Node.ctor{k, as}), G(Dr.Node.ctor{k, as}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.ctor{k, as}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(k, as, h0))
    case Dr.Node.norm{+a}:
      P.at.b(idx, 4n, pr(Dr.Node.norm{a}), G(Dr.Node.norm{a}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.norm{a}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(a, h0))
    case Dr.Node.view{+k, +as}:
      P.at.b(idx, 5n, pr(Dr.Node.view{k, as}), G(Dr.Node.view{k, as}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.view{k, as}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(k, as, h0))
    case Dr.Node.two{+l, +a, +b}:
      P.at.b(idx, 6n, pr(Dr.Node.two{l, a, b}), G(Dr.Node.two{l, a, b}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.two{l, a, b}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(l, a, b, h0))
    case Dr.Node.fun{+d, +fn, +vs}:
      P.at.b(idx, 7n, pr(Dr.Node.fun{d, fn, vs}), G(Dr.Node.fun{d, fn, vs}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.fun{d, fn, vs}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(d, fn, vs, h0))
    case Dr.Node.pap{+k, +d, +p}:
      P.at.b(idx, 8n, pr(Dr.Node.pap{k, d, p}), G(Dr.Node.pap{k, d, p}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.pap{k, d, p}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(k, d, p, h0))
    case Dr.Node.exp{+fn, +vs}:
      P.at.b(idx, 9n, pr(Dr.Node.exp{fn, vs}), G(Dr.Node.exp{fn, vs}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.exp{fn, vs}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(fn, vs, h0))
    case Dr.Node.part{+x, +fst, +j}:
      P.at.b(idx, 10n, pr(Dr.Node.part{x, fst, j}), G(Dr.Node.part{x, fst, j}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.part{x, fst, j}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(x, fst, j, h0))
    case Dr.Node.rest{+x, +i}:
      P.at.b(idx, 11n, pr(Dr.Node.rest{x, i}), G(Dr.Node.rest{x, i}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.rest{x, i}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(x, i, h0))
    case Dr.Node.tail{+x, +i, +as}:
      P.at.b(idx, 12n, pr(Dr.Node.tail{x, i, as}), G(Dr.Node.tail{x, i, as}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.tail{x, i, as}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(x, i, as, h0))
    case Dr.Node.open{+i}:
      P.at.b(idx, 13n, pr(Dr.Node.open{i}), G(Dr.Node.open{i}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.open{i}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(i, h0))
    case Dr.Node.prim{+p, +a, +b}:
      P.at.b(idx, 14n, pr(Dr.Node.prim{p, a, b}), G(Dr.Node.prim{p, a, b}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.prim{p, a, b}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(p, a, b, h0))
    case Dr.Node.pick{+r, +a, +b, +x, +y}:
      P.at.b(idx, 15n, pr(Dr.Node.pick{r, a, b, x, y}), G(Dr.Node.pick{r, a, b, x, y}), n => Node.Hit(n, pr, G), h, P.point(Dr.Node, Bool, Dr.Node.pick{r, a, b, x, y}, node.sees(Bool, node.mask(idx, pr)), node.sees(Bool, node.no()), e, False{}, {==}), hit, f => h0 => f(r, a, b, x, y, h0))

# Single-hit predicate dispatch on Dr.Body (5 constructors)
# 0:fun 1:pap 2:args 3:frs 4:go

def body.sees(-pr: Dr.Body -> Bool) -> Dr.Body -> Bool -> Type:
  P.cases(Dr.Body -> Bool -> Type,
  \{Dr.Body.fun: f => vs => P.Mark(Bool, pr(Dr.Body.fun{f, vs}));
  \{Dr.Body.pap: k => d => p => P.Mark(Bool, pr(Dr.Body.pap{k, d, p}));
  \{Dr.Body.args: k => p => P.Mark(Bool, pr(Dr.Body.args{k, p}));
  \{Dr.Body.frs: fs => P.Mark(Bool, pr(Dr.Body.frs{fs}));
  \{Dr.Body.go: c => e => fs => n => P.Mark(Bool, pr(Dr.Body.go{c, e, fs, n})); \{}}}}}})

def body.no() -> Dr.Body -> Bool:
  \{Dr.Body.fun: f => vs => False{}; \{Dr.Body.pap: k => d => p => False{};
  \{Dr.Body.args: k => p => False{}; \{Dr.Body.frs: fs => False{};
  \{Dr.Body.go: c => e => fs => n => False{}; \{}}}}}}

def body.mask(+idx: Nat, pr: Dr.Body -> Bool) -> Dr.Body -> Bool:
  \{Dr.Body.fun: f => vs => P.mask.b(Nat.is_eq(idx, 0n), pr(Dr.Body.fun{f, vs}));
  \{Dr.Body.pap: k => d => p => P.mask.b(Nat.is_eq(idx, 1n), pr(Dr.Body.pap{k, d, p}));
  \{Dr.Body.args: k => p => P.mask.b(Nat.is_eq(idx, 2n), pr(Dr.Body.args{k, p}));
  \{Dr.Body.frs: fs => P.mask.b(Nat.is_eq(idx, 3n), pr(Dr.Body.frs{fs}));
  \{Dr.Body.go: c => e => fs => n => P.mask.b(Nat.is_eq(idx, 4n), pr(Dr.Body.go{c, e, fs, n})); \{}}}}}}

def Body.Hit(idx: Nat, -pr: Dr.Body -> Bool, -G: Dr.Body -> Type) -> Type:
  match idx:
    case 0n: @+f: Cd.Code -> @+vs: List<&2, Dr.Sym> -> {pr(Dr.Body.fun{f, vs}) == True{} : Bool} -> G(Dr.Body.fun{f, vs})
    case 1n: @+k: List<&2, Word(8n)> -> @+d: Bool -> @+p: Dr.Sym -> {pr(Dr.Body.pap{k, d, p}) == True{} : Bool} -> G(Dr.Body.pap{k, d, p})
    case 2n: @+k: List<&2, Word(8n)> -> @+p: Dr.Sym -> {pr(Dr.Body.args{k, p}) == True{} : Bool} -> G(Dr.Body.args{k, p})
    case 3n: @+fs: List<&2, Dr.Fr> -> {pr(Dr.Body.frs{fs}) == True{} : Bool} -> G(Dr.Body.frs{fs})
    case 4n: @+c: Cd.Code -> @+e: List<&2, Dr.Sym> -> @+fs: List<&2, Dr.Fr> -> @+n: Nat -> {pr(Dr.Body.go{c, e, fs, n}) == True{} : Bool} -> G(Dr.Body.go{c, e, fs, n})
    case _: Unit

def body.at(+idx: Nat, b: Dr.Body, -pr: Dr.Body -> Bool, -G: Dr.Body -> Type,
  h: {pr(b) == True{} : Bool},
  e: {body.sees(body.mask(idx, pr)) == body.sees(body.no()) : Dr.Body -> Bool -> Type},
  hit: Body.Hit(idx, pr, G)) -> G(b):
  match b:
    case Dr.Body.fun{+fn, +vs}:
      P.at.b(idx, 0n, pr(Dr.Body.fun{fn, vs}), G(Dr.Body.fun{fn, vs}), n => Body.Hit(n, pr, G), h, P.point(Dr.Body, Bool, Dr.Body.fun{fn, vs}, body.sees(body.mask(idx, pr)), body.sees(body.no()), e, False{}, {==}), hit, f => h0 => f(fn, vs, h0))
    case Dr.Body.pap{+k, +d, +p}:
      P.at.b(idx, 1n, pr(Dr.Body.pap{k, d, p}), G(Dr.Body.pap{k, d, p}), n => Body.Hit(n, pr, G), h, P.point(Dr.Body, Bool, Dr.Body.pap{k, d, p}, body.sees(body.mask(idx, pr)), body.sees(body.no()), e, False{}, {==}), hit, f => h0 => f(k, d, p, h0))
    case Dr.Body.args{+k, +p}:
      P.at.b(idx, 2n, pr(Dr.Body.args{k, p}), G(Dr.Body.args{k, p}), n => Body.Hit(n, pr, G), h, P.point(Dr.Body, Bool, Dr.Body.args{k, p}, body.sees(body.mask(idx, pr)), body.sees(body.no()), e, False{}, {==}), hit, f => h0 => f(k, p, h0))
    case Dr.Body.frs{+fs}:
      P.at.b(idx, 3n, pr(Dr.Body.frs{fs}), G(Dr.Body.frs{fs}), n => Body.Hit(n, pr, G), h, P.point(Dr.Body, Bool, Dr.Body.frs{fs}, body.sees(body.mask(idx, pr)), body.sees(body.no()), e, False{}, {==}), hit, f => h0 => f(fs, h0))
    case Dr.Body.go{+c, +e0, +fs, +n}:
      P.at.b(idx, 4n, pr(Dr.Body.go{c, e0, fs, n}), G(Dr.Body.go{c, e0, fs, n}), n0 => Body.Hit(n0, pr, G), h, P.point(Dr.Body, Bool, Dr.Body.go{c, e0, fs, n}, body.sees(body.mask(idx, pr)), body.sees(body.no()), e, False{}, {==}), hit, f => h0 => f(c, e0, fs, n, h0))

# Closure vs non-closure dispatch on Dr.Node (fun/pap/exp vs all other 13 constructors)

def node.def_f(-R: Type, d: Dr.Node -> R) -> Dr.Node -> R:
  \{Dr.Node.any: d(Dr.Node.any{}); \{Dr.Node.tup: q => a => b => d(Dr.Node.tup{q, a, b});
  \{Dr.Node.row: as => d(Dr.Node.row{as}); \{Dr.Node.ctor: k => as => d(Dr.Node.ctor{k, as});
  \{Dr.Node.norm: a => d(Dr.Node.norm{a}); \{Dr.Node.view: k => as => d(Dr.Node.view{k, as});
  \{Dr.Node.two: l => a => b => d(Dr.Node.two{l, a, b}); \{Dr.Node.fun: d0 => f => vs => d(Dr.Node.fun{d0, f, vs});
  \{Dr.Node.pap: k => d0 => p => d(Dr.Node.pap{k, d0, p}); \{Dr.Node.exp: f => vs => d(Dr.Node.exp{f, vs});
  \{Dr.Node.part: x => fst => j => d(Dr.Node.part{x, fst, j}); \{Dr.Node.rest: x => i => d(Dr.Node.rest{x, i});
  \{Dr.Node.tail: x => i => as => d(Dr.Node.tail{x, i, as}); \{Dr.Node.open: i => d(Dr.Node.open{i});
  \{Dr.Node.prim: p => a => b => d(Dr.Node.prim{p, a, b}); \{Dr.Node.pick: r => a => b => x => y => d(Dr.Node.pick{r, a, b, x, y}); \{}}}}}}}}}}}}}}}}}

def node.closure_mask(-R: Type, f: Dr.Node -> R, d: Dr.Node -> R) -> Dr.Node -> R:
  \{Dr.Node.any: f(Dr.Node.any{}); \{Dr.Node.tup: q => a => b => f(Dr.Node.tup{q, a, b});
  \{Dr.Node.row: as => f(Dr.Node.row{as}); \{Dr.Node.ctor: k => as => f(Dr.Node.ctor{k, as});
  \{Dr.Node.norm: a => f(Dr.Node.norm{a}); \{Dr.Node.view: k => as => f(Dr.Node.view{k, as});
  \{Dr.Node.two: l => a => b => f(Dr.Node.two{l, a, b}); \{Dr.Node.fun: d0 => fn => vs => d(Dr.Node.fun{d0, fn, vs});
  \{Dr.Node.pap: k => d0 => p => d(Dr.Node.pap{k, d0, p}); \{Dr.Node.exp: fn => vs => d(Dr.Node.exp{fn, vs});
  \{Dr.Node.part: x => fst => j => f(Dr.Node.part{x, fst, j}); \{Dr.Node.rest: x => i => f(Dr.Node.rest{x, i});
  \{Dr.Node.tail: x => i => as => f(Dr.Node.tail{x, i, as}); \{Dr.Node.open: i => f(Dr.Node.open{i});
  \{Dr.Node.prim: p => a => b => f(Dr.Node.prim{p, a, b}); \{Dr.Node.pick: r => a => b => x => y => f(Dr.Node.pick{r, a, b, x, y}); \{}}}}}}}}}}}}}}}}}

def node.closure_or(nd: Dr.Node, -R: Type, -f: Dr.Node -> R, -d: Dr.Node -> R, -G: Dr.Node -> R -> Type,
  hd: @+x: Dr.Node -> G(x, d(x)),
  e: {node.sees(R, node.closure_mask(R, f, d)) == node.sees(R, node.def_f(R, d)) : Dr.Node -> R -> Type},
  h_fun: @+d0: Bool -> @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> G(Dr.Node.fun{d0, fn, vs}, f(Dr.Node.fun{d0, fn, vs})),
  h_pap: @+k: List<&2, Word(8n)> -> @+d0: Bool -> @+p: Dr.Sym -> G(Dr.Node.pap{k, d0, p}, f(Dr.Node.pap{k, d0, p})),
  h_exp: @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> G(Dr.Node.exp{fn, vs}, f(Dr.Node.exp{fn, vs}))) -> G(nd, f(nd)):
  match nd:
    case Dr.Node.any{}:
      %Equal.sym(R, f(Dr.Node.any{}), d(Dr.Node.any{}), P.point(Dr.Node, R, Dr.Node.any{}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.any{}), {==})) : G(Dr.Node.any{}, _)
      hd(Dr.Node.any{})
    case Dr.Node.tup{+q, +a, +b}:
      %Equal.sym(R, f(Dr.Node.tup{q, a, b}), d(Dr.Node.tup{q, a, b}), P.point(Dr.Node, R, Dr.Node.tup{q, a, b}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.tup{q, a, b}), {==})) : G(Dr.Node.tup{q, a, b}, _)
      hd(Dr.Node.tup{q, a, b})
    case Dr.Node.row{+as}:
      %Equal.sym(R, f(Dr.Node.row{as}), d(Dr.Node.row{as}), P.point(Dr.Node, R, Dr.Node.row{as}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.row{as}), {==})) : G(Dr.Node.row{as}, _)
      hd(Dr.Node.row{as})
    case Dr.Node.ctor{+k, +as}:
      %Equal.sym(R, f(Dr.Node.ctor{k, as}), d(Dr.Node.ctor{k, as}), P.point(Dr.Node, R, Dr.Node.ctor{k, as}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.ctor{k, as}), {==})) : G(Dr.Node.ctor{k, as}, _)
      hd(Dr.Node.ctor{k, as})
    case Dr.Node.norm{+a}:
      %Equal.sym(R, f(Dr.Node.norm{a}), d(Dr.Node.norm{a}), P.point(Dr.Node, R, Dr.Node.norm{a}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.norm{a}), {==})) : G(Dr.Node.norm{a}, _)
      hd(Dr.Node.norm{a})
    case Dr.Node.view{+k, +as}:
      %Equal.sym(R, f(Dr.Node.view{k, as}), d(Dr.Node.view{k, as}), P.point(Dr.Node, R, Dr.Node.view{k, as}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.view{k, as}), {==})) : G(Dr.Node.view{k, as}, _)
      hd(Dr.Node.view{k, as})
    case Dr.Node.two{+l, +a, +b}:
      %Equal.sym(R, f(Dr.Node.two{l, a, b}), d(Dr.Node.two{l, a, b}), P.point(Dr.Node, R, Dr.Node.two{l, a, b}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.two{l, a, b}), {==})) : G(Dr.Node.two{l, a, b}, _)
      hd(Dr.Node.two{l, a, b})
    case Dr.Node.fun{+d0, +fn, +vs}:
      h_fun(d0, fn, vs)
    case Dr.Node.pap{+k, +d0, +p}:
      h_pap(k, d0, p)
    case Dr.Node.exp{+fn, +vs}:
      h_exp(fn, vs)
    case Dr.Node.part{+x, +fst, +j}:
      %Equal.sym(R, f(Dr.Node.part{x, fst, j}), d(Dr.Node.part{x, fst, j}), P.point(Dr.Node, R, Dr.Node.part{x, fst, j}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.part{x, fst, j}), {==})) : G(Dr.Node.part{x, fst, j}, _)
      hd(Dr.Node.part{x, fst, j})
    case Dr.Node.rest{+x, +i}:
      %Equal.sym(R, f(Dr.Node.rest{x, i}), d(Dr.Node.rest{x, i}), P.point(Dr.Node, R, Dr.Node.rest{x, i}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.rest{x, i}), {==})) : G(Dr.Node.rest{x, i}, _)
      hd(Dr.Node.rest{x, i})
    case Dr.Node.tail{+x, +i, +as}:
      %Equal.sym(R, f(Dr.Node.tail{x, i, as}), d(Dr.Node.tail{x, i, as}), P.point(Dr.Node, R, Dr.Node.tail{x, i, as}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.tail{x, i, as}), {==})) : G(Dr.Node.tail{x, i, as}, _)
      hd(Dr.Node.tail{x, i, as})
    case Dr.Node.open{+i}:
      %Equal.sym(R, f(Dr.Node.open{i}), d(Dr.Node.open{i}), P.point(Dr.Node, R, Dr.Node.open{i}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.open{i}), {==})) : G(Dr.Node.open{i}, _)
      hd(Dr.Node.open{i})
    case Dr.Node.prim{+p, +a, +b}:
      %Equal.sym(R, f(Dr.Node.prim{p, a, b}), d(Dr.Node.prim{p, a, b}), P.point(Dr.Node, R, Dr.Node.prim{p, a, b}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.prim{p, a, b}), {==})) : G(Dr.Node.prim{p, a, b}, _)
      hd(Dr.Node.prim{p, a, b})
    case Dr.Node.pick{+r, +a, +b, +x, +y}:
      %Equal.sym(R, f(Dr.Node.pick{r, a, b, x, y}), d(Dr.Node.pick{r, a, b, x, y}), P.point(Dr.Node, R, Dr.Node.pick{r, a, b, x, y}, node.sees(R, node.closure_mask(R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.pick{r, a, b, x, y}), {==})) : G(Dr.Node.pick{r, a, b, x, y}, _)
      hd(Dr.Node.pick{r, a, b, x, y})

# Single-hit functional dispatch on Dr.Node (16 constructors)
# 0:any 1:tup 2:row 3:ctor 4:norm 5:view 6:two 7:fun
# 8:pap 9:exp 10:part 11:rest 12:tail 13:open 14:prim 15:pick

def node.mask_f(+idx: Nat, -R: Type, f: Dr.Node -> R, d: Dr.Node -> R) -> Dr.Node -> R:
  \{Dr.Node.any: P.mask.f(Nat.is_eq(idx, 0n), R, f(Dr.Node.any{}), d(Dr.Node.any{}));
  \{Dr.Node.tup: +q => +a => +b => P.mask.f(Nat.is_eq(idx, 1n), R, f(Dr.Node.tup{q, a, b}), d(Dr.Node.tup{q, a, b}));
  \{Dr.Node.row: +as => P.mask.f(Nat.is_eq(idx, 2n), R, f(Dr.Node.row{as}), d(Dr.Node.row{as}));
  \{Dr.Node.ctor: +k => +as => P.mask.f(Nat.is_eq(idx, 3n), R, f(Dr.Node.ctor{k, as}), d(Dr.Node.ctor{k, as}));
  \{Dr.Node.norm: +a => P.mask.f(Nat.is_eq(idx, 4n), R, f(Dr.Node.norm{a}), d(Dr.Node.norm{a}));
  \{Dr.Node.view: +k => +as => P.mask.f(Nat.is_eq(idx, 5n), R, f(Dr.Node.view{k, as}), d(Dr.Node.view{k, as}));
  \{Dr.Node.two: +l => +a => +b => P.mask.f(Nat.is_eq(idx, 6n), R, f(Dr.Node.two{l, a, b}), d(Dr.Node.two{l, a, b}));
  \{Dr.Node.fun: +d0 => +fn => +vs => P.mask.f(Nat.is_eq(idx, 7n), R, f(Dr.Node.fun{d0, fn, vs}), d(Dr.Node.fun{d0, fn, vs}));
  \{Dr.Node.pap: +k => +d0 => +p => P.mask.f(Nat.is_eq(idx, 8n), R, f(Dr.Node.pap{k, d0, p}), d(Dr.Node.pap{k, d0, p}));
  \{Dr.Node.exp: +fn => +vs => P.mask.f(Nat.is_eq(idx, 9n), R, f(Dr.Node.exp{fn, vs}), d(Dr.Node.exp{fn, vs}));
  \{Dr.Node.part: +x => +fst => +j => P.mask.f(Nat.is_eq(idx, 10n), R, f(Dr.Node.part{x, fst, j}), d(Dr.Node.part{x, fst, j}));
  \{Dr.Node.rest: +x => +i => P.mask.f(Nat.is_eq(idx, 11n), R, f(Dr.Node.rest{x, i}), d(Dr.Node.rest{x, i}));
  \{Dr.Node.tail: +x => +i => +as => P.mask.f(Nat.is_eq(idx, 12n), R, f(Dr.Node.tail{x, i, as}), d(Dr.Node.tail{x, i, as}));
  \{Dr.Node.open: +i => P.mask.f(Nat.is_eq(idx, 13n), R, f(Dr.Node.open{i}), d(Dr.Node.open{i}));
  \{Dr.Node.prim: +p => +a => +b => P.mask.f(Nat.is_eq(idx, 14n), R, f(Dr.Node.prim{p, a, b}), d(Dr.Node.prim{p, a, b}));
  \{Dr.Node.pick: +r => +a => +b => +x => +y => P.mask.f(Nat.is_eq(idx, 15n), R, f(Dr.Node.pick{r, a, b, x, y}), d(Dr.Node.pick{r, a, b, x, y})); \{}}}}}}}}}}}}}}}}}

def Node.HitF(idx: Nat, -R: Type, f: Dr.Node -> R, G: Dr.Node -> R -> Type) -> Type:
  match idx:
    case 0n: G(Dr.Node.any{}, P.applied(Dr.Node, R, f, Dr.Node.any{}))
    case 1n: @+q: Bk.Quan -> @+a: Dr.Sym -> @+b: Dr.Sym -> G(Dr.Node.tup{q, a, b}, P.applied(Dr.Node, R, f, Dr.Node.tup{q, a, b}))
    case 2n: @+as: List<&2, Dr.Sym> -> G(Dr.Node.row{as}, P.applied(Dr.Node, R, f, Dr.Node.row{as}))
    case 3n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Dr.Sym> -> G(Dr.Node.ctor{k, as}, P.applied(Dr.Node, R, f, Dr.Node.ctor{k, as}))
    case 4n: @+a: Fl.Atom -> G(Dr.Node.norm{a}, P.applied(Dr.Node, R, f, Dr.Node.norm{a}))
    case 5n: @+k: List<&2, Word(8n)> -> @+as: List<&2, Dr.Sym> -> G(Dr.Node.view{k, as}, P.applied(Dr.Node, R, f, Dr.Node.view{k, as}))
    case 6n: @+l: Dr.Sym -> @+a: Dr.Sym -> @+b: Dr.Sym -> G(Dr.Node.two{l, a, b}, P.applied(Dr.Node, R, f, Dr.Node.two{l, a, b}))
    case 7n: @+d0: Bool -> @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> G(Dr.Node.fun{d0, fn, vs}, P.applied(Dr.Node, R, f, Dr.Node.fun{d0, fn, vs}))
    case 8n: @+k: List<&2, Word(8n)> -> @+d0: Bool -> @+p: Dr.Sym -> G(Dr.Node.pap{k, d0, p}, P.applied(Dr.Node, R, f, Dr.Node.pap{k, d0, p}))
    case 9n: @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> G(Dr.Node.exp{fn, vs}, P.applied(Dr.Node, R, f, Dr.Node.exp{fn, vs}))
    case 10n: @+x: Dr.Sym -> @+fst: Bool -> @+j: Maybe<&2, Nat> -> G(Dr.Node.part{x, fst, j}, P.applied(Dr.Node, R, f, Dr.Node.part{x, fst, j}))
    case 11n: @+x: Dr.Sym -> @+i: Nat -> G(Dr.Node.rest{x, i}, P.applied(Dr.Node, R, f, Dr.Node.rest{x, i}))
    case 12n: @+x: Dr.Sym -> @+i: Nat -> @+as: List<&2, Dr.Sym> -> G(Dr.Node.tail{x, i, as}, P.applied(Dr.Node, R, f, Dr.Node.tail{x, i, as}))
    case 13n: @+i: Nat -> G(Dr.Node.open{i}, P.applied(Dr.Node, R, f, Dr.Node.open{i}))
    case 14n: @+p: Nt.Prim -> @+a: Dr.Sym -> @+b: Dr.Sym -> G(Dr.Node.prim{p, a, b}, P.applied(Dr.Node, R, f, Dr.Node.prim{p, a, b}))
    case 15n: @+r: Nt.Rel -> @+a: Dr.Sym -> @+b: Dr.Sym -> @+x: Dr.Sym -> @+y: Dr.Sym -> G(Dr.Node.pick{r, a, b, x, y}, P.applied(Dr.Node, R, f, Dr.Node.pick{r, a, b, x, y}))
    case _: Unit

def node.at.f(+idx: Nat, -R: Type, nd: Dr.Node, -f: Dr.Node -> R, -d: Dr.Node -> R, -G: Dr.Node -> R -> Type,
  hd: @+x: Dr.Node -> G(x, d(x)),
  e: {node.sees(R, node.mask_f(idx, R, f, d)) == node.sees(R, node.def_f(R, d)) : Dr.Node -> R -> Type},
  hit: Node.HitF(idx, R, f, G)) -> G(nd, f(nd)):
  match nd:
    case Dr.Node.any{}: P.at.f(idx, 0n, R, f(Dr.Node.any{}), d(Dr.Node.any{}), r => G(Dr.Node.any{}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.any{}), P.point(Dr.Node, R, Dr.Node.any{}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.any{}), {==}), hit, h => h)
    case Dr.Node.tup{+q, +a, +b}: P.at.f(idx, 1n, R, f(Dr.Node.tup{q, a, b}), d(Dr.Node.tup{q, a, b}), r => G(Dr.Node.tup{q, a, b}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.tup{q, a, b}), P.point(Dr.Node, R, Dr.Node.tup{q, a, b}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.tup{q, a, b}), {==}), hit, h => h(q, a, b))
    case Dr.Node.row{+as}: P.at.f(idx, 2n, R, f(Dr.Node.row{as}), d(Dr.Node.row{as}), r => G(Dr.Node.row{as}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.row{as}), P.point(Dr.Node, R, Dr.Node.row{as}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.row{as}), {==}), hit, h => h(as))
    case Dr.Node.ctor{+k, +as}: P.at.f(idx, 3n, R, f(Dr.Node.ctor{k, as}), d(Dr.Node.ctor{k, as}), r => G(Dr.Node.ctor{k, as}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.ctor{k, as}), P.point(Dr.Node, R, Dr.Node.ctor{k, as}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.ctor{k, as}), {==}), hit, h => h(k, as))
    case Dr.Node.norm{+a}: P.at.f(idx, 4n, R, f(Dr.Node.norm{a}), d(Dr.Node.norm{a}), r => G(Dr.Node.norm{a}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.norm{a}), P.point(Dr.Node, R, Dr.Node.norm{a}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.norm{a}), {==}), hit, h => h(a))
    case Dr.Node.view{+k, +as}: P.at.f(idx, 5n, R, f(Dr.Node.view{k, as}), d(Dr.Node.view{k, as}), r => G(Dr.Node.view{k, as}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.view{k, as}), P.point(Dr.Node, R, Dr.Node.view{k, as}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.view{k, as}), {==}), hit, h => h(k, as))
    case Dr.Node.two{+l, +a, +b}: P.at.f(idx, 6n, R, f(Dr.Node.two{l, a, b}), d(Dr.Node.two{l, a, b}), r => G(Dr.Node.two{l, a, b}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.two{l, a, b}), P.point(Dr.Node, R, Dr.Node.two{l, a, b}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.two{l, a, b}), {==}), hit, h => h(l, a, b))
    case Dr.Node.fun{+d0, +fn, +vs}: P.at.f(idx, 7n, R, f(Dr.Node.fun{d0, fn, vs}), d(Dr.Node.fun{d0, fn, vs}), r => G(Dr.Node.fun{d0, fn, vs}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.fun{d0, fn, vs}), P.point(Dr.Node, R, Dr.Node.fun{d0, fn, vs}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.fun{d0, fn, vs}), {==}), hit, h => h(d0, fn, vs))
    case Dr.Node.pap{+k, +d0, +p}: P.at.f(idx, 8n, R, f(Dr.Node.pap{k, d0, p}), d(Dr.Node.pap{k, d0, p}), r => G(Dr.Node.pap{k, d0, p}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.pap{k, d0, p}), P.point(Dr.Node, R, Dr.Node.pap{k, d0, p}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.pap{k, d0, p}), {==}), hit, h => h(k, d0, p))
    case Dr.Node.exp{+fn, +vs}: P.at.f(idx, 9n, R, f(Dr.Node.exp{fn, vs}), d(Dr.Node.exp{fn, vs}), r => G(Dr.Node.exp{fn, vs}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.exp{fn, vs}), P.point(Dr.Node, R, Dr.Node.exp{fn, vs}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.exp{fn, vs}), {==}), hit, h => h(fn, vs))
    case Dr.Node.part{+x, +fst, +j}: P.at.f(idx, 10n, R, f(Dr.Node.part{x, fst, j}), d(Dr.Node.part{x, fst, j}), r => G(Dr.Node.part{x, fst, j}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.part{x, fst, j}), P.point(Dr.Node, R, Dr.Node.part{x, fst, j}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.part{x, fst, j}), {==}), hit, h => h(x, fst, j))
    case Dr.Node.rest{+x, +i}: P.at.f(idx, 11n, R, f(Dr.Node.rest{x, i}), d(Dr.Node.rest{x, i}), r => G(Dr.Node.rest{x, i}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.rest{x, i}), P.point(Dr.Node, R, Dr.Node.rest{x, i}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.rest{x, i}), {==}), hit, h => h(x, i))
    case Dr.Node.tail{+x, +i, +as}: P.at.f(idx, 12n, R, f(Dr.Node.tail{x, i, as}), d(Dr.Node.tail{x, i, as}), r => G(Dr.Node.tail{x, i, as}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.tail{x, i, as}), P.point(Dr.Node, R, Dr.Node.tail{x, i, as}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.tail{x, i, as}), {==}), hit, h => h(x, i, as))
    case Dr.Node.open{+i}: P.at.f(idx, 13n, R, f(Dr.Node.open{i}), d(Dr.Node.open{i}), r => G(Dr.Node.open{i}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.open{i}), P.point(Dr.Node, R, Dr.Node.open{i}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.open{i}), {==}), hit, h => h(i))
    case Dr.Node.prim{+p, +a, +b}: P.at.f(idx, 14n, R, f(Dr.Node.prim{p, a, b}), d(Dr.Node.prim{p, a, b}), r => G(Dr.Node.prim{p, a, b}, r), n => Node.HitF(n, R, f, G), hd(Dr.Node.prim{p, a, b}), P.point(Dr.Node, R, Dr.Node.prim{p, a, b}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.prim{p, a, b}), {==}), hit, h => h(p, a, b))
    case Dr.Node.pick{+r, +a, +b, +x, +y}: P.at.f(idx, 15n, R, f(Dr.Node.pick{r, a, b, x, y}), d(Dr.Node.pick{r, a, b, x, y}), r0 => G(Dr.Node.pick{r, a, b, x, y}, r0), n => Node.HitF(n, R, f, G), hd(Dr.Node.pick{r, a, b, x, y}), P.point(Dr.Node, R, Dr.Node.pick{r, a, b, x, y}, node.sees(R, node.mask_f(idx, R, f, d)), node.sees(R, node.def_f(R, d)), e, d(Dr.Node.pick{r, a, b, x, y}), {==}), hit, h => h(r, a, b, x, y))

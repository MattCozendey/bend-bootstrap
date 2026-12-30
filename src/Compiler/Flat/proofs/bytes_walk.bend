# flat/bytes: target-agnostic structural lemmas for By.Code.cost & By.Block.cost
# ==============================================================================
#
# Shared across all targets (WASM and SPIR-V):
#   1. ret.slim, ret.few, Calm (via Compiler/Code/proofs/view.bend)
#   2. block.elim: 5-case eliminator for By.Block.cost
#   3. Flat/Select/Env/Case structural helpers (At, Envs, Arm.*, Lets, Levels, lab.elim)
#   4. Cost arithmetic (Fun.cost, Hold.cost, Two) & SymMatch / EnvMatch / SymClass / Caps

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Levels/impl.bend as Lv
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Cv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Fv
import ../../Select/impl.bend as Sl
import ../impl.bend as Fa
import ./run_levels.bend as L
import ./bytes.bend as By

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def max.l(a: Nat, b: Nat) -> Le(a, Nat.max(a, b)):
  match a b:
    case 0n b: K.le.of_zero(b)
    case 1n+p 0n: K.le.refl(p)
    case 1n+p 1n+q: max.l(p, q)

def max.r(a: Nat, b: Nat) -> Le(b, Nat.max(a, b)):
  match a b:
    case 0n q: K.le.refl(q)
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: max.r(p, q)

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

# Ret & Calm helpers
# ------------------

def ret.slim(d: Cd.Code, e: By.Ok(By.Code.is_ret(d))) -> By.Slim(d):
  Cv.code.at(0n, d, x => By.Code.is_ret(x), x => By.Slim(x), e, {==}, +a => _ => {==})

def ret.few(d: Cd.Code, e: By.Ok(By.Code.is_ret(d))) -> Lt(By.Code.saves(d), 4n):
  Cv.code.at(0n, d, x => By.Code.is_ret(x), x => Lt(By.Code.saves(x), 4n), e, {==}, +a => _ => {==})

def Calm(late: Bool, m: Nat) -> Data:
  match late:
    case False{}: Unit
    case True{}: Lt(m, 4n)

def calm.few(late: Bool, -m: Nat, h: Lt(m, 4n)) -> Calm(late, m):
  match late:
    case False{}: Unit{}
    case True{}: h

def calm.le(late: Bool, +m: Nat, +q: Nat, h: Calm(late, m), g: Le(q, m)) -> Calm(late, q):
  match late:
    case False{}: Unit{}
    case True{}: K.le.lt(q, 4n, K.le.trans(1n+q, 1n+m, 4n, g, K.lt.le(m, 4n, h)))

def least.l(+a: Nat, +b: Nat, +c: Nat) -> Le(a, Nat.add(c, Nat.add(a, b))):
  Li.lin([a, b, c], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==})

def least.r(+a: Nat, +b: Nat, +c: Nat) -> Le(b, Nat.add(c, Nat.add(a, b))):
  Li.lin([a, b, c], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==})

def room(+r: Nat, few: Lt(r, 16n)) -> Le(Nat.add(r, 0n), 16n):
  %Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : Le(_, 16n)
  K.lt.weak(r, 16n, few)

# 5-case view of By.Block.cost
# ----------------------------

def block.elim(-P: Cd.Code -> Type, c: Cd.Code, +kn: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat,
  f_apply: @+q: Bool -> @+ff: Cd.Atom -> @+p: Cd.Atom -> P(Cd.Code.apply{q, ff, p}),
  f_app: @+q: Bool -> @+ff: Cd.Atom -> @+a: Cd.Atom -> P(Cd.Code.app{q, ff, a}),
  f_min: @+a: Cd.Atom -> @+b: Cd.Atom -> P(Cd.Code.min{a, b}),
  f_lists: @+a: Cd.Atom -> @+b: Cd.Atom -> @+a2: Cd.Atom -> @+b2: Cd.Atom -> @+as: List<&2, Cd.Atom> ->
    P(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.stuck{}}}}),
  f_any: @+d: Cd.Code -> {By.Block.cost(d, kn, nw, k, x, m, y) == By.Fun.cost(nw, x, m, y) : Nat} -> P(d)) -> P(c):
  match c:
    case Cd.Code.apply{+q, +ff, +p}: f_apply(q, ff, p)
    case Cd.Code.app{+q, +ff, +a}: f_app(q, ff, a)
    case Cd.Code.min{+a, +b}: f_min(a, b)
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.stuck{}}}}:
      f_lists(a, b, a2, b2, as)
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.ret{+p0}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.ret{p0}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.lit{+p0}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.lit{p0}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.eval{+p0}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.eval{p0}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.app{+p0, +p1, +p2}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.app{p0, p1, p2}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.apply{+p0, +p1, +p2}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.apply{p0, p1, p2}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.call{+p0, +p1}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.call{p0, p1}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.jump{+p0}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.jump{p0}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.push{+p0, +p1, +p2}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.push{p0, p1, p2}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.tup{+p0, +p1, +p2, +p3}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.tup{p0, p1, p2, p3}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.con{+p0, +p1, +p2}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.con{p0, p1, p2}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.clo{+p0, +p1, +p2, +p3}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.clo{p0, p1, p2, p3}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.exp{+p0, +p1, +p2}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.exp{p0, p1, p2}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.pap{+p0, +p1, +p2, +p3}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.pap{p0, p1, p2, p3}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.open{+p0, +p1}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.open{p0, p1}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.split{+p0, +p1, +p2}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.split{p0, p1, p2}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.unpair{+p0, +p1}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.unpair{p0, p1}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.data{+p0, +p1}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.data{p0, p1}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.mat{+p0, +p1, +p2, +p3}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.mat{p0, p1, p2, p3}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.case{+p0, +p1, +p2, +p3, +p4}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.case{p0, p1, p2, p3, p4}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.rfl{+p0, +p1}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.rfl{p0, p1}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.min{+p0, +p1}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.min{p0, p1}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.cut{+p0, +p1}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.cut{p0, p1}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.more{+p0, +p1, +p2}}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.more{p0, p1, p2}}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.ret{+p0}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.ret{p0}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.lit{+p0}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.lit{p0}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.eval{+p0}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.eval{p0}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.app{+p0, +p1, +p2}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.app{p0, p1, p2}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.apply{+p0, +p1, +p2}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.apply{p0, p1, p2}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.call{+p0, +p1}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.call{p0, p1}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.jump{+p0}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.jump{p0}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.push{+p0, +p1, +p2}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.push{p0, p1, p2}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.tup{+p0, +p1, +p2, +p3}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.tup{p0, p1, p2, p3}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.con{+p0, +p1, +p2}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.con{p0, p1, p2}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.clo{+p0, +p1, +p2, +p3}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.clo{p0, p1, p2, p3}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.exp{+p0, +p1, +p2}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.exp{p0, p1, p2}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.pap{+p0, +p1, +p2, +p3}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.pap{p0, p1, p2, p3}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.open{+p0, +p1}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.open{p0, p1}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.split{+p0, +p1, +p2}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.split{p0, p1, p2}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.unpair{+p0, +p1}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.unpair{p0, p1}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.data{+p0, +p1}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.data{p0, p1}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.mat{+p0, +p1, +p2, +p3}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.mat{p0, p1, p2, p3}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.case{+p0, +p1, +p2, +p3, +p4}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.case{p0, p1, p2, p3, p4}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.rfl{+p0, +p1}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.rfl{p0, p1}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.min{+p0, +p1}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.min{p0, p1}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.more{+p0, +p1, +p2}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.more{p0, p1, p2}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.stuck{}}}: f_any(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.stuck{}}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.ret{+p0}}: f_any(Cd.Code.con{a, b, Cd.Code.ret{p0}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.lit{+p0}}: f_any(Cd.Code.con{a, b, Cd.Code.lit{p0}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.eval{+p0}}: f_any(Cd.Code.con{a, b, Cd.Code.eval{p0}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.app{+p0, +p1, +p2}}: f_any(Cd.Code.con{a, b, Cd.Code.app{p0, p1, p2}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.apply{+p0, +p1, +p2}}: f_any(Cd.Code.con{a, b, Cd.Code.apply{p0, p1, p2}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.call{+p0, +p1}}: f_any(Cd.Code.con{a, b, Cd.Code.call{p0, p1}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.jump{+p0}}: f_any(Cd.Code.con{a, b, Cd.Code.jump{p0}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.push{+p0, +p1, +p2}}: f_any(Cd.Code.con{a, b, Cd.Code.push{p0, p1, p2}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.tup{+p0, +p1, +p2, +p3}}: f_any(Cd.Code.con{a, b, Cd.Code.tup{p0, p1, p2, p3}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.clo{+p0, +p1, +p2, +p3}}: f_any(Cd.Code.con{a, b, Cd.Code.clo{p0, p1, p2, p3}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.exp{+p0, +p1, +p2}}: f_any(Cd.Code.con{a, b, Cd.Code.exp{p0, p1, p2}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.pap{+p0, +p1, +p2, +p3}}: f_any(Cd.Code.con{a, b, Cd.Code.pap{p0, p1, p2, p3}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.open{+p0, +p1}}: f_any(Cd.Code.con{a, b, Cd.Code.open{p0, p1}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.split{+p0, +p1, +p2}}: f_any(Cd.Code.con{a, b, Cd.Code.split{p0, p1, p2}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.unpair{+p0, +p1}}: f_any(Cd.Code.con{a, b, Cd.Code.unpair{p0, p1}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.data{+p0, +p1}}: f_any(Cd.Code.con{a, b, Cd.Code.data{p0, p1}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.mat{+p0, +p1, +p2, +p3}}: f_any(Cd.Code.con{a, b, Cd.Code.mat{p0, p1, p2, p3}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.case{+p0, +p1, +p2, +p3, +p4}}: f_any(Cd.Code.con{a, b, Cd.Code.case{p0, p1, p2, p3, p4}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.rfl{+p0, +p1}}: f_any(Cd.Code.con{a, b, Cd.Code.rfl{p0, p1}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.min{+p0, +p1}}: f_any(Cd.Code.con{a, b, Cd.Code.min{p0, p1}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.cut{+p0, +p1}}: f_any(Cd.Code.con{a, b, Cd.Code.cut{p0, p1}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.more{+p0, +p1, +p2}}: f_any(Cd.Code.con{a, b, Cd.Code.more{p0, p1, p2}}, {==})
    case Cd.Code.con{+a, +b, Cd.Code.stuck{}}: f_any(Cd.Code.con{a, b, Cd.Code.stuck{}}, {==})
    case Cd.Code.ret{+p0}: f_any(Cd.Code.ret{p0}, {==})
    case Cd.Code.lit{+p0}: f_any(Cd.Code.lit{p0}, {==})
    case Cd.Code.eval{+p0}: f_any(Cd.Code.eval{p0}, {==})
    case Cd.Code.call{+p0, +p1}: f_any(Cd.Code.call{p0, p1}, {==})
    case Cd.Code.jump{+p0}: f_any(Cd.Code.jump{p0}, {==})
    case Cd.Code.push{+p0, +p1, +p2}: f_any(Cd.Code.push{p0, p1, p2}, {==})
    case Cd.Code.tup{+p0, +p1, +p2, +p3}: f_any(Cd.Code.tup{p0, p1, p2, p3}, {==})
    case Cd.Code.clo{+p0, +p1, +p2, +p3}: f_any(Cd.Code.clo{p0, p1, p2, p3}, {==})
    case Cd.Code.exp{+p0, +p1, +p2}: f_any(Cd.Code.exp{p0, p1, p2}, {==})
    case Cd.Code.pap{+p0, +p1, +p2, +p3}: f_any(Cd.Code.pap{p0, p1, p2, p3}, {==})
    case Cd.Code.open{+p0, +p1}: f_any(Cd.Code.open{p0, p1}, {==})
    case Cd.Code.split{+p0, +p1, +p2}: f_any(Cd.Code.split{p0, p1, p2}, {==})
    case Cd.Code.unpair{+p0, +p1}: f_any(Cd.Code.unpair{p0, p1}, {==})
    case Cd.Code.data{+p0, +p1}: f_any(Cd.Code.data{p0, p1}, {==})
    case Cd.Code.mat{+p0, +p1, +p2, +p3}: f_any(Cd.Code.mat{p0, p1, p2, p3}, {==})
    case Cd.Code.case{+p0, +p1, +p2, +p3, +p4}: f_any(Cd.Code.case{p0, p1, p2, p3, p4}, {==})
    case Cd.Code.rfl{+p0, +p1}: f_any(Cd.Code.rfl{p0, p1}, {==})
    case Cd.Code.cut{+p0, +p1}: f_any(Cd.Code.cut{p0, p1}, {==})
    case Cd.Code.more{+p0, +p1, +p2}: f_any(Cd.Code.more{p0, p1, p2}, {==})
    case Cd.Code.stuck{}: f_any(Cd.Code.stuck{}, {==})

# Flat, Select, Env, and Case structural helpers
# ----------------------------------------------

def Flat.c(r: Fa.Flat) -> Fl.Code:
  match r:
    case Fa.Flat{c, _, _}: c

def Flat.bs(r: Fa.Flat) -> List<&2, Fl.Block>:
  match r:
    case Fa.Flat{_, bs, _}: bs

def Gen.c(g: Sl.Gen) -> Nt.Ins:
  match g:
    case Sl.Gen{c, _}: c

def gen.with.c(g: Sl.Gen, +m: Nat, f: Nt.Ins -> Nt.Ins) -> {Gen.c(Sl.Gen.with(g, m, f)) == f(Gen.c(g)) : Nt.Ins}:
  match g:
    case Sl.Gen{_, _}: {==}

def gen.or.c(g: Sl.Gen, h: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> {Gen.c(Sl.Gen.or(g, h, f)) == f(Gen.c(g), Gen.c(h)) : Nt.Ins}:
  match g h:
    case Sl.Gen{_, _} Sl.Gen{_, _}: {==}

def gen.or3.c(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins) -> {Gen.c(Sl.Gen.or3(g, h, i, f)) == f(Gen.c(g), Gen.c(h), Gen.c(i)) : Nt.Ins}:
  match g h i:
    case Sl.Gen{_, _} Sl.Gen{_, _} Sl.Gen{_, _}: {==}

def atom.exps.len(+senv: Sl.Env, as: List<&2, Fl.Atom>) -> {List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, rest)), List.length(&2, Fl.Atom, rest), atom.exps.len(senv, rest))

def Env.n(env: Sl.Env) -> Nat:
  match env:
    case Sl.Env{n, _}: n

def At(n: Nat, es: List<&2, Nt.Exp>, i: Nat) -> Nt.Exp:
  Sl.Env.at(Sl.Env{n, es}, i)

def sub.self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: sub.self(p)

def sub.less(n: Nat, i: Nat, h: Lt(i, n)) -> {1n+Nat.sub(n, 1n+i) == Nat.sub(n, i) : Nat}:
  match n i:
    case 0n 0n: K.ff({1n+Nat.sub(0n, 1n) == Nat.sub(0n, 0n) : Nat}, h)
    case 0n 1n+(+ip): K.ff({1n+Nat.sub(0n, 2n+ip) == Nat.sub(0n, 1n+ip) : Nat}, h)
    case 1n+(+np) 0n:
      %Equal.sym(Nat, Nat.sub(np, 0n), np, K.sub.zero(np)) : {1n+_ == Nat.sub(1n+np, 0n) : Nat}
      {==}
    case 1n+np 1n+ip: sub.less(np, ip, h)

def at.new(+n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp) -> {At(1n+n, Con{e, es}, n) == e : Nt.Exp}:
  %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.self(n)) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == e : Nt.Exp}
  {==}

def at.old(+n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +i: Nat, h: Lt(i, n)) -> {At(1n+n, Con{e, es}, i) == At(n, es, i) : Nt.Exp}:
  %sub.less(n, i, h) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == At(n, es, i) : Nt.Exp}
  {==}

def env.snoc.at(env: Sl.Env, +e: Nt.Exp, +n: Nat, hn: {Env.n(env) == n : Nat}) -> {Sl.Env.at(Sl.Env.snoc(env, e), n) == e : Nt.Exp}:
  match env hn:
    case Sl.Env{+n0, +es} he:
      %Equal.sym(Nat, n0, n, he) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, Nat.sub(_, n))) == e : Nt.Exp}
      %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.self(n)) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == e : Nt.Exp}
      {==}

def env.snoc.n(env: Sl.Env, -e: Nt.Exp) -> {Env.n(Sl.Env.snoc(env, e)) == 1n+Env.n(env) : Nat}:
  match env:
    case Sl.Env{_, _}: {==}

def env.with.n(es: List<&2, Nt.Exp>, +env: Sl.Env) -> {Env.n(Sl.Env.with(es, env)) == Nat.add(List.length(&2, Nt.Exp, es), Env.n(env)) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{+e, +rest}:
      Equal.trans(Nat, Env.n(Sl.Env.with(rest, Sl.Env.snoc(env, e))),
        Nat.add(List.length(&2, Nt.Exp, rest), Env.n(Sl.Env.snoc(env, e))),
        1n+Nat.add(List.length(&2, Nt.Exp, rest), Env.n(env)),
        env.with.n(rest, Sl.Env.snoc(env, e)),
        Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, rest), Env.n(Sl.Env.snoc(env, e))),
          Nat.add(List.length(&2, Nt.Exp, rest), 1n+Env.n(env)),
          1n+Nat.add(List.length(&2, Nt.Exp, rest), Env.n(env)),
          Equal.cong(Nat, Nat, k => Nat.add(List.length(&2, Nt.Exp, rest), k), Env.n(Sl.Env.snoc(env, e)), 1n+Env.n(env), env.snoc.n(env, e)),
          K.add.succ(List.length(&2, Nt.Exp, rest), Env.n(env))))

def exp.loads.len(n: Nat, +l: Nat, +i: Nat) -> {List.length(&2, Nt.Exp, Sl.Exp.loads(n, l, i)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Exp, Sl.Exp.loads(p, l, 1n+i)), p, exp.loads.len(p, l, 1n+i))

def Envs(es0: List<&2, Nt.Exp>, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match es0:
    case Nil{}: es
    case Con{e, rest}: Envs(rest, Con{e, es})

def loads.with(r: Nat, +l: Nat, +i: Nat, +n: Nat, +es: List<&2, Nt.Exp>) ->
  {Sl.Env.with(Sl.Exp.loads(r, l, i), Sl.Env{n, es}) == Sl.Env{Nat.add(r, n), Envs(Sl.Exp.loads(r, l, i), es)} : Sl.Env}:
  match r:
    case 0n: {==}
    case 1n+(+q):
      %K.add.succ(q, n) : {Sl.Env.with(Sl.Exp.loads(q, l, 1n+i), Sl.Env{1n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, i}, es}}) == Sl.Env{_, Envs(Sl.Exp.loads(q, l, 1n+i), Con{Nt.Exp.load{Nt.Exp.loc{l}, i}, es})} : Sl.Env}
      loads.with(q, l, 1n+i, 1n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, i}, es})

def locs.with(r: Nat, +i: Nat, +n: Nat, +es: List<&2, Nt.Exp>) ->
  {Sl.Env.with(Sl.Exp.locs(r, i, Nil{}), Sl.Env{n, es}) == Sl.Env{Nat.add(r, n), Envs(Sl.Exp.locs(r, i, Nil{}), es)} : Sl.Env}:
  match r:
    case 0n: {==}
    case 1n+(+q):
      %K.add.succ(q, n) : {Sl.Env.with(Sl.Exp.locs(q, 1n+i, Nil{}), Sl.Env{1n+n, Con{Nt.Exp.loc{i}, es}}) == Sl.Env{_, Envs(Sl.Exp.locs(q, 1n+i, Nil{}), Con{Nt.Exp.loc{i}, es})} : Sl.Env}
      locs.with(q, 1n+i, 1n+n, Con{Nt.Exp.loc{i}, es})

def Arm.words(f: Sl.Fields, r: Nat, +l: Nat) -> List<&2, Nt.Exp>:
  match f:
    case Sl.Fields.load{}: Sl.Exp.loads(r, l, 0n)
    case Sl.Fields.let{}: Sl.Exp.locs(r, 1n+l, Nil{})

def Arm.es(f: Sl.Fields, r: Nat, +l: Nat, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  Envs(Arm.words(f, r, l), Con{Nt.Exp.loc{l}, es})

def Arm.l(f: Sl.Fields, r: Nat, l: Nat) -> Nat:
  match f:
    case Sl.Fields.load{}: 1n+l
    case Sl.Fields.let{}: Nat.add(r, 1n+l)

def Lets(f: Sl.Fields, n: Nat, r: Nat) -> Nat:
  match f:
    case Sl.Fields.load{}: 0n
    case Sl.Fields.let{}: By.Lets.cost(n, r)

def lets.cost(s: Nt.Special, +n: Nat, +r: Nat) -> {By.Fields.cost(s, n, r) == Lets(Sl.Fields.of(s), n, r) : Nat}:
  match s:
    case Nt.Special.none{}: {==}
    case Nt.Special.zero{}: {==}
    case Nt.Special.succ{}: {==}
    case Nt.Special.wnil{}: {==}
    case Nt.Special.wcon{}: {==}
    case Nt.Special.u32{}: {==}

def Tree.fields(t: Sl.Tree, f: Sl.Fields) -> Sl.Fields:
  match t:
    case Sl.Tree.none{}: f
    case Sl.Tree.node{}: Sl.Fields.let{}
    case Sl.Tree.leaf{}: Sl.Fields.let{}

def Arm.f(+j: List<&2, Word(8n)>, r: Nat) -> Sl.Fields:
  Tree.fields(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)))

def Levels(n: Nat, +i: Nat) -> List<&2, Fa.Sym>:
  match n:
    case 0n: Nil{}
    case 1n+p: Con{Fa.Sym.atom{Fl.Atom.loc{i}}, Levels(p, 1n+i)}

def levels.is(n: Nat, +i: Nat, +env: Fa.Env()) -> {Fa.Env.levels(n, i, env) == L.pushes(Fa.Sym, Levels(n, i), env) : Fa.Env()}:
  match n:
    case 0n: {==}
    case 1n+(+p): levels.is(p, 1n+i, Fa.Env.level(env, i))

def Val.is_lab(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.lab{_}: True{}
    case _: False{}

def lab.elim(-P: Fl.Val -> Data, v: Fl.Val, h: {Val.is_lab(v) == True{} : Bool}, f: @+q: List<&2, Word(8n)> -> P(Fl.Val.lab{q})) -> P(v):
  Fv.val.at(0n, v, x => Val.is_lab(x), P, h, {==}, +q => _ => f(q))

# Cost arithmetic helpers
# -----------------------

def fun.words.eq(q: Bool) -> {Sl.Fun.words(q) == By.Fun.words(q) : Nat}:
  match q:
    case False{}: {==}
    case True{}: {==}

def fun.words.le4(q: Bool) -> Le(Sl.Fun.words(q), 4n):
  match q:
    case False{}: {==}
    case True{}: {==}

def two.ge(q: Bool, +a: Nat, +b: Nat, ha: Le(a, b)) -> Le(a, By.Two(q, a, b)):
  match q:
    case False{}: K.le.refl(a)
    case True{}: ha

def le.sub.add(a: Nat, b: Nat) -> Le(a, Nat.add(Nat.sub(a, b), b)):
  match a b:
    case 0n _: K.le.of_zero(Nat.add(0n, b))
    case 1n+(+p) 0n:
      Li.lin([p], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, {==}, {==})
    case 1n+(+p) 1n+(+q):
      Li.lin([p, Nat.sub(p, q), q], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, {==}, (le.sub.add(p, q), {==}))

def fun.cost.x1(+nw: Nat, +x1: Nat, +x2: Nat, +x3: Nat) -> Le(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x1)), By.Fun.cost(nw, x1, x2, x3)):
  max.l(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x1)),
    Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), x2)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, nw), x3)), 5000n)))

def fun.cost.x3(+nw: Nat, +x1: Nat, +x2: Nat, +x3: Nat) -> Le(x3, Nat.add(By.Fun.cost(nw, x1, x2, x3), 5000n)):
  +a = Nat.add(61n, Nat.add(Nat.mul(2n, nw), x3))
  +m2 = Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), x2)), 123n), Nat.sub(a, 5000n))
  +hsub : Le(Nat.sub(a, 5000n), By.Fun.cost(nw, x1, x2, x3)) =
    K.le.trans(Nat.sub(a, 5000n), m2, By.Fun.cost(nw, x1, x2, x3),
      max.r(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), x2)), 123n), Nat.sub(a, 5000n)),
      max.r(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x1)), m2))
  Li.lin([nw, x3, Nat.sub(a, 5000n), By.Fun.cost(nw, x1, x2, x3)],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{61n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5000n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
    Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{5000n}}, {==}, (le.sub.add(a, 5000n), (hsub, {==})))

def hold.cost.eq(cnt: Nat, +r: Nat, +o: Nat, +xs: List<&2, By.Know>, +b: Nat, f: By.Know -> Bool -> Nat, +late: Bool) ->
  {Bool.pick(Nat, Nat.is_eq(cnt, 0n), Nat.add(b, f(By.Know.imm{}, late)),
     Nat.add(Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, r), o)), By.Caps.cost(xs, r, o)), Nat.add(b, f(By.Know.loc(r), True{})))) ==
   Nat.add(By.Hold.cost(cnt, r, o, xs), Nat.add(b, f(By.Hold.know(cnt, r), By.Hold.late(cnt, late)))) : Nat}:
  match cnt:
    case 0n: {==}
    case 1n+_: {==}

# SymMatch, EnvMatch, SymClass, and Caps matching
# -----------------------------------------------

def Val.is_nil(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nil{}: True{}
    case _: False{}

def nil.elim(-P: Fl.Val -> Data, v: Fl.Val, h: {Val.is_nil(v) == True{} : Bool}, f: P(Fl.Val.nil{})) -> P(v):
  Fv.val.at(11n, v, x => Val.is_nil(x), P, h, {==}, _ => f)

def SymMatch(k: By.Know, s: Fa.Sym) -> Data:
  match k s:
    case By.Know.at{w} Fa.Sym.atom{Fl.Atom.loc{_}}: Le(2n, w)
    case By.Know.list{a, b} Fa.Sym.list{_, x, y}: K.P2(SymMatch(a, x), SymMatch(b, y))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{v}}: {Val.is_lab(v) == True{} : Bool}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{v}}: {Val.is_nil(v) == True{} : Bool}
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{_}}: Unit
    case _ _: Empty

type SymClass is Data:
  SymClass.at{w: Nat, l: Nat, hw: Le(2n, w)}
  SymClass.list{k1: By.Know, k2: By.Know, l: Nat, s1: Fa.Sym, s2: Fa.Sym, h1: SymMatch(k1, s1), h2: SymMatch(k2, s2)}
  SymClass.lab{j: List<&2, Word(8n)>}
  SymClass.nil{}
  SymClass.imm{v: Fl.Val}

def SymClass.k(c: SymClass) -> By.Know:
  match c:
    case SymClass.at{w, _, _}: By.Know.at{w}
    case SymClass.list{k1, k2, _, _, _, _, _}: By.Know.list{k1, k2}
    case SymClass.lab{_}: By.Know.lab{}
    case SymClass.nil{}: By.Know.nil{}
    case SymClass.imm{_}: By.Know.imm{}

def SymClass.s(c: SymClass) -> Fa.Sym:
  match c:
    case SymClass.at{_, l, _}: Fa.Sym.atom{Fl.Atom.loc{l}}
    case SymClass.list{_, _, l, s1, s2, _, _}: Fa.Sym.list{l, s1, s2}
    case SymClass.lab{j}: Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}
    case SymClass.nil{}: Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}
    case SymClass.imm{v}: Fa.Sym.atom{Fl.Atom.imm{v}}

def SymEq(+k: By.Know, +s: Fa.Sym) -> Data:
  Sigma<&2, &2, SymClass, c => K.P2({k == SymClass.k(c) : By.Know}, {s == SymClass.s(c) : Fa.Sym})>

def sym.classify(k: By.Know, s: Fa.Sym, hm: SymMatch(k, s)) -> SymEq(k, s):
  match k s hm:
    case By.Know.at{w} Fa.Sym.atom{Fl.Atom.loc{l}} hw: (SymClass.at{w, l, hw}, ({==}, {==}))
    case By.Know.list{k1, k2} Fa.Sym.list{l, s1, s2} Tuple{h1, h2}: (SymClass.list{k1, k2, l, s1, s2, h1, h2}, ({==}, {==}))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}} hv:
      lab.elim(u => SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{u}}), v, hv, +j => (SymClass.lab{j}, ({==}, {==})))
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}} hv:
      nil.elim(u => SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{u}}), v, hv, (SymClass.nil{}, ({==}, {==})))
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{v}} _: (SymClass.imm{v}, ({==}, {==}))
    case By.Know.at{+w} Fa.Sym.atom{Fl.Atom.imm{+v}} e: Empty.absurd(SymEq(By.Know.at{w}, Fa.Sym.atom{Fl.Atom.imm{v}}), e)
    case By.Know.at{+w} Fa.Sym.list{+l, +s1, +s2} e: Empty.absurd(SymEq(By.Know.at{w}, Fa.Sym.list{l, s1, s2}), e)
    case By.Know.list{+k1, +k2} Fa.Sym.atom{+a} e: Empty.absurd(SymEq(By.Know.list{k1, k2}, Fa.Sym.atom{a}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{+l}} e: Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.loc{l}}), e)
    case By.Know.lab{} Fa.Sym.list{+l, +s1, +s2} e: Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.list{l, s1, s2}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{+l}} e: Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.loc{l}}), e)
    case By.Know.nil{} Fa.Sym.list{+l, +s1, +s2} e: Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.list{l, s1, s2}), e)
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{+l}} e: Empty.absurd(SymEq(By.Know.imm{}, Fa.Sym.atom{Fl.Atom.loc{l}}), e)
    case By.Know.imm{} Fa.Sym.list{+l, +s1, +s2} e: Empty.absurd(SymEq(By.Know.imm{}, Fa.Sym.list{l, s1, s2}), e)

def sym.price.ge2.cls(c: SymClass, +r: Nat, hr: Le(1n, r)) -> Le(2n, By.Price(SymClass.k(c), r)):
  match c:
    case SymClass.at{_, _, hw}: hw
    case SymClass.list{_, _, _, _, _, _, _}: hr
    case SymClass.lab{_}: {==}
    case SymClass.nil{}: {==}
    case SymClass.imm{_}: {==}

def sym.price.ge2.of(+k: By.Know, +s: Fa.Sym, +r: Nat, hr: Le(1n, r), eq: SymEq(k, s)) -> Le(2n, By.Price(k, r)):
  (c, (ek, _)) = eq
  %Equal.sym(By.Know, k, SymClass.k(c), ek) : Le(2n, By.Price(_, r))
  sym.price.ge2.cls(c, r, hr)

def sym.price.ge2(+k: By.Know, +s: Fa.Sym, +r: Nat, hr: Le(1n, r), h: SymMatch(k, s)) -> Le(2n, By.Price(k, r)):
  sym.price.ge2.of(k, s, r, hr, sym.classify(k, s, h))

def Rel(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>) -> Data:
  match kn xs:
    case Nil{} Nil{}: Unit
    case Con{k, kr} Con{s, sr}: K.P2(SymMatch(k, s), Rel(kr, sr))
    case _ _: Empty

def EnvMatch(+fenv: Fa.Env(), +kn: List<&2, By.Know>) -> Data:
  Sigma<&2, &2, List<&2, Fa.Sym>, xs => K.P2({fenv == L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)) : Fa.Env()}, Rel(kn, xs))>

def rel.app(kn1: List<&2, By.Know>, xs1: List<&2, Fa.Sym>, -kn2: List<&2, By.Know>, -xs2: List<&2, Fa.Sym>,
  h1: Rel(kn1, xs1), h2: Rel(kn2, xs2)) -> Rel(List.append(&2, By.Know, kn1, kn2), List.append(&2, Fa.Sym, xs1, xs2)):
  match kn1 xs1 h1:
    case Nil{} Nil{} _: h2
    case Con{_, +kr} Con{_, +sr} Tuple{a, b}: (a, rel.app(kr, sr, kn2, xs2, b, h2))
    case Nil{} Con{+s, +sr} e: Empty.absurd(Rel(kn2, List.append(&2, Fa.Sym, Con{s, sr}, xs2)), e)
    case Con{+k, +kr} Nil{} e: Empty.absurd(Rel(List.append(&2, By.Know, Con{k, kr}, kn2), xs2), e)

def rel.get(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, i: Nat, h: Rel(kn, xs)) ->
  SymMatch(By.Know.or(List.get(&2, By.Know, kn, i)), L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{}))):
  match kn xs i h:
    case Nil{} Nil{} 0n _: Unit{}
    case Nil{} Nil{} 1n+_ _: Unit{}
    case Con{_, _} Con{_, _} 0n Tuple{a, _}: a
    case Con{_, +kr} Con{_, +sr} 1n+p Tuple{_, b}: rel.get(kr, sr, p, b)
    case Nil{} Con{+s, _} 0n e: Empty.absurd(SymMatch(By.Know.imm{}, s), e)
    case Nil{} Con{_, +sr} 1n+(+p) e: Empty.absurd(SymMatch(By.Know.imm{}, L.get(Fa.Sym, sr, p, Fa.Sym.imm(Fl.Val.nil{}))), e)
    case Con{+k, _} Nil{} 0n e: Empty.absurd(SymMatch(k, Fa.Sym.imm(Fl.Val.nil{})), e)
    case Con{_, +kr} Nil{} 1n+(+p) e: Empty.absurd(SymMatch(By.Know.or(List.get(&2, By.Know, kr, p)), Fa.Sym.imm(Fl.Val.nil{})), e)

def env.sym.match(+fenv: Fa.Env(), +kn: List<&2, By.Know>, a: Cd.Atom, he: EnvMatch(fenv, kn)) ->
  SymMatch(By.Atom.know(a, kn), Fa.Env.sym(fenv, a)):
  match a:
    case Cd.Atom.loc{+i}:
      (+xs, (ef, hr)) = he
      +eq : {Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})) == L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})) : Fa.Sym} =
        Equal.trans(Fa.Sym,
          Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})),
          Lv.Levels.at(Fa.Sym, L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), i, Fa.Sym.imm(Fl.Val.nil{})),
          L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})),
          Equal.cong(Fa.Env(), Fa.Sym, e => Lv.Levels.at(Fa.Sym, e, i, Fa.Sym.imm(Fl.Val.nil{})), fenv, L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), ef),
          L.list.at(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})))
      %Equal.sym(Fa.Sym, Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})), eq) : SymMatch(By.Know.or(List.get(&2, By.Know, kn, i)), _)
      rel.get(kn, xs, i, hr)
    case Cd.Atom.lab{_}: {==}
    case Cd.Atom.nil{}: {==}
    case Cd.Atom.rfl{}: Unit{}
    case Cd.Atom.opq{}: Unit{}
    case Cd.Atom.glo{_}: Unit{}
    case Cd.Atom.bad{}: Unit{}

def atom.price.ge2(+fenv: Fa.Env(), +kn: List<&2, By.Know>, +a: Cd.Atom, +r: Nat, hr: Le(1n, r), he: EnvMatch(fenv, kn)) ->
  Le(2n, By.Atom.price(a, kn, r)):
  sym.price.ge2(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), r, hr, env.sym.match(fenv, kn, a, he))

def env.match.push(+fenv: Fa.Env(), +kn: List<&2, By.Know>, +k: By.Know, +s: Fa.Sym, he: EnvMatch(fenv, kn), hs: SymMatch(k, s)) ->
  EnvMatch(Fa.Env.push(fenv, s), By.Env.with(kn, [k])):
  (+xs, (ef, hr)) = he
  +eq = Equal.trans(Fa.Env(),
    Fa.Env.push(fenv, s),
    Fa.Env.push(L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), s),
    L.pushes(Fa.Sym, List.append(&2, Fa.Sym, xs, [s]), Lv.Levels.none(Fa.Sym)),
    Equal.cong(Fa.Env(), Fa.Env(), e => Fa.Env.push(e, s), fenv, L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), ef),
    Equal.sym(Fa.Env(), L.pushes(Fa.Sym, List.append(&2, Fa.Sym, xs, [s]), Lv.Levels.none(Fa.Sym)), Fa.Env.push(L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), s), L.pushes.app(Fa.Sym, xs, [s], Lv.Levels.none(Fa.Sym))))
  (List.append(&2, Fa.Sym, xs, [s]), (eq, rel.app(kn, xs, [k], [s], hr, (hs, Unit{}))))

def env.match.loads(n: Nat, +i: Nat, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +r: Nat, +hr: Le(1n, r), he: EnvMatch(fenv, kn)) ->
  EnvMatch(Fa.Env.levels(n, i, fenv), By.Env.with(kn, By.Loads.know(n, r))):
  match n:
    case 0n:
      %Equal.sym(List<&2, By.Know>, List.append(&2, By.Know, kn, Nil{}), kn, K.app.nil(By.Know, kn)) : EnvMatch(fenv, _)
      he
    case 1n+(+p):
      +he1 = env.match.push(fenv, kn, By.Know.load(r), Fa.Sym.atom{Fl.Atom.loc{i}}, he, {==})
      +eq : {List.append(&2, By.Know, By.Env.with(kn, [By.Know.load(r)]), By.Loads.know(p, r)) == By.Env.with(kn, Con{By.Know.load(r), By.Loads.know(p, r)}) : List<&2, By.Know>} =
        K.app.assoc(By.Know, kn, [By.Know.load(r)], By.Loads.know(p, r))
      %eq : EnvMatch(Fa.Env.levels(p, 1n+i, Fa.Env.level(fenv, i)), _)
      env.match.loads(p, 1n+i, Fa.Env.level(fenv, i), By.Env.with(kn, [By.Know.load(r)]), r, hr, he1)

def env.match.cut.go(as: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +nf: Fa.Env(), +nk: List<&2, By.Know>,
  +he: EnvMatch(fenv, kn), hn: EnvMatch(nf, nk)) ->
  EnvMatch(Fa.Env.cut(as, fenv, nf), By.Env.with(nk, By.Atoms.know(as, kn))):
  match as:
    case Nil{}:
      %Equal.sym(List<&2, By.Know>, List.append(&2, By.Know, nk, Nil{}), nk, K.app.nil(By.Know, nk)) : EnvMatch(nf, _)
      hn
    case Con{+a, +rest}:
      +hn1 = env.match.push(nf, nk, By.Atom.know(a, kn), Fa.Env.sym(fenv, a), hn, env.sym.match(fenv, kn, a, he))
      +eq : {By.Env.with(By.Env.with(nk, [By.Atom.know(a, kn)]), By.Atoms.know(rest, kn)) == By.Env.with(nk, Con{By.Atom.know(a, kn), By.Atoms.know(rest, kn)}) : List<&2, By.Know>} =
        K.app.assoc(By.Know, nk, [By.Atom.know(a, kn)], By.Atoms.know(rest, kn))
      %eq : EnvMatch(Fa.Env.cut(rest, fenv, Fa.Env.push(nf, Fa.Env.sym(fenv, a))), _)
      env.match.cut.go(rest, fenv, kn, Fa.Env.push(nf, Fa.Env.sym(fenv, a)), By.Env.with(nk, [By.Atom.know(a, kn)]), he, hn1)

def env.match.cut(+as: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, he: EnvMatch(fenv, kn)) ->
  EnvMatch(Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kn)):
  env.match.cut.go(as, fenv, kn, Lv.Levels.none(Fa.Sym), Nil{}, he, (Nil{}, ({==}, Unit{})))

def atoms.syms(as: List<&2, Fl.Atom>) -> List<&2, Fa.Sym>:
  match as:
    case Nil{}: Nil{}
    case Con{a, rest}: Con{Fa.Sym.atom{a}, atoms.syms(rest)}

def env.with.pushes(as: List<&2, Fl.Atom>, +e: Fa.Env()) -> {Fa.Env.with(as, e) == L.pushes(Fa.Sym, atoms.syms(as), e) : Fa.Env()}:
  match as:
    case Nil{}: {==}
    case Con{+a, +rest}: env.with.pushes(rest, Fa.Env.push(e, Fa.Sym.atom{a}))

def env.of.match(+as: List<&2, Fl.Atom>, +kn: List<&2, By.Know>, hr: Rel(kn, atoms.syms(as))) -> EnvMatch(Fa.Env.of(as), kn):
  (atoms.syms(as), (env.with.pushes(as, Lv.Levels.none(Fa.Sym)), hr))

def Caps.as(c: Fa.Caps) -> List<&2, Fl.Atom>:
  match c:
    case Fa.Caps{as, _}: as

def Caps.env(c: Fa.Caps) -> List<&2, Fl.Atom>:
  match c:
    case Fa.Caps{_, env}: env

def caps.con.as(a: Fl.Atom, l: Fl.Atom, r: Fa.Caps) -> {Caps.as(Fa.Caps.con(a, l, r)) == Con{a, Caps.as(r)} : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}: {==}

def caps.con.env(a: Fl.Atom, l: Fl.Atom, r: Fa.Caps) -> {Caps.env(Fa.Caps.con(a, l, r)) == Con{l, Caps.env(r)} : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}: {==}

def caps.known.as(a: Fl.Atom, r: Fa.Caps) -> {Caps.as(Fa.Caps.known(a, r)) == Caps.as(r) : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}: {==}

def caps.known.env(a: Fl.Atom, r: Fa.Caps) -> {Caps.env(Fa.Caps.known(a, r)) == Con{a, Caps.env(r)} : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}: {==}

def CapsOk(+as: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>) -> Data:
  +c = Fa.Caps.of(Fa.Atoms.flat(fenv, as), i, last)
  +xs = By.Atoms.know(as, kn)
  K.P2({List.length(&2, Fl.Atom, Caps.as(c)) == By.Caps.count(xs) : Nat},
    K.P2(Rel(By.Caps.know(xs, klast), atoms.syms(Caps.env(c))),
      K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(c))), Nat.mul(4n, By.Caps.cost(xs, 1n, 2n))),
        Le(List.length(&2, Fl.Atom, Caps.as(c)), List.length(&2, Cd.Atom, as)))))

def caps.step.loc(+a: Cd.Atom, +rest: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>, +loc: Nat, +k: By.Know,
  +ek: {By.Atom.know(a, kn) == k : By.Know},
  +ea: {Fa.Atom.flat(fenv, a) == Fl.Atom.loc{loc} : Fl.Atom},
  +ecnt: {By.Caps.count(Con{k, By.Atoms.know(rest, kn)}) == 1n+By.Caps.count(By.Atoms.know(rest, kn)) : Nat},
  +eknow: {By.Caps.know(Con{k, By.Atoms.know(rest, kn)}, klast) == Con{By.Know.at{6n}, By.Caps.know(By.Atoms.know(rest, kn), klast)} : List<&2, By.Know>},
  +ecost: Le(Nat.add(9n, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)), By.Caps.cost(Con{k, By.Atoms.know(rest, kn)}, 1n, 2n)),
  ih: CapsOk(rest, fenv, kn, 1n+i, last, klast)) -> CapsOk(Con{a, rest}, fenv, kn, i, last, klast):
  (hlen, (hrel, (hw, hle))) = ih
  +rc = Fa.Caps.of(Fa.Atoms.flat(fenv, rest), 1n+i, last)
  +xs = By.Atoms.know(rest, kn)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(fenv, a), Fl.Atom.loc{loc}, ea) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))) == By.Caps.count(Con{By.Atom.know(a, kn), xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{By.Atom.know(a, kn), xs}, klast), atoms.syms(Caps.env(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))), Nat.mul(4n, By.Caps.cost(Con{By.Atom.know(a, kn), xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))), 1n+List.length(&2, Cd.Atom, rest)))))
  %Equal.sym(By.Know, By.Atom.know(a, kn), k, ek) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc))) == By.Caps.count(Con{_, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{_, xs}, klast), atoms.syms(Caps.env(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)))), Nat.mul(4n, By.Caps.cost(Con{_, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc))), 1n+List.length(&2, Cd.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)), Con{Fl.Atom.loc{loc}, Caps.as(rc)}, caps.con.as(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)) :
    K.P2({List.length(&2, Fl.Atom, _) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(Caps.env(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, _)), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, _), 1n+List.length(&2, Cd.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.env(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)), Con{Fl.Atom.loc{i}, Caps.env(rc)}, caps.con.env(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)) :
    K.P2({1n+List.length(&2, Fl.Atom, Caps.as(rc)) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(_)),
        K.P2(Le(Nat.mul(14n, 1n+List.length(&2, Fl.Atom, Caps.as(rc))), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(1n+List.length(&2, Fl.Atom, Caps.as(rc)), 1n+List.length(&2, Cd.Atom, rest)))))
  (Equal.trans(Nat, 1n+List.length(&2, Fl.Atom, Caps.as(rc)), 1n+By.Caps.count(xs), By.Caps.count(Con{k, xs}),
     Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, Caps.as(rc)), By.Caps.count(xs), hlen),
     Equal.sym(Nat, By.Caps.count(Con{k, xs}), 1n+By.Caps.count(xs), ecnt)),
   ((%Equal.sym(List<&2, By.Know>, By.Caps.know(Con{k, xs}, klast), Con{By.Know.at{6n}, By.Caps.know(xs, klast)}, eknow) : Rel(_, Con{Fa.Sym.atom{Fl.Atom.loc{i}}, atoms.syms(Caps.env(rc))});
     ({==}, hrel)),
    (Li.lin([List.length(&2, Fl.Atom, Caps.as(rc)), By.Caps.cost(xs, 1n, 2n), By.Caps.cost(Con{k, xs}, 1n, 2n)],
       [Li.Hy{1n, Li.Ex.mul{14n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}},
        Li.Hy{4n, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
       Li.Ex.mul{14n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}, {==}, (hw, (ecost, {==}))),
     hle)))

def caps.step.imm(+a: Cd.Atom, +rest: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>, +v: Fl.Val, +k: By.Know,
  +ek: {By.Atom.know(a, kn) == k : By.Know},
  +ea: {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{v} : Fl.Atom},
  hs: SymMatch(k, Fa.Sym.atom{Fl.Atom.imm{v}}),
  +ecnt: {By.Caps.count(Con{k, By.Atoms.know(rest, kn)}) == By.Caps.count(By.Atoms.know(rest, kn)) : Nat},
  +eknow: {By.Caps.know(Con{k, By.Atoms.know(rest, kn)}, klast) == Con{k, By.Caps.know(By.Atoms.know(rest, kn), klast)} : List<&2, By.Know>},
  +ecost: {By.Caps.cost(Con{k, By.Atoms.know(rest, kn)}, 1n, 2n) == By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n) : Nat},
  ih: CapsOk(rest, fenv, kn, i, last, klast)) -> CapsOk(Con{a, rest}, fenv, kn, i, last, klast):
  (hlen, (hrel, (hw, hle))) = ih
  +rc = Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last)
  +xs = By.Atoms.know(rest, kn)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(fenv, a), Fl.Atom.imm{v}, ea) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))) == By.Caps.count(Con{By.Atom.know(a, kn), xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{By.Atom.know(a, kn), xs}, klast), atoms.syms(Caps.env(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))), Nat.mul(4n, By.Caps.cost(Con{By.Atom.know(a, kn), xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))), 1n+List.length(&2, Cd.Atom, rest)))))
  %Equal.sym(By.Know, By.Atom.know(a, kn), k, ek) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc))) == By.Caps.count(Con{_, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{_, xs}, klast), atoms.syms(Caps.env(Fa.Caps.known(Fl.Atom.imm{v}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc)))), Nat.mul(4n, By.Caps.cost(Con{_, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc))), 1n+List.length(&2, Cd.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc)), Caps.as(rc), caps.known.as(Fl.Atom.imm{v}, rc)) :
    K.P2({List.length(&2, Fl.Atom, _) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(Caps.env(Fa.Caps.known(Fl.Atom.imm{v}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, _)), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, _), 1n+List.length(&2, Cd.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.env(Fa.Caps.known(Fl.Atom.imm{v}, rc)), Con{Fl.Atom.imm{v}, Caps.env(rc)}, caps.known.env(Fl.Atom.imm{v}, rc)) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(rc)) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(_)),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(rc))), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(rc)), 1n+List.length(&2, Cd.Atom, rest)))))
  (Equal.trans(Nat, List.length(&2, Fl.Atom, Caps.as(rc)), By.Caps.count(xs), By.Caps.count(Con{k, xs}),
     hlen, Equal.sym(Nat, By.Caps.count(Con{k, xs}), By.Caps.count(xs), ecnt)),
   ((%Equal.sym(List<&2, By.Know>, By.Caps.know(Con{k, xs}, klast), Con{k, By.Caps.know(xs, klast)}, eknow) : Rel(_, Con{Fa.Sym.atom{Fl.Atom.imm{v}}, atoms.syms(Caps.env(rc))});
     (hs, hrel)),
    ((%Equal.sym(Nat, By.Caps.cost(Con{k, xs}, 1n, 2n), By.Caps.cost(xs, 1n, 2n), ecost) : Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(rc))), Nat.mul(4n, _)); hw),
     K.le.succ(List.length(&2, Fl.Atom, Caps.as(rc)), List.length(&2, Cd.Atom, rest), hle))))

def caps.step.cls(cls: SymClass, +a: Cd.Atom, +rest: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  +ek: {By.Atom.know(a, kn) == SymClass.k(cls) : By.Know},
  +es: {Fa.Env.sym(fenv, a) == SymClass.s(cls) : Fa.Sym},
  ih0: CapsOk(rest, fenv, kn, i, last, klast),
  ih1: CapsOk(rest, fenv, kn, 1n+i, last, klast)) -> CapsOk(Con{a, rest}, fenv, kn, i, last, klast):
  match cls ek es:
    case SymClass.at{+w, +loc, hw} ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.loc{loc} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.loc{loc}}, es0)
      +ecost : Le(Nat.add(9n, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)), Nat.add(7n, Nat.add(w, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)))) =
        Li.lin([w, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)], [Li.Hy{1n, Li.Ex.k{2n}, Li.Ex.v{0n}}],
          Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, (hw, {==}))
      caps.step.loc(a, rest, fenv, kn, i, last, klast, loc, By.Know.at{w}, ek0, ea, {==}, {==}, ecost, ih1)
    case SymClass.list{+k1, +k2, +loc, +s1, +s2, _, _} ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.loc{loc} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.list{loc, s1, s2}, es0)
      caps.step.loc(a, rest, fenv, kn, i, last, klast, loc, By.Know.list{k1, k2}, ek0, ea, {==}, {==},
        K.le.refl(Nat.add(9n, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n))), ih1)
    case SymClass.lab{+j} ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{Fl.Val.lab{j}} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, es0)
      caps.step.imm(a, rest, fenv, kn, i, last, klast, Fl.Val.lab{j}, By.Know.lab{}, ek0, ea, {==}, {==}, {==}, {==}, ih0)
    case SymClass.nil{} ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}, es0)
      caps.step.imm(a, rest, fenv, kn, i, last, klast, Fl.Val.nil{}, By.Know.nil{}, ek0, ea, {==}, {==}, {==}, {==}, ih0)
    case SymClass.imm{+v} ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{v} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.imm{v}}, es0)
      caps.step.imm(a, rest, fenv, kn, i, last, klast, v, By.Know.imm{}, ek0, ea, Unit{}, {==}, {==}, {==}, ih0)

def caps.step.of(+a: Cd.Atom, +rest: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  eq: SymEq(By.Atom.know(a, kn), Fa.Env.sym(fenv, a)),
  ih0: CapsOk(rest, fenv, kn, i, last, klast),
  ih1: CapsOk(rest, fenv, kn, 1n+i, last, klast)) -> CapsOk(Con{a, rest}, fenv, kn, i, last, klast):
  (cls, (ek, es)) = eq
  caps.step.cls(cls, a, rest, fenv, kn, i, last, klast, ek, es, ih0, ih1)

def caps.ok(as: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  +he: EnvMatch(fenv, kn), +hl: Rel(klast, atoms.syms(last))) -> CapsOk(as, fenv, kn, i, last, klast):
  match as:
    case Nil{}: ({==}, (hl, ({==}, {==})))
    case Con{+a, +rest}:
      caps.step.of(a, rest, fenv, kn, i, last, klast, sym.classify(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), env.sym.match(fenv, kn, a, he)),
        caps.ok(rest, fenv, kn, i, last, klast, he, hl),
        caps.ok(rest, fenv, kn, 1n+i, last, klast, he, hl))

def caps.ok.len(+as: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  h: CapsOk(as, fenv, kn, i, last, klast)) ->
  {List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Fa.Atoms.flat(fenv, as), i, last))) == By.Caps.count(By.Atoms.know(as, kn)) : Nat}:
  (hlen, _) = h
  hlen

def caps.ok.rel(+as: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  h: CapsOk(as, fenv, kn, i, last, klast)) ->
  Rel(By.Caps.know(By.Atoms.know(as, kn), klast), atoms.syms(Caps.env(Fa.Caps.of(Fa.Atoms.flat(fenv, as), i, last)))):
  (_, (hrel, _)) = h
  hrel

def atoms.flat.len(+fenv: Fa.Env(), as: List<&2, Cd.Atom>) -> {List.length(&2, Fl.Atom, Fa.Atoms.flat(fenv, as)) == List.length(&2, Cd.Atom, as) : Nat}:
  match as:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Fl.Atom, Fa.Atoms.flat(fenv, rest)), List.length(&2, Cd.Atom, rest), atoms.flat.len(fenv, rest))

def atoms.know.len(as: List<&2, Cd.Atom>, +kn: List<&2, By.Know>) -> {List.length(&2, By.Know, By.Atoms.know(as, kn)) == List.length(&2, Cd.Atom, as) : Nat}:
  match as:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, By.Know, By.Atoms.know(rest, kn)), List.length(&2, Cd.Atom, rest), atoms.know.len(rest, kn))

def caps.count.le(xs: List<&2, By.Know>) -> Le(By.Caps.count(xs), List.length(&2, By.Know, xs)):
  match xs:
    case Nil{}: {==}
    case Con{By.Know.at{_}, +rest}: caps.count.le(rest)
    case Con{By.Know.list{_, _}, +rest}: caps.count.le(rest)
    case Con{By.Know.lab{}, +rest}: K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le(rest))
    case Con{By.Know.nil{}, +rest}: K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le(rest))
    case Con{By.Know.imm{}, +rest}: K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le(rest))

def mul.zero(a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: mul.zero(p)

def mul.succ(a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(b, Nat.mul(p, 1n+b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
        Equal.trans(Nat, Nat.add(b, Nat.mul(p, 1n+b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
          Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mul.succ(p, b)),
          Equal.trans(Nat, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
            Equal.sym(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), K.add.assoc(b, p, Nat.mul(p, b))),
            Equal.trans(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(Nat.add(p, b), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
              Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(p, b)), Nat.add(b, p), Nat.add(p, b), K.add.comm(b, p)),
              K.add.assoc(p, b, Nat.mul(p, b))))))

def args.cost.ge(as: List<&2, Cd.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +r: Nat, +hr: Le(1n, r), +he: EnvMatch(fenv, kn)) ->
  Le(Nat.mul(Nat.add(9n, Nat.mul(3n, r)), List.length(&2, Cd.Atom, as)), By.Args.cost(as, kn, r)):
  match as:
    case Nil{}:
      +m = Nat.add(9n, Nat.mul(3n, r))
      %Equal.sym(Nat, Nat.mul(m, 0n), 0n, mul.zero(m)) : Le(_, 0n)
      {==}
    case Con{+a, +rest}:
      +m = Nat.add(9n, Nat.mul(3n, r))
      %Equal.sym(Nat, Nat.mul(m, 1n+List.length(&2, Cd.Atom, rest)), Nat.add(m, Nat.mul(m, List.length(&2, Cd.Atom, rest))), mul.succ(m, List.length(&2, Cd.Atom, rest))) :
        Le(_, By.Args.cost(Con{a, rest}, kn, r))
      Li.lin([Nat.mul(m, List.length(&2, Cd.Atom, rest)), By.Atom.price(a, kn, r), By.Args.cost(rest, kn, r), r],
        [Li.Hy{1n, Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.k{9n}, Li.Ex.mul{3n, Li.Ex.v{3n}}}, Li.Ex.v{0n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.mul{3n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==},
        (atom.price.ge2(fenv, kn, a, r, hr, he), (args.cost.ge(rest, fenv, kn, r, hr, he), {==})))

def code.with.elim(-P: Fl.Code -> Type, fc: Fl.Code, -f: Fl.Code -> Fl.Code,
  hstuck: {fc == Fl.Code.stuck{} : Fl.Code} -> P(Fl.Code.stuck{}),
  hgo: @+c0: Fl.Code -> {fc == c0 : Fl.Code} -> P(f(c0))) ->
  P(Fa.Code.with(fc, f)):
  match fc hstuck hgo:
    case Fl.Code.stuck{} hs _: hs({==})
    case Fl.Code.op{a, b} _ g: g(Fl.Code.op{a, b}, {==})
    case Fl.Code.push{a, b, c} _ g: g(Fl.Code.push{a, b, c}, {==})
    case Fl.Code.open{a, b} _ g: g(Fl.Code.open{a, b}, {==})
    case Fl.Code.split{a, b, c} _ g: g(Fl.Code.split{a, b, c}, {==})
    case Fl.Code.unpair{a, b} _ g: g(Fl.Code.unpair{a, b}, {==})
    case Fl.Code.pair{a, b, c} _ g: g(Fl.Code.pair{a, b, c}, {==})
    case Fl.Code.data{a, b} _ g: g(Fl.Code.data{a, b}, {==})
    case Fl.Code.rfl{a, b} _ g: g(Fl.Code.rfl{a, b}, {==})
    case Fl.Code.mat{a, b, c, d} _ g: g(Fl.Code.mat{a, b, c, d}, {==})
    case Fl.Code.norm{a, b} _ g: g(Fl.Code.norm{a, b}, {==})
    case Fl.Code.arm{a, b, c, d, e, h} _ g: g(Fl.Code.arm{a, b, c, d, e, h}, {==})
    case Fl.Code.more{a, b, c} _ g: g(Fl.Code.more{a, b, c}, {==})
    case Fl.Code.num{a, b, c, d} _ g: g(Fl.Code.num{a, b, c, d}, {==})
    case Fl.Code.test{a, b, c, d, e} _ g: g(Fl.Code.test{a, b, c, d, e}, {==})
    case Fl.Code.len{a, b, c} _ g: g(Fl.Code.len{a, b, c}, {==})
    case Fl.Code.at{a, b, c, d, e} _ g: g(Fl.Code.at{a, b, c, d, e}, {==})
    case Fl.Code.put{a, b, c, d, e, h} _ g: g(Fl.Code.put{a, b, c, d, e, h}, {==})
    case Fl.Code.ret{a} _ g: g(Fl.Code.ret{a}, {==})
    case Fl.Code.eval{a} _ g: g(Fl.Code.eval{a}, {==})
    case Fl.Code.app{a, b, c} _ g: g(Fl.Code.app{a, b, c}, {==})
    case Fl.Code.apply{a, b, c} _ g: g(Fl.Code.apply{a, b, c}, {==})
    case Fl.Code.jump{a, b} _ g: g(Fl.Code.jump{a, b}, {==})
    case Fl.Code.min{a, b} _ g: g(Fl.Code.min{a, b}, {==})

def code.or.elim.stuck(-P: Fl.Code -> Type, c2: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code,
  hstuck: {c2 == Fl.Code.stuck{} : Fl.Code} -> P(Fl.Code.stuck{}),
  hgo: @+b: Fl.Code -> {c2 == b : Fl.Code} -> P(f(Fl.Code.stuck{}, b))) ->
  P(Fa.Code.or(Fl.Code.stuck{}, c2, f)):
  match c2 hstuck hgo:
    case Fl.Code.stuck{} hs _: hs({==})
    case Fl.Code.op{a, b} _ g: g(Fl.Code.op{a, b}, {==})
    case Fl.Code.push{a, b, c} _ g: g(Fl.Code.push{a, b, c}, {==})
    case Fl.Code.open{a, b} _ g: g(Fl.Code.open{a, b}, {==})
    case Fl.Code.split{a, b, c} _ g: g(Fl.Code.split{a, b, c}, {==})
    case Fl.Code.unpair{a, b} _ g: g(Fl.Code.unpair{a, b}, {==})
    case Fl.Code.pair{a, b, c} _ g: g(Fl.Code.pair{a, b, c}, {==})
    case Fl.Code.data{a, b} _ g: g(Fl.Code.data{a, b}, {==})
    case Fl.Code.rfl{a, b} _ g: g(Fl.Code.rfl{a, b}, {==})
    case Fl.Code.mat{a, b, c, d} _ g: g(Fl.Code.mat{a, b, c, d}, {==})
    case Fl.Code.norm{a, b} _ g: g(Fl.Code.norm{a, b}, {==})
    case Fl.Code.arm{a, b, c, d, e, h} _ g: g(Fl.Code.arm{a, b, c, d, e, h}, {==})
    case Fl.Code.more{a, b, c} _ g: g(Fl.Code.more{a, b, c}, {==})
    case Fl.Code.num{a, b, c, d} _ g: g(Fl.Code.num{a, b, c, d}, {==})
    case Fl.Code.test{a, b, c, d, e} _ g: g(Fl.Code.test{a, b, c, d, e}, {==})
    case Fl.Code.len{a, b, c} _ g: g(Fl.Code.len{a, b, c}, {==})
    case Fl.Code.at{a, b, c, d, e} _ g: g(Fl.Code.at{a, b, c, d, e}, {==})
    case Fl.Code.put{a, b, c, d, e, h} _ g: g(Fl.Code.put{a, b, c, d, e, h}, {==})
    case Fl.Code.ret{a} _ g: g(Fl.Code.ret{a}, {==})
    case Fl.Code.eval{a} _ g: g(Fl.Code.eval{a}, {==})
    case Fl.Code.app{a, b, c} _ g: g(Fl.Code.app{a, b, c}, {==})
    case Fl.Code.apply{a, b, c} _ g: g(Fl.Code.apply{a, b, c}, {==})
    case Fl.Code.jump{a, b} _ g: g(Fl.Code.jump{a, b}, {==})
    case Fl.Code.min{a, b} _ g: g(Fl.Code.min{a, b}, {==})

def code.or.elim(-P: Fl.Code -> Type, c1: Fl.Code, +c2: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code,
  hstuck: {c1 == Fl.Code.stuck{} : Fl.Code} -> {c2 == Fl.Code.stuck{} : Fl.Code} -> P(Fl.Code.stuck{}),
  hgo: @+a: Fl.Code -> @+b: Fl.Code -> {c1 == a : Fl.Code} -> {c2 == b : Fl.Code} -> P(f(a, b))) ->
  P(Fa.Code.or(c1, c2, f)):
  match c1 hstuck hgo:
    case Fl.Code.stuck{} hs g: code.or.elim.stuck(P, c2, f, e2 => hs({==}, e2), +b => e2 => g(Fl.Code.stuck{}, b, {==}, e2))
    case Fl.Code.op{a, b} _ g: g(Fl.Code.op{a, b}, c2, {==}, {==})
    case Fl.Code.push{a, b, c} _ g: g(Fl.Code.push{a, b, c}, c2, {==}, {==})
    case Fl.Code.open{a, b} _ g: g(Fl.Code.open{a, b}, c2, {==}, {==})
    case Fl.Code.split{a, b, c} _ g: g(Fl.Code.split{a, b, c}, c2, {==}, {==})
    case Fl.Code.unpair{a, b} _ g: g(Fl.Code.unpair{a, b}, c2, {==}, {==})
    case Fl.Code.pair{a, b, c} _ g: g(Fl.Code.pair{a, b, c}, c2, {==}, {==})
    case Fl.Code.data{a, b} _ g: g(Fl.Code.data{a, b}, c2, {==}, {==})
    case Fl.Code.rfl{a, b} _ g: g(Fl.Code.rfl{a, b}, c2, {==}, {==})
    case Fl.Code.mat{a, b, c, d} _ g: g(Fl.Code.mat{a, b, c, d}, c2, {==}, {==})
    case Fl.Code.norm{a, b} _ g: g(Fl.Code.norm{a, b}, c2, {==}, {==})
    case Fl.Code.arm{a, b, c, d, e, h} _ g: g(Fl.Code.arm{a, b, c, d, e, h}, c2, {==}, {==})
    case Fl.Code.more{a, b, c} _ g: g(Fl.Code.more{a, b, c}, c2, {==}, {==})
    case Fl.Code.num{a, b, c, d} _ g: g(Fl.Code.num{a, b, c, d}, c2, {==}, {==})
    case Fl.Code.test{a, b, c, d, e} _ g: g(Fl.Code.test{a, b, c, d, e}, c2, {==}, {==})
    case Fl.Code.len{a, b, c} _ g: g(Fl.Code.len{a, b, c}, c2, {==}, {==})
    case Fl.Code.at{a, b, c, d, e} _ g: g(Fl.Code.at{a, b, c, d, e}, c2, {==}, {==})
    case Fl.Code.put{a, b, c, d, e, h} _ g: g(Fl.Code.put{a, b, c, d, e, h}, c2, {==}, {==})
    case Fl.Code.ret{a} _ g: g(Fl.Code.ret{a}, c2, {==}, {==})
    case Fl.Code.eval{a} _ g: g(Fl.Code.eval{a}, c2, {==}, {==})
    case Fl.Code.app{a, b, c} _ g: g(Fl.Code.app{a, b, c}, c2, {==}, {==})
    case Fl.Code.apply{a, b, c} _ g: g(Fl.Code.apply{a, b, c}, c2, {==}, {==})
    case Fl.Code.jump{a, b} _ g: g(Fl.Code.jump{a, b}, c2, {==}, {==})
    case Fl.Code.min{a, b} _ g: g(Fl.Code.min{a, b}, c2, {==}, {==})

def flat.mat.imm.elim(-P: Fa.Flat -> Type, v: Fl.Val, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat,
  -fh: Unit -> Fa.Flat, -fm: Unit -> Fa.Flat, -fboth: Unit -> Fa.Flat,
  hlab: @+j0: List<&2, Word(8n)> -> P(Fa.Flat.if(Sd.Name.is_eq(j0, j), fh, fm)),
  hstuck: P(Fa.Flat.stuck(bs, u))) ->
  P(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, fh, fm, fboth)):
  match v:
    case Fl.Val.lab{+j0}: hlab(j0)
    case Fl.Val.rfl{}: hstuck
    case Fl.Val.opq{}: hstuck
    case Fl.Val.nil{}: hstuck
    case Fl.Val.ctor{_, _}: hstuck
    case Fl.Val.odd{_}: hstuck
    case Fl.Val.nat{_}: hstuck
    case Fl.Val.u32{_}: hstuck
    case Fl.Val.word{_, _}: hstuck
    case Fl.Val.fun{_, _}: hstuck
    case Fl.Val.exp{_, _}: hstuck
    case Fl.Val.tup{_, _, _}: hstuck
    case Fl.Val.con{_, _}: hstuck

def flat.more.imm.elim(-P: Fa.Flat -> Type, v: Fl.Val,
  -fh: Unit -> Fa.Flat, -fm: Unit -> Fa.Flat, -fboth: Fl.Val -> Fa.Flat,
  hnil: P(fm(Unit{})),
  hother: @+v0: Fl.Val -> P(fboth(v0))) ->
  P(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, fh, fm, z => fboth(v))):
  match v:
    case Fl.Val.nil{}: hnil
    case Fl.Val.lab{+j0}: hother(Fl.Val.lab{j0})
    case Fl.Val.rfl{}: hother(Fl.Val.rfl{})
    case Fl.Val.opq{}: hother(Fl.Val.opq{})
    case Fl.Val.ctor{+x1, +x2}: hother(Fl.Val.ctor{x1, x2})
    case Fl.Val.odd{+x1}: hother(Fl.Val.odd{x1})
    case Fl.Val.nat{+x1}: hother(Fl.Val.nat{x1})
    case Fl.Val.u32{+x1}: hother(Fl.Val.u32{x1})
    case Fl.Val.word{+x1, +x2}: hother(Fl.Val.word{x1, x2})
    case Fl.Val.fun{+x1, +x2}: hother(Fl.Val.fun{x1, x2})
    case Fl.Val.exp{+x1, +x2}: hother(Fl.Val.exp{x1, x2})
    case Fl.Val.tup{+x1, +x2, +x3}: hother(Fl.Val.tup{x1, x2, x3})
    case Fl.Val.con{+x1, +x2}: hother(Fl.Val.con{x1, x2})

def open.cost.ge(+r: Nat, +o: Nat, k: By.Know, +late: Bool, -costf: By.Know -> By.Know -> Bool -> Nat, +csub: Nat,
  ecsub: {costf(By.Know.loc(r), By.Know.loc(r), False{}) == csub : Nat},
  +a: Fl.Atom, hm: SymMatch(k, Fa.Sym.atom{a})) ->
  Le(Nat.add(Nat.add(12n, Nat.mul(4n, r)), csub), By.Open.cost(k, r, o, late, costf)):
  match k hm:
    case By.Know.at{w} _:
      %Equal.sym(Nat, costf(By.Know.loc(r), By.Know.loc(r), False{}), csub, ecsub) :
        Le(Nat.add(Nat.add(12n, Nat.mul(4n, r)), csub), Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, w), _))))
      Li.lin([r, By.Late(late, r, o), w, csub], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.v{3n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}, {==}, {==})
    case By.Know.lab{} _:
      %Equal.sym(Nat, costf(By.Know.loc(r), By.Know.loc(r), False{}), csub, ecsub) :
        Le(Nat.add(Nat.add(12n, Nat.mul(4n, r)), csub), Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(16n, _))))
      Li.lin([r, By.Late(late, r, o), csub], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.v{2n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}}}, {==}, {==})
    case By.Know.nil{} _:
      %Equal.sym(Nat, costf(By.Know.loc(r), By.Know.loc(r), False{}), csub, ecsub) :
        Le(Nat.add(Nat.add(12n, Nat.mul(4n, r)), csub), Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(16n, _))))
      Li.lin([r, By.Late(late, r, o), csub], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.v{2n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}}}, {==}, {==})
    case By.Know.imm{} _:
      %Equal.sym(Nat, costf(By.Know.loc(r), By.Know.loc(r), False{}), csub, ecsub) :
        Le(Nat.add(Nat.add(12n, Nat.mul(4n, r)), csub), Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(16n, _))))
      Li.lin([r, By.Late(late, r, o), csub], Nil{},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.v{2n}},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}}}, {==}, {==})
    case By.Know.list{k1, k2} e:
      Empty.absurd(Le(Nat.add(Nat.add(12n, Nat.mul(4n, r)), csub), costf(k1, k2, late)), e)


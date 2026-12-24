# flat: what blocks cost
# ======================
#
# A block costs the largest of three forms (By.Fun.cost). Here is how a bound on the code of a
# block, for each size of its function, bounds the block; and from this what a thunk costs that
# holds all the code of a term (runs).

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_kit.bend as Kt
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Mask() -> Data:
  List<&2, Bool>

# m is so much more than a: x fits in the rest
def sub.fits(+a: Nat, +x: Nat, +m: Nat, h: {Nat.is_le(Nat.add(a, x), m) == True{} : Bool}, g: {Nat.is_le(a, m) == True{} : Bool}) -> {Nat.is_le(x, Nat.sub(m, a)) == True{} : Bool}:
  match a m:
    case 0n +m0:
      %Equal.sym(Nat, Nat.sub(m0, 0n), m0, K.sub.zero(m0)) : {Nat.is_le(x, _) == True{} : Bool}
      h
    case 1n+(+b) 0n:
      K.ff({Nat.is_le(x, Nat.sub(0n, 1n+b)) == True{} : Bool}, g)
    case 1n+(+b) 1n+(+n):
      sub.fits(b, x, n, h, g)

# Blocks
# ------

# the block of the code c in the environment env
def Block(+c: Cd.Code, +env: List<&2, By.Know>, +n: Nat, +k: Nat) -> Nat:
  By.Block.cost(c, env, n, k, Pc.Cost(c, Pc.Size.small{}, env, k, False{}), Pc.Cost(c, Pc.Size.mid{}, env, k, False{}), Pc.Cost(c, Pc.Size.large{}, env, k, False{}))

def fun.least(+n: Nat, +x: Nat, +y: Nat, +z: Nat) -> {Nat.is_le(Nat.add(42n, Nat.add(Nat.mul(2n, n), x)), By.Fun.cost(n, x, y, z)) == True{} : Bool}:
  Kt.max.l(Nat.add(42n, Nat.add(Nat.mul(2n, n), x)), Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, n), y)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, n), z)), 5000n)))

def fun.up(+b: Nat, +n: Nat, +x: Nat, +y: Nat, +z: Nat, h: {Nat.is_le(b, Nat.add(42n, Nat.add(Nat.mul(2n, n), x))) == True{} : Bool}) -> {Nat.is_le(b, By.Fun.cost(n, x, y, z)) == True{} : Bool}:
  K.le.trans(b, Nat.add(42n, Nat.add(Nat.mul(2n, n), x)), By.Fun.cost(n, x, y, z), h, fun.least(n, x, y, z))

# the short forms are no dearer
def block.fun(c: Cd.Code, +env: List<&2, By.Know>, +n: Nat, +k: Nat, +y: Nat, +z: Nat) -> {Nat.is_le(By.Block.cost(c, env, n, k, Pc.Cost(c, Pc.Size.small{}, env, k, False{}), y, z), By.Fun.cost(n, Pc.Cost(c, Pc.Size.small{}, env, k, False{}), y, z)) == True{} : Bool}:
  match c:
    case Cd.Code.ret{+a}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.ret{a}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.lit{+a}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.lit{a}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.eval{+a}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.eval{a}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.call{+a, +b}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.call{a, b}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.jump{+a}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.jump{a}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.push{+a, +b, +c}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.push{a, b, c}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.tup{+a, +b, +c, +d}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.tup{a, b, c, d}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.clo{+a, +b, +c, +d}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.clo{a, b, c, d}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.exp{+a, +b, +c}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.exp{a, b, c}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.pap{+a, +b, +c, +d}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.pap{a, b, c, d}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.open{+a, +b}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.open{a, b}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.split{+a, +b, +c}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.split{a, b, c}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.unpair{+a, +b}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.unpair{a, b}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.data{+a, +b}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.data{a, b}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.mat{+a, +b, +c, +d}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.mat{a, b, c, d}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.case{+a, +b, +c, +d, +e}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.case{a, b, c, d, e}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.rfl{+a, +b}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.rfl{a, b}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.cut{+a, +b}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.cut{a, b}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.more{+a, +b, +c}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.more{a, b, c}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.stuck{}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.stuck{}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.apply{+a, +b, +c}:
      fun.up(Nat.add(13n, Nat.add(k, Nat.add(By.Atom.price(b, env, 1n), By.Atom.price(c, env, 1n)))), n, Pc.Cost(Cd.Code.apply{a, b, c}, Pc.Size.small{}, env, k, False{}), y, z, Li.lin([k, By.Atom.price(b, env, 1n), By.Atom.price(c, env, 1n), Nat.mul(2n, n)], Nil{}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}}}, {==}, {==}))
    case Cd.Code.min{+a, +b}:
      fun.up(Nat.add(36n, Nat.add(Nat.mul(2n, k), Nat.add(By.Atom.price(a, env, 1n), By.Atom.price(b, env, 1n)))), n, Pc.Cost(Cd.Code.min{a, b}, Pc.Size.small{}, env, k, False{}), y, z, Li.lin([k, By.Atom.price(a, env, 1n), By.Atom.price(b, env, 1n), Nat.mul(2n, n)], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n36()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n29()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}}}, {==}, {==}))
    case Cd.Code.app{False{}, +b, +c}:
      fun.up(Nat.add(42n, Nat.add(k, Nat.add(Nat.mul(5n, By.Atom.price(b, env, 1n)), By.Atom.price(c, env, 1n)))), n, Pc.Cost(Cd.Code.app{False{}, b, c}, Pc.Size.small{}, env, k, False{}), y, z, Li.lin([k, By.Atom.price(b, env, 1n), By.Atom.price(c, env, 1n), Nat.mul(2n, n)], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}}}}, {==}, {==}))
    case Cd.Code.app{True{}, +b, +c}:
      fun.up(Nat.add(49n, Nat.add(k, Nat.add(Nat.mul(5n, By.Atom.price(b, env, 1n)), By.Atom.price(c, env, 1n)))), n, Pc.Cost(Cd.Code.app{True{}, b, c}, Pc.Size.small{}, env, k, False{}), y, z, Li.lin([k, By.Atom.price(b, env, 1n), By.Atom.price(c, env, 1n), Nat.mul(2n, n)], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n49()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n38()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}}}}, {==}, {==}))
    case Cd.Code.con{+a, +b, Cd.Code.ret{+da}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.ret{da}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.lit{+da}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.lit{da}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.eval{+da}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.eval{da}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.app{+da, +db, +dc}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.app{da, db, dc}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.apply{+da, +db, +dc}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.apply{da, db, dc}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.call{+da, +db}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.call{da, db}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.jump{+da}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.jump{da}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.push{+da, +db, +dc}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.push{da, db, dc}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.tup{+da, +db, +dc, +dd}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.tup{da, db, dc, dd}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.clo{+da, +db, +dc, +dd}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.clo{da, db, dc, dd}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.exp{+da, +db, +dc}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.exp{da, db, dc}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.pap{+da, +db, +dc, +dd}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.pap{da, db, dc, dd}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.open{+da, +db}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.open{da, db}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.split{+da, +db, +dc}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.split{da, db, dc}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.unpair{+da, +db}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.unpair{da, db}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.data{+da, +db}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.data{da, db}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.mat{+da, +db, +dc, +dd}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.mat{da, db, dc, dd}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.case{+da, +db, +dc, +dd, +de}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.case{da, db, dc, dd, de}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.rfl{+da, +db}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.rfl{da, db}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.min{+da, +db}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.min{da, db}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.cut{+da, +db}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.cut{da, db}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.more{+da, +db, +dc}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.more{da, db, dc}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.stuck{}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.stuck{}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.ret{+da}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.ret{da}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.lit{+da}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.lit{da}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.eval{+da}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.eval{da}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.app{+da, +db, +dc}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.app{da, db, dc}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.apply{+da, +db, +dc}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.apply{da, db, dc}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.call{+da, +db}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.call{da, db}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.jump{+da}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.jump{da}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.push{+da, +db, +dc}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.push{da, db, dc}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.tup{+da, +db, +dc, +dd}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.tup{da, db, dc, dd}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.con{+da, +db, +dc}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.con{da, db, dc}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.clo{+da, +db, +dc, +dd}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.clo{da, db, dc, dd}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.exp{+da, +db, +dc}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.exp{da, db, dc}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.pap{+da, +db, +dc, +dd}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.pap{da, db, dc, dd}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.open{+da, +db}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.open{da, db}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.split{+da, +db, +dc}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.split{da, db, dc}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.unpair{+da, +db}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.unpair{da, db}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.data{+da, +db}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.data{da, db}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.mat{+da, +db, +dc, +dd}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.mat{da, db, dc, dd}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.case{+da, +db, +dc, +dd, +de}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.case{da, db, dc, dd, de}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.rfl{+da, +db}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.rfl{da, db}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.min{+da, +db}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.min{da, db}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.more{+da, +db, +dc}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.more{da, db, dc}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.stuck{}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.stuck{}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.ret{+da}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.ret{da}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.lit{+da}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.lit{da}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.eval{+da}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.eval{da}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.app{+da, +db, +dc}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.app{da, db, dc}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.apply{+da, +db, +dc}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.apply{da, db, dc}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.call{+da, +db}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.call{da, db}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.jump{+da}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.jump{da}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.push{+da, +db, +dc}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.push{da, db, dc}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.tup{+da, +db, +dc, +dd}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.tup{da, db, dc, dd}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.con{+da, +db, +dc}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.con{da, db, dc}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.clo{+da, +db, +dc, +dd}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.clo{da, db, dc, dd}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.exp{+da, +db, +dc}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.exp{da, db, dc}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.pap{+da, +db, +dc, +dd}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.pap{da, db, dc, dd}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.open{+da, +db}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.open{da, db}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.split{+da, +db, +dc}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.split{da, db, dc}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.unpair{+da, +db}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.unpair{da, db}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.data{+da, +db}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.data{da, db}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.mat{+da, +db, +dc, +dd}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.mat{da, db, dc, dd}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.case{+da, +db, +dc, +dd, +de}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.case{da, db, dc, dd, de}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.rfl{+da, +db}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.rfl{da, db}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.min{+da, +db}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.min{da, db}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.cut{+da, +db}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.cut{da, db}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.more{+da, +db, +dc}}}}:
      K.le.refl(By.Fun.cost(n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.more{da, db, dc}}}}, Pc.Size.small{}, env, k, False{}), y, z))
    case Cd.Code.con{+a, +b, Cd.Code.con{+a2, +b2, Cd.Code.cut{+as, Cd.Code.stuck{}}}}:
      fun.up(13n, n, Pc.Cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.stuck{}}}}, Pc.Size.small{}, env, k, False{}), y, z, {==})

def above(n: Nat, +m: Nat) -> {Nat.is_le(m, Nat.add(n, m)) == True{} : Bool}:
  match n:
    case 0n:
      K.le.refl(m)
    case 1n+(+p):
      K.le.succ(m, Nat.add(p, m), above(p, m))

def far(+m: Nat) -> {Nat.is_le(Nat.add(300n, m), Nat.add(5000n, m)) == True{} : Bool}:
  above(4700n, m)

# FACT: a block fits when its code fits in a function of each size
def block.le(+q: Nat, +c: Cd.Code, +env: List<&2, By.Know>, +n: Nat, +k: Nat, +m: Nat, h: {Nat.is_le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, n), Pc.Cost(c, Pc.Size.small{}, env, k, False{})))), m) == True{} : Bool},
  g: {Nat.is_le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, n), Pc.Cost(c, Pc.Size.mid{}, env, k, False{})))), Nat.add(123n, m)) == True{} : Bool}, i: {Nat.is_le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, n), Pc.Cost(c, Pc.Size.large{}, env, k, False{})))), Nat.add(5000n, m)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(q, Block(c, env, n, k)), m) == True{} : Bool}:
  +x = Pc.Cost(c, Pc.Size.small{}, env, k, False{})
  +y = Pc.Cost(c, Pc.Size.mid{}, env, k, False{})
  +z = Pc.Cost(c, Pc.Size.large{}, env, k, False{})
  K.le.trans(Nat.add(q, Block(c, env, n, k)), Nat.add(q, By.Fun.cost(n, x, y, z)), m, K.le.mono(q, Block(c, env, n, k), By.Fun.cost(n, x, y, z), block.fun(c, env, n, k, y, z)), Kt.with.fun(q, n, x, y, z, m, h, g, i))

# FACT: the same with 300 bytes for a large function. It is enough, and a sum with 5000 takes the
# kernel some seconds
def block.near(+q: Nat, +c: Cd.Code, +env: List<&2, By.Know>, +n: Nat, +k: Nat, +m: Nat, h: {Nat.is_le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, n), Pc.Cost(c, Pc.Size.small{}, env, k, False{})))), m) == True{} : Bool},
  g: {Nat.is_le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, n), Pc.Cost(c, Pc.Size.mid{}, env, k, False{})))), Nat.add(123n, m)) == True{} : Bool}, i: {Nat.is_le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, n), Pc.Cost(c, Pc.Size.large{}, env, k, False{})))), Nat.add(300n, m)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(q, Block(c, env, n, k)), m) == True{} : Bool}:
  +x = Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, n), Pc.Cost(c, Pc.Size.large{}, env, k, False{}))))
  block.le(q, c, env, n, k, m, h, g, K.le.trans(x, Nat.add(300n, m), Nat.add(5000n, m), i, far(m)))

# Environment lists
# -----------------

# what a block knows of the list e that it captures
def Kept(e: By.Know) -> By.Know:
  match e:
    case By.Know.at{_}:
      By.Know.at{6n}
    case By.Know.list{_, _}:
      By.Know.at{6n}
    case y:
      y

def Know.is_nil(y: By.Know) -> Bool:
  match y:
    case By.Know.nil{}:
      True{}
    case _:
      False{}

def not.nil(-G: Type, -y: By.Know, h: {y == By.Know.nil{} : By.Know}, g: {Know.is_nil(y) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Know.is_nil(y), True{}, Equal.sym(Bool, Know.is_nil(y), False{}, g), Equal.cong(By.Know, Bool, x => Know.is_nil(x), y, By.Know.nil{}, h)))

# the empty list is right for each term
def env.nil(s: Mask(), -z: Pc.Size) -> Pc.Is.env(s, By.Know.nil{}, z):
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def env.kept(s: Mask(), e: By.Know, -z: Pc.Size, -y: Pc.Size, h: Pc.Is.env(s, e, z)) -> Pc.Is.env(s, Kept(e), y):
  match s e:
    case Nil{} +e0:
      %Equal.sym(By.Know, e0, By.Know.nil{}, h) : {Kept(_) == By.Know.nil{} : By.Know}
      {==}
    case Con{_, _} By.Know.at{_}:
      {==}
    case Con{_, _} By.Know.list{_, _}:
      {==}
    case Con{_, _} By.Know.lab{}:
      h
    case Con{_, _} By.Know.nil{}:
      {==}
    case Con{_, _} By.Know.imm{}:
      h

# a list costs at most 7
def list.price(e: By.Know, z: Pc.Size, h: Pc.Is.list(e, z)) -> {Nat.is_le(By.Price(e, Pc.Size.r(z)), 7n) == True{} : Bool}:
  match e z:
    case By.Know.at{_} _:
      h
    case By.Know.list{_, _} Pc.Size.small{}:
      {==}
    case By.Know.list{_, _} Pc.Size.mid{}:
      {==}
    case By.Know.list{_, _} Pc.Size.large{}:
      {==}
    case By.Know.lab{} _:
      {==}
    case By.Know.nil{} _:
      {==}
    case By.Know.imm{} _:
      h

def state.le(k: Nat, late: Bool, z: Pc.Size, h: Pc.State(k, late, z)) -> {Nat.is_le(k, 6n) == True{} : Bool}:
  match late z:
    case False{} _:
      h
    case True{} Pc.Size.small{}:
      K.le.trans(k, 2n, 6n, h, {==})
    case True{} Pc.Size.mid{}:
      K.le.trans(k, 3n, 6n, h, {==})
    case True{} Pc.Size.large{}:
      h

# Thunks
# ------

# the claim for a term that takes no argument, in a function of any size
def Lows(+s: Mask(), +c: Cd.Code, +w: Nat) -> Type:
  Sigma<&1, &1, Pc.Low(False{}, s, c, w, Pc.Size.small{}), _ => Sigma<&1, &1, Pc.Low(False{}, s, c, w, Pc.Size.mid{}), _ => Pc.Low(False{}, s, c, w, Pc.Size.large{})>>

# how much less than w the block of such a term costs
def Gain(s: Mask()) -> Nat:
  Pc.Bare(s, 114n, 252n)

# the block of the code c that has captured the list e
def thunk.block(s: Mask(), +c: Cd.Code, +w: Nat, +e: By.Know, -z: Pc.Size, lows: Lows(s, c, w), +he: Pc.Is.env(s, e, z)) -> {Nat.is_le(Nat.add(Nat.add(Gain(s), Pc.Charge(s)), Block(c, [Kept(e)], 2n, 2n)), w) == True{} : Bool}:
  match s:
    case Nil{}:
      (g1, g2) = lows
      (g3, g4) = g2
      +y = Kept(e)
      block.near(Nat.add(114n, Pc.Charge(Nil{})), c, [y], 2n, 2n, w, Li.lin([Pc.Cost(c, Pc.Size.small{}, [y], 2n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n160()}}}], Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.v{1n}, {==}, (g1(y, 2n, False{}, env.kept(Nil{}, e, z, Pc.Size.small{}, he), {==}), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [y], 2n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n164()}}}], Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.v{1n}}, {==}, (g3(y, 2n, False{}, env.kept(Nil{}, e, z, Pc.Size.mid{}, he), {==}), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [y], 2n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n176()}}}], Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.v{1n}}, {==}, (g4(y, 2n, False{}, env.kept(Nil{}, e, z, Pc.Size.large{}, he), {==}), {==})))
    case Con{+b, +rest}:
      (g1, g2) = lows
      (g3, g4) = g2
      +y = Kept(e)
      block.near(Nat.add(252n, Pc.Charge(Con{b, rest})), c, [y], 2n, 2n, w, Li.lin([Pc.Cost(c, Pc.Size.small{}, [y], 2n, False{}), Pc.Len(rest), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{22n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.v{2n}, {==}, (g1(y, 2n, False{}, env.kept(Con{b, rest}, e, z, Pc.Size.small{}, he), {==}), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [y], 2n, False{}), Pc.Len(rest), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n70()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.v{2n}}, {==}, (g3(y, 2n, False{}, env.kept(Con{b, rest}, e, z, Pc.Size.mid{}, he), {==}), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [y], 2n, False{}), Pc.Len(rest), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n188()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.v{2n}}, {==}, (g4(y, 2n, False{}, env.kept(Con{b, rest}, e, z, Pc.Size.large{}, he), {==}), {==})))

def Exp(c: Cd.Code) -> Cd.Code:
  Cd.Code.exp{c, [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}

def thunk.at(e: By.Know, s: Mask(), z: Pc.Size, late: Bool, +c: Cd.Code, +w: Nat, +k: Nat, lows: Lows(s, c, w), +he: Pc.Is.env(s, e, z), hk: Pc.State(k, late, z)) -> {Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Exp(c), z, [e], k, late), Pc.Charge(s))), Nat.add(w, Pc.Low.pot(True{}, s, z))) == True{} : Bool}:
  match e s z late:
    case By.Know.nil{} Nil{} Pc.Size.small{} False{}:
      Li.lin([Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}, {==}, (thunk.block(Nil{}, c, w, By.Know.nil{}, Pc.Size.small{}, lows, he), (state.le(k, False{}, Pc.Size.small{}, hk), {==})))
    case By.Know.nil{} Nil{} Pc.Size.small{} True{}:
      Li.lin([Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}, {==}, (thunk.block(Nil{}, c, w, By.Know.nil{}, Pc.Size.small{}, lows, he), (state.le(k, True{}, Pc.Size.small{}, hk), {==})))
    case By.Know.nil{} Nil{} Pc.Size.mid{} False{}:
      Li.lin([Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}, {==}, (thunk.block(Nil{}, c, w, By.Know.nil{}, Pc.Size.mid{}, lows, he), (state.le(k, False{}, Pc.Size.mid{}, hk), {==})))
    case By.Know.nil{} Nil{} Pc.Size.mid{} True{}:
      Li.lin([Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}, {==}, (thunk.block(Nil{}, c, w, By.Know.nil{}, Pc.Size.mid{}, lows, he), (state.le(k, True{}, Pc.Size.mid{}, hk), {==})))
    case By.Know.nil{} Nil{} Pc.Size.large{} False{}:
      Li.lin([Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}, {==}, (thunk.block(Nil{}, c, w, By.Know.nil{}, Pc.Size.large{}, lows, he), (state.le(k, False{}, Pc.Size.large{}, hk), {==})))
    case By.Know.nil{} Nil{} Pc.Size.large{} True{}:
      Li.lin([Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n114()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}, {==}, (thunk.block(Nil{}, c, w, By.Know.nil{}, Pc.Size.large{}, lows, he), (state.le(k, True{}, Pc.Size.large{}, hk), {==})))
    case By.Know.nil{} Con{+b, +rest} Pc.Size.small{} False{}:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{8n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.nil{}, Pc.Size.small{}, lows, he), (state.le(k, False{}, Pc.Size.small{}, hk), {==})))
    case By.Know.nil{} Con{+b, +rest} Pc.Size.small{} True{}:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{8n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.nil{}, Pc.Size.small{}, lows, he), (state.le(k, True{}, Pc.Size.small{}, hk), {==})))
    case By.Know.nil{} Con{+b, +rest} Pc.Size.mid{} False{}:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{8n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.nil{}, Pc.Size.mid{}, lows, he), (state.le(k, False{}, Pc.Size.mid{}, hk), {==})))
    case By.Know.nil{} Con{+b, +rest} Pc.Size.mid{} True{}:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{8n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.nil{}, Pc.Size.mid{}, lows, he), (state.le(k, True{}, Pc.Size.mid{}, hk), {==})))
    case By.Know.nil{} Con{+b, +rest} Pc.Size.large{} False{}:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{8n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.nil{}, Pc.Size.large{}, lows, he), (state.le(k, False{}, Pc.Size.large{}, hk), {==})))
    case By.Know.nil{} Con{+b, +rest} Pc.Size.large{} True{}:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.nil{}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{8n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.nil{}, Pc.Size.large{}, lows, he), (state.le(k, True{}, Pc.Size.large{}, hk), {==})))
    case By.Know.at{+x} Con{+b, +rest} Pc.Size.small{} +late0:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.at{6n}], 2n, 2n), w, k, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{2n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.at{x}, Pc.Size.small{}, lows, he), (state.le(k, late0, Pc.Size.small{}, hk), (he, {==}))))
    case By.Know.list{+x1, +x2} Con{+b, +rest} Pc.Size.small{} +late0:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.at{6n}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n37()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{2n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.list{x1, x2}, Pc.Size.small{}, lows, he), (state.le(k, late0, Pc.Size.small{}, hk), {==})))
    case By.Know.at{+x} Con{+b, +rest} Pc.Size.mid{} +late0:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.at{6n}], 2n, 2n), w, k, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{3n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.at{x}, Pc.Size.mid{}, lows, he), (state.le(k, late0, Pc.Size.mid{}, hk), (he, {==}))))
    case By.Know.list{+x1, +x2} Con{+b, +rest} Pc.Size.mid{} +late0:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.at{6n}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n44()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{3n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.list{x1, x2}, Pc.Size.mid{}, lows, he), (state.le(k, late0, Pc.Size.mid{}, hk), {==})))
    case By.Know.at{+x} Con{+b, +rest} Pc.Size.large{} +late0:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.at{6n}], 2n, 2n), w, k, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n43()}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{6n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.at{x}, Pc.Size.large{}, lows, he), (state.le(k, late0, Pc.Size.large{}, hk), (he, {==}))))
    case By.Know.list{+x1, +x2} Con{+b, +rest} Pc.Size.large{} +late0:
      Li.lin([Pc.Len(rest), Block(c, [By.Know.at{6n}], 2n, 2n), w, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n252()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n63()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{6n}}}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}, {==}, (thunk.block(Con{b, rest}, c, w, By.Know.list{x1, x2}, Pc.Size.large{}, lows, he), (state.le(k, late0, Pc.Size.large{}, hk), {==})))
    case By.Know.at{+x} Nil{} +z0 +l0:
      not.nil({Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Exp(c), z0, [By.Know.at{x}], k, l0), Pc.Charge(Nil{}))), Nat.add(w, Pc.Low.pot(True{}, Nil{}, z0))) == True{} : Bool}, By.Know.at{x}, he, {==})
    case By.Know.list{+x1, +x2} Nil{} +z0 +l0:
      not.nil({Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Exp(c), z0, [By.Know.list{x1, x2}], k, l0), Pc.Charge(Nil{}))), Nat.add(w, Pc.Low.pot(True{}, Nil{}, z0))) == True{} : Bool}, By.Know.list{x1, x2}, he, {==})
    case By.Know.lab{} Nil{} +z0 +l0:
      not.nil({Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Exp(c), z0, [By.Know.lab{}], k, l0), Pc.Charge(Nil{}))), Nat.add(w, Pc.Low.pot(True{}, Nil{}, z0))) == True{} : Bool}, By.Know.lab{}, he, {==})
    case By.Know.imm{} Nil{} +z0 +l0:
      not.nil({Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Exp(c), z0, [By.Know.imm{}], k, l0), Pc.Charge(Nil{}))), Nat.add(w, Pc.Low.pot(True{}, Nil{}, z0))) == True{} : Bool}, By.Know.imm{}, he, {==})
    case By.Know.lab{} Con{+b, +rest} +z0 +l0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Exp(c), z0, [By.Know.lab{}], k, l0), Pc.Charge(Con{b, rest}))), Nat.add(w, Pc.Low.pot(True{}, Con{b, rest}, z0))) == True{} : Bool}, he)
    case By.Know.imm{} Con{+b, +rest} +z0 +l0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(Exp(c), z0, [By.Know.imm{}], k, l0), Pc.Charge(Con{b, rest}))), Nat.add(w, Pc.Low.pot(True{}, Con{b, rest}, z0))) == True{} : Bool}, he)

# FACT: a term that runs, as a value or as a thunk
def runs(raw: Bool, z: Pc.Size, +s: Mask(), +c: Cd.Code, +w: Nat, lows: Lows(s, c, w)) -> Pc.Low(raw, s, Pc.Out.of(raw, Nv.Out.run(s, c)), w, z):
  match raw z:
    case False{} Pc.Size.small{}:
      (a, _) = lows
      a
    case False{} Pc.Size.mid{}:
      (_, b) = lows
      (a, _) = b
      a
    case False{} Pc.Size.large{}:
      (_, b) = lows
      (_, a) = b
      a
    case True{} +z0:
      +e => +k => +late => he => hk => thunk.at(e, s, z0, late, c, w, k, lows, he, hk)

# More room
# ---------

def pot.up(s: Mask(), z: Pc.Size) -> {Nat.is_le(Pc.Low.pot(False{}, s, z), Pc.Low.pot(True{}, s, z)) == True{} : Bool}:
  match s z:
    case Nil{} Pc.Size.small{}:
      {==}
    case Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} Pc.Size.large{}:
      {==}
    case Con{_, _} Pc.Size.small{}:
      {==}
    case Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{_, _} Pc.Size.large{}:
      {==}

def up.le(+x: Nat, +w: Nat, +p: Nat, +w2: Nat, +p2: Nat, h: {Nat.is_le(x, Nat.add(w, p)) == True{} : Bool}, g: {Nat.is_le(w, w2) == True{} : Bool}, i: {Nat.is_le(p, p2) == True{} : Bool}) -> {Nat.is_le(x, Nat.add(w2, p2)) == True{} : Bool}:
  Li.lin([x, w, p, w2, p2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (h, (g, (i, {==}))))

# a raw code may cost more, and so may a term of more nodes
def low.up(+s: Mask(), +c: Cd.Code, +w: Nat, +z: Pc.Size, go: Pc.Low(False{}, s, c, w, z)) -> Pc.Low(True{}, s, c, w, z):
  +e => +k => +late => he => hk => up.le(Nat.add(320n, Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s))), w, Pc.Low.pot(False{}, s, z), w, Pc.Low.pot(True{}, s, z), go(e, k, late, he, hk), K.le.refl(w), pot.up(s, z))

def low.more(+raw: Bool, +s: Mask(), +c: Cd.Code, +w: Nat, +w2: Nat, +z: Pc.Size, go: Pc.Low(raw, s, c, w, z), +h: {Nat.is_le(w, w2) == True{} : Bool}) -> Pc.Low(raw, s, c, w2, z):
  +p = Pc.Low.pot(raw, s, z)
  +e => +k => +late => he => hk => up.le(Nat.add(320n, Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s))), w, p, w2, p, go(e, k, late, he, hk), h, K.le.refl(p))

def claim.le(s: Mask(), z: Pc.Size, +x: Nat, +w: Nat, +j: Nat, h: {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(x, Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}, g: {Nat.is_le(156n, j) == True{} : Bool}) -> {Nat.is_le(Nat.add(320n, Nat.add(x, Pc.Charge(s))), Nat.add(Nat.add(j, w), Pc.Low.pot(False{}, s, z))) == True{} : Bool}:
  match s z:
    case Nil{} Pc.Size.small{}:
      Li.lin([x, w, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}}, Li.Hy{1n, Li.Ex.k{Nu.n156()}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n160()}}, {==}, (h, (g, {==})))
    case Nil{} Pc.Size.mid{}:
      Li.lin([x, w, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}}, Li.Hy{1n, Li.Ex.k{Nu.n156()}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n164()}}, {==}, (h, (g, {==})))
    case Nil{} Pc.Size.large{}:
      Li.lin([x, w, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}}, Li.Hy{1n, Li.Ex.k{Nu.n156()}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n176()}}, {==}, (h, (g, {==})))
    case Con{+b, +rest} Pc.Size.small{}:
      Li.lin([x, Pc.Len(rest), w, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.k{Nu.n156()}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Ex.k{22n}}, {==}, (h, (g, {==})))
    case Con{+b, +rest} Pc.Size.mid{}:
      Li.lin([x, Pc.Len(rest), w, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.k{Nu.n156()}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n70()}}, {==}, (h, (g, {==})))
    case Con{+b, +rest} Pc.Size.large{}:
      Li.lin([x, Pc.Len(rest), w, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.k{Nu.n156()}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n188()}}, {==}, (h, (g, {==})))

# a term that can wait for arguments, but has none here
def low.claim(+s: Mask(), +c: Cd.Code, +w: Nat, +j: Nat, +z: Pc.Size, go: Pc.Claim(Nil{}, None{}, False{}, 0n, s, c, w, z), +g: {Nat.is_le(156n, j) == True{} : Bool}) -> Pc.Low(False{}, s, c, Nat.add(j, w), z):
  +e => +k => +late => he => hk => claim.le(s, z, Pc.Cost(c, z, [e], k, late), w, j, go(e, By.Know.nil{}, By.Know.nil{}, k, late, (he, hk)), g)

# FACT: the same in a function of any size
def lows.claims(+s: Mask(), +c: Cd.Code, +w: Nat, +j: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w), +g: {Nat.is_le(156n, j) == True{} : Bool}) -> Lows(s, c, Nat.add(j, w)):
  (g1, g2) = go
  (g3, g4) = g2
  (low.claim(s, c, w, j, Pc.Size.small{}, g1, g), (low.claim(s, c, w, j, Pc.Size.mid{}, g3, g), low.claim(s, c, w, j, Pc.Size.large{}, g4, g)))

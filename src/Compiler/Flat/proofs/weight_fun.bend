# flat: a function as a value, and in the case tree of a def
# =========================================================
#
# The code of a function finds its argument in the pending list. As a value it is a cell with
# this code; in the case tree it runs when an argument waits, else the def waits for one.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./weight_nums.bend as Nu
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_kit.bend as Kt

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# As a value
# ----------

# the pending list that the code of a function makes from its argument
def Near() -> By.Know:
  By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}}

# with this list the code may cost less than with any
def Near.pot(s: List<&2, Bool>, +z: Pc.Size) -> Nat:
  Pc.Bare(s, Pc.Size.pick(z, 148n, 260n, 322n), Pc.Size.pick(z, 10n, 124n, 322n))

def Near.cost(+c: Cd.Code, y: By.Know, +z: Pc.Size) -> Nat:
  Pc.Cost(c, z, [y, Near(), By.Know.nil{}], 2n, False{})

def Body(+s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size) -> Type:
  @+y: By.Know -> Pc.Is.env(s, y, z) -> {Nat.is_le(Nat.add(320n, Nat.add(Near.cost(c, y, z), Pc.Charge(s))), Nat.add(w, Near.pot(s, z))) == True{} : Bool}

def Bodies(+s: List<&2, Bool>, +c: Cd.Code, +w: Nat) -> Type:
  Sigma<&1, &1, Body(s, c, w, Pc.Size.small{}), _ => Sigma<&1, &1, Body(s, c, w, Pc.Size.mid{}), _ => Body(s, c, w, Pc.Size.large{})>>

# the block of a function is no larger than its three forms
def block.le(c: Cd.Code, +dead: Bool, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +y: Nat, +z: Nat) -> {Nat.is_le(By.Block.cost(Nv.Fun.code(dead, c), env, nw, k, x, y, z), By.Fun.cost(nw, x, y, z)) == True{} : Bool}:
  match c:
    case Cd.Code.stuck{}:
      +a = Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))
      +b = Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), y)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, nw), z)), 5000n))
      K.le.trans(13n, a, Nat.max(a, b), {==}, Kt.max.l(a, b))
    case Cd.Code.ret{_}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.lit{_}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.eval{_}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.app{_, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.apply{_, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.call{_, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.jump{_}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.push{_, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.tup{_, _, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.con{_, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.clo{_, _, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.exp{_, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.pap{_, _, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.open{_, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.split{_, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.unpair{_, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.data{_, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.mat{_, _, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.case{_, _, _, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.rfl{_, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.min{_, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.cut{_, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))
    case Cd.Code.more{_, _, _}:
      K.le.refl(By.Fun.cost(nw, x, y, z))

def Value(+dead: Bool, +c: Cd.Code) -> Cd.Code:
  Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}

# with no environment list the function is a constant
def value.nil(s: List<&2, Bool>, z: Pc.Size, late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), st0: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [By.Know.nil{}], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  match s z late:
    case Nil{} Pc.Size.small{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(336n, Nat.add(0n, Nat.add(Nat.mul(2n, k), 0n)))
      +m = Nat.add(w, 264n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n148()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n260()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Nil{} Pc.Size.small{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(344n, Nat.add(0n, Nat.add(Nat.mul(2n, k), 0n)))
      +m = Nat.add(w, 264n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n148()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n260()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Nil{} Pc.Size.mid{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(336n, Nat.add(0n, Nat.add(Nat.mul(2n, k), 0n)))
      +m = Nat.add(w, 320n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n148()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n260()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Nil{} Pc.Size.mid{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(346n, Nat.add(0n, Nat.add(Nat.mul(2n, k), 0n)))
      +m = Nat.add(w, 320n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n148()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n260()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n320()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Nil{} Pc.Size.large{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(336n, Nat.add(0n, Nat.add(Nat.mul(2n, k), 0n)))
      +m = Nat.add(w, 280n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n148()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n260()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Nil{} Pc.Size.large{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(351n, Nat.add(0n, Nat.add(Nat.mul(2n, k), 0n)))
      +m = Nat.add(w, 280n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n148()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n260()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n280()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Con{+b0, +s0} Pc.Size.small{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(336n, Nat.add(0n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 170n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Con{+b0, +s0} Pc.Size.small{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(344n, Nat.add(0n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 170n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n344()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Con{+b0, +s0} Pc.Size.mid{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(336n, Nat.add(0n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 192n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Con{+b0, +s0} Pc.Size.mid{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(346n, Nat.add(0n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 192n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n346()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Con{+b0, +s0} Pc.Size.large{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(336n, Nat.add(0n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 238n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n336()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case Con{+b0, +s0} Pc.Size.large{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.nil{}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.nil{}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.nil{}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(351n, Nat.add(0n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 238n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (Kt.words.le(dead), (n1(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.nil{}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.nil{}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n351()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (hf, (block.le(c, dead, [By.Know.nil{}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))

# else it is a cell with the list
def value.held(e: By.Know, z: Pc.Size, late: Bool, +b0: Bool, +s0: List<&2, Bool>, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(Con{b0, s0}, c, w), env0: Pc.Is.list(e, z), st0: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z))) == True{} : Bool}:
  match e z late:
    case By.Know.at{+v} Pc.Size.small{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(373n, Nat.add(v, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 170n)
      +st = st0
      +env = env0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, (env, {==}))))))
      Li.lin([v, k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{2n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n170()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.at{+v} Pc.Size.small{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(373n, Nat.add(v, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 170n)
      +st = st0
      +env = env0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, (env, {==}))))))
      Li.lin([v, k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{2n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n170()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.at{+v} Pc.Size.mid{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(382n, Nat.add(v, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 192n)
      +st = st0
      +env = env0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, (env, {==}))))))
      Li.lin([v, k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{3n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n192()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.at{+v} Pc.Size.mid{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(382n, Nat.add(v, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 192n)
      +st = st0
      +env = env0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, (env, {==}))))))
      Li.lin([v, k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{3n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n192()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.at{+v} Pc.Size.large{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(406n, Nat.add(v, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 238n)
      +st = st0
      +env = env0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, (env, {==}))))))
      Li.lin([v, k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n43()}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{6n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n238()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.at{+v} Pc.Size.large{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(406n, Nat.add(v, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 238n)
      +st = st0
      +env = env0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, (env, {==}))))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k, v], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, (env, {==}))))))
      Li.lin([v, k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n43()}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{6n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n238()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.list{_, _} Pc.Size.small{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(373n, Nat.add(2n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 170n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{2n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.list{_, _} Pc.Size.small{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(373n, Nat.add(2n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 170n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n373()}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{2n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n170()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.list{_, _} Pc.Size.mid{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(382n, Nat.add(3n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 192n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.list{_, _} Pc.Size.mid{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(382n, Nat.add(3n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 192n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n382()}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n192()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.list{_, _} Pc.Size.large{} False{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(406n, Nat.add(6n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 238n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n43()}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{6n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.list{_, _} Pc.Size.large{} True{}:
      (n1, n2) = near
      (n3, n4) = n2
      +x1 = Near.cost(c, By.Know.at{6n}, Pc.Size.small{})
      +x2 = Near.cost(c, By.Know.at{6n}, Pc.Size.mid{})
      +x3 = Near.cost(c, By.Know.at{6n}, Pc.Size.large{})
      +nw = By.Fun.words(dead)
      +b = By.Block.cost(Nv.Fun.code(dead, c), [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3)
      +f = By.Fun.cost(nw, 34n+x1, 39n+x2, 54n+x3)
      +q = Nat.add(406n, Nat.add(6n, Nat.add(Nat.mul(2n, k), Pc.Charge(Con{b0, s0}))))
      +m = Nat.add(w, 238n)
      +st = st0
      +hf = Kt.with.near(q, nw, 34n+x1, 39n+x2, 54n+x3, m,
        Li.lin([nw, x1, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{10n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n34()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (Kt.words.le(dead), (n1(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x2, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n124()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n3(By.Know.at{6n}, {==}), (st, {==})))),
        Li.lin([nw, x3, Pc.Charge(Con{b0, s0}), w, k], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n322()}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nu.n54()}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, {==}, (Kt.words.le(dead), (n4(By.Know.at{6n}, {==}), (st, {==})))))
      Li.lin([k, Pc.Charge(Con{b0, s0}), f, w, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n406()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n43()}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{6n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n238()}}, {==}, (hf, (block.le(c, dead, [By.Know.at{6n}, By.Know.at{2n}], nw, 2n, 34n+x1, 39n+x2, 54n+x3), {==})))
    case By.Know.nil{} +z0 +late0:
      value.nil(Con{b0, s0}, z0, late0, dead, c, w, k, near, st0)
    case By.Know.lab{} +z0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z0, [By.Know.lab{}], k, late0), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z0))) == True{} : Bool}, env0)
    case By.Know.imm{} +z0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z0, [By.Know.imm{}], k, late0), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z0))) == True{} : Bool}, env0)

def value.any(s: List<&2, Bool>, +e: By.Know, +z: Pc.Size, +late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), env: Pc.Is.env(s, e, z), st: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  match s:
    case Nil{}:
      %Equal.sym(By.Know, e, By.Know.nil{}, env) : {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [_], k, late), 0n))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Nil{}, z))) == True{} : Bool}
      value.nil(Nil{}, z, late, dead, c, w, k, near, st)
    case Con{+b0, +s0}:
      value.held(e, z, late, b0, s0, dead, c, w, k, near, env, st)

def value.at(+s: List<&2, Bool>, +e: By.Know, +z: Pc.Size, +late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), h: K.P2(Pc.Is.env(s, e, z), Pc.State(k, late, z))) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  (env, st) = h
  value.any(s, e, z, late, dead, c, w, k, near, env, st)

# LEMMA: a function as a value
def value(raw: Bool, +z: Pc.Size, +n: Nat, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, near: Bodies(s, c, w)) ->
  Pc.Claim(Nil{}, None{}, False{}, n, s, Pc.Out.of(raw, Nv.Fun.out(Nil{}, None{}, dead, s, c)), w, z):
  match raw:
    case False{}:
      +e => +p => +a => +k => +late => h => value.at(s, e, z, late, dead, c, w, k, near, h)
    case True{}:
      +e => +p => +a => +k => +late => h => value.at(s, e, z, late, dead, c, w, k, near, h)

# In the case tree of a def
# -------------------------

def Tree(+k0: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code) -> Cd.Code:
  Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k0, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}

# own: what the code costs with an argument
def tree.at(p: By.Know, z: Pc.Size, path: Bool, late: Bool, +k0: List<&2, Word(8n)>, +dead: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +a: By.Know, +k: Nat, +hp: Pc.Is.list(p, z), +ha: {Nat.is_le(By.Price(a, Pc.Size.r(z)), 7n) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, hl: {late == False{} : Bool},
  +own: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot([Nv.Pend.arg{False{}}], Some{k0}, path, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path, s, z))) == True{} : Bool}:
  match p z path late:
    case By.Know.at{+v} Pc.Size.small{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.small{}, [e, By.Know.at{v}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 1n), k, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n246()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n396()}}, {==}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.small{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.small{}, [e, By.Know.at{v}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 1n), k, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n494()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n588()}}, {==}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.mid{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.at{v}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 2n), k, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.k{3n}}}}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n406()}}, {==}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.mid{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.at{v}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 2n), k, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n528()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.k{3n}}}}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n632()}}, {==}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.large{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.large{}, [e, By.Know.at{v}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 5n), k, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n406()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.k{6n}}}}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n534()}}, {==}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.large{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.large{}, [e, By.Know.at{v}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 5n), k, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{0n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n410()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{0n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.k{6n}}}}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n538()}}, {==}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.list{+x, +t} Pc.Size.small{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{x, t}, a], k, False{}), Pc.Charge(s), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n246()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n396()}}, {==}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.small{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{x, t}, a], k, False{}), Pc.Charge(s), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n494()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n588()}}, {==}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.mid{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{x, t}, a], k, False{}), Pc.Charge(s), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n406()}}, {==}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.mid{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{x, t}, a], k, False{}), Pc.Charge(s), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n528()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n632()}}, {==}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.large{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{x, t}, a], k, False{}), Pc.Charge(s), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n406()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n534()}}, {==}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.large{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{x, t}, a], k, False{}), Pc.Charge(s), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{0n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n410()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{0n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n538()}}, {==}, (own, {==}))
    case By.Know.nil{} Pc.Size.small{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.small{}, [e, By.Know.nil{}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 1n), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n246()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.k{2n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n396()}}, {==}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.small{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.small{}, [e, By.Know.nil{}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 1n), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n494()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.k{2n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n588()}}, {==}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.mid{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.nil{}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 2n), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n264()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.k{3n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n406()}}, {==}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.mid{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.nil{}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 2n), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n528()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.k{3n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n632()}}, {==}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.large{} False{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.large{}, [e, By.Know.nil{}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 5n), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n406()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.k{6n}}}}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n534()}}, {==}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.large{} True{} False{}:
      Li.lin([n, Pc.Cost(c, Pc.Size.large{}, [e, By.Know.nil{}, a], k, False{}), Pc.Charge(s), w, By.Price(a, 5n), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{0n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n410()}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.k{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{0n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.k{6n}}}}}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n538()}}, {==}, (own, (ha, (hk, {==}))))
    case By.Know.lab{} +z0 +path0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, By.Know.lab{}, a], k, late0), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == True{} : Bool}, hp)
    case By.Know.imm{} +z0 +path0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, By.Know.imm{}, a], k, late0), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == True{} : Bool}, hp)
    case By.Know.at{+v} +z0 +path0 True{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, By.Know.at{v}, a], k, True{}), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hl))
    case By.Know.list{+x, +t} +z0 +path0 True{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, By.Know.list{x, t}, a], k, True{}), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hl))
    case By.Know.nil{} +z0 +path0 True{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, By.Know.nil{}, a], k, True{}), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hl))

def tree.of(+z: Pc.Size, +path: Bool, +late: Bool, +k0: List<&2, Word(8n)>, +dead: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, h: Pc.Place(Nil{}, Some{k0}, s, e, p, a, k, late, z),
  +own: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot([Nv.Pend.arg{False{}}], Some{k0}, path, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (_, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  tree.at(p, z, path, late, k0, dead, n, s, c, w, e, a, k, hp, ha, hk, hl, own)

# LEMMA: a function in the case tree
def tree(raw: Bool, +z: Pc.Size, +path: Bool, +k0: List<&2, Word(8n)>, +n: Nat, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, own: Pc.Claim([Nv.Pend.arg{False{}}], Some{k0}, path, n, s, c, w, z)) ->
  Pc.Claim(Nil{}, Some{k0}, path, n, s, Pc.Out.of(raw, Nv.Fun.out(Nil{}, Some{k0}, dead, s, c)), w, z):
  match raw:
    case False{}:
      +e => +p => +a => +k => +late => +h => tree.of(z, path, late, k0, dead, n, s, c, w, e, p, a, k, h, own(e, p, a, k, late, h))
    case True{}:
      +e => +p => +a => +k => +late => +h => tree.of(z, path, late, k0, dead, n, s, c, w, e, p, a, k, h, own(e, p, a, k, late, h))

# LEMMA: with arguments that wait it is its own code
def wait(raw: Bool, -z: Pc.Size, -path: Bool, +d: Nv.Pend, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), -n: Nat, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, -w: Nat, own: Pc.Claim(Con{d, rest}, me, path, n, s, c, w, z)) ->
  Pc.Claim(Con{d, rest}, me, path, n, s, Pc.Out.of(raw, Nv.Fun.out(Con{d, rest}, me, dead, s, c)), w, z):
  match raw:
    case False{}:
      own
    case True{}:
      own

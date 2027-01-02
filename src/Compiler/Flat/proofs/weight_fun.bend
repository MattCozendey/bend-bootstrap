# flat: a function as a value, and in the case tree of a def
# =========================================================
#
# The code of a function finds its argument in the pending list. As a value it is a cell with
# this code; in the case tree it runs when an argument waits, else the def waits for one.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./weight_nums.bend as Nu
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_kit.bend as Kt

# As a value
# ----------

# the pending list that the code of a function makes from its argument
def Near() -> By.Know:
  By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}}

# with this list the code may cost less than with any
def Near.pot(s: List<&2, Bool>, +z: Pc.Size) -> Nat:
  Pc.Bare(s, Pc.Size.pick(z, 148n, 260n, 322n), Pc.Size.pick(z, 12n, 124n, 322n))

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

# what the block of a function leaves of its room, with the list y or without one
def Left(s: List<&2, Bool>) -> Nat:
  Pc.Bare(s, 86n, 222n)

def Blocks(+dead: Bool, +c: Cd.Code, +y: By.Know) -> Nat:
  +f = Nv.Fun.code(dead, c)
  +env = {[y, By.Know.at{2n}] : List<&2, By.Know>}
  By.Block.cost(f, env, By.Fun.words(dead), 2n, Pc.Cost(f, Pc.Size.small{}, env, 2n, False{}), Pc.Cost(f, Pc.Size.mid{}, env, 2n, False{}), Pc.Cost(f, Pc.Size.large{}, env, 2n, False{}))

def near.small(s: List<&2, Bool>) -> L.Le(Nat.add(Left(s), Nat.add(86n, Near.pot(s, Pc.Size.small{}))), Nu.n320()):
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def near.mid(s: List<&2, Bool>) -> L.Le(Nat.add(Left(s), Nat.add(96n, Near.pot(s, Pc.Size.mid{}))), Nat.add(Nu.n320(), Nu.n123())):
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def near.large(s: List<&2, Bool>) -> L.Le(Nat.add(Left(s), Nat.add(125n, Near.pot(s, Pc.Size.large{}))), Nat.add(Nu.n320(), Nu.n400())):
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def block.room(+s: List<&2, Bool>, +dead: Bool, +c: Cd.Code, +w: Nat, +y: By.Know, near: Bodies(s, c, w), h1: Pc.Is.env(s, y, Pc.Size.small{}), h2: Pc.Is.env(s, y, Pc.Size.mid{}), h3: Pc.Is.env(s, y, Pc.Size.large{})) ->
  L.Le(Nat.add(Left(s), Nat.add(Blocks(dead, c, y), Pc.Charge(s))), w):
  (n1, n2) = near
  (n3, n4) = n2
  +x1 = Near.cost(c, y, Pc.Size.small{})
  +x2 = Near.cost(c, y, Pc.Size.mid{})
  +x3 = Near.cost(c, y, Pc.Size.large{})
  +nw = By.Fun.words(dead)
  +b = Blocks(dead, c, y)
  +f = By.Fun.cost(nw, 36n+x1, 41n+x2, 56n+x3)
  +hb = {block.le(c, dead, [y, By.Know.at{2n}], nw, 2n, 36n+x1, 41n+x2, 56n+x3) : L.Le(b, f)}
  +d = Left(s)
  +u = Pc.Charge(s)
  +hf = Kt.with.near(Nat.add(d, u), nw, 36n+x1, 41n+x2, 56n+x3, w,
    L.le([nw, x1, u, w, d, Near.pot(s, Pc.Size.small{})], [L.F{L.M{2n, L.V{0n}}, L.C{8n}}, L.F{L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.V{5n}}}, L.F{L.P{L.V{4n}, L.P{L.C{86n}, L.V{5n}}}, L.C{Nu.n320()}}],
      L.P{L.P{L.V{4n}, L.V{2n}}, L.P{L.C{42n}, L.P{L.M{2n, L.V{0n}}, L.P{L.C{36n}, L.V{1n}}}}}, L.V{3n}, (Kt.words.le(dead), (n1(y, h1), (near.small(s), {==})))),
    L.le([nw, x2, u, w, d, Near.pot(s, Pc.Size.mid{})], [L.F{L.M{2n, L.V{0n}}, L.C{8n}}, L.F{L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.V{5n}}}, L.F{L.P{L.V{4n}, L.P{L.C{96n}, L.V{5n}}}, L.P{L.C{Nu.n320()}, L.C{Nu.n123()}}}],
      L.P{L.P{L.V{4n}, L.V{2n}}, L.P{L.C{47n}, L.P{L.M{2n, L.V{0n}}, L.P{L.C{41n}, L.V{1n}}}}}, L.P{L.C{Nu.n123()}, L.V{3n}}, (Kt.words.le(dead), (n3(y, h2), (near.mid(s), {==})))),
    L.le([nw, x3, u, w, d, Near.pot(s, Pc.Size.large{})], [L.F{L.M{2n, L.V{0n}}, L.C{8n}}, L.F{L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.V{5n}}}, L.F{L.P{L.V{4n}, L.P{L.C{125n}, L.V{5n}}}, L.P{L.C{Nu.n320()}, L.C{Nu.n400()}}}],
      L.P{L.P{L.V{4n}, L.V{2n}}, L.P{L.C{61n}, L.P{L.M{2n, L.V{0n}}, L.P{L.C{56n}, L.V{1n}}}}}, L.P{L.C{Nu.n400()}, L.V{3n}}, (Kt.words.le(dead), (n4(y, h3), (near.large(s), {==})))))
  L.le([u, f, w, b, d], [L.F{L.P{L.P{L.V{4n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.F{L.V{3n}, L.V{1n}}], L.P{L.V{4n}, L.P{L.V{3n}, L.V{0n}}}, L.V{2n}, (hf, (hb, {==})))

# the bytes before the next call, and the frame twice
def late.pay(z: Pc.Size, late: Bool, +k: Nat, +st: Pc.State(k, late, z)) -> L.Le(Nat.add(By.Late(late, Pc.Size.r(z), Pc.Size.o(z)), Nat.mul(2n, k)), Pc.Size.pick(z, 12n, 16n, 27n)):
  match z late:
    case Pc.Size.small{} False{}:
      L.le([k], [L.W{2n, L.V{0n}, L.C{6n}}], L.P{L.C{0n}, L.M{2n, L.V{0n}}}, L.C{12n}, (st, {==}))
    case Pc.Size.mid{} False{}:
      L.le([k], [L.W{2n, L.V{0n}, L.C{6n}}], L.P{L.C{0n}, L.M{2n, L.V{0n}}}, L.C{16n}, (st, {==}))
    case Pc.Size.large{} False{}:
      L.le([k], [L.W{2n, L.V{0n}, L.C{6n}}], L.P{L.C{0n}, L.M{2n, L.V{0n}}}, L.C{27n}, (st, {==}))
    case Pc.Size.small{} True{}:
      L.le([k], [L.W{2n, L.V{0n}, L.C{2n}}], L.P{L.C{8n}, L.M{2n, L.V{0n}}}, L.C{12n}, (st, {==}))
    case Pc.Size.mid{} True{}:
      L.le([k], [L.W{2n, L.V{0n}, L.C{3n}}], L.P{L.C{10n}, L.M{2n, L.V{0n}}}, L.C{16n}, (st, {==}))
    case Pc.Size.large{} True{}:
      L.le([k], [L.W{2n, L.V{0n}, L.C{6n}}], L.P{L.C{15n}, L.M{2n, L.V{0n}}}, L.C{27n}, (st, {==}))

def late.six(z: Pc.Size, late: Bool, +k: Nat, +st: Pc.State(k, late, z)) -> L.Le(k, 6n):
  match z late:
    case Pc.Size.small{} False{}:
      st
    case Pc.Size.mid{} False{}:
      st
    case Pc.Size.large{} False{}:
      st
    case Pc.Size.small{} True{}:
      K.le.trans(k, 2n, 6n, st, {==})
    case Pc.Size.mid{} True{}:
      K.le.trans(k, 3n, 6n, st, {==})
    case Pc.Size.large{} True{}:
      st

def nil.pot(s: List<&2, Bool>, z: Pc.Size) -> L.Le(Nat.add(Nu.n336(), Pc.Size.pick(z, 12n, 16n, 27n)), Nat.add(Left(s), Pc.Pot(Nil{}, None{}, False{}, s, z))):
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

# with no environment list the function is a constant
def value.nil(+s: List<&2, Bool>, +z: Pc.Size, +late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), st0: Pc.State(k, late, z), h1: Pc.Is.env(s, By.Know.nil{}, Pc.Size.small{}), h2: Pc.Is.env(s, By.Know.nil{}, Pc.Size.mid{}), h3: Pc.Is.env(s, By.Know.nil{}, Pc.Size.large{})) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [By.Know.nil{}], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  +l = By.Late(late, Pc.Size.r(z), Pc.Size.o(z))
  L.le([Blocks(dead, c, By.Know.nil{}), Pc.Charge(s), w, l, k, Pc.Size.pick(z, 12n, 16n, 27n), Left(s), Pc.Pot(Nil{}, None{}, False{}, s, z)],
    [L.F{L.P{L.V{6n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.V{3n}, L.M{2n, L.V{4n}}}, L.V{5n}}, L.F{L.P{L.C{Nu.n336()}, L.V{5n}}, L.P{L.V{6n}, L.V{7n}}}],
    L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{0n}, L.P{L.V{0n}, L.P{L.C{8n}, L.P{L.V{3n}, L.P{L.M{2n, L.V{4n}}, L.C{8n}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.V{7n}},
    (block.room(s, dead, c, w, By.Know.nil{}, near, h1, h2, h3), (late.pay(z, late, k, st0), (nil.pot(s, z), {==}))))

def held.pot(z: Pc.Size) -> L.Le(Nat.add(158n, Nat.add(Nat.mul(6n, Pc.Size.r(z)), Nat.mul(3n, Pc.Size.o(z)))), Pc.Size.pick(z, 170n, 192n, 238n)):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# else it is a cell with the list, which x bytes push
def held.sum(+z: Pc.Size, +b: Nat, +u: Nat, +w: Nat, +k: Nat, +x: Nat, hx: L.Le(x, 7n), hk: L.Le(k, 6n), h: L.Le(Nat.add(222n, Nat.add(b, u)), w)) ->
  L.Le(Nat.add(320n, Nat.add(0n, Nat.add(Nat.add(Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Pc.Size.r(z)), Pc.Size.o(z))), Nat.add(Nat.add(4n, Nat.add(Pc.Size.r(z), Pc.Size.o(z))), Nat.add(x, 0n))),
    Nat.add(b, Nat.add(8n, Nat.add(Nat.add(5n, Nat.add(Pc.Size.r(z), Pc.Size.o(z))), Nat.add(Nat.mul(2n, k), 1n+Pc.Size.r(z)))))), u))), Nat.add(w, Pc.Size.pick(z, 170n, 192n, 238n))):
  +r = Pc.Size.r(z)
  +o = Pc.Size.o(z)
  L.le([b, u, w, k, x, r, o, Pc.Size.pick(z, 170n, 192n, 238n)],
    [L.F{L.P{L.C{222n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.W{2n, L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{7n}}, L.F{L.P{L.C{158n}, L.P{L.M{6n, L.V{5n}}, L.M{3n, L.V{6n}}}}, L.V{7n}}],
    L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.P{L.P{L.C{23n}, L.P{L.M{3n, L.V{5n}}, L.V{6n}}}, L.P{L.P{L.C{4n}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.V{4n}, L.C{0n}}}},
      L.P{L.V{0n}, L.P{L.C{8n}, L.P{L.P{L.C{5n}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.M{2n, L.V{3n}}, L.P{L.C{1n}, L.V{5n}}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.V{7n}}, (h, (hk, (hx, (held.pot(z), {==})))))

def new.seven(z: Pc.Size) -> L.Le(1n+Pc.Size.r(z), 7n):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def value.held(e: By.Know, +z: Pc.Size, +late: Bool, +b0: Bool, +s0: List<&2, Bool>, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(Con{b0, s0}, c, w), env0: Pc.Is.list(e, z), st0: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z))) == True{} : Bool}:
  match e:
    case By.Know.at{+v}:
      held.sum(z, Blocks(dead, c, By.Know.at{6n}), Pc.Charge(Con{b0, s0}), w, k, v, env0, late.six(z, late, k, st0), block.room(Con{b0, s0}, dead, c, w, By.Know.at{6n}, near, {==}, {==}, {==}))
    case By.Know.list{_, _}:
      held.sum(z, Blocks(dead, c, By.Know.at{6n}), Pc.Charge(Con{b0, s0}), w, k, 1n+Pc.Size.r(z), new.seven(z), late.six(z, late, k, st0), block.room(Con{b0, s0}, dead, c, w, By.Know.at{6n}, near, {==}, {==}, {==}))
    case By.Know.nil{}:
      value.nil(Con{b0, s0}, z, late, dead, c, w, k, near, st0, {==}, {==}, {==})
    case By.Know.lab{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z))) == True{} : Bool}, env0)
    case By.Know.imm{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(Con{b0, s0})))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, Con{b0, s0}, z))) == True{} : Bool}, env0)

def value.any(s: List<&2, Bool>, +e: By.Know, +z: Pc.Size, +late: Bool, +dead: Bool, +c: Cd.Code, +w: Nat, +k: Nat, near: Bodies(s, c, w), env: Pc.Is.env(s, e, z), st: Pc.State(k, late, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [e], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  match s:
    case Nil{}:
      %Equal.sym(By.Know, e, By.Know.nil{}, env) : {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Value(dead, c), z, [_], k, late), 0n))), Nat.add(w, Pc.Pot(s, None{}, False{}, s, z))) == True{} : Bool}
      value.nil(s, z, late, dead, c, w, k, near, st, {==}, {==}, {==})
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
def tree.at(p: By.Know, z: Pc.Size, path: Bool, late: Bool, +k0: List<&2, Word(8n)>, +dead: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +a: By.Know, +k: Nat, +hp: Pc.Is.list(p, z), +ha: {Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, hl: {late == False{} : Bool},
  +own: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot([Nv.Pend.arg{False{}}], Some{k0}, path, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path, s, z))) == True{} : Bool}:
  match p z path late:
    case By.Know.at{+v} Pc.Size.small{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w, By.Price(a, 1n), k, v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n246()}}}, L.F{L.V{3n}, L.C{8n}}, L.W{2n, L.V{4n}, L.C{6n}}, L.F{L.V{5n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.P{L.C{13n}, L.P{L.V{5n}, L.P{L.V{0n}, L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{8n}, L.P{L.C{8n}, L.P{L.M{2n, L.V{4n}}, L.C{2n}}}}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n396()}}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.small{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w, By.Price(a, 1n), k, v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{278n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n494()}}}, L.F{L.V{4n}, L.C{2n}}, L.W{2n, L.V{5n}, L.C{6n}}, L.F{L.V{6n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{278n, L.V{0n}}, L.C{0n}}, L.P{L.P{L.C{13n}, L.P{L.V{6n}, L.P{L.V{1n}, L.P{L.C{Nu.n35()}, L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.C{8n}, L.P{L.M{2n, L.V{5n}}, L.C{2n}}}}}}}}}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n588()}}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.mid{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w, By.Price(a, 2n), k, v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{261n}}}, L.F{L.V{3n}, L.C{8n}}, L.W{2n, L.V{4n}, L.C{6n}}, L.F{L.V{5n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.P{L.C{13n}, L.P{L.V{5n}, L.P{L.V{0n}, L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{8n}, L.P{L.C{10n}, L.P{L.M{2n, L.V{4n}}, L.C{3n}}}}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n406()}}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.mid{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w, By.Price(a, 2n), k, v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{Nu.n273(), L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n528()}}}, L.F{L.V{4n}, L.C{2n}}, L.W{2n, L.V{5n}, L.C{6n}}, L.F{L.V{6n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{Nu.n273(), L.V{0n}}, L.C{0n}}, L.P{L.P{L.C{13n}, L.P{L.V{6n}, L.P{L.V{1n}, L.P{L.C{Nu.n41()}, L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.C{10n}, L.P{L.M{2n, L.V{5n}}, L.C{3n}}}}}}}}}, L.V{2n}}}}, L.P{L.V{3n}, L.C{630n}}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.large{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w, By.Price(a, 5n), k, v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{407n}}}, L.F{L.V{3n}, L.C{8n}}, L.W{2n, L.V{4n}, L.C{6n}}, L.F{L.V{5n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.P{L.C{13n}, L.P{L.V{5n}, L.P{L.V{0n}, L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{8n}, L.P{L.C{15n}, L.P{L.M{2n, L.V{4n}}, L.C{6n}}}}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n534()}}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.at{+v} Pc.Size.large{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w, By.Price(a, 5n), k, v], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{12n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{419n}}}, L.F{L.V{4n}, L.C{2n}}, L.W{2n, L.V{5n}, L.C{6n}}, L.F{L.V{6n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{12n, L.V{0n}}, L.C{0n}}, L.P{L.P{L.C{13n}, L.P{L.V{6n}, L.P{L.V{1n}, L.P{L.C{Nu.n57()}, L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.C{15n}, L.P{L.M{2n, L.V{5n}}, L.C{6n}}}}}}}}}, L.V{2n}}}}, L.P{L.V{3n}, L.C{539n}}, (own, (ha, (hk, (hp, {==})))))
    case By.Know.list{+x, +t} Pc.Size.small{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n246()}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n396()}}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.small{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{278n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n494()}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{278n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n588()}}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.mid{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{261n}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n406()}}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.mid{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{Nu.n273(), L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n528()}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{Nu.n273(), L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{630n}}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.large{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{407n}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n534()}}, (own, {==}))
    case By.Know.list{+x, +t} Pc.Size.large{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{12n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{419n}}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{12n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{539n}}, (own, {==}))
    case By.Know.nil{} Pc.Size.small{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w, By.Price(a, 1n), k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n246()}}}, L.F{L.V{3n}, L.C{8n}}, L.W{2n, L.V{4n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{8n}, L.P{L.C{8n}, L.P{L.M{2n, L.V{4n}}, L.C{2n}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n396()}}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.small{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w, By.Price(a, 1n), k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{278n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n494()}}}, L.F{L.V{4n}, L.C{2n}}, L.W{2n, L.V{5n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{278n, L.V{0n}}, L.C{0n}}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.C{8n}, L.P{L.M{2n, L.V{5n}}, L.C{2n}}}}}}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n588()}}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.mid{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w, By.Price(a, 2n), k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{261n}}}, L.F{L.V{3n}, L.C{8n}}, L.W{2n, L.V{4n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{8n}, L.P{L.C{10n}, L.P{L.M{2n, L.V{4n}}, L.C{3n}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n406()}}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.mid{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w, By.Price(a, 2n), k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{Nu.n273(), L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{Nu.n528()}}}, L.F{L.V{4n}, L.C{2n}}, L.W{2n, L.V{5n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{Nu.n273(), L.V{0n}}, L.C{0n}}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.C{10n}, L.P{L.M{2n, L.V{5n}}, L.C{3n}}}}}}, L.V{2n}}}}, L.P{L.V{3n}, L.C{630n}}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.large{} False{} False{}:
      L.le([Pc.Cost(c, z, [e, p, a], k, path), Pc.Charge(s), w, By.Price(a, 5n), k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.V{2n}, L.C{407n}}}, L.F{L.V{3n}, L.C{8n}}, L.W{2n, L.V{4n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{8n}, L.P{L.C{15n}, L.P{L.M{2n, L.V{4n}}, L.C{6n}}}}}}, L.V{1n}}}}, L.P{L.V{2n}, L.C{Nu.n534()}}, (own, (ha, (hk, {==}))))
    case By.Know.nil{} Pc.Size.large{} True{} False{}:
      L.le([n, Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s), w, By.Price(a, 5n), k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.M{12n, L.V{0n}}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.C{419n}}}, L.F{L.V{4n}, L.C{2n}}, L.W{2n, L.V{5n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.M{12n, L.V{0n}}, L.C{0n}}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.C{15n}, L.P{L.M{2n, L.V{5n}}, L.C{6n}}}}}}, L.V{2n}}}}, L.P{L.V{3n}, L.C{539n}}, (own, (ha, (hk, {==}))))
    case By.Know.lab{} +z0 +path0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, p, a], k, late0), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == True{} : Bool}, hp)
    case By.Know.imm{} +z0 +path0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, p, a], k, late0), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == True{} : Bool}, hp)
    case By.Know.at{_} +z0 +path0 True{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == late : Bool}, Equal.sym(Bool, late, False{}, hl))
    case By.Know.list{_, _} +z0 +path0 True{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == late : Bool}, Equal.sym(Bool, late, False{}, hl))
    case By.Know.nil{} +z0 +path0 True{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, n, z0), 0n), Nat.add(Pc.Cost(Tree(k0, dead, c), z0, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{k0}, path0, s, z0))) == late : Bool}, Equal.sym(Bool, late, False{}, hl))

def tree.of(+z: Pc.Size, +path: Bool, +late: Bool, +k0: List<&2, Word(8n)>, +dead: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, h: Pc.Place(Nil{}, Some{k0}, path, s, e, p, a, k, late, z),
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

# flat: what a match costs
# ========================
#
# The code of a match takes its label from the pending list, tests it, and goes on with the case
# or with the default. Each of the two gets its part of the environment list (arm). So the cost
# is that of the steps before (94 + 14 r and so on), and what the two claims say.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kw
import ./weight_ops.bend as Os
import ./weight_trim.bend as Tr
import ./weight_wait.bend as Wa
import ./weight_fun.bend as Fn

def Le(a: Nat, b: Nat) -> Data:
  Pc.Le(a, b)

def Pends() -> Data:
  List<&2, Nv.Pend>

# Masks
# -----

def min.comm(a: Nat, b: Nat) -> {Nat.min(a, b) == Nat.min(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.min(p, q), Nat.min(q, p), min.comm(p, q))

def or.len(a: Pc.Mask(), b: Pc.Mask()) -> Le(Nat.add(Nat.min(Pc.Len(a), Pc.Len(b)), Pc.Len(Nv.Mask.or(a, b))), Nat.add(Pc.Len(a), Pc.Len(b))):
  match a b:
    case Nil{} +b0:
      K.le.refl(Pc.Len(b0))
    case Con{_, +xs} Nil{}:
      Li.lin([Pc.Len(xs)], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, {==}, {==})
    case Con{+x, +xs} Con{+y, +ys}:
      Li.lin([Nat.min(Pc.Len(xs), Pc.Len(ys)), Pc.Len(Nv.Mask.or(xs, ys)), Pc.Len(xs), Pc.Len(ys)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, {==}, (or.len(xs, ys), {==}))

def First(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 55n, 64n, 90n)

# FACT: what both cuts cost, the variables of both parts pay, but for the first ones
def cuts(a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size) -> Le(Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Pc.Charge(Nv.Mask.or(a, b))), Nat.add(Nat.add(Pc.Charge(a), Pc.Charge(b)), Nat.mul(2n, First(z)))):
  match a b:
    case Nil{} Nil{}:
      K.le.of_zero(Nat.mul(2n, First(z)))
    case Nil{} Con{_, +ys}:
      Li.lin([Pc.Len(ys), First(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==})
    case Con{_, +xs} Nil{}:
      Li.lin([Pc.Len(xs), First(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{256n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==})
    case Con{+x, +xs} Con{+y, +ys}:
      %min.comm(Pc.Len(xs), Pc.Len(ys)) : Le(Nat.add(Nat.add(Nat.add(First(z), Nat.mul(128n, Nat.min(Pc.Len(xs), Pc.Len(ys)))), Nat.add(First(z), Nat.mul(128n, _))), Nat.mul(256n, Pc.Len(Nv.Mask.or(xs, ys)))), Nat.add(Nat.add(Nat.mul(256n, Pc.Len(xs)), Nat.mul(256n, Pc.Len(ys))), Nat.mul(2n, First(z))))
      Li.lin([Nat.min(Pc.Len(xs), Pc.Len(ys)), Pc.Len(Nv.Mask.or(xs, ys)), Pc.Len(xs), Pc.Len(ys), First(z)], [Li.Hy{256n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{128n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{128n, Li.Ex.v{0n}}}}, Li.Ex.mul{256n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{256n, Li.Ex.v{2n}}, Li.Ex.mul{256n, Li.Ex.v{3n}}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, {==}, (or.len(xs, ys), {==}))

# One part
# --------

def place(ds: Pends(), me: Pc.Me(), +s: Pc.Mask(), +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +z: Pc.Size, ie: Pc.Is.env(s, e, z), ip: Pc.Is.list(p, z), ha: Le(By.Price(a, Tr.R(z)), 7n), hk: Le(k, 6n)) -> Pc.Place(ds, me, s, e, p, a, k, False{}, z):
  match ds me:
    case Nil{} None{}:
      (ie, hk)
    case Nil{} Some{_}:
      ((ie, ip), ((ha, hk), {==}))
    case Con{_, _} None{}:
      ((ie, ip), ((ha, hk), {==}))
    case Con{_, _} Some{_}:
      ((ie, ip), ((ha, hk), {==}))

# what a part costs in front of its claim
def Arm(+z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +o: Pc.Mask(), +w: Nat, +x: Nat) -> Data:
  Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds)), Nat.add(x, Pc.Charge(s)))), Nat.add(Pc.Cut(z, s, o), Nat.add(w, Pc.Pot(ds, me, path, s, z))))

def arm.at(l: Bool, +z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +y: By.Know, +p: By.Know, +a: By.Know, +k: Nat, i: Pc.Ok(Bool.or(Bool.not(l), False{})), iy: Pc.Is.env(s, y, z), ip: Pc.Is.list(p, z), ha: Le(By.Price(a, Tr.R(z)), 7n), hk: Le(k, 6n), own: Pc.Claim(ds, me, path, j, s, c, w, z)) ->
  Le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, l)), Nat.add(w, Pc.Pot(ds, me, path, s, z))):
  match l:
    case True{}:
      K.ff(Le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, True{})), Nat.add(w, Pc.Pot(ds, me, path, s, z))), i)
    case False{}:
      +x = Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, False{})
      Li.lin([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds), x, Pc.Charge(s), w, Pc.Pot(ds, me, path, s, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, {==}, (own(y, p, a, k, False{}, place(ds, me, s, y, p, a, k, z, iy, ip, ha, hk)), {==}))

# FACT: a part c of a match, behind the cut of the environment list. o: the variables of the other
def arm(+z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +o: Pc.Mask(), +c: Cd.Code, +w: Nat, +env: Os.Env(), +n: Nat, +b: Cd.Atom, +k: Nat, +size: {Os.size(env) == n : Nat}, old: Pc.Ok(Ws.Olds(ds, me, b, n)), +list: Pc.Is.env(Nv.Mask.or(s, o), By.Atom.know(Cd.Atom.loc{0n}, env), z),
  +ip: Pc.Is.list(By.Atom.know(b, env), z), +ha: Le(By.Atom.price(Cd.Atom.loc{2n}, env, Tr.R(z)), 7n), +hk: Le(k, 6n), own: Pc.Claim(ds, me, path, j, s, c, w, z)) -> Arm(z, me, ds, path, j, s, o, w, Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})):
  +q = Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds)), Pc.Charge(s)))
  +x = Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})
  Li.lin([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds), Pc.Charge(s), x, Pc.Cut(z, s, o), w, Pc.Pot(ds, me, path, s, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==}, (Tr.trim.sum(q, z, me, s, o, Cd.Atom.loc{0n}, n, ds, b, c, env, k, False{}, Nat.add(w, Pc.Pot(ds, me, path, s, z)), size, old, list,
        y => l => iy => i => arm.at(l, z, me, ds, path, j, s, c, w, y, By.Atom.know(b, env), By.Atom.know(Cd.Atom.loc{2n}, env), k, i, iy, ip, ha, hk, own)), {==}))

# Tests
# -----

# a test costs no more when the label is known
def test.le(x: By.Know, +r: Nat, +o: Nat, +h: Nat, +m: Nat) -> Le(By.Mat.cost(x, r, o, False{}, h, m), Nat.add(24n, Nat.add(Nat.mul(2n, By.Price(x, r)), Nat.add(h, m)))):
  match x:
    case By.Know.at{+w}:
      K.le.refl(Nat.add(24n, Nat.add(Nat.mul(2n, w), Nat.add(h, m))))
    case By.Know.list{_, _}:
      K.le.refl(Nat.add(24n, Nat.add(Nat.mul(2n, 1n+r), Nat.add(h, m))))
    case By.Know.lab{}:
      Kw.with.max(0n, h, m, Nat.add(24n, Nat.add(14n, Nat.add(h, m))), Li.lin([h, m], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==}), Li.lin([m, h], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}}, {==}, {==}))
    case By.Know.nil{}:
      K.le.refl(Nat.add(24n, Nat.add(14n, Nat.add(h, m))))
    case By.Know.imm{}:
      K.le.refl(Nat.add(24n, Nat.add(16n, Nat.add(h, m))))

def r.one(z: Pc.Size) -> Le(1n, Tr.R(z)):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

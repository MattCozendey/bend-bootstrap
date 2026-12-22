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
import ../../Native/impl.bend as Nt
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

# what both cuts cost before the variables: nothing when a part has none
def Ends(a: Pc.Mask(), b: Pc.Mask(), z: Pc.Size) -> Nat:
  match a b:
    case Con{_, _} Con{_, _}:
      Nat.mul(2n, First(z))
    case _ _:
      0n

def ends.most(a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size) -> Le(Ends(a, b, z), Nat.mul(2n, First(z))):
  match a b:
    case Nil{} _:
      K.le.of_zero(Nat.mul(2n, First(z)))
    case Con{_, _} Nil{}:
      K.le.of_zero(Nat.mul(2n, First(z)))
    case Con{_, _} Con{_, _}:
      K.le.refl(Nat.mul(2n, First(z)))

# FACT: the variables of both parts pay for both cuts
def cuts(a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size) -> Le(Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Pc.Charge(Nv.Mask.or(a, b))), Nat.add(Nat.add(Pc.Charge(a), Pc.Charge(b)), Ends(a, b, z))):
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +ys}:
      Li.lin([Pc.Len(ys)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.k{0n}}, {==}, {==})
    case Con{_, +xs} Nil{}:
      Li.lin([Pc.Len(xs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{256n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.k{0n}}, {==}, {==})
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
  Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Nat.add(x, Pc.Charge(s)))), Nat.add(Pc.Cut(z, s, o), Nat.add(w, Pc.Pot(ds, me, path, s, z))))

def arm.at(l: Bool, +z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +y: By.Know, +p: By.Know, +a: By.Know, +k: Nat, i: Pc.Ok(Bool.or(Bool.not(l), False{})), iy: Pc.Is.env(s, y, z), ip: Pc.Is.list(p, z), ha: Le(By.Price(a, Tr.R(z)), 7n), hk: Le(k, 6n), own: Pc.Claim(ds, me, path, j, s, c, w, z)) ->
  Le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, l)), Nat.add(w, Pc.Pot(ds, me, path, s, z))):
  match l:
    case True{}:
      K.ff(Le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, True{})), Nat.add(w, Pc.Pot(ds, me, path, s, z))), i)
    case False{}:
      +x = Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, False{})
      Li.lin([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z), x, Pc.Charge(s), w, Pc.Pot(ds, me, path, s, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, {==}, (own(y, p, a, k, False{}, place(ds, me, s, y, p, a, k, z, iy, ip, ha, hk)), {==}))

# FACT: a part c of a match, behind the cut of the environment list. o: the variables of the other
def arm(+z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +o: Pc.Mask(), +c: Cd.Code, +w: Nat, +env: Os.Env(), +n: Nat, +b: Cd.Atom, +k: Nat, +size: {Os.size(env) == n : Nat}, old: Pc.Ok(Ws.Olds(ds, me, b, n)), +list: Pc.Is.env(Nv.Mask.or(s, o), By.Atom.know(Cd.Atom.loc{0n}, env), z),
  +ip: Pc.Is.list(By.Atom.know(b, env), z), +ha: Le(By.Atom.price(Cd.Atom.loc{2n}, env, Tr.R(z)), 7n), +hk: Le(k, 6n), own: Pc.Claim(ds, me, path, j, s, c, w, z)) -> Arm(z, me, ds, path, j, s, o, w, Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})):
  +q = Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s)))
  +x = Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})
  Li.lin([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z), Pc.Charge(s), x, Pc.Cut(z, s, o), w, Pc.Pot(ds, me, path, s, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==}, (Tr.trim.sum(q, z, me, s, o, Cd.Atom.loc{0n}, n, ds, b, c, env, k, False{}, Nat.add(w, Pc.Pot(ds, me, path, s, z)), size, old, list,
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

def most.seven(z: Pc.Size) -> Le(Nat.add(Nat.mul(3n, Tr.Most(z)), 7n), Nat.add(30n, Nat.mul(8n, Tr.R(z)))):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# the list y is open: this takes q bytes, and gives the head u and the tail v
def Open(y: By.Know, +z: Pc.Size, +q: Nat, +u: By.Know, +v: By.Know) -> Data:
  K.P2(K.P2(Le(Nat.add(q, Nat.add(Nat.mul(3n, By.Price(u, Tr.R(z))), By.Price(v, Tr.R(z)))), Nat.add(30n, Nat.mul(8n, Tr.R(z)))), Le(Nat.add(q, Nat.add(Nat.mul(2n, By.Price(u, Tr.R(z))), Nat.mul(2n, By.Price(v, Tr.R(z))))), Nat.add(30n, Nat.mul(8n, Tr.R(z))))),
    K.P2(Le(Nat.add(q, Nat.mul(2n, By.Price(u, Tr.R(z)))), Nat.add(Nat.add(14n, Nat.mul(6n, Tr.R(z))), Nat.mul(2n, By.Price(y, Tr.R(z))))), Pc.Is.list(v, z)))

# LEMMA: the code d behind a list that opens
def opened(y: By.Know, +z: Pc.Size, +d: Cd.Code, +env: Os.Env(), +k: Nat, +t: Nat, +most: Nat, h: Pc.Is.list(y, z), next: @+q: Nat -> @+u: By.Know -> @+v: By.Know -> Open(y, z, q, u, v) -> Le(Nat.add(Nat.add(t, q), Pc.Cost(d, z, By.Env.with(env, [u, v]), k, False{})), most)) ->
  Le(Nat.add(t, By.Open.cost(y, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most):
  match y:
    case By.Know.at{+w}:
      +hw = h
      Li.lin([t, Tr.R(z), w, Pc.Cost(d, z, By.Env.with(env, [By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z))]), k, False{}), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}, {==}, (next(Nat.add(Nat.add(12n, Nat.mul(4n, Tr.R(z))), Nat.mul(2n, w)), By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z)),
        ((Li.lin([w, Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, (hw, {==})), Li.lin([w, Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, (hw, {==}))),
         (Li.lin([Tr.R(z), w], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}), Tr.loc.seven(z)))), {==}))
    case By.Know.list{+u, +v}:
      (+hu, +hv) = h
      Li.lin([t, Pc.Cost(d, z, By.Env.with(env, [u, v]), k, False{}), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (next(0n, u, v,
        ((Li.lin([By.Price(u, Tr.R(z)), Tr.Most(z), By.Price(v, Tr.R(z)), Tr.R(z)], [Li.Hy{3n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}, {==}, (hu, (Tr.list.seven(v, z, hv), (most.seven(z), {==})))),
          Li.lin([By.Price(u, Tr.R(z)), Tr.Most(z), By.Price(v, Tr.R(z)), Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.k{7n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}, {==}, (hu, (Tr.list.seven(v, z, hv), (most.seven(z), (Tr.seven.most(z), {==})))))),
         (Li.lin([By.Price(u, Tr.R(z)), Tr.Most(z), Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.k{7n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{2n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (hu, (most.seven(z), (Tr.seven.most(z), {==})))), hv))), {==}))
    case By.Know.lab{}:
      K.ff(Le(Nat.add(t, By.Open.cost(By.Know.lab{}, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most), h)
    case By.Know.nil{}:
      Li.lin([t, Tr.R(z), Pc.Cost(d, z, By.Env.with(env, [By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z))]), k, False{}), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.k{7n}}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{2n}}}}}, Li.Ex.v{3n}, {==}, (next(Nat.add(Nat.add(12n, Nat.mul(4n, Tr.R(z))), Nat.mul(2n, 7n)), By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z)),
        ((Li.lin([Tr.R(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{0n}}}, {==}, {==}), Li.lin([Tr.R(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{0n}}}, {==}, {==})),
         (Li.lin([Tr.R(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, {==}, {==}), Tr.loc.seven(z)))), {==}))
    case By.Know.imm{}:
      K.ff(Le(Nat.add(t, By.Open.cost(By.Know.imm{}, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most), h)

# Both parts
# ----------

# FACT: a match with st bytes before its parts, which cost x and y. room: the numbers fit
def both(+z: Pc.Size, +me: Pc.Me(), +dh: Pends(), +dm: Pends(), +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +sh: Pc.Mask(), +sm: Pc.Mask(), +v: Nat, +w: Nat, +x: Nat, +y: Nat, +pay: Nat, +st: Nat, +pot: Nat, +h: Arm(z, me, dh, oh, i, sh, sm, v, x), +g: Arm(z, me, dm, od, j, sm, sh, w, y),
  +room: Le(Nat.add(pay, Nat.add(Nat.add(st, Ends(sh, sm, z)), Nat.add(Pc.Pot(dh, me, oh, sh, z), Pc.Pot(dm, me, od, sm, z)))), Nat.add(896n, Nat.add(pot, Nat.add(Nat.add(Pc.Path.pay(oh, i, z), Pc.Fields.pay(dh, z)), Nat.add(Pc.Path.pay(od, j, z), Pc.Fields.pay(dm, z))))))) ->
  Le(Nat.add(Nat.add(Nat.add(320n, Nat.add(pay, Pc.Charge(Nv.Mask.or(sh, sm)))), st), Nat.add(x, y)), Nat.add(Nat.add(576n, Nat.add(v, w)), pot)):
  Li.lin([Pc.Path.pay(oh, i, z), Pc.Fields.pay(dh, z), x, Pc.Charge(sh), Pc.Cut(z, sh, sm), v, Pc.Pot(dh, me, oh, sh, z), Pc.Path.pay(od, j, z), Pc.Fields.pay(dm, z), y, Pc.Charge(sm), Pc.Cut(z, sm, sh), w, Pc.Pot(dm, me, od, sm, z), Pc.Charge(Nv.Mask.or(sh, sm)), Ends(sh, sm, z), pay, st, pot], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{13n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{11n}}, Li.Ex.v{14n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{10n}}, Li.Ex.v{15n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{16n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{17n}, Li.Ex.v{15n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{13n}}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.v{18n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.v{16n}, Li.Ex.v{14n}}}, Li.Ex.v{17n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{12n}}}, Li.Ex.v{18n}}, {==}, (h, (g, (cuts(sh, sm, z), (room, {==})))))

# The numbers
# -----------

# the potential of a term with an argument
def Arg(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 246n, 264n, 406n)
    case True{}:
      Pc.Size.pick(z, 494n, 528n, 410n)

# the largest one of a term that no pair waits for
def Big(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 396n, 406n, 534n)
    case True{}:
      Pc.Size.pick(z, 588n, 632n, 538n)

# the smallest one of a term with a pair
def Two(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 262n, 346n, 574n)
    case True{}:
      Pc.Size.pick(z, 420n, 526n, 578n)

def arg.is(path: Bool, +t: Bool, +rest: Pends(), +me: Pc.Me(), +s: Pc.Mask(), +z: Pc.Size) -> {Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z) == Arg(path, z) : Nat}:
  match path:
    case False{}:
      {==}
    case True{}:
      {==}

def two.least(path: Bool, s: Pc.Mask(), z: Pc.Size, +t: Bool, +rest: Pends(), +me: Pc.Me()) -> Le(Two(path, z), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z)):
  match path s z:
    case True{} Nil{} Pc.Size.small{}:
      {==}
    case True{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} Nil{} Pc.Size.large{}:
      {==}
    case True{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} Con{_, _} Pc.Size.large{}:
      {==}
    case False{} Nil{} Pc.Size.small{}:
      {==}
    case False{} Nil{} Pc.Size.mid{}:
      {==}
    case False{} Nil{} Pc.Size.large{}:
      {==}
    case False{} Con{_, _} Pc.Size.small{}:
      {==}
    case False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case False{} Con{_, _} Pc.Size.large{}:
      {==}

def big.most(ds: Pends(), me: Pc.Me(), path: Bool, s: Pc.Mask(), z: Pc.Size, h: Pc.Ok(Pc.Args.ok(ds)), g: Pc.Ok(Ws.Path.ok(path, me))) -> Le(Pc.Pot(ds, me, path, s, z), Big(path, z)):
  match ds me path s z:
    case Nil{} None{} True{} Nil{} Pc.Size.small{}:
      K.ff(Le(Pc.Pot(Nil{}, None{}, True{}, Nil{}, Pc.Size.small{}), Big(True{}, Pc.Size.small{})), g)
    case Nil{} None{} True{} Nil{} Pc.Size.mid{}:
      K.ff(Le(Pc.Pot(Nil{}, None{}, True{}, Nil{}, Pc.Size.mid{}), Big(True{}, Pc.Size.mid{})), g)
    case Nil{} None{} True{} Nil{} Pc.Size.large{}:
      K.ff(Le(Pc.Pot(Nil{}, None{}, True{}, Nil{}, Pc.Size.large{}), Big(True{}, Pc.Size.large{})), g)
    case Nil{} None{} True{} Con{+a0, +b0} Pc.Size.small{}:
      K.ff(Le(Pc.Pot(Nil{}, None{}, True{}, Con{a0, b0}, Pc.Size.small{}), Big(True{}, Pc.Size.small{})), g)
    case Nil{} None{} True{} Con{+a0, +b0} Pc.Size.mid{}:
      K.ff(Le(Pc.Pot(Nil{}, None{}, True{}, Con{a0, b0}, Pc.Size.mid{}), Big(True{}, Pc.Size.mid{})), g)
    case Nil{} None{} True{} Con{+a0, +b0} Pc.Size.large{}:
      K.ff(Le(Pc.Pot(Nil{}, None{}, True{}, Con{a0, b0}, Pc.Size.large{}), Big(True{}, Pc.Size.large{})), g)
    case Nil{} None{} False{} Nil{} Pc.Size.small{}:
      {==}
    case Nil{} None{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} None{} False{} Nil{} Pc.Size.large{}:
      {==}
    case Nil{} None{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case Nil{} None{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case Nil{} None{} False{} Con{_, _} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} True{} _ Pc.Size.small{}:
      {==}
    case Nil{} Some{_} True{} _ Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} True{} _ Pc.Size.large{}:
      {==}
    case Nil{} Some{_} False{} _ Pc.Size.small{}:
      {==}
    case Nil{} Some{_} False{} _ Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} False{} _ Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ True{} _ Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ True{} _ Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ True{} _ Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ False{} _ Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ False{} _ Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ False{} _ Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.two{+x0}, +y0} +m0 +path0 +s0 +z0:
      K.ff(Le(Pc.Pot(Con{Nv.Pend.two{x0}, y0}, m0, path0, s0, z0), Big(path0, z0)), h)
    case Con{Nv.Pend.field{+x0}, +y0} +m0 +path0 +s0 +z0:
      K.ff(Le(Pc.Pot(Con{Nv.Pend.field{x0}, y0}, m0, path0, s0, z0), Big(path0, z0)), h)
    case Con{Nv.Pend.fields{+n0, +x0}, +y0} +m0 +path0 +s0 +z0:
      K.ff(Le(Pc.Pot(Con{Nv.Pend.fields{n0, x0}, y0}, m0, path0, s0, z0), Big(path0, z0)), h)

# the label stands alone
def way.one(path: Bool, oh: Bool, od: Bool, z: Pc.Size, +i: Nat, +j: Nat, +m: Nat, h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m))) ->
  Le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(z))), Nat.mul(2n, First(z))), Nat.add(Big(oh, z), Arg(od, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), 0n), Nat.add(Pc.Path.pay(od, j, z), 0n))))):
  match path oh od z:
    case True{} True{} True{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(True{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))), h)
    case True{} True{} True{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(True{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))), h)
    case True{} True{} True{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(True{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))), h)
    case True{} True{} False{} Pc.Size.small{}:
      Li.lin([m, i], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1052n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{494n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.mid{}:
      Li.lin([m, i], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1146n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{528n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.large{}:
      {==}
    case True{} False{} True{} Pc.Size.small{}:
      Li.lin([m, j], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1108n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{494n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.mid{}:
      Li.lin([m, j], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1184n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{528n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.large{}:
      {==}
    case True{} False{} False{} Pc.Size.small{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{860n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{494n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.mid{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{920n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{528n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.large{}:
      {==}
    case False{} True{} True{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))), h)
    case False{} True{} True{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))), h)
    case False{} True{} True{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))), h)
    case False{} True{} False{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(True{}, Pc.Size.small{}), Arg(False{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.small{}), 0n))))), h)
    case False{} True{} False{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(True{}, Pc.Size.mid{}), Arg(False{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.mid{}), 0n))))), h)
    case False{} True{} False{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(True{}, Pc.Size.large{}), Arg(False{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.large{}), 0n))))), h)
    case False{} False{} True{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(False{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))), h)
    case False{} False{} True{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(False{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))), h)
    case False{} False{} True{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(False{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))), h)
    case False{} False{} False{} Pc.Size.small{}:
      {==}
    case False{} False{} False{} Pc.Size.mid{}:
      {==}
    case False{} False{} False{} Pc.Size.large{}:
      {==}

# the label is the head of a pair
def way.two(path: Bool, oh: Bool, od: Bool, z: Pc.Size, +i: Nat, +j: Nat, +m: Nat, h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m))) ->
  Le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(z))), Nat.mul(2n, First(z))), Nat.add(Arg(oh, z), Arg(od, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), 0n), Nat.add(Pc.Path.pay(od, j, z), 0n))))):
  match path oh od z:
    case True{} True{} True{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(True{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))), h)
    case True{} True{} True{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(True{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))), h)
    case True{} True{} True{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(True{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))), h)
    case True{} True{} False{} Pc.Size.small{}:
      Li.lin([m, i], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1039n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{420n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.mid{}:
      Li.lin([m, i], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1137n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{526n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.large{}:
      {==}
    case True{} False{} True{} Pc.Size.small{}:
      Li.lin([m, j], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1039n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{420n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.mid{}:
      Li.lin([m, j], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1137n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{526n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.large{}:
      {==}
    case True{} False{} False{} Pc.Size.small{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{791n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{420n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.mid{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{873n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{526n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.large{}:
      {==}
    case False{} True{} True{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))), h)
    case False{} True{} True{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))), h)
    case False{} True{} True{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))), h)
    case False{} True{} False{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(True{}, Pc.Size.small{}), Arg(False{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.small{}), 0n))))), h)
    case False{} True{} False{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(True{}, Pc.Size.mid{}), Arg(False{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.mid{}), 0n))))), h)
    case False{} True{} False{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(True{}, Pc.Size.large{}), Arg(False{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.large{}), 0n))))), h)
    case False{} False{} True{} Pc.Size.small{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(False{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))), h)
    case False{} False{} True{} Pc.Size.mid{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(False{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))), h)
    case False{} False{} True{} Pc.Size.large{}:
      K.ff(Le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(False{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))), h)
    case False{} False{} False{} Pc.Size.small{}:
      {==}
    case False{} False{} False{} Pc.Size.mid{}:
      {==}
    case False{} False{} False{} Pc.Size.large{}:
      {==}

# the case is on the path only when the match is
def on.ok(path: Bool, oh: Bool, +od: Bool, +i: Nat, +j: Nat, +m: Nat, +me: Pc.Me(), h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m)), g: Pc.Ok(Ws.Path.ok(path, me))) -> Pc.Ok(Ws.Path.ok(oh, me)):
  match path oh:
    case True{} True{}:
      g
    case True{} False{}:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ff(Pc.Ok(Ws.Path.ok(True{}, me)), h)

# The code of a match
# -------------------

def olds(ds: Pends(), me: Pc.Me(), +b: Cd.Atom, +n: Nat, h: Pc.Ok(Bool.and(Ws.Atom.is_old(b, n), Nat.is_lt(2n, n)))) -> Pc.Ok(Ws.Olds(ds, me, b, n)):
  match ds me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      h
    case Con{_, _} None{}:
      h
    case Con{_, _} Some{_}:
      h

def open.one(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> Le(Nat.add(q, Nat.add(Nat.mul(3n, By.Price(u, Tr.R(z))), By.Price(v, Tr.R(z)))), Nat.add(30n, Nat.mul(8n, Tr.R(z)))):
  (a, _) = h
  (b, _) = a
  b

def open.two(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> Le(Nat.add(q, Nat.add(Nat.mul(2n, By.Price(u, Tr.R(z))), Nat.mul(2n, By.Price(v, Tr.R(z))))), Nat.add(30n, Nat.mul(8n, Tr.R(z)))):
  (a, _) = h
  (_, b) = a
  b

def open.head(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> Le(Nat.add(q, Nat.mul(2n, By.Price(u, Tr.R(z)))), Nat.add(Nat.add(14n, Nat.mul(6n, Tr.R(z))), Nat.mul(2n, By.Price(y, Tr.R(z))))):
  (_, a) = h
  (b, _) = a
  b

def open.tail(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> Pc.Is.list(v, z):
  (_, a) = h
  (_, b) = a
  b

# FACT: the label stands alone
def one.sum(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +ie: Pc.Is.env(Nv.Mask.or(sh, sm), e, z), +ip: Pc.Is.list(p, z), +ha: Le(By.Price(a, Tr.R(z)), 7n), +hk: Le(k, 6n),
  +room: Le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(94n, Nat.mul(14n, Tr.R(z))), Ends(sh, sm, z)), Nat.add(Pc.Pot(rest, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, od, sm, z)))), Nat.add(896n, Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), Pc.Fields.pay(rest, z)), Nat.add(Pc.Path.pay(od, j, z), 0n))))),
  hit: Pc.Claim(rest, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, od, j, sm, cm, w, z)) ->
  Le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Pc.Cost(Nv.Mat.code(me, Nv.Mode.one{}, k0, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), z, [e, p, a], k, False{})), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))):
  +hi = {Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, 7n, rest, Cd.Atom.loc{6n}, ch) : Cd.Code}
  +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 7n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{1n}, cm) : Cd.Code}
  +d3 = {Cd.Code.mat{Cd.Atom.loc{5n}, k0, hi, mi} : Cd.Code}
  +d2 = {Cd.Code.open{Cd.Atom.loc{4n}, d3} : Cd.Code}
  +d1 = {Nv.Code.expect(False{}, Cd.Atom.loc{3n}, d2) : Cd.Code}
  opened(p, z, d1, [e, p, a], k, Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), ip, +q => +x => +y => +o1 =>
    Li.lin([Pc.Cost(d1, z, [e, p, a, x, y], k, False{}), By.Price(x, Tr.R(z)), Pc.Cost(d2, z, [e, p, a, x, y], k, False{}), Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), q, Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{0n}}, Li.Ex.v{5n}, {==}, (test.le(x, Tr.R(z), Pc.Size.o(z), 2n, Pc.Cost(d2, z, [e, p, a, x, y], k, False{})), (opened(y, z, d3, [e, p, a, x, y], k, Nat.add(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), q), Nat.add(26n, Nat.mul(2n, By.Price(x, Tr.R(z))))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), open.tail(p, z, q, x, y, o1), +q2 => +u => +v0 => +o2 =>
          Li.lin([Pc.Cost(d3, z, [e, p, a, x, y, u, v0], k, False{}), By.Price(u, Tr.R(z)), Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{}), Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Tr.R(z), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z)), q2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.mul{14n, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{8n}}, Li.Ex.mul{2n, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{5n}}}, Li.Ex.mul{2n, Li.Ex.v{9n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.k{26n}, Li.Ex.mul{2n, Li.Ex.v{8n}}}}, Li.Ex.v{10n}}, Li.Ex.v{0n}}, Li.Ex.v{6n}, {==}, (test.le(u, Tr.R(z), Pc.Size.o(z), Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{})), (both(z, me, rest, Con{Nv.Pend.arg{t}, rest}, oh, i, od, j, sh, sm, v, w, Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Path.pay(path, m, z), Nat.add(94n, Nat.mul(14n, Tr.R(z))), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z),
                arm(z, me, rest, oh, i, sh, sm, ch, v, [e, p, a, x, y, u, v0], 7n, Cd.Atom.loc{6n}, k, {==}, olds(rest, me, Cd.Atom.loc{6n}, 7n, {==}), ie, open.tail(y, z, q2, u, v0, o2), ha, hk, hit),
                arm(z, me, Con{Nv.Pend.arg{t}, rest}, od, j, sm, sh, cm, w, [e, p, a, x, y, u, v0], 7n, Cd.Atom.loc{1n}, k, {==}, olds(Con{Nv.Pend.arg{t}, rest}, me, Cd.Atom.loc{1n}, 7n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e, z); ie), ip, ha, hk, miss), room), (open.two(p, z, q, x, y, o1), (open.head(y, z, q2, u, v0, o2), {==})))))), {==}))))

# FACT: the label is the head of a pair, which the default gets again
def two.sum(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +ie: Pc.Is.env(Nv.Mask.or(sh, sm), e, z), +ip: Pc.Is.list(p, z), +ha: Le(By.Price(a, Tr.R(z)), 7n), +hk: Le(k, 6n),
  +room: Le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(161n, Nat.mul(28n, Tr.R(z))), Ends(sh, sm, z)), Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, sm, z)))), Nat.add(896n, Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), 0n), Nat.add(Pc.Path.pay(od, j, z), 0n))))),
  hit: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, z)) ->
  Le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Pc.Cost(Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), z, [e, p, a], k, False{})), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))):
  +hi = {Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, ch) : Cd.Code}
  +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 11n, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, Cd.Atom.loc{10n}, cm) : Cd.Code}
  +m1 = {Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{9n}, mi}} : Cd.Code}
  +d1 = {Cd.Code.split{False{}, Cd.Atom.loc{3n}, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, Cd.Code.mat{Cd.Atom.loc{5n}, k0, hi, m1}}}} : Cd.Code}
  opened(p, z, d1, [e, p, a], k, Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), ip, +q => +x => +y => +o1 =>
    Li.lin([Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Tr.R(z), Pc.Cost(hi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}}], k, False{}), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{161n}, Li.Ex.mul{28n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{6n}}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{46n}, Li.Ex.mul{5n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}}}}}}}}}}}}}}}}}}}}}}, Li.Ex.v{4n}, {==}, (both(z, me, Con{Nv.Pend.arg{t}, rest}, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, oh, i, od, j, sh, sm, v, w, Pc.Cost(hi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}}], k, False{}), Pc.Path.pay(path, m, z), Nat.add(161n, Nat.mul(28n, Tr.R(z))), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z),
          arm(z, me, Con{Nv.Pend.arg{t}, rest}, oh, i, sh, sm, ch, v, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}], 9n, Cd.Atom.loc{8n}, k, {==}, olds(Con{Nv.Pend.arg{t}, rest}, me, Cd.Atom.loc{8n}, 9n, {==}), ie, (Tr.seven.most(z), (Tr.load.most(z), open.tail(p, z, q, x, y, o1))), ha, hk, hit),
          arm(z, me, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, od, j, sm, sh, cm, w, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}}], 11n, Cd.Atom.loc{10n}, k, {==}, olds(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, Cd.Atom.loc{10n}, 11n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e, z); ie), (Tr.seven.most(z), (Tr.load.most(z), (Tr.seven.most(z), (Tr.load.most(z), open.tail(p, z, q, x, y, o1))))), ha, hk, miss), room), (open.one(p, z, q, x, y, o1), {==}))))

# The fields of a constructor
# ---------------------------

# what a field takes at most: its let when the label may be a number, and its entry in the list
def Let(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 55n, 61n, 79n)

def Entry(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 21n, 24n, 33n)

def Each(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 76n, 85n, 112n)

def each.is(z: Pc.Size, +n: Nat) -> Le(Nat.add(Nat.mul(Let(z), n), Nat.mul(Entry(z), n)), Nat.mul(Each(z), n)):
  match z:
    case Pc.Size.small{}:
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.mul{55n, Li.Ex.v{0n}}, Li.Ex.mul{21n, Li.Ex.v{0n}}}, Li.Ex.mul{76n, Li.Ex.v{0n}}, {==}, {==})
    case Pc.Size.mid{}:
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.mul{61n, Li.Ex.v{0n}}, Li.Ex.mul{24n, Li.Ex.v{0n}}}, Li.Ex.mul{85n, Li.Ex.v{0n}}, {==}, {==})
    case Pc.Size.large{}:
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.mul{79n, Li.Ex.v{0n}}, Li.Ex.mul{33n, Li.Ex.v{0n}}}, Li.Ex.mul{112n, Li.Ex.v{0n}}, {==}, {==})

def lets.most(n: Nat, z: Pc.Size) -> Le(By.Lets.cost(n, Tr.R(z)), Nat.mul(Let(z), n)):
  match n z:
    case 0n _:
      {==}
    case 1n+(+p) Pc.Size.small{}:
      Li.lin([By.Lets.cost(p, 1n), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{55n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{55n}, Li.Ex.v{0n}}, Li.Ex.mul{55n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (lets.most(p, Pc.Size.small{}), {==}))
    case 1n+(+p) Pc.Size.mid{}:
      Li.lin([By.Lets.cost(p, 2n), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{61n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{61n}, Li.Ex.v{0n}}, Li.Ex.mul{61n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (lets.most(p, Pc.Size.mid{}), {==}))
    case 1n+(+p) Pc.Size.large{}:
      Li.lin([By.Lets.cost(p, 5n), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{79n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{79n}, Li.Ex.v{0n}}, Li.Ex.mul{79n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (lets.most(p, Pc.Size.large{}), {==}))

def fields.most(s: Nt.Special, +n: Nat, +z: Pc.Size) -> Le(By.Fields.cost(s, n, Tr.R(z)), Nat.mul(Let(z), n)):
  match s:
    case Nt.Special.none{}:
      K.le.of_zero(Nat.mul(Let(z), n))
    case Nt.Special.zero{}:
      lets.most(n, z)
    case Nt.Special.succ{}:
      lets.most(n, z)
    case Nt.Special.wnil{}:
      lets.most(n, z)
    case Nt.Special.wcon{}:
      lets.most(n, z)
    case Nt.Special.u32{}:
      lets.most(n, z)

# the values that the loads of n fields give
def Loads(+n: Nat, z: Pc.Size) -> Os.Env():
  By.Loads.know(n, Tr.R(z))

def size.one(+env: Os.Env(), +u: By.Know, +i: Nat, +size: {Os.size(env) == i : Nat}) -> {Os.size(Os.with(env, [u])) == 1n+i : Nat}:
  Equal.trans(Nat, Os.size(Os.with(env, [u])), Nat.add(Os.size(env), 1n), 1n+i, Os.size.with(env, [u]), (%size : {Nat.add(Os.size(env), 1n) == 1n+_ : Nat}; K.add.comm(Os.size(env), 1n)))

# so is the atom of the first one
def from.first(+i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> Tr.Kept(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(Tr.R(z))]), z):
  +new = {By.Know.load(Tr.R(z)) : By.Know}
  ((Tr.new.old(env, new, Nil{}, i, size), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{i}, Os.with(env, [new])), new, Os.know.here(env, new, Nil{}, i, size)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); Tr.load.most(z))), Tr.kept.with(xs, env, [new], z, kx))

# the atoms of the n fields that come next are entries
def from.kept(n: Nat, +i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> Tr.Kept(Nv.Atoms.from(n, i, xs), Os.with(env, Loads(n, z)), z):
  match n:
    case 0n:
      %Tr.with.nil(env) : Tr.Kept(xs, _, z)
      kx
    case 1n+(+p):
      +new = {By.Know.load(Tr.R(z)) : By.Know}
      %Os.with.with(env, [new], Loads(p, z)) : Tr.Kept(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, z)
      from.kept(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [new]), z, size.one(env, new, i, size), from.first(i, xs, env, z, size, kx))

def first.built(+i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> Le(Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(Tr.R(z))]), Tr.R(z)), Nat.add(Nat.add(18n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z)))):
  +new = {By.Know.load(Tr.R(z)) : By.Know}
  %Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{i}, Os.with(env, [new])), new, Os.know.here(env, new, Nil{}, i, size)) : Le(Nat.add(Nat.add(Nat.add(13n, Nat.mul(2n, Tr.R(z))), By.Price(_, Tr.R(z))), Tr.Built(xs, Os.with(env, [new]), Tr.R(z))), Nat.add(Nat.add(18n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z))))
  %Equal.sym(Nat, Tr.Built(xs, Os.with(env, [new]), Tr.R(z)), Tr.Built(xs, env, Tr.R(z)), Tr.built.with(xs, env, [new], z, kx)) : Le(Nat.add(Nat.add(Nat.add(13n, Nat.mul(2n, Tr.R(z))), 5n+Tr.R(z)), _), Nat.add(Nat.add(18n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z))))
  Li.lin([Tr.R(z), Tr.Built(xs, env, Tr.R(z))], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{18n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==})

def from.built(n: Nat, +i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> Le(Tr.Built(Nv.Atoms.from(n, i, xs), Os.with(env, Loads(n, z)), Tr.R(z)), Nat.add(Tr.Built(xs, env, Tr.R(z)), Nat.mul(Entry(z), n))):
  match n z:
    case 0n Pc.Size.small{}:
      %Tr.with.nil(env) : Le(Tr.Built(xs, _, 1n), Nat.add(Tr.Built(xs, env, 1n), 0n))
      Li.lin([Tr.Built(xs, env, 1n)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, {==}, {==})
    case 0n Pc.Size.mid{}:
      %Tr.with.nil(env) : Le(Tr.Built(xs, _, 2n), Nat.add(Tr.Built(xs, env, 2n), 0n))
      Li.lin([Tr.Built(xs, env, 2n)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, {==}, {==})
    case 0n Pc.Size.large{}:
      %Tr.with.nil(env) : Le(Tr.Built(xs, _, 5n), Nat.add(Tr.Built(xs, env, 5n), 0n))
      Li.lin([Tr.Built(xs, env, 5n)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, {==}, {==})
    case 1n+(+p) Pc.Size.small{}:
      %Os.with.with(env, [By.Know.load(1n)], By.Loads.know(p, 1n)) : Le(Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, 1n), Nat.add(Tr.Built(xs, env, 1n), Nat.mul(21n, 1n+p)))
      Li.lin([Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), Os.with(Os.with(env, [By.Know.load(1n)]), By.Loads.know(p, 1n)), 1n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(1n)]), 1n), p, Tr.Built(xs, env, 1n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{21n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{21n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(1n)]), Pc.Size.small{}, size.one(env, By.Know.load(1n), i, size), from.first(i, xs, env, Pc.Size.small{}, size, kx)), (first.built(i, xs, env, Pc.Size.small{}, size, kx), {==})))
    case 1n+(+p) Pc.Size.mid{}:
      %Os.with.with(env, [By.Know.load(2n)], By.Loads.know(p, 2n)) : Le(Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, 2n), Nat.add(Tr.Built(xs, env, 2n), Nat.mul(24n, 1n+p)))
      Li.lin([Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), Os.with(Os.with(env, [By.Know.load(2n)]), By.Loads.know(p, 2n)), 2n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(2n)]), 2n), p, Tr.Built(xs, env, 2n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{24n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{24n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(2n)]), Pc.Size.mid{}, size.one(env, By.Know.load(2n), i, size), from.first(i, xs, env, Pc.Size.mid{}, size, kx)), (first.built(i, xs, env, Pc.Size.mid{}, size, kx), {==})))
    case 1n+(+p) Pc.Size.large{}:
      %Os.with.with(env, [By.Know.load(5n)], By.Loads.know(p, 5n)) : Le(Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, 5n), Nat.add(Tr.Built(xs, env, 5n), Nat.mul(33n, 1n+p)))
      Li.lin([Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), Os.with(Os.with(env, [By.Know.load(5n)]), By.Loads.know(p, 5n)), 5n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(5n)]), 5n), p, Tr.Built(xs, env, 5n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{33n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{33n}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{33n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(5n)]), Pc.Size.large{}, size.one(env, By.Know.load(5n), i, size), from.first(i, xs, env, Pc.Size.large{}, size, kx)), (first.built(i, xs, env, Pc.Size.large{}, size, kx), {==})))

# a list that the code finds is in the environment
def get.old(env: Os.Env(), i: Nat, +z: Pc.Size, h: Pc.Is.list(By.Know.or(List.get(&2, By.Know, env, i)), z)) -> {Nat.is_lt(i, Os.size(env)) == True{} : Bool}:
  match env i:
    case Nil{} +i0:
      K.ff({Nat.is_lt(i0, 0n) == True{} : Bool}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+p:
      get.old(rest, p, z, h)

def list.old(b: Cd.Atom, +env: Os.Env(), +z: Pc.Size, h: Pc.Is.list(By.Atom.know(b, env), z)) -> Pc.Ok(Ws.Atom.is_old(b, Os.size(env))):
  match b:
    case Cd.Atom.loc{+i}:
      get.old(env, i, z, h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

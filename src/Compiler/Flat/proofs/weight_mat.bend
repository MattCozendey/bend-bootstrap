# flat: what a match costs
# ========================
#
# The code of a match takes its label from the pending list, tests it, and goes on with the case
# or with the default. Each of the two gets its part of the environment list (arm). So the cost
# is that of the steps before (94 + 14 r and so on), and what the two claims say.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../../../Shared/proofs/lin.bend as L
import ./weight_nums.bend as Nu
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kw
import ./weight_ops.bend as Os
import ./weight_trim.bend as Tr
import ./weight_wait.bend as Wa
import ./weight_fun.bend as Fn
import ../../../Shared/proofs/split.bend as Sz
import ../../../Shared/proofs/arith.bend as A
import ./words.bend as Swords
import ./terms.bend as Te

def add.Charge(path: Bool, m: Nat, z: Pc.Size, sh: List<&2, Bool>, sm: List<&2, Bool>) -> Nat:
  Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm))))

def Pends() -> Data:
  List<&2, Nv.Pend>

# Masks
# -----

def or.len(a: Pc.Mask(), b: Pc.Mask()) -> K.Yes(Nat.is_le(Nat.add(Nat.min(Pc.Len(a), Pc.Len(b)), Pc.Len(Nv.Mask.or(a, b))), Nat.add(Pc.Len(a), Pc.Len(b)))):
  match a b:
    case Nil{} +b0:
      K.le.refl(Pc.Len(b0))
    case Con{_, +xs} Nil{}:
      L.le([Pc.Len(xs)], b, L.P{L.C{0n}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}, {==})
    case Con{_, +xs} Con{_, +ys}:
      L.le([Pc.min.Len(xs, ys), Pc.Len(Nv.Mask.or(xs, ys)), Pc.Len(xs), Pc.Len(ys)], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.V{3n}}}, (or.len(xs, ys), {==}))

def First(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 58n, 67n, 93n)

def add.First2(+z: Pc.Size) -> Nat:
  Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(z))), Nat.mul(2n, First(z)))


def add.First(+z: Pc.Size) -> Nat:
  Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(z))), Nat.mul(2n, First(z)))


# what both cuts cost before the variables: nothing when a part has none
def Ends(a: Pc.Mask(), b: Pc.Mask(), z: Pc.Size) -> Nat:
  match a b:
    case Con{_, _} Con{_, _}:
      Nat.mul(2n, First(z))
    case _ _:
      0n

def ends.most(a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size) -> K.Yes(Nat.is_le(Ends(a, b, z), Nat.mul(2n, First(z)))):
  match a b:
    case Nil{} _:
      K.le.of_zero(Nat.mul(2n, First(z)))
    case Con{_, _} Nil{}:
      K.le.of_zero(Nat.mul(2n, First(z)))
    case Con{_, _} Con{_, _}:
      K.le.refl(Nat.mul(2n, First(z)))

# One part
# --------

def place(ds: Pends(), me: Pc.Me(), +path: Bool, +s: Pc.Mask(), +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +z: Pc.Size, ie: Pc.Is.env(s, e, z), ip: Pc.Is.list(p, z), ha: K.Yes(Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path))), hk: K.Yes(Nat.is_le(k, 6n))) -> Pc.Place(ds, me, path, s, e, p, a, k, False{}, z):
  match ds me:
    case Nil{} None{}:
      (ie, hk)
    case _ Some{_}:
      ((ie, ip), ((ha, hk), {==}))
    case Con{_, _} None{}:
      ((ie, ip), ((ha, hk), {==}))
# what a part costs in front of its claim
def Arm(+z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +o: Pc.Mask(), +w: Nat, +x: Nat) -> Data:
  K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Nat.add(x, Pc.Charge(s)))), Nat.add(Pc.Cut(z, s, o), Nat.add(w, Pc.Pot(ds, me, path, s, z)))))

# FACT: a part c of a match, behind the cut of the environment list. o: the variables of the other
def arm(+z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +o: Pc.Mask(), +c: Cd.Code, +w: Nat, +env: Os.Env(), +n: Nat, +b: Cd.Atom, +k: Nat, +size: {Os.size(env) == n : Nat}, old: K.Yes(Ws.Olds(ds, me, b, n)), +list: Pc.Is.env(Nv.Mask.or(s, o), By.Atom.know(Cd.Atom.loc{0n}, env), z),
  +ip: Pc.Is.list(By.Atom.know(b, env), z), +ha: K.Yes(Nat.is_le(By.Atom.price(Cd.Atom.loc{2n}, env, Tr.R(z)), Pc.A.most(path))), +hk: K.Yes(Nat.is_le(k, 6n)), own: Pc.Claim(ds, me, path, j, s, c, w, z)) -> Arm(z, me, ds, path, j, s, o, w, Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})):
  +t2 = By.know.loc(env)
  +t1 = By.Atom.know(b, env)
  +q = Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s)))
  +x = Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})
  L.le([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z), Pc.Charge(s), x, Pc.Cut(z, s, o), w, Pc.Pot(ds, me, path, s, z)], [L.F{L.P{L.P{L.C{Nu.n320()}, L.p.P3()}, L.V{3n}}, L.p.V5()}], L.P{L.C{Nu.n320()}, L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.V{2n}}}}, L.p.V5(), (Tr.trim.sum(q, z, me, s, o, Cd.Atom.loc{0n}, n, ds, b, c, env, k, False{}, Nat.add(w, Pc.Pot(ds, me, path, s, z)), size, old, list,
        y => l => iy => i => Sz.bool(l, l2 => @i2: K.Yes(Bool.or(Bool.not(l2), False{})) -> K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, t1, t2), k, l2)), Nat.add(w, Pc.Pot(ds, me, path, s, z)))), i2 => K.ff(K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, t1, t2), k, True{})), Nat.add(w, Pc.Pot(ds, me, path, s, z)))), i2), i2 => (+x2 = Pc.Cost(c, z, Pc.Env.of(ds, me, y, t1, t2), k, False{}); L.le([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z), x2, Pc.Charge(s), w, Pc.Pot(ds, me, path, s, z)], [L.F{L.P{L.C{Nu.n320()}, L.p.P11()}, L.P{L.V{4n}, L.V{5n}}}], L.P{L.P{L.C{Nu.n320()}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}}, L.V{2n}}, L.P{L.V{4n}, L.V{5n}}, (own(y, t1, t2, k, False{}, place(ds, me, path, s, y, t1, t2, k, z, iy, ip, ha, hk)), {==}))))(i)), {==}))

# Tests
# -----

# a test costs no more when the label is known
def test.le(x: By.Know, +r: Nat, +o: Nat, +h: Nat, +m: Nat) -> K.Yes(Nat.is_le(By.Mat.cost(x, r, o, False{}, h, m), Nat.add(25n, Nat.add(Nat.mul(2n, By.Price(x, r)), Nat.add(h, m))))):
  match x:
    case By.Know.at{+w}:
      K.le.refl(Nat.add(25n, Nat.add(Nat.mul(2n, w), Nat.add(h, m))))
    case By.Know.list{_, _}:
      K.le.refl(Nat.add(25n, Nat.add(Nat.mul(2n, 1n+r), Nat.add(h, m))))
    case By.Know.lab{}:
      Swords.add.max(0n, h, m, Nat.add(25n, Nat.add(16n, Nat.add(h, m))), L.le([h, m], Nil{}, L.V{0n}, L.P{L.C{25n}, L.P{L.C{16n}, L.P{L.V{0n}, L.V{1n}}}}, {==}), L.le([m, h], Nil{}, L.V{0n}, L.P{L.C{25n}, L.P{L.C{16n}, L.P{L.V{1n}, L.V{0n}}}}, {==}))
    case By.Know.nil{}:
      K.le.refl(Nat.add(25n, Nat.add(16n, Nat.add(h, m))))
    case By.Know.imm{}:
      K.le.refl(Nat.add(25n, Nat.add(16n, Nat.add(h, m))))

def most.seven(z: Pc.Size) -> K.Yes(Nat.is_le(Nat.add(Nat.mul(3n, Tr.Most(z)), 8n), Nat.add(32n, Nat.mul(8n, Tr.R(z))))):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# the list y is open: this takes q bytes, and gives the head u and the tail v
def Open(y: By.Know, +z: Pc.Size, +q: Nat, +u: By.Know, +v: By.Know) -> Data:
  K.P2(K.P2(K.Yes(Nat.is_le(Nat.add(q, Nat.add(Nat.mul(3n, By.Price(u, Tr.R(z))), By.Price(v, Tr.R(z)))), Nat.add(32n, Nat.mul(8n, Tr.R(z))))), K.Yes(Nat.is_le(Nat.add(q, Nat.add(Nat.mul(2n, By.Price(u, Tr.R(z))), Nat.mul(2n, By.Price(v, Tr.R(z))))), Nat.add(32n, Nat.mul(8n, Tr.R(z)))))),
    K.P2(K.Yes(Nat.is_le(Nat.add(q, Nat.mul(2n, By.Price(u, Tr.R(z)))), Nat.add(Nat.add(14n, Nat.mul(6n, Tr.R(z))), Nat.mul(2n, By.Price(y, Tr.R(z)))))), Pc.Is.list(v, z)))

# LEMMA: the code d behind a list that opens
def opened(y: By.Know, +z: Pc.Size, +d: Cd.Code, +env: Os.Env(), +k: Nat, +t: Nat, +most: Nat, h: Pc.Is.list(y, z), next: @+q: Nat -> @+u: By.Know -> @+v: By.Know -> Open(y, z, q, u, v) -> K.Yes(Nat.is_le(Nat.add(Nat.add(t, q), Pc.Cost(d, z, By.Env.with(env, [u, v]), k, False{})), most))) ->
  {Nat.is_le(Nat.add(t, By.Open.cost(y, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most) == True{} : Bool}:
  match y:
    case By.Know.at{+w}:
      +t3: L.E = L.P{L.C{1n}, L.V{1n}}
      +t2 = By.Know.loc(Tr.R(z))
      +t1: L.E = L.P{L.C{12n}, L.M{4n, L.V{1n}}}
      +hw = h
      L.le([t, Tr.R(z), w, Pc.Cost(d, z, By.Env.with(env, [t2, t2]), k, False{}), most], [L.F{L.P{L.P{L.V{0n}, L.P{t1, L.M{2n, L.V{2n}}}}, L.V{3n}}, L.V{4n}}], L.P{L.V{0n}, L.P{t1, L.P{L.C{0n}, L.P{L.M{2n, L.V{2n}}, L.V{3n}}}}}, L.V{4n}, (next(Nat.add(Nat.add(12n, Nat.mul(4n, Tr.R(z))), Nat.mul(2n, w)), t2, t2,
        ((L.le([w, Tr.R(z)], [L.W{2n, L.V{0n}, L.C{7n}}], L.P{L.P{t1, L.M{2n, L.V{0n}}}, L.P{L.M{3n, t3}, t3}}, L.P{L.C{32n}, L.M{8n, L.V{1n}}}, (hw, {==})), L.le([w, Tr.R(z)], [L.W{2n, L.V{0n}, L.C{7n}}], L.P{L.P{t1, L.M{2n, L.V{0n}}}, L.P{L.M{2n, t3}, L.M{2n, t3}}}, L.P{L.C{32n}, L.M{8n, L.V{1n}}}, (hw, {==}))),
         (L.le([Tr.R(z), w], Nil{}, L.P{L.P{L.P{L.C{12n}, L.M{4n, L.V{0n}}}, L.M{2n, L.V{1n}}}, L.M{2n, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.P{L.C{14n}, L.M{6n, L.V{0n}}}, L.M{2n, L.V{1n}}}, {==}), Tr.loc.seven(z)))), {==}))
    case By.Know.list{+u, +v}:
      (+hu, +hv) = h
      +t5: L.E = L.P{L.M{3n, L.V{1n}}, L.C{8n}}
      +t4: L.E = L.P{L.C{32n}, L.M{8n, L.V{3n}}}
      L.le([t, Pc.Cost(d, z, By.Env.with(env, [u, v]), k, False{}), most], [L.F{L.p.P14(), L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (next(0n, u, v,
        ((L.le([By.Price(u, Tr.R(z)), Tr.Most(z), By.Price(v, Tr.R(z)), Tr.R(z)], [L.W{3n, L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.C{8n}}, L.F{t5, t4}], L.P{L.C{0n}, L.P{L.M{3n, L.V{0n}}, L.V{2n}}}, t4, (hu, (Tr.list.seven(v, z, hv), (most.seven(z), {==})))),
          L.le([By.Price(u, Tr.R(z)), Tr.Most(z), By.Price(v, Tr.R(z)), Tr.R(z)], [L.W{2n, L.V{0n}, L.V{1n}}, L.W{2n, L.V{2n}, L.C{8n}}, L.F{t5, t4}, L.F{L.C{8n}, L.V{1n}}], L.P{L.C{0n}, L.P{L.M{2n, L.V{0n}}, L.M{2n, L.V{2n}}}}, t4, (hu, (Tr.list.seven(v, z, hv), (most.seven(z), (Tr.eight.most(z), {==})))))),
         (L.le([By.Price(u, Tr.R(z)), Tr.Most(z), Tr.R(z)], [L.W{2n, L.V{0n}, L.V{1n}}, L.F{t5, L.P{L.C{32n}, L.M{8n, L.V{2n}}}}, L.F{L.C{8n}, L.V{1n}}], L.P{L.C{0n}, L.M{2n, L.V{0n}}}, L.P{L.P{L.C{14n}, L.M{6n, L.V{2n}}}, L.M{2n, L.P{L.C{1n}, L.V{2n}}}}, (hu, (most.seven(z), (Tr.eight.most(z), {==})))), hv))), {==}))
    case By.Know.lab{}:
      K.ff({Nat.is_le(Nat.add(t, By.Open.cost(y, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most) == True{} : Bool}, h)
    case By.Know.nil{}:
      +t8 = By.Know.loc(Tr.R(z))
      +t7: L.E = L.P{L.C{1n}, L.V{0n}}
      +t6: L.E = L.P{L.P{L.C{12n}, L.M{4n, L.V{0n}}}, L.M{2n, L.C{8n}}}
      L.le([t, Tr.R(z), Pc.Cost(d, z, By.Env.with(env, [t8, t8]), k, False{}), most], [L.F{L.P{L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.V{1n}}}, L.M{2n, L.C{8n}}}}, L.V{2n}}, L.V{3n}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.V{1n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.C{8n}}, L.V{2n}}}}}, L.V{3n}, (next(Nat.add(Nat.add(12n, Nat.mul(4n, Tr.R(z))), Nat.mul(2n, 8n)), t8, t8,
        ((L.le([Tr.R(z)], Nil{}, L.P{t6, L.P{L.M{3n, t7}, t7}}, L.P{L.C{32n}, L.M{8n, L.V{0n}}}, {==}), L.le([Tr.R(z)], Nil{}, L.P{t6, L.P{L.M{2n, t7}, L.M{2n, t7}}}, L.P{L.C{32n}, L.M{8n, L.V{0n}}}, {==})),
         (L.le([Tr.R(z)], Nil{}, L.P{t6, L.M{2n, t7}}, L.P{L.P{L.C{14n}, L.M{6n, L.V{0n}}}, L.M{2n, L.C{8n}}}, {==}), Tr.loc.seven(z)))), {==}))
    case By.Know.imm{}:
      K.ff({Nat.is_le(Nat.add(t, By.Open.cost(y, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most) == True{} : Bool}, h)

# Both parts
# ----------

# FACT: a match with st bytes before its parts, which cost x and y. room: the numbers fit
def both(+z: Pc.Size, +me: Pc.Me(), +dh: Pends(), +dm: Pends(), +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +sh: Pc.Mask(), +sm: Pc.Mask(), +v: Nat, +w: Nat, +x: Nat, +y: Nat, +pay: Nat, +st: Nat, +pot: Nat, +h: Arm(z, me, dh, oh, i, sh, sm, v, x), +g: Arm(z, me, dm, od, j, sm, sh, w, y),
  +room: K.Yes(Nat.is_le(Nat.add(pay, Nat.add(Nat.add(st, Ends(sh, sm, z)), Nat.add(Pc.Pot(dh, me, oh, sh, z), Pc.Pot(dm, me, od, sm, z)))), Nat.add(896n, Nat.add(pot, Nat.add(Nat.add(Pc.Path.pay(oh, i, z), Pc.Fields.pay(dh, z)), Nat.add(Pc.Path.pay(od, j, z), Pc.Fields.pay(dm, z)))))))) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.add(320n, Nat.add(pay, Pc.Charge(Nv.Mask.or(sh, sm)))), st), Nat.add(x, y)), Nat.add(Nat.add(576n, Nat.add(v, w)), pot))):
  +t1: L.E = L.B{Nu.n256(), L.V{0n}}
  L.le([Pc.Path.pay(oh, i, z), Pc.Fields.pay(dh, z), x, Pc.Charge(sh), Pc.Cut(z, sh, sm), v, Pc.Pot(dh, me, oh, sh, z), Pc.Path.pay(od, j, z), Pc.Fields.pay(dm, z), y, Pc.Charge(sm), Pc.Cut(z, sm, sh), w, Pc.Pot(dm, me, od, sm, z), Pc.Charge(Nv.Mask.or(sh, sm)), Ends(sh, sm, z), pay, st, pot], [L.F{L.P{L.C{Nu.n320()}, L.p.P11()}, L.p.V5()}, L.F{L.P{L.C{Nu.n320()}, L.P{L.P{L.V{7n}, L.V{8n}}, L.P{L.V{9n}, L.V{10n}}}}, L.P{L.V{11n}, L.P{L.V{12n}, L.V{13n}}}}, L.F{L.P{L.P{L.V{4n}, L.V{11n}}, L.V{14n}}, L.P{L.P{L.V{3n}, L.V{10n}}, L.V{15n}}}, L.F{L.P{L.V{16n}, L.P{L.P{L.V{17n}, L.V{15n}}, L.P{L.V{6n}, L.V{13n}}}}, L.P{L.C{Nu.n896()}, L.P{L.V{18n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{7n}, L.V{8n}}}}}}], L.P{L.P{L.P{L.C{Nu.n320()}, L.P{L.V{16n}, L.V{14n}}}, L.V{17n}}, L.P{L.V{2n}, L.V{9n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{5n}, L.V{12n}}}, L.V{18n}}, (h, (g, ({\{Nil: \{Nil: {==}; \{Con: _ => ys => L.le([Pc.Len(ys)], Nil{}, L.P{L.P{L.C{0n}, L.C{0n}}, t1}, L.P{L.P{L.C{0n}, t1}, L.C{0n}}, {==}); \{}}}; \{Con: _ => +xs => \{Nil: L.le([Pc.Len(xs)], Nil{}, L.P{L.P{L.C{0n}, L.C{0n}}, t1}, L.P{L.P{t1, L.C{0n}}, L.C{0n}}, {==}); \{Con: _ => +ys => (%A.min.comm(Pc.Len(xs), Pc.Len(ys)) : K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.add(First(z), Nat.mul(128n, Pc.min.Len(xs, ys))), Nat.add(First(z), Nat.mul(128n, _))), Nat.mul(Pc.Len(Nv.Mask.or(xs, ys)), 256n)), Nat.add(Nat.add(Nat.mul(Pc.Len(xs), 256n), Nat.mul(Pc.Len(ys), 256n)), Nat.mul(2n, First(z))))); L.le([Pc.min.Len(xs, ys), Pc.Len(Nv.Mask.or(xs, ys)), Pc.Len(xs), Pc.Len(ys), First(z)], [L.W{Nu.n256(), L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}], L.P{L.P{L.P{L.V{4n}, L.M{Nu.n128(), L.V{0n}}}, L.P{L.V{4n}, L.M{Nu.n128(), L.V{0n}}}}, L.B{Nu.n256(), L.V{1n}}}, L.P{L.P{L.B{Nu.n256(), L.V{2n}}, L.B{Nu.n256(), L.V{3n}}}, L.M{2n, L.V{4n}}}, (or.len(xs, ys), {==}))); \{}}}; \{}}} : @a2: Pc.Mask() -> @b2: Pc.Mask() -> K.Yes(Nat.is_le(Nat.add(Nat.add(Pc.Cut(z, a2, b2), Pc.Cut(z, b2, a2)), Pc.Charge(Nv.Mask.or(a2, b2))), Nat.add(Nat.add(Pc.Charge(a2), Pc.Charge(b2)), Ends(a2, b2, z))))}(sh, sm), (room, {==})))))

# The numbers
# -----------

# the potential of a term with an argument
def Arg(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 246n, 261n, 407n)
    case True{}:
      Pc.Size.pick(z, 494n, 528n, 419n)

# the largest one of a term that no pair waits for
def Big(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 396n, 406n, 534n)
    case True{}:
      Pc.Size.pick(z, 588n, 630n, 539n)

# the smallest one of a term with a pair
def Two(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 266n, 346n, 572n)
    case True{}:
      Pc.Size.pick(z, 432n, 541n, 578n)

def arg.is(path: Bool, +t: Bool, +rest: Pends(), +me: Pc.Me(), +s: Pc.Mask(), +z: Pc.Size) -> {Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z) == Arg(path, z) : Nat}:
  match path:
    case False{}:
      {==}
    case True{}:
      {==}

def big.most(ds: Pends(), me: Pc.Me(), path: Bool, s: Pc.Mask(), z: Pc.Size, h: K.Yes(Pc.Args.ok(ds)), g: K.Yes(Ws.Path.ok(path, me))) -> K.Yes(Nat.is_le(Pc.Pot(ds, me, path, s, z), Big(path, z))):
  match ds me path s z:
    case Nil{} None{} True{} Nil{} Pc.Size.small{}:
      K.ff({Nat.is_le(Pc.Pot(ds, me, path, ds, z), Big(path, z)) == path : Bool}, g)
    case Nil{} None{} True{} Nil{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Pc.Pot(ds, me, path, ds, z), Big(path, z)) == path : Bool}, g)
    case Nil{} None{} True{} Nil{} Pc.Size.large{}:
      K.ff({Nat.is_le(Pc.Pot(ds, me, path, ds, z), Big(path, z)) == path : Bool}, g)
    case Nil{} None{} True{} Con{_, _} Pc.Size.small{}:
      K.ff({Nat.is_le(Pc.Pot(ds, me, path, s, z), Big(path, z)) == path : Bool}, g)
    case Nil{} None{} True{} Con{_, _} Pc.Size.mid{}:
      K.ff({Nat.is_le(Pc.Pot(ds, me, path, s, z), Big(path, z)) == path : Bool}, g)
    case Nil{} None{} True{} Con{_, _} Pc.Size.large{}:
      K.ff({Nat.is_le(Pc.Pot(ds, me, path, s, z), Big(path, z)) == path : Bool}, g)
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
    case Con{Nv.Pend.two{_}, _} +m0 +path0 +s0 +z0:
      K.ff(K.Yes(Nat.is_le(Pc.Pot(ds, m0, path0, s0, z0), Big(path0, z0))), h)
    case Con{Nv.Pend.field{_}, _} +m0 +path0 +s0 +z0:
      K.ff(K.Yes(Nat.is_le(Pc.Pot(ds, m0, path0, s0, z0), Big(path0, z0))), h)
    case Con{Nv.Pend.fields{_, _}, _} +m0 +path0 +s0 +z0:
      K.ff(K.Yes(Nat.is_le(Pc.Pot(ds, m0, path0, s0, z0), Big(path0, z0))), h)

# the label stands alone
def way.one(path: Bool, oh: Bool, od: Bool, z: Pc.Size, +i: Nat, +j: Nat, +m: Nat, h: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m))) ->
  K.Yes(Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(oh, z), Arg(od, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(od, j, z)))))):
  match path oh od z:
    case True{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(path, z), Arg(path, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(path, j, z))))) == path : Bool}, h)
    case True{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(path, z), Arg(path, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(path, j, z))))) == path : Bool}, h)
    case True{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(path, z), Arg(path, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(path, j, z))))) == path : Bool}, h)
    case True{} True{} False{} Pc.Size.small{}:
      L.le([m, i], [L.W{278n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.M{278n, L.V{0n}}, L.C{1062n}}, L.P{L.C{896n}, L.P{L.C{494n}, L.P{L.P{L.M{278n, L.V{1n}}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} True{} False{} Pc.Size.mid{}:
      L.le([m, i], [L.W{273n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.M{273n, L.V{0n}}, L.C{1151n}}, L.P{L.C{896n}, L.P{L.C{528n}, L.P{L.P{L.M{273n, L.V{1n}}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} True{} False{} Pc.Size.large{}:
      L.le([m, i], [L.W{12n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.M{12n, L.V{0n}}, L.C{1300n}}, L.P{L.C{896n}, L.P{L.C{419n}, L.P{L.P{L.M{12n, L.V{1n}}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} True{} Pc.Size.small{}:
      L.le([m, j], [L.W{278n, L.V{0n}, L.V{1n}}], L.P{L.M{278n, L.V{0n}}, L.C{1118n}}, L.P{L.C{896n}, L.P{L.C{494n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.M{278n, L.V{1n}}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} True{} Pc.Size.mid{}:
      L.le([m, j], [L.W{273n, L.V{0n}, L.V{1n}}], L.P{L.M{273n, L.V{0n}}, L.C{1194n}}, L.P{L.C{896n}, L.P{L.C{528n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.M{273n, L.V{1n}}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} True{} Pc.Size.large{}:
      L.le([m, j], [L.W{12n, L.V{0n}, L.V{1n}}], L.P{L.M{12n, L.V{0n}}, L.C{1307n}}, L.P{L.C{896n}, L.P{L.C{419n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.M{12n, L.V{1n}}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} False{} Pc.Size.small{}:
      L.le([m], [L.W{278n, L.V{0n}, L.C{1n}}], L.P{L.M{278n, L.V{0n}}, L.C{870n}}, L.P{L.C{896n}, L.P{L.C{494n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} False{} Pc.Size.mid{}:
      L.le([m], [L.W{273n, L.V{0n}, L.C{1n}}], L.P{L.M{273n, L.V{0n}}, L.C{927n}}, L.P{L.C{896n}, L.P{L.C{528n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} False{} Pc.Size.large{}:
      L.le([m], [L.W{12n, L.V{0n}, L.C{1n}}], L.P{L.M{12n, L.V{0n}}, L.C{1295n}}, L.P{L.C{896n}, L.P{L.C{419n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case False{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(oh, z), Arg(oh, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(oh, j, z))))) == oh : Bool}, h)
    case False{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(oh, z), Arg(oh, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(oh, j, z))))) == oh : Bool}, h)
    case False{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(oh, z), Arg(oh, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(oh, j, z))))) == oh : Bool}, h)
    case False{} True{} False{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(oh, z), Arg(path, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(path, j, z))))) == oh : Bool}, h)
    case False{} True{} False{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(oh, z), Arg(path, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(path, j, z))))) == oh : Bool}, h)
    case False{} True{} False{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(oh, z), Arg(path, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(path, j, z))))) == oh : Bool}, h)
    case False{} False{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(path, z), Arg(od, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(od, j, z))))) == od : Bool}, h)
    case False{} False{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(path, z), Arg(od, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(od, j, z))))) == od : Bool}, h)
    case False{} False{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First2(z), Nat.add(Big(path, z), Arg(od, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(od, j, z))))) == od : Bool}, h)
    case False{} False{} False{} Pc.Size.small{}:
      {==}
    case False{} False{} False{} Pc.Size.mid{}:
      {==}
    case False{} False{} False{} Pc.Size.large{}:
      {==}

# the label is the head of a pair
def way.two(path: Bool, oh: Bool, od: Bool, z: Pc.Size, +i: Nat, +j: Nat, +m: Nat, h: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m))) ->
  K.Yes(Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(oh, z), Arg(od, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(od, j, z)))))):
  match path oh od z:
    case True{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(path, z), Arg(path, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(path, j, z))))) == path : Bool}, h)
    case True{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(path, z), Arg(path, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(path, j, z))))) == path : Bool}, h)
    case True{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(path, z), Arg(path, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(path, j, z))))) == path : Bool}, h)
    case True{} True{} False{} Pc.Size.small{}:
      L.le([m, i], [L.W{278n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.M{278n, L.V{0n}}, L.C{1050n}}, L.P{L.C{896n}, L.P{L.C{432n}, L.P{L.P{L.M{278n, L.V{1n}}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} True{} False{} Pc.Size.mid{}:
      L.le([m, i], [L.W{273n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.M{273n, L.V{0n}}, L.C{1145n}}, L.P{L.C{896n}, L.P{L.C{541n}, L.P{L.P{L.M{273n, L.V{1n}}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} True{} False{} Pc.Size.large{}:
      L.le([m, i], [L.W{12n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.M{12n, L.V{0n}}, L.C{1318n}}, L.P{L.C{896n}, L.P{L.C{578n}, L.P{L.P{L.M{12n, L.V{1n}}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} True{} Pc.Size.small{}:
      L.le([m, j], [L.W{278n, L.V{0n}, L.V{1n}}], L.P{L.M{278n, L.V{0n}}, L.C{1050n}}, L.P{L.C{896n}, L.P{L.C{432n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.M{278n, L.V{1n}}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} True{} Pc.Size.mid{}:
      L.le([m, j], [L.W{273n, L.V{0n}, L.V{1n}}], L.P{L.M{273n, L.V{0n}}, L.C{1145n}}, L.P{L.C{896n}, L.P{L.C{541n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.M{273n, L.V{1n}}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} True{} Pc.Size.large{}:
      L.le([m, j], [L.W{12n, L.V{0n}, L.V{1n}}], L.P{L.M{12n, L.V{0n}}, L.C{1318n}}, L.P{L.C{896n}, L.P{L.C{578n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.M{12n, L.V{1n}}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} False{} Pc.Size.small{}:
      L.le([m], [L.W{278n, L.V{0n}, L.C{1n}}], L.P{L.M{278n, L.V{0n}}, L.C{802n}}, L.P{L.C{896n}, L.P{L.C{432n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} False{} Pc.Size.mid{}:
      L.le([m], [L.W{273n, L.V{0n}, L.C{1n}}], L.P{L.M{273n, L.V{0n}}, L.C{878n}}, L.P{L.C{896n}, L.P{L.C{541n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case True{} False{} False{} Pc.Size.large{}:
      L.le([m], [L.W{12n, L.V{0n}, L.C{1n}}], L.P{L.M{12n, L.V{0n}}, L.C{1306n}}, L.P{L.C{896n}, L.P{L.C{578n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.P{L.C{0n}, L.C{0n}}}}}, (h, {==}))
    case False{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(oh, z), Arg(oh, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(oh, j, z))))) == oh : Bool}, h)
    case False{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(oh, z), Arg(oh, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(oh, j, z))))) == oh : Bool}, h)
    case False{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(oh, z), Arg(oh, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(oh, j, z))))) == oh : Bool}, h)
    case False{} True{} False{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(oh, z), Arg(path, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(path, j, z))))) == oh : Bool}, h)
    case False{} True{} False{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(oh, z), Arg(path, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(path, j, z))))) == oh : Bool}, h)
    case False{} True{} False{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(oh, z), Arg(path, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(oh, i, z), Pc.add.of2(path, j, z))))) == oh : Bool}, h)
    case False{} False{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(path, z), Arg(od, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(od, j, z))))) == od : Bool}, h)
    case False{} False{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(path, z), Arg(od, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(od, j, z))))) == od : Bool}, h)
    case False{} False{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(add.First(z), Nat.add(Arg(path, z), Arg(od, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Pc.add.of2(path, i, z), Pc.add.of2(od, j, z))))) == od : Bool}, h)
    case False{} False{} False{} Pc.Size.small{}:
      {==}
    case False{} False{} False{} Pc.Size.mid{}:
      {==}
    case False{} False{} False{} Pc.Size.large{}:
      {==}

# the case is on the path only when the match is
def on.ok(path: Bool, oh: Bool, +od: Bool, +i: Nat, +j: Nat, +m: Nat, +me: Pc.Me(), h: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m)), g: K.Yes(Ws.Path.ok(path, me))) -> K.Yes(Ws.Path.ok(oh, me)):
  match path oh:
    case True{} True{}:
      g
    case _ False{}:
      {==}
    case False{} True{}:
      K.ff(K.Yes(Ws.Path.ok(oh, me)), h)

# The code of a match
# -------------------

def olds(ds: Pends(), me: Pc.Me(), +b: Cd.Atom, +n: Nat, h: K.Yes(Bool.and(Ws.Atom.is_old(b, n), Nat.is_lt(2n, n)))) -> K.Yes(Ws.Olds(ds, me, b, n)):
  match ds me:
    case Nil{} None{}:
      {==}
    case _ Some{_}:
      h
    case Con{_, _} None{}:
      h
def open.one(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> K.Yes(Nat.is_le(Nat.add(q, Nat.add(Nat.mul(3n, By.Price(u, Tr.R(z))), By.Price(v, Tr.R(z)))), Nat.add(32n, Nat.mul(8n, Tr.R(z))))):
  (a, _) = h
  (b, _) = a
  b

def open.two(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> K.Yes(Nat.is_le(Nat.add(q, Nat.add(Nat.mul(2n, By.Price(u, Tr.R(z))), Nat.mul(2n, By.Price(v, Tr.R(z))))), Nat.add(32n, Nat.mul(8n, Tr.R(z))))):
  (a, _) = h
  (_, b) = a
  b

def open.tail(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> Pc.Is.list(v, z):
  (_, a) = h
  (_, b) = a
  b

# The fields of a constructor
# ---------------------------

# what a field takes at most: its let when the label may be a number, and its entry in the list
def Let(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 55n, 61n, 79n)

def Entry(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 22n, 25n, 34n)

def Each(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 77n, 86n, 113n)

def lets.most(n: Nat, z: Pc.Size) -> K.Yes(Nat.is_le(By.Lets.cost(n, Tr.R(z)), Nat.mul(Let(z), n))):
  match n z:
    case 0n +z0:
      K.le.of_zero(Nat.mul(Let(z0), 0n))
    case 1n+(+p) Pc.Size.small{}:
      L.le([By.Lets.cost(p, 1n), p], [L.F{L.V{0n}, L.M{Nu.n55(), L.V{1n}}}], L.P{L.C{Nu.n55()}, L.V{0n}}, L.M{Nu.n55(), L.P{L.C{1n}, L.V{1n}}}, (lets.most(p, z), {==}))
    case 1n+(+p) Pc.Size.mid{}:
      L.le([By.Lets.cost(p, 2n), p], [L.F{L.V{0n}, L.M{Nu.n61(), L.V{1n}}}], L.P{L.C{Nu.n61()}, L.V{0n}}, L.M{Nu.n61(), L.P{L.C{1n}, L.V{1n}}}, (lets.most(p, z), {==}))
    case 1n+(+p) Pc.Size.large{}:
      L.le([By.Lets.cost(p, 5n), p], [L.F{L.V{0n}, L.M{Nu.n79(), L.V{1n}}}], L.P{L.C{Nu.n79()}, L.V{0n}}, L.M{Nu.n79(), L.P{L.C{1n}, L.V{1n}}}, (lets.most(p, z), {==}))

# the values that the loads of n fields give
def Loads(+n: Nat, z: Pc.Size) -> Os.Env():
  By.Loads.know(n, Tr.R(z))

def size.one(+env: Os.Env(), +u: By.Know, +i: Nat, +size: {Os.size(env) == i : Nat}) -> {Os.size(Os.with(env, [u])) == 1n+i : Nat}:
  Equal.trans(Nat, Os.size(Os.with(env, [u])), Nat.add(Os.size(env), 1n), 1n+i, Os.size.with(env, [u]), (%size : {Nat.add(Os.size(env), 1n) == 1n+_ : Nat}; K.add.comm(Os.size(env), 1n)))

# the atom of the next field is an entry
def from.first(+i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> Tr.Kept(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(Tr.R(z))]), z):
  +new = {By.Know.load(Tr.R(z)) : By.Know}
  ((Tr.new.old(env, new, Nil{}, i, size), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{i}, Os.with(env, [new])), new, Os.know.here(env, new, Nil{}, i, size)) : K.Yes(Nat.is_le(By.Price(_, Tr.R(z)), Tr.Most(z))); Tr.load.most(z))), Tr.kept.with(xs, env, [new], z, kx))

# so are those of the n fields that come next
def from.kept(n: Nat, +i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> Tr.Kept(Nv.Atoms.from(n, i, xs), Os.with(env, Loads(n, z)), z):
  match n:
    case 0n:
      %Tr.with.nil(env) : Tr.Kept(xs, _, z)
      kx
    case 1n+(+p):
      +new = {By.Know.load(Tr.R(z)) : By.Know}
      %Os.with.with(env, [new], Loads(p, z)) : Tr.Kept(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, z)
      from.kept(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [new]), z, size.one(env, new, i, size), from.first(i, xs, env, z, size, kx))

def first.built(+i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> K.Yes(Nat.is_le(Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(Tr.R(z))]), Tr.R(z)), Nat.add(Nat.add(19n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z))))):
  -t1 = Nat.add(Nat.add(19n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z)))
  +new = {By.Know.load(Tr.R(z)) : By.Know}
  %Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{i}, Os.with(env, [new])), new, Os.know.here(env, new, Nil{}, i, size)) : K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, Tr.R(z))), By.Price(_, Tr.R(z))), Tr.Built(xs, Os.with(env, [new]), Tr.R(z))), t1))
  %Equal.sym(Nat, Tr.Built(xs, Os.with(env, [new]), Tr.R(z)), Tr.Built(xs, env, Tr.R(z)), Tr.built.with(xs, env, [new], z, kx)) : K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, Tr.R(z))), 5n+Tr.R(z)), _), t1))
  L.le([Tr.R(z), Tr.Built(xs, env, Tr.R(z))], Nil{}, L.P{L.P{L.P{L.C{14n}, L.M{2n, L.V{0n}}}, L.P{L.C{5n}, L.V{0n}}}, L.V{1n}}, L.P{L.P{L.C{19n}, L.M{3n, L.V{0n}}}, L.V{1n}}, {==})

def from.built(n: Nat, +i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> K.Yes(Nat.is_le(Tr.Built(Nv.Atoms.from(n, i, xs), Os.with(env, Loads(n, z)), Tr.R(z)), Nat.add(Tr.Built(xs, env, Tr.R(z)), Nat.mul(Entry(z), n)))):
  match n z:
    case 0n Pc.Size.small{}:
      %Tr.with.nil(env) : K.Yes(Nat.is_le(Tr.Built(xs, _, 1n), Nat.add(Tr.Built(xs, env, 1n), 0n)))
      L.le([Tr.Built(xs, env, 1n)], Nil{}, L.V{0n}, L.P{L.V{0n}, L.C{0n}}, {==})
    case 0n Pc.Size.mid{}:
      %Tr.with.nil(env) : K.Yes(Nat.is_le(Tr.Built(xs, _, 2n), Nat.add(Tr.Built(xs, env, 2n), 0n)))
      L.le([Tr.Built(xs, env, 2n)], Nil{}, L.V{0n}, L.P{L.V{0n}, L.C{0n}}, {==})
    case 0n Pc.Size.large{}:
      %Tr.with.nil(env) : K.Yes(Nat.is_le(Tr.Built(xs, _, 5n), Nat.add(Tr.Built(xs, env, 5n), 0n)))
      L.le([Tr.Built(xs, env, 5n)], Nil{}, L.V{0n}, L.P{L.V{0n}, L.C{0n}}, {==})
    case 1n+(+p) Pc.Size.small{}:
      +t2 = Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs})
      +t1 = Os.with(env, [By.Know.load(1n)])
      %Os.with.with(env, [By.Know.load(1n)], By.Loads.know(p, 1n)) : K.Yes(Nat.is_le(Tr.Built(t2, _, 1n), Nat.add(Tr.Built(xs, env, 1n), Nat.mul(22n, 1n+p))))
      L.le([Tr.Built(t2, Os.with(t1, By.Loads.know(p, 1n)), 1n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, t1, 1n), p, Tr.Built(xs, env, 1n)], [L.F{L.V{0n}, L.P{L.V{1n}, L.M{22n, L.V{2n}}}}, L.F{L.V{1n}, L.P{L.C{22n}, L.V{3n}}}], L.V{0n}, L.P{L.V{3n}, L.M{22n, L.P{L.C{1n}, L.V{2n}}}}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, t1, z, size.one(env, By.Know.load(1n), i, size), from.first(i, xs, env, z, size, kx)), (first.built(i, xs, env, z, size, kx), {==})))
    case 1n+(+p) Pc.Size.mid{}:
      +t4 = Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs})
      +t3 = Os.with(env, [By.Know.load(2n)])
      %Os.with.with(env, [By.Know.load(2n)], By.Loads.know(p, 2n)) : K.Yes(Nat.is_le(Tr.Built(t4, _, 2n), Nat.add(Tr.Built(xs, env, 2n), Nat.mul(25n, 1n+p))))
      L.le([Tr.Built(t4, Os.with(t3, By.Loads.know(p, 2n)), 2n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, t3, 2n), p, Tr.Built(xs, env, 2n)], [L.F{L.V{0n}, L.P{L.V{1n}, L.M{25n, L.V{2n}}}}, L.F{L.V{1n}, L.P{L.C{25n}, L.V{3n}}}], L.V{0n}, L.P{L.V{3n}, L.M{25n, L.P{L.C{1n}, L.V{2n}}}}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, t3, z, size.one(env, By.Know.load(2n), i, size), from.first(i, xs, env, z, size, kx)), (first.built(i, xs, env, z, size, kx), {==})))
    case 1n+(+p) Pc.Size.large{}:
      +t6 = Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs})
      +t5 = Os.with(env, [By.Know.load(5n)])
      %Os.with.with(env, [By.Know.load(5n)], By.Loads.know(p, 5n)) : K.Yes(Nat.is_le(Tr.Built(t6, _, 5n), Nat.add(Tr.Built(xs, env, 5n), Nat.mul(34n, 1n+p))))
      L.le([Tr.Built(t6, Os.with(t5, By.Loads.know(p, 5n)), 5n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, t5, 5n), p, Tr.Built(xs, env, 5n)], [L.F{L.V{0n}, L.P{L.V{1n}, L.M{34n, L.V{2n}}}}, L.F{L.V{1n}, L.P{L.C{34n}, L.V{3n}}}], L.V{0n}, L.P{L.V{3n}, L.M{34n, L.P{L.C{1n}, L.V{2n}}}}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, t5, z, size.one(env, By.Know.load(5n), i, size), from.first(i, xs, env, z, size, kx)), (first.built(i, xs, env, z, size, kx), {==})))

# a list that the code finds is in the environment
def get.old(env: Os.Env(), i: Nat, +z: Pc.Size, h: Pc.Is.list(By.Know.or(List.get(&2, By.Know, env, i)), z)) -> K.Yes(Nat.is_lt(i, Os.size(env))):
  match env i:
    case Nil{} +i0:
      K.ff(K.Yes(Nat.is_lt(i0, 0n)), h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+p:
      get.old(rest, p, z, h)

# the potential of a term behind fields
def Fld(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 320n, 320n, 316n)
    case True{}:
      Pc.Size.pick(z, 422n, 422n, 320n)

# the variables of the case: they make both cuts dear, or the default cheap
def Gap(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 138n, 134n, 186n)

# a match on the path may cost more than its default beside it
def Gain(path: Bool, od: Bool, z: Pc.Size) -> Nat:
  match path od:
    case True{} False{}:
      Pc.Size.pick(z, 158n, 187n, 4n)
    case _ _:
      0n

def loads.size(n: Nat, +z: Pc.Size) -> {Os.size(Loads(n, z)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %loads.size(p, z) : {1n+Os.size(Loads(p, z)) == 1n+_ : Nat}
      {==}

# The claims
# ----------

def arg.most(+path: Bool, +t: Bool, +rest: Pends(), +me: Pc.Me(), +s: Pc.Mask(), +z: Pc.Size) -> K.Yes(Nat.is_le(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z), Arg(path, z))):
  %arg.is(path, t, rest, me, s, z) : K.Yes(Nat.is_le(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z), _))
  K.le.refl(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z))

# the default is on the path only when the match is
def od.ok(path: Bool, oh: Bool, od: Bool, +i: Nat, +j: Nat, +m: Nat, h: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m))) -> K.Yes(Bool.or(path, Bool.not(od))):
  match path oh od:
    case True{} _ _:
      {==}
    case False{} _ False{}:
      {==}
    case False{} True{} True{}:
      h
    case False{} False{} True{}:
      h

# the claim from the bytes in a place where arguments wait
# a part is on the path only when the match is
def pays.on(path: Bool, oh: Bool, od: Bool, +i: Nat, +j: Nat, +m: Nat, h: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m))) -> K.P2(K.Yes.of2(oh, path), K.Yes.of2(od, path)):
  match path oh od:
    case True{} True{} True{}:
      ({==}, {==})
    case True{} True{} False{}:
      ({==}, {==})
    case True{} False{} True{}:
      ({==}, {==})
    case True{} False{} False{}:
      ({==}, {==})
    case False{} True{} True{}:
      K.ff(K.P2(K.Yes.of2(oh, path), K.Yes.of2(oh, path)), h)
    case False{} True{} False{}:
      K.ff(K.P2(K.Yes.of2(oh, path), K.Yes(Bool.or(Bool.not(path), path))), h)
    case False{} False{} True{}:
      K.ff(K.P2(K.Yes(Bool.or(Bool.not(path), path)), K.Yes.of2(od, path)), h)
    case False{} False{} False{}:
      ({==}, {==})

def placed(+d: Nv.Pend, +rest: Pends(), +me: Pc.Me(), +path: Bool, +m: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +z: Pc.Size, +none: K.Yes(Nat.is_le(Pc.Fields.pay(Con{d, rest}, z), 0n)), +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool,
  pl: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2(K.Yes(Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path))), K.Yes(Nat.is_le(k, 6n))), K.No(late))),
  own: @+ie: Pc.Is.env(s, e, z) -> @+ip: Pc.Is.list(p, z) -> @+ha: K.Yes(Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path))) -> @+hk: K.Yes(Nat.is_le(k, 6n)) -> K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(s))), Pc.Cost(c, z, [e, p, a], k, False{})), Nat.add(w, Pc.Pot(Con{d, rest}, me, path, s, z))))) ->
  K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), Pc.Fields.pay(Con{d, rest}, z)), Nat.add(Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{d, rest}, me, path, s, z)))):
  (x, y) = pl
  (ie, ip) = x
  (u, l) = y
  (ha, hk) = u
  %Equal.sym(Bool, late, False{}, l) : K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), Pc.Fields.pay(Con{d, rest}, z)), Nat.add(Pc.Cost(c, z, [e, p, a], k, _), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{d, rest}, me, path, s, z))))
  L.le([Pc.Path.pay(path, m, z), Pc.Charge(s), Pc.Cost(c, z, [e, p, a], k, False{}), w, Pc.Pot(Con{d, rest}, me, path, s, z), Pc.Fields.pay(Con{d, rest}, z)], [L.F{L.P{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}, L.F{L.V{5n}, L.C{0n}}], L.P{L.C{Nu.n320()}, L.P{L.P{L.V{0n}, L.V{5n}}, L.P{L.V{2n}, L.V{1n}}}}, L.P{L.V{3n}, L.V{4n}}, (own(ie, ip, ha, hk), (none, {==})))

def one.claim(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +pays: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m)), +ok: K.Yes(Pc.Args.ok(rest)), +tree: K.Yes(Ws.Path.ok(path, me)),
  hit: Pc.Claim(rest, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, od, j, sm, cm, w, z)) -> Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k0, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z):
  +t2 = Nv.Mask.or(sh, sm)
  +t1: Nv.Pend = Nv.Pend.arg{t}
  +e => +p => +a => +k => late => pl => placed(t1, rest, me, path, m, t2, Nv.Mat.code(me, Nv.Mode.one{}, k0, Con{t1, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z, {==}, e, p, a, k, late, pl,
    +ie => +ip => +ha => +hk => (+hi = {Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, 7n, rest, Cd.Atom.loc{6n}, ch) : Cd.Code}; +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 7n, Con{t1, rest}, Cd.Atom.loc{1n}, cm) : Cd.Code}; +d3 = {Cd.Code.mat{Cd.Atom.loc{5n}, k0, hi, mi} : Cd.Code}; +d2 = {Cd.Code.open{Cd.Atom.loc{4n}, d3} : Cd.Code}; +d1 = {Nv.Code.expect(False{}, Cd.Atom.loc{3n}, d2) : Cd.Code}; opened(p, z, d1, [e, p, a], k, add.Charge(path, m, z, sh, sm), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{t1, rest}, me, path, t2, z)), ip, +q => +x => +y => +o1 => L.le([Pc.Cost(d1, z, [e, p, a, x, y], k, False{}), By.Price(x, Tr.R(z)), Pc.Cost(d2, z, [e, p, a, x, y], k, False{}), add.Charge(path, m, z, sh, sm), q, Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{t1, rest}, me, path, t2, z))], [L.F{L.V{0n}, L.P{L.C{25n}, L.P{L.M{2n, L.V{1n}}, L.P{L.P{L.C{2n}, L.C{0n}}, L.V{2n}}}}}, L.F{L.P{L.P{L.P{L.V{3n}, L.V{4n}}, L.P{L.C{27n}, L.M{2n, L.V{1n}}}}, L.V{2n}}, L.V{5n}}], L.P{L.P{L.V{3n}, L.V{4n}}, L.V{0n}}, L.V{5n}, (test.le(x, Tr.R(z), Pc.Size.o(z), 2n, Pc.Cost(d2, z, [e, p, a, x, y], k, False{})), (opened(y, z, d3, [e, p, a, x, y], k, Nat.add(Nat.add(add.Charge(path, m, z, sh, sm), q), Nat.add(27n, Nat.mul(2n, By.Price(x, Tr.R(z))))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{t1, rest}, me, path, t2, z)), open.tail(p, z, q, x, y, o1), +q2 => +u => +v0 => +o2 => L.le([Pc.Cost(d3, z, [e, p, a, x, y, u, v0], k, False{}), By.Price(u, Tr.R(z)), Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{}), add.Charge(path, m, z, sh, sm), Tr.R(z), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{t1, rest}, me, path, t2, z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z)), q2], [L.F{L.V{0n}, L.P{L.C{25n}, L.P{L.M{2n, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}}}, L.F{L.P{L.P{L.V{4n}, L.P{L.C{98n}, L.M{14n, L.V{5n}}}}, L.P{L.V{2n}, L.V{3n}}}, L.V{6n}}, L.F{L.P{L.V{7n}, L.P{L.M{2n, L.V{8n}}, L.M{2n, L.V{9n}}}}, L.P{L.C{32n}, L.M{8n, L.V{5n}}}}, L.F{L.P{L.V{10n}, L.M{2n, L.V{1n}}}, L.P{L.P{L.C{14n}, L.M{6n, L.V{5n}}}, L.M{2n, L.V{9n}}}}], L.P{L.P{L.P{L.P{L.V{4n}, L.V{7n}}, L.P{L.C{27n}, L.M{2n, L.V{8n}}}}, L.V{10n}}, L.V{0n}}, L.V{6n}, (test.le(u, Tr.R(z), Pc.Size.o(z), Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{})), (both(z, me, rest, Con{t1, rest}, oh, i, od, j, sh, sm, v, w, Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Path.pay(path, m, z), Nat.add(98n, Nat.mul(14n, Tr.R(z))), Pc.Pot(Con{t1, rest}, me, path, t2, z), arm(z, me, rest, oh, i, sh, sm, ch, v, [e, p, a, x, y, u, v0], 7n, Cd.Atom.loc{6n}, k, {==}, olds(rest, me, Cd.Atom.loc{6n}, 7n, {==}), ie, open.tail(y, z, q2, u, v0, o2), Pc.a.to(path, oh, a, z, ha, K.p2.fst(K.Yes.of2(oh, path), K.Yes.of2(od, path), pays.on(path, oh, od, i, j, m, pays))), hk, hit), arm(z, me, Con{t1, rest}, od, j, sm, sh, cm, w, [e, p, a, x, y, u, v0], 7n, Cd.Atom.loc{1n}, k, {==}, olds(Con{t1, rest}, me, Cd.Atom.loc{1n}, 7n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e, z); ie), ip, Pc.a.to(path, od, a, z, ha, K.p2.snd(K.Yes.of2(oh, path), K.Yes.of2(od, path), pays.on(path, oh, od, i, j, m, pays))), hk, miss), L.le([Pc.Path.pay(path, m, z), Tr.R(z), First(z), Big(oh, z), Arg(od, z), Arg(path, z), Pc.Path.pay(oh, i, z), Pc.Path.pay(od, j, z), Ends(sh, sm, z), Pc.Pot(rest, me, oh, sh, z), Pc.Pot(Con{t1, rest}, me, od, sm, z), Pc.Pot(Con{t1, rest}, me, path, t2, z), Pc.Fields.pay(rest, z)], [L.F{L.P{L.V{0n}, L.P{L.P{L.P{L.C{98n}, L.M{14n, L.V{1n}}}, L.M{2n, L.V{2n}}}, L.P{L.V{3n}, L.V{4n}}}}, L.P{L.C{Nu.n896()}, L.P{L.V{5n}, L.P{L.P{L.V{6n}, L.C{0n}}, L.P{L.V{7n}, L.C{0n}}}}}}, L.F{L.V{8n}, L.M{2n, L.V{2n}}}, L.F{L.V{9n}, L.V{3n}}, L.F{L.V{10n}, L.V{4n}}, L.F{L.V{5n}, L.V{11n}}], L.P{L.V{0n}, L.P{L.P{L.P{L.C{98n}, L.M{14n, L.V{1n}}}, L.V{8n}}, L.P{L.V{9n}, L.V{10n}}}}, L.P{L.C{Nu.n896()}, L.P{L.V{11n}, L.P{L.P{L.V{6n}, L.V{12n}}, L.P{L.V{7n}, L.C{0n}}}}}, (way.one(path, oh, od, z, i, j, m, pays), (ends.most(sh, sm, z), (big.most(rest, me, oh, sh, z, ok, on.ok(path, oh, od, i, j, m, me, pays, tree)), (arg.most(od, t, rest, me, sm, z), ((%arg.is(path, t, rest, me, t2, z) : K.Yes(Nat.is_le(_, Pc.Pot(Con{t1, rest}, me, path, t2, z))); K.le.refl(Pc.Pot(Con{t1, rest}, me, path, t2, z))), {==}))))))), (open.two(p, z, q, x, y, o1), ({\{Tuple: _ => \{Tuple: b => _ => b; \{}}; \{}} : @h2: Open(y, z, q2, u, v0) -> K.Yes(Nat.is_le(Nat.add(q2, Nat.mul(2n, By.Price(u, Tr.R(z)))), Nat.add(Nat.add(14n, Nat.mul(6n, Tr.R(z))), Nat.mul(2n, By.Price(y, Tr.R(z))))))}(o2), {==})))))), {==}))))))

def two.claim(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +pays: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m)), 
  hit: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, z)) -> Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z):
  +t11: L.E = L.P{L.P{L.V{6n}, L.C{0n}}, L.P{L.V{7n}, L.C{0n}}}
  +t9: Nv.Pend = Nv.Pend.two{t}
  +t8: L.E = L.P{L.C{166n}, L.M{Nu.n28(), L.V{1n}}}
  +t5: L.E = L.P{L.C{6n}, L.M{2n, L.V{1n}}}
  +t4 = Nv.Mask.or(sh, sm)
  +t2: Nv.Pend = Nv.Pend.arg{t}
  +t1 = By.Know.load(Tr.R(z))
  +e => +p => +a => +k => late => pl => placed(t9, rest, me, path, m, t4, Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{t9, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z, {==}, e, p, a, k, late, pl,
    +ie => ip => +ha => +hk => (+hi = {Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, 9n, Con{t2, rest}, Cd.Atom.loc{8n}, ch) : Cd.Code}; +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 11n, Con{t2, Con{t2, rest}}, Cd.Atom.loc{10n}, cm) : Cd.Code}; +m1 = {Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{9n}, mi}} : Cd.Code}; +d1 = {Cd.Code.split{False{}, Cd.Atom.loc{3n}, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, Cd.Code.mat{Cd.Atom.loc{5n}, k0, hi, m1}}}} : Cd.Code}; opened(p, z, d1, [e, p, a], k, add.Charge(path, m, z, sh, sm), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{t9, rest}, me, path, t4, z)), ip, +q => +x => +y => +o1 => (+t7 = {By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}} : By.Know}; (+t6: By.Know = By.Know.list{t1, y}; (+t3: By.Know = By.Know.list{t1, t7}; +t10: By.Know = By.Know.list{By.Know.lab{}, t3}; L.le([add.Charge(path, m, z, sh, sm), Tr.R(z), Pc.Cost(hi, z, [e, p, a, x, y, t1, t1, t6, t7], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, t1, t1, t6, t7, t3, t10], k, False{}), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{t9, rest}, me, path, t4, z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z))], [L.F{L.P{L.P{L.V{0n}, t8}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}}, L.F{L.P{L.V{5n}, L.P{L.M{3n, L.V{6n}}, L.V{7n}}}, L.P{L.C{32n}, L.M{8n, L.V{1n}}}}], L.P{L.P{L.V{0n}, L.V{5n}}, L.P{L.P{L.C{Nu.n46()}, L.M{5n, L.V{1n}}}, L.P{L.M{3n, L.V{6n}}, L.P{t5, L.P{L.C{0n}, L.P{L.P{L.C{5n}, L.V{1n}}, L.P{L.V{7n}, L.P{t5, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{25n}, L.P{L.C{0n}, L.P{L.M{2n, L.P{L.C{5n}, L.V{1n}}}, L.P{L.V{2n}, L.P{t5, L.P{L.C{0n}, L.P{L.P{L.C{5n}, L.V{1n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{t5, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{3n}}}}}}}}}}}}}}}}}}}}}}}}, L.V{4n}, (both(z, me, Con{t2, rest}, Con{t2, Con{t2, rest}}, oh, i, od, j, sh, sm, v, w, Pc.Cost(hi, z, [e, p, a, x, y, t1, t1, t6, t7], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, t1, t1, t6, t7, t3, t10], k, False{}), Pc.Path.pay(path, m, z), Nat.add(166n, Nat.mul(28n, Tr.R(z))), Pc.Pot(Con{t9, rest}, me, path, t4, z), arm(z, me, Con{t2, rest}, oh, i, sh, sm, ch, v, [e, p, a, x, y, t1, t1, t6, t7], 9n, Cd.Atom.loc{8n}, k, {==}, olds(Con{t2, rest}, me, Cd.Atom.loc{8n}, 9n, {==}), ie, (Tr.eight.most(z), (Tr.load.most(z), open.tail(p, z, q, x, y, o1))), Pc.a.to(path, oh, a, z, ha, K.p2.fst(K.Yes.of2(oh, path), K.Yes.of2(od, path), pays.on(path, oh, od, i, j, m, pays))), hk, hit), arm(z, me, Con{t2, Con{t2, rest}}, od, j, sm, sh, cm, w, [e, p, a, x, y, t1, t1, t6, t7, t3, t10], 11n, Cd.Atom.loc{10n}, k, {==}, olds(Con{t2, Con{t2, rest}}, me, Cd.Atom.loc{10n}, 11n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e, z); ie), (Tr.eight.most(z), (Tr.load.most(z), (Tr.eight.most(z), (Tr.load.most(z), open.tail(p, z, q, x, y, o1))))), Pc.a.to(path, od, a, z, ha, K.p2.snd(K.Yes.of2(oh, path), K.Yes.of2(od, path), pays.on(path, oh, od, i, j, m, pays))), hk, miss), L.le([Pc.Path.pay(path, m, z), Tr.R(z), First(z), Arg(oh, z), Arg(od, z), Two(path, z), Pc.Path.pay(oh, i, z), Pc.Path.pay(od, j, z), Ends(sh, sm, z), Pc.Pot(Con{t2, rest}, me, oh, sh, z), Pc.Pot(Con{t2, Con{t2, rest}}, me, od, sm, z), Pc.Pot(Con{t9, rest}, me, path, t4, z)], [L.F{L.P{L.V{0n}, L.P{L.P{t8, L.M{2n, L.V{2n}}}, L.P{L.V{3n}, L.V{4n}}}}, L.P{L.C{Nu.n896()}, L.P{L.V{5n}, t11}}}, L.F{L.V{8n}, L.M{2n, L.V{2n}}}, L.F{L.V{9n}, L.V{3n}}, L.F{L.V{10n}, L.V{4n}}, L.F{L.V{5n}, L.V{11n}}], L.P{L.V{0n}, L.P{L.P{t8, L.V{8n}}, L.P{L.V{9n}, L.V{10n}}}}, L.P{L.C{Nu.n896()}, L.P{L.V{11n}, t11}}, (way.two(path, oh, od, z, i, j, m, pays), (ends.most(sh, sm, z), (arg.most(oh, t, rest, me, sh, z), (arg.most(od, t, Con{t2, rest}, me, sm, z), ({\{True: \{Nil: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}}; \{False: \{Nil: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}}; \{}}} : @path2: Bool -> @s2: Pc.Mask() -> @z2: Pc.Size -> K.Yes(Nat.is_le(Two(path2, z2), Pc.Pot(Con{t9, rest}, me, path2, s2, z2)))}(path, t4, z), {==}))))))), (open.one(p, z, q, x, y, o1), {==})))))))))

# FACT: a match as a value
def near(+z: Pc.Size, +k0: List<&2, Word(8n)>, +i: Nat, +j: Nat, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, hit: Pc.Claim(Nil{}, None{}, False{}, i, sh, ch, v, z), miss: Pc.Claim([Nv.Pend.arg{False{}}], None{}, False{}, j, sm, cm, w, z)) -> Fn.Body(Nv.Mask.or(sh, sm), Nv.Mat.code(None{}, Nv.Mode.one{}, k0, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z):
  +t5: Nv.Pend = Nv.Pend.arg{False{}}
  +t4: L.E = L.P{L.C{Nu.n320()}, L.V{0n}}
  +t2: L.Hy = L.F{L.P{L.P{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.V{0n}}}, L.C{29n}}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.V{4n}}}
  +t1 = Nv.Mask.or(sh, sm)
  -t3 = Nat.add(Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(t1, z))
  +y => +ie => (+xh = {Pc.Cost(Nv.Code.trim(None{}, sh, sm, Cd.Atom.loc{0n}, 7n, Nil{}, Cd.Atom.loc{6n}, ch), z, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.list.at(), By.Know.at{2n}, By.Know.nil{}], 2n, False{}) : Nat}; +xm = {Pc.Cost(Nv.Code.trim(None{}, sm, sh, Cd.Atom.loc{0n}, 7n, [t5], Cd.Atom.loc{1n}, cm), z, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.list.at(), By.Know.at{2n}, By.Know.nil{}], 2n, False{}) : Nat}; +all = {Nat.add(25n, Nat.add(0n, Nat.add(4n, Nat.add(xh, xm)))) : Nat}; +sum = {both(z, None{}, Nil{}, [t5], False{}, i, False{}, j, sh, sm, v, w, xh, xm, 0n, 29n, Fn.Near.pot(t1, z), arm(z, None{}, Nil{}, False{}, i, sh, sm, ch, v, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.list.at(), By.Know.at{2n}, By.Know.nil{}], 7n, Cd.Atom.loc{6n}, 2n, {==}, {==}, ie, {==}, {==}, {==}, hit), arm(z, None{}, [t5], False{}, j, sm, sh, cm, w, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.list.at(), By.Know.at{2n}, By.Know.nil{}], 7n, Cd.Atom.loc{1n}, 2n, {==}, {==}, (%Wa.or.comm(sh, sm) : Pc.Is.env(_, y, z); ie), {\{Pc.Size.small: ({==}, ({==}, {==})); \{Pc.Size.mid: ({==}, ({==}, {==})); \{Pc.Size.large: ({==}, ({==}, {==})); \{}}}} : @z3: Pc.Size -> Pc.Is.list(Fn.Near(), z3)}(z), {==}, {==}, miss), {\{Pc.Size.small: \{Nil: \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{Con: _ => _ => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{}}}; \{Pc.Size.mid: \{Nil: \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{Con: _ => _ => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{}}}; \{Pc.Size.large: \{Nil: \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{Con: _ => _ => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{}}}; \{}}}} : @z2: Pc.Size -> @sh2: Pc.Mask() -> @sm2: Pc.Mask() -> K.Yes(Nat.is_le(Nat.add(0n, Nat.add(Nat.add(29n, Ends(sh2, sm2, z2)), Nat.add(Pc.Pot.of2(sh2, z2), Pc.Pot([t5], None{}, False{}, sm2, z2)))), Nat.add(896n, Nat.add(Fn.Near.pot(Nv.Mask.or(sh2, sm2), z2), Nat.add(Nat.add(0n, 0n), Nat.add(0n, 0n))))))}(z, sh, sm)) : K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.add(320n, Nat.add(0n, Pc.Charge(t1))), 29n), Nat.add(xh, xm)), t3))}; L.le([Pc.Charge(t1), Nat.max(2n, all), Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(t1, z)], [L.F{L.P{t4, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}], L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.V{0n}}}, L.P{L.V{2n}, L.V{3n}}, (Swords.add.max(Nat.add(320n, Pc.Charge(t1)), 2n, all, t3, L.le([Pc.Charge(t1), xh, xm, Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(t1, z)], [t2], L.P{t4, L.C{2n}}, L.P{L.V{3n}, L.V{4n}}, (sum, {==})), L.le([Pc.Charge(t1), xh, xm, Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(t1, z)], [t2], L.P{t4, L.P{L.C{25n}, L.P{L.C{0n}, L.P{L.C{4n}, L.P{L.V{1n}, L.V{2n}}}}}}, L.P{L.V{3n}, L.V{4n}}, (sum, {==}))), {==})))

# The law
# -------

# FACT: a match as a value, in a function of any size
def bodies(+k0: List<&2, Word(8n)>, +i: Nat, +j: Nat, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, hit: Pc.Claims(Nil{}, None{}, False{}, i, sh, ch, v), miss: Pc.Claims([Nv.Pend.arg{False{}}], None{}, False{}, j, sm, cm, w)) -> Fn.Bodies(Nv.Mask.or(sh, sm), Nv.Mat.code(None{}, Nv.Mode.one{}, k0, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w))):
  (h1, h) = hit
  (h2, h3) = h
  (g1, g) = miss
  (g2, g3) = g
  (near(Pc.Size.small{}, k0, i, j, sh, ch, sm, cm, v, w, h1, g1), (near(Pc.Size.mid{}, k0, i, j, sh, ch, sm, cm, v, w, h2, g2), near(Pc.Size.large{}, k0, i, j, sh, ch, sm, cm, v, w, h3, g3)))

# a claim with x more
def claim.up(+ds: Pends(), +me: Pc.Me(), +path: Bool, +n: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +x: Nat, +z: Pc.Size, +hw: K.Yes(Nat.is_le(w, Nat.add(x, w))), h: Pc.Claim(ds, me, path, n, s, c, w, z)) -> Pc.Claim(ds, me, path, n, s, c, Nat.add(x, w), z):
  +e => +p => +a => +k => +late => g =>
    +u = Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), Pc.Fields.pay(ds, z)), Nat.add(Pc.Cost(c, z, Pc.Env.of(ds, me, e, p, a), k, late), Pc.Charge(s))))
    +r = Pc.Pot(ds, me, path, s, z)
    L.le([u, w, r, x], [L.f.V2()], L.V{0n}, L.P{L.P{L.V{3n}, L.V{1n}}, L.V{2n}}, (h(e, p, a, k, late, g), {==}))

def claims.up(+ds: Pends(), +me: Pc.Me(), +path: Bool, +n: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +x: Nat, h: Pc.Claims(ds, me, path, n, s, c, w)) -> Pc.Claims(ds, me, path, n, s, c, Nat.add(x, w)):
  (h1, g) = h
  (h2, h3) = g
  (claim.up(ds, me, path, n, s, c, w, x, Pc.Size.small{}, L.le.up(x, w), h1), (claim.up(ds, me, path, n, s, c, w, x, Pc.Size.mid{}, L.le.up(x, w), h2), claim.up(ds, me, path, n, s, c, w, x, Pc.Size.large{}, L.le.up(x, w), h3)))

# the label is the head of a pair: its rest is taken apart only when there are few fields
def few.law(few: Bool, +n: Nat, +e: {Nat.is_lt(n, 16n) == few : Bool}, +z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +raw: Bool, +tree: K.Yes(Ws.Path.ok(path, me)), +pays: K.Yes(Ws.Mat.pays(path, oh, i, od, j, m)),
  hit: Pc.Claims(Nv.Mat.hit(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest}), me, oh, i, sh, ch, v), miss: Pc.Claims(Nv.Mat.miss(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest}), me, od, j, sm, cm, w)) ->
  Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, path, m, Nv.Mat.needs(Nv.Mat.mode.case(few, n), sh, sm), Pc.Out.of(raw, Nv.Fun.out(Con{Nv.Pend.two{t}, rest}, me, False{}, Nv.Mat.needs(Nv.Mat.mode.case(few, n), sh, sm), Nv.Mat.code(me, Nv.Mat.mode.case(few, n), k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm))), Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))), z):
  match few:
    case True{}:
      +t13 = Nt.Special.of(k0)
      +t12 = lets.most(n, z)
      +t9: L.E = L.P{L.P{L.C{128n}, L.M{18n, L.V{1n}}}, L.V{2n}}
      +t8 = K.lt.le(n, 16n, e)
      +t6: L.E = L.P{L.C{0n}, L.C{0n}}
      +t10: L.E = L.P{L.C{Nu.n896()}, L.P{L.C{0n}, L.P{L.P{L.C{0n}, L.M{Nu.n80(), L.V{0n}}}, t6}}}
      +t5: Nv.Pend = Nv.Pend.fields{n, t}
      +t4 = Nv.Mask.or(sh, sm)
      +t2: Nv.Pend = Nv.Pend.two{t}
      +t11 = Nv.Mat.code(me, Nv.Mode.case{n}, k0, Con{t2, rest}, sh, ch, sm, cm)
      Fn.wait(raw, z, path, t2, rest, me, m, False{}, t4, t11, Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))),
        +e2 => +p => +a => +k => late => pl => placed(t2, rest, me, path, m, t4, t11, Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))), z, {==}, e2, p, a, k, late, pl, +ie => +ip => +ha => +hk => (+hi = {Nv.Mat.case.code(me, Te.rebuild.from(n), sh, sm, Con{t5, rest}, ch) : Cd.Code}; +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 5n, Con{t2, rest}, Cd.Atom.loc{1n}, cm) : Cd.Code}; +d1 = {Cd.Code.case{Cd.Atom.loc{3n}, k0, n, hi, mi} : Cd.Code}; opened(p, z, d1, [e2, p, a], k, add.Charge(path, m, z, sh, sm), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))), Pc.Pot(Con{t2, rest}, me, path, t4, z)), ip, +q => +x => +y => +o1 => (-t3 = Nat.add(Nat.add(add.Charge(path, m, z, sh, sm), q), Nat.add(Nat.add(96n, Nat.mul(10n, Tr.R(z))), Nat.add(Nat.mul(3n, By.Price(x, Tr.R(z))), Nat.add(Nat.add(By.Fields.cost(t13, n, Tr.R(z)), By.cost.named(k0)), Pc.Cost(mi, z, [e2, p, a, x, y], k, False{}))))); (+t1 = Os.with([e2, p, a, x, y], Loads(n, z)); L.le([add.Charge(path, m, z, sh, sm), q, Tr.R(z), By.Price(x, Tr.R(z)), Nat.add(By.Fields.cost(t13, n, Tr.R(z)), By.cost.named(k0)), Pc.Cost(mi, z, [e2, p, a, x, y], k, False{}), Pc.Cost(hi, z, t1, k, False{}), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))), Pc.Pot(Con{t2, rest}, me, path, t4, z))], [L.F{L.P{L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.C{Nu.n96()}, L.M{10n, L.V{2n}}}, L.P{L.M{3n, L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}}}, L.V{6n}}, L.V{7n}}], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.C{Nu.n96()}, L.M{10n, L.V{2n}}}, L.P{L.M{3n, L.V{3n}}, L.P{L.V{4n}, L.P{L.V{6n}, L.V{5n}}}}}}, L.V{7n}, ((+env0 = t1; +size = {(%Equal.sym(Nat, Os.size(env0), Nat.add(5n, Os.size(Loads(n, z))), Os.size.with([e2, p, a, x, y], Loads(n, z))) : {_ == Nat.add(5n, n) : Nat}; Equal.cong(Nat, Nat, u => Nat.add(5n, u), Os.size(Loads(n, z)), n, loads.size(n, z))) : {Os.size(env0) == Nat.add(5n, n) : Nat}}; Tr.rebuild(o => K.Yes(Nat.is_le(Nat.add(t3, Pc.Cost(Nv.Mat.case.code(me, o, sh, sm, Con{t5, rest}, ch), z, env0, k, False{})), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))), Pc.Pot(Con{t2, rest}, me, path, t4, z)))), Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, z, env0, False{}, Nil{}, Nat.add(5n, n), 0n, env0, False{}, Nil{}, Nat.mul(Entry(z), n), Tr.at.first(z, env0, False{}, Nat.add(5n, n), size), from.kept(n, 5n, Nil{}, [e2, p, a, x, y], z, {==}, Unit{}), open.tail(p, z, q, x, y, o1), L.le([Tr.Built(Nv.Atoms.from(n, 5n, Nil{}), env0, Tr.R(z)), Nat.mul(Entry(z), n)], [L.F{L.V{0n}, L.P{L.C{0n}, L.V{1n}}}], L.P{t6, L.V{0n}}, L.V{1n}, (from.built(n, 5n, Nil{}, [e2, p, a, x, y], z, {==}, Unit{}), {==})), +ops => +b => +n2 => +x2 => +env2 => +l2 => +more => +done => (+t7 = Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, n2, Con{t5, rest}, b, ch); (+top = Nat.mul(Entry(z), n); +at = Tr.done.at(z, t1, False{}, ops, b, n2, x2, env2, l2, more, top, done); +ib = Tr.done.list(z, t1, False{}, ops, b, n2, x2, env2, l2, more, top, done); +es = Tr.at.env(z, t1, False{}, ops, n2, x2, env2, l2, more, at); +sz = Tr.at.size(z, t1, False{}, ops, n2, x2, env2, l2, more, at); +d = {t7 : Cd.Code}; %Equal.sym(Nat, Pc.Cost(Nv.Ops.code(ops, d), z, t1, k, False{}), Nat.add(x2, Pc.Cost(d, z, env2, k, l2)), Tr.at.cost(z, t1, False{}, ops, n2, x2, env2, l2, more, at, d, k)) : K.Yes(Nat.is_le(Nat.add(t3, _), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))), Pc.Pot(Con{t2, rest}, me, path, t4, z)))); L.le([add.Charge(path, m, z, sh, sm), Tr.R(z), Nat.mul(Each(z), n), Pc.Cost(d, z, env2, k, l2), Pc.Cost(mi, z, [e2, p, a, x, y], k, False{}), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{t2, rest}, me, path, t4, z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z)), x2, Nat.mul(Entry(z), n), By.Fields.cost(t13, n, Tr.R(z)), Nat.mul(Let(z), n), By.cost.named(k0), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))), Pc.Pot(Con{t2, rest}, me, path, t4, z))], [L.F{L.P{L.P{L.V{0n}, t9}, L.P{L.V{3n}, L.V{4n}}}, L.V{5n}}, L.F{L.P{L.V{6n}, L.P{L.M{3n, L.V{7n}}, L.V{8n}}}, L.P{L.C{32n}, L.M{8n, L.V{1n}}}}, L.F{L.V{9n}, L.V{10n}}, L.F{L.V{11n}, L.V{12n}}, L.F{L.P{L.V{12n}, L.V{10n}}, L.V{2n}}, L.F{L.P{L.V{5n}, L.V{13n}}, L.V{14n}}], L.P{L.P{L.P{L.V{0n}, L.V{6n}}, L.P{L.P{L.C{Nu.n96()}, L.M{10n, L.V{1n}}}, L.P{L.M{3n, L.V{7n}}, L.P{L.P{L.V{11n}, L.V{13n}}, L.V{4n}}}}}, L.P{L.V{9n}, L.V{3n}}}, L.V{14n}, (both(z, me, Con{t5, rest}, Con{t2, rest}, oh, i, od, j, sh, sm, v, w, Pc.Cost(d, z, env2, k, l2), Pc.Cost(mi, z, [e2, p, a, x, y], k, False{}), Pc.Path.pay(path, m, z), Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z))), Nat.mul(Each(z), n)), Pc.Pot(Con{t2, rest}, me, path, t4, z), Sz.bool(l2, l => @i2: K.Yes(Bool.or(Bool.not(l), False{})) -> Arm(z, me, Con{t5, rest}, oh, i, sh, sm, v, Pc.Cost(t7, z, env2, k, l)), i2 => K.ff(Arm(z, me, Con{t5, rest}, oh, i, sh, sm, v, Pc.Cost(t7, z, env2, k, True{})), i2), i2 => arm(z, me, Con{t5, rest}, oh, i, sh, sm, ch, v, env2, n2, b, k, sz, olds(Con{t5, rest}, me, b, n2, (%sz : K.Yes(Bool.and(Ws.Atom.is_old(b, _), Nat.is_lt(2n, _))); K.and.i(Ws.Atom.is_old(b, Os.size(env2)), Nat.is_lt(2n, Os.size(env2)), {\{Cd.Atom.loc: i3 => h22 => get.old(env2, i3, z, h22); \{Cd.Atom.lab: _ => h22 => {==}; \{Cd.Atom.rfl: h22 => {==}; \{Cd.Atom.opq: h22 => {==}; \{Cd.Atom.nil: h22 => {==}; \{Cd.Atom.glo: _ => h22 => {==}; \{Cd.Atom.bad: h22 => {==}; \{}}}}}}}} : @b2: Cd.Atom -> @h22: Pc.Is.list(By.Atom.know(b2, env2), z) -> K.Yes(Ws.Atom.is_old(b2, Os.size(env2)))}(b, ib), (%Equal.sym(Os.Env(), env2, Os.with(Con{e2, Con{p, Con{a, Con{x, Con{y, Loads(n, z)}}}}}, more), es) : K.Yes(Nat.is_lt(2n, Os.size(_))); {==})))), (%Equal.sym(Os.Env(), env2, Os.with(t1, more), es) : Pc.Is.env(t4, By.Atom.know(Cd.Atom.loc{0n}, _), z); ie), ib, (%Equal.sym(Os.Env(), env2, Os.with(t1, more), es) : K.Yes(Nat.is_le(By.Atom.price(Cd.Atom.loc{2n}, _, Tr.R(z)), Pc.A.most(oh))); Pc.a.to(path, oh, a, z, ha, K.p2.fst(K.Yes.of2(oh, path), K.Yes.of2(od, path), pays.on(path, oh, od, i, j, m, pays)))), hk, Tr.pick(z, Con{t5, rest}, me, oh, i, sh, ch, v, hit)))(Tr.at.late(z, t1, False{}, ops, n2, x2, env2, l2, more, at)), arm(z, me, Con{t2, rest}, od, j, sm, sh, cm, w, [e2, p, a, x, y], 5n, Cd.Atom.loc{1n}, k, {==}, olds(Con{t2, rest}, me, Cd.Atom.loc{1n}, 5n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e2, z); ie), ip, Pc.a.to(path, od, a, z, ha, K.p2.snd(K.Yes.of2(oh, path), K.Yes.of2(od, path), pays.on(path, oh, od, i, j, m, pays))), hk, Tr.pick(z, Con{t2, rest}, me, od, j, sm, cm, w, miss)), L.le([Pc.Path.pay(path, m, z), Tr.R(z), Nat.mul(Each(z), n), Fld(oh, z), Gap(z), Gain(path, od, z), Pc.Path.pay(oh, i, z), Pc.Fields.all(n, z), Pc.Path.pay(od, j, z), Pc.Pot(Con{t5, rest}, me, oh, sh, z), Pc.Pot(Con{t2, rest}, me, od, sm, z), Ends(sh, sm, z), Pc.Pot(Con{t2, rest}, me, od, t4, z), Pc.Pot(Con{t2, rest}, me, path, t4, z)], [L.F{L.P{L.V{0n}, L.P{t9, L.P{L.V{3n}, L.V{4n}}}}, L.P{L.C{Nu.n896()}, L.P{L.V{5n}, L.P{L.P{L.V{6n}, L.V{7n}}, L.P{L.V{8n}, L.C{0n}}}}}}, L.F{L.V{9n}, L.V{3n}}, L.F{L.P{L.V{10n}, L.V{11n}}, L.P{L.V{12n}, L.V{4n}}}, L.F{L.P{L.V{12n}, L.V{5n}}, L.V{13n}}], L.P{L.V{0n}, L.P{L.P{t9, L.V{11n}}, L.P{L.V{9n}, L.V{10n}}}}, L.P{L.C{Nu.n896()}, L.P{L.V{13n}, L.P{L.P{L.V{6n}, L.V{7n}}, L.P{L.V{8n}, L.C{0n}}}}}, ({\{True: \{True: \{True: +z02 => h3 => K.ff(K.Yes(Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, z02), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z02))), Nat.mul(Each(z02), n)), Nat.add(Fld(True{}, z02), Gap(z02)))), Nat.add(896n, Nat.add(Gain(True{}, True{}, z02), Nat.add(Nat.add(Pc.Path.pay(True{}, i, z02), Pc.Fields.all(n, z02)), Nat.add(Pc.Path.pay(True{}, j, z02), 0n)))))), h3); \{False: \{Pc.Size.small: h3 => L.le([m, i, n], [L.W{278n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.M{278n, L.V{0n}}, L.P{L.P{L.C{146n}, L.M{77n, L.V{2n}}}, L.C{560n}}}, L.P{L.C{896n}, L.P{L.C{158n}, L.P{L.P{L.M{278n, L.V{1n}}, L.M{80n, L.V{2n}}}, t6}}}, (h3, {==})); \{Pc.Size.mid: h3 => L.le([m, i, n], [L.W{273n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.W{6n, L.V{2n}, L.C{15n}}], L.P{L.M{273n, L.V{0n}}, L.P{L.P{L.C{164n}, L.M{86n, L.V{2n}}}, L.C{556n}}}, L.P{L.C{896n}, L.P{L.C{187n}, L.P{L.P{L.M{273n, L.V{1n}}, L.M{80n, L.V{2n}}}, t6}}}, (h3, (t8, {==}))); \{Pc.Size.large: h3 => L.le([m, i, n], [L.W{12n, L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.F{L.V{2n}, L.C{15n}}], L.P{L.M{12n, L.V{0n}}, L.P{L.P{L.C{218n}, L.M{113n, L.V{2n}}}, L.C{506n}}}, L.P{L.C{896n}, L.P{L.C{4n}, L.P{L.P{L.M{12n, L.V{1n}}, L.M{112n, L.V{2n}}}, t6}}}, (h3, (t8, {==}))); \{}}}}; \{}}}; \{False: \{True: \{Pc.Size.small: h3 => L.le([m, j, n], [L.W{278n, L.V{0n}, L.V{1n}}], L.P{L.M{278n, L.V{0n}}, L.P{L.P{L.C{146n}, L.M{77n, L.V{2n}}}, L.C{458n}}}, L.P{L.C{896n}, L.P{L.C{0n}, L.P{L.P{L.C{0n}, L.M{80n, L.V{2n}}}, L.P{L.M{278n, L.V{1n}}, L.C{0n}}}}}, (h3, {==})); \{Pc.Size.mid: h3 => L.le([m, j, n], [L.W{273n, L.V{0n}, L.V{1n}}, L.W{6n, L.V{2n}, L.C{15n}}], L.P{L.M{273n, L.V{0n}}, L.P{L.P{L.C{164n}, L.M{86n, L.V{2n}}}, L.C{454n}}}, L.P{L.C{896n}, L.P{L.C{0n}, L.P{L.P{L.C{0n}, L.M{80n, L.V{2n}}}, L.P{L.M{273n, L.V{1n}}, L.C{0n}}}}}, (h3, (t8, {==}))); \{Pc.Size.large: h3 => L.le([m, j, n], [L.W{12n, L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.C{15n}}], L.P{L.M{12n, L.V{0n}}, L.P{L.P{L.C{218n}, L.M{113n, L.V{2n}}}, L.C{502n}}}, L.P{L.C{896n}, L.P{L.C{0n}, L.P{L.P{L.C{0n}, L.M{112n, L.V{2n}}}, L.P{L.M{12n, L.V{1n}}, L.C{0n}}}}}, (h3, (t8, {==}))); \{}}}}; \{False: \{Pc.Size.small: h3 => L.le([m, n], [L.W{278n, L.V{0n}, L.C{1n}}], L.P{L.M{278n, L.V{0n}}, L.P{L.P{L.C{146n}, L.M{77n, L.V{1n}}}, L.C{458n}}}, L.P{L.C{896n}, L.P{L.C{158n}, L.P{L.P{L.C{0n}, L.M{80n, L.V{1n}}}, t6}}}, (h3, {==})); \{Pc.Size.mid: h3 => L.le([m, n], [L.W{273n, L.V{0n}, L.C{1n}}, L.W{6n, L.V{1n}, L.C{15n}}], L.P{L.M{273n, L.V{0n}}, L.P{L.P{L.C{164n}, L.M{86n, L.V{1n}}}, L.C{454n}}}, L.P{L.C{896n}, L.P{L.C{187n}, L.P{L.P{L.C{0n}, L.M{80n, L.V{1n}}}, t6}}}, (h3, (t8, {==}))); \{Pc.Size.large: h3 => L.le([m, n], [L.W{12n, L.V{0n}, L.C{1n}}, L.F{L.V{1n}, L.C{15n}}], L.P{L.M{12n, L.V{0n}}, L.P{L.P{L.C{218n}, L.M{113n, L.V{1n}}}, L.C{502n}}}, L.P{L.C{896n}, L.P{L.C{4n}, L.P{L.P{L.C{0n}, L.M{112n, L.V{1n}}}, t6}}}, (h3, (t8, {==}))); \{}}}}; \{}}}; \{}}}; \{False: \{True: \{True: +z02 => h3 => K.ff(K.Yes(Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, z02), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z02))), Nat.mul(Each(z02), n)), Nat.add(Fld(True{}, z02), Gap(z02)))), Nat.add(896n, Nat.add(Gain(False{}, True{}, z02), Nat.add(Nat.add(Pc.Path.pay(True{}, i, z02), Pc.Fields.all(n, z02)), Nat.add(Pc.Path.pay(True{}, j, z02), 0n)))))), h3); \{False: +z02 => h3 => K.ff(K.Yes(Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, z02), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z02))), Nat.mul(Each(z02), n)), Nat.add(Fld(True{}, z02), Gap(z02)))), Nat.add(896n, Nat.add(Gain(False{}, False{}, z02), Nat.add(Nat.add(Pc.Path.pay(True{}, i, z02), Pc.Fields.all(n, z02)), Nat.add(Pc.Path.pay(False{}, j, z02), 0n)))))), h3); \{}}}; \{False: \{True: +z02 => h3 => K.ff(K.Yes(Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, z02), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z02))), Nat.mul(Each(z02), n)), Nat.add(Fld(False{}, z02), Gap(z02)))), Nat.add(896n, Nat.add(Gain(False{}, True{}, z02), Nat.add(Nat.add(Pc.Path.pay(False{}, i, z02), Pc.Fields.all(n, z02)), Nat.add(Pc.Path.pay(True{}, j, z02), 0n)))))), h3); \{False: \{Pc.Size.small: h3 => L.le([n], Nil{}, L.P{L.C{0n}, L.P{L.P{L.C{146n}, L.M{77n, L.V{0n}}}, L.C{458n}}}, t10, {==}); \{Pc.Size.mid: h3 => L.le([n], [L.W{6n, L.V{0n}, L.C{15n}}], L.P{L.C{0n}, L.P{L.P{L.C{164n}, L.M{86n, L.V{0n}}}, L.C{454n}}}, t10, (t8, {==})); \{Pc.Size.large: h3 => L.le([n], [L.F{L.V{0n}, L.C{15n}}], L.P{L.C{0n}, L.P{L.P{L.C{218n}, L.M{113n, L.V{0n}}}, L.C{502n}}}, L.P{L.C{Nu.n896()}, L.P{L.C{0n}, L.P{L.P{L.C{0n}, L.M{112n, L.V{0n}}}, t6}}}, (t8, {==})); \{}}}}; \{}}}; \{}}}; \{}}} : @path5: Bool -> @oh2: Bool -> @od3: Bool -> @z4: Pc.Size -> @h3: K.Yes(Ws.Mat.pays(path5, oh2, i, od3, j, m)) -> K.Yes(Nat.is_le(Nat.add(Pc.Path.pay(path5, m, z4), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z4))), Nat.mul(Each(z4), n)), Nat.add(Fld(oh2, z4), Gap(z4)))), Nat.add(896n, Nat.add(Gain(path5, od3, z4), Nat.add(Nat.add(Pc.Path.pay(oh2, i, z4), Pc.Fields.all(n, z4)), Pc.add.of2(od3, j, z4))))))}(path, oh, od, z, pays), (Sz.bool(oh, path2 => K.Yes(Nat.is_le(Pc.Pot(Con{t5, rest}, me, path2, sh, z), Fld(path2, z))), K.le.refl(Fld(True{}, z)), K.le.refl(Fld(False{}, z))), ({\{Nil: \{Nil: \{True: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{False: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}}; \{Con: _ => _ => \{True: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{False: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}}; \{}}}; \{Con: _ => _ => \{Nil: \{True: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{False: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}}; \{Con: _ => _ => \{True: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{False: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}}; \{}}}; \{}}} : @sh2: Pc.Mask() -> @sm2: Pc.Mask() -> @path3: Bool -> @z2: Pc.Size -> K.Yes(Nat.is_le(Nat.add(Pc.Pot(Con{t2, rest}, me, path3, sm2, z2), Ends(sh2, sm2, z2)), Nat.add(Pc.Pot(Con{t2, rest}, me, path3, Nv.Mask.or(sh2, sm2), z2), Gap(z2))))}(sh, sm, od, z), ({\{False: \{False: s0 => z0 => h2 => L.le([Pc.Pot(Con{t2, rest}, me, False{}, s0, z0)], Nil{}, L.P{L.V{0n}, L.C{0n}}, L.V{0n}, {==}); \{True: +s0 => +z0 => h2 => K.ff(K.Yes(Nat.is_le(Nat.add(Pc.Pot(Con{t2, rest}, me, True{}, s0, z0), 0n), Pc.Pot(Con{t2, rest}, me, False{}, s0, z0))), h2); \{}}}; \{True: \{True: s0 => z0 => h2 => L.le([Pc.Pot(Con{t2, rest}, me, True{}, s0, z0)], Nil{}, L.P{L.V{0n}, L.C{0n}}, L.V{0n}, {==}); \{False: \{Nil: \{Pc.Size.small: h2 => {==}; \{Pc.Size.mid: h2 => {==}; \{Pc.Size.large: h2 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h2 => {==}; \{Pc.Size.mid: h2 => {==}; \{Pc.Size.large: h2 => {==}; \{}}}}; \{}}}; \{}}}; \{}}} : @path4: Bool -> @od2: Bool -> @s2: Pc.Mask() -> @z3: Pc.Size -> @h2: K.Yes(Bool.or(path4, Bool.not(od2))) -> K.Yes(Nat.is_le(Nat.add(Pc.Pot(Con{t2, rest}, me, od2, s2, z3), Gain(path4, od2, z3)), Pc.Pot(Con{t2, rest}, me, path4, s2, z3)))}(path, od, t4, z, od.ok(path, oh, od, i, j, m, pays)), {==})))))), (open.one(p, z, q, x, y, o1), (L.le([x2, Tr.Late(l2, z), top], [L.f.P2()], L.V{0n}, L.V{2n}, (Tr.done.top(z, t1, False{}, ops, b, n2, x2, env2, l2, more, top, done), {==})), ({\{Nt.Special.none: K.le.of_zero(Nat.mul(Let(z), n)); \{Nt.Special.zero: t12; \{Nt.Special.succ: t12; \{Nt.Special.wnil: t12; \{Nt.Special.wcon: t12; \{Nt.Special.u32: t12; \{}}}}}}} : @s22: Nt.Special -> K.Yes(Nat.is_le(By.Fields.cost(s22, n, Tr.R(z)), Nat.mul(Let(z), n)))}(t13), ({\{Pc.Size.small: L.le([n], Nil{}, L.P{L.M{Nu.n55(), L.V{0n}}, L.M{22n, L.V{0n}}}, L.M{77n, L.V{0n}}, {==}); \{Pc.Size.mid: L.le([n], Nil{}, L.P{L.M{Nu.n61(), L.V{0n}}, L.M{25n, L.V{0n}}}, L.M{86n, L.V{0n}}, {==}); \{Pc.Size.large: L.le([n], Nil{}, L.P{L.M{Nu.n79(), L.V{0n}}, L.M{34n, L.V{0n}}}, L.M{113n, L.V{0n}}, {==}); \{}}}} : @z22: Pc.Size -> K.Yes(Nat.is_le(Nat.add(Nat.mul(Let(z22), n), Nat.mul(Entry(z22), n)), Nat.mul(Each(z22), n)))}(z), (L.le([v, w, By.cost.named(k0), Pc.Pot(Con{t2, rest}, me, path, t4, z)], Nil{}, L.P{L.P{L.P{L.C{Nu.n576()}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, L.V{2n}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}}, L.V{3n}}, {==}), {==}))))))))))), {==}))))))))
    case False{}:
      Fn.wait(raw, z, path, Nv.Pend.two{t}, rest, me, m, few, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.cost.named(k0), w))),
        two.claim(z, me, t, rest, path, oh, i, od, j, m, k0, sh, ch, sm, cm, v, Nat.add(By.cost.named(k0), w), pays, Tr.pick(z, Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, hit), claim.up(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, By.cost.named(k0), z, L.le.up(By.cost.named(k0), w), Tr.pick(z, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, miss))))

# LAW
def Ws.mat(z, ds, me, fs, k, path, oh, i, od, j, m, raw, h, d, v, w, pends, tree, pays, least, hit, miss):
  match ds me fs path oh od h d:
    case Nil{} None{} _ True{} True{} True{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ True{} True{} False{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ True{} False{} True{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ True{} False{} False{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ False{} True{} True{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pays)
    case Nil{} None{} _ False{} True{} False{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pays)
    case Nil{} None{} _ False{} False{} True{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pays)
    case Nil{} None{} _ False{} False{} False{} Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      Fn.value(raw, z, m, path, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, [Nv.Pend.arg{path}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), bodies(k, i, j, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), hit, claims.up([Nv.Pend.arg{path}], me, path, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), miss)))
    case Nil{} Some{+k1} _ +path +oh +od Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      Fn.tree(raw, z, path, k1, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))),
        one.claim(z, me, False{}, ds, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), pays, {==}, tree, Tr.pick(z, ds, me, oh, i, sh, ch, v, hit), claim.up([Nv.Pend.arg{False{}}], me, od, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), z, L.le.up(By.Tree.cost(Sl.Tree.named(k)), w), Tr.pick(z, [Nv.Pend.arg{False{}}], me, od, j, sm, cm, w, miss))))
    case Con{Nv.Pend.arg{+t}, +rest} +me _ +path +oh +od Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      Fn.wait(raw, z, path, Nv.Pend.arg{t}, rest, me, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, ds, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))),
        one.claim(z, me, t, rest, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), pays, pends, tree, Tr.pick(z, rest, me, oh, i, sh, ch, v, hit), claim.up(ds, me, od, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), z, L.le.up(By.Tree.cost(Sl.Tree.named(k)), w), Tr.pick(z, ds, me, od, j, sm, cm, w, miss))))
    case Con{Nv.Pend.two{+t}, +rest} +me None{} +path +oh +od Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      Fn.wait(raw, z, path, Nv.Pend.two{t}, rest, me, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, ds, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))),
        two.claim(z, me, t, rest, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), pays, Tr.pick(z, Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, hit), claim.up(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), z, L.le.up(By.Tree.cost(Sl.Tree.named(k)), w), Tr.pick(z, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, miss))))
    case Con{Nv.Pend.two{+t}, +rest} +me Some{+n} +path +oh +od Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      few.law(Nat.is_lt(n, 16n), n, {==}, z, me, t, rest, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, w, raw, tree, pays, hit, miss)
    case Con{Nv.Pend.field{_}, _} +me +fs +path _ _ Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pends)
    case Con{Nv.Pend.fields{_, _}, _} +me +fs +path _ _ Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      K.ff(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pends)

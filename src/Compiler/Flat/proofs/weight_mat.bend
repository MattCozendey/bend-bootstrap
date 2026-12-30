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
import ../../../Shared/proofs/lin.bend as Li
import ./weight_nums.bend as Nu
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kw
import ./weight_ops.bend as Os
import ./weight_trim.bend as Tr
import ./weight_wait.bend as Wa
import ./weight_fun.bend as Fn

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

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

def or.len(a: Pc.Mask(), b: Pc.Mask()) -> {Nat.is_le(Nat.add(Nat.min(Pc.Len(a), Pc.Len(b)), Pc.Len(Nv.Mask.or(a, b))), Nat.add(Pc.Len(a), Pc.Len(b))) == True{} : Bool}:
  match a b:
    case Nil{} +b0:
      K.le.refl(Pc.Len(b0))
    case Con{_, +xs} Nil{}:
      Li.lin([Pc.Len(xs)], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, {==}, {==})
    case Con{+x, +xs} Con{+y, +ys}:
      Li.lin([Nat.min(Pc.Len(xs), Pc.Len(ys)), Pc.Len(Nv.Mask.or(xs, ys)), Pc.Len(xs), Pc.Len(ys)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, {==}, (or.len(xs, ys), {==}))

def First(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 58n, 67n, 93n)

# what both cuts cost before the variables: nothing when a part has none
def Ends(a: Pc.Mask(), b: Pc.Mask(), z: Pc.Size) -> Nat:
  match a b:
    case Con{_, _} Con{_, _}:
      Nat.mul(2n, First(z))
    case _ _:
      0n

def ends.most(a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size) -> {Nat.is_le(Ends(a, b, z), Nat.mul(2n, First(z))) == True{} : Bool}:
  match a b:
    case Nil{} _:
      K.le.of_zero(Nat.mul(2n, First(z)))
    case Con{_, _} Nil{}:
      K.le.of_zero(Nat.mul(2n, First(z)))
    case Con{_, _} Con{_, _}:
      K.le.refl(Nat.mul(2n, First(z)))

# FACT: the variables of both parts pay for both cuts
def cuts(a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size) -> {Nat.is_le(Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Pc.Charge(Nv.Mask.or(a, b))), Nat.add(Nat.add(Pc.Charge(a), Pc.Charge(b)), Ends(a, b, z))) == True{} : Bool}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +ys}:
      Li.lin([Pc.Len(ys)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.by{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.by{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.k{0n}}, {==}, {==})
    case Con{_, +xs} Nil{}:
      Li.lin([Pc.Len(xs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.by{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.by{Nu.n256(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.k{0n}}, {==}, {==})
    case Con{+x, +xs} Con{+y, +ys}:
      %min.comm(Pc.Len(xs), Pc.Len(ys)) : {Nat.is_le(Nat.add(Nat.add(Nat.add(First(z), Nat.mul(128n, Nat.min(Pc.Len(xs), Pc.Len(ys)))), Nat.add(First(z), Nat.mul(128n, _))), Nat.mul(Pc.Len(Nv.Mask.or(xs, ys)), 256n)), Nat.add(Nat.add(Nat.mul(Pc.Len(xs), 256n), Nat.mul(Pc.Len(ys), 256n)), Nat.mul(2n, First(z)))) == True{} : Bool}
      Li.lin([Nat.min(Pc.Len(xs), Pc.Len(ys)), Pc.Len(Nv.Mask.or(xs, ys)), Pc.Len(xs), Pc.Len(ys), First(z)], [Li.Hy{Nu.n256(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{0n}}}}, Li.Ex.by{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.by{Nu.n256(), Li.Ex.v{2n}}, Li.Ex.by{Nu.n256(), Li.Ex.v{3n}}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, {==}, (or.len(xs, ys), {==}))

# One part
# --------

def place(ds: Pends(), me: Pc.Me(), +path: Bool, +s: Pc.Mask(), +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +z: Pc.Size, ie: Pc.Is.env(s, e, z), ip: Pc.Is.list(p, z), ha: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path)) == True{} : Bool}, hk: {Nat.is_le(k, 6n) == True{} : Bool}) -> Pc.Place(ds, me, path, s, e, p, a, k, False{}, z):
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
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Nat.add(x, Pc.Charge(s)))), Nat.add(Pc.Cut(z, s, o), Nat.add(w, Pc.Pot(ds, me, path, s, z)))) == True{} : Bool}

def arm.at(l: Bool, +z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +y: By.Know, +p: By.Know, +a: By.Know, +k: Nat, i: Pc.Ok(Bool.or(Bool.not(l), False{})), iy: Pc.Is.env(s, y, z), ip: Pc.Is.list(p, z), ha: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path)) == True{} : Bool}, hk: {Nat.is_le(k, 6n) == True{} : Bool}, own: Pc.Claim(ds, me, path, j, s, c, w, z)) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, l)), Nat.add(w, Pc.Pot(ds, me, path, s, z))) == True{} : Bool}:
  match l:
    case True{}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s))), Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, True{})), Nat.add(w, Pc.Pot(ds, me, path, s, z))) == True{} : Bool}, i)
    case False{}:
      +x = Pc.Cost(c, z, Pc.Env.of(ds, me, y, p, a), k, False{})
      Li.lin([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z), x, Pc.Charge(s), w, Pc.Pot(ds, me, path, s, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, {==}, (own(y, p, a, k, False{}, place(ds, me, path, s, y, p, a, k, z, iy, ip, ha, hk)), {==}))

# FACT: a part c of a match, behind the cut of the environment list. o: the variables of the other
def arm(+z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +o: Pc.Mask(), +c: Cd.Code, +w: Nat, +env: Os.Env(), +n: Nat, +b: Cd.Atom, +k: Nat, +size: {Os.size(env) == n : Nat}, old: Pc.Ok(Ws.Olds(ds, me, b, n)), +list: Pc.Is.env(Nv.Mask.or(s, o), By.Atom.know(Cd.Atom.loc{0n}, env), z),
  +ip: Pc.Is.list(By.Atom.know(b, env), z), +ha: {Nat.is_le(By.Atom.price(Cd.Atom.loc{2n}, env, Tr.R(z)), Pc.A.most(path)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, own: Pc.Claim(ds, me, path, j, s, c, w, z)) -> Arm(z, me, ds, path, j, s, o, w, Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})):
  +q = Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z)), Pc.Charge(s)))
  +x = Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, False{})
  Li.lin([Pc.Path.pay(path, j, z), Pc.Fields.pay(ds, z), Pc.Charge(s), x, Pc.Cut(z, s, o), w, Pc.Pot(ds, me, path, s, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==}, (Tr.trim.sum(q, z, me, s, o, Cd.Atom.loc{0n}, n, ds, b, c, env, k, False{}, Nat.add(w, Pc.Pot(ds, me, path, s, z)), size, old, list,
        y => l => iy => i => arm.at(l, z, me, ds, path, j, s, c, w, y, By.Atom.know(b, env), By.Atom.know(Cd.Atom.loc{2n}, env), k, i, iy, ip, ha, hk, own)), {==}))

# Tests
# -----

# a test costs no more when the label is known
def test.le(x: By.Know, +r: Nat, +o: Nat, +h: Nat, +m: Nat) -> {Nat.is_le(By.Mat.cost(x, r, o, False{}, h, m), Nat.add(25n, Nat.add(Nat.mul(2n, By.Price(x, r)), Nat.add(h, m)))) == True{} : Bool}:
  match x:
    case By.Know.at{+w}:
      K.le.refl(Nat.add(25n, Nat.add(Nat.mul(2n, w), Nat.add(h, m))))
    case By.Know.list{_, _}:
      K.le.refl(Nat.add(25n, Nat.add(Nat.mul(2n, 1n+r), Nat.add(h, m))))
    case By.Know.lab{}:
      Kw.with.max(0n, h, m, Nat.add(25n, Nat.add(16n, Nat.add(h, m))), Li.lin([h, m], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==}), Li.lin([m, h], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}}, {==}, {==}))
    case By.Know.nil{}:
      K.le.refl(Nat.add(25n, Nat.add(16n, Nat.add(h, m))))
    case By.Know.imm{}:
      K.le.refl(Nat.add(25n, Nat.add(16n, Nat.add(h, m))))

def most.seven(z: Pc.Size) -> {Nat.is_le(Nat.add(Nat.mul(3n, Tr.Most(z)), 8n), Nat.add(32n, Nat.mul(8n, Tr.R(z)))) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# the list y is open: this takes q bytes, and gives the head u and the tail v
def Open(y: By.Know, +z: Pc.Size, +q: Nat, +u: By.Know, +v: By.Know) -> Data:
  K.P2(K.P2({Nat.is_le(Nat.add(q, Nat.add(Nat.mul(3n, By.Price(u, Tr.R(z))), By.Price(v, Tr.R(z)))), Nat.add(32n, Nat.mul(8n, Tr.R(z)))) == True{} : Bool}, {Nat.is_le(Nat.add(q, Nat.add(Nat.mul(2n, By.Price(u, Tr.R(z))), Nat.mul(2n, By.Price(v, Tr.R(z))))), Nat.add(32n, Nat.mul(8n, Tr.R(z)))) == True{} : Bool}),
    K.P2({Nat.is_le(Nat.add(q, Nat.mul(2n, By.Price(u, Tr.R(z)))), Nat.add(Nat.add(14n, Nat.mul(6n, Tr.R(z))), Nat.mul(2n, By.Price(y, Tr.R(z))))) == True{} : Bool}, Pc.Is.list(v, z)))

# LEMMA: the code d behind a list that opens
def opened(y: By.Know, +z: Pc.Size, +d: Cd.Code, +env: Os.Env(), +k: Nat, +t: Nat, +most: Nat, h: Pc.Is.list(y, z), next: @+q: Nat -> @+u: By.Know -> @+v: By.Know -> Open(y, z, q, u, v) -> {Nat.is_le(Nat.add(Nat.add(t, q), Pc.Cost(d, z, By.Env.with(env, [u, v]), k, False{})), most) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(t, By.Open.cost(y, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most) == True{} : Bool}:
  match y:
    case By.Know.at{+w}:
      +hw = h
      Li.lin([t, Tr.R(z), w, Pc.Cost(d, z, By.Env.with(env, [By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z))]), k, False{}), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}, {==}, (next(Nat.add(Nat.add(12n, Nat.mul(4n, Tr.R(z))), Nat.mul(2n, w)), By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z)),
        ((Li.lin([w, Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, (hw, {==})), Li.lin([w, Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, (hw, {==}))),
         (Li.lin([Tr.R(z), w], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}), Tr.loc.seven(z)))), {==}))
    case By.Know.list{+u, +v}:
      (+hu, +hv) = h
      Li.lin([t, Pc.Cost(d, z, By.Env.with(env, [u, v]), k, False{}), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (next(0n, u, v,
        ((Li.lin([By.Price(u, Tr.R(z)), Tr.Most(z), By.Price(v, Tr.R(z)), Tr.R(z)], [Li.Hy{3n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}, {==}, (hu, (Tr.list.seven(v, z, hv), (most.seven(z), {==})))),
          Li.lin([By.Price(u, Tr.R(z)), Tr.Most(z), By.Price(v, Tr.R(z)), Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.k{8n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}, {==}, (hu, (Tr.list.seven(v, z, hv), (most.seven(z), (Tr.eight.most(z), {==})))))),
         (Li.lin([By.Price(u, Tr.R(z)), Tr.Most(z), Tr.R(z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.k{8n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{2n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (hu, (most.seven(z), (Tr.eight.most(z), {==})))), hv))), {==}))
    case By.Know.lab{}:
      K.ff({Nat.is_le(Nat.add(t, By.Open.cost(By.Know.lab{}, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most) == True{} : Bool}, h)
    case By.Know.nil{}:
      Li.lin([t, Tr.R(z), Pc.Cost(d, z, By.Env.with(env, [By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z))]), k, False{}), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.k{8n}}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{2n}}}}}, Li.Ex.v{3n}, {==}, (next(Nat.add(Nat.add(12n, Nat.mul(4n, Tr.R(z))), Nat.mul(2n, 8n)), By.Know.loc(Tr.R(z)), By.Know.loc(Tr.R(z)),
        ((Li.lin([Tr.R(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{8n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{0n}}}, {==}, {==}), Li.lin([Tr.R(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{8n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{0n}}}, {==}, {==})),
         (Li.lin([Tr.R(z)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{8n}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.k{8n}}}, {==}, {==}), Tr.loc.seven(z)))), {==}))
    case By.Know.imm{}:
      K.ff({Nat.is_le(Nat.add(t, By.Open.cost(By.Know.imm{}, Tr.R(z), Pc.Size.o(z), False{}, u => v => l => Pc.Cost(d, z, By.Env.with(env, [u, v]), k, l))), most) == True{} : Bool}, h)

# Both parts
# ----------

# FACT: a match with st bytes before its parts, which cost x and y. room: the numbers fit
def both(+z: Pc.Size, +me: Pc.Me(), +dh: Pends(), +dm: Pends(), +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +sh: Pc.Mask(), +sm: Pc.Mask(), +v: Nat, +w: Nat, +x: Nat, +y: Nat, +pay: Nat, +st: Nat, +pot: Nat, +h: Arm(z, me, dh, oh, i, sh, sm, v, x), +g: Arm(z, me, dm, od, j, sm, sh, w, y),
  +room: {Nat.is_le(Nat.add(pay, Nat.add(Nat.add(st, Ends(sh, sm, z)), Nat.add(Pc.Pot(dh, me, oh, sh, z), Pc.Pot(dm, me, od, sm, z)))), Nat.add(896n, Nat.add(pot, Nat.add(Nat.add(Pc.Path.pay(oh, i, z), Pc.Fields.pay(dh, z)), Nat.add(Pc.Path.pay(od, j, z), Pc.Fields.pay(dm, z)))))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.add(320n, Nat.add(pay, Pc.Charge(Nv.Mask.or(sh, sm)))), st), Nat.add(x, y)), Nat.add(Nat.add(576n, Nat.add(v, w)), pot)) == True{} : Bool}:
  Li.lin([Pc.Path.pay(oh, i, z), Pc.Fields.pay(dh, z), x, Pc.Charge(sh), Pc.Cut(z, sh, sm), v, Pc.Pot(dh, me, oh, sh, z), Pc.Path.pay(od, j, z), Pc.Fields.pay(dm, z), y, Pc.Charge(sm), Pc.Cut(z, sm, sh), w, Pc.Pot(dm, me, od, sm, z), Pc.Charge(Nv.Mask.or(sh, sm)), Ends(sh, sm, z), pay, st, pot], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{13n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{11n}}, Li.Ex.v{14n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{10n}}, Li.Ex.v{15n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{16n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{17n}, Li.Ex.v{15n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{13n}}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.v{18n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{16n}, Li.Ex.v{14n}}}, Li.Ex.v{17n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{12n}}}, Li.Ex.v{18n}}, {==}, (h, (g, (cuts(sh, sm, z), (room, {==})))))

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

def two.least(path: Bool, s: Pc.Mask(), z: Pc.Size, +t: Bool, +rest: Pends(), +me: Pc.Me()) -> {Nat.is_le(Two(path, z), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z)) == True{} : Bool}:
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

def big.most(ds: Pends(), me: Pc.Me(), path: Bool, s: Pc.Mask(), z: Pc.Size, h: Pc.Ok(Pc.Args.ok(ds)), g: Pc.Ok(Ws.Path.ok(path, me))) -> {Nat.is_le(Pc.Pot(ds, me, path, s, z), Big(path, z)) == True{} : Bool}:
  match ds me path s z:
    case Nil{} None{} True{} Nil{} Pc.Size.small{}:
      K.ff({Nat.is_le(Pc.Pot(Nil{}, None{}, True{}, Nil{}, Pc.Size.small{}), Big(True{}, Pc.Size.small{})) == True{} : Bool}, g)
    case Nil{} None{} True{} Nil{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Pc.Pot(Nil{}, None{}, True{}, Nil{}, Pc.Size.mid{}), Big(True{}, Pc.Size.mid{})) == True{} : Bool}, g)
    case Nil{} None{} True{} Nil{} Pc.Size.large{}:
      K.ff({Nat.is_le(Pc.Pot(Nil{}, None{}, True{}, Nil{}, Pc.Size.large{}), Big(True{}, Pc.Size.large{})) == True{} : Bool}, g)
    case Nil{} None{} True{} Con{+a0, +b0} Pc.Size.small{}:
      K.ff({Nat.is_le(Pc.Pot(Nil{}, None{}, True{}, Con{a0, b0}, Pc.Size.small{}), Big(True{}, Pc.Size.small{})) == True{} : Bool}, g)
    case Nil{} None{} True{} Con{+a0, +b0} Pc.Size.mid{}:
      K.ff({Nat.is_le(Pc.Pot(Nil{}, None{}, True{}, Con{a0, b0}, Pc.Size.mid{}), Big(True{}, Pc.Size.mid{})) == True{} : Bool}, g)
    case Nil{} None{} True{} Con{+a0, +b0} Pc.Size.large{}:
      K.ff({Nat.is_le(Pc.Pot(Nil{}, None{}, True{}, Con{a0, b0}, Pc.Size.large{}), Big(True{}, Pc.Size.large{})) == True{} : Bool}, g)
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
      K.ff({Nat.is_le(Pc.Pot(Con{Nv.Pend.two{x0}, y0}, m0, path0, s0, z0), Big(path0, z0)) == True{} : Bool}, h)
    case Con{Nv.Pend.field{+x0}, +y0} +m0 +path0 +s0 +z0:
      K.ff({Nat.is_le(Pc.Pot(Con{Nv.Pend.field{x0}, y0}, m0, path0, s0, z0), Big(path0, z0)) == True{} : Bool}, h)
    case Con{Nv.Pend.fields{+n0, +x0}, +y0} +m0 +path0 +s0 +z0:
      K.ff({Nat.is_le(Pc.Pot(Con{Nv.Pend.fields{n0, x0}, y0}, m0, path0, s0, z0), Big(path0, z0)) == True{} : Bool}, h)

# the label stands alone
def way.one(path: Bool, oh: Bool, od: Bool, z: Pc.Size, +i: Nat, +j: Nat, +m: Nat, h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m))) ->
  {Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(z))), Nat.mul(2n, First(z))), Nat.add(Big(oh, z), Arg(od, z)))), Nat.add(896n, Nat.add(Arg(path, z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), 0n), Nat.add(Pc.Path.pay(od, j, z), 0n))))) == True{} : Bool}:
  match path oh od z:
    case True{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(True{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case True{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(True{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case True{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(True{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
    case True{} True{} False{} Pc.Size.small{}:
      Li.lin([m, i], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{1062n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{494n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.mid{}:
      Li.lin([m, i], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1151n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{528n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.large{}:
      Li.lin([m, i], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{1300n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{419n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.small{}:
      Li.lin([m, j], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{1118n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{494n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.mid{}:
      Li.lin([m, j], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1194n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{528n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.large{}:
      Li.lin([m, j], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{1307n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{419n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.small{}:
      Li.lin([m], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{870n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{494n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.mid{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{927n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{528n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.large{}:
      Li.lin([m], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{1295n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{419n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case False{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} False{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(True{}, Pc.Size.small{}), Arg(False{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} False{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(True{}, Pc.Size.mid{}), Arg(False{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} False{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(True{}, Pc.Size.large{}), Arg(False{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
    case False{} False{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Big(False{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case False{} False{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Big(False{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case False{} False{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Big(False{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Arg(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
    case False{} False{} False{} Pc.Size.small{}:
      {==}
    case False{} False{} False{} Pc.Size.mid{}:
      {==}
    case False{} False{} False{} Pc.Size.large{}:
      {==}

# the label is the head of a pair
def way.two(path: Bool, oh: Bool, od: Bool, z: Pc.Size, +i: Nat, +j: Nat, +m: Nat, h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m))) ->
  {Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(z))), Nat.mul(2n, First(z))), Nat.add(Arg(oh, z), Arg(od, z)))), Nat.add(896n, Nat.add(Two(path, z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), 0n), Nat.add(Pc.Path.pay(od, j, z), 0n))))) == True{} : Bool}:
  match path oh od z:
    case True{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(True{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case True{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(True{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case True{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(True{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
    case True{} True{} False{} Pc.Size.small{}:
      Li.lin([m, i], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{1050n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{432n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.mid{}:
      Li.lin([m, i], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1145n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{541n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.large{}:
      Li.lin([m, i], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{1318n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{578n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.small{}:
      Li.lin([m, j], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{1050n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{432n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.mid{}:
      Li.lin([m, j], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{1145n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{541n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.large{}:
      Li.lin([m, j], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{1318n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{578n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.small{}:
      Li.lin([m], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{802n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{432n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.mid{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{878n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{541n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.large{}:
      Li.lin([m], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{1306n}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{578n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case False{} True{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(True{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(True{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(True{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} False{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(True{}, Pc.Size.small{}), Arg(False{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} False{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(True{}, Pc.Size.mid{}), Arg(False{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case False{} True{} False{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(True{}, Pc.Size.large{}), Arg(False{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(True{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(False{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
    case False{} False{} True{} Pc.Size.small{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.small{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.small{}))), Nat.mul(2n, First(Pc.Size.small{}))), Nat.add(Arg(False{}, Pc.Size.small{}), Arg(True{}, Pc.Size.small{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.small{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.small{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.small{}), 0n))))) == True{} : Bool}, h)
    case False{} False{} True{} Pc.Size.mid{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.mid{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.mid{}))), Nat.mul(2n, First(Pc.Size.mid{}))), Nat.add(Arg(False{}, Pc.Size.mid{}), Arg(True{}, Pc.Size.mid{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.mid{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.mid{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.mid{}), 0n))))) == True{} : Bool}, h)
    case False{} False{} True{} Pc.Size.large{}:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, Pc.Size.large{}), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(Pc.Size.large{}))), Nat.mul(2n, First(Pc.Size.large{}))), Nat.add(Arg(False{}, Pc.Size.large{}), Arg(True{}, Pc.Size.large{})))), Nat.add(896n, Nat.add(Two(False{}, Pc.Size.large{}), Nat.add(Nat.add(Pc.Path.pay(False{}, i, Pc.Size.large{}), 0n), Nat.add(Pc.Path.pay(True{}, j, Pc.Size.large{}), 0n))))) == True{} : Bool}, h)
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

def open.one(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> {Nat.is_le(Nat.add(q, Nat.add(Nat.mul(3n, By.Price(u, Tr.R(z))), By.Price(v, Tr.R(z)))), Nat.add(32n, Nat.mul(8n, Tr.R(z)))) == True{} : Bool}:
  (a, _) = h
  (b, _) = a
  b

def open.two(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> {Nat.is_le(Nat.add(q, Nat.add(Nat.mul(2n, By.Price(u, Tr.R(z))), Nat.mul(2n, By.Price(v, Tr.R(z))))), Nat.add(32n, Nat.mul(8n, Tr.R(z)))) == True{} : Bool}:
  (a, _) = h
  (_, b) = a
  b

def open.head(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> {Nat.is_le(Nat.add(q, Nat.mul(2n, By.Price(u, Tr.R(z)))), Nat.add(Nat.add(14n, Nat.mul(6n, Tr.R(z))), Nat.mul(2n, By.Price(y, Tr.R(z))))) == True{} : Bool}:
  (_, a) = h
  (b, _) = a
  b

def open.tail(-y: By.Know, -z: Pc.Size, -q: Nat, -u: By.Know, -v: By.Know, h: Open(y, z, q, u, v)) -> Pc.Is.list(v, z):
  (_, a) = h
  (_, b) = a
  b

# FACT: the label stands alone
def one.sum(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +ie: Pc.Is.env(Nv.Mask.or(sh, sm), e, z), +ip: Pc.Is.list(p, z), +hah: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(oh)) == True{} : Bool}, +had: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(od)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool},
  +room: {Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(98n, Nat.mul(14n, Tr.R(z))), Ends(sh, sm, z)), Nat.add(Pc.Pot(rest, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, od, sm, z)))), Nat.add(896n, Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), Pc.Fields.pay(rest, z)), Nat.add(Pc.Path.pay(od, j, z), 0n))))) == True{} : Bool},
  hit: Pc.Claim(rest, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, od, j, sm, cm, w, z)) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Pc.Cost(Nv.Mat.code(me, Nv.Mode.one{}, k0, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), z, [e, p, a], k, False{})), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))) == True{} : Bool}:
  +hi = {Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, 7n, rest, Cd.Atom.loc{6n}, ch) : Cd.Code}
  +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 7n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{1n}, cm) : Cd.Code}
  +d3 = {Cd.Code.mat{Cd.Atom.loc{5n}, k0, hi, mi} : Cd.Code}
  +d2 = {Cd.Code.open{Cd.Atom.loc{4n}, d3} : Cd.Code}
  +d1 = {Nv.Code.expect(False{}, Cd.Atom.loc{3n}, d2) : Cd.Code}
  opened(p, z, d1, [e, p, a], k, Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), ip, +q => +x => +y => +o1 =>
    Li.lin([Pc.Cost(d1, z, [e, p, a, x, y], k, False{}), By.Price(x, Tr.R(z)), Pc.Cost(d2, z, [e, p, a, x, y], k, False{}), Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), q, Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{0n}}, Li.Ex.v{5n}, {==}, (test.le(x, Tr.R(z), Pc.Size.o(z), 2n, Pc.Cost(d2, z, [e, p, a, x, y], k, False{})), (opened(y, z, d3, [e, p, a, x, y], k, Nat.add(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), q), Nat.add(27n, Nat.mul(2n, By.Price(x, Tr.R(z))))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), open.tail(p, z, q, x, y, o1), +q2 => +u => +v0 => +o2 =>
          Li.lin([Pc.Cost(d3, z, [e, p, a, x, y, u, v0], k, False{}), By.Price(u, Tr.R(z)), Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{}), Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Tr.R(z), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z)), q2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{98n}, Li.Ex.mul{14n, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{8n}}, Li.Ex.mul{2n, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{6n, Li.Ex.v{5n}}}, Li.Ex.mul{2n, Li.Ex.v{9n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.mul{2n, Li.Ex.v{8n}}}}, Li.Ex.v{10n}}, Li.Ex.v{0n}}, Li.Ex.v{6n}, {==}, (test.le(u, Tr.R(z), Pc.Size.o(z), Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{})), (both(z, me, rest, Con{Nv.Pend.arg{t}, rest}, oh, i, od, j, sh, sm, v, w, Pc.Cost(hi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, u, v0], k, False{}), Pc.Path.pay(path, m, z), Nat.add(98n, Nat.mul(14n, Tr.R(z))), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z),
                arm(z, me, rest, oh, i, sh, sm, ch, v, [e, p, a, x, y, u, v0], 7n, Cd.Atom.loc{6n}, k, {==}, olds(rest, me, Cd.Atom.loc{6n}, 7n, {==}), ie, open.tail(y, z, q2, u, v0, o2), hah, hk, hit),
                arm(z, me, Con{Nv.Pend.arg{t}, rest}, od, j, sm, sh, cm, w, [e, p, a, x, y, u, v0], 7n, Cd.Atom.loc{1n}, k, {==}, olds(Con{Nv.Pend.arg{t}, rest}, me, Cd.Atom.loc{1n}, 7n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e, z); ie), ip, had, hk, miss), room), (open.two(p, z, q, x, y, o1), (open.head(y, z, q2, u, v0, o2), {==})))))), {==}))))

# FACT: the label is the head of a pair, which the default gets again
def two.sum(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +ie: Pc.Is.env(Nv.Mask.or(sh, sm), e, z), +ip: Pc.Is.list(p, z), +hah: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(oh)) == True{} : Bool}, +had: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(od)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool},
  +room: {Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(166n, Nat.mul(28n, Tr.R(z))), Ends(sh, sm, z)), Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, sm, z)))), Nat.add(896n, Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), 0n), Nat.add(Pc.Path.pay(od, j, z), 0n))))) == True{} : Bool},
  hit: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, z)) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Pc.Cost(Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), z, [e, p, a], k, False{})), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))) == True{} : Bool}:
  +hi = {Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, ch) : Cd.Code}
  +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 11n, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, Cd.Atom.loc{10n}, cm) : Cd.Code}
  +m1 = {Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{9n}, mi}} : Cd.Code}
  +d1 = {Cd.Code.split{False{}, Cd.Atom.loc{3n}, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, Cd.Code.mat{Cd.Atom.loc{5n}, k0, hi, m1}}}} : Cd.Code}
  opened(p, z, d1, [e, p, a], k, Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), ip, +q => +x => +y => +o1 =>
    Li.lin([Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Tr.R(z), Pc.Cost(hi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}}], k, False{}), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{166n}, Li.Ex.mul{Nu.n28(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{6n}}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}}}}}}}}}}}}}}}}}}}}}}, Li.Ex.v{4n}, {==}, (both(z, me, Con{Nv.Pend.arg{t}, rest}, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, oh, i, od, j, sh, sm, v, w, Pc.Cost(hi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}], k, False{}), Pc.Cost(mi, z, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}}], k, False{}), Pc.Path.pay(path, m, z), Nat.add(166n, Nat.mul(28n, Tr.R(z))), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z),
          arm(z, me, Con{Nv.Pend.arg{t}, rest}, oh, i, sh, sm, ch, v, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}], 9n, Cd.Atom.loc{8n}, k, {==}, olds(Con{Nv.Pend.arg{t}, rest}, me, Cd.Atom.loc{8n}, 9n, {==}), ie, (Tr.eight.most(z), (Tr.load.most(z), open.tail(p, z, q, x, y, o1))), hah, hk, hit),
          arm(z, me, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, od, j, sm, sh, cm, w, [e, p, a, x, y, By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.list{By.Know.load(Tr.R(z)), y}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), By.Know.list{By.Know.lab{}, By.Know.list{By.Know.load(Tr.R(z)), y}}}}], 11n, Cd.Atom.loc{10n}, k, {==}, olds(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, Cd.Atom.loc{10n}, 11n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e, z); ie), (Tr.eight.most(z), (Tr.load.most(z), (Tr.eight.most(z), (Tr.load.most(z), open.tail(p, z, q, x, y, o1))))), had, hk, miss), room), (open.one(p, z, q, x, y, o1), {==}))))

# The fields of a constructor
# ---------------------------

# what a field takes at most: its let when the label may be a number, and its entry in the list
def Let(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 55n, 61n, 79n)

def Entry(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 22n, 25n, 34n)

def Each(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 77n, 86n, 113n)

def each.is(z: Pc.Size, +n: Nat) -> {Nat.is_le(Nat.add(Nat.mul(Let(z), n), Nat.mul(Entry(z), n)), Nat.mul(Each(z), n)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.mul{Nu.n55(), Li.Ex.v{0n}}, Li.Ex.mul{22n, Li.Ex.v{0n}}}, Li.Ex.mul{77n, Li.Ex.v{0n}}, {==}, {==})
    case Pc.Size.mid{}:
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.mul{Nu.n61(), Li.Ex.v{0n}}, Li.Ex.mul{25n, Li.Ex.v{0n}}}, Li.Ex.mul{86n, Li.Ex.v{0n}}, {==}, {==})
    case Pc.Size.large{}:
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.mul{Nu.n79(), Li.Ex.v{0n}}, Li.Ex.mul{34n, Li.Ex.v{0n}}}, Li.Ex.mul{113n, Li.Ex.v{0n}}, {==}, {==})

def lets.most(n: Nat, z: Pc.Size) -> {Nat.is_le(By.Lets.cost(n, Tr.R(z)), Nat.mul(Let(z), n)) == True{} : Bool}:
  match n z:
    case 0n +z0:
      K.le.of_zero(Nat.mul(Let(z0), 0n))
    case 1n+(+p) Pc.Size.small{}:
      Li.lin([By.Lets.cost(p, 1n), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n55(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n55()}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n55(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (lets.most(p, Pc.Size.small{}), {==}))
    case 1n+(+p) Pc.Size.mid{}:
      Li.lin([By.Lets.cost(p, 2n), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n61(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n61(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (lets.most(p, Pc.Size.mid{}), {==}))
    case 1n+(+p) Pc.Size.large{}:
      Li.lin([By.Lets.cost(p, 5n), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n79(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n79()}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n79(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (lets.most(p, Pc.Size.large{}), {==}))

def fields.most(s: Nt.Special, +n: Nat, +z: Pc.Size) -> {Nat.is_le(By.Fields.cost(s, n, Tr.R(z)), Nat.mul(Let(z), n)) == True{} : Bool}:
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

# the atom of the next field is an entry
def from.first(+i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> Tr.Kept(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(Tr.R(z))]), z):
  +new = {By.Know.load(Tr.R(z)) : By.Know}
  ((Tr.new.old(env, new, Nil{}, i, size), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{i}, Os.with(env, [new])), new, Os.know.here(env, new, Nil{}, i, size)) : {Nat.is_le(By.Price(_, Tr.R(z)), Tr.Most(z)) == True{} : Bool}; Tr.load.most(z))), Tr.kept.with(xs, env, [new], z, kx))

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

def first.built(+i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), +z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> {Nat.is_le(Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(Tr.R(z))]), Tr.R(z)), Nat.add(Nat.add(19n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z)))) == True{} : Bool}:
  +new = {By.Know.load(Tr.R(z)) : By.Know}
  %Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{i}, Os.with(env, [new])), new, Os.know.here(env, new, Nil{}, i, size)) : {Nat.is_le(Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, Tr.R(z))), By.Price(_, Tr.R(z))), Tr.Built(xs, Os.with(env, [new]), Tr.R(z))), Nat.add(Nat.add(19n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z)))) == True{} : Bool}
  %Equal.sym(Nat, Tr.Built(xs, Os.with(env, [new]), Tr.R(z)), Tr.Built(xs, env, Tr.R(z)), Tr.built.with(xs, env, [new], z, kx)) : {Nat.is_le(Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, Tr.R(z))), 5n+Tr.R(z)), _), Nat.add(Nat.add(19n, Nat.mul(3n, Tr.R(z))), Tr.Built(xs, env, Tr.R(z)))) == True{} : Bool}
  Li.lin([Tr.R(z), Tr.Built(xs, env, Tr.R(z))], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==})

def from.built(n: Nat, +i: Nat, +xs: Tr.Atoms(), +env: Os.Env(), z: Pc.Size, +size: {Os.size(env) == i : Nat}, +kx: Tr.Kept(xs, env, z)) -> {Nat.is_le(Tr.Built(Nv.Atoms.from(n, i, xs), Os.with(env, Loads(n, z)), Tr.R(z)), Nat.add(Tr.Built(xs, env, Tr.R(z)), Nat.mul(Entry(z), n))) == True{} : Bool}:
  match n z:
    case 0n Pc.Size.small{}:
      %Tr.with.nil(env) : {Nat.is_le(Tr.Built(xs, _, 1n), Nat.add(Tr.Built(xs, env, 1n), 0n)) == True{} : Bool}
      Li.lin([Tr.Built(xs, env, 1n)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, {==}, {==})
    case 0n Pc.Size.mid{}:
      %Tr.with.nil(env) : {Nat.is_le(Tr.Built(xs, _, 2n), Nat.add(Tr.Built(xs, env, 2n), 0n)) == True{} : Bool}
      Li.lin([Tr.Built(xs, env, 2n)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, {==}, {==})
    case 0n Pc.Size.large{}:
      %Tr.with.nil(env) : {Nat.is_le(Tr.Built(xs, _, 5n), Nat.add(Tr.Built(xs, env, 5n), 0n)) == True{} : Bool}
      Li.lin([Tr.Built(xs, env, 5n)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, {==}, {==})
    case 1n+(+p) Pc.Size.small{}:
      %Os.with.with(env, [By.Know.load(1n)], By.Loads.know(p, 1n)) : {Nat.is_le(Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, 1n), Nat.add(Tr.Built(xs, env, 1n), Nat.mul(22n, 1n+p))) == True{} : Bool}
      Li.lin([Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), Os.with(Os.with(env, [By.Know.load(1n)]), By.Loads.know(p, 1n)), 1n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(1n)]), 1n), p, Tr.Built(xs, env, 1n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{22n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{22n}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{22n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(1n)]), Pc.Size.small{}, size.one(env, By.Know.load(1n), i, size), from.first(i, xs, env, Pc.Size.small{}, size, kx)), (first.built(i, xs, env, Pc.Size.small{}, size, kx), {==})))
    case 1n+(+p) Pc.Size.mid{}:
      %Os.with.with(env, [By.Know.load(2n)], By.Loads.know(p, 2n)) : {Nat.is_le(Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, 2n), Nat.add(Tr.Built(xs, env, 2n), Nat.mul(25n, 1n+p))) == True{} : Bool}
      Li.lin([Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), Os.with(Os.with(env, [By.Know.load(2n)]), By.Loads.know(p, 2n)), 2n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(2n)]), 2n), p, Tr.Built(xs, env, 2n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{25n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{25n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(2n)]), Pc.Size.mid{}, size.one(env, By.Know.load(2n), i, size), from.first(i, xs, env, Pc.Size.mid{}, size, kx)), (first.built(i, xs, env, Pc.Size.mid{}, size, kx), {==})))
    case 1n+(+p) Pc.Size.large{}:
      %Os.with.with(env, [By.Know.load(5n)], By.Loads.know(p, 5n)) : {Nat.is_le(Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), _, 5n), Nat.add(Tr.Built(xs, env, 5n), Nat.mul(34n, 1n+p))) == True{} : Bool}
      Li.lin([Tr.Built(Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), Os.with(Os.with(env, [By.Know.load(5n)]), By.Loads.know(p, 5n)), 5n), Tr.Built(Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(5n)]), 5n), p, Tr.Built(xs, env, 5n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{34n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{34n}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{34n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (from.built(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, Os.with(env, [By.Know.load(5n)]), Pc.Size.large{}, size.one(env, By.Know.load(5n), i, size), from.first(i, xs, env, Pc.Size.large{}, size, kx)), (first.built(i, xs, env, Pc.Size.large{}, size, kx), {==})))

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

# the potential of a term behind fields
def Fld(path: Bool, z: Pc.Size) -> Nat:
  match path:
    case False{}:
      Pc.Size.pick(z, 320n, 320n, 316n)
    case True{}:
      Pc.Size.pick(z, 422n, 422n, 320n)

def fld.most(path: Bool, +n: Nat, +t: Bool, +rest: Pends(), +me: Pc.Me(), +s: Pc.Mask(), +z: Pc.Size) -> {Nat.is_le(Pc.Pot(Con{Nv.Pend.fields{n, t}, rest}, me, path, s, z), Fld(path, z)) == True{} : Bool}:
  match path:
    case False{}:
      K.le.refl(Fld(False{}, z))
    case True{}:
      K.le.refl(Fld(True{}, z))

# the variables of the case: they make both cuts dear, or the default cheap
def Gap(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 138n, 134n, 186n)

def gap(sh: Pc.Mask(), sm: Pc.Mask(), path: Bool, z: Pc.Size, +t: Bool, +rest: Pends(), +me: Pc.Me()) -> {Nat.is_le(Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, sm, z), Ends(sh, sm, z)), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), Gap(z))) == True{} : Bool}:
  match sh sm path z:
    case Nil{} Nil{} True{} Pc.Size.small{}:
      {==}
    case Nil{} Nil{} True{} Pc.Size.mid{}:
      {==}
    case Nil{} Nil{} True{} Pc.Size.large{}:
      {==}
    case Nil{} Nil{} False{} Pc.Size.small{}:
      {==}
    case Nil{} Nil{} False{} Pc.Size.mid{}:
      {==}
    case Nil{} Nil{} False{} Pc.Size.large{}:
      {==}
    case Nil{} Con{_, _} True{} Pc.Size.small{}:
      {==}
    case Nil{} Con{_, _} True{} Pc.Size.mid{}:
      {==}
    case Nil{} Con{_, _} True{} Pc.Size.large{}:
      {==}
    case Nil{} Con{_, _} False{} Pc.Size.small{}:
      {==}
    case Nil{} Con{_, _} False{} Pc.Size.mid{}:
      {==}
    case Nil{} Con{_, _} False{} Pc.Size.large{}:
      {==}
    case Con{_, _} Nil{} True{} Pc.Size.small{}:
      {==}
    case Con{_, _} Nil{} True{} Pc.Size.mid{}:
      {==}
    case Con{_, _} Nil{} True{} Pc.Size.large{}:
      {==}
    case Con{_, _} Nil{} False{} Pc.Size.small{}:
      {==}
    case Con{_, _} Nil{} False{} Pc.Size.mid{}:
      {==}
    case Con{_, _} Nil{} False{} Pc.Size.large{}:
      {==}
    case Con{_, _} Con{_, _} True{} Pc.Size.small{}:
      {==}
    case Con{_, _} Con{_, _} True{} Pc.Size.mid{}:
      {==}
    case Con{_, _} Con{_, _} True{} Pc.Size.large{}:
      {==}
    case Con{_, _} Con{_, _} False{} Pc.Size.small{}:
      {==}
    case Con{_, _} Con{_, _} False{} Pc.Size.mid{}:
      {==}
    case Con{_, _} Con{_, _} False{} Pc.Size.large{}:
      {==}

# a match on the path may cost more than its default beside it
def Gain(path: Bool, od: Bool, z: Pc.Size) -> Nat:
  match path od:
    case True{} False{}:
      Pc.Size.pick(z, 158n, 187n, 4n)
    case _ _:
      0n

def gain(path: Bool, od: Bool, s: Pc.Mask(), z: Pc.Size, +t: Bool, +rest: Pends(), +me: Pc.Me(), h: Pc.Ok(Bool.or(path, Bool.not(od)))) -> {Nat.is_le(Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, od, s, z), Gain(path, od, z)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z)) == True{} : Bool}:
  match path od s z:
    case False{} False{} +s0 +z0:
      Li.lin([Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, {==})
    case True{} True{} +s0 +z0:
      Li.lin([Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, True{}, s0, z0)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, {==})
    case False{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, True{}, s0, z0), 0n), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0)) == True{} : Bool}, h)
    case True{} False{} Nil{} Pc.Size.small{}:
      {==}
    case True{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} False{} Nil{} Pc.Size.large{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.large{}:
      {==}

# FACT: the numbers when the label is that of a constructor with n fields
def way.case(path: Bool, oh: Bool, od: Bool, z: Pc.Size, +n: Nat, +i: Nat, +j: Nat, +m: Nat, h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m)), few: {Nat.is_le(n, 15n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z))), Nat.mul(Each(z), n)), Nat.add(Fld(oh, z), Gap(z)))), Nat.add(896n, Nat.add(Gain(path, od, z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), Pc.Fields.all(n, z)), Nat.add(Pc.Path.pay(od, j, z), 0n))))) == True{} : Bool}:
  match path oh od z:
    case True{} True{} True{} +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, m, z0), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z0))), Nat.mul(Each(z0), n)), Nat.add(Fld(True{}, z0), Gap(z0)))), Nat.add(896n, Nat.add(Gain(True{}, True{}, z0), Nat.add(Nat.add(Pc.Path.pay(True{}, i, z0), Pc.Fields.all(n, z0)), Nat.add(Pc.Path.pay(True{}, j, z0), 0n))))) == True{} : Bool}, h)
    case True{} True{} False{} Pc.Size.small{}:
      Li.lin([m, i, n], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{146n}, Li.Ex.mul{77n, Li.Ex.v{2n}}}, Li.Ex.k{560n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{158n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{1n}}, Li.Ex.mul{80n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} True{} False{} Pc.Size.mid{}:
      Li.lin([m, i, n], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Hy{6n, Li.Ex.v{2n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{164n}, Li.Ex.mul{86n, Li.Ex.v{2n}}}, Li.Ex.k{556n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.mul{80n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, (few, {==})))
    case True{} True{} False{} Pc.Size.large{}:
      Li.lin([m, i, n], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{218n}, Li.Ex.mul{113n, Li.Ex.v{2n}}}, Li.Ex.k{506n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.mul{112n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, (few, {==})))
    case True{} False{} True{} Pc.Size.small{}:
      Li.lin([m, j, n], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{146n}, Li.Ex.mul{77n, Li.Ex.v{2n}}}, Li.Ex.k{458n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{80n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} True{} Pc.Size.mid{}:
      Li.lin([m, j, n], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{6n, Li.Ex.v{2n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{164n}, Li.Ex.mul{86n, Li.Ex.v{2n}}}, Li.Ex.k{454n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{80n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, (few, {==})))
    case True{} False{} True{} Pc.Size.large{}:
      Li.lin([m, j, n], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{218n}, Li.Ex.mul{113n, Li.Ex.v{2n}}}, Li.Ex.k{502n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{112n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}}}, {==}, (h, (few, {==})))
    case True{} False{} False{} Pc.Size.small{}:
      Li.lin([m, n], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{146n}, Li.Ex.mul{77n, Li.Ex.v{1n}}}, Li.Ex.k{458n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{158n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{80n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, {==}))
    case True{} False{} False{} Pc.Size.mid{}:
      Li.lin([m, n], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Hy{6n, Li.Ex.v{1n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{164n}, Li.Ex.mul{86n, Li.Ex.v{1n}}}, Li.Ex.k{454n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{80n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, (few, {==})))
    case True{} False{} False{} Pc.Size.large{}:
      Li.lin([m, n], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{218n}, Li.Ex.mul{113n, Li.Ex.v{1n}}}, Li.Ex.k{502n}}}, Li.Ex.add{Li.Ex.k{896n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{112n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (h, (few, {==})))
    case False{} True{} True{} +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, z0), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z0))), Nat.mul(Each(z0), n)), Nat.add(Fld(True{}, z0), Gap(z0)))), Nat.add(896n, Nat.add(Gain(False{}, True{}, z0), Nat.add(Nat.add(Pc.Path.pay(True{}, i, z0), Pc.Fields.all(n, z0)), Nat.add(Pc.Path.pay(True{}, j, z0), 0n))))) == True{} : Bool}, h)
    case False{} True{} False{} +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, z0), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z0))), Nat.mul(Each(z0), n)), Nat.add(Fld(True{}, z0), Gap(z0)))), Nat.add(896n, Nat.add(Gain(False{}, False{}, z0), Nat.add(Nat.add(Pc.Path.pay(True{}, i, z0), Pc.Fields.all(n, z0)), Nat.add(Pc.Path.pay(False{}, j, z0), 0n))))) == True{} : Bool}, h)
    case False{} False{} True{} +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, z0), Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z0))), Nat.mul(Each(z0), n)), Nat.add(Fld(False{}, z0), Gap(z0)))), Nat.add(896n, Nat.add(Gain(False{}, True{}, z0), Nat.add(Nat.add(Pc.Path.pay(False{}, i, z0), Pc.Fields.all(n, z0)), Nat.add(Pc.Path.pay(True{}, j, z0), 0n))))) == True{} : Bool}, h)
    case False{} False{} False{} Pc.Size.small{}:
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{146n}, Li.Ex.mul{77n, Li.Ex.v{0n}}}, Li.Ex.k{Nu.n458()}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n80(), Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, {==})
    case False{} False{} False{} Pc.Size.mid{}:
      Li.lin([n], [Li.Hy{6n, Li.Ex.v{0n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{164n}, Li.Ex.mul{86n, Li.Ex.v{0n}}}, Li.Ex.k{454n}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n80(), Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (few, {==}))
    case False{} False{} False{} Pc.Size.large{}:
      Li.lin([n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{218n}, Li.Ex.mul{113n, Li.Ex.v{0n}}}, Li.Ex.k{502n}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n112(), Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}}}}, {==}, (few, {==}))

# The case of a constructor
# -------------------------

def arm.from(l: Bool, +z: Pc.Size, +me: Pc.Me(), +ds: Pends(), +path: Bool, +j: Nat, +s: Pc.Mask(), +o: Pc.Mask(), +c: Cd.Code, +w: Nat, +env: Os.Env(), +n: Nat, +b: Cd.Atom, +k: Nat, i: Pc.Ok(Bool.or(Bool.not(l), False{})), +size: {Os.size(env) == n : Nat}, old: Pc.Ok(Ws.Olds(ds, me, b, n)), +list: Pc.Is.env(Nv.Mask.or(s, o), By.Atom.know(Cd.Atom.loc{0n}, env), z),
  +ip: Pc.Is.list(By.Atom.know(b, env), z), +ha: {Nat.is_le(By.Atom.price(Cd.Atom.loc{2n}, env, Tr.R(z)), Pc.A.most(path)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, own: Pc.Claim(ds, me, path, j, s, c, w, z)) -> Arm(z, me, ds, path, j, s, o, w, Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, l)):
  match l:
    case True{}:
      K.ff(Arm(z, me, ds, path, j, s, o, w, Pc.Cost(Nv.Code.trim(me, s, o, Cd.Atom.loc{0n}, n, ds, b, c), z, env, k, True{})), i)
    case False{}:
      arm(z, me, ds, path, j, s, o, c, w, env, n, b, k, size, old, list, ip, ha, hk, own)

# the first three values are still there, and so is b
def list.three(+b: Cd.Atom, +e: By.Know, +p: By.Know, +a: By.Know, +rest: Os.Env(), +env: Os.Env(), +more: Os.Env(), +n: Nat, +z: Pc.Size, +size: {Os.size(env) == n : Nat}, +es: {env == Os.with(Con{e, Con{p, Con{a, rest}}}, more) : Os.Env()}, +ib: Pc.Is.list(By.Atom.know(b, env), z)) -> Pc.Ok(Bool.and(Ws.Atom.is_old(b, n), Nat.is_lt(2n, n))):
  %size : Pc.Ok(Bool.and(Ws.Atom.is_old(b, _), Nat.is_lt(2n, _)))
  K.and.i(Ws.Atom.is_old(b, Os.size(env)), Nat.is_lt(2n, Os.size(env)), list.old(b, env, z, ib), (%Equal.sym(Os.Env(), env, Os.with(Con{e, Con{p, Con{a, rest}}}, more), es) : {Nat.is_lt(2n, Os.size(_)) == True{} : Bool}; {==}))

def loads.size(n: Nat, +z: Pc.Size) -> {Os.size(Loads(n, z)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, u => 1n+u, Os.size(Loads(p, z)), p, loads.size(p, z))

def case.end(+q: Nat, +z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +n: Nat, +oh: Bool, +i: Nat, +sh: Pc.Mask(), +sm: Pc.Mask(), +ch: Cd.Code, +v: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +x: By.Know, +y: By.Know, +k: Nat, +most: Nat, +ops: Tr.Steps(), +b: Cd.Atom, +n2: Nat, +x2: Nat, +env2: Os.Env(), +l2: Bool, +more: Os.Env(), +done: Tr.Done(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, b, n2, x2, env2, l2, more, Nat.mul(Entry(z), n)),
  +ie: Pc.Is.env(Nv.Mask.or(sh, sm), e, z), +ha: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(oh)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, hit: Pc.Claim(Con{Nv.Pend.fields{n, t}, rest}, me, oh, i, sh, ch, v, z), next: @+st: Nat -> @+c: Nat -> {Nat.is_le(st, Nat.mul(Entry(z), n)) == True{} : Bool} -> Arm(z, me, Con{Nv.Pend.fields{n, t}, rest}, oh, i, sh, sm, v, c) -> {Nat.is_le(Nat.add(q, Nat.add(st, c)), most) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Mat.case.code(me, Nv.Ops{ops, b, n2}, sh, sm, Con{Nv.Pend.fields{n, t}, rest}, ch), z, Os.with([e, p, a, x, y], Loads(n, z)), k, False{})), most) == True{} : Bool}:
  +top = Nat.mul(Entry(z), n)
  +at = Tr.done.at(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, b, n2, x2, env2, l2, more, top, done)
  +ib = Tr.done.list(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, b, n2, x2, env2, l2, more, top, done)
  +es = Tr.at.env(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, n2, x2, env2, l2, more, at)
  +sz = Tr.at.size(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, n2, x2, env2, l2, more, at)
  +d = {Nv.Code.trim(me, sh, sm, Cd.Atom.loc{0n}, n2, Con{Nv.Pend.fields{n, t}, rest}, b, ch) : Cd.Code}
  %Equal.sym(Nat, Pc.Cost(Nv.Ops.code(ops, d), z, Os.with([e, p, a, x, y], Loads(n, z)), k, False{}), Nat.add(x2, Pc.Cost(d, z, env2, k, l2)), Tr.at.cost(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, n2, x2, env2, l2, more, at, d, k)) : {Nat.is_le(Nat.add(q, _), most) == True{} : Bool}
  next(x2, Pc.Cost(d, z, env2, k, l2), Li.lin([x2, Tr.Late(l2, z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (Tr.done.top(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, b, n2, x2, env2, l2, more, top, done), {==})),
    arm.from(l2, z, me, Con{Nv.Pend.fields{n, t}, rest}, oh, i, sh, sm, ch, v, env2, n2, b, k, Tr.at.late(z, Os.with([e, p, a, x, y], Loads(n, z)), False{}, ops, n2, x2, env2, l2, more, at), sz,
      olds(Con{Nv.Pend.fields{n, t}, rest}, me, b, n2, list.three(b, e, p, a, Con{x, Con{y, Loads(n, z)}}, env2, more, n2, z, sz, es, ib)),
      (%Equal.sym(Os.Env(), env2, Os.with(Os.with([e, p, a, x, y], Loads(n, z)), more), es) : Pc.Is.env(Nv.Mask.or(sh, sm), By.Atom.know(Cd.Atom.loc{0n}, _), z); ie), ib,
      (%Equal.sym(Os.Env(), env2, Os.with(Os.with([e, p, a, x, y], Loads(n, z)), more), es) : {Nat.is_le(By.Atom.price(Cd.Atom.loc{2n}, _, Tr.R(z)), Pc.A.most(oh)) == True{} : Bool}; ha), hk, hit))

# FACT: the fields become a list, and then the case runs. q: what costs besides
def case.hit(+q: Nat, +z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +n: Nat, +oh: Bool, +i: Nat, +sh: Pc.Mask(), +sm: Pc.Mask(), +ch: Cd.Code, +v: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +x: By.Know, +y: By.Know, +k: Nat, +most: Nat, +ie: Pc.Is.env(Nv.Mask.or(sh, sm), e, z), +iy: Pc.Is.list(y, z), +ha: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(oh)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool},
  hit: Pc.Claim(Con{Nv.Pend.fields{n, t}, rest}, me, oh, i, sh, ch, v, z), next: @+st: Nat -> @+c: Nat -> {Nat.is_le(st, Nat.mul(Entry(z), n)) == True{} : Bool} -> Arm(z, me, Con{Nv.Pend.fields{n, t}, rest}, oh, i, sh, sm, v, c) -> {Nat.is_le(Nat.add(q, Nat.add(st, c)), most) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Mat.case.code(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Con{Nv.Pend.fields{n, t}, rest}, ch), z, Os.with([e, p, a, x, y], Loads(n, z)), k, False{})), most) == True{} : Bool}:
  +env0 = Os.with([e, p, a, x, y], Loads(n, z))
  +size = {(%Equal.sym(Nat, Os.size(env0), Nat.add(5n, Os.size(Loads(n, z))), Os.size.with([e, p, a, x, y], Loads(n, z))) : {_ == Nat.add(5n, n) : Nat}; Equal.cong(Nat, Nat, u => Nat.add(5n, u), Os.size(Loads(n, z)), n, loads.size(n, z))) : {Os.size(env0) == Nat.add(5n, n) : Nat}}
  Tr.rebuild(o => {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Mat.case.code(me, o, sh, sm, Con{Nv.Pend.fields{n, t}, rest}, ch), z, env0, k, False{})), most) == True{} : Bool}, Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, z, env0, False{}, Nil{}, Nat.add(5n, n), 0n, env0, False{}, Nil{}, Nat.mul(Entry(z), n),
    Tr.at.first(z, env0, False{}, Nat.add(5n, n), size), from.kept(n, 5n, Nil{}, [e, p, a, x, y], z, {==}, Unit{}), iy,
    Li.lin([Tr.Built(Nv.Atoms.from(n, 5n, Nil{}), env0, Tr.R(z)), Nat.mul(Entry(z), n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (from.built(n, 5n, Nil{}, [e, p, a, x, y], z, {==}, Unit{}), {==})),
    +ops => +b => +n2 => +x2 => +env2 => +l2 => +more => +done => case.end(q, z, me, t, rest, n, oh, i, sh, sm, ch, v, e, p, a, x, y, k, most, ops, b, n2, x2, env2, l2, more, done, ie, ha, hk, hit, next))

# what the name of an array pays comes on top
def name.pays(+v: Nat, +w: Nat, +x: Nat, +p: Nat) -> {Nat.is_le(Nat.add(Nat.add(Nat.add(576n, Nat.add(v, w)), p), x), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(x, w))), p)) == True{} : Bool}:
  Li.lin([v, w, x, p], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, {==})

# FACT: the label is that of a constructor with n fields
def case.sum(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +n: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +ie: Pc.Is.env(Nv.Mask.or(sh, sm), e, z), +ip: Pc.Is.list(p, z), +hah: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(oh)) == True{} : Bool}, +had: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(od)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool},
  +room: {Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Nat.add(Nat.add(Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z))), Nat.mul(Each(z), n)), Ends(sh, sm, z)), Nat.add(Pc.Pot(Con{Nv.Pend.fields{n, t}, rest}, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, od, sm, z)))), Nat.add(896n, Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), Nat.add(Nat.add(Pc.Path.pay(oh, i, z), Pc.Fields.all(n, z)), Nat.add(Pc.Path.pay(od, j, z), 0n))))) == True{} : Bool},
  hit: Pc.Claim(Con{Nv.Pend.fields{n, t}, rest}, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, od, j, sm, cm, w, z)) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Pc.Cost(Nv.Mat.code(me, Nv.Mode.case{n}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), z, [e, p, a], k, False{})), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))) == True{} : Bool}:
  +hi = {Nv.Mat.case.code(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Con{Nv.Pend.fields{n, t}, rest}, ch) : Cd.Code}
  +mi = {Nv.Code.trim(me, sm, sh, Cd.Atom.loc{0n}, 5n, Con{Nv.Pend.two{t}, rest}, Cd.Atom.loc{1n}, cm) : Cd.Code}
  +d1 = {Cd.Code.case{Cd.Atom.loc{3n}, k0, n, hi, mi} : Cd.Code}
  opened(p, z, d1, [e, p, a], k, Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), ip, +q => +x => +y => +o1 =>
    Li.lin([Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), q, Tr.R(z), By.Price(x, Tr.R(z)), Nat.add(By.Fields.cost(Nt.Special.of(k0), n, Tr.R(z)), By.Tree.cost(Sl.Tree.named(k0))), Pc.Cost(mi, z, [e, p, a, x, y], k, False{}), Pc.Cost(hi, z, Os.with([e, p, a, x, y], Loads(n, z)), k, False{}), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.mul{10n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.mul{10n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{5n}}}}}}, Li.Ex.v{7n}, {==}, (case.hit(Nat.add(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), q), Nat.add(Nat.add(96n, Nat.mul(10n, Tr.R(z))), Nat.add(Nat.mul(3n, By.Price(x, Tr.R(z))), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(k0), n, Tr.R(z)), By.Tree.cost(Sl.Tree.named(k0))), Pc.Cost(mi, z, [e, p, a, x, y], k, False{}))))),
          z, me, t, rest, n, oh, i, sh, sm, ch, v, e, p, a, x, y, k, Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), ie, open.tail(p, z, q, x, y, o1), hah, hk, hit, +st => +c => +hs => +hc =>
            Li.lin([Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Tr.R(z), Nat.mul(Each(z), n), c, Pc.Cost(mi, z, [e, p, a, x, y], k, False{}), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), q, By.Price(x, Tr.R(z)), By.Price(y, Tr.R(z)), st, Nat.mul(Entry(z), n), By.Fields.cost(Nt.Special.of(k0), n, Tr.R(z)), Nat.mul(Let(z), n), By.Tree.cost(Sl.Tree.named(k0)), Nat.add(Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{18n, Li.Ex.v{1n}}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{7n}}, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{10n}}, Li.Hy{1n, Li.Ex.v{11n}, Li.Ex.v{12n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{10n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{13n}}, Li.Ex.v{14n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.mul{10n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{13n}}, Li.Ex.v{4n}}}}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{3n}}}, Li.Ex.v{14n}, {==}, (both(z, me, Con{Nv.Pend.fields{n, t}, rest}, Con{Nv.Pend.two{t}, rest}, oh, i, od, j, sh, sm, v, w, c, Pc.Cost(mi, z, [e, p, a, x, y], k, False{}), Pc.Path.pay(path, m, z), Nat.add(Nat.add(128n, Nat.mul(18n, Tr.R(z))), Nat.mul(Each(z), n)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), hc,
                  arm(z, me, Con{Nv.Pend.two{t}, rest}, od, j, sm, sh, cm, w, [e, p, a, x, y], 5n, Cd.Atom.loc{1n}, k, {==}, olds(Con{Nv.Pend.two{t}, rest}, me, Cd.Atom.loc{1n}, 5n, {==}), (%Wa.or.comm(sh, sm) : Pc.Is.env(_, e, z); ie), ip, had, hk, miss), room), (open.one(p, z, q, x, y, o1), (hs, (fields.most(Nt.Special.of(k0), n, z), (each.is(z, n), (name.pays(v, w, By.Tree.cost(Sl.Tree.named(k0)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)), {==})))))))), {==})))

# The claims
# ----------

def arg.most(+path: Bool, +t: Bool, +rest: Pends(), +me: Pc.Me(), +s: Pc.Mask(), +z: Pc.Size) -> {Nat.is_le(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z), Arg(path, z)) == True{} : Bool}:
  %arg.is(path, t, rest, me, s, z) : {Nat.is_le(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z), _) == True{} : Bool}
  K.le.refl(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z))

def arg.least(+path: Bool, +t: Bool, +rest: Pends(), +me: Pc.Me(), +s: Pc.Mask(), +z: Pc.Size) -> {Nat.is_le(Arg(path, z), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z)) == True{} : Bool}:
  %arg.is(path, t, rest, me, s, z) : {Nat.is_le(_, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z)) == True{} : Bool}
  K.le.refl(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z))

# the default is on the path only when the match is
def od.ok(path: Bool, oh: Bool, od: Bool, +i: Nat, +j: Nat, +m: Nat, h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m))) -> Pc.Ok(Bool.or(path, Bool.not(od))):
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
def pays.on(path: Bool, oh: Bool, od: Bool, +i: Nat, +j: Nat, +m: Nat, h: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m))) -> K.P2(Pc.Ok(Bool.or(Bool.not(oh), path)), Pc.Ok(Bool.or(Bool.not(od), path))):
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
      K.ff(K.P2(Pc.Ok(Bool.or(Bool.not(True{}), False{})), Pc.Ok(Bool.or(Bool.not(True{}), False{}))), h)
    case False{} True{} False{}:
      K.ff(K.P2(Pc.Ok(Bool.or(Bool.not(True{}), False{})), Pc.Ok(Bool.or(Bool.not(False{}), False{}))), h)
    case False{} False{} True{}:
      K.ff(K.P2(Pc.Ok(Bool.or(Bool.not(False{}), False{})), Pc.Ok(Bool.or(Bool.not(True{}), False{}))), h)
    case False{} False{} False{}:
      ({==}, {==})

def placed(+d: Nv.Pend, +rest: Pends(), +me: Pc.Me(), +path: Bool, +m: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +z: Pc.Size, +none: {Nat.is_le(Pc.Fields.pay(Con{d, rest}, z), 0n) == True{} : Bool}, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool,
  pl: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})),
  own: @+ie: Pc.Is.env(s, e, z) -> @+ip: Pc.Is.list(p, z) -> @+ha: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path)) == True{} : Bool} -> @+hk: {Nat.is_le(k, 6n) == True{} : Bool} -> {Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(s))), Pc.Cost(c, z, [e, p, a], k, False{})), Nat.add(w, Pc.Pot(Con{d, rest}, me, path, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), Pc.Fields.pay(Con{d, rest}, z)), Nat.add(Pc.Cost(c, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{d, rest}, me, path, s, z))) == True{} : Bool}:
  (x, y) = pl
  (ie, ip) = x
  (u, l) = y
  (ha, hk) = u
  %Equal.sym(Bool, late, False{}, l) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), Pc.Fields.pay(Con{d, rest}, z)), Nat.add(Pc.Cost(c, z, [e, p, a], k, _), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{d, rest}, me, path, s, z))) == True{} : Bool}
  Li.lin([Pc.Path.pay(path, m, z), Pc.Charge(s), Pc.Cost(c, z, [e, p, a], k, False{}), w, Pc.Pot(Con{d, rest}, me, path, s, z), Pc.Fields.pay(Con{d, rest}, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (own(ie, ip, ha, hk), (none, {==})))

def one.claim(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +pays: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m)), +ok: Pc.Ok(Pc.Args.ok(rest)), +tree: Pc.Ok(Ws.Path.ok(path, me)),
  hit: Pc.Claim(rest, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, od, j, sm, cm, w, z)) -> Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k0, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z):
  +e => +p => +a => +k => +late => pl => placed(Nv.Pend.arg{t}, rest, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k0, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z, {==}, e, p, a, k, late, pl,
    +ie => +ip => +ha => +hk => one.sum(z, me, t, rest, path, oh, i, od, j, m, k0, sh, ch, sm, cm, v, w, e, p, a, k, ie, ip, Pc.a.to(path, oh, a, z, ha, K.p2.fst(Pc.Ok(Bool.or(Bool.not(oh), path)), Pc.Ok(Bool.or(Bool.not(od), path)), pays.on(path, oh, od, i, j, m, pays))), Pc.a.to(path, od, a, z, ha, K.p2.snd(Pc.Ok(Bool.or(Bool.not(oh), path)), Pc.Ok(Bool.or(Bool.not(od), path)), pays.on(path, oh, od, i, j, m, pays))), hk,
          Li.lin([Pc.Path.pay(path, m, z), Tr.R(z), First(z), Big(oh, z), Arg(od, z), Arg(path, z), Pc.Path.pay(oh, i, z), Pc.Path.pay(od, j, z), Ends(sh, sm, z), Pc.Pot(rest, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, od, sm, z), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.or(sh, sm), z), Pc.Fields.pay(rest, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{98n}, Li.Ex.mul{14n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.k{0n}}}}}}, Li.Hy{1n, Li.Ex.v{8n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{10n}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{11n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{98n}, Li.Ex.mul{14n, Li.Ex.v{1n}}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{12n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.k{0n}}}}}, {==}, (way.one(path, oh, od, z, i, j, m, pays), (ends.most(sh, sm, z), (big.most(rest, me, oh, sh, z, ok, on.ok(path, oh, od, i, j, m, me, pays, tree)), (arg.most(od, t, rest, me, sm, z), (arg.least(path, t, rest, me, Nv.Mask.or(sh, sm), z), {==})))))),
          hit, miss))

def two.claim(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +pays: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m)), 
  hit: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, z)) -> Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z):
  +e => +p => +a => +k => +late => pl => placed(Nv.Pend.two{t}, rest, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z, {==}, e, p, a, k, late, pl,
    +ie => +ip => +ha => +hk => two.sum(z, me, t, rest, path, oh, i, od, j, m, k0, sh, ch, sm, cm, v, w, e, p, a, k, ie, ip, Pc.a.to(path, oh, a, z, ha, K.p2.fst(Pc.Ok(Bool.or(Bool.not(oh), path)), Pc.Ok(Bool.or(Bool.not(od), path)), pays.on(path, oh, od, i, j, m, pays))), Pc.a.to(path, od, a, z, ha, K.p2.snd(Pc.Ok(Bool.or(Bool.not(oh), path)), Pc.Ok(Bool.or(Bool.not(od), path)), pays.on(path, oh, od, i, j, m, pays))), hk,
          Li.lin([Pc.Path.pay(path, m, z), Tr.R(z), First(z), Arg(oh, z), Arg(od, z), Two(path, z), Pc.Path.pay(oh, i, z), Pc.Path.pay(od, j, z), Ends(sh, sm, z), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, sm, z), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{166n}, Li.Ex.mul{Nu.n28(), Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.k{0n}}}}}}, Li.Hy{1n, Li.Ex.v{8n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{10n}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{11n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{166n}, Li.Ex.mul{Nu.n28(), Li.Ex.v{1n}}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.k{0n}}}}}, {==}, (way.two(path, oh, od, z, i, j, m, pays), (ends.most(sh, sm, z), (arg.most(oh, t, rest, me, sh, z), (arg.most(od, t, Con{Nv.Pend.arg{t}, rest}, me, sm, z), (two.least(path, Nv.Mask.or(sh, sm), z, t, rest, me), {==})))))),
          hit, miss))

def case.claim(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +n: Nat, +pays: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m)), +few: {Nat.is_le(n, 15n) == True{} : Bool},
  hit: Pc.Claim(Con{Nv.Pend.fields{n, t}, rest}, me, oh, i, sh, ch, v, z), miss: Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, od, j, sm, cm, w, z)) -> Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), z):
  +e => +p => +a => +k => +late => pl => placed(Nv.Pend.two{t}, rest, me, path, m, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), z, {==}, e, p, a, k, late, pl,
    +ie => +ip => +ha => +hk => case.sum(z, me, t, rest, path, oh, i, od, j, m, k0, sh, ch, sm, cm, v, w, n, e, p, a, k, ie, ip, Pc.a.to(path, oh, a, z, ha, K.p2.fst(Pc.Ok(Bool.or(Bool.not(oh), path)), Pc.Ok(Bool.or(Bool.not(od), path)), pays.on(path, oh, od, i, j, m, pays))), Pc.a.to(path, od, a, z, ha, K.p2.snd(Pc.Ok(Bool.or(Bool.not(oh), path)), Pc.Ok(Bool.or(Bool.not(od), path)), pays.on(path, oh, od, i, j, m, pays))), hk,
          Li.lin([Pc.Path.pay(path, m, z), Tr.R(z), Nat.mul(Each(z), n), Fld(oh, z), Gap(z), Gain(path, od, z), Pc.Path.pay(oh, i, z), Pc.Fields.all(n, z), Pc.Path.pay(od, j, z), Pc.Pot(Con{Nv.Pend.fields{n, t}, rest}, me, oh, sh, z), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, od, sm, z), Ends(sh, sm, z), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, od, Nv.Mask.or(sh, sm), z), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.or(sh, sm), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{18n, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{0n}}}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{5n}}, Li.Ex.v{13n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{18n, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.v{11n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}}, Li.Ex.add{Li.Ex.k{Nu.n896()}, Li.Ex.add{Li.Ex.v{13n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{0n}}}}}, {==}, (way.case(path, oh, od, z, n, i, j, m, pays, few), (fld.most(oh, n, t, rest, me, sh, z), (gap(sh, sm, od, z, t, rest, me), (gain(path, od, Nv.Mask.or(sh, sm), z, t, rest, me, od.ok(path, oh, od, i, j, m, pays)), {==}))))),
          hit, miss))

# As a value
# ----------

# the numbers for the argument that a cell of a function has made
def room.near(z: Pc.Size, sh: Pc.Mask(), sm: Pc.Mask(), +j: Nat) -> {Nat.is_le(Nat.add(0n, Nat.add(Nat.add(29n, Ends(sh, sm, z)), Nat.add(Pc.Pot(Nil{}, None{}, False{}, sh, z), Pc.Pot([Nv.Pend.arg{False{}}], None{}, False{}, sm, z)))), Nat.add(896n, Nat.add(Fn.Near.pot(Nv.Mask.or(sh, sm), z), Nat.add(Nat.add(0n, 0n), Nat.add(0n, 0n))))) == True{} : Bool}:
  match z sh sm:
    case Pc.Size.small{} Nil{} Nil{}:
      {==}
    case Pc.Size.small{} Nil{} Con{_, _}:
      {==}
    case Pc.Size.small{} Con{_, _} Nil{}:
      {==}
    case Pc.Size.small{} Con{_, _} Con{_, _}:
      {==}
    case Pc.Size.mid{} Nil{} Nil{}:
      {==}
    case Pc.Size.mid{} Nil{} Con{_, _}:
      {==}
    case Pc.Size.mid{} Con{_, _} Nil{}:
      {==}
    case Pc.Size.mid{} Con{_, _} Con{_, _}:
      {==}
    case Pc.Size.large{} Nil{} Nil{}:
      {==}
    case Pc.Size.large{} Nil{} Con{_, _}:
      {==}
    case Pc.Size.large{} Con{_, _} Nil{}:
      {==}
    case Pc.Size.large{} Con{_, _} Con{_, _}:
      {==}

def near.list(z: Pc.Size) -> Pc.Is.list(Fn.Near(), z):
  match z:
    case Pc.Size.small{}:
      ({==}, ({==}, {==}))
    case Pc.Size.mid{}:
      ({==}, ({==}, {==}))
    case Pc.Size.large{}:
      ({==}, ({==}, {==}))

def near.at(+z: Pc.Size, +k0: List<&2, Word(8n)>, +i: Nat, +j: Nat, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +y: By.Know, +ie: Pc.Is.env(Nv.Mask.or(sh, sm), y, z), hit: Pc.Claim(Nil{}, None{}, False{}, i, sh, ch, v, z), miss: Pc.Claim([Nv.Pend.arg{False{}}], None{}, False{}, j, sm, cm, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Fn.Near.cost(Nv.Mat.code(None{}, Nv.Mode.one{}, k0, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), y, z), Pc.Charge(Nv.Mask.or(sh, sm)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(Nv.Mask.or(sh, sm), z))) == True{} : Bool}:
  +xh = {Pc.Cost(Nv.Code.trim(None{}, sh, sm, Cd.Atom.loc{0n}, 7n, Nil{}, Cd.Atom.loc{6n}, ch), z, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{}) : Nat}
  +xm = {Pc.Cost(Nv.Code.trim(None{}, sm, sh, Cd.Atom.loc{0n}, 7n, [Nv.Pend.arg{False{}}], Cd.Atom.loc{1n}, cm), z, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{}) : Nat}
  +all = {Nat.add(25n, Nat.add(0n, Nat.add(4n, Nat.add(xh, xm)))) : Nat}
  +sum = {both(z, None{}, Nil{}, [Nv.Pend.arg{False{}}], False{}, i, False{}, j, sh, sm, v, w, xh, xm, 0n, 29n, Fn.Near.pot(Nv.Mask.or(sh, sm), z),
    arm(z, None{}, Nil{}, False{}, i, sh, sm, ch, v, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 7n, Cd.Atom.loc{6n}, 2n, {==}, {==}, ie, {==}, {==}, {==}, hit),
    arm(z, None{}, [Nv.Pend.arg{False{}}], False{}, j, sm, sh, cm, w, [y, Fn.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 7n, Cd.Atom.loc{1n}, 2n, {==}, {==}, (%Wa.or.comm(sh, sm) : Pc.Is.env(_, y, z); ie), near.list(z), {==}, {==}, miss), room.near(z, sh, sm, 0n)) : {Nat.is_le(Nat.add(Nat.add(Nat.add(320n, Nat.add(0n, Pc.Charge(Nv.Mask.or(sh, sm)))), 29n), Nat.add(xh, xm)), Nat.add(Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(Nv.Mask.or(sh, sm), z))) == True{} : Bool}}
  Li.lin([Pc.Charge(Nv.Mask.or(sh, sm)), Nat.max(2n, all), Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(Nv.Mask.or(sh, sm), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (Kw.with.max(Nat.add(320n, Pc.Charge(Nv.Mask.or(sh, sm))), 2n, all, Nat.add(Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(Nv.Mask.or(sh, sm), z)),
    Li.lin([Pc.Charge(Nv.Mask.or(sh, sm)), xh, xm, Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(Nv.Mask.or(sh, sm), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.k{29n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (sum, {==})),
    Li.lin([Pc.Charge(Nv.Mask.or(sh, sm)), xh, xm, Nat.add(576n, Nat.add(v, w)), Fn.Near.pot(Nv.Mask.or(sh, sm), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}, Li.Ex.k{29n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (sum, {==}))), {==}))

# FACT: a match as a value
def near(+z: Pc.Size, +k0: List<&2, Word(8n)>, +i: Nat, +j: Nat, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, hit: Pc.Claim(Nil{}, None{}, False{}, i, sh, ch, v, z), miss: Pc.Claim([Nv.Pend.arg{False{}}], None{}, False{}, j, sm, cm, w, z)) -> Fn.Body(Nv.Mask.or(sh, sm), Nv.Mat.code(None{}, Nv.Mode.one{}, k0, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w)), z):
  +y => ie => near.at(z, k0, i, j, sh, ch, sm, cm, v, w, y, ie, hit, miss)

# The law
# -------

# FACT: a match as a value, in a function of any size
def bodies(+k0: List<&2, Word(8n)>, +i: Nat, +j: Nat, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, hit: Pc.Claims(Nil{}, None{}, False{}, i, sh, ch, v), miss: Pc.Claims([Nv.Pend.arg{False{}}], None{}, False{}, j, sm, cm, w)) -> Fn.Bodies(Nv.Mask.or(sh, sm), Nv.Mat.code(None{}, Nv.Mode.one{}, k0, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, w))):
  (h1, h) = hit
  (h2, h3) = h
  (g1, g) = miss
  (g2, g3) = g
  (near(Pc.Size.small{}, k0, i, j, sh, ch, sm, cm, v, w, h1, g1), (near(Pc.Size.mid{}, k0, i, j, sh, ch, sm, cm, v, w, h2, g2), near(Pc.Size.large{}, k0, i, j, sh, ch, sm, cm, v, w, h3, g3)))

def few.most(+n: Nat, e: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {Nat.is_le(n, 15n) == True{} : Bool}:
  K.lt.le(n, 16n, e)

def name.up(+x: Nat, +w: Nat) -> {Nat.is_le(w, Nat.add(x, w)) == True{} : Bool}:
  Li.lin([x, w], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})

# a claim with x more
def claim.up(+ds: Pends(), +me: Pc.Me(), +path: Bool, +n: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +x: Nat, +z: Pc.Size, +hw: {Nat.is_le(w, Nat.add(x, w)) == True{} : Bool}, h: Pc.Claim(ds, me, path, n, s, c, w, z)) -> Pc.Claim(ds, me, path, n, s, c, Nat.add(x, w), z):
  +e => +p => +a => +k => +late => g =>
    +u = Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), Pc.Fields.pay(ds, z)), Nat.add(Pc.Cost(c, z, Pc.Env.of(ds, me, e, p, a), k, late), Pc.Charge(s))))
    +r = Pc.Pot(ds, me, path, s, z)
    Li.lin([u, w, r, x], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (h(e, p, a, k, late, g), {==}))

def claims.up(+ds: Pends(), +me: Pc.Me(), +path: Bool, +n: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +x: Nat, h: Pc.Claims(ds, me, path, n, s, c, w)) -> Pc.Claims(ds, me, path, n, s, c, Nat.add(x, w)):
  (h1, g) = h
  (h2, h3) = g
  (claim.up(ds, me, path, n, s, c, w, x, Pc.Size.small{}, name.up(x, w), h1), (claim.up(ds, me, path, n, s, c, w, x, Pc.Size.mid{}, name.up(x, w), h2), claim.up(ds, me, path, n, s, c, w, x, Pc.Size.large{}, name.up(x, w), h3)))

# the label is the head of a pair: its rest is taken apart only when there are few fields
def few.law(few: Bool, +n: Nat, +e: {Nat.is_lt(n, 16n) == few : Bool}, +z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Pends(), +path: Bool, +oh: Bool, +i: Nat, +od: Bool, +j: Nat, +m: Nat, +k0: List<&2, Word(8n)>, +sh: Pc.Mask(), +ch: Cd.Code, +sm: Pc.Mask(), +cm: Cd.Code, +v: Nat, +w: Nat, +raw: Bool, +tree: Pc.Ok(Ws.Path.ok(path, me)), +pays: Pc.Ok(Ws.Mat.pays(path, oh, i, od, j, m)),
  hit: Pc.Claims(Nv.Mat.hit(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest}), me, oh, i, sh, ch, v), miss: Pc.Claims(Nv.Mat.miss(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest}), me, od, j, sm, cm, w)) ->
  Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, path, m, Nv.Mat.needs(Nv.Mat.mode.case(few, n), sh, sm), Pc.Out.of(raw, Nv.Fun.out(Con{Nv.Pend.two{t}, rest}, me, False{}, Nv.Mat.needs(Nv.Mat.mode.case(few, n), sh, sm), Nv.Mat.code(me, Nv.Mat.mode.case(few, n), k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm))), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))), z):
  match few:
    case True{}:
      Fn.wait(raw, z, path, Nv.Pend.two{t}, rest, me, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))),
        case.claim(z, me, t, rest, path, oh, i, od, j, m, k0, sh, ch, sm, cm, v, w, n, pays, few.most(n, e), Tr.pick(z, Con{Nv.Pend.fields{n, t}, rest}, me, oh, i, sh, ch, v, hit), Tr.pick(z, Con{Nv.Pend.two{t}, rest}, me, od, j, sm, cm, w, miss)))
    case False{}:
      Fn.wait(raw, z, path, Nv.Pend.two{t}, rest, me, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k0, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w))),
        two.claim(z, me, t, rest, path, oh, i, od, j, m, k0, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k0)), w), pays, Tr.pick(z, Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, hit), claim.up(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k0)), z, name.up(By.Tree.cost(Sl.Tree.named(k0)), w), Tr.pick(z, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, miss))))

# LAW
def Ws.mat(z, ds, me, fs, k, path, oh, i, od, j, m, raw, h, d, v, w, pends, tree, pays, least, hit, miss):
  match ds me fs path oh od h d:
    case Nil{} None{} _ True{} True{} True{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, True{}, m, Pc.Out.needs(Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ True{} True{} False{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, True{}, m, Pc.Out.needs(Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ True{} False{} True{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, True{}, m, Pc.Out.needs(Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ True{} False{} False{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, True{}, m, Pc.Out.needs(Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), tree)
    case Nil{} None{} _ False{} True{} True{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, False{}, m, Pc.Out.needs(Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pays)
    case Nil{} None{} _ False{} True{} False{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, False{}, m, Pc.Out.needs(Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pays)
    case Nil{} None{} _ False{} False{} True{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, False{}, m, Pc.Out.needs(Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(None{}, Nil{}, Nv.Mat.mode(Nv.Pend.some(Nil{}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pays)
    case Nil{} None{} _ False{} False{} False{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      Fn.value(raw, z, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(None{}, Nv.Mode.one{}, k, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), bodies(k, i, j, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), hit, claims.up([Nv.Pend.arg{False{}}], None{}, False{}, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), miss)))
    case Nil{} Some{+k1} _ +path +oh +od Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      Fn.tree(raw, z, path, k1, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(Some{k1}, Nv.Mode.one{}, k, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))),
        one.claim(z, Some{k1}, False{}, Nil{}, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), pays, {==}, tree, Tr.pick(z, Nil{}, Some{k1}, oh, i, sh, ch, v, hit), claim.up([Nv.Pend.arg{False{}}], Some{k1}, od, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), z, name.up(By.Tree.cost(Sl.Tree.named(k)), w), Tr.pick(z, [Nv.Pend.arg{False{}}], Some{k1}, od, j, sm, cm, w, miss))))
    case Con{Nv.Pend.arg{+t}, +rest} +me _ +path +oh +od Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      Fn.wait(raw, z, path, Nv.Pend.arg{t}, rest, me, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))),
        one.claim(z, me, t, rest, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), pays, pends, tree, Tr.pick(z, rest, me, oh, i, sh, ch, v, hit), claim.up(Con{Nv.Pend.arg{t}, rest}, me, od, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), z, name.up(By.Tree.cost(Sl.Tree.named(k)), w), Tr.pick(z, Con{Nv.Pend.arg{t}, rest}, me, od, j, sm, cm, w, miss))))
    case Con{Nv.Pend.two{+t}, +rest} +me None{} +path +oh +od Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      Fn.wait(raw, z, path, Nv.Pend.two{t}, rest, me, m, False{}, Nv.Mask.or(sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))),
        two.claim(z, me, t, rest, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w), pays, Tr.pick(z, Con{Nv.Pend.arg{t}, rest}, me, oh, i, sh, ch, v, hit), claim.up(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, By.Tree.cost(Sl.Tree.named(k)), z, name.up(By.Tree.cost(Sl.Tree.named(k)), w), Tr.pick(z, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me, od, j, sm, cm, w, miss))))
    case Con{Nv.Pend.two{+t}, +rest} +me Some{+n} +path +oh +od Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      few.law(Nat.is_lt(n, 16n), n, {==}, z, me, t, rest, path, oh, i, od, j, m, k, sh, ch, sm, cm, v, w, raw, tree, pays, hit, miss)
    case Con{Nv.Pend.field{+t}, +rest} +me +fs +path _ _ Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{t}, rest}, me, path, m, Pc.Out.needs(Nv.Mat.out(me, Con{Nv.Pend.field{t}, rest}, Nv.Mat.mode(Nv.Pend.some(Con{Nv.Pend.field{t}, rest}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(me, Con{Nv.Pend.field{t}, rest}, Nv.Mat.mode(Nv.Pend.some(Con{Nv.Pend.field{t}, rest}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pends)
    case Con{Nv.Pend.fields{+n, +t}, +rest} +me +fs +path _ _ Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{n, t}, rest}, me, path, m, Pc.Out.needs(Nv.Mat.out(me, Con{Nv.Pend.fields{n, t}, rest}, Nv.Mat.mode(Nv.Pend.some(Con{Nv.Pend.fields{n, t}, rest}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(me, Con{Nv.Pend.fields{n, t}, rest}, Nv.Mat.mode(Nv.Pend.some(Con{Nv.Pend.fields{n, t}, rest}), fs), k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z), pends)

# flat: a λ costs no more than it may
# ===================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kt
import ./weight_fun.bend as Fu
import ../../../Shared/proofs/nums.bend as Nu

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# The environment list
# --------------------

def env.list(s: List<&2, Bool>, +e: By.Know, +z: Pc.Size, h: Pc.Is.env(s, e, z)) -> Pc.Is.list(e, z):
  match s:
    case Nil{}:
      %Equal.sym(By.Know, e, By.Know.nil{}, h) : Pc.Is.list(_, z)
      {==}
    case Con{_, _}:
      h

# entering the code c
def enter(ds: List<&2, Nv.Pend>, me: Pc.Me(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, +z: Pc.Size, +env: List<&2, By.Know>, +k: Nat, +late: Bool) ->
  {Pc.Cost(Nv.Code.enter(ds, me, a, p, c), z, env, k, late) == Pc.Cost(c, z, Pc.Env.of(ds, me, By.Atom.know(a, env), By.Atom.know(p, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, late) : Nat}:
  match ds me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{_, _} None{}:
      {==}
    case Con{_, _} Some{_}:
      {==}

def enter.at(+rest: List<&2, Nv.Pend>, +me: Pc.Me(), +ae: Cd.Atom, +ap: Cd.Atom, +c: Cd.Code, +z: Pc.Size, +env: List<&2, By.Know>, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, ee: {By.Atom.know(ae, env) == e : By.Know}, ep: {By.Atom.know(ap, env) == p : By.Know}, ea: {By.Atom.know(Cd.Atom.loc{2n}, env) == a : By.Know}, h: Le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, e, p, a), k, False{})), m)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Code.enter(rest, me, ae, ap, c), z, env, k, False{})), m):
  %Equal.sym(Nat, Pc.Cost(Nv.Code.enter(rest, me, ae, ap, c), z, env, k, False{}), Pc.Cost(c, z, Pc.Env.of(rest, me, By.Atom.know(ae, env), By.Atom.know(ap, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, False{}), enter(rest, me, ae, ap, c, z, env, k, False{})) : Le(Nat.add(g, _), m)
  %Equal.sym(By.Know, By.Atom.know(ae, env), e, ee) : Le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, _, By.Atom.know(ap, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, False{})), m)
  %Equal.sym(By.Know, By.Atom.know(ap, env), p, ep) : Le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, e, _, By.Atom.know(Cd.Atom.loc{2n}, env)), k, False{})), m)
  %Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{2n}, env), a, ea) : Le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, e, p, _), k, False{})), m)
  h

# what the code c costs behind the λ, with any environment list and any pending list
def Go(+rest: List<&2, Nv.Pend>, +me: Pc.Me(), +s: List<&2, Bool>, +c: Cd.Code, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +z: Pc.Size) -> Type:
  @+e2: By.Know -> @+p2: By.Know -> Pc.Is.env(s, e2, z) -> Pc.Is.list(p2, z) -> Le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, e2, p2, a), k, False{})), m)

# x is a word of a list
def Head(x: By.Know, +z: Pc.Size) -> Data:
  Le(By.Price(x, Pc.Size.r(z)), Pc.Size.pick(z, 8n, 8n, 10n))

# Size arithmetic lemmas
# ----------------------

def loc.list(z: Pc.Size) -> Pc.Is.list(By.Know.loc(Pc.Size.r(z)), z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def loc.head(z: Pc.Size) -> Head(By.Know.loc(Pc.Size.r(z)), z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def load.head(z: Pc.Size) -> Head(By.Know.load(Pc.Size.r(z)), z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def lab.head(z: Pc.Size) -> Head(By.Know.lab{}, z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def loc.eight(z: Pc.Size) -> Le(1n+Pc.Size.r(z), 8n):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# a list in the environment takes 8 bytes at most
def list.seven(x: By.Know, z: Pc.Size, h: Pc.Is.list(x, z)) -> Le(By.Price(x, Pc.Size.r(z)), 8n):
  match x:
    case By.Know.at{+w}:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.list{_, _}:
      loc.eight(z)
    case By.Know.nil{}:
      {==}
    case By.Know.lab{}:
      K.ff(Le(By.Price(By.Know.lab{}, Pc.Size.r(z)), 8n), h)
    case By.Know.imm{}:
      K.ff(Le(By.Price(By.Know.imm{}, Pc.Size.r(z)), 8n), h)

def con.pick(z: Pc.Size) -> Le(Nat.add(Nat.add(6n, Nat.mul(2n, Pc.Size.r(z))), 8n), Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def data.pick(z: Pc.Size) -> Le(Nat.add(13n, Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24())), Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def open.pick.list(z: Pc.Size) -> Le(Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), Nat.mul(2n, Pc.Size.pick(z, 8n, 8n, 10n))), Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def open.pick.nil(z: Pc.Size) -> Le(Nat.add(Nat.add(12n, Nat.mul(4n, Pc.Size.r(z))), Nat.add(Nu.n16(), Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), Nat.mul(2n, 1n+Pc.Size.r(z))))), Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def open.pick.loc(z: Pc.Size) -> Le(Nat.add(Nat.add(12n, Nat.mul(4n, Pc.Size.r(z))), Nat.add(Nat.mul(2n, 1n+Pc.Size.r(z)), Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), Nat.mul(2n, 1n+Pc.Size.r(z))))), Pc.Size.pick(z, Nu.n53(), Nu.n63(), Nu.n93())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def arg.pick.list(z: Pc.Size) -> Le(Nat.add(Nu.n27(), Nat.add(Nat.mul(2n, Pc.Size.pick(z, 8n, 8n, 10n)), Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()))), Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def arg.pick.nil(z: Pc.Size) -> Le(Nat.add(Nat.add(12n, Nat.mul(4n, Pc.Size.r(z))), Nat.add(Nu.n16(), Nat.add(Nu.n27(), Nat.add(Nat.mul(2n, 1n+Pc.Size.r(z)), Pc.Size.pick(z, Nu.n53(), Nu.n63(), Nu.n93()))))), Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def two.pick.list(z: Pc.Size) -> Le(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Pc.Size.r(z))), Nat.add(Nat.mul(3n, Pc.Size.pick(z, 8n, 8n, 10n)), Nat.add(Nat.add(6n, Nat.mul(2n, Pc.Size.r(z))), Nat.add(5n+Pc.Size.r(z), Nat.add(8n, Nat.add(Nat.add(6n, Nat.mul(2n, Pc.Size.r(z))), Nat.add(8n, Nat.add(1n+Pc.Size.r(z), Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), Nat.mul(2n, 5n+Pc.Size.r(z))))))))))), Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def two.pick.nil(z: Pc.Size) -> Le(Nat.add(Nat.add(12n, Nat.mul(4n, Pc.Size.r(z))), Nat.add(Nu.n16(), Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Pc.Size.r(z))), Nat.add(Nat.mul(3n, 1n+Pc.Size.r(z)), Nat.add(Nat.add(6n, Nat.mul(2n, Pc.Size.r(z))), Nat.add(5n+Pc.Size.r(z), Nat.add(1n+Pc.Size.r(z), Nat.add(Nat.add(6n, Nat.mul(2n, Pc.Size.r(z))), Nat.add(8n, Nat.add(1n+Pc.Size.r(z), Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), Nat.mul(2n, 5n+Pc.Size.r(z))))))))))))), Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def near.pick(z: Pc.Size) -> Le(Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), 6n), Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43())):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# Binding a variable into the environment
# ---------------------------------------

def BindEnv(+env: List<&2, By.Know>, +ax: Cd.Atom, +ap: Cd.Atom, +n: Nat, +e: By.Know, +a: By.Know, +vx: By.Know, +vp: By.Know) -> Data:
  K.P2(
    K.P2(K.P2({By.Atom.know(Nv.Atom.e(), env) == e : By.Know}, {By.Atom.know(Cd.Atom.loc{2n}, env) == a : By.Know}),
         K.P2({By.Atom.know(ax, env) == vx : By.Know}, {By.Atom.know(ap, env) == vp : By.Know})),
    K.P2({By.Atom.know(Cd.Atom.loc{n}, By.Env.with(env, [By.Know.list{vx, e}])) == By.Know.list{vx, e} : By.Know},
         K.P2({By.Atom.know(ap, By.Env.with(env, [By.Know.list{vx, e}])) == vp : By.Know}, {By.Atom.know(Cd.Atom.loc{2n}, By.Env.with(env, [By.Know.list{vx, e}])) == a : By.Know})))

def bind.step(s: List<&2, Bool>, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +ax: Cd.Atom, +n: Nat, +ap: Cd.Atom, +c: Cd.Code, +env: List<&2, By.Know>, +e: By.Know, +a: By.Know, +vx: By.Know, +vp: By.Know, +k: Nat, +g: Nat, +m: Nat, be: BindEnv(env, ax, ap, n, e, a, vx, vp), he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(vx, z), hu: Pc.Is.list(vp, z), he7: Le(By.Price(e, Pc.Size.r(z)), 8n), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), ax, Nv.Atom.e(), n, Nil{}), rest, ap, c), z, env, k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24()), By.Price(vx, Pc.Size.r(z))), m)):
  match s:
    case Nil{}:
      (b1, _) = be
      (b11, b12) = b1
      (ee, ea) = b11
      (_, ep) = b12
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), ap, c), z, env, k, False{})
      +ih = enter.at(rest, me, Nv.Atom.e(), ap, c, z, env, e, vp, a, k, g, m, ee, ep, ea, go(e, vp, he, hu))
      Li.lin([g, y, m, Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24()), By.Price(vx, Pc.Size.r(z))], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Con{False{}, +s0}:
      (b1, _) = be
      (b11, b12) = b1
      (ee, ea) = b11
      (_, ep) = b12
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), ap, c), z, env, k, False{})
      +ih = enter.at(rest, me, Nv.Atom.e(), ap, c, z, env, e, vp, a, k, g, m, ee, ep, ea, go(e, vp, env.list(s0, e, z, he), hu))
      Li.lin([g, y, m, Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24()), By.Price(vx, Pc.Size.r(z))], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Con{True{}, +s0}:
      (b1, b2) = be
      (b11, b12) = b1
      (ee, _) = b11
      (ex, _) = b12
      (en, b22) = b2
      (epn, ean) = b22
      +r = Pc.Size.r(z)
      +d = Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24())
      %Equal.sym(By.Know, By.Atom.know(ax, env), vx, ex) : Le(Nat.add(g, Nat.add(Nat.add(6n, Nat.mul(2n, r)), Nat.add(0n, Nat.add(By.Price(_, r), Nat.add(By.Price(By.Atom.know(Nv.Atom.e(), env), r), Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{n}, ap, c), z, By.Env.with(env, [By.Know.list{_, By.Atom.know(Nv.Atom.e(), env)}]), k, False{})))))), Nat.add(Nat.add(d, By.Price(vx, r)), m))
      %Equal.sym(By.Know, By.Atom.know(Nv.Atom.e(), env), e, ee) : Le(Nat.add(g, Nat.add(Nat.add(6n, Nat.mul(2n, r)), Nat.add(0n, Nat.add(By.Price(vx, r), Nat.add(By.Price(_, r), Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{n}, ap, c), z, By.Env.with(env, [By.Know.list{vx, _}]), k, False{})))))), Nat.add(Nat.add(d, By.Price(vx, r)), m))
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{n}, ap, c), z, By.Env.with(env, [By.Know.list{vx, e}]), k, False{})
      +ih = enter.at(rest, me, Cd.Atom.loc{n}, ap, c, z, By.Env.with(env, [By.Know.list{vx, e}]), By.Know.list{vx, e}, vp, a, k, g, m, en, epn, ean, go(By.Know.list{vx, e}, vp, (hx, env.list(s0, e, z, he)), hu))
      Li.lin([g, y, m, By.Price(e, r), By.Price(vx, r), r, d], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.k{8n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, {==}, (ih, (he7, (con.pick(z), {==}))))

def bind.data(q: Bk.Quan, +z: Pc.Size, +ax: Cd.Atom, +body: Cd.Code, +env: List<&2, By.Know>, +vx: By.Know, +k: Nat, +g: Nat, +m: Nat, ex: {By.Atom.know(ax, env) == vx : By.Know}, ih: Le(Nat.add(g, Pc.Cost(body, z, env, k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24()), By.Price(vx, Pc.Size.r(z))), m))) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.data(q, ax, body), z, env, k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), Nat.mul(2n, By.Price(vx, Pc.Size.r(z)))), m)):
  match q:
    case Bk.Quan.Q0{}:
      Li.lin([g, Pc.Cost(body, z, env, k, False{}), Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24()), By.Price(vx, Pc.Size.r(z)), m, Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{2n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (ih, (data.pick(z), {==})))
    case Bk.Quan.Q1{}:
      Li.lin([g, Pc.Cost(body, z, env, k, False{}), Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24()), By.Price(vx, Pc.Size.r(z)), m, Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{2n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (ih, (data.pick(z), {==})))
    case Bk.Quan.Q2{}:
      +d = Pc.Cost(body, z, env, k, False{})
      +p16 = Pc.Size.pick(z, Nu.n16(), Nu.n18(), Nu.n24())
      +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
      +pv = By.Price(vx, Pc.Size.r(z))
      %Equal.sym(By.Know, By.Atom.know(ax, env), vx, ex) : Le(Nat.add(g, Nat.add(13n, Nat.add(0n, Nat.add(By.Price(_, Pc.Size.r(z)), d)))), Nat.add(Nat.add(p29, Nat.mul(2n, pv)), m))
      Li.lin([g, d, p16, pv, m, p29], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{2n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (ih, (data.pick(z), {==})))

def bind.any(+q: Bk.Quan, +s: List<&2, Bool>, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +ax: Cd.Atom, +n: Nat, +ap: Cd.Atom, +c: Cd.Code, +env: List<&2, By.Know>, +e: By.Know, +a: By.Know, +vx: By.Know, +vp: By.Know, +k: Nat, +g: Nat, +m: Nat, +be: BindEnv(env, ax, ap, n, e, a, vx, vp), he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(vx, z), hu: Pc.Is.list(vp, z), he7: Le(By.Price(e, Pc.Size.r(z)), 8n), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, env, k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37()), Nat.mul(2n, By.Price(vx, Pc.Size.r(z)))), m)):
  (b1, _) = be
  (_, b12) = b1
  (ex, _) = b12
  bind.data(q, z, ax, Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), ax, Nv.Atom.e(), n, Nil{}), rest, ap, c), env, vx, k, g, m, ex, bind.step(s, z, me, rest, ax, n, ap, c, env, e, a, vx, vp, k, g, m, be, he, hx, hu, he7, go))

# Opening a pending list and binding its head
# -------------------------------------------

def OpenEnv(+env: List<&2, By.Know>, +ax: Cd.Atom, +ap: Cd.Atom, +n: Nat, +e: By.Know, +a: By.Know) -> Type:
  @+x: By.Know -> @+u: By.Know -> BindEnv(By.Env.with(env, [x, u]), ax, ap, n, e, a, x, u)

def open.bind.go(v: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +ax: Cd.Atom, +n: Nat, +ap: Cd.Atom, +c: Cd.Code, +env: List<&2, By.Know>, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, oe: OpenEnv(env, ax, ap, n, e, a), +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 8n), hv: Pc.Is.list(v, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, By.Open.cost(v, Pc.Size.r(z), Pc.Size.o(z), False{}, x => y => l => Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, By.Env.with(env, [x, y]), k, l))), Nat.add(Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()), m)):
  match v:
    case By.Know.at{+w}:
      +r = Pc.Size.r(z)
      +loc = By.Know.loc(r)
      +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
      +p65 = Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97())
      +b = Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, By.Env.with(env, [loc, loc]), k, False{})
      +ih = bind.any(q, s, z, me, rest, ax, n, ap, c, By.Env.with(env, [loc, loc]), e, a, loc, loc, k, g, m, oe(loc, loc), he, loc.head(z), loc.list(z), he7, go)
      Li.lin([g, b, m, w, r, p29, p65], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, {==}, (ih, (hv, (open.pick.nil(z), {==}))))
    case By.Know.nil{}:
      +r = Pc.Size.r(z)
      +loc = By.Know.loc(r)
      +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
      +p65 = Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97())
      +b = Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, By.Env.with(env, [loc, loc]), k, False{})
      +ih = bind.any(q, s, z, me, rest, ax, n, ap, c, By.Env.with(env, [loc, loc]), e, a, loc, loc, k, g, m, oe(loc, loc), he, loc.head(z), loc.list(z), he7, go)
      Li.lin([g, b, m, r, p29, p65], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, {==}, (ih, (open.pick.nil(z), {==})))
    case By.Know.list{+x, +u}:
      (hx0, hu) = hv
      +hx = hx0
      +r = Pc.Size.r(z)
      +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
      +p65 = Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97())
      +ph = Pc.Size.pick(z, 8n, 8n, 10n)
      +b = Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, By.Env.with(env, [x, u]), k, False{})
      +ih = bind.any(q, s, z, me, rest, ax, n, ap, c, By.Env.with(env, [x, u]), e, a, x, u, k, g, m, oe(x, u), he, hx, hu, he7, go)
      Li.lin([g, b, By.Price(x, r), m, p29, ph, p65], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{3n}}, {==}, (ih, (hx, (open.pick.list(z), {==}))))
    case By.Know.lab{}:
      +_ = oe(By.Know.nil{}, By.Know.nil{})
      K.ff(Le(Nat.add(g, By.Open.cost(By.Know.lab{}, Pc.Size.r(z), Pc.Size.o(z), False{}, x => y => l => Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, By.Env.with(env, [x, y]), k, l))), Nat.add(Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()), m)), hv)
    case By.Know.imm{}:
      +_ = oe(By.Know.nil{}, By.Know.nil{})
      K.ff(Le(Nat.add(g, By.Open.cost(By.Know.imm{}, Pc.Size.r(z), Pc.Size.o(z), False{}, x => y => l => Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, By.Env.with(env, [x, y]), k, l))), Nat.add(Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()), m)), hv)

def open.bind(+v: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +av: Cd.Atom, +ax: Cd.Atom, +n: Nat, +ap: Cd.Atom, +c: Cd.Code, +env: List<&2, By.Know>, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, ev: {By.Atom.know(av, env) == v : By.Know}, oe: OpenEnv(env, ax, ap, n, e, a), +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 8n), hv: Pc.Is.list(v, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Cd.Code.open{av, Nv.Lam.bind(me, q, s, ax, n, rest, ap, c)}, z, env, k, False{})), Nat.add(Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()), m)):
  %Equal.sym(By.Know, By.Atom.know(av, env), v, ev) : Le(Nat.add(g, By.Open.cost(_, Pc.Size.r(z), Pc.Size.o(z), False{}, x => y => l => Pc.Cost(Nv.Lam.bind(me, q, s, ax, n, rest, ap, c), z, By.Env.with(env, [x, y]), k, l))), Nat.add(Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()), m))
  open.bind.go(v, q, z, me, rest, s, ax, n, ap, c, env, e, a, k, g, m, oe, he, he7, hv, go)

# tighter bound when the opened list is a freshly loaded local
def open.bind.loc(+q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 8n), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)}, z, [e, p, a, By.Know.loc(Pc.Size.r(z)), By.Know.loc(Pc.Size.r(z))], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n53(), Nu.n63(), Nu.n93()), m)):
  +r = Pc.Size.r(z)
  +loc = By.Know.loc(r)
  +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
  +p53 = Pc.Size.pick(z, Nu.n53(), Nu.n63(), Nu.n93())
  +b = Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), z, [e, p, a, loc, loc, loc, loc], k, False{})
  +ih = bind.any(q, s, z, me, rest, Cd.Atom.loc{5n}, 7n, Cd.Atom.loc{6n}, c, [e, p, a, loc, loc, loc, loc], e, a, loc, loc, k, g, m, ((({==}, {==}), ({==}, {==})), ({==}, ({==}, {==}))), he, loc.head(z), loc.list(z), he7, go)
  Li.lin([g, b, m, r, p29, p53], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, {==}, (ih, (open.pick.loc(z), {==})))

# Testing the dead/live label
# ---------------------------

def mat.two(v: By.Know, +r: Nat, +o: Nat, +h: Nat, +m0: Nat, +b: Nat, +g: Nat, +bd: Nat, +bv: Nat, +m: Nat, hb: Le(Nat.add(g, b), Nat.add(bd, m)), hh: Le(Nat.add(g, h), Nat.add(Nat.add(2n, bd), m)), hm: Le(Nat.add(g, m0), Nat.add(Nat.add(2n, bd), m)), hsum: Le(Nat.add(h, m0), Nat.add(2n, b)), hv: Le(By.Price(v, r), bv)) ->
  Le(Nat.add(g, By.Mat.cost(v, r, o, False{}, h, m0)), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(2n, bv), bd)), m)):
  match v:
    case By.Know.lab{}:
      Kt.with.max(g, h, m0, Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(2n, bv), bd)), m),
        Li.lin([g, h, bd, m, bv], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, (hh, {==})),
        Li.lin([g, m0, bd, m, bv], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, (hm, {==})))
    case By.Know.at{+w}:
      Li.lin([g, h, m0, b, bd, m, w, bv], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{7n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (hb, (hsum, (hv, {==}))))
    case By.Know.list{_, _}:
      Li.lin([g, h, m0, b, bd, m, 1n+r, bv], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{6n}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{7n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (hb, (hsum, (hv, {==}))))
    case By.Know.nil{}:
      Li.lin([g, h, m0, b, bd, m, bv], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.k{8n}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (hb, (hsum, (hv, {==}))))
    case By.Know.imm{}:
      Li.lin([g, h, m0, b, bd, m, bv], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.k{8n}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (hb, (hsum, (hv, {==}))))

def expect.le(dead: Bool, +v3: By.Know, +d: Cd.Code, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +v4: By.Know, +k: Nat, +g: Nat, +bd: Nat, +bv: Nat, +m: Nat, +hd: Le(Nat.add(g, Pc.Cost(d, z, [e, p, a, v3, v4], k, False{})), Nat.add(bd, m)), hv: Le(By.Price(v3, Pc.Size.r(z)), bv)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Code.expect(dead, Cd.Atom.loc{3n}, d), z, [e, p, a, v3, v4], k, False{})), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(2n, bv), bd)), m)):
  match dead:
    case True{}:
      +b = Pc.Cost(d, z, [e, p, a, v3, v4], k, False{})
      +h1 = Li.lin([g, b, bd, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hd, {==}))
      +h2 = Li.lin([g, b, bd, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hd, {==}))
      mat.two(v3, Pc.Size.r(z), Pc.Size.o(z), b, 2n, b, g, bd, bv, m, hd, h1, h2, Li.lin([b], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==}), hv)
    case False{}:
      +b = Pc.Cost(d, z, [e, p, a, v3, v4], k, False{})
      +h1 = Li.lin([g, b, bd, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hd, {==}))
      +h2 = Li.lin([g, b, bd, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hd, {==}))
      mat.two(v3, Pc.Size.r(z), Pc.Size.o(z), 2n, b, b, g, bd, bv, m, hd, h2, h1, K.le.refl(Nat.add(2n, b)), hv)

# The four λ code shapes
# ----------------------

# the code of a λ that takes an argument
def arg.cost(p: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 8n), hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180()), m)):
  match p:
    case By.Know.at{+v}:
      +r = Pc.Size.r(z)
      +loc = By.Know.loc(r)
      +inner = {Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)} : Cd.Code}
      +b = Pc.Cost(Nv.Code.expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, inner), z, [e, By.Know.at{v}, a, loc, loc], k, False{})
      +p53 = Pc.Size.pick(z, Nu.n53(), Nu.n63(), Nu.n93())
      +p116 = Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180())
      +ih = expect.le(Cd.Quan.is_dead(q), loc, inner, z, e, By.Know.at{v}, a, loc, k, g, p53, 1n+r, m, open.bind.loc(q, z, me, rest, s, c, e, By.Know.at{v}, a, k, g, m, he, he7, go), K.le.refl(1n+r))
      Li.lin([g, b, m, v, r, p53, p116], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{Nu.n43()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, {==}, (ih, (hp, (arg.pick.nil(z), {==}))))
    case By.Know.nil{}:
      +r = Pc.Size.r(z)
      +loc = By.Know.loc(r)
      +inner = {Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)} : Cd.Code}
      +b = Pc.Cost(Nv.Code.expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, inner), z, [e, By.Know.nil{}, a, loc, loc], k, False{})
      +p53 = Pc.Size.pick(z, Nu.n53(), Nu.n63(), Nu.n93())
      +p116 = Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180())
      +ih = expect.le(Cd.Quan.is_dead(q), loc, inner, z, e, By.Know.nil{}, a, loc, k, g, p53, 1n+r, m, open.bind.loc(q, z, me, rest, s, c, e, By.Know.nil{}, a, k, g, m, he, he7, go), K.le.refl(1n+r))
      Li.lin([g, b, m, r, p53, p116], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nu.n43()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, {==}, (ih, (arg.pick.nil(z), {==})))
    case By.Know.list{+v3, +v4}:
      (hv3, hv4) = hp
      +p65 = Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97())
      +ph = Pc.Size.pick(z, 8n, 8n, 10n)
      +p116 = Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180())
      +inner = {Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)} : Cd.Code}
      +b = Pc.Cost(Nv.Code.expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, inner), z, [e, By.Know.list{v3, v4}, a, v3, v4], k, False{})
      +hi = open.bind(v4, q, z, me, rest, s, Cd.Atom.loc{4n}, Cd.Atom.loc{5n}, 7n, Cd.Atom.loc{6n}, c, [e, By.Know.list{v3, v4}, a, v3, v4], e, a, k, g, m, {==}, +x => +u => ((({==}, {==}), ({==}, {==})), ({==}, ({==}, {==}))), he, he7, hv4, go)
      +ih = expect.le(Cd.Quan.is_dead(q), v3, inner, z, e, By.Know.list{v3, v4}, a, v4, k, g, p65, ph, m, hi, hv3)
      Li.lin([g, b, ph, p65, m, p116], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{4n}}, {==}, (ih, (arg.pick.list(z), {==})))
    case By.Know.lab{}:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180()), m)), hp)
    case By.Know.imm{}:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180()), m)), hp)

# the code of a λ that takes the first part of a pair
def two.cost(p: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 8n), hp: Pc.Is.list(p, z), go: Go(Con{Nv.Pend.arg{t}, rest}, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256()), m)):
  match p:
    case By.Know.at{+v}:
      +r = Pc.Size.r(z)
      +loc = By.Know.loc(r)
      +ld = By.Know.load(r)
      +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
      +p164 = Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256())
      +v7 = {By.Know.list{ld, loc} : By.Know}
      +v8 = {By.Know.list{By.Know.lab{}, v7} : By.Know}
      +b = Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), z, [e, By.Know.at{v}, a, loc, loc, ld, ld, v7, v8], k, False{})
      +ih = bind.any(q, s, z, me, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{5n}, 9n, Cd.Atom.loc{8n}, c, [e, By.Know.at{v}, a, loc, loc, ld, ld, v7, v8], e, a, ld, v8, k, g, m, ((({==}, {==}), ({==}, {==})), ({==}, ({==}, {==}))), he, load.head(z), (lab.head(z), (load.head(z), loc.list(z))), he7, go)
      Li.lin([g, b, m, v, r, p29, p164], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{4n}}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{4n}}}}}}}}}}}}}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, {==}, (ih, (hp, (two.pick.nil(z), {==}))))
    case By.Know.nil{}:
      +r = Pc.Size.r(z)
      +loc = By.Know.loc(r)
      +ld = By.Know.load(r)
      +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
      +p164 = Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256())
      +v7 = {By.Know.list{ld, loc} : By.Know}
      +v8 = {By.Know.list{By.Know.lab{}, v7} : By.Know}
      +b = Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), z, [e, By.Know.nil{}, a, loc, loc, ld, ld, v7, v8], k, False{})
      +ih = bind.any(q, s, z, me, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{5n}, 9n, Cd.Atom.loc{8n}, c, [e, By.Know.nil{}, a, loc, loc, ld, ld, v7, v8], e, a, ld, v8, k, g, m, ((({==}, {==}), ({==}, {==})), ({==}, ({==}, {==}))), he, load.head(z), (lab.head(z), (load.head(z), loc.list(z))), he7, go)
      Li.lin([g, b, m, r, p29, p164], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{3n}}}}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{3n}}}}}}}}}}}}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, {==}, (ih, (two.pick.nil(z), {==})))
    case By.Know.list{+x, +u}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +r = Pc.Size.r(z)
      +ld = By.Know.load(r)
      +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
      +p164 = Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256())
      +v7 = {By.Know.list{ld, u} : By.Know}
      +v8 = {By.Know.list{By.Know.lab{}, v7} : By.Know}
      +ph = Pc.Size.pick(z, 8n, 8n, 10n)
      +b = Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), z, [e, By.Know.list{x, u}, a, x, u, ld, ld, v7, v8], k, False{})
      +ih = bind.any(q, s, z, me, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{5n}, 9n, Cd.Atom.loc{8n}, c, [e, By.Know.list{x, u}, a, x, u, ld, ld, v7, v8], e, a, ld, v8, k, g, m, ((({==}, {==}), ({==}, {==})), ({==}, ({==}, {==}))), he, load.head(z), (lab.head(z), (load.head(z), hu)), he7, go)
      Li.lin([g, b, m, By.Price(x, r), By.Price(u, r), r, p29, ph, p164], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{5n}}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.v{7n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{5n}}}}}}}}}}}}, Li.Ex.v{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{1n}}}}}}}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, z, hu), (two.pick.list(z), {==})))))
    case By.Know.lab{}:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256()), m)), hp)
    case By.Know.imm{}:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256()), m)), hp)

# the code of a λ that takes a field of a constructor
def field.cost(+p: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 8n), hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()), m)):
  open.bind(p, q, z, me, rest, s, Nv.Atom.p(), Cd.Atom.loc{3n}, 5n, Cd.Atom.loc{4n}, c, [e, p, a], e, a, k, g, m, {==}, +x => +u => ((({==}, {==}), ({==}, {==})), ({==}, ({==}, {==}))), he, he7, hp, go)

def two.head(z: Pc.Size) -> Head(By.Know.at{2n}, z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def near.go(q: Bk.Quan, +z: Pc.Size, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +g: Nat, +m: Nat, h1: Le(Nat.add(g, Pc.Cost(Nv.Lam.bind(None{}, q, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), z, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})), Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), m)), h2: Le(Nat.add(g, 2n), Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), m))) ->
  Le(Nat.add(g, Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z)), Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), m)):
  match q:
    case Bk.Quan.Q0{}:
      Kt.with.max(g, Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), z, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{}), 2n, Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), m), h1, h2)
    case Bk.Quan.Q1{}:
      Kt.with.max(g, 2n, Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), z, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{}), Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), m), h2, h1)
    case Bk.Quan.Q2{}:
      Kt.with.max(g, 2n, Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), z, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{}), Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), m), h2, h1)

# the code of a λ with the list that the function made
def near.cost(+q: Bk.Quan, +z: Pc.Size, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 8n), go: Go(Nil{}, None{}, s, c, By.Know.nil{}, 2n, g, m, z)) ->
  Le(Nat.add(g, Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z)), Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), m)):
  +b = Pc.Cost(Nv.Lam.bind(None{}, q, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), z, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
  +p29 = Pc.Size.pick(z, Nu.n29(), Nu.n31(), Nu.n37())
  +p35 = Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43())
  +ih = bind.any(q, s, z, None{}, Nil{}, Cd.Atom.loc{5n}, 7n, Cd.Atom.loc{6n}, c, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], e, By.Know.nil{}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, ((({==}, {==}), ({==}, {==})), ({==}, ({==}, {==}))), he, two.head(z), {==}, he7, go)
  +h1 = Li.lin([g, b, p29, m, p35], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{4n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{6n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}, {==}, (ih, (near.pick(z), {==})))
  +h2 = Li.lin([g, b, p29, m, p35], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{4n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{6n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}, {==}, (ih, (near.pick(z), {==})))
  near.go(q, z, s, c, t, e, g, m, h1, h2)

# From the claim of the body
# --------------------------

def charge.tail(s: List<&2, Bool>) -> Le(Pc.Charge(Nv.Mask.tail(s)), Pc.Charge(s)):
  match s:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, +r}}:
      +l = Pc.Len(r)
      Li.lin([l], Nil{}, Li.Ex.by{Nu.n256(), Li.Ex.v{0n}}, Li.Ex.by{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})

def pay.more(path: Bool, +n: Nat, z: Pc.Size) -> {Pc.Path.pay(path, 1n+n, z) == Nat.add(Pc.Path.pay(path, 1n, z), Pc.Path.pay(path, n, z)) : Nat}:
  match path z:
    case False{} _:
      {==}
    case True{} Pc.Size.small{}:
      Li.mul.add.r(Nu.n278(), 1n, n)
    case True{} Pc.Size.mid{}:
      Li.mul.add.r(Nu.n273(), 1n, n)
    case True{} Pc.Size.large{}:
      Li.mul.add.r(12n, 1n, n)

def place.of(rest: List<&2, Nv.Pend>, me: Pc.Me(), +path: Bool, +s: List<&2, Bool>, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +z: Pc.Size, he: Pc.Is.env(s, e, z), hp: Pc.Is.list(p, z), ha: Le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)), hk: Le(k, 6n)) ->
  Pc.Place(rest, me, path, s, e, p, a, k, False{}, z):
  match rest me:
    case Nil{} None{}:
      (he, hk)
    case Nil{} Some{_}:
      ((he, hp), ((ha, hk), {==}))
    case Con{_, _} None{}:
      ((he, hp), ((ha, hk), {==}))
    case Con{_, _} Some{_}:
      ((he, hp), ((ha, hk), {==}))

# what stands beside the code of the body, and what both may cost
def Beside(+rest: List<&2, Nv.Pend>, path: Bool, +n: Nat, +s: List<&2, Bool>, +z: Pc.Size) -> Nat:
  Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, n, z), Pc.Fields.pay(rest, z)), Pc.Charge(s)))

def go.of(+rest: List<&2, Nv.Pend>, +me: Pc.Me(), +path: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +a: By.Know, +k: Nat, +ha: Le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)), +hk: Le(k, 6n), kid: Pc.Claim(rest, me, path, n, s, c, w, z)) ->
  Go(rest, me, s, c, a, k, Beside(rest, path, n, s, z), Nat.add(w, Pc.Pot(rest, me, path, s, z)), z):
  +e2 => +p2 => he2 => hp2 =>
    +x = Pc.Path.pay(path, n, z)
    +y = Pc.Fields.pay(rest, z)
    +u = Pc.Charge(s)
    +v = Pc.Cost(c, z, Pc.Env.of(rest, me, e2, p2, a), k, False{})
    +m = Pc.Pot(rest, me, path, s, z)
    Li.lin([x, y, v, u, w, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, {==}, (kid(e2, p2, a, k, False{}, place.of(rest, me, path, s, e2, p2, a, k, z, he2, hp2, ha, hk)), {==}))

def claim.at(z: Pc.Size, -ds: List<&2, Nv.Pend>, -me: Pc.Me(), -path: Bool, -n: Nat, -s: List<&2, Bool>, -c: Cd.Code, -w: Nat, h: Pc.Claims(ds, me, path, n, s, c, w)) -> Pc.Claim(ds, me, path, n, s, c, w, z):
  match z:
    case Pc.Size.small{}:
      (x, _) = h
      x
    case Pc.Size.mid{}:
      (_, y) = h
      (x, _) = y
      x
    case Pc.Size.large{}:
      (_, y) = h
      (_, x) = y
      x

def or.left(a: Bool, h: Pc.Ok(Bool.or(a, False{}))) -> Pc.Ok(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def sum.arg.nil(s: List<&2, Bool>, z: Pc.Size, +t: Bool) ->
  Le(Nat.add(Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180()), Nat.add(Pc.Pot(Nil{}, None{}, False{}, s, z), 0n)), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.arg{t}, Nil{}}, None{}, False{}, Nv.Mask.tail(s), z))):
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

def sum.arg(rest: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, +s: List<&2, Bool>, z: Pc.Size, +t: Bool, ok: Pc.Ok(Pc.Args.ok(rest)), tree: Pc.Ok(Ws.Path.ok(path, me))) ->
  Le(Nat.add(Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180()), Nat.add(Pc.Pot(rest, me, path, s, z), Pc.Path.pay(path, 1n, z))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s), z))):
  match rest me path z:
    case Nil{} None{} False{} +z0:
      sum.arg.nil(s, z0, t)
    case Nil{} None{} True{} +z0:
      K.ff(Le(Nat.add(Pc.Size.pick(z0, Nu.n116(), Nu.n132(), Nu.n180()), Nat.add(Pc.Pot(Nil{}, None{}, True{}, s, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.arg{t}, Nil{}}, None{}, True{}, Nv.Mask.tail(s), z0))), tree)
    case Nil{} Some{_} False{} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} False{} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} False{} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} True{} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} True{} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} True{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ False{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ False{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ False{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{+x}, +r} None{} True{} +z0:
      K.ff(Le(Nat.add(Pc.Size.pick(z0, Nu.n116(), Nu.n132(), Nu.n180()), Nat.add(Pc.Pot(Con{Nv.Pend.arg{x}, r}, None{}, True{}, s, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{x}, r}}, None{}, True{}, Nv.Mask.tail(s), z0))), tree)
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.two{+x}, +r} +me0 +p0 +z0:
      K.ff(Le(Nat.add(Pc.Size.pick(z0, Nu.n116(), Nu.n132(), Nu.n180()), Nat.add(Pc.Pot(Con{Nv.Pend.two{x}, r}, me0, p0, s, z0), Pc.Path.pay(p0, 1n, z0))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.two{x}, r}}, me0, p0, Nv.Mask.tail(s), z0))), ok)
    case Con{Nv.Pend.field{+x}, +r} +me0 +p0 +z0:
      K.ff(Le(Nat.add(Pc.Size.pick(z0, Nu.n116(), Nu.n132(), Nu.n180()), Nat.add(Pc.Pot(Con{Nv.Pend.field{x}, r}, me0, p0, s, z0), Pc.Path.pay(p0, 1n, z0))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.field{x}, r}}, me0, p0, Nv.Mask.tail(s), z0))), ok)
    case Con{Nv.Pend.fields{+n, +x}, +r} +me0 +p0 +z0:
      K.ff(Le(Nat.add(Pc.Size.pick(z0, Nu.n116(), Nu.n132(), Nu.n180()), Nat.add(Pc.Pot(Con{Nv.Pend.fields{n, x}, r}, me0, p0, s, z0), Pc.Path.pay(p0, 1n, z0))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.fields{n, x}, r}}, me0, p0, Nv.Mask.tail(s), z0))), ok)

def sum.two.go(path: Bool, ts: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +s: List<&2, Bool>, +t: Bool, +rest: List<&2, Nv.Pend>) ->
  Le(Nat.add(Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256()), Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z), Pc.Path.pay(path, 1n, z))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, ts, z))):
  match path ts z:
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

def sum.field(path: Bool, z: Pc.Size, -s: List<&2, Bool>, +me: Pc.Me(), +t: Bool, +u: Bool, +f: Nat, +rest: List<&2, Nv.Pend>) ->
  Le(Nat.add(Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97()), Nat.add(Pc.Pot(Con{Nv.Pend.fields{f, u}, rest}, me, path, s, z), Pc.Path.pay(path, 1n, z))), Nat.add(Nu.n512(), Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, u}, rest}}, me, path, Nv.Mask.tail(s), z))):
  match path z:
    case False{} Pc.Size.small{}:
      {==}
    case False{} Pc.Size.mid{}:
      {==}
    case False{} Pc.Size.large{}:
      {==}
    case True{} Pc.Size.small{}:
      {==}
    case True{} Pc.Size.mid{}:
      {==}
    case True{} Pc.Size.large{}:
      {==}

def sum.near(s: List<&2, Bool>, z: Pc.Size) -> Le(Nat.add(Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43()), Pc.Pot(Nil{}, None{}, False{}, s, z)), Nat.add(Nu.n512(), Fu.Near.pot(Nv.Mask.tail(s), z))):
  match s z:
    case Nil{} Pc.Size.small{}:
      {==}
    case Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} Pc.Size.large{}:
      {==}
    case Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Con{_, Con{_, _}} Pc.Size.large{}:
      {==}

# combining a λ code cost bound with the potential step
def step.of(+path: Bool, +n: Nat, +s: List<&2, Bool>, +w: Nat, +z: Pc.Size, +f: Nat, +v: Nat, +d: Nat, +r0: Nat, +r1: Nat, +cost: Le(Nat.add(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, n, z), f), Pc.Charge(s))), v), Nat.add(d, Nat.add(w, r0))), sum: Le(Nat.add(d, Nat.add(r0, Pc.Path.pay(path, 1n, z))), Nat.add(Nu.n512(), r1))) ->
  Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), f), Nat.add(v, Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(Nu.n512(), w), r1)):
  +one = Pc.Path.pay(path, 1n, z)
  +x = Pc.Path.pay(path, n, z)
  +u = Pc.Charge(s)
  +t0 = Pc.Charge(Nv.Mask.tail(s))
  %Equal.sym(Nat, Pc.Path.pay(path, 1n+n, z), Nat.add(one, x), pay.more(path, n, z)) : Le(Nat.add(Nu.n320(), Nat.add(Nat.add(_, f), Nat.add(v, t0))), Nat.add(Nat.add(Nu.n512(), w), r1))
  Li.lin([x, f, u, v, d, w, r0, one, r1, t0], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.k{Nu.n512()}, Li.Ex.v{8n}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n512()}, Li.Ex.v{5n}}, Li.Ex.v{8n}}, {==}, (cost, (sum, (charge.tail(s), {==}))))

def arg.of(+me: Pc.Me(), +path: Bool, +n: Nat, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +ok: Pc.Ok(Pc.Args.ok(rest)), tree: Pc.Ok(Ws.Path.ok(path, me)), h: K.P2(K.P2(Pc.Is.env(Nv.Mask.tail(s), e, z), Pc.Is.list(p, z)), K.P2(K.P2(Le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)), Le(k, 6n)), {late == False{} : Bool})), kid: Pc.Claim(rest, me, path, n, s, c, w, z)) ->
  Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, late), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(Nu.n512(), w), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s), z))):
  (h1, h2) = h
  (he0, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +he = he0
  +v = Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, False{})
  +g = Beside(rest, path, n, s, z)
  +r0 = Pc.Pot(rest, me, path, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s), z)
  +d = Pc.Size.pick(z, Nu.n116(), Nu.n132(), Nu.n180())
  +cost = arg.cost(p, q, z, me, rest, s, c, t, e, a, k, g, Nat.add(w, r0), he, list.seven(e, z, env.list(Nv.Mask.tail(s), e, z, he)), hp, go.of(rest, me, path, n, s, c, w, z, a, k, ha, hk, kid))
  %Equal.sym(Bool, late, False{}, hl) : Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, _), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(Nu.n512(), w), r1))
  +f = Pc.Fields.pay(rest, z)
  +sum = sum.arg(rest, me, path, s, z, t, ok, tree)
  +one = Pc.Path.pay(path, 1n, z)
  +x = Pc.Path.pay(path, n, z)
  +u = Pc.Charge(s)
  +t0 = Pc.Charge(Nv.Mask.tail(s))
  %Equal.sym(Nat, Pc.Path.pay(path, 1n+n, z), Nat.add(one, x), pay.more(path, n, z)) : Le(Nat.add(Nu.n320(), Nat.add(Nat.add(_, 0n), Nat.add(v, t0))), Nat.add(Nat.add(Nu.n512(), w), r1))
  Li.lin([x, f, u, v, d, w, r0, one, r1, t0], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.k{Nu.n512()}, Li.Ex.v{8n}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n512()}, Li.Ex.v{5n}}, Li.Ex.v{8n}}, {==}, (cost, (sum, (charge.tail(s), {==}))))

def two.of(+me: Pc.Me(), +path: Bool, +n: Nat, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, h: K.P2(K.P2(Pc.Is.env(Nv.Mask.tail(s), e, z), Pc.Is.list(p, z)), K.P2(K.P2(Le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)), Le(k, 6n)), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, path, n, s, c, w, z)) ->
  Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, late), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(Nu.n512(), w), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.tail(s), z))):
  (h1, h2) = h
  (he0, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +he = he0
  +v = Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.tail(s), z)
  +d = Pc.Size.pick(z, Nu.n164(), Nu.n187(), Nu.n256())
  +cost = two.cost(p, q, z, me, rest, s, c, t, e, a, k, Beside(Con{Nv.Pend.arg{t}, rest}, path, n, s, z), Nat.add(w, r0), he, list.seven(e, z, env.list(Nv.Mask.tail(s), e, z, he)), hp, go.of(Con{Nv.Pend.arg{t}, rest}, me, path, n, s, c, w, z, a, k, ha, hk, kid))
  %Equal.sym(Bool, late, False{}, hl) : Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, _), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(Nu.n512(), w), r1))
  step.of(path, n, s, w, z, 0n, v, d, r0, r1, cost, sum.two.go(path, Nv.Mask.tail(s), z, me, s, t, rest))

def field.of(+me: Pc.Me(), +path: Bool, +n: Nat, +q: Bk.Quan, +t: Bool, +f: Nat, +j: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, h: K.P2(K.P2(Pc.Is.env(Nv.Mask.tail(s), e, z), Pc.Is.list(p, z)), K.P2(K.P2(Le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)), Le(k, 6n)), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.fields{f, j}, rest}, me, path, n, s, c, w, z)) ->
  Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), Pc.Fields.all(f, z)), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), z, [e, p, a], k, late), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(Nu.n512(), w), Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, me, path, Nv.Mask.tail(s), z))):
  (h1, h2) = h
  (he0, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +he = he0
  +v = Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.fields{f, j}, rest}, me, path, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, me, path, Nv.Mask.tail(s), z)
  +d = Pc.Size.pick(z, Nu.n65(), Nu.n73(), Nu.n97())
  +cost = field.cost(p, q, z, me, Con{Nv.Pend.fields{f, j}, rest}, s, c, t, e, a, k, Beside(Con{Nv.Pend.fields{f, j}, rest}, path, n, s, z), Nat.add(w, r0), he, list.seven(e, z, env.list(Nv.Mask.tail(s), e, z, he)), hp, go.of(Con{Nv.Pend.fields{f, j}, rest}, me, path, n, s, c, w, z, a, k, ha, hk, kid))
  %Equal.sym(Bool, late, False{}, hl) : Le(Nat.add(Nu.n320(), Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), Pc.Fields.all(f, z)), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), z, [e, p, a], k, _), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(Nu.n512(), w), r1))
  step.of(path, n, s, w, z, Pc.Fields.all(f, z), v, d, r0, r1, cost, sum.field(path, z, s, me, t, j, f, rest))

def nil.seven(z: Pc.Size) -> Le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n):
  {==}

def near.of(+n: Nat, +q: Bk.Quan, +t: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, kid: Pc.Claim(Nil{}, None{}, False{}, n, s, c, w, z)) -> Fu.Body(Nv.Mask.tail(s), Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), Nat.add(Nu.n512(), w), z):
  +y => +hy =>
    +v = Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), y, z)
    +u = Pc.Charge(s)
    +t0 = Pc.Charge(Nv.Mask.tail(s))
    +d = Pc.Size.pick(z, Nu.n35(), Nu.n37(), Nu.n43())
    +r0 = Pc.Pot(Nil{}, None{}, False{}, s, z)
    +r1 = Fu.Near.pot(Nv.Mask.tail(s), z)
    Li.lin([u, v, d, w, r0, r1, t0], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n512()}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n512()}, Li.Ex.v{3n}}, Li.Ex.v{5n}}, {==}, (near.cost(q, z, s, c, t, y, Beside(Nil{}, False{}, n, s, z), Nat.add(w, r0), hy, list.seven(y, z, env.list(Nv.Mask.tail(s), y, z, hy)), go.of(Nil{}, None{}, False{}, n, s, c, w, z, By.Know.nil{}, 2n, nil.seven(z), {==}, kid)), (sum.near(s, z), (charge.tail(s), {==}))))

# The law
# -------

def lam.of(ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, +z: Pc.Size, +n: Nat, +q: Bk.Quan, +raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +r0: Cd.Code, +a0: Cd.Code, +sp: Nv.Spine, +w: Nat, +m: Nat, pends: Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Field.ok(m, ds))), +tree: Pc.Ok(Ws.Path.ok(path, me)),
  body: Pc.Claims(Nv.Lam.rest(Nv.Pend.some(ds)), me, path, n, s, c, w)) ->
  Pc.Claim(ds, me, path, 1n+n, Pc.Out.needs(Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(Nu.n512(), w), z):
  match ds me path:
    case Nil{} None{} False{}:
      (k1, k0) = body
      (k2, k3) = k0
      Fu.value(raw, z, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(None{}, q, [Nv.Pend.arg{False{}}], s, c), Nat.add(Nu.n512(), w),
        (near.of(n, q, False{}, s, c, w, Pc.Size.small{}, k1), (near.of(n, q, False{}, s, c, w, Pc.Size.mid{}, k2), near.of(n, q, False{}, s, c, w, Pc.Size.large{}, k3))))
    case Nil{} None{} True{}:
      Empty.absurd(Pc.Claim(Nil{}, None{}, True{}, 1n+n, Pc.Out.needs(Nv.Lam.out(None{}, Nil{}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(None{}, Nil{}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(Nu.n512(), w), z), K.ff(Empty, tree))
    case Nil{} Some{+k0} +path0:
      Fu.tree(raw, z, path0, k0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(Some{k0}, q, [Nv.Pend.arg{False{}}], s, c), Nat.add(Nu.n512(), w),
        +e => +p => +a => +k => +late => h => arg.of(Some{k0}, path0, n, q, False{}, Nil{}, s, c, w, z, e, p, a, k, late, {==}, tree, h, claim.at(z, Nil{}, Some{k0}, path0, n, s, c, w, body)))
    case Con{Nv.Pend.arg{+t}, +rest} +me0 +path0:
      +ok = {or.left(Pc.Args.ok(rest), pends) : Pc.Ok(Pc.Args.ok(rest))}
      Fu.wait(raw, z, path0, Nv.Pend.arg{t}, rest, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, Con{Nv.Pend.arg{t}, rest}, s, c), Nat.add(Nu.n512(), w),
        +e => +p => +a => +k => +late => h => arg.of(me0, path0, n, q, t, rest, s, c, w, z, e, p, a, k, late, ok, tree, h, claim.at(z, rest, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.two{+t}, +rest} +me0 +path0:
      Fu.wait(raw, z, path0, Nv.Pend.two{t}, rest, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, Con{Nv.Pend.two{t}, rest}, s, c), Nat.add(Nu.n512(), w),
        +e => +p => +a => +k => +late => h => two.of(me0, path0, n, q, t, rest, s, c, w, z, e, p, a, k, late, h, claim.at(z, Con{Nv.Pend.arg{t}, rest}, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.fields{+f, +j}, +rest}} +me0 +path0:
      Fu.wait(raw, z, path0, Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), Nat.add(Nu.n512(), w),
        +e => +p => +a => +k => +late => h => field.of(me0, path0, n, q, t, f, j, rest, s, c, w, z, e, p, a, k, late, h, claim.at(z, Con{Nv.Pend.fields{f, j}, rest}, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.fields{+f, +j}, +rest} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.fields{f, j}, rest}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.fields{f, j}, rest}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.fields{f, j}, rest}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(Nu.n512(), w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Nil{}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Nil{}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Nil{}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Nil{}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(Nu.n512(), w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.arg{+u}, +rest}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.arg{u}, rest}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.arg{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.arg{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(Nu.n512(), w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.two{+u}, +rest}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.two{u}, rest}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.two{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.two{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(Nu.n512(), w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.field{+u}, +rest}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.field{u}, rest}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.field{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.field{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(Nu.n512(), w), z), K.ff(Empty, pends))

def Ws.lam(z, ds, me, path, n, q, raw, b, w, m, pends, tree, least, body):
  match b:
    case Nv.Out{+s, +c, +r0, +a0, +sp}:
      lam.of(ds, me, path, z, n, q, raw, s, c, r0, a0, sp, w, m, pends, tree, body)

# flat: a λ costs no more than it may
# ===================================

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kt
import ./weight_fun.bend as Fu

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

# what the code c costs behind the λ, with any environment list and any pending list
def Go(+rest: List<&2, Nv.Pend>, +me: Pc.Me(), +s: List<&2, Bool>, +c: Cd.Code, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +z: Pc.Size) -> Type:
  @+e2: By.Know -> @+p2: By.Know -> Pc.Is.env(s, e2, z) -> Pc.Is.list(p2, z) -> Le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, e2, p2, a), k, False{})), m)

# x is a word of a list
def Head(x: By.Know, +z: Pc.Size) -> Data:
  Le(By.Price(x, Pc.Size.r(z)), Pc.Size.pick(z, 8n, 8n, 10n))

def bind.field(q: Bk.Quan, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +v3: By.Know, +v4: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(v3, z), hu: Pc.Is.list(v4, z), he7: Le(By.Price(e, Pc.Size.r(z)), 7n), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), z, [e, p, a, v3, v4], k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, 28n, 30n, 36n), Nat.mul(2n, By.Price(v3, Pc.Size.r(z)))), m)):
  match q s z:
    case Bk.Quan.Q0{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : Le(Nat.add(g, _), m); go(e, v4, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))

def bind.arg(q: Bk.Quan, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +v3: By.Know, +v4: By.Know, +v5: By.Know, +v6: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(v5, z), hu: Pc.Is.list(v6, z), he7: Le(By.Price(e, Pc.Size.r(z)), 7n), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), z, [e, p, a, v3, v4, v5, v6], k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, 28n, 30n, 36n), Nat.mul(2n, By.Price(v5, Pc.Size.r(z)))), m)):
  match q s z:
    case Bk.Quan.Q0{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : Le(Nat.add(g, _), m); go(e, v6, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))

def bind.two(q: Bk.Quan, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +v3: By.Know, +v4: By.Know, +v5: By.Know, +v6: By.Know, +v7: By.Know, +v8: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(v5, z), hu: Pc.Is.list(v8, z), he7: Le(By.Price(e, Pc.Size.r(z)), 7n), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, rest, Cd.Atom.loc{8n}, c), z, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, 28n, 30n, 36n), Nat.mul(2n, By.Price(v5, Pc.Size.r(z)))), m)):
  match q s z:
    case Bk.Quan.Q0{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, he, hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.small{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.mid{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : Le(Nat.add(g, _), m); go(e, v8, env.list(s0, e, Pc.Size.large{}, he), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : Le(Nat.add(g, _), m); go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : Le(Nat.add(g, y), m)}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))

# a list in the environment takes 7 bytes at most
def list.seven(x: By.Know, z: Pc.Size, h: Pc.Is.list(x, z)) -> Le(By.Price(x, Pc.Size.r(z)), 7n):
  match x z:
    case By.Know.at{_} Pc.Size.small{}:
      h
    case By.Know.at{_} Pc.Size.mid{}:
      h
    case By.Know.at{_} Pc.Size.large{}:
      h
    case By.Know.list{+a, +b} Pc.Size.small{}:
      {==}
    case By.Know.list{+a, +b} Pc.Size.mid{}:
      {==}
    case By.Know.list{+a, +b} Pc.Size.large{}:
      {==}
    case By.Know.nil{} Pc.Size.small{}:
      {==}
    case By.Know.nil{} Pc.Size.mid{}:
      {==}
    case By.Know.nil{} Pc.Size.large{}:
      {==}
    case By.Know.lab{} +z0:
      K.ff(Le(By.Price(By.Know.lab{}, Pc.Size.r(z0)), 7n), h)
    case By.Know.imm{} +z0:
      K.ff(Le(By.Price(By.Know.imm{}, Pc.Size.r(z0)), 7n), h)

# the code of a λ that takes an argument
def arg.cost(p: By.Know, q: Bk.Quan, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 7n), hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 112n, 128n, 176n), m)):
  match p q z:
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Kt.with.max(g, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), 2n, Nat.add(112n, m), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Kt.with.max(g, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), 2n, Nat.add(112n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Kt.with.max(g, b, 2n, Nat.add(112n, m), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Kt.with.max(g, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), 2n, Nat.add(128n, m), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Kt.with.max(g, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), 2n, Nat.add(128n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Kt.with.max(g, b, 2n, Nat.add(128n, m), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Kt.with.max(g, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), 2n, Nat.add(176n, m), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Kt.with.max(g, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), 2n, Nat.add(176n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Kt.with.max(g, b, 2n, Nat.add(176n, m), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(112n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), Nat.add(112n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Kt.with.max(g, 2n, b, Nat.add(112n, m), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(128n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), Nat.add(128n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Kt.with.max(g, 2n, b, Nat.add(128n, m), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(176n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), Nat.add(176n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Kt.with.max(g, 2n, b, Nat.add(176n, m), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(112n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), Nat.add(112n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Kt.with.max(g, 2n, b, Nat.add(112n, m), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(128n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), Nat.add(128n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Kt.with.max(g, 2n, b, Nat.add(128n, m), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(176n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, 7n), b))), Nat.add(176n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Kt.with.max(g, 2n, b, Nat.add(176n, m), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{176n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.lab{} +q0 +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), hp)
    case By.Know.imm{} +q0 +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), hp)
    case By.Know.list{By.Know.lab{}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.lab{}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.lab{}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.lab{}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.at{+f1}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.at{f1}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.at{+f1}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.at{f1}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.nil{}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.nil{}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.nil{}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.nil{}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.imm{}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.imm{}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)
    case By.Know.list{By.Know.imm{}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.imm{}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 112n, 128n, 176n), m)), no)

# the code of a λ that takes the first part of a pair
def two.cost(p: By.Know, q: Bk.Quan, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 7n), hp: Pc.Is.list(p, z), go: Go(Con{Nv.Pend.arg{t}, rest}, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 160n, 183n, 252n), m)):
  match p q z:
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, 6n)), m))}
      Li.lin([g, b, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{160n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, 7n)), m))}
      Li.lin([g, b, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{183n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, 10n)), m))}
      Li.lin([g, b, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{252n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.lab{} +q0 +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.two{t}, rest}, s, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 160n, 183n, 252n), m)), hp)
    case By.Know.imm{} +q0 +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.two{t}, rest}, s, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 160n, 183n, 252n), m)), hp)

# the code of a λ that takes a field of a constructor
def field.cost(p: By.Know, q: Bk.Quan, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 7n), hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 62n, 70n, 94n), m)):
  match p q z:
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.small{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.large{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.small{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.large{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.small{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, Nat.mul(2n, By.Price(x, 1n))), m))}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{62n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, Nat.mul(2n, By.Price(x, 2n))), m))}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{70n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m))}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.large{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, Nat.mul(2n, By.Price(x, 5n))), m))}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{94n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.lab{} +q0 +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.field{t}, rest}, s, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 62n, 70n, 94n), m)), hp)
    case By.Know.imm{} +q0 +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.field{t}, rest}, s, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 62n, 70n, 94n), m)), hp)

# the code of a λ with the list that the function made
def near.cost(q: Bk.Quan, z: Pc.Size, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: Le(By.Price(e, Pc.Size.r(z)), 7n), go: Go(Nil{}, None{}, s, c, By.Know.nil{}, 2n, g, m, z)) ->
  Le(Nat.add(g, Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z)), Nat.add(Pc.Size.pick(z, 34n, 36n, 42n), m)):
  match q z:
    case Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, 4n), m))}
      Kt.with.max(g, b, 2n, Nat.add(34n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{34n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{34n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, 4n), m))}
      Kt.with.max(g, b, 2n, Nat.add(36n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, 4n), m))}
      Kt.with.max(g, b, 2n, Nat.add(42n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, 4n), m))}
      Kt.with.max(g, 2n, b, Nat.add(34n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{34n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{34n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, 4n), m))}
      Kt.with.max(g, 2n, b, Nat.add(36n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, 4n), m))}
      Kt.with.max(g, 2n, b, Nat.add(42n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(28n, 4n), m))}
      Kt.with.max(g, 2n, b, Nat.add(34n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{34n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{34n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(30n, 4n), m))}
      Kt.with.max(g, 2n, b, Nat.add(36n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : Le(Nat.add(g, b), Nat.add(Nat.add(36n, 4n), m))}
      Kt.with.max(g, 2n, b, Nat.add(42n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{36n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.v{2n}}, {==}, (ih, {==})))


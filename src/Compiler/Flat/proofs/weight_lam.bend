# flat: a λ costs no more than it may
# ===================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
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
  @+e2: By.Know -> @+p2: By.Know -> Pc.Is.env(s, e2, z) -> Pc.Is.list(p2, z) -> {Nat.is_le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, e2, p2, a), k, False{})), m) == True{} : Bool}

# x is a word of a list
def Head(x: By.Know, +z: Pc.Size) -> Data:
  {Nat.is_le(By.Price(x, Pc.Size.r(z)), Pc.Size.pick(z, 8n, 8n, 10n)) == True{} : Bool}

def bind.field(q: Bk.Quan, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +v3: By.Know, +v4: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(v3, z), hu: Pc.Is.list(v4, z), he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, go: Go(rest, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), z, [e, p, a, v3, v4], k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, 29n, 31n, 37n), Nat.mul(2n, By.Price(v3, Pc.Size.r(z)))), m)) == True{} : Bool}:
  match q s z:
    case Bk.Quan.Q0{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v4, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v4, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.small{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v3, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v3, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v3, e}, v4, a), k, False{}), enter(rest, me, Cd.Atom.loc{5n}, Cd.Atom.loc{4n}, c, Pc.Size.large{}, [e, p, a, v3, v4, By.Know.list{v3, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v3, e}, v4, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v3, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))

def bind.arg(q: Bk.Quan, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +v3: By.Know, +v4: By.Know, +v5: By.Know, +v6: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(v5, z), hu: Pc.Is.list(v6, z), he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, go: Go(rest, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), z, [e, p, a, v3, v4, v5, v6], k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, 29n, 31n, 37n), Nat.mul(2n, By.Price(v5, Pc.Size.r(z)))), m)) == True{} : Bool}:
  match q s z:
    case Bk.Quan.Q0{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v6, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v6, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v6, a), k, False{}), enter(rest, me, Cd.Atom.loc{7n}, Cd.Atom.loc{6n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v6, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))

def bind.two(q: Bk.Quan, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +v3: By.Know, +v4: By.Know, +v5: By.Know, +v6: By.Know, +v7: By.Know, +v8: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.tail(s), e, z), +hx: Head(v5, z), hu: Pc.Is.list(v8, z), he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, go: Go(rest, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, rest, Cd.Atom.loc{8n}, c), z, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})), Nat.add(Nat.add(Pc.Size.pick(z, 29n, 31n, 37n), Nat.mul(2n, By.Price(v5, Pc.Size.r(z)))), m)) == True{} : Bool}:
  match q s z:
    case Bk.Quan.Q0{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q0{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q1{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Nil{} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Nil{} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, he, hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.small{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.mid{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{False{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, e, v8, a), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(e, v8, env.list(s0, e, Pc.Size.large{}, he), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.small{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.small{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.small{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.small{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 1n), By.Price(v5, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.mid{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.mid{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.mid{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.mid{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 2n), By.Price(v5, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))
    case Bk.Quan.Q2{} Con{True{}, +s0} Pc.Size.large{}:
      +y = Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, Pc.Size.large{}, Pc.Env.of(rest, me, By.Know.list{v5, e}, v8, a), k, False{}), enter(rest, me, Cd.Atom.loc{9n}, Cd.Atom.loc{8n}, c, Pc.Size.large{}, [e, p, a, v3, v4, v5, v6, v7, v8, By.Know.list{v5, e}], k, False{})) : {Nat.is_le(Nat.add(g, _), m) == True{} : Bool}; go(By.Know.list{v5, e}, v8, (hx, env.list(s0, e, Pc.Size.large{}, he)), hu)) : {Nat.is_le(Nat.add(g, y), m) == True{} : Bool}}
      Li.lin([g, y, m, By.Price(e, 5n), By.Price(v5, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, (ih, (he7, {==})))

# a list in the environment takes 7 bytes at most
def list.seven(x: By.Know, z: Pc.Size, h: Pc.Is.list(x, z)) -> {Nat.is_le(By.Price(x, Pc.Size.r(z)), 8n) == True{} : Bool}:
  match x z:
    case By.Know.at{+w} Pc.Size.small{}:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.at{+w} Pc.Size.mid{}:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.at{+w} Pc.Size.large{}:
      K.le.trans(w, 7n, 8n, h, {==})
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
      K.ff({Nat.is_le(By.Price(By.Know.lab{}, Pc.Size.r(z0)), 8n) == True{} : Bool}, h)
    case By.Know.imm{} +z0:
      K.ff({Nat.is_le(By.Price(By.Know.imm{}, Pc.Size.r(z0)), 8n) == True{} : Bool}, h)

# the code of a λ that takes an argument
def arg.cost(p: By.Know, q: Bk.Quan, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 116n, 132n, 180n), m)) == True{} : Bool}:
  match p q z:
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), 2n, Nat.add(116n, m), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), 2n, Nat.add(116n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, b, 2n, Nat.add(116n, m), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), 2n, Nat.add(132n, m), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), 2n, Nat.add(132n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, b, 2n, Nat.add(132n, m), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), 2n, Nat.add(180n, m), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), 2n, Nat.add(180n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, b, 2n, Nat.add(180n, m), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q0{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(116n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), Nat.add(116n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(116n, m), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(132n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), Nat.add(132n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(132n, m), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(180n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), Nat.add(180n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(180n, m), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q1{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(116n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(16n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), Nat.add(116n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(116n, m), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.small{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{116n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(132n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(20n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), Nat.add(132n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(132n, m), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{8n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.mid{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{132n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.at{v}}, a, By.Know.lab{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, v), b))), Nat.add(180n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==}))))
    case By.Know.list{By.Know.lab{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.nil{}}, a, By.Know.lab{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, Nat.add(32n, Nat.add(0n, Nat.add(Nat.mul(2n, 8n), b))), Nat.add(180n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.lab{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.lab{}, By.Know.list{x, u}}, a, By.Know.lab{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(180n, m), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))), Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (hf0, ht0) = hp
      +hf = hf0
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.at{v}}, a, By.Know.at{f1}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hf, (ht, {==}))))
    case By.Know.list{By.Know.at{+f1}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      (hf0, _) = hp
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.nil{}}, a, By.Know.at{f1}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.at{+f1}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (hf0, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +hf = hf0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.at{f1}, By.Know.list{x, u}}, a, By.Know.at{f1}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.k{10n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hf, (hx, {==}))))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.at{v}}, a, By.Know.list{f1, f2}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.nil{}}, a, By.Know.list{f1, f2}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.list{f1, f2}, By.Know.list{x, u}}, a, By.Know.list{f1, f2}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.at{v}}, a, By.Know.nil{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.nil{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.nil{}}, a, By.Know.nil{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.nil{}, By.Know.list{x, u}}, a, By.Know.nil{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.at{+v}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht0) = hp
      +ht = ht0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.at{v}}, a, By.Know.imm{}, By.Know.at{v}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, (ht, {==})))
    case By.Know.list{By.Know.imm{}, By.Know.nil{}} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.nil{}}, a, By.Know.imm{}, By.Know.nil{}, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, By.Know.list{+x, +u}} Bk.Quan.Q2{} Pc.Size.large{}:
      (_, ht) = hp
      (hx0, hu) = ht
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u], k, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{By.Know.imm{}, By.Know.list{x, u}}, a, By.Know.imm{}, By.Know.list{x, u}, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{180n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.lab{} +q0 +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, hp)
    case By.Know.imm{} +q0 +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, hp)
    case By.Know.list{By.Know.lab{}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.lab{}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.lab{}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.lab{}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.at{+f1}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.at{f1}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.at{+f1}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.at{f1}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.list{+f1, +f2}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.list{f1, f2}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.nil{}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.nil{}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.nil{}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.nil{}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.imm{}, By.Know.lab{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.imm{}, By.Know.lab{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)
    case By.Know.list{By.Know.imm{}, By.Know.imm{}} +q0 +z0:
      (_, no) = hp
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.arg{t}, rest}, s, c), z0, [e, By.Know.list{By.Know.imm{}, By.Know.imm{}}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), m)) == True{} : Bool}, no)

# the code of a λ that takes the first part of a pair
def two.cost(p: By.Know, q: Bk.Quan, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, hp: Pc.Is.list(p, z), go: Go(Con{Nv.Pend.arg{t}, rest}, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 164n, 187n, 256n), m)) == True{} : Bool}:
  match p q z:
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{6n}, By.Know.at{6n}, By.Know.list{By.Know.at{6n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, 6n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{164n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{7n}, By.Know.at{7n}, By.Know.list{By.Know.at{7n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, 7n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{7n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{187n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}, k, g, m, he, {==}, ({==}, ({==}, {==})), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}], k, False{})
      +ih = {bind.two(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, Con{Nv.Pend.arg{t}, rest}, c, e, By.Know.list{x, u}, a, x, u, By.Know.at{10n}, By.Know.at{10n}, By.Know.list{By.Know.at{10n}, u}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}, k, g, m, he, {==}, ({==}, ({==}, hu)), he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, 10n)), m)) == True{} : Bool}}
      Li.lin([g, b, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{10n}}}, Li.Ex.v{2n}}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.lab{} +q0 +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.two{t}, rest}, s, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 164n, 187n, 256n), m)) == True{} : Bool}, hp)
    case By.Know.imm{} +q0 +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.two{t}, rest}, s, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 164n, 187n, 256n), m)) == True{} : Bool}, hp)

# the code of a λ that takes a field of a constructor
def field.cost(p: By.Know, q: Bk.Quan, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 65n, 73n, 97n), m)) == True{} : Bool}:
  match p q z:
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.small{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.mid{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q0{} Pc.Size.large{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q0{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.small{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.mid{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q1{} Pc.Size.large{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q1{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{2n}, By.Know.at{2n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(By.Know.at{2n}, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.small{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.small{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.small{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, Nat.mul(2n, By.Price(x, 1n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 1n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{3n}, By.Know.at{3n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(By.Know.at{3n}, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.k{3n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.mid{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.mid{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.mid{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, Nat.mul(2n, By.Price(x, 2n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 2n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{73n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.at{+v} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.at{v}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.nil{}, a, By.Know.at{6n}, By.Know.at{6n}, k, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(By.Know.at{6n}, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.k{6n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Bk.Quan.Q2{} Pc.Size.large{}:
      (hx0, hu) = hp
      +hx = hx0
      +b = Pc.Cost(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Pc.Size.large{}, [e, By.Know.list{x, u}, a, x, u], k, False{})
      +ih = {bind.field(Bk.Quan.Q2{}, s, Pc.Size.large{}, me, rest, c, e, By.Know.list{x, u}, a, x, u, k, g, m, he, hx, hu, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, Nat.mul(2n, By.Price(x, 5n))), m)) == True{} : Bool}}
      Li.lin([g, b, By.Price(x, 5n), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{97n}, Li.Ex.v{3n}}, {==}, (ih, (hx, {==})))
    case By.Know.lab{} +q0 +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.field{t}, rest}, s, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 65n, 73n, 97n), m)) == True{} : Bool}, hp)
    case By.Know.imm{} +q0 +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q0, Con{Nv.Pend.field{t}, rest}, s, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 65n, 73n, 97n), m)) == True{} : Bool}, hp)

# the code of a λ with the list that the function made
def near.cost(q: Bk.Quan, z: Pc.Size, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, go: Go(Nil{}, None{}, s, c, By.Know.nil{}, 2n, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z)), Nat.add(Pc.Size.pick(z, 35n, 37n, 43n), m)) == True{} : Bool}:
  match q z:
    case Bk.Quan.Q0{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.small{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, b, 2n, Nat.add(35n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{35n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{35n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q0{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.mid{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, b, 2n, Nat.add(37n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{37n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{37n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q0{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q0{}, s, Pc.Size.large{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, b, 2n, Nat.add(43n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q1{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.small{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(35n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{35n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{35n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q1{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.mid{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(37n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{37n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{37n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q1{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q1{}, s, Pc.Size.large{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(43n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q2{} Pc.Size.small{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.small{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.small{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(29n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(35n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{35n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{29n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{35n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q2{} Pc.Size.mid{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.mid{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.mid{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(31n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(37n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{37n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{37n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Bk.Quan.Q2{} Pc.Size.large{}:
      +b = Pc.Cost(Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c), Pc.Size.large{}, [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}], 2n, False{})
      +ih = {bind.arg(Bk.Quan.Q2{}, s, Pc.Size.large{}, None{}, Nil{}, c, e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}, 2n, g, m, he, {==}, {==}, he7, go) : {Nat.is_le(Nat.add(g, b), Nat.add(Nat.add(37n, 4n), m)) == True{} : Bool}}
      Kt.with.max(g, 2n, b, Nat.add(43n, m), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, b, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{2n}}, {==}, (ih, {==})))

# From the claim of the body
# --------------------------

def charge.tail(s: List<&2, Bool>) -> {Nat.is_le(Pc.Charge(Nv.Mask.tail(s)), Pc.Charge(s)) == True{} : Bool}:
  match s:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, +r}}:
      +l = Pc.Len(r)
      Li.lin([l], Nil{}, Li.Ex.by{256n, Li.Ex.v{0n}}, Li.Ex.by{256n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})

def pay.more(path: Bool, +n: Nat, z: Pc.Size) -> {Pc.Path.pay(path, 1n+n, z) == Nat.add(Pc.Path.pay(path, 1n, z), Pc.Path.pay(path, n, z)) : Nat}:
  match path z:
    case False{} _:
      {==}
    case True{} Pc.Size.small{}:
      Li.mul.add.r(278n, 1n, n)
    case True{} Pc.Size.mid{}:
      Li.mul.add.r(273n, 1n, n)
    case True{} Pc.Size.large{}:
      Li.mul.add.r(12n, 1n, n)

def place.of(rest: List<&2, Nv.Pend>, me: Pc.Me(), +path: Bool, +s: List<&2, Bool>, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +z: Pc.Size, he: Pc.Is.env(s, e, z), hp: Pc.Is.list(p, z), ha: {Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, hk: {Nat.is_le(k, 6n) == True{} : Bool}) ->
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
  Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), Pc.Fields.pay(rest, z)), Pc.Charge(s)))

def go.of(+rest: List<&2, Nv.Pend>, +me: Pc.Me(), +path: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +a: By.Know, +k: Nat, +ha: {Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, kid: Pc.Claim(rest, me, path, n, s, c, w, z)) ->
  Go(rest, me, s, c, a, k, Beside(rest, path, n, s, z), Nat.add(w, Pc.Pot(rest, me, path, s, z)), z):
  +e2 => +p2 => he2 => hp2 =>
    +x = Pc.Path.pay(path, n, z)
    +y = Pc.Fields.pay(rest, z)
    +u = Pc.Charge(s)
    +v = Pc.Cost(c, z, Pc.Env.of(rest, me, e2, p2, a), k, False{})
    +m = Pc.Pot(rest, me, path, s, z)
    Li.lin([x, y, v, u, w, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, {==}, (kid(e2, p2, a, k, False{}, place.of(rest, me, path, s, e2, p2, a, k, z, he2, hp2, ha, hk)), {==}))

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

def sum.arg(rest: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, s: List<&2, Bool>, z: Pc.Size, +t: Bool, ok: Pc.Ok(Pc.Args.ok(rest)), tree: Pc.Ok(Ws.Path.ok(path, me))) ->
  {Nat.is_le(Nat.add(Pc.Size.pick(z, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s, z), Pc.Path.pay(path, 1n, z))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s), z))) == True{} : Bool}:
  match rest me path s z:
    case Nil{} None{} False{} Nil{} Pc.Size.small{}:
      {==}
    case Nil{} None{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} None{} False{} Nil{} Pc.Size.large{}:
      {==}
    case Nil{} None{} False{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Nil{} None{} False{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Nil{} None{} False{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Nil{} None{} False{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Nil{} None{} False{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Nil{} None{} False{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case Nil{} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Nil{}, None{}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Nil{}}, None{}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, tree)
    case Nil{} Some{_} False{} Nil{} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} False{} Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} False{} Nil{} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} False{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} False{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} False{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} False{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} False{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} False{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} True{} Nil{} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} True{} Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} True{} Nil{} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} True{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} True{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} True{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} True{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} True{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} True{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{+x}, +r} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.arg{x}, r}, None{}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{x}, r}}, None{}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, tree)
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.two{+x}, +r} None{} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.two{x}, r}, None{}, False{}, s0, z0), Pc.Path.pay(False{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.two{x}, r}}, None{}, False{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.two{+x}, +r} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.two{x}, r}, None{}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.two{x}, r}}, None{}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.two{+x}, +r} Some{+k0} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.two{x}, r}, Some{k0}, False{}, s0, z0), Pc.Path.pay(False{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.two{x}, r}}, Some{k0}, False{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.two{+x}, +r} Some{+k0} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.two{x}, r}, Some{k0}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.two{x}, r}}, Some{k0}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.field{+x}, +r} None{} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.field{x}, r}, None{}, False{}, s0, z0), Pc.Path.pay(False{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.field{x}, r}}, None{}, False{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.field{+x}, +r} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.field{x}, r}, None{}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.field{x}, r}}, None{}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.field{+x}, +r} Some{+k0} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.field{x}, r}, Some{k0}, False{}, s0, z0), Pc.Path.pay(False{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.field{x}, r}}, Some{k0}, False{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.field{+x}, +r} Some{+k0} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.field{x}, r}, Some{k0}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.field{x}, r}}, Some{k0}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{+n, +x}, +r} None{} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.fields{n, x}, r}, None{}, False{}, s0, z0), Pc.Path.pay(False{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.fields{n, x}, r}}, None{}, False{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{+n, +x}, +r} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.fields{n, x}, r}, None{}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.fields{n, x}, r}}, None{}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{+n, +x}, +r} Some{+k0} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.fields{n, x}, r}, Some{k0}, False{}, s0, z0), Pc.Path.pay(False{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.fields{n, x}, r}}, Some{k0}, False{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{+n, +x}, +r} Some{+k0} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(Con{Nv.Pend.fields{n, x}, r}, Some{k0}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.fields{n, x}, r}}, Some{k0}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)

def sum.two(me: Pc.Me(), path: Bool, s: List<&2, Bool>, z: Pc.Size, +t: Bool, +rest: List<&2, Nv.Pend>, tree: Pc.Ok(Ws.Path.ok(path, me))) ->
  {Nat.is_le(Nat.add(Pc.Size.pick(z, 164n, 187n, 256n), Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z), Pc.Path.pay(path, 1n, z))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.tail(s), z))) == True{} : Bool}:
  match me path s z:
    case None{} False{} Nil{} Pc.Size.small{}:
      {==}
    case None{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case None{} False{} Nil{} Pc.Size.large{}:
      {==}
    case None{} False{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case None{} False{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case None{} False{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case None{} False{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case None{} False{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case None{} False{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 164n, 187n, 256n), Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, None{}, True{}, s0, z0), Pc.Path.pay(True{}, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, None{}, True{}, Nv.Mask.tail(s0), z0))) == True{} : Bool}, tree)
    case Some{_} False{} Nil{} Pc.Size.small{}:
      {==}
    case Some{_} False{} Nil{} Pc.Size.mid{}:
      {==}
    case Some{_} False{} Nil{} Pc.Size.large{}:
      {==}
    case Some{_} False{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Some{_} False{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Some{_} False{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Some{_} False{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Some{_} False{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Some{_} False{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}
    case Some{_} True{} Nil{} Pc.Size.small{}:
      {==}
    case Some{_} True{} Nil{} Pc.Size.mid{}:
      {==}
    case Some{_} True{} Nil{} Pc.Size.large{}:
      {==}
    case Some{_} True{} Con{_, Nil{}} Pc.Size.small{}:
      {==}
    case Some{_} True{} Con{_, Nil{}} Pc.Size.mid{}:
      {==}
    case Some{_} True{} Con{_, Nil{}} Pc.Size.large{}:
      {==}
    case Some{_} True{} Con{_, Con{_, _}} Pc.Size.small{}:
      {==}
    case Some{_} True{} Con{_, Con{_, _}} Pc.Size.mid{}:
      {==}
    case Some{_} True{} Con{_, Con{_, _}} Pc.Size.large{}:
      {==}

def sum.field(path: Bool, z: Pc.Size, -s: List<&2, Bool>, +me: Pc.Me(), +t: Bool, +u: Bool, +f: Nat, +rest: List<&2, Nv.Pend>) ->
  {Nat.is_le(Nat.add(Pc.Size.pick(z, 65n, 73n, 97n), Nat.add(Pc.Pot(Con{Nv.Pend.fields{f, u}, rest}, me, path, s, z), Pc.Path.pay(path, 1n, z))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, u}, rest}}, me, path, Nv.Mask.tail(s), z))) == True{} : Bool}:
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

def sum.near(s: List<&2, Bool>, z: Pc.Size) -> {Nat.is_le(Nat.add(Pc.Size.pick(z, 35n, 37n, 43n), Pc.Pot(Nil{}, None{}, False{}, s, z)), Nat.add(512n, Fu.Near.pot(Nv.Mask.tail(s), z))) == True{} : Bool}:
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

# the claim for the code of a λ: an argument
def arg.of(+me: Pc.Me(), +path: Bool, +n: Nat, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +ok: Pc.Ok(Pc.Args.ok(rest)), tree: Pc.Ok(Ws.Path.ok(path, me)), h: K.P2(K.P2(Pc.Is.env(Nv.Mask.tail(s), e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(rest, me, path, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, late), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(512n, w), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s), z))) == True{} : Bool}:
  (h1, h2) = h
  (he0, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +he = he0
  +v = Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, False{})
  +g = Beside(rest, path, n, s, z)
  +m = Nat.add(w, Pc.Pot(rest, me, path, s, z))
  +one = Pc.Path.pay(path, 1n, z)
  +x = Pc.Path.pay(path, n, z)
  +u = Pc.Charge(s)
  +t0 = Pc.Charge(Nv.Mask.tail(s))
  +d = Pc.Size.pick(z, 116n, 132n, 180n)
  +r0 = Pc.Pot(rest, me, path, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s), z)
  +cost = {arg.cost(p, q, z, me, rest, s, c, t, e, a, k, g, m, he, list.seven(e, z, env.list(Nv.Mask.tail(s), e, z, he)), hp, go.of(rest, me, path, n, s, c, w, z, a, k, ha, hk, kid)) : {Nat.is_le(Nat.add(g, v), Nat.add(d, m)) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, _), t0))), Nat.add(Nat.add(512n, w), r1)) == True{} : Bool}
  %Equal.sym(Nat, Pc.Path.pay(path, 1n+n, z), Nat.add(one, x), pay.more(path, n, z)) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(_, 0n), Nat.add(v, t0))), Nat.add(Nat.add(512n, w), r1)) == True{} : Bool}
  +f = Pc.Fields.pay(rest, z)
  Li.lin([x, f, u, v, d, w, r0, one, r1, t0], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{8n}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{5n}}, Li.Ex.v{8n}}, {==}, (cost, (sum.arg(rest, me, path, s, z, t, ok, tree), (charge.tail(s), {==}))))

# the claim for the code of a λ: a pair
def two.of(+me: Pc.Me(), +path: Bool, +n: Nat, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, tree: Pc.Ok(Ws.Path.ok(path, me)), h: K.P2(K.P2(Pc.Is.env(Nv.Mask.tail(s), e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, path, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, late), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(512n, w), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.tail(s), z))) == True{} : Bool}:
  (h1, h2) = h
  (he0, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +he = he0
  +v = Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, False{})
  +g = Beside(Con{Nv.Pend.arg{t}, rest}, path, n, s, z)
  +m = Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z))
  +one = Pc.Path.pay(path, 1n, z)
  +x = Pc.Path.pay(path, n, z)
  +u = Pc.Charge(s)
  +t0 = Pc.Charge(Nv.Mask.tail(s))
  +d = Pc.Size.pick(z, 164n, 187n, 256n)
  +r0 = Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.tail(s), z)
  +cost = {two.cost(p, q, z, me, rest, s, c, t, e, a, k, g, m, he, list.seven(e, z, env.list(Nv.Mask.tail(s), e, z, he)), hp, go.of(Con{Nv.Pend.arg{t}, rest}, me, path, n, s, c, w, z, a, k, ha, hk, kid)) : {Nat.is_le(Nat.add(g, v), Nat.add(d, m)) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), 0n), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, _), t0))), Nat.add(Nat.add(512n, w), r1)) == True{} : Bool}
  %Equal.sym(Nat, Pc.Path.pay(path, 1n+n, z), Nat.add(one, x), pay.more(path, n, z)) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(_, 0n), Nat.add(v, t0))), Nat.add(Nat.add(512n, w), r1)) == True{} : Bool}
  Li.lin([x, u, v, d, w, r0, one, r1, t0], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{7n}}}, Li.Hy{1n, Li.Ex.v{8n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{8n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{4n}}, Li.Ex.v{7n}}, {==}, (cost, (sum.two(me, path, s, z, t, rest, tree), (charge.tail(s), {==}))))

# the claim for the code of a λ: a field
def field.of(+me: Pc.Me(), +path: Bool, +n: Nat, +q: Bk.Quan, +t: Bool, +f: Nat, +j: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, tree: Pc.Ok(Ws.Path.ok(path, me)), h: K.P2(K.P2(Pc.Is.env(Nv.Mask.tail(s), e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.fields{f, j}, rest}, me, path, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), Pc.Fields.all(f, z)), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), z, [e, p, a], k, late), Pc.Charge(Nv.Mask.tail(s))))), Nat.add(Nat.add(512n, w), Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, me, path, Nv.Mask.tail(s), z))) == True{} : Bool}:
  (h1, h2) = h
  (he0, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +he = he0
  +v = Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), z, [e, p, a], k, False{})
  +g = Beside(Con{Nv.Pend.fields{f, j}, rest}, path, n, s, z)
  +m = Nat.add(w, Pc.Pot(Con{Nv.Pend.fields{f, j}, rest}, me, path, s, z))
  +one = Pc.Path.pay(path, 1n, z)
  +x = Pc.Path.pay(path, n, z)
  +u = Pc.Charge(s)
  +t0 = Pc.Charge(Nv.Mask.tail(s))
  +d = Pc.Size.pick(z, 65n, 73n, 97n)
  +r0 = Pc.Pot(Con{Nv.Pend.fields{f, j}, rest}, me, path, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, me, path, Nv.Mask.tail(s), z)
  +cost = {field.cost(p, q, z, me, Con{Nv.Pend.fields{f, j}, rest}, s, c, t, e, a, k, g, m, he, list.seven(e, z, env.list(Nv.Mask.tail(s), e, z, he)), hp, go.of(Con{Nv.Pend.fields{f, j}, rest}, me, path, n, s, c, w, z, a, k, ha, hk, kid)) : {Nat.is_le(Nat.add(g, v), Nat.add(d, m)) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 1n+n, z), Pc.Fields.all(f, z)), Nat.add(Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), z, [e, p, a], k, _), t0))), Nat.add(Nat.add(512n, w), r1)) == True{} : Bool}
  %Equal.sym(Nat, Pc.Path.pay(path, 1n+n, z), Nat.add(one, x), pay.more(path, n, z)) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(_, Pc.Fields.all(f, z)), Nat.add(v, t0))), Nat.add(Nat.add(512n, w), r1)) == True{} : Bool}
  +y = Pc.Fields.all(f, z)
  Li.lin([x, y, u, v, d, w, r0, one, r1, t0], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{8n}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{5n}}, Li.Ex.v{8n}}, {==}, (cost, (sum.field(path, z, s, me, t, j, f, rest), (charge.tail(s), {==}))))

def nil.seven(z: Pc.Size) -> {Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def near.of(+n: Nat, +q: Bk.Quan, +t: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, kid: Pc.Claim(Nil{}, None{}, False{}, n, s, c, w, z)) -> Fu.Body(Nv.Mask.tail(s), Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), Nat.add(512n, w), z):
  +y => +hy =>
    +v = Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), y, z)
    +u = Pc.Charge(s)
    +t0 = Pc.Charge(Nv.Mask.tail(s))
    +d = Pc.Size.pick(z, 35n, 37n, 43n)
    +r0 = Pc.Pot(Nil{}, None{}, False{}, s, z)
    +r1 = Fu.Near.pot(Nv.Mask.tail(s), z)
    Li.lin([u, v, d, w, r0, r1, t0], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{512n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}, {==}, (near.cost(q, z, s, c, t, y, Beside(Nil{}, False{}, n, s, z), Nat.add(w, r0), hy, list.seven(y, z, env.list(Nv.Mask.tail(s), y, z, hy)), go.of(Nil{}, None{}, False{}, n, s, c, w, z, By.Know.nil{}, 2n, nil.seven(z), {==}, kid)), (sum.near(s, z), (charge.tail(s), {==}))))

# The law
# -------

def lam.of(ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, +z: Pc.Size, +n: Nat, +q: Bk.Quan, +raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +r0: Cd.Code, +a0: Cd.Code, +sp: Nv.Spine, +w: Nat, +m: Nat, pends: Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Field.ok(m, ds))), +tree: Pc.Ok(Ws.Path.ok(path, me)),
  body: Pc.Claims(Nv.Lam.rest(Nv.Pend.some(ds)), me, path, n, s, c, w)) ->
  Pc.Claim(ds, me, path, 1n+n, Pc.Out.needs(Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z):
  match ds me path:
    case Nil{} None{} False{}:
      (k1, k0) = body
      (k2, k3) = k0
      Fu.value(raw, z, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(None{}, q, [Nv.Pend.arg{False{}}], s, c), Nat.add(512n, w),
        (near.of(n, q, False{}, s, c, w, Pc.Size.small{}, k1), (near.of(n, q, False{}, s, c, w, Pc.Size.mid{}, k2), near.of(n, q, False{}, s, c, w, Pc.Size.large{}, k3))))
    case Nil{} None{} True{}:
      Empty.absurd(Pc.Claim(Nil{}, None{}, True{}, 1n+n, Pc.Out.needs(Nv.Lam.out(None{}, Nil{}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(None{}, Nil{}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, tree))
    case Nil{} Some{+k0} +path0:
      Fu.tree(raw, z, path0, k0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(Some{k0}, q, [Nv.Pend.arg{False{}}], s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => arg.of(Some{k0}, path0, n, q, False{}, Nil{}, s, c, w, z, e, p, a, k, late, {==}, tree, h, claim.at(z, Nil{}, Some{k0}, path0, n, s, c, w, body)))
    case Con{Nv.Pend.arg{+t}, +rest} +me0 +path0:
      +ok = {or.left(Pc.Args.ok(rest), pends) : Pc.Ok(Pc.Args.ok(rest))}
      Fu.wait(raw, z, path0, Nv.Pend.arg{t}, rest, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, Con{Nv.Pend.arg{t}, rest}, s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => arg.of(me0, path0, n, q, t, rest, s, c, w, z, e, p, a, k, late, ok, tree, h, claim.at(z, rest, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.two{+t}, +rest} +me0 +path0:
      Fu.wait(raw, z, path0, Nv.Pend.two{t}, rest, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, Con{Nv.Pend.two{t}, rest}, s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => two.of(me0, path0, n, q, t, rest, s, c, w, z, e, p, a, k, late, tree, h, claim.at(z, Con{Nv.Pend.arg{t}, rest}, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.fields{+f, +j}, +rest}} +me0 +path0:
      Fu.wait(raw, z, path0, Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}}, s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => field.of(me0, path0, n, q, t, f, j, rest, s, c, w, z, e, p, a, k, late, tree, h, claim.at(z, Con{Nv.Pend.fields{f, j}, rest}, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.fields{+f, +j}, +rest} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.fields{f, j}, rest}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.fields{f, j}, rest}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.fields{f, j}, rest}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Nil{}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Nil{}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Nil{}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Nil{}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.arg{+u}, +rest}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.arg{u}, rest}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.arg{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.arg{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.two{+u}, +rest}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.two{u}, rest}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.two{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.two{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.field{+u}, +rest}} +me0 +path0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.field{u}, rest}}, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.field{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, Con{Nv.Pend.field{t}, Con{Nv.Pend.field{u}, rest}}, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))

def Ws.lam(z, ds, me, path, n, q, raw, b, w, m, pends, tree, least, body):
  match b:
    case Nv.Out{+s, +c, +r0, +a0, +sp}:
      lam.of(ds, me, path, z, n, q, raw, s, c, r0, a0, sp, w, m, pends, tree, body)

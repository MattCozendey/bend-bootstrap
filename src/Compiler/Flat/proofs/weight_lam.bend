# flat: a λ costs no more than it may
# ===================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kt
import ./weight_fun.bend as Fu
import ./weight_rules.bend as W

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

# the cost of data.x, and then c
def data.le(q: Bk.Quan, +x: Cd.Atom, +c: Cd.Code, +z: Pc.Size, +env: List<&2, By.Know>, +k: Nat) ->
  L.Le(Pc.Cost(Nv.Lam.data(q, x, c), z, env, k, False{}), Nat.add(Nat.add(13n, W.P(By.Atom.know(x, env), z)), Pc.Cost(c, z, env, k, False{}))):
  match q:
    case Bk.Quan.Q2{}:
      +y = Pc.Cost(c, z, env, k, False{})
      L.le([W.P(By.Atom.know(x, env), z), y], [], L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.P{L.C{13n}, L.V{0n}}, L.V{1n}}, {==})
    case Bk.Quan.Q0{}:
      +y = Pc.Cost(c, z, env, k, False{})
      L.le([W.P(By.Atom.know(x, env), z), y], [], L.V{1n}, L.P{L.P{L.C{13n}, L.V{0n}}, L.V{1n}}, {==})
    case Bk.Quan.Q1{}:
      +y = Pc.Cost(c, z, env, k, False{})
      L.le([W.P(By.Atom.know(x, env), z), y], [], L.V{1n}, L.P{L.P{L.C{13n}, L.V{0n}}, L.V{1n}}, {==})

# the level i of env
def At(+i: Nat, +env: List<&2, By.Know>) -> By.Know:
  By.Atom.know(Cd.Atom.loc{i}, env)

# the environment list with the value i in front of it, as the level n
def More(+env: List<&2, By.Know>, +i: Nat) -> List<&2, By.Know>:
  By.Env.with(env, [By.Know.list{At(i, env), At(0n, env)}])

# a value that the body does not use
def same(+q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +env: List<&2, By.Know>, +i: Nat, +j: Nat, +k: Nat, +g: Nat, +m: Nat, ih: L.Le(Nat.add(g, Pc.Cost(Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{j}, c), z, env, k, False{})), m)) ->
  L.Le(Nat.add(g, Pc.Cost(Nv.Lam.data(q, Cd.Atom.loc{i}, Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{j}, c)), z, env, k, False{})), Nat.add(Nat.add(Nat.add(27n, Nat.mul(2n, Pc.Size.r(z))), Nat.mul(2n, W.P(At(i, env), z))), m)):
  +d = Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{j}, c)
  L.le([g, Pc.Cost(Nv.Lam.data(q, Cd.Atom.loc{i}, d), z, env, k, False{}), Pc.Cost(d, z, env, k, False{}), m, W.P(At(i, env), z), Pc.Size.r(z)],
    [L.F{L.V{1n}, L.P{L.P{L.C{13n}, L.V{4n}}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}],
    L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.P{L.C{27n}, L.M{2n, L.V{5n}}}, L.M{2n, L.V{4n}}}, L.V{3n}}, (data.le(q, Cd.Atom.loc{i}, d, z, env, k), (ih, {==})))

# binding the value i: c gets it and the pending list j
def bind(+q: Bk.Quan, s: List<&2, Bool>, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +c: Cd.Code, +env: List<&2, By.Know>, +i: Nat, +n: Nat, +j: Nat, +k: Nat, +g: Nat, +m: Nat,
  +lv: {[At(n, More(env, i)), At(j, More(env, i)), At(2n, More(env, i))] == [By.Know.list{At(i, env), At(0n, env)}, At(j, env), At(2n, env)] : List<&2, By.Know>},
  he: Pc.Is.env(Nv.Mask.tail(s), At(0n, env), z), hx: W.Head(At(i, env), z), hu: Pc.Is.list(At(j, env), z), he8: L.Le(W.P(At(0n, env), z), 8n), go: Go(rest, me, s, c, At(2n, env), k, g, m, z)) ->
  L.Le(Nat.add(g, Pc.Cost(Nv.Lam.bind(me, q, s, Cd.Atom.loc{i}, n, rest, Cd.Atom.loc{j}, c), z, env, k, False{})), Nat.add(Nat.add(Nat.add(27n, Nat.mul(2n, Pc.Size.r(z))), Nat.mul(2n, W.P(At(i, env), z))), m)):
  match s:
    case Con{True{}, +s0}:
      +c0 = Nv.Code.enter(rest, me, Cd.Atom.loc{n}, Cd.Atom.loc{j}, c)
      +y = Pc.Cost(c0, z, More(env, i), k, False{})
      +d = {Cd.Code.con{Cd.Atom.loc{i}, Nv.Atom.e(), c0} : Cd.Code}
      +new = {By.Know.list{At(i, env), At(0n, env)} : By.Know}
      +ih = {(%Equal.sym(Nat, y, Pc.Cost(c, z, Pc.Env.of(rest, me, At(n, More(env, i)), At(j, More(env, i)), At(2n, More(env, i))), k, False{}), enter(rest, me, Cd.Atom.loc{n}, Cd.Atom.loc{j}, c, z, More(env, i), k, False{})) : L.Le(Nat.add(g, _), m);
        %Equal.sym(List<&2, By.Know>, [At(n, More(env, i)), At(j, More(env, i)), At(2n, More(env, i))], [new, At(j, env), At(2n, env)], lv) : L.Le(Nat.add(g, Pc.Cost(c, z, Pc.Env.of(rest, me, At(0n, _), At(1n, _), At(2n, _)), k, False{})), m);
        go(new, At(j, env), (hx, env.list(s0, At(0n, env), z, he)), hu)) : L.Le(Nat.add(g, y), m)}
      L.le([g, Pc.Cost(Nv.Lam.data(q, Cd.Atom.loc{i}, d), z, env, k, False{}), y, m, W.P(At(i, env), z), W.P(At(0n, env), z), Pc.Size.r(z)],
        [L.F{L.V{1n}, L.P{L.P{L.C{13n}, L.V{4n}}, L.P{L.P{L.C{6n}, L.M{2n, L.V{6n}}}, L.P{L.C{0n}, L.P{L.V{4n}, L.P{L.V{5n}, L.V{2n}}}}}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.V{5n}, L.C{8n}}],
        L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.P{L.C{27n}, L.M{2n, L.V{6n}}}, L.M{2n, L.V{4n}}}, L.V{3n}}, (data.le(q, Cd.Atom.loc{i}, d, z, env, k), (ih, (he8, {==}))))
    case Con{False{}, +s0}:
      +d = Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{j}, c)
      same(q, z, me, rest, c, env, i, j, k, g, m, (%Equal.sym(Nat, Pc.Cost(d, z, env, k, False{}), Pc.Cost(c, z, Pc.Env.of(rest, me, At(0n, env), At(j, env), At(2n, env)), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{j}, c, z, env, k, False{})) : L.Le(Nat.add(g, _), m); go(At(0n, env), At(j, env), env.list(s0, At(0n, env), z, he), hu)))
    case Nil{}:
      +d = Nv.Code.enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{j}, c)
      same(q, z, me, rest, c, env, i, j, k, g, m, (%Equal.sym(Nat, Pc.Cost(d, z, env, k, False{}), Pc.Cost(c, z, Pc.Env.of(rest, me, At(0n, env), At(j, env), At(2n, env)), k, False{}), enter(rest, me, Nv.Atom.e(), Cd.Atom.loc{j}, c, z, env, k, False{})) : L.Le(Nat.add(g, _), m); go(At(0n, env), At(j, env), he, hu)))
# a list in the environment takes 7 bytes at most
def list.seven(x: By.Know, z: Pc.Size, h: Pc.Is.list(x, z)) -> {Nat.is_le(By.Price(x, Pc.Size.r(z)), 8n) == True{} : Bool}:
  match x z:
    case By.Know.at{+w} Pc.Size.small{}:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.at{+w} Pc.Size.mid{}:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.at{+w} Pc.Size.large{}:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.list{_, _} Pc.Size.small{}:
      {==}
    case By.Know.list{_, _} Pc.Size.mid{}:
      {==}
    case By.Know.list{_, _} Pc.Size.large{}:
      {==}
    case By.Know.nil{} Pc.Size.small{}:
      {==}
    case By.Know.nil{} Pc.Size.mid{}:
      {==}
    case By.Know.nil{} Pc.Size.large{}:
      {==}
    case By.Know.lab{} +z0:
      K.ff({Nat.is_le(By.Price(x, Pc.Size.r(z0)), 8n) == True{} : Bool}, h)
    case By.Know.imm{} +z0:
      K.ff({Nat.is_le(By.Price(x, Pc.Size.r(z0)), 8n) == True{} : Bool}, h)

# a bound for each size is a sum with the bytes r of an index
def by.r(z: Pc.Size, +a: Nat, +b: Nat) -> {Nat.add(a, Nat.mul(b, Pc.Size.r(z))) == Pc.Size.pick(z, Nat.add(a, Nat.mul(b, 1n)), Nat.add(a, Nat.mul(b, 2n)), Nat.add(a, Nat.mul(b, 5n))) : Nat}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def load.head(z: Pc.Size) -> W.Head(By.Know.load(Pc.Size.r(z)), z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# the code of a λ that takes an argument
def arg.cost(+p: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, +hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 116n, 132n, 180n), m)) == True{} : Bool}:
  +r = Pc.Size.r(z)
  +c1 = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)
  +c2 = {Cd.Code.open{Cd.Atom.loc{4n}, c1} : Cd.Code}
  +c3 = Nv.Code.expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, c2)
  %by.r(z, 100n, 16n) : L.Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(_, m))
  +m1 = Nat.add(Nat.add(27n, Nat.mul(2n, r)), m)
  +m2 = Nat.add(Nat.add(41n, Nat.mul(8n, r)), m)
  +all = {W.open(z, 1n, c3, [e, p, a], k, g, Nat.add(27n, m2), W.both{}, hp, +f => +l => hf => +hl =>
    +in = {W.open(z, 4n, c1, [e, p, a, f, l], k, g, m1, W.head{}, hl, +x => +u => +hx => hu =>
      L.le([Nat.add(g, Pc.Cost(c1, z, [e, p, a, f, l, x, u], k, False{})), r, W.P(x, z), m], [L.F{L.V{0n}, L.P{L.P{L.P{L.C{27n}, L.M{2n, L.V{1n}}}, L.M{2n, L.V{2n}}}, L.V{3n}}}], L.V{0n}, L.P{L.M{2n, L.V{2n}}, L.P{L.P{L.C{27n}, L.M{2n, L.V{1n}}}, L.V{3n}}},
        (bind(q, s, z, me, rest, c, [e, p, a, f, l, x, u], 5n, 7n, 6n, k, g, m, {==}, he, hx, hu, he7, go), {==}))) :
      L.Le(Nat.add(g, Pc.Cost(c2, z, [e, p, a, f, l], k, False{})), Nat.add(Nat.add(Nat.add(14n, Nat.mul(6n, r)), Nat.mul(2n, W.P(l, z))), m1))}
    L.le([g, Pc.Cost(c3, z, [e, p, a, f, l], k, False{}), Pc.Cost(c2, z, [e, p, a, f, l], k, False{}), W.P(f, z), W.P(l, z), r, m],
      [L.F{L.V{1n}, L.P{L.P{L.C{27n}, L.M{2n, L.V{3n}}}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.V{5n}}}, L.M{2n, L.V{4n}}}, L.P{L.P{L.C{27n}, L.M{2n, L.V{5n}}}, L.V{6n}}}}],
      L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.M{2n, L.V{3n}}, L.M{2n, L.V{4n}}}, L.P{L.C{27n}, L.P{L.P{L.C{41n}, L.M{8n, L.V{5n}}}, L.V{6n}}}}, (W.expect(Cd.Quan.is_dead(q), 3n, c2, z, [e, p, a, f, l], k), (in, {==})))) :
    L.Le(Nat.add(g, Pc.Cost(Cd.Code.open{Nv.Atom.p(), c3}, z, [e, p, a], k, False{})), Nat.add(Nat.add(32n, Nat.mul(8n, r)), Nat.add(27n, m2)))}
  L.le([Nat.add(g, Pc.Cost(Cd.Code.open{Nv.Atom.p(), c3}, z, [e, p, a], k, False{})), r, m], [L.F{L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.V{1n}}}, L.P{L.C{27n}, L.P{L.P{L.C{41n}, L.M{8n, L.V{1n}}}, L.V{2n}}}}}], L.V{0n}, L.P{L.P{L.C{100n}, L.M{16n, L.V{1n}}}, L.V{2n}}, (all, {==}))

# the code of a λ that takes the first part of a pair
def two.cost(+p: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, +hp: Pc.Is.list(p, z), go: Go(Con{Nv.Pend.arg{t}, rest}, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 164n, 187n, 256n), m)) == True{} : Bool}:
  +r = Pc.Size.r(z)
  +c1 = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c)
  +c2 = {Cd.Code.split{Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, c1}}} : Cd.Code}
  %by.r(z, 141n, 23n) : L.Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(_, m))
  +m1 = Nat.add(Nat.add(109n, Nat.mul(15n, r)), m)
  +all = {W.open(z, 1n, c2, [e, p, a], k, g, m1, W.three{}, hp, +f => +l => +hf => +hl =>
    +v = By.Know.load(r)
    +l1 = {By.Know.list{v, l} : By.Know}
    +env = {[e, p, a, f, l, v, v, l1, By.Know.list{By.Know.lab{}, l1}] : List<&2, By.Know>}
    L.le([g, Pc.Cost(c1, z, env, k, False{}), W.P(f, z), W.P(l, z), r, m],
      [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.P{L.C{27n}, L.M{2n, L.V{4n}}}, L.M{2n, L.P{L.C{5n}, L.V{4n}}}}, L.V{5n}}}],
      L.P{L.V{0n}, L.P{L.P{L.C{46n}, L.M{5n, L.V{4n}}}, L.P{L.M{3n, L.V{2n}}, L.P{L.P{L.C{6n}, L.M{2n, L.V{4n}}}, L.P{L.C{0n}, L.P{L.P{L.C{5n}, L.V{4n}}, L.P{L.V{3n}, L.P{L.P{L.C{6n}, L.M{2n, L.V{4n}}}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.P{L.C{1n}, L.V{4n}}, L.V{1n}}}}}}}}}}}},
      L.P{L.P{L.M{3n, L.V{2n}}, L.V{3n}}, L.P{L.P{L.C{109n}, L.M{15n, L.V{4n}}}, L.V{5n}}},
      (bind(q, s, z, me, Con{Nv.Pend.arg{t}, rest}, c, env, 5n, 9n, 8n, k, g, m, {==}, he, load.head(z), (W.head.of(By.Know.lab{}, z, {==}), (load.head(z), hl)), he7, go), {==}))) :
    L.Le(Nat.add(g, Pc.Cost(Cd.Code.open{Nv.Atom.p(), c2}, z, [e, p, a], k, False{})), Nat.add(Nat.add(32n, Nat.mul(8n, r)), m1))}
  L.le([Nat.add(g, Pc.Cost(Cd.Code.open{Nv.Atom.p(), c2}, z, [e, p, a], k, False{})), r, m], [L.F{L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.V{1n}}}, L.P{L.P{L.C{109n}, L.M{15n, L.V{1n}}}, L.V{2n}}}}], L.V{0n}, L.P{L.P{L.C{141n}, L.M{23n, L.V{1n}}}, L.V{2n}}, (all, {==}))

# the code of a λ that takes a field of a constructor
def field.cost(+p: By.Know, +q: Bk.Quan, +z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, +hp: Pc.Is.list(p, z), go: Go(rest, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 65n, 73n, 97n), m)) == True{} : Bool}:
  +r = Pc.Size.r(z)
  +c1 = Nv.Lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c)
  %by.r(z, 57n, 8n) : L.Le(Nat.add(g, Pc.Cost(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), z, [e, p, a], k, False{})), Nat.add(_, m))
  +m1 = Nat.add(Nat.add(27n, Nat.mul(2n, r)), m)
  +h8 = {W.eight(p, z, hp) : L.Le(W.P(p, z), 8n)}
  +all = {W.open(z, 1n, c1, [e, p, a], k, g, m1, W.head{}, hp, +x => +u => +hx => hu =>
    L.le([Nat.add(g, Pc.Cost(c1, z, [e, p, a, x, u], k, False{})), r, W.P(x, z), m], [L.F{L.V{0n}, L.P{L.P{L.P{L.C{27n}, L.M{2n, L.V{1n}}}, L.M{2n, L.V{2n}}}, L.V{3n}}}], L.V{0n}, L.P{L.M{2n, L.V{2n}}, L.P{L.P{L.C{27n}, L.M{2n, L.V{1n}}}, L.V{3n}}},
      (bind(q, s, z, me, rest, c, [e, p, a, x, u], 3n, 5n, 4n, k, g, m, {==}, he, hx, hu, he7, go), {==}))) :
    L.Le(Nat.add(g, Pc.Cost(Cd.Code.open{Nv.Atom.p(), c1}, z, [e, p, a], k, False{})), Nat.add(Nat.add(Nat.add(14n, Nat.mul(6n, r)), Nat.mul(2n, W.P(p, z))), m1))}
  L.le([Nat.add(g, Pc.Cost(Cd.Code.open{Nv.Atom.p(), c1}, z, [e, p, a], k, False{})), r, m, W.P(p, z)], [L.F{L.V{0n}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.V{1n}}}, L.M{2n, L.V{3n}}}, L.P{L.P{L.C{27n}, L.M{2n, L.V{1n}}}, L.V{2n}}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{57n}, L.M{8n, L.V{1n}}}, L.V{2n}}, (all, (h8, {==})))

def Near.env(+e: By.Know) -> List<&2, By.Know>:
  [e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}]

# the test of a label that the block knows
def near.test(dead: Bool, +c: Cd.Code, +e: By.Know, +z: Pc.Size) ->
  L.Le(Pc.Cost(Nv.Code.expect(dead, Cd.Atom.loc{3n}, c), z, Near.env(e), 2n, False{}), Nat.add(2n, Pc.Cost(c, z, Near.env(e), 2n, False{}))):
  match dead:
    case True{}:
      +y = Pc.Cost(c, z, Near.env(e), 2n, False{})
      L.le([Nat.max(y, 2n), y], [L.F{L.V{0n}, L.P{L.V{1n}, L.C{2n}}}], L.V{0n}, L.P{L.C{2n}, L.V{1n}}, (W.max.sum(y, 2n), {==}))
    case False{}:
      W.max.sum(2n, Pc.Cost(c, z, Near.env(e), 2n, False{}))

# the code of a λ with the list that the function made
def near.cost(+q: Bk.Quan, +z: Pc.Size, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +g: Nat, +m: Nat, +he: Pc.Is.env(Nv.Mask.tail(s), e, z), +he7: {Nat.is_le(By.Price(e, Pc.Size.r(z)), 8n) == True{} : Bool}, go: Go(Nil{}, None{}, s, c, By.Know.nil{}, 2n, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z)), Nat.add(Pc.Size.pick(z, 35n, 37n, 43n), m)) == True{} : Bool}:
  +r = Pc.Size.r(z)
  +c1 = Nv.Lam.bind(None{}, q, s, Cd.Atom.loc{5n}, 7n, Nil{}, Cd.Atom.loc{6n}, c)
  +env = {[e, Fu.Near(), By.Know.nil{}, By.Know.lab{}, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.at{2n}, By.Know.nil{}] : List<&2, By.Know>}
  +y = Pc.Cost(c1, z, env, 2n, False{})
  +ih = {bind(q, s, z, None{}, Nil{}, c, env, 5n, 7n, 6n, 2n, g, m, {==}, he, W.head.of(By.Know.at{2n}, z, {==}), {==}, he7, go) : L.Le(Nat.add(g, y), Nat.add(Nat.add(Nat.add(27n, Nat.mul(2n, r)), 4n), m))}
  +sum = {near.test(Cd.Quan.is_dead(q), Cd.Code.open{Cd.Atom.loc{4n}, c1}, e, z) : L.Le(Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z), Nat.add(2n, y))}
  %by.r(z, 33n, 2n) : L.Le(Nat.add(g, Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z)), Nat.add(_, m))
  L.le([g, Fu.Near.cost(Nv.Lam.code(None{}, q, [Nv.Pend.arg{t}], s, c), e, z), y, r, m], [L.F{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{27n}, L.M{2n, L.V{3n}}}, L.C{4n}}, L.V{4n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.C{33n}, L.M{2n, L.V{3n}}}, L.V{4n}}, (sum, (ih, {==})))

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
      L.le([l], Nil{}, L.B{256n, L.V{0n}}, L.B{256n, L.P{L.C{1n}, L.V{0n}}}, {==})

def pay.more(path: Bool, +n: Nat, z: Pc.Size) -> {Pc.Path.pay(path, 1n+n, z) == Nat.add(Pc.Path.pay(path, 1n, z), Pc.Path.pay(path, n, z)) : Nat}:
  match path z:
    case False{} _:
      {==}
    case True{} Pc.Size.small{}:
      L.mul.sum(278n, 1n, n)
    case True{} Pc.Size.mid{}:
      L.mul.sum(273n, 1n, n)
    case True{} Pc.Size.large{}:
      L.mul.sum(12n, 1n, n)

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
    L.le([x, y, v, u, w, m], [L.F{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.V{4n}, L.V{5n}}}], L.P{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}}, L.V{2n}}, L.P{L.V{4n}, L.V{5n}}, (kid(e2, p2, a, k, False{}, place.of(rest, me, path, s, e2, p2, a, k, z, he2, hp2, ha, hk)), {==}))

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
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, tree)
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
    case Con{Nv.Pend.arg{_}, _} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, tree)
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
    case Con{Nv.Pend.two{_}, _} None{} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.two{_}, _} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, ok)
    case Con{Nv.Pend.two{_}, _} Some{_} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.two{_}, _} Some{_} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, ok)
    case Con{Nv.Pend.field{_}, _} None{} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.field{_}, _} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, ok)
    case Con{Nv.Pend.field{_}, _} Some{_} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.field{_}, _} Some{_} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, ok)
    case Con{Nv.Pend.fields{_, _}, _} None{} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{_, _}, _} None{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, ok)
    case Con{Nv.Pend.fields{_, _}, _} Some{_} False{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{_, _}, _} Some{_} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 116n, 132n, 180n), Nat.add(Pc.Pot(rest, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, ok)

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
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 164n, 187n, 256n), Nat.add(Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s0, z0), Pc.Path.pay(path, 1n, z0))), Nat.add(512n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, Nv.Mask.tail(s0), z0))) == path : Bool}, tree)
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
  L.le([x, f, u, v, d, w, r0, one, r1, t0], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.V{3n}}, L.P{L.V{4n}, L.P{L.V{5n}, L.V{6n}}}}, L.F{L.P{L.V{4n}, L.P{L.V{6n}, L.V{7n}}}, L.P{L.C{512n}, L.V{8n}}}, L.F{L.V{9n}, L.V{2n}}], L.P{L.C{320n}, L.P{L.P{L.P{L.V{7n}, L.V{0n}}, L.C{0n}}, L.P{L.V{3n}, L.V{9n}}}}, L.P{L.P{L.C{512n}, L.V{5n}}, L.V{8n}}, (cost, (sum.arg(rest, me, path, s, z, t, ok, tree), (charge.tail(s), {==}))))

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
  L.le([x, u, v, d, w, r0, one, r1, t0], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.C{0n}}, L.V{1n}}}, L.V{2n}}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}}, L.F{L.P{L.V{3n}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.C{512n}, L.V{7n}}}, L.F{L.V{8n}, L.V{1n}}], L.P{L.C{320n}, L.P{L.P{L.P{L.V{6n}, L.V{0n}}, L.C{0n}}, L.P{L.V{2n}, L.V{8n}}}}, L.P{L.P{L.C{512n}, L.V{4n}}, L.V{7n}}, (cost, (sum.two(me, path, s, z, t, rest, tree), (charge.tail(s), {==}))))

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
  L.le([x, y, u, v, d, w, r0, one, r1, t0], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.V{3n}}, L.P{L.V{4n}, L.P{L.V{5n}, L.V{6n}}}}, L.F{L.P{L.V{4n}, L.P{L.V{6n}, L.V{7n}}}, L.P{L.C{512n}, L.V{8n}}}, L.F{L.V{9n}, L.V{2n}}], L.P{L.C{320n}, L.P{L.P{L.P{L.V{7n}, L.V{0n}}, L.V{1n}}, L.P{L.V{3n}, L.V{9n}}}}, L.P{L.P{L.C{512n}, L.V{5n}}, L.V{8n}}, (cost, (sum.field(path, z, s, me, t, j, f, rest), (charge.tail(s), {==}))))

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
    L.le([u, v, d, w, r0, r1, t0], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.V{0n}}}, L.V{1n}}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}}, L.F{L.P{L.V{2n}, L.V{4n}}, L.P{L.C{512n}, L.V{5n}}}, L.F{L.V{6n}, L.V{0n}}], L.P{L.C{320n}, L.P{L.V{1n}, L.V{6n}}}, L.P{L.P{L.C{512n}, L.V{3n}}, L.V{5n}}, (near.cost(q, z, s, c, t, y, Beside(Nil{}, False{}, n, s, z), Nat.add(w, r0), hy, list.seven(y, z, env.list(Nv.Mask.tail(s), y, z, hy)), go.of(Nil{}, None{}, False{}, n, s, c, w, z, By.Know.nil{}, 2n, nil.seven(z), {==}, kid)), (sum.near(s, z), (charge.tail(s), {==}))))

# The law
# -------

def lam.of(ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, +z: Pc.Size, +n: Nat, +q: Bk.Quan, +raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +r0: Cd.Code, +a0: Cd.Code, +sp: Nv.Spine, +w: Nat, +m: Nat, pends: Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Field.ok(m, ds))), +tree: Pc.Ok(Ws.Path.ok(path, me)),
  body: Pc.Claims(Nv.Lam.rest(Nv.Pend.some(ds)), me, path, n, s, c, w)) ->
  Pc.Claim(ds, me, path, 1n+n, Pc.Out.needs(Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z):
  match ds me path:
    case Nil{} None{} False{}:
      (k1, k0) = body
      (k2, k3) = k0
      Fu.value(raw, z, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, [Nv.Pend.arg{path}], s, c), Nat.add(512n, w),
        (near.of(n, q, path, s, c, w, Pc.Size.small{}, k1), (near.of(n, q, path, s, c, w, Pc.Size.mid{}, k2), near.of(n, q, path, s, c, w, Pc.Size.large{}, k3))))
    case Nil{} None{} True{}:
      Empty.absurd(Pc.Claim(ds, me, path, 1n+n, Pc.Out.needs(Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, tree))
    case Nil{} Some{+k0} +path0:
      Fu.tree(raw, z, path0, k0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(Some{k0}, q, [Nv.Pend.arg{False{}}], s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => arg.of(Some{k0}, path0, n, q, False{}, ds, s, c, w, z, e, p, a, k, late, {==}, tree, h, claim.at(z, ds, Some{k0}, path0, n, s, c, w, body)))
    case Con{Nv.Pend.arg{+t}, +rest} +me0 +path0:
      +ok = {or.left(Pc.Args.ok(rest), pends) : Pc.Ok(Pc.Args.ok(rest))}
      Fu.wait(raw, z, path0, Nv.Pend.arg{t}, rest, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, ds, s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => arg.of(me0, path0, n, q, t, rest, s, c, w, z, e, p, a, k, late, ok, tree, h, claim.at(z, rest, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.two{+t}, +rest} +me0 +path0:
      Fu.wait(raw, z, path0, Nv.Pend.two{t}, rest, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, ds, s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => two.of(me0, path0, n, q, t, rest, s, c, w, z, e, p, a, k, late, tree, h, claim.at(z, Con{Nv.Pend.arg{t}, rest}, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.field{+t}, Con{Nv.Pend.fields{+f, +j}, +rest}} +me0 +path0:
      Fu.wait(raw, z, path0, Nv.Pend.field{t}, Con{Nv.Pend.fields{f, j}, rest}, me0, 1n+n, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me0, q, ds, s, c), Nat.add(512n, w),
        +e => +p => +a => +k => +late => h => field.of(me0, path0, n, q, t, f, j, rest, s, c, w, z, e, p, a, k, late, tree, h, claim.at(z, Con{Nv.Pend.fields{f, j}, rest}, me0, path0, n, s, c, w, body)))
    case Con{Nv.Pend.fields{_, _}, _} +me0 +path0:
      Empty.absurd(Pc.Claim(ds, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{_}, Nil{}} +me0 +path0:
      Empty.absurd(Pc.Claim(ds, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.arg{_}, _}} +me0 +path0:
      Empty.absurd(Pc.Claim(ds, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.two{_}, _}} +me0 +path0:
      Empty.absurd(Pc.Claim(ds, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.field{_}, _}} +me0 +path0:
      Empty.absurd(Pc.Claim(ds, me0, path0, 1n+n, Pc.Out.needs(Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Lam.out(me0, ds, q, Nv.Out{s, c, r0, a0, sp})), Nat.add(512n, w), z), K.ff(Empty, pends))

def Ws.lam(z, ds, me, path, n, q, raw, b, w, m, pends, tree, least, body):
  match b:
    case Nv.Out{+s, +c, +r0, +a0, +sp}:
      lam.of(ds, me, path, z, n, q, raw, s, c, r0, a0, sp, w, m, pends, tree, body)

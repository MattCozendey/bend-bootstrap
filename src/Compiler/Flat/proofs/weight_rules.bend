# flat: what one step of a code costs, whatever the block knows
# ============================================================
#
# One rule for each code that looks at what is known of a value. A list that is not known costs
# its loads, and then its parts are cheap; one that is known is free, and its parts may cost more.
# The rule of open holds for both, so no law has to ask which one it is.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as L
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./bytes.bend as By
import ./weight_place.bend as Pc

# x takes no more bytes than an entry of a list
def Head(x: By.Know, +z: Pc.Size) -> Data:
  {Nat.is_le(By.Price(x, Pc.Size.r(z)), Pc.Size.pick(z, 8n, 8n, 10n)) == True{} : Bool}

def P(x: By.Know, +z: Pc.Size) -> Nat:
  By.Price(x, Pc.Size.r(z))

def most(z: Pc.Size) -> L.Le(8n, Pc.Size.pick(z, 8n, 8n, 10n)):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def head.of(+x: By.Know, +z: Pc.Size, h: L.Le(P(x, z), 8n)) -> Head(x, z):
  K.le.trans(P(x, z), 8n, Pc.Size.pick(z, 8n, 8n, 10n), h, most(z))

# a list takes 8 bytes at most
def eight(x: By.Know, z: Pc.Size, h: Pc.Is.list(x, z)) -> L.Le(P(x, z), 8n):
  match x z:
    case By.Know.at{+w} +z0:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.list{_, _} Pc.Size.small{}:
      {==}
    case By.Know.list{_, _} Pc.Size.mid{}:
      {==}
    case By.Know.list{_, _} Pc.Size.large{}:
      {==}
    case By.Know.nil{} _:
      {==}
    case By.Know.lab{} +z0:
      K.ff(L.Le(P(x, z0), 8n), h)
    case By.Know.imm{} +z0:
      K.ff(L.Le(P(x, z0), 8n), h)

# what the rest may pay for the parts a and b of a list: four times in all, or twice the head
type Pay is Data:
  both{}
  head{}
  three{}

def Pay.of(p: Pay, a: Nat, b: Nat) -> Nat:
  match p:
    case both{}:
      Nat.add(Nat.mul(2n, a), Nat.mul(2n, b))
    case head{}:
      Nat.mul(2n, a)
    case three{}:
      Nat.add(Nat.mul(3n, a), b)

# what the list x pays for that
def Pay.list(p: Pay, x: Nat, r: Nat) -> Nat:
  match p:
    case head{}:
      Nat.add(Nat.add(14n, Nat.mul(6n, r)), Nat.mul(2n, x))
    case _:
      Nat.add(32n, Nat.mul(8n, r))

def Rest(+z: Pc.Size, +d: Cd.Code, +env: List<&2, By.Know>, +k: Nat, +g: Nat, +m: Nat, +p: Pay) -> Type:
  @+a: By.Know -> @+b: By.Know -> Head(a, z) -> Pc.Is.list(b, z) ->
    L.Le(Nat.add(g, Pc.Cost(d, z, By.Env.with(env, [a, b]), k, False{})), Nat.add(Pay.of(p, P(a, z), P(b, z)), m))

# a list that is known
def open.known(z: Pc.Size, p: Pay, +c: Nat, +m: Nat, +a: Nat, +b: Nat, ha: L.Le(a, Pc.Size.pick(z, 8n, 8n, 10n)), hb: L.Le(b, 8n), h: L.Le(c, Nat.add(Pay.of(p, a, b), m))) -> L.Le(c, Nat.add(Pay.list(p, 1n+Pc.Size.r(z), Pc.Size.r(z)), m)):
  match z p:
    case Pc.Size.small{} both{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.P{L.M{2n, L.V{2n}}, L.M{2n, L.V{3n}}}, L.V{1n}}}, L.W{2n, L.V{2n}, L.C{8n}}, L.W{2n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.C{1n}}}, L.V{1n}}, (h, (ha, (hb, {==}))))
    case Pc.Size.small{} head{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.M{2n, L.V{2n}}, L.V{1n}}}, L.W{2n, L.V{2n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.C{1n}}}, L.M{2n, L.C{2n}}}, L.V{1n}}, (h, (ha, {==})))
    case Pc.Size.small{} three{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.P{L.M{3n, L.V{2n}}, L.V{3n}}, L.V{1n}}}, L.W{3n, L.V{2n}, L.C{8n}}, L.W{1n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.C{1n}}}, L.V{1n}}, (h, (ha, (hb, {==}))))
    case Pc.Size.mid{} both{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.P{L.M{2n, L.V{2n}}, L.M{2n, L.V{3n}}}, L.V{1n}}}, L.W{2n, L.V{2n}, L.C{8n}}, L.W{2n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.C{2n}}}, L.V{1n}}, (h, (ha, (hb, {==}))))
    case Pc.Size.mid{} head{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.M{2n, L.V{2n}}, L.V{1n}}}, L.W{2n, L.V{2n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.C{2n}}}, L.M{2n, L.C{3n}}}, L.V{1n}}, (h, (ha, {==})))
    case Pc.Size.mid{} three{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.P{L.M{3n, L.V{2n}}, L.V{3n}}, L.V{1n}}}, L.W{3n, L.V{2n}, L.C{8n}}, L.W{1n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.C{2n}}}, L.V{1n}}, (h, (ha, (hb, {==}))))
    case Pc.Size.large{} both{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.P{L.M{2n, L.V{2n}}, L.M{2n, L.V{3n}}}, L.V{1n}}}, L.W{2n, L.V{2n}, L.C{10n}}, L.W{2n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.C{5n}}}, L.V{1n}}, (h, (ha, (hb, {==}))))
    case Pc.Size.large{} head{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.M{2n, L.V{2n}}, L.V{1n}}}, L.W{2n, L.V{2n}, L.C{10n}}], L.V{0n}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.C{5n}}}, L.M{2n, L.C{6n}}}, L.V{1n}}, (h, (ha, {==})))
    case Pc.Size.large{} three{}:
      L.le([c, m, a, b], [L.F{L.V{0n}, L.P{L.P{L.M{3n, L.V{2n}}, L.V{3n}}, L.V{1n}}}, L.W{3n, L.V{2n}, L.C{10n}}, L.W{1n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.C{5n}}}, L.V{1n}}, (h, (ha, (hb, {==}))))

# one that is not: w bytes push it
def open.new(z: Pc.Size, p: Pay, +g: Nat, +c: Nat, +m: Nat, +w: Nat, hw: L.Le(w, 8n), h: L.Le(Nat.add(g, c), Nat.add(Pay.of(p, 1n+Pc.Size.r(z), 1n+Pc.Size.r(z)), m))) -> L.Le(Nat.add(g, Nat.add(Nat.add(12n, Nat.mul(4n, Pc.Size.r(z))), Nat.add(0n, Nat.add(Nat.mul(2n, w), c)))), Nat.add(Pay.list(p, w, Pc.Size.r(z)), m)):
  match z p:
    case Pc.Size.small{} both{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.M{2n, L.C{2n}}, L.M{2n, L.C{2n}}}, L.V{2n}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{1n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.C{32n}, L.M{8n, L.C{1n}}}, L.V{2n}}, (h, (hw, {==})))
    case Pc.Size.small{} head{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.M{2n, L.C{2n}}, L.V{2n}}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{1n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.C{1n}}}, L.M{2n, L.V{3n}}}, L.V{2n}}, (h, {==}))
    case Pc.Size.small{} three{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.M{3n, L.C{2n}}, L.C{2n}}, L.V{2n}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{1n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.C{32n}, L.M{8n, L.C{1n}}}, L.V{2n}}, (h, (hw, {==})))
    case Pc.Size.mid{} both{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.M{2n, L.C{3n}}, L.M{2n, L.C{3n}}}, L.V{2n}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{2n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.C{32n}, L.M{8n, L.C{2n}}}, L.V{2n}}, (h, (hw, {==})))
    case Pc.Size.mid{} head{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.M{2n, L.C{3n}}, L.V{2n}}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{2n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.C{2n}}}, L.M{2n, L.V{3n}}}, L.V{2n}}, (h, {==}))
    case Pc.Size.mid{} three{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.M{3n, L.C{3n}}, L.C{3n}}, L.V{2n}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{2n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.C{32n}, L.M{8n, L.C{2n}}}, L.V{2n}}, (h, (hw, {==})))
    case Pc.Size.large{} both{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.M{2n, L.C{6n}}, L.M{2n, L.C{6n}}}, L.V{2n}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{5n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.C{32n}, L.M{8n, L.C{5n}}}, L.V{2n}}, (h, (hw, {==})))
    case Pc.Size.large{} head{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.M{2n, L.C{6n}}, L.V{2n}}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{5n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.C{5n}}}, L.M{2n, L.V{3n}}}, L.V{2n}}, (h, {==}))
    case Pc.Size.large{} three{}:
      L.le([g, c, m, w], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.M{3n, L.C{6n}}, L.C{6n}}, L.V{2n}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.P{L.V{0n}, L.P{L.P{L.C{12n}, L.M{4n, L.C{5n}}}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.V{1n}}}}}, L.P{L.P{L.C{32n}, L.M{8n, L.C{5n}}}, L.V{2n}}, (h, (hw, {==})))

def new.head(z: Pc.Size) -> Head(By.Know.loc(Pc.Size.r(z)), z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def new.list(z: Pc.Size) -> Pc.Is.list(By.Know.loc(Pc.Size.r(z)), z):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def open.of(x: By.Know, +z: Pc.Size, +d: Cd.Code, +env: List<&2, By.Know>, +k: Nat, +g: Nat, +m: Nat, +p: Pay, +hx: Pc.Is.list(x, z), h: Rest(z, d, env, k, g, m, p)) ->
  L.Le(Nat.add(g, By.Open.cost(x, Pc.Size.r(z), Pc.Size.o(z), False{}, a => b => l => Pc.Cost(d, z, By.Env.with(env, [a, b]), k, l))), Nat.add(Pay.list(p, P(x, z), Pc.Size.r(z)), m)):
  match x:
    case By.Know.list{+a, +b}:
      (+ha, +hb) = hx
      open.known(z, p, Nat.add(g, Pc.Cost(d, z, By.Env.with(env, [a, b]), k, False{})), m, P(a, z), P(b, z), ha, eight(b, z, hb), h(a, b, ha, hb))
    case By.Know.at{+w}:
      +v = By.Know.loc(Pc.Size.r(z))
      open.new(z, p, g, Pc.Cost(d, z, By.Env.with(env, [v, v]), k, False{}), m, w, eight(x, z, hx), h(v, v, new.head(z), new.list(z)))
    case By.Know.nil{}:
      +v = By.Know.loc(Pc.Size.r(z))
      open.new(z, p, g, Pc.Cost(d, z, By.Env.with(env, [v, v]), k, False{}), m, 8n, {==}, h(v, v, new.head(z), new.list(z)))
    case By.Know.lab{}:
      K.ff(L.Le(Nat.add(g, By.Open.cost(x, Pc.Size.r(z), Pc.Size.o(z), False{}, a => b => l => Pc.Cost(d, z, By.Env.with(env, [a, b]), k, l))), Nat.add(Pay.list(p, P(x, z), Pc.Size.r(z)), m)), hx)
    case By.Know.imm{}:
      K.ff(L.Le(Nat.add(g, By.Open.cost(x, Pc.Size.r(z), Pc.Size.o(z), False{}, a => b => l => Pc.Cost(d, z, By.Env.with(env, [a, b]), k, l))), Nat.add(Pay.list(p, P(x, z), Pc.Size.r(z)), m)), hx)

# a list taken apart, and then the code d
def open(+z: Pc.Size, +i: Nat, +d: Cd.Code, +env: List<&2, By.Know>, +k: Nat, +g: Nat, +m: Nat, +p: Pay, +hx: Pc.Is.list(By.Atom.know(Cd.Atom.loc{i}, env), z), h: Rest(z, d, env, k, g, m, p)) ->
  L.Le(Nat.add(g, Pc.Cost(Cd.Code.open{Cd.Atom.loc{i}, d}, z, env, k, False{})), Nat.add(Pay.list(p, P(By.Atom.know(Cd.Atom.loc{i}, env), z), Pc.Size.r(z)), m)):
  open.of(By.Atom.know(Cd.Atom.loc{i}, env), z, d, env, k, g, m, p, hx, h)

def max.sum(a: Nat, b: Nat) -> L.Le(Nat.max(a, b), Nat.add(a, b)):
  match a b:
    case 0n +b0:
      K.le.refl(b0)
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : L.Le(p, _)
      K.le.refl(p)
    case 1n+(+p) 1n+(+q):
      K.le.trans(Nat.max(p, q), Nat.add(p, q), Nat.add(p, 1n+q), max.sum(p, q), K.le.mono(p, q, 1n+q, K.le.succ(q, q, K.le.refl(q))))

# a test of a label, known or not
def mat.of(x: By.Know, +r: Nat, +o: Nat, +h: Nat, +m: Nat) -> L.Le(By.Mat.cost(x, r, o, False{}, h, m), Nat.add(Nat.add(25n, Nat.mul(2n, By.Price(x, r))), Nat.add(h, m))):
  match x:
    case By.Know.lab{}:
      K.le.trans(Nat.max(h, m), Nat.add(h, m), Nat.add(Nat.add(25n, 16n), Nat.add(h, m)), max.sum(h, m), L.le([h, m], [], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.C{25n}, L.C{16n}}, L.P{L.V{0n}, L.V{1n}}}, {==}))
    case By.Know.at{+w}:
      L.le([h, m, w], [], L.P{L.C{25n}, L.P{L.C{0n}, L.P{L.M{2n, L.V{2n}}, L.P{L.V{0n}, L.V{1n}}}}}, L.P{L.P{L.C{25n}, L.M{2n, L.V{2n}}}, L.P{L.V{0n}, L.V{1n}}}, {==})
    case By.Know.list{_, _}:
      L.le([h, m, r], [], L.P{L.C{25n}, L.P{L.C{0n}, L.P{L.M{2n, L.P{L.C{1n}, L.V{2n}}}, L.P{L.V{0n}, L.V{1n}}}}}, L.P{L.P{L.C{25n}, L.M{2n, L.P{L.C{1n}, L.V{2n}}}}, L.P{L.V{0n}, L.V{1n}}}, {==})
    case By.Know.nil{}:
      L.le([h, m], [], L.P{L.C{25n}, L.P{L.C{0n}, L.P{L.M{2n, L.C{8n}}, L.P{L.V{0n}, L.V{1n}}}}}, L.P{L.P{L.C{25n}, L.M{2n, L.C{8n}}}, L.P{L.V{0n}, L.V{1n}}}, {==})
    case By.Know.imm{}:
      L.le([h, m], [], L.P{L.C{25n}, L.P{L.C{0n}, L.P{L.M{2n, L.C{8n}}, L.P{L.V{0n}, L.V{1n}}}}}, L.P{L.P{L.C{25n}, L.M{2n, L.C{8n}}}, L.P{L.V{0n}, L.V{1n}}}, {==})

# a function that takes a live argument or a dead one, and is stuck with the other
def expect(dead: Bool, +i: Nat, +c: Cd.Code, +z: Pc.Size, +env: List<&2, By.Know>, +k: Nat) ->
  L.Le(Pc.Cost(Nv.Code.expect(dead, Cd.Atom.loc{i}, c), z, env, k, False{}), Nat.add(Nat.add(27n, Nat.mul(2n, P(By.Atom.know(Cd.Atom.loc{i}, env), z))), Pc.Cost(c, z, env, k, False{}))):
  match dead:
    case True{}:
      +x = By.Atom.know(Cd.Atom.loc{i}, env)
      +y = Pc.Cost(c, z, env, k, False{})
      L.le([By.Mat.cost(x, Pc.Size.r(z), Pc.Size.o(z), False{}, y, 2n), P(x, z), y], [L.F{L.V{0n}, L.P{L.P{L.C{25n}, L.M{2n, L.V{1n}}}, L.P{L.V{2n}, L.C{2n}}}}], L.V{0n}, L.P{L.P{L.C{27n}, L.M{2n, L.V{1n}}}, L.V{2n}}, (mat.of(x, Pc.Size.r(z), Pc.Size.o(z), y, 2n), {==}))
    case False{}:
      +x = By.Atom.know(Cd.Atom.loc{i}, env)
      +y = Pc.Cost(c, z, env, k, False{})
      L.le([By.Mat.cost(x, Pc.Size.r(z), Pc.Size.o(z), False{}, 2n, y), P(x, z), y], [L.F{L.V{0n}, L.P{L.P{L.C{25n}, L.M{2n, L.V{1n}}}, L.P{L.C{2n}, L.V{2n}}}}], L.V{0n}, L.P{L.P{L.C{27n}, L.M{2n, L.V{1n}}}, L.V{2n}}, (mat.of(x, Pc.Size.r(z), Pc.Size.o(z), 2n, y), {==}))

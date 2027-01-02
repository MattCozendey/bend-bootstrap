# flat: a function that takes a pair, the empty one, and terms that take no argument
# ==================================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kt
import ./weight_fun.bend as Fu
import ./weight_lam.bend as La
import ./weight_rules.bend as W

# Its code
# --------

# an argument, whose quantity the code tests

# Arguments on the path
# ---------------------

# a term on the path whose part is not may take one argument
def Extra(path: Bool, on: Bool, z: Pc.Size) -> Nat:
  match path on:
    case True{} False{}:
      Pc.Path.pay(path, 1n, z)
    case _ _:
      0n

def pays(path: Bool, on: Bool, z: Pc.Size, +n: Nat, +m: Nat, h: Pc.Ok(Ws.Prj.pays(path, on, n, m))) -> {Nat.is_le(Pc.Path.pay(path, m, z), Nat.add(Pc.Path.pay(on, n, z), Extra(path, on, z))) == True{} : Bool}:
  match path on z:
    case False{} False{} _:
      {==}
    case False{} True{} +z0:
      K.ff({Nat.is_le(0n, Nat.add(Pc.Path.pay(on, n, z0), 0n)) == on : Bool}, h)
    case True{} True{} Pc.Size.small{}:
      L.le([m, n], [L.W{278n, L.V{0n}, L.V{1n}}], L.M{278n, L.V{0n}}, L.P{L.M{278n, L.V{1n}}, L.C{0n}}, (h, {==}))
    case True{} False{} Pc.Size.small{}:
      L.le([m], [L.W{278n, L.V{0n}, L.C{1n}}], L.M{278n, L.V{0n}}, L.P{L.C{0n}, L.C{278n}}, (h, {==}))
    case True{} True{} Pc.Size.mid{}:
      L.le([m, n], [L.W{273n, L.V{0n}, L.V{1n}}], L.M{273n, L.V{0n}}, L.P{L.M{273n, L.V{1n}}, L.C{0n}}, (h, {==}))
    case True{} False{} Pc.Size.mid{}:
      L.le([m], [L.W{273n, L.V{0n}, L.C{1n}}], L.M{273n, L.V{0n}}, L.P{L.C{0n}, L.C{273n}}, (h, {==}))
    case True{} True{} Pc.Size.large{}:
      L.le([m, n], [L.W{12n, L.V{0n}, L.V{1n}}], L.M{12n, L.V{0n}}, L.P{L.M{12n, L.V{1n}}, L.C{0n}}, (h, {==}))
    case True{} False{} Pc.Size.large{}:
      L.le([m], [L.W{12n, L.V{0n}, L.C{1n}}], L.M{12n, L.V{0n}}, L.P{L.C{0n}, L.C{12n}}, (h, {==}))

# a part is on the path only when the term is
def prj.on(path: Bool, on: Bool, +n: Nat, +m: Nat, h: Pc.Ok(Ws.Prj.pays(path, on, n, m))) -> Pc.Ok(Bool.or(Bool.not(on), path)):
  match path on:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ff(Pc.Ok(Bool.or(Bool.not(on), path)), h)

def arg.of(+me: Pc.Me(), +path: Bool, +on: Bool, +n: Nat, +m: Nat, +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)), h: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, on, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(Nat.add(256n, w), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, +hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +v = Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, on, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z)
  +x = Pc.Path.pay(on, n, z)
  +y = Pc.Path.pay(path, m, z)
  +i = Extra(path, on, z)
  +u = Pc.Charge(s)
  +d = Pc.Size.pick(z, 63n, 69n, 87n)
  +cost = {(+r = Pc.Size.r(z); +c1 = {Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{4n}, Nv.Atom.all()], c} : Cd.Code}; +c2 = Nv.Code.expect(False{}, Cd.Atom.loc{3n}, c1); %La.by.r(z, 57n, 6n) : L.Le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, False{})), Nat.add(_, Nat.add(w, r0))); +all = {W.open(z, 1n, c2, [e, p, a], k, La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), Nat.add(27n, Nat.add(w, r0)), W.head{}, hp, +f2 => +l => hf => hl2 => L.le([La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), Pc.Cost(c2, z, [e, p, a, f2, l], k, False{}), Pc.Cost(c, z, [e, l, a], k, False{}), W.P(f2, z), Nat.add(w, r0)], [L.F{L.V{1n}, L.P{L.P{L.C{27n}, L.M{2n, L.V{3n}}}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{4n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.M{2n, L.V{3n}}, L.P{L.C{27n}, L.V{4n}}}, (W.expect(False{}, 3n, c1, z, [e, p, a, f2, l], k), (La.go.of(Con{Nv.Pend.two{t}, rest}, me, on, n, s, c, w, z, a, k, Pc.a.to(path, on, a, z, ha, prj.on(path, on, n, m, pay)), hk, kid)(e, l, he, hl2), {==})))) : L.Le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), Pc.Cost(Cd.Code.open{Nv.Atom.p(), c2}, z, [e, p, a], k, False{})), Nat.add(Nat.add(Nat.add(14n, Nat.mul(6n, r)), Nat.mul(2n, W.P(p, z))), Nat.add(27n, Nat.add(w, r0))))}; L.le([Nat.add(La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), Pc.Cost(Cd.Code.open{Nv.Atom.p(), c2}, z, [e, p, a], k, False{})), r, Nat.add(w, r0), W.P(p, z)], [L.F{L.V{0n}, L.P{L.P{L.P{L.C{14n}, L.M{6n, L.V{1n}}}, L.M{2n, L.V{3n}}}, L.P{L.C{27n}, L.V{2n}}}}, L.W{2n, L.V{3n}, L.C{8n}}], L.V{0n}, L.P{L.P{L.C{57n}, L.M{6n, L.V{1n}}}, L.V{2n}}, (all, (W.eight(p, z, hp), {==})))) : {Nat.is_le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), v), Nat.add(d, Nat.add(w, r0))) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(y, 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, _), u))), Nat.add(Nat.add(256n, w), r1)) == True{} : Bool}
  L.le([x, u, v, d, w, r0, i, r1, y], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.C{0n}}, L.V{1n}}}, L.V{2n}}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}}, L.F{L.P{L.V{3n}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.C{256n}, L.V{7n}}}, L.F{L.V{8n}, L.P{L.V{0n}, L.V{6n}}}], L.P{L.C{320n}, L.P{L.P{L.V{8n}, L.C{0n}}, L.P{L.V{2n}, L.V{1n}}}}, L.P{L.P{L.C{256n}, L.V{4n}}, L.V{7n}}, (cost, ({\{False: \{False: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{True: +s0 => +z0 => h4 => K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 63n, 69n, 87n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, True{}, s0, z0), 0n)), Nat.add(256n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, h4); \{}}}; \{True: \{True: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{False: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{}}}; \{}}} : @path2: Bool -> @on2: Bool -> @s2: List<&2, Bool> -> @z2: Pc.Size -> @h4: Pc.Ok(Ws.Prj.pays(path2, on2, n, m)) -> {Nat.is_le(Nat.add(Pc.Size.pick(z2, 63n, 69n, 87n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, on2, s2, z2), Extra(path2, on2, z2))), Nat.add(256n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path2, s2, z2))) == True{} : Bool}}(path, on, s, z, pay), (pays(path, on, z, n, m, pay), {==}))))

def two.of(+me: Pc.Me(), +path: Bool, +on: Bool, +n: Nat, +m: Nat, +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)), h: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(Nat.add(256n, w), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +v = Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z)
  +x = Pc.Path.pay(on, n, z)
  +y = Pc.Path.pay(path, m, z)
  +i = Extra(path, on, z)
  +u = Pc.Charge(s)
  +d = Pc.Size.pick(z, 139n, 162n, 231n)
  +cost = {(+r = Pc.Size.r(z); +v2 = By.Know.load(r); +c2 = {Cd.Code.split{False{}, Cd.Atom.loc{3n}, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{9n}, Nv.Atom.all()], c}}}}} : Cd.Code}; %La.by.r(z, 116n, 23n) : L.Le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, False{})), Nat.add(_, Nat.add(w, r0))); +m1 = Nat.add(Nat.add(84n, Nat.mul(15n, r)), Nat.add(w, r0)); +all = {W.open(z, 1n, c2, [e, p, a], k, La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), m1, W.three{}, hp, +f2 => +l => hf => +hl2 => (+q = {By.Know.list{v2, By.Know.list{By.Know.lab{}, By.Know.list{v2, l}}} : By.Know}; L.le([La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), Pc.Cost(c, z, [e, q, a], k, False{}), W.P(f2, z), W.P(l, z), r, Nat.add(w, r0)], [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{5n}}], L.P{L.V{0n}, L.P{L.P{L.C{46n}, L.M{5n, L.V{4n}}}, L.P{L.M{3n, L.V{2n}}, L.P{L.P{L.C{6n}, L.M{2n, L.V{4n}}}, L.P{L.C{0n}, L.P{L.P{L.C{5n}, L.V{4n}}, L.P{L.V{3n}, L.P{L.P{L.C{6n}, L.M{2n, L.V{4n}}}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.P{L.C{1n}, L.V{4n}}, L.P{L.P{L.C{6n}, L.M{2n, L.V{4n}}}, L.P{L.C{0n}, L.P{L.P{L.C{5n}, L.V{4n}}, L.P{L.P{L.C{1n}, L.V{4n}}, L.V{1n}}}}}}}}}}}}}}}}, L.P{L.P{L.M{3n, L.V{2n}}, L.V{3n}}, L.P{L.P{L.C{84n}, L.M{15n, L.V{4n}}}, L.V{5n}}}, (La.go.of(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on, n, s, c, w, z, a, k, Pc.a.to(path, on, a, z, ha, prj.on(path, on, n, m, pay)), hk, kid)(e, q, he, (La.load.head(z), (W.head.of(By.Know.lab{}, z, {==}), (La.load.head(z), hl2)))), {==})))) : L.Le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), Pc.Cost(Cd.Code.open{Nv.Atom.p(), c2}, z, [e, p, a], k, False{})), Nat.add(Nat.add(32n, Nat.mul(8n, r)), m1))}; L.le([Nat.add(La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), Pc.Cost(Cd.Code.open{Nv.Atom.p(), c2}, z, [e, p, a], k, False{})), r, Nat.add(w, r0)], [L.F{L.V{0n}, L.P{L.P{L.C{32n}, L.M{8n, L.V{1n}}}, L.P{L.P{L.C{84n}, L.M{15n, L.V{1n}}}, L.V{2n}}}}], L.V{0n}, L.P{L.P{L.C{116n}, L.M{23n, L.V{1n}}}, L.V{2n}}, (all, {==}))) : {Nat.is_le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), v), Nat.add(d, Nat.add(w, r0))) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(y, 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, _), u))), Nat.add(Nat.add(256n, w), r1)) == True{} : Bool}
  L.le([x, u, v, d, w, r0, i, r1, y], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.C{0n}}, L.V{1n}}}, L.V{2n}}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}}, L.F{L.P{L.V{3n}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.C{256n}, L.V{7n}}}, L.F{L.V{8n}, L.P{L.V{0n}, L.V{6n}}}], L.P{L.C{320n}, L.P{L.P{L.V{8n}, L.C{0n}}, L.P{L.V{2n}, L.V{1n}}}}, L.P{L.P{L.C{256n}, L.V{4n}}, L.V{7n}}, (cost, ({\{False: \{False: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{True: +s0 => +z0 => h4 => K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 139n, 162n, 231n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, True{}, s0, z0), 0n)), Nat.add(256n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, h4); \{}}}; \{True: \{True: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{False: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{}}}; \{}}} : @path2: Bool -> @on2: Bool -> @s2: List<&2, Bool> -> @z2: Pc.Size -> @h4: Pc.Ok(Ws.Prj.pays(path2, on2, n, m)) -> {Nat.is_le(Nat.add(Pc.Size.pick(z2, 139n, 162n, 231n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on2, s2, z2), Extra(path2, on2, z2))), Nat.add(256n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path2, s2, z2))) == True{} : Bool}}(path, on, s, z, pay), (pays(path, on, z, n, m, pay), {==}))))

def fields.of(+me: Pc.Me(), +path: Bool, +on: Bool, +n: Nat, +m: Nat, +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)), h: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), Pc.Fields.all(1n+f, z)), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(Nat.add(256n, w), Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +v = Pc.Cost(Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, path, s, z)
  +x = Pc.Path.pay(on, n, z)
  +y = Pc.Path.pay(path, m, z)
  +i = Extra(path, on, z)
  +u = Pc.Charge(s)
  +d = Pc.Size.pick(z, 80n, 80n, 112n)
  +q = Pc.Fields.all(f, z)
  +q1 = Pc.Fields.all(1n+f, z)
  ks = {La.go.of(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on, n, s, c, w, z, a, k, Pc.a.to(path, on, a, z, ha, prj.on(path, on, n, m, pay)), hk, kid) : La.Go(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, s, c, a, k, La.Beside(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, on, n, s, z), Nat.add(w, r0), z)}
  +cost = {ks(e, p, he, hp) : {Nat.is_le(Nat.add(La.Beside(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, on, n, s, z), v), Nat.add(w, r0)) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(y, Pc.Fields.all(1n+f, z)), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), z, [e, p, a], k, _), u))), Nat.add(Nat.add(256n, w), r1)) == True{} : Bool}
  L.le([x, q, u, v, w, r0, q1, d, i, r1, y], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}, L.F{L.V{6n}, L.P{L.V{7n}, L.V{1n}}}, L.F{L.P{L.V{7n}, L.P{L.V{5n}, L.V{8n}}}, L.P{L.C{256n}, L.V{9n}}}, L.F{L.V{10n}, L.P{L.V{0n}, L.V{8n}}}], L.P{L.C{320n}, L.P{L.P{L.V{10n}, L.V{6n}}, L.P{L.V{3n}, L.V{2n}}}}, L.P{L.P{L.C{256n}, L.V{4n}}, L.V{9n}}, (cost, ({\{Pc.Size.small: L.le([f], Nil{}, L.M{80n, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{80n}, L.M{80n, L.V{0n}}}, {==}); \{Pc.Size.mid: L.le([f], Nil{}, L.M{80n, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{80n}, L.M{80n, L.V{0n}}}, {==}); \{Pc.Size.large: L.le([f], Nil{}, L.M{112n, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{112n}, L.M{112n, L.V{0n}}}, {==}); \{}}}} : @z3: Pc.Size -> {Nat.is_le(Pc.Fields.all(1n+f, z3), Nat.add(Pc.Size.pick(z3, 80n, 80n, 112n), Pc.Fields.all(f, z3))) == True{} : Bool}}(z), ({\{False: \{False: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{True: +s0 => +z0 => h4 => K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 80n, 80n, 112n), Nat.add(Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, True{}, s0, z0), 0n)), Nat.add(256n, Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, h4); \{}}}; \{True: \{True: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{False: \{Nil: \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: h4 => {==}; \{Pc.Size.mid: h4 => {==}; \{Pc.Size.large: h4 => {==}; \{}}}}; \{}}}; \{}}}; \{}}} : @path2: Bool -> @on2: Bool -> @s2: List<&2, Bool> -> @z2: Pc.Size -> @h4: Pc.Ok(Ws.Prj.pays(path2, on2, n, m)) -> {Nat.is_le(Nat.add(Pc.Size.pick(z2, 80n, 80n, 112n), Nat.add(Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on2, s2, z2), Extra(path2, on2, z2))), Nat.add(256n, Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, path2, s2, z2))) == True{} : Bool}}(path, on, s, z, pay), (pays(path, on, z, n, m, pay), {==})))))

def near.of(+n: Nat, +t: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, kid: Pc.Claim([Nv.Pend.two{t}], None{}, False{}, n, s, c, w, z)) -> Fu.Body(s, Nv.Prj.code([Nv.Pend.arg{t}], c), Nat.add(256n, w), z):
  +y => +hy =>
    +v = Fu.Near.cost(Nv.Prj.code([Nv.Pend.arg{t}], c), y, z)
    +u = Pc.Charge(s)
    +r0 = Pc.Pot([Nv.Pend.two{t}], None{}, False{}, s, z)
    +r1 = Fu.Near.pot(s, z)
    L.le([u, v, w, r0, r1], [L.F{L.P{L.P{L.C{320n}, L.P{L.P{L.C{0n}, L.C{0n}}, L.V{0n}}}, L.V{1n}}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{3n}}}}, L.F{L.P{L.C{2n}, L.V{3n}}, L.P{L.C{256n}, L.V{4n}}}], L.P{L.C{320n}, L.P{L.V{1n}, L.V{0n}}}, L.P{L.P{L.C{256n}, L.V{2n}}, L.V{4n}}, ((+l = {By.Know.list{By.Know.at{2n}, By.Know.nil{}} : By.Know}; +c1 = {Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{4n}, Nv.Atom.all()], c} : Cd.Code}; L.le([La.Beside([Nv.Pend.two{t}], False{}, n, s, z), Fu.Near.cost(Nv.Prj.code([Nv.Pend.arg{t}], c), y, z), Pc.Cost(c, z, [y, l, By.Know.nil{}], 2n, False{}), Nat.add(w, r0)], [L.F{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{2n}, L.V{3n}}, (La.near.test(False{}, c1, y, z), (La.go.of([Nv.Pend.two{t}], None{}, False{}, n, s, c, w, z, By.Know.nil{}, 2n, La.nil.seven(z), {==}, kid)(y, l, hy, (W.head.of(By.Know.at{2n}, z, {==}), {==})), {==})))), ({\{Nil: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{Con: _ => _ => \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}} : @s2: List<&2, Bool> -> @z2: Pc.Size -> {Nat.is_le(Nat.add(2n, Pc.Pot([Nv.Pend.two{t}], None{}, False{}, s2, z2)), Nat.add(256n, Fu.Near.pot(s2, z2))) == True{} : Bool}}(s, z), {==})))

def prj.of(ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, on: Bool, +z: Pc.Size, +n: Nat, +m: Nat, +raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +r0: Cd.Code, +a0: Cd.Code, +sp: Nv.Spine, +w: Nat, +f0: Nat, pends: Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Fields.ok(1n+f0, ds))), tree: Pc.Ok(Ws.Path.ok(path, me)), +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)),
  body: Pc.Claims(Nv.Prj.rest(Nv.Pend.some(ds)), me, on, n, s, c, w)) ->
  Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z):
  match ds me path on:
    case Nil{} None{} False{} False{}:
      (k1, k0) = body
      (k2, k3) = k0
      Fu.value(raw, z, m, path, s, Nv.Prj.code([Nv.Pend.arg{path}], c), Nat.add(256n, w), (near.of(n, path, s, c, w, Pc.Size.small{}, k1), (near.of(n, path, s, c, w, Pc.Size.mid{}, k2), near.of(n, path, s, c, w, Pc.Size.large{}, k3))))
    case Nil{} None{} False{} True{}:
      Empty.absurd(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, pay))
    case Nil{} None{} True{} +on0:
      Empty.absurd(Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, tree))
    case Nil{} Some{+k0} +path0 +on0:
      Fu.tree(raw, z, path0, k0, m, False{}, s, Nv.Prj.code([Nv.Pend.arg{False{}}], c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => arg.of(Some{k0}, path0, on0, n, m, False{}, 0n, ds, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, [Nv.Pend.two{False{}}], Some{k0}, on0, n, s, c, w, body)))
    case Con{Nv.Pend.arg{+t}, +rest} +me0 +path0 +on0:
      Fu.wait(raw, z, path0, Nv.Pend.arg{t}, rest, me0, m, False{}, s, Nv.Prj.code(ds, c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => arg.of(me0, path0, on0, n, m, t, 0n, rest, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, Con{Nv.Pend.two{t}, rest}, me0, on0, n, s, c, w, body)))
    case Con{Nv.Pend.two{+t}, +rest} +me0 +path0 +on0:
      Fu.wait(raw, z, path0, Nv.Pend.two{t}, rest, me0, m, False{}, s, Nv.Prj.code(ds, c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => two.of(me0, path0, on0, n, m, t, 0n, rest, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me0, on0, n, s, c, w, body)))
    case Con{Nv.Pend.fields{1n+(+f), +t}, +rest} +me0 +path0 +on0:
      Fu.wait(raw, z, path0, Nv.Pend.fields{1n+f, t}, rest, me0, m, False{}, s, Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => fields.of(me0, path0, on0, n, m, t, f, rest, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me0, on0, n, s, c, w, body)))
    case Con{Nv.Pend.fields{0n, _}, _} +me0 +path0 +on0:
      Empty.absurd(Pc.Claim(ds, me0, path0, m, Pc.Out.needs(Nv.Prj.out(me0, ds, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me0, ds, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{_}, _} +me0 +path0 +on0:
      Empty.absurd(Pc.Claim(ds, me0, path0, m, Pc.Out.needs(Nv.Prj.out(me0, ds, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me0, ds, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, pends))

def Ws.prj(z, ds, me, path, on, n, m, raw, b, w, f, pends, tree, pay, least, body):
  match b:
    case Nv.Out{+s, +c, +r0, +a0, +sp}:
      prj.of(ds, me, path, on, z, n, m, raw, s, c, r0, a0, sp, w, f, pends, tree, pay, body)

# The function that no label reaches
# ----------------------------------

def none.body(z: Pc.Size) -> Fu.Body(Nil{}, Cd.Code.stuck{}, 192n, z):
  match z:
    case Pc.Size.small{}:
      +y => +hy => {==}
    case Pc.Size.mid{}:
      +y => +hy => {==}
    case Pc.Size.large{}:
      +y => +hy => {==}

def none.nil(path: Bool, z: Pc.Size, late: Bool, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, me: Pc.Me(), h: K.P2(K.P2({e == By.Know.nil{} : By.Know}, Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool}))) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 0n, z), Pc.Fields.pay(Nil{}, z)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z, [e, p, a], k, late), 0n))), Nat.add(192n, Pc.Pot(Nil{}, me, path, Nil{}, z))) == True{} : Bool}:
  match path z late me:
    case False{} Pc.Size.small{} False{} None{}:
      {==}
    case False{} Pc.Size.small{} False{} Some{_}:
      {==}
    case False{} Pc.Size.mid{} False{} None{}:
      {==}
    case False{} Pc.Size.mid{} False{} Some{_}:
      {==}
    case False{} Pc.Size.large{} False{} None{}:
      {==}
    case False{} Pc.Size.large{} False{} Some{_}:
      {==}
    case True{} Pc.Size.small{} False{} None{}:
      {==}
    case True{} Pc.Size.small{} False{} Some{_}:
      {==}
    case True{} Pc.Size.mid{} False{} None{}:
      {==}
    case True{} Pc.Size.mid{} False{} Some{_}:
      {==}
    case True{} Pc.Size.large{} False{} None{}:
      {==}
    case True{} Pc.Size.large{} False{} Some{_}:
      {==}
    case +path0 +z0 True{} +me0:
      (_, h2) = h
      (_, hl) = h2
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(Nil{}, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, late), 0n))), Nat.add(192n, Pc.Pot(Nil{}, me0, path0, Nil{}, z0))) == late : Bool}, Equal.sym(Bool, late, False{}, hl))

def none.own(+ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, z: Pc.Size, late: Bool, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, ok: Pc.Ok(Pc.Pends.ok(ds)), h: K.P2(K.P2({e == By.Know.nil{} : By.Know}, Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool}))) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 0n, z), Pc.Fields.pay(ds, z)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z, [e, p, a], k, late), 0n))), Nat.add(192n, Pc.Pot(ds, me, path, Nil{}, z))) == True{} : Bool}:
  match ds me path z late:
    case Con{Nv.Pend.arg{_}, _} None{} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} +me0 +path0 +z0 True{}:
      (_, h2) = h
      (_, hl) = h2
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(ds, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, late), 0n))), Nat.add(192n, Pc.Pot(ds, me0, path0, Nil{}, z0))) == late : Bool}, Equal.sym(Bool, late, False{}, hl))
    case Con{Nv.Pend.two{_}, _} None{} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} +me0 +path0 +z0 True{}:
      (_, h2) = h
      (_, hl) = h2
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(ds, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, late), 0n))), Nat.add(192n, Pc.Pot(ds, me0, path0, Nil{}, z0))) == late : Bool}, Equal.sym(Bool, late, False{}, hl))
    case Con{Nv.Pend.field{_}, _} +me0 +path0 +z0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(ds, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, late0), 0n))), Nat.add(192n, Pc.Pot(ds, me0, path0, Nil{}, z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{_, _}, _} +me0 +path0 +z0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(ds, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, late0), 0n))), Nat.add(192n, Pc.Pot(ds, me0, path0, Nil{}, z0))) == True{} : Bool}, ok)
    case Nil{} None{} +path0 +z0 +late0:
      none.nil(path0, z0, late0, e, p, a, k, me, h)
    case Nil{} Some{+k0} +path0 +z0 +late0:
      none.nil(path0, z0, late0, e, p, a, k, me, h)

def efq.of(ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, +z: Pc.Size, +raw: Bool, ok: Pc.Ok(Pc.Pends.ok(ds)), tree: Pc.Ok(Ws.Path.ok(path, me))) ->
  Pc.Claim(ds, me, path, 0n, Pc.Out.needs(Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{})), Pc.Out.of(raw, Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{})), 192n, z):
  match ds me path:
    case Nil{} None{} False{}:
      Fu.value(raw, z, 0n, path, ds, Cd.Code.stuck{}, 192n, (none.body(Pc.Size.small{}), (none.body(Pc.Size.mid{}), none.body(Pc.Size.large{}))))
    case Nil{} None{} True{}:
      Empty.absurd(Pc.Claim(ds, me, path, 0n, Pc.Out.needs(Nv.Fun.out(ds, me, False{}, ds, Cd.Code.stuck{})), Pc.Out.of(raw, Nv.Fun.out(ds, me, False{}, ds, Cd.Code.stuck{})), 192n, z), K.ff(Empty, tree))
    case Nil{} Some{+k0} +path0:
      Fu.tree(raw, z, path0, k0, 0n, False{}, ds, Cd.Code.stuck{}, 192n, +e => +p => +a => +k => +late => h => none.own([Nv.Pend.arg{False{}}], me, path0, z, late, e, p, a, k, {==}, h))
    case Con{+d, +rest} +me0 +path0:
      +ok0 = ok
      Fu.wait(raw, z, path0, d, rest, me0, 0n, False{}, Nil{}, Cd.Code.stuck{}, 192n, +e => +p => +a => +k => +late => h => none.own(ds, me0, path0, z, late, e, p, a, k, ok0, h))

def Ws.efq(z, ds, me, path, raw, pends, tree):
  efq.of(ds, me, path, z, raw, pends, tree)

# A term that takes no argument on the path
# -----------------------------------------

def none.pot(ds: List<&2, Nv.Pend>, me: Pc.Me(), s: List<&2, Bool>, z: Pc.Size, tree: Pc.Ok(Nv.Me.tree(me))) -> {Nat.is_le(Nat.add(Pc.Path.pay(True{}, 0n, z), Pc.Pot(ds, me, False{}, s, z)), Pc.Pot(ds, me, True{}, s, z)) == True{} : Bool}:
  match ds me s z:
    case Nil{} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case +ds0 None{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, 0n, z0), Pc.Pot(ds0, me, False{}, s0, z0)), Pc.Pot(ds0, me, True{}, s0, z0)) == True{} : Bool}, tree)

def Ws.none(z, ds, me, s, c, w, tree, own):
  +e => +p => +a => +k => +late => h =>
    +x = Pc.Path.pay(True{}, 0n, z)
    +f = Pc.Fields.pay(ds, z)
    +v = Nat.add(Pc.Cost(c, z, Pc.Env.of(ds, me, e, p, a), k, late), Pc.Charge(s))
    +r0 = Pc.Pot(ds, me, False{}, s, z)
    +r1 = Pc.Pot(ds, me, True{}, s, z)
    L.le([f, v, w, r0, x, r1], [L.F{L.P{L.C{320n}, L.P{L.P{L.C{0n}, L.V{0n}}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.P{L.V{4n}, L.V{3n}}, L.V{5n}}], L.P{L.C{320n}, L.P{L.P{L.V{4n}, L.V{0n}}, L.V{1n}}}, L.P{L.V{2n}, L.V{5n}}, (own(e, p, a, k, late, Pc.place.off(ds, me, True{}, s, e, p, a, k, late, z, h)), (none.pot(ds, me, s, z, tree), {==})))

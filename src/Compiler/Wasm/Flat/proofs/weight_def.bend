# flat: a def takes at most 64 bytes for each of its nodes
# =======================================================
#
# From the claim for its term (weight_term.bend), the bytes that a code really takes
# (bytes_spec.bend), the fixed blocks and the two small sides (weight_spec.bend).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Code/impl.bend as Cd
import ../../../Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Face/impl.bend as Fc
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_spec.bend as Bs
import ../../../Flat/proofs/slim.bend as Sm
import ../../../Flat/proofs/plain.bend as Pl
import ../../../Flat/proofs/plain_each.bend as Pe
import ../../Object/impl.bend as Ob
import ../../../Select/impl.bend as Sl
import ../../../Flat/proofs/weight_place.bend as Pc
import ../../../Flat/proofs/weight_spec.bend as Ws
import ../../../Flat/proofs/weight_kit.bend as Kt
import ../../../Flat/proofs/weight_term.bend as Te
import ../../../Flat/proofs/names.bend as Na
import ./bare_once.bend as Bo
import ./few.bend as Fe
import ../../../Flat/proofs/few_flat.bend as F
import ../../../Flat/proofs/few_code.bend as C
import ../../../Flat/proofs/few_select.bend as S
# the proofs of the laws that are used here
import ./weight_spec.bend as prw
import ./plain.bend as Pla
import ./spec.bend as prs
import ./weight_sides.bend as Q1
import ./bytes_real.bend as Q2
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/divide.bend as Dv
import ./weight_load.bend as Wei
import ./terms.bend as Te2
import ../../../Flat/proofs/terms.bend as Te3

def mul.of2(l: Nat, t: Nat, n: Nat) -> Nat:
  Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n)))

def Load(bs: List<&2, Fl.Block>) -> Nat:
  prw.Blocks.load(bs)

# The main block
# --------------

def env.nil(s: List<&2, Bool>, -z: Pc.Size) -> Pc.Is.env(s, By.Know.nil{}, z):
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def code.of(o: Nv.Out) -> {Pc.Out.of(False{}, o) == Nv.Out.code(o) : Cd.Code}:
  match o:
    case Nv.Out{_, _, _, _, _}:
      {==}

def Args() -> List<&2, Nv.Pend>:
  [Nv.Pend.arg{False{}}]

# the code of the term of a def, with the arguments ds
def Main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> Cd.Code:
  Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds))

def Two() -> By.Know:
  By.Know.at{2n}

# a function, with the list of its arguments in its first local
def fun.main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +path: Bool, +z: Pc.Size) ->
  K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, Te.count(v), z), 0n), Pc.Cost(Main(sg, k, v, Args()), z, [By.Know.nil{}, Two(), Two()], 2n, False{}))), Nat.add(Pc.Room(v), Pc.Pot(Args(), Some{k}, path, Nil{}, z)))):
  -t3 = Pc.Is.list(Two(), z)
  -t1 = K.Yes(Nat.is_le(By.Price(Two(), Pc.Size.r(z)), 8n))
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Args())
  +s = Pc.Out.needs(o)
  +x = Pc.Path.pay(path, Te.count(v), z)
  +u = Pc.Cost(Pc.Out.of(False{}, o), z, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +c = Pc.Charge(s)
  -t2 = Nat.add(320n, Nat.add(Nat.add(x, 0n), Nat.add(u, c)))
  +w = Pc.Room(v)
  +r = Pc.Pot(Args(), Some{k}, path, Nil{}, z)
  +t = {{\{Pc.Size.small: ({==}, {==}); \{Pc.Size.mid: ({==}, {==}); \{Pc.Size.large: ({==}, {==}); \{}}}} : @z2: Pc.Size -> K.P2(K.Yes(Nat.is_le(By.Price(Two(), Pc.Size.r(z2)), 8n)), Pc.Is.list(Two(), z2))}(z) : K.P2(t1, t3)}
  +a = {K.p2.fst(t1, t3, t) : t1}
  +b = {K.p2.snd(t1, t3, t) : t3}
  +h = {Te.term(sg, v, Nil{}, Some{k}, None{}, Args(), path, False{}, z, True{})({==}, Sz.bool(path, path2 => K.Yes(Ws.Path.ok(path2, Some{k})), {==}, {==}), {==})(By.Know.nil{}, Two(), Two(), 2n, False{}, ((env.nil(s, z), b), (({\{True: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{False: \{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}}; \{}}} : @path4: Bool -> @z3: Pc.Size -> K.Yes(Nat.is_le(By.Price(Two(), Pc.Size.r(z3)), Pc.A.most(path4)))}(path, z), {==}), {==}))) : K.Yes(Nat.is_le(t2, Nat.add(w, Pc.Pot(Args(), Some{k}, path, s, z))))}
  %code.of(o) : K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(x, 0n), Pc.Cost(_, z, [By.Know.nil{}, Two(), Two()], 2n, False{}))), Nat.add(w, r)))
  L.le([x, u, c, w, r], [L.F{L.P{L.C{320n}, L.P{L.P{L.V{0n}, L.C{0n}}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.V{4n}}}], L.P{L.C{320n}, L.p.P14()}, L.P{L.V{3n}, L.V{4n}}, (Sz.bool(path, path3 => @h2: K.Yes(Nat.is_le(t2, Nat.add(w, Pc.Pot(Args(), Some{k}, path3, s, z)))) -> K.Yes(Nat.is_le(t2, Nat.add(w, Pc.Pot(Args(), Some{k}, path3, Nil{}, z)))), h2 => h2, h2 => h2)(h), {==}))

# a def that runs
def run.main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +z: Pc.Size) ->
  K.Yes(Nat.is_le(Nat.add(320n, Pc.Cost(Main(sg, k, v, Nil{}), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})), Nat.add(Pc.Room(v), Pc.Size.pick(z, 396n, 406n, 534n)))):
  -t2 = Pc.Is.list(By.Know.nil{}, z)
  -t1 = K.Yes(Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n))
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})
  +s = Pc.Out.needs(o)
  +u = Pc.Cost(Pc.Out.of(False{}, o), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +c = Pc.Charge(s)
  +w = Pc.Room(v)
  +r = Pc.Size.pick(z, 396n, 406n, 534n)
  +t = {{\{Pc.Size.small: ({==}, {==}); \{Pc.Size.mid: ({==}, {==}); \{Pc.Size.large: ({==}, {==}); \{}}}} : @z2: Pc.Size -> K.P2(K.Yes(Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z2)), 8n)), Pc.Is.list(By.Know.nil{}, z2))}(z) : K.P2(t1, t2)}
  +a = {K.p2.fst(t1, t2, t) : t1}
  +b = {K.p2.snd(t1, t2, t) : t2}
  %code.of(o) : K.Yes(Nat.is_le(Nat.add(320n, Pc.Cost(_, z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})), Nat.add(w, r)))
  L.le([u, c, w, r], [L.F{L.P{L.C{320n}, L.p.P4()}, L.P{L.V{2n}, L.V{3n}}}], L.P{L.C{320n}, L.V{0n}}, L.P{L.V{2n}, L.V{3n}}, (Te.term(sg, v, Nil{}, Some{k}, None{}, Nil{}, False{}, False{}, z, True{})({==}, {==}, {==})(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, ((env.nil(s, z), b), ((a, {==}), {==}))), {==}))

# Arguments
# ---------

# the arguments after the first one
def Rest(r: Maybe<&2, List<&2, Bool>>) -> List<&2, Bool>:
  match r:
    case Some{Con{_, ds}}:
      Fc.Flags.take(18n, ds)
    case _:
      Nil{}

def first(d: Bool, r: Maybe<&2, List<&2, Bool>>) -> {Fc.Flags.first(d, r) == Con{d, Rest(r)} : List<&2, Bool>}:
  match r:
    case Some{Con{_, _}}:
      {==}
    case Some{Nil{}}:
      {==}
    case None{}:
      {==}

def take.few(n: Nat, ds: List<&2, Bool>) -> K.P2(K.Yes(Nat.is_le(List.length(&2, Bool, Fc.Flags.take(n, ds)), n)), K.Yes(Nat.is_le(List.length(&2, Bool, Fc.Flags.take(n, ds)), List.length(&2, Bool, ds)))):
  match n ds:
    case _ Nil{}:
      ({==}, {==})
    case 0n Con{_, _}:
      ({==}, {==})
    case 1n+(+p) Con{_, +r}:
      take.few(p, r)

def size.three(t: Bk.Term) -> K.Yes(Nat.is_le(3n, Pg.Form.size.term(t))):
  match t:
    case Bk.Term.Var{i}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.nat(i)))
    case Bk.Term.Ref{k}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.name(k)))
    case Bk.Term.Ann{x, T}:
      K.le.of_zero(Nat.add(2n, Te2.add.term(x, T)))
    case Bk.Term.Let{_, v, f}:
      K.le.of_zero(Nat.add(3n, 3n+Te2.add.term(v, f)))
    case Bk.Term.Typ{q}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.term(q)))
    case Bk.Term.Min{a, b}:
      K.le.of_zero(Nat.add(2n, Te2.add.term(a, b)))
    case Bk.Term.All{_, A, B}:
      K.le.of_zero(Nat.add(3n, 3n+Te2.add.term(A, B)))
    case Bk.Term.Lam{_, f}:
      K.le.of_zero(Nat.add(2n, 3n+Pg.Form.size.term(f)))
    case Bk.Term.App{_, f, x}:
      K.le.of_zero(Nat.add(3n, 3n+Te2.add.term(f, x)))
    case Bk.Term.Sig{_, A, B}:
      K.le.of_zero(Nat.add(3n, 3n+Te2.add.term(A, B)))
    case Bk.Term.Tup{_, a, b}:
      K.le.of_zero(Nat.add(3n, 3n+Te2.add.term(a, b)))
    case Bk.Term.Prj{h}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.term(h)))
    case Bk.Term.Enu{ks}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.names(ks)))
    case Bk.Term.Lab{k}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.name(k)))
    case Bk.Term.Mat{k, h, m}:
      K.le.of_zero(Nat.add(3n, Nat.add(Pg.Form.size.name(k), Te2.add.term(h, m))))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      K.le.of_zero(Nat.add(3n, Nat.add(Pg.Form.size.term(a), Te2.add.term(b, T))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      K.le.of_zero(Nat.add(3n, Nat.add(Pg.Form.size.term(e), Te2.add.term(P, f))))

# Sums
# ----
#
# b stands for the 5000 bytes that a large function may have more (Kt.Cost).

def some.sum(+b: Nat, +eb: K.Yes(Nat.is_le(4995n, b)), +i: Nat, +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(278n, i), 0n), x1)), Nat.add(Nat.mul(64n, n), 494n))), h2: K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(273n, i), 0n), x2)), Nat.add(Nat.mul(64n, n), 528n))), h3: K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(12n, i), 0n), x3)), Nat.add(Nat.mul(64n, n), 419n))), +some: K.Yes(Nat.is_le(1n+j, i)), +few: K.Yes(Nat.is_le(j, 18n)), +ht: K.Yes(Nat.is_le(3n, t))) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(1372n, Nat.mul(279n, j)), Kt.Cost(b, 2n, x1, x2, x3)), mul.of2(l, t, n))):
  +t3: L.Hy = L.W{64n, L.C{3n}, L.V{5n}}
  +t2: L.E = L.P{L.M{2n, L.C{2n}}, L.V{1n}}
  +t1: L.E = L.P{L.C{1372n}, L.M{279n, L.V{3n}}}
  Kt.with.any(b, Nat.add(1372n, Nat.mul(279n, j)), 2n, x1, x2, x3, mul.of2(l, t, n),
    L.le([i, x1, n, j, l, t], [L.F{L.P{L.C{320n}, L.P{L.P{L.M{278n, L.V{0n}}, L.C{0n}}, L.V{1n}}}, L.P{L.M{64n, L.V{2n}}, L.C{494n}}}, L.W{278n, L.P{L.C{1n}, L.V{3n}}, L.V{0n}}, L.F{L.V{3n}, L.C{18n}}, t3], L.P{t1, L.P{L.C{42n}, t2}}, L.m.C(), (h1, (some, (few, (ht, {==}))))),
    L.le([i, x2, n, j, l, t], [L.F{L.P{L.C{320n}, L.P{L.P{L.M{273n, L.V{0n}}, L.C{0n}}, L.V{1n}}}, L.P{L.M{64n, L.V{2n}}, L.C{528n}}}, L.W{273n, L.P{L.C{1n}, L.V{3n}}, L.V{0n}}, L.W{6n, L.V{3n}, L.C{18n}}, t3], L.P{t1, L.P{L.C{47n}, t2}}, L.P{L.C{123n}, L.m.C()}, (h2, (some, (few, (ht, {==}))))),
    L.le([i, x3, n, j, l, t, b], [L.F{L.P{L.C{320n}, L.P{L.P{L.M{12n, L.V{0n}}, L.C{0n}}, L.V{1n}}}, L.P{L.M{64n, L.V{2n}}, L.C{419n}}}, L.W{12n, L.P{L.C{1n}, L.V{3n}}, L.V{0n}}, L.W{267n, L.V{3n}, L.C{18n}}, L.F{L.C{4995n}, L.V{6n}}, t3], L.P{t1, L.P{L.C{61n}, t2}}, L.P{L.V{6n}, L.m.C()}, (h3, (some, (few, (eb, (ht, {==})))))))

def none.sum(+b: Nat, +eb: K.Yes(Nat.is_le(4995n, b)), +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x1)), Nat.add(Nat.mul(64n, n), 246n))), h2: K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x2)), Nat.add(Nat.mul(64n, n), 261n))), h3: K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x3)), Nat.add(Nat.mul(64n, n), 407n))), +zero: K.Yes(Nat.is_le(j, 0n)), +ht: K.Yes(Nat.is_le(3n, t))) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(1372n, Nat.mul(279n, j)), Kt.Cost(b, 2n, x1, x2, x3)), mul.of2(l, t, n))):
  +t4: L.Hy = L.W{64n, L.C{3n}, L.V{4n}}
  +t3: L.Hy = L.W{279n, L.V{2n}, L.C{0n}}
  +t2: L.E = L.P{L.M{2n, L.C{2n}}, L.V{0n}}
  +t1: L.E = L.P{L.C{1372n}, L.M{279n, L.V{2n}}}
  Kt.with.any(b, Nat.add(1372n, Nat.mul(279n, j)), 2n, x1, x2, x3, mul.of2(l, t, n),
    L.le([x1, n, j, l, t], [L.F{L.p.C16(), L.P{L.M{64n, L.V{1n}}, L.C{246n}}}, t3, t4], L.P{t1, L.P{L.C{42n}, t2}}, L.m.M(), (h1, (zero, (ht, {==})))),
    L.le([x2, n, j, l, t], [L.F{L.p.C16(), L.P{L.M{64n, L.V{1n}}, L.C{261n}}}, t3, t4], L.P{t1, L.P{L.C{47n}, t2}}, L.P{L.C{123n}, L.m.M()}, (h2, (zero, (ht, {==})))),
    L.le([x3, n, j, l, t, b], [L.F{L.p.C16(), L.P{L.M{64n, L.V{1n}}, L.C{407n}}}, t3, L.F{L.C{4995n}, L.V{5n}}, t4], L.P{t1, L.P{L.C{61n}, t2}}, L.P{L.V{5n}, L.m.M()}, (h3, (zero, (eb, (ht, {==}))))))

def run.sum(+b: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: K.Yes(Nat.is_le(Nat.add(320n, x1), Nat.add(Nat.mul(64n, n), 396n))), h2: K.Yes(Nat.is_le(Nat.add(320n, x2), Nat.add(Nat.mul(64n, n), 406n))), h3: K.Yes(Nat.is_le(Nat.add(320n, x3), Nat.add(Nat.mul(64n, n), 534n)))) ->
  K.Yes(Nat.is_le(Nat.add(0n, Kt.Cost(b, 1n, x1, x2, x3)), mul.of2(l, t, n))):
  +t1: L.E = L.P{L.M{2n, L.C{1n}}, L.V{0n}}
  Kt.with.any(b, 0n, 1n, x1, x2, x3, mul.of2(l, t, n),
    L.le([x1, n, l, t], [L.F{L.P{L.C{320n}, L.V{0n}}, L.P{L.M{64n, L.V{1n}}, L.C{396n}}}], L.P{L.C{0n}, L.P{L.C{42n}, t1}}, L.m.V(), (h1, {==})),
    L.le([x2, n, l, t], [L.F{L.P{L.C{320n}, L.V{0n}}, L.P{L.M{64n, L.V{1n}}, L.C{406n}}}], L.P{L.C{0n}, L.P{L.C{47n}, t1}}, L.P{L.C{123n}, L.m.V()}, (h2, {==})),
    L.le([x3, n, l, t, b], [L.F{L.P{L.C{320n}, L.V{0n}}, L.P{L.M{64n, L.V{1n}}, L.C{534n}}}], L.P{L.C{0n}, L.P{L.C{61n}, t1}}, L.P{L.V{4n}, L.m.V()}, (h3, {==})))

# The three objects
# -----------------

def Def.fun(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Main(sg, k, v, Args())}

def Def.run(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Main(sg, k, v, Nil{})}

# all three together. takes: the def is a function; n: how many arguments it takes at least; ns,
# nt: what the calls and the code of the def know of the other defs
def Total(+takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Nat:
  +ds = Fc.Def.args(takes, v)
  +d = Nv.Def.code.of(Nv.Sig.of(takes, n), sg, k, v)
  Nat.add(Load(Fa.Def.call(ns, ds, d)), Nat.add(Load(Fa.Def.value(ds, d)), Load(Fa.Def.tree(nt, d))))

# the bytes that the nodes of the def may take: l bytes in its name
def Nodes(l: Nat, +T: Bk.Term, +v: Bk.Term) -> Nat:
  Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Te2.add.term(T, v)), 3n)))

def Nodes.of2(k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term) -> Nat:
  Nodes(List.length(&2, Word(8n), k), T, v)


def Fun(+ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>) -> Nat:
  +d = {Cd.Def.fun{k, dead, c} : Cd.Def}
  Nat.add(Load(Fa.Def.call(ns, ds, d)), Nat.add(Load(Fa.Def.value(ds, d)), Load(Fa.Def.tree(nt, d))))

# over variables: the Lean kernel would compute what the fixed blocks take for each step of the sum
def tree.sum(+a: Nat, +b: Nat, +c: Nat, h: K.Yes.of5(a, b, c), g: K.Yes(Nat.is_le(c, 312n))) -> K.Yes(Nat.is_le(a, Nat.add(b, 312n))):
  L.le([a, b, c], [L.f.V2(), L.F{L.V{2n}, L.C{312n}}], L.V{0n}, L.P{L.V{1n}, L.C{312n}}, (h, (g, {==})))

# the load of the count is the same for blocks without a loop
def load.same(+bs: List<&2, Fl.Block>, h: Bo.Onces(bs)) -> {Bs.Blocks.load(bs) == Load(bs) : Nat}:
  Equal.sym(Nat, Load(bs), Bs.Blocks.load(bs), (%Bo.sum(bs, h) : {prw.Blocks.load(bs) == _ : Nat}; Wei.load(bs)))

def load.fixed(+bs: List<&2, Fl.Block>, o: Bo.Onces(bs), h: K.Yes(Nat.is_le(prw.Blocks.load(bs), 312n))) -> K.Yes(Nat.is_le(Bs.Blocks.load(bs), 312n)):
  %Equal.sym(Nat, Bs.Blocks.load(bs), prw.Blocks.load(bs), load.same(bs, o)) : K.Yes(Nat.is_le(_, 312n))
  h

# the cost of its main block in the words of the count
def tree.cost(+c: Cd.Code) -> {By.Main.cost(c, Bs.Main.know(True{}), 1n+Dv.one(True{})) == By.Main.cost(c, Two(), 2n) : Nat}:
  {==}

# its blocks in the words of the count
def tree.blocks(+ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code) -> {Fa.Flat.blocks(Fa.Code.flat(c, Fa.Place{Te3.def.tree2(k), ns}, Fa.Env.of([Bs.Main.atom(True{})]), Dv.one(True{}), Nil{}, 4n), Nt.Fn.tree(k), Dv.one(True{}), Ws.Fixed.blocks(k)) == Fa.Def.tree(ns, Cd.Def.fun{k, dead, c}) : List<&2, Fl.Block>}:
  {==}

def fixed.once(+k: List<&2, Word(8n)>) -> Bo.Onces(Ws.Fixed.blocks(k)):
  ({==}, ({==}, ({==}, Unit{})))

# the tree side: the main block and the fixed ones
def tree.le(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) -> K.Yes(Nat.is_le(Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, Def.fun(sg, k, v)})), Nat.add(By.Main.cost(Def.fun(sg, k, v), Two(), 2n), 312n))):
  +t3 = Ws.Fixed.blocks(k)
  +t2 = Def.fun(sg, k, v)
  +t4 = Fa.Def.tree(ns, Cd.Def.fun{k, dead, t2})
  +t1 = Fa.Flat.blocks(Fa.Code.flat(t2, Fa.Place{Te3.def.tree2(k), ns}, Fa.Env.of([Bs.Main.atom(True{})]), Dv.one(True{}), Nil{}, 4n), Nt.Fn.tree(k), Dv.one(True{}), t3)
  +b = By.Main.cost(t2, Bs.Main.know(True{}), 1n+Dv.one(True{}))
  +c = Bs.Blocks.load(t3)
  %tree.cost(t2) : K.Yes(Nat.is_le(Load(t4), Nat.add(_, 312n)))
  %tree.blocks(ns, k, dead, t2) : K.Yes(Nat.is_le(Load(_), Nat.add(b, 312n)))
  %load.same(t1, Bo.tree(t4, k, 0n, Na.side.is(Nt.Side.tree{}, ns, Nil{}, Cd.Def.fun{k, dead, t2}))) : K.Yes(Nat.is_le(_, Nat.add(b, 312n)))
  tree.sum(Bs.Blocks.load(t1), b, c, Bs.count(t2, Sm.def.of(Nv.Sig.fun{1n}, sg, k, v), True{}, Te3.def.tree2(k), ns, Nt.Fn.tree(k), 4n, t3), load.fixed(t3, fixed.once(k), prw.fixed(k)))

def fun.none(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: K.Yes(Nat.is_le(List.length(&2, Bool, qs), 18n)), +some: {List.length(&2, Bool, qs) == 0n : Nat}) -> K.Yes(Nat.is_le(Fun(ns, nt, k, dead, Def.fun(sg, k, v), Con{dead, qs}), Nodes.of2(k, T, v))):
  +t1 = Main(sg, k, v, Args())
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +j = List.length(&2, Bool, qs)
  +i = Te.count(v)
  +d = {Cd.Def.fun{k, dead, Def.fun(sg, k, v)} : Cd.Def}
  +a = Load(Fa.Def.call(ns, Con{dead, qs}, d))
  +b = Load(Fa.Def.value(Con{dead, qs}, d))
  +c = Load(Fa.Def.tree(nt, d))
  +m = Nodes(l, T, v)
  +q = Nat.add(1372n, Nat.mul(279n, j))
  +x1 = Pc.Cost(t1, Pc.Size.small{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x2 = Pc.Cost(t1, Pc.Size.mid{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x3 = Pc.Cost(t1, Pc.Size.large{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +zero = {(%Equal.sym(Nat, j, 0n, some) : K.Yes(Nat.is_le(_, 0n)); {==}) : K.Yes(Nat.is_le(j, 0n))}
  +hf = {none.sum(5000n, {==}, j, l, t, n, x1, x2, x3, fun.main(sg, k, v, False{}, Pc.Size.small{}),
    fun.main(sg, k, v, False{}, Pc.Size.mid{}),
    fun.main(sg, k, v, False{}, Pc.Size.large{}), zero, size.three(T)) : K.Yes.of6(q, f, m)}
  L.le([j, f, m, a, b, c], [L.F{L.P{L.P{L.C{1372n}, L.M{279n, L.V{0n}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.P{L.C{1060n}, L.M{279n, L.V{0n}}}}, L.F{L.V{5n}, L.P{L.V{1n}, L.C{312n}}}], L.p.V2(), L.V{2n}, (hf, (prw.sides(ns, k, dead, Def.fun(sg, k, v), dead, qs, few), (tree.le(sg, nt, k, v, dead), {==}))))

def rest.none(+r: Maybe<&2, List<&2, Bool>>, h: {Nil{} == Rest(r) : List<&2, Bool>}) -> {Nil{} == Rest(r) : List<&2, Bool>}:
  h

def fun.le(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  K.Yes(Nat.is_le(Fun(ns, nt, k, Nv.Term.is_dead_fun(v), Def.fun(sg, k, v), Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v))), Nodes.of2(k, T, v))):
  +t6 = Main(sg, k, v, Args())
  +t3 = Def.fun(sg, k, v)
  +d = Nv.Term.is_dead_fun(v)
  +t5 = fun.none(sg, ns, nt, k, T, v, d, Nil{}, {==}, {==})
  +r = Fc.Term.flags(v)
  %Equal.sym(List<&2, Bool>, Fc.Flags.first(d, r), Con{d, Rest(r)}, first(d, r)) : K.Yes(Nat.is_le(Fun(ns, nt, k, d, t3, _), Nodes.of2(k, T, v)))
  {\{Some: \{Con: x => +ds => e2 => (+t2 = Fc.Flags.take(18n, ds); (+n = List.length(&2, Bool, t2); -t4 = K.Yes(Nat.is_le(n, 18n)); -t1 = K.Yes(Nat.is_le(n, List.length(&2, Bool, ds))); +h = {take.few(18n, ds) : K.P2(t4, t1)}; +l = List.length(&2, Word(8n), k); +t = Pg.Form.size.term(T); +n2 = Pg.Form.size.term(v); +j = List.length(&2, Bool, t2); +i = Te.count(v); +d2 = {Cd.Def.fun{k, d, t3} : Cd.Def}; +a = Load(Fa.Def.call(ns, Con{d, t2}, d2)); +b = Load(Fa.Def.value(Con{d, t2}, d2)); +c = Load(Fa.Def.tree(nt, d2)); +m = Nodes(l, T, v); +q = Nat.add(1372n, Nat.mul(279n, j)); +x1 = Pc.Cost(t6, Pc.Size.small{}, [By.Know.nil{}, Two(), Two()], 2n, False{}); +x2 = Pc.Cost(t6, Pc.Size.mid{}, [By.Know.nil{}, Two(), Two()], 2n, False{}); +x3 = Pc.Cost(t6, Pc.Size.large{}, [By.Know.nil{}, Two(), Two()], 2n, False{}); +f = By.Fun.cost(2n, x1, x2, x3); +hf = {some.sum(5000n, {==}, i, j, l, t, n2, x1, x2, x3, fun.main(sg, k, v, True{}, Pc.Size.small{}), fun.main(sg, k, v, True{}, Pc.Size.mid{}), fun.main(sg, k, v, True{}, Pc.Size.large{}), %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(v), Some{Con{x, ds}}, e2) : K.Yes(Nat.is_le(1n+n, Te.Flags.count(_))); K.p2.snd(t4, t1, h), K.p2.fst(t4, t1, h), size.three(T)) : K.Yes.of6(q, f, m)}; L.le([j, f, m, a, b, c], [L.F{L.P{L.P{L.C{1372n}, L.M{279n, L.V{0n}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.P{L.C{1060n}, L.M{279n, L.V{0n}}}}, L.F{L.V{5n}, L.P{L.V{1n}, L.C{312n}}}], L.p.V2(), L.V{2n}, (hf, (prw.sides(ns, k, d, t3, d, t2, K.p2.fst(t4, t1, h)), (tree.le(sg, nt, k, v, d), {==})))))); \{Nil: e2 => (%rest.none(Some{Nil{}}, {==}) : K.Yes(Nat.is_le(Fun(ns, nt, k, d, t3, Con{d, _}), Nodes.of2(k, T, v))); t5); \{}}}; \{None: e2 => (%rest.none(None{}, {==}) : K.Yes(Nat.is_le(Fun(ns, nt, k, d, t3, Con{d, _}), Nodes.of2(k, T, v))); t5); \{}}} : @r2: Maybe<&2, List<&2, Bool>> -> @e2: {Fc.Term.flags(v) == r2 : Maybe<&2, List<&2, Bool>>} -> K.Yes(Nat.is_le(Fun(ns, nt, k, d, t3, Con{d, Rest(r2)}), Nodes.of2(k, T, v)))}(r, {==})

# FACT: whatever the two sides know of the other defs
def total.le(takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) -> K.Yes(Nat.is_le(Total(takes, n, sg, ns, nt, k, v), Nodes.of2(k, T, v))):
  match takes n:
    case True{} Some{1n+_}:
      fun.le(sg, ns, nt, k, T, v)
    case True{} Some{0n}:
      fun.le(sg, ns, nt, k, T, v)
    case True{} None{}:
      fun.le(sg, ns, nt, k, T, v)
    case False{} _:
      +l = List.length(&2, Word(8n), k)
      +t = Pg.Form.size.term(T)
      +n2 = Pg.Form.size.term(v)
      +a = Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Def.run(sg, k, v)}))
      +m = Nodes(l, T, v)
      +x1 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
      +x2 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
      +x3 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
      +f = By.Fun.cost(1n, x1, x2, x3)
      +hf = {run.sum(5000n, l, t, n2, x1, x2, x3, run.main(sg, k, v, Pc.Size.small{}), run.main(sg, k, v, Pc.Size.mid{}), run.main(sg, k, v, Pc.Size.large{})) : K.Yes(Nat.is_le(Nat.add(0n, f), m))}
      L.le([f, m, a], [L.F{L.P{L.C{0n}, L.V{0n}}, L.V{1n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.C{0n}}}], L.P{L.V{2n}, L.C{0n}}, L.V{1n}, (hf, ((+c = Def.run(sg, k, v); +t1 = Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c}); %load.same(t1, Bo.run(ns, k, c, Fe.Names(v), K.p2.fst(S.Blocks.only(t1, Fe.Names(v)), K.Yes(Nat.is_le(C.Len(t1), 1n+F.Code.funs(c))), Fe.run.only(sg, ns, k, v)))) : K.Yes(Nat.is_le(_, Nat.add(By.Main.cost(c, Bs.Main.know(False{}), 1n), 0n))); Bs.count(c, Sm.def.of(Nv.Sig.run{}, sg, k, v), False{}, Te3.def.call(k), ns, Nt.Fn.call(k), 1n, Nil{})), {==})))

# each block gives one function of its own
def funs.load(+a: List<&2, Fl.Block>, +b: List<&2, Fl.Block>, +c: List<&2, Fl.Block>, +n: Nat, +ea: Pe.Same(a), +eb: Pe.Same(b), +ec: Pe.Same(c), h: K.Yes(Nat.is_le(Nat.add(Load(a), Nat.add(Load(b), Load(c))), n))) ->
  K.Yes(Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(a))), Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(b))), Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(c))))), n)):
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(a), Sl.Blocks.each(a), ea) : K.Yes(Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(_)), Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(b))), Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(c))))), n))
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(b), Sl.Blocks.each(b), eb) : K.Yes(Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Blocks.each(a))), Nat.add(Pla.Obj.load(Ob.Obj.of(_)), Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(c))))), n))
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(c), Sl.Blocks.each(c), ec) : K.Yes(Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Blocks.each(a))), Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Blocks.each(b))), Pla.Obj.load(Ob.Obj.of(_)))), n))
  h

def prs.weight(sg, ns, d):
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      +d0 = {d : Bk.Def}
      funs.load(Pl.Plain.blocks(Nt.Side.call{}, sg, ns, d0), Pl.Plain.blocks(Nt.Side.value{}, sg, ns, d0), Pl.Plain.blocks(Nt.Side.tree{}, sg, ns, d0), Nat.mul(64n, Pl.Def.nodes(d0)),
        Pe.plain(Nt.Side.call{}, sg, ns, d0), Pe.plain(Nt.Side.value{}, sg, ns, d0), Pe.plain(Nt.Side.tree{}, sg, ns, d0),
        total.le(Nv.Term.is_fun(v), Nv.Term.arity(v), sg, ns, ns, k, T, v))

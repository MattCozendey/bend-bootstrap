# flat: a def takes at most 64 bytes for each of its nodes
# =======================================================
#
# From the claim for its term (weight_term.bend), the bytes that a code really takes
# (bytes_spec.bend), the fixed blocks and the two small sides (weight_spec.bend).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_spec.bend as Bs
import ../../../../Compiler/Flat/proofs/slim.bend as Sm
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Flat/proofs/weight_place.bend as Pc
import ../../../../Compiler/Flat/proofs/weight_spec.bend as Ws
import ../../../../Compiler/Flat/proofs/weight_kit.bend as Kt
import ../../../../Compiler/Flat/proofs/weight_term.bend as Te
import ../../../../Compiler/Flat/proofs/names.bend as Na
import ./bare_once.bend as Bo
import ./few.bend as Fe
import ../../../../Compiler/Flat/proofs/few_flat.bend as F
import ../../../../Compiler/Flat/proofs/few_code.bend as C
import ../../../../Compiler/Flat/proofs/few_select.bend as S
# the proofs of the laws that are used here
import ./weight_sides.bend as Q1
import ./bytes_real.bend as Q2
import ./weight_spec.bend as prw
import ./plain.bend as Pla
import ./spec.bend as prs

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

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

def path.any(path: Bool, +k: List<&2, Word(8n)>) -> Pc.Ok(Ws.Path.ok(path, Some{k})):
  match path:
    case True{}:
      {==}
    case False{}:
      {==}

def two.list(z: Pc.Size) -> K.P2({Nat.is_le(By.Price(Two(), Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(Two(), z)):
  match z:
    case Pc.Size.small{}:
      ({==}, {==})
    case Pc.Size.mid{}:
      ({==}, {==})
    case Pc.Size.large{}:
      ({==}, {==})

def nil.list(z: Pc.Size) -> K.P2({Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(By.Know.nil{}, z)):
  match z:
    case Pc.Size.small{}:
      ({==}, {==})
    case Pc.Size.mid{}:
      ({==}, {==})
    case Pc.Size.large{}:
      ({==}, {==})

# the potential of a term with an argument does not depend on its variables
def pot.any(path: Bool, +k: List<&2, Word(8n)>, s: List<&2, Bool>, z: Pc.Size, +x: Nat, +w: Nat, h: {Nat.is_le(x, Nat.add(w, Pc.Pot(Args(), Some{k}, path, s, z))) == True{} : Bool}) -> {Nat.is_le(x, Nat.add(w, Pc.Pot(Args(), Some{k}, path, Nil{}, z))) == True{} : Bool}:
  match path:
    case True{}:
      h
    case False{}:
      h

# the list of the arguments of a function is the def's own
def two.most(path: Bool, z: Pc.Size) -> {Nat.is_le(By.Price(Two(), Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}:
  match path z:
    case True{} Pc.Size.small{}:
      {==}
    case True{} Pc.Size.mid{}:
      {==}
    case True{} Pc.Size.large{}:
      {==}
    case False{} Pc.Size.small{}:
      {==}
    case False{} Pc.Size.mid{}:
      {==}
    case False{} Pc.Size.large{}:
      {==}

# a function, with the list of its arguments in its first local
def fun.main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +path: Bool, +z: Pc.Size) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, Te.count(v), z), 0n), Pc.Cost(Main(sg, k, v, Args()), z, [By.Know.nil{}, Two(), Two()], 2n, False{}))), Nat.add(Pc.Room(v), Pc.Pot(Args(), Some{k}, path, Nil{}, z))) == True{} : Bool}:
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Args())
  +s = Pc.Out.needs(o)
  +x = Pc.Path.pay(path, Te.count(v), z)
  +u = Pc.Cost(Pc.Out.of(False{}, o), z, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +c = Pc.Charge(s)
  +w = Pc.Room(v)
  +r = Pc.Pot(Args(), Some{k}, path, Nil{}, z)
  +t = {two.list(z) : K.P2({Nat.is_le(By.Price(Two(), Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(Two(), z))}
  +a = {K.p2.fst({Nat.is_le(By.Price(Two(), Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(Two(), z), t) : {Nat.is_le(By.Price(Two(), Pc.Size.r(z)), 8n) == True{} : Bool}}
  +b = {K.p2.snd({Nat.is_le(By.Price(Two(), Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(Two(), z), t) : Pc.Is.list(Two(), z)}
  +h = {Te.term(sg, v, Nil{}, Some{k}, None{}, Args(), path, False{}, z, True{})({==}, path.any(path, k), {==})(By.Know.nil{}, Two(), Two(), 2n, False{}, ((env.nil(s, z), b), ((two.most(path, z), {==}), {==}))) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(x, 0n), Nat.add(u, c))), Nat.add(w, Pc.Pot(Args(), Some{k}, path, s, z))) == True{} : Bool}}
  %code.of(o) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(x, 0n), Pc.Cost(_, z, [By.Know.nil{}, Two(), Two()], 2n, False{}))), Nat.add(w, r)) == True{} : Bool}
  Li.lin([x, u, c, w, r], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (pot.any(path, k, s, z, Nat.add(320n, Nat.add(Nat.add(x, 0n), Nat.add(u, c))), w, h), {==}))

# a def that runs
def run.main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +z: Pc.Size) ->
  {Nat.is_le(Nat.add(320n, Pc.Cost(Main(sg, k, v, Nil{}), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})), Nat.add(Pc.Room(v), Pc.Size.pick(z, 396n, 406n, 534n))) == True{} : Bool}:
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})
  +s = Pc.Out.needs(o)
  +u = Pc.Cost(Pc.Out.of(False{}, o), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +c = Pc.Charge(s)
  +w = Pc.Room(v)
  +r = Pc.Size.pick(z, 396n, 406n, 534n)
  +t = {nil.list(z) : K.P2({Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(By.Know.nil{}, z))}
  +a = {K.p2.fst({Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(By.Know.nil{}, z), t) : {Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n) == True{} : Bool}}
  +b = {K.p2.snd({Nat.is_le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n) == True{} : Bool}, Pc.Is.list(By.Know.nil{}, z), t) : Pc.Is.list(By.Know.nil{}, z)}
  %code.of(o) : {Nat.is_le(Nat.add(320n, Pc.Cost(_, z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})), Nat.add(w, r)) == True{} : Bool}
  Li.lin([u, c, w, r], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (Te.term(sg, v, Nil{}, Some{k}, None{}, Nil{}, False{}, False{}, z, True{})({==}, {==}, {==})(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, ((env.nil(s, z), b), ((a, {==}), {==}))), {==}))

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

def take.few(n: Nat, ds: List<&2, Bool>) -> K.P2({Nat.is_le(List.length(&2, Bool, Fc.Flags.take(n, ds)), n) == True{} : Bool}, {Nat.is_le(List.length(&2, Bool, Fc.Flags.take(n, ds)), List.length(&2, Bool, ds)) == True{} : Bool}):
  match n ds:
    case 0n Nil{}:
      ({==}, {==})
    case 0n Con{_, +r}:
      ({==}, {==})
    case 1n+_ Nil{}:
      ({==}, {==})
    case 1n+(+p) Con{_, +r}:
      take.few(p, r)

# a term has at least the 3 nodes of a constructor
def three.of(+n: Nat, +s: Nat) -> {Nat.is_le(3n, Pg.Form.size.ctor(n, s)) == True{} : Bool}:
  K.le.of_zero(Nat.add(n, s))

def size.three(t: Bk.Term) -> {Nat.is_le(3n, Pg.Form.size.term(t)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{i}:
      three.of(1n, Pg.Form.size.nat(i))
    case Bk.Term.Ref{k}:
      three.of(1n, Pg.Form.size.name(k))
    case Bk.Term.Ann{x, T}:
      three.of(2n, Nat.add(Pg.Form.size.term(x), Pg.Form.size.term(T)))
    case Bk.Term.Let{_, v, f}:
      three.of(3n, 3n+Nat.add(Pg.Form.size.term(v), Pg.Form.size.term(f)))
    case Bk.Term.Typ{q}:
      three.of(1n, Pg.Form.size.term(q))
    case Bk.Term.Min{a, b}:
      three.of(2n, Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b)))
    case Bk.Term.All{_, A, B}:
      three.of(3n, 3n+Nat.add(Pg.Form.size.term(A), Pg.Form.size.term(B)))
    case Bk.Term.Lam{_, f}:
      three.of(2n, 3n+Pg.Form.size.term(f))
    case Bk.Term.App{_, f, x}:
      three.of(3n, 3n+Nat.add(Pg.Form.size.term(f), Pg.Form.size.term(x)))
    case Bk.Term.Sig{_, A, B}:
      three.of(3n, 3n+Nat.add(Pg.Form.size.term(A), Pg.Form.size.term(B)))
    case Bk.Term.Tup{_, a, b}:
      three.of(3n, 3n+Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b)))
    case Bk.Term.Prj{h}:
      three.of(1n, Pg.Form.size.term(h))
    case Bk.Term.Enu{ks}:
      three.of(1n, Pg.Form.size.names(ks))
    case Bk.Term.Lab{k}:
      three.of(1n, Pg.Form.size.name(k))
    case Bk.Term.Mat{k, h, m}:
      three.of(3n, Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(h), Pg.Form.size.term(m))))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      three.of(3n, Nat.add(Pg.Form.size.term(a), Nat.add(Pg.Form.size.term(b), Pg.Form.size.term(T))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      three.of(3n, Nat.add(Pg.Form.size.term(e), Nat.add(Pg.Form.size.term(P), Pg.Form.size.term(f))))

# Sums
# ----
#
# b stands for the 5000 bytes that a large function may have more (Kt.Cost).

def some.sum(+b: Nat, +eb: {Nat.is_le(4995n, b) == True{} : Bool}, +i: Nat, +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(278n, i), 0n), x1)), Nat.add(Nat.mul(64n, n), 494n)) == True{} : Bool}, h2: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(273n, i), 0n), x2)), Nat.add(Nat.mul(64n, n), 528n)) == True{} : Bool}, h3: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(12n, i), 0n), x3)), Nat.add(Nat.mul(64n, n), 419n)) == True{} : Bool}, +some: {Nat.is_le(1n+j, i) == True{} : Bool}, +few: {Nat.is_le(j, 18n) == True{} : Bool}, +ht: {Nat.is_le(3n, t) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(1372n, Nat.mul(279n, j)), Kt.Cost(b, 2n, x1, x2, x3)), Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n)))) == True{} : Bool}:
  Kt.with.any(b, Nat.add(1372n, Nat.mul(279n, j)), 2n, x1, x2, x3, Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n))),
    Li.lin([i, x1, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{494n}}}, Li.Hy{278n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{18n}}, Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}, {==}, (h1, (some, (few, (ht, {==}))))),
    Li.lin([i, x2, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{528n}}}, Li.Hy{273n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Hy{6n, Li.Ex.v{3n}, Li.Ex.k{18n}}, Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{47n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{123n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}}, {==}, (h2, (some, (few, (ht, {==}))))),
    Li.lin([i, x3, n, j, l, t, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{419n}}}, Li.Hy{12n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Hy{267n, Li.Ex.v{3n}, Li.Ex.k{18n}}, Li.Hy{1n, Li.Ex.k{4995n}, Li.Ex.v{6n}}, Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{61n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}}, {==}, (h3, (some, (few, (eb, (ht, {==})))))))

def none.sum(+b: Nat, +eb: {Nat.is_le(4995n, b) == True{} : Bool}, +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x1)), Nat.add(Nat.mul(64n, n), 246n)) == True{} : Bool}, h2: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x2)), Nat.add(Nat.mul(64n, n), 261n)) == True{} : Bool}, h3: {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x3)), Nat.add(Nat.mul(64n, n), 407n)) == True{} : Bool}, +zero: {Nat.is_le(j, 0n) == True{} : Bool}, +ht: {Nat.is_le(3n, t) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(1372n, Nat.mul(279n, j)), Kt.Cost(b, 2n, x1, x2, x3)), Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n)))) == True{} : Bool}:
  Kt.with.any(b, Nat.add(1372n, Nat.mul(279n, j)), 2n, x1, x2, x3, Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n))),
    Li.lin([x1, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{246n}}}, Li.Hy{279n, Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{0n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}, {==}, (h1, (zero, (ht, {==})))),
    Li.lin([x2, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{261n}}}, Li.Hy{279n, Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{47n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{123n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h2, (zero, (ht, {==})))),
    Li.lin([x3, n, j, l, t, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{407n}}}, Li.Hy{279n, Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.k{4995n}, Li.Ex.v{5n}}, Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{61n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h3, (zero, (eb, (ht, {==}))))))

def run.sum(+b: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: {Nat.is_le(Nat.add(320n, x1), Nat.add(Nat.mul(64n, n), 396n)) == True{} : Bool}, h2: {Nat.is_le(Nat.add(320n, x2), Nat.add(Nat.mul(64n, n), 406n)) == True{} : Bool}, h3: {Nat.is_le(Nat.add(320n, x3), Nat.add(Nat.mul(64n, n), 534n)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(0n, Kt.Cost(b, 1n, x1, x2, x3)), Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n)))) == True{} : Bool}:
  Kt.with.any(b, 0n, 1n, x1, x2, x3, Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n))),
    Li.lin([x1, n, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{396n}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{1n}}, Li.Ex.v{0n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}, {==}, (h1, {==})),
    Li.lin([x2, n, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{406n}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{47n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{1n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{123n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h2, {==})),
    Li.lin([x3, n, l, t, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{534n}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{61n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{1n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h3, {==})))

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
  Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(Pg.Form.size.term(T), Pg.Form.size.term(v))), 3n)))

def Fun(+ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>) -> Nat:
  +d = {Cd.Def.fun{k, dead, c} : Cd.Def}
  Nat.add(Load(Fa.Def.call(ns, ds, d)), Nat.add(Load(Fa.Def.value(ds, d)), Load(Fa.Def.tree(nt, d))))

# over variables: the Lean kernel would compute what the fixed blocks take for each step of the sum
def tree.sum(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, Nat.add(b, c)) == True{} : Bool}, g: {Nat.is_le(c, 312n) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(b, 312n)) == True{} : Bool}:
  Li.lin([a, b, c], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{312n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{312n}}, {==}, (h, (g, {==})))

# the load of the count is the same for blocks without a loop
def load.same(+bs: List<&2, Fl.Block>, h: Bo.Onces(bs)) -> {Bs.Blocks.load(bs) == Load(bs) : Nat}:
  Equal.sym(Nat, Load(bs), Bs.Blocks.load(bs), Bo.load(bs, h))

def load.fixed(+bs: List<&2, Fl.Block>, o: Bo.Onces(bs), h: {Nat.is_le(prw.Blocks.load(bs), 312n) == True{} : Bool}) -> {Nat.is_le(Bs.Blocks.load(bs), 312n) == True{} : Bool}:
  %Equal.sym(Nat, Bs.Blocks.load(bs), prw.Blocks.load(bs), load.same(bs, o)) : {Nat.is_le(_, 312n) == True{} : Bool}
  h

# the cost of its main block in the words of the count
def tree.cost(+c: Cd.Code) -> {By.Main.cost(c, Bs.Main.know(True{}), 1n+Bs.Main.count(True{})) == By.Main.cost(c, Two(), 2n) : Nat}:
  {==}

# its blocks in the words of the count
def tree.blocks(+ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code) -> {Fa.Flat.blocks(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Bs.Main.atom(True{})]), Bs.Main.count(True{}), Nil{}, 4n), Nt.Fn.tree(k), Bs.Main.count(True{}), Ws.Fixed.blocks(k)) == Fa.Def.tree(ns, Cd.Def.fun{k, dead, c}) : List<&2, Fl.Block>}:
  {==}

def fixed.once(+k: List<&2, Word(8n)>) -> Bo.Onces(Ws.Fixed.blocks(k)):
  ({==}, ({==}, ({==}, Unit{})))

# the tree side: the main block and the fixed ones
def tree.le(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) -> {Nat.is_le(Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, Def.fun(sg, k, v)})), Nat.add(By.Main.cost(Def.fun(sg, k, v), Two(), 2n), 312n)) == True{} : Bool}:
  +b = By.Main.cost(Def.fun(sg, k, v), Bs.Main.know(True{}), 1n+Bs.Main.count(True{}))
  +c = Bs.Blocks.load(Ws.Fixed.blocks(k))
  %tree.cost(Def.fun(sg, k, v)) : {Nat.is_le(Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, Def.fun(sg, k, v)})), Nat.add(_, 312n)) == True{} : Bool}
  %tree.blocks(ns, k, dead, Def.fun(sg, k, v)) : {Nat.is_le(Load(_), Nat.add(b, 312n)) == True{} : Bool}
  %load.same(Fa.Flat.blocks(Fa.Code.flat(Def.fun(sg, k, v), Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Bs.Main.atom(True{})]), Bs.Main.count(True{}), Nil{}, 4n), Nt.Fn.tree(k), Bs.Main.count(True{}), Ws.Fixed.blocks(k)), Bo.tree(Fa.Def.tree(ns, Cd.Def.fun{k, dead, Def.fun(sg, k, v)}), k, 0n, Na.side.is(Nt.Side.tree{}, ns, Nil{}, Cd.Def.fun{k, dead, Def.fun(sg, k, v)}))) : {Nat.is_le(_, Nat.add(b, 312n)) == True{} : Bool}
  tree.sum(Bs.Blocks.load(Fa.Flat.blocks(Fa.Code.flat(Def.fun(sg, k, v), Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Bs.Main.atom(True{})]), Bs.Main.count(True{}), Nil{}, 4n), Nt.Fn.tree(k), Bs.Main.count(True{}), Ws.Fixed.blocks(k))), b, c, Bs.count(Def.fun(sg, k, v), Sm.def.of(Nv.Sig.fun{1n}, sg, k, v), True{}, Nt.Home.def{Nt.Side.tree{}, k}, ns, Nt.Fn.tree(k), 4n, Ws.Fixed.blocks(k)), load.fixed(Ws.Fixed.blocks(k), fixed.once(k), prw.fixed(k)))

def fun.some(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}, +some: {Nat.is_le(1n+List.length(&2, Bool, qs), Te.count(v)) == True{} : Bool}) -> {Nat.is_le(Fun(ns, nt, k, dead, Def.fun(sg, k, v), Con{dead, qs}), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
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
  +x1 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.small{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x2 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.mid{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x3 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.large{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +hf = {some.sum(5000n, {==}, i, j, l, t, n, x1, x2, x3, fun.main(sg, k, v, True{}, Pc.Size.small{}),
    fun.main(sg, k, v, True{}, Pc.Size.mid{}),
    fun.main(sg, k, v, True{}, Pc.Size.large{}), some, few, size.three(T)) : {Nat.is_le(Nat.add(q, f), m) == True{} : Bool}}
  Li.lin([j, f, m, a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{1060n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{312n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{2n}, {==}, (hf, (prw.sides(ns, k, dead, Def.fun(sg, k, v), dead, qs, few), (tree.le(sg, nt, k, v, dead), {==}))))

def fun.none(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}, +some: {List.length(&2, Bool, qs) == 0n : Nat}) -> {Nat.is_le(Fun(ns, nt, k, dead, Def.fun(sg, k, v), Con{dead, qs}), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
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
  +x1 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.small{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x2 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.mid{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x3 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.large{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +zero = {(%Equal.sym(Nat, j, 0n, some) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}) : {Nat.is_le(j, 0n) == True{} : Bool}}
  +hf = {none.sum(5000n, {==}, j, l, t, n, x1, x2, x3, fun.main(sg, k, v, False{}, Pc.Size.small{}),
    fun.main(sg, k, v, False{}, Pc.Size.mid{}),
    fun.main(sg, k, v, False{}, Pc.Size.large{}), zero, size.three(T)) : {Nat.is_le(Nat.add(q, f), m) == True{} : Bool}}
  Li.lin([j, f, m, a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{1060n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{312n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{2n}, {==}, (hf, (prw.sides(ns, k, dead, Def.fun(sg, k, v), dead, qs, few), (tree.le(sg, nt, k, v, dead), {==}))))

def rest.none(+r: Maybe<&2, List<&2, Bool>>, h: {Nil{} == Rest(r) : List<&2, Bool>}) -> {Nil{} == Rest(r) : List<&2, Bool>}:
  h

def fun.of(r: Maybe<&2, List<&2, Bool>>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, e: {Fc.Term.flags(v) == r : Maybe<&2, List<&2, Bool>>}) ->
  {Nat.is_le(Fun(ns, nt, k, dead, Def.fun(sg, k, v), Con{dead, Rest(r)}), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  match r:
    case Some{Con{+x, +ds}}:
      +n = List.length(&2, Bool, Fc.Flags.take(18n, ds))
      +h = {take.few(18n, ds) : K.P2({Nat.is_le(n, 18n) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool})}
      fun.some(sg, ns, nt, k, T, v, dead, Fc.Flags.take(18n, ds), K.p2.fst({Nat.is_le(n, 18n) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool}, h),
        %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(v), Some{Con{x, ds}}, e) : {Nat.is_le(1n+n, Te.Flags.count(_)) == True{} : Bool}; K.p2.snd({Nat.is_le(n, 18n) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool}, h))
    case Some{Nil{}}:
      %rest.none(Some{Nil{}}, {==}) : {Nat.is_le(Fun(ns, nt, k, dead, Def.fun(sg, k, v), Con{dead, _}), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
      fun.none(sg, ns, nt, k, T, v, dead, Nil{}, {==}, {==})
    case None{}:
      %rest.none(None{}, {==}) : {Nat.is_le(Fun(ns, nt, k, dead, Def.fun(sg, k, v), Con{dead, _}), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
      fun.none(sg, ns, nt, k, T, v, dead, Nil{}, {==}, {==})

def fun.le(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Fun(ns, nt, k, Nv.Term.is_dead_fun(v), Def.fun(sg, k, v), Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v))), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +d = Nv.Term.is_dead_fun(v)
  +r = Fc.Term.flags(v)
  %Equal.sym(List<&2, Bool>, Fc.Flags.first(d, r), Con{d, Rest(r)}, first(d, r)) : {Nat.is_le(Fun(ns, nt, k, d, Def.fun(sg, k, v), _), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
  fun.of(r, sg, ns, nt, k, T, v, d, {==})

# what a def that is no function takes
def run.load(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  {Nat.is_le(Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Def.run(sg, k, v)})), Nat.add(By.Main.cost(Def.run(sg, k, v), Bs.Main.know(False{}), 1n), 0n)) == True{} : Bool}:
  +c = Def.run(sg, k, v)
  %load.same(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c}), Bo.run(ns, k, c, Fe.Names(v), K.p2.fst(S.Blocks.only(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c}), Fe.Names(v)), {Nat.is_le(C.Len(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c})), 1n+F.Code.funs(c)) == True{} : Bool}, Fe.run.only(sg, ns, k, v)))) : {Nat.is_le(_, Nat.add(By.Main.cost(c, Bs.Main.know(False{}), 1n), 0n)) == True{} : Bool}
  Bs.count(c, Sm.def.of(Nv.Sig.run{}, sg, k, v), False{}, Nt.Home.def{Nt.Side.call{}, k}, ns, Nt.Fn.call(k), 1n, Nil{})

def run.le(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Nat.add(Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Def.run(sg, k, v)})), 0n), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +a = Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Def.run(sg, k, v)}))
  +m = Nodes(l, T, v)
  +x1 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x2 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x3 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +f = By.Fun.cost(1n, x1, x2, x3)
  +hf = {run.sum(5000n, l, t, n, x1, x2, x3, run.main(sg, k, v, Pc.Size.small{}),
    run.main(sg, k, v, Pc.Size.mid{}),
    run.main(sg, k, v, Pc.Size.large{})) : {Nat.is_le(Nat.add(0n, f), m) == True{} : Bool}}
  Li.lin([f, m, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (hf, (run.load(sg, ns, k, v), {==})))

# FACT: whatever the two sides know of the other defs
def total.le(takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) -> {Nat.is_le(Total(takes, n, sg, ns, nt, k, v), Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  match takes n:
    case True{} Some{1n+_}:
      fun.le(sg, ns, nt, k, T, v)
    case True{} Some{0n}:
      fun.le(sg, ns, nt, k, T, v)
    case True{} None{}:
      fun.le(sg, ns, nt, k, T, v)
    case False{} _:
      run.le(sg, ns, k, T, v)

# each block gives one function of its own
def funs.load(+a: List<&2, Fl.Block>, +b: List<&2, Fl.Block>, +c: List<&2, Fl.Block>, +n: Nat, +ea: Pe.Same(a), +eb: Pe.Same(b), +ec: Pe.Same(c), h: {Nat.is_le(Nat.add(Load(a), Nat.add(Load(b), Load(c))), n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(a))), Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(b))), Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(c))))), n) == True{} : Bool}:
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(a), Sl.Blocks.each(a), ea) : {Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(_)), Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(b))), Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(c))))), n) == True{} : Bool}
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(b), Sl.Blocks.each(b), eb) : {Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Blocks.each(a))), Nat.add(Pla.Obj.load(Ob.Obj.of(_)), Pla.Obj.load(Ob.Obj.of(Sl.Home.funs(c))))), n) == True{} : Bool}
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(c), Sl.Blocks.each(c), ec) : {Nat.is_le(Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Blocks.each(a))), Nat.add(Pla.Obj.load(Ob.Obj.of(Sl.Blocks.each(b))), Pla.Obj.load(Ob.Obj.of(_)))), n) == True{} : Bool}
  h

def prs.weight(sg, ns, d):
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      +d0 = {Bk.Def{k, T, v, o} : Bk.Def}
      funs.load(Pl.Plain.blocks(Nt.Side.call{}, sg, ns, d0), Pl.Plain.blocks(Nt.Side.value{}, sg, ns, d0), Pl.Plain.blocks(Nt.Side.tree{}, sg, ns, d0), Nat.mul(64n, Pl.Def.nodes(d0)),
        Pe.plain(Nt.Side.call{}, sg, ns, d0), Pe.plain(Nt.Side.value{}, sg, ns, d0), Pe.plain(Nt.Side.tree{}, sg, ns, d0),
        total.le(Nv.Term.is_fun(v), Nv.Term.arity(v), sg, ns, ns, k, T, v))

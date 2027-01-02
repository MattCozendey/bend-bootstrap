# selection: the levels of a joined code
# ======================================
#
# e: the values of the old code; g: those of the joined one. A level of e is an atom of g, or a
# pair that g has no cell for yet. This file says what an atom of the old code is in g, and that
# more levels change nothing of it.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../Recode/proofs/terms.bend as Te


def Mv() -> Data:
  Maybe<&2, Fl.Val>

# a value that is there or not
def opt(-A: Data, +m: Maybe<&2, A>, -G: Type, n: {m == None{} : Maybe<&2, A>} -> G, s: @+x: A -> @+e: {m == Some{x} : Maybe<&2, A>} -> G) -> G:
  match m:
    case None{}:
      n({==})
    case Some{+x2}:
      s(x2, {==})

def two(+b: Bool, -G: Type, t: K.Yes(b) -> G, f: K.No(b) -> G) -> G:
  By.bool.of(b, r => G, e => t(e), e => f(e))

# More levels
# -----------

# g2 has the values of g, and maybe more after them
def Ext(g: Fl.Val, g2: Fl.Val) -> Data:
  match g g2:
    case Fl.Val.con{a, x} Fl.Val.con{b, y}:
      K.P2({a == b : Fl.Val}, Ext(x, y))
    case Fl.Val.con{_, _} _:
      Empty
    case _ _:
      Unit

def ext.refl(g: Fl.Val) -> Ext(g, g):
  match g:
    case Fl.Val.con{_, x}:
      ({==}, ext.refl(x))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def ext.trans(g: Fl.Val, h: Fl.Val, k: Fl.Val, x: Ext(g, h), y: Ext(h, k)) -> Ext(g, k):
  match g h k:
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.con{+c, +k1}:
      (p, q) = x
      (r, s) = y
      (Equal.trans(Fl.Val, a, b, c, p, r), ext.trans(g1, h1, k1, q, s))
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.lab{_}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.rfl{}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.opq{}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.tup{_, _, _}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.ctor{_, _}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.nat{_}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.u32{_}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.word{_, _}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.odd{_}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.fun{_, _}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.exp{_, _}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.con{_, _} Fl.Val.nil{}:
      Empty.absurd(Ext(g, k), y)
    case Fl.Val.con{_, _} Fl.Val.lab{_} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.rfl{} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.opq{} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.tup{_, _, _} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.ctor{_, _} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.nat{_} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.u32{_} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.word{_, _} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.odd{_} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.fun{_, _} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.exp{_, _} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.con{_, _} Fl.Val.nil{} +k0:
      Empty.absurd(Ext(g, k0), x)
    case Fl.Val.lab{_} _ _:
      Unit{}
    case Fl.Val.rfl{} _ _:
      Unit{}
    case Fl.Val.opq{} _ _:
      Unit{}
    case Fl.Val.tup{_, _, _} _ _:
      Unit{}
    case Fl.Val.ctor{_, _} _ _:
      Unit{}
    case Fl.Val.nat{_} _ _:
      Unit{}
    case Fl.Val.u32{_} _ _:
      Unit{}
    case Fl.Val.word{_, _} _ _:
      Unit{}
    case Fl.Val.odd{_} _ _:
      Unit{}
    case Fl.Val.fun{_, _} _ _:
      Unit{}
    case Fl.Val.exp{_, _} _ _:
      Unit{}
    case Fl.Val.nil{} _ _:
      Unit{}

def ext.snoc(g: Fl.Val, +x: Fl.Val) -> Ext(g, Fl.Val.snoc(g, x)):
  match g:
    case Fl.Val.con{_, +g1}:
      ({==}, ext.snoc(g1, x))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def ext.app(g: Fl.Val, +x: Fl.Val) -> Ext(g, Fl.Val.append(g, x)):
  match g:
    case Fl.Val.con{_, +g1}:
      ({==}, ext.app(g1, x))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def none.at(-G: Type, -x: Fl.Val, h: {None{} == Some{x} : Mv()}) -> G:
  K.none.some(Fl.Val, G, x, h)

def ext.at(g: Fl.Val, h: Fl.Val, i: Nat, +v: Fl.Val, x: Ext(g, h), e: {Fl.Val.at(g, i) == Some{v} : Mv()}) -> {Fl.Val.at(h, i) == Some{v} : Mv()}:
  match g h i:
    case Fl.Val.con{_, _} Fl.Val.con{_, _} 0n:
      (p, _) = x
      %p : {Some{_} == Some{v} : Mv()}
      e
    case Fl.Val.con{_, +g1} Fl.Val.con{_, +h1} 1n+(+j):
      (_, q) = x
      ext.at(g1, h1, j, v, q, e)
    case Fl.Val.con{_, _} Fl.Val.lab{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.rfl{} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.opq{} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.tup{_, _, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.ctor{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.nat{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.u32{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.word{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.odd{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.fun{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.exp{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{_, _} Fl.Val.nil{} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.lab{_} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.rfl{} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.opq{} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.tup{_, _, _} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.ctor{_, _} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.nat{_} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.u32{_} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.word{_, _} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.odd{_} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.fun{_, _} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.exp{_, _} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)
    case Fl.Val.nil{} +h0 +j:
      none.at({Fl.Val.at(h0, j) == Some{v} : Mv()}, v, e)

def ext.val(+g: Fl.Val, +h: Fl.Val, a: Fl.Atom, +v: Fl.Val, x: Ext(g, h), e: {Fl.Atom.val(g, a) == Some{v} : Mv()}) -> {Fl.Atom.val(h, a) == Some{v} : Mv()}:
  match a:
    case Fl.Atom.loc{+i}:
      ext.at(g, h, i, v, x, e)
    case Fl.Atom.imm{_}:
      e

def len.snoc(g: Fl.Val, +x: Fl.Val) -> {Fl.Val.length(Fl.Val.snoc(g, x)) == 1n+Fl.Val.length(g) : Nat}:
  match g:
    case Fl.Val.con{_, +g1}:
      %len.snoc(g1, x) : {1n+Fl.Val.length(Fl.Val.snoc(g1, x)) == 1n+_ : Nat}
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def len.app(g: Fl.Val, +x: Fl.Val) -> {Fl.Val.length(Fl.Val.append(g, x)) == Nat.add(Fl.Val.length(g), Fl.Val.length(x)) : Nat}:
  match g:
    case Fl.Val.con{_, +g1}:
      %len.app(g1, x) : {1n+Fl.Val.length(Fl.Val.append(g1, x)) == 1n+_ : Nat}
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def at.app(g: Fl.Val, +v: Fl.Val, +x: Fl.Val) -> {Fl.Val.at(Fl.Val.append(g, Fl.Val.con{v, x}), Fl.Val.length(g)) == Some{v} : Mv()}:
  match g:
    case Fl.Val.con{_, +g1}:
      at.app(g1, v, x)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def app.snoc(g: Fl.Val, +v: Fl.Val, +x: Fl.Val) -> {Fl.Val.append(Fl.Val.snoc(g, v), x) == Fl.Val.append(g, Fl.Val.con{v, x}) : Fl.Val}:
  match g:
    case Fl.Val.con{+a, +g1}:
      %app.snoc(g1, v, x) : {Fl.Val.con{a, Fl.Val.append(Fl.Val.snoc(g1, v), x)} == Fl.Val.con{a, _} : Fl.Val}
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def snoc.app(g: Fl.Val, +v: Fl.Val) -> {Fl.Val.append(g, Fl.Val.con{v, Fl.Val.nil{}}) == Fl.Val.snoc(g, v) : Fl.Val}:
  match g:
    case Fl.Val.con{+a, +g1}:
      %snoc.app(g1, v) : {Fl.Val.con{a, Fl.Val.append(g1, Fl.Val.con{v, Fl.Val.nil{}})} == Fl.Val.con{a, _} : Fl.Val}
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

# Atoms
# -----

# what the old code has for an atom is what b has in g
def Hold(m: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom) -> Data:
  match m:
    case Some{_}:
      {Fl.Atom.val(g, b) == m : Mv()}
    case None{}:
      Unit

def hold.of(m: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, -v: Fl.Val, h: Hold(m, g, b), e: {m == Some{v} : Mv()}) -> {Fl.Atom.val(g, b) == Some{v} : Mv()}:
  match m:
    case Some{+w}:
      %K.some.inj(Fl.Val, w, v, e) : {Fl.Atom.val(g, b) == Some{_} : Mv()}
      h
    case None{}:
      none.at({Fl.Atom.val(g, b) == Some{v} : Mv()}, v, e)

def hold.ext(m: Maybe<&2, Fl.Val>, +g: Fl.Val, +g2: Fl.Val, +b: Fl.Atom, x: Ext(g, g2), h: Hold(m, g, b)) -> Hold(m, g2, b):
  match m:
    case Some{+w}:
      ext.val(g, g2, b, w, x, h)
    case None{}:
      Unit{}

# the place of the size of an array
def nil.is(a: Fl.Atom, e: K.Yes(Fl.Atom.is_nil(a))) -> {a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{_}:
      K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
    case Fl.Atom.imm{v}:
      match v:
        case Fl.Val.lab{_}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.rfl{}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.opq{}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.tup{_, _, _}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.ctor{_, _}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.nat{_}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.u32{_}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.word{_, _}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.odd{_}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.fun{_, _}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.exp{_, _}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.nil{}:
          {==}
        case Fl.Val.con{_, _}:
          K.ff({a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)

def val.at.nil(+g: Fl.Val, +b: Fl.Atom, +y: Fl.Val, +h: {Fl.Atom.val(g, b) == Some{y} : Maybe<&2, Fl.Val>}, e: K.Yes(Fl.Atom.is_nil(b))) -> {y == Fl.Val.nil{} : Fl.Val}:
  Equal.sym(Fl.Val, Fl.Val.nil{}, y, K.some.inj(Fl.Val, Fl.Val.nil{}, y, (%nil.is(b, e) : {Fl.Atom.val(g, _) == Some{y} : Maybe<&2, Fl.Val>}; h)))

def Val.is_num(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.u32{_}:
      True{}
    case _:
      False{}

# a number is no place of a size
def num.not.nil(+g: Fl.Val, +b: Fl.Atom, +X: U32, +h: {Fl.Atom.val(g, b) == Some{Fl.Val.u32{X}} : Maybe<&2, Fl.Val>}) -> K.No(Fl.Atom.is_nil(b)):
  two(Fl.Atom.is_nil(b), K.No(Fl.Atom.is_nil(b)),
    e => K.ft(K.No(Fl.Atom.is_nil(b)), (%val.at.nil(g, b, Fl.Val.u32{X}, h, e) : {Val.is_num(Fl.Val.u32{X}) == Val.is_num(_) : Bool}; {==})),
    e => e)

# b holds the place of the size of an array, when a does (Fl.Atom.is_nil)
def Kept(+a: Fl.Atom, +b: Fl.Atom) -> Data:
  K.Yes(Bool.or(Bool.not(Fl.Atom.is_nil(a)), Fl.Atom.is_nil(b)))

def kept.self(+a: Fl.Atom) -> Kept(a, a):
  By.bool(Fl.Atom.is_nil(a), z => K.Yes(Bool.or(Bool.not(z), z)), {==}, {==})

# the same for lists of atoms
def Vals(as: List<&2, Fl.Atom>, +e: Fl.Val, bs: List<&2, Fl.Atom>, +g: Fl.Val) -> Data:
  match as bs:
    case Nil{} Nil{}:
      Unit
    case Con{a, as1} Con{b, bs1}:
      K.P2(K.P2(Hold(Fl.Atom.val(e, a), g, b), Kept(a, b)), Vals(as1, e, bs1, g))
    case _ _:
      Empty

def Atms() -> Data:
  List<&2, Fl.Atom>

def held.of(-a: Fl.Atom, -e: Fl.Val, -b: Fl.Atom, -g: Fl.Val, h: K.P2(Hold(Fl.Atom.val(e, a), g, b), Kept(a, b))) -> Hold(Fl.Atom.val(e, a), g, b):
  (p, _) = h
  p

def vals.ext(as: Atms(), +e: Fl.Val, bs: Atms(), +g: Fl.Val, +g2: Fl.Val, +x: Ext(g, g2), h: Vals(as, e, bs, g)) -> Vals(as, e, bs, g2):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+a, +as1} Con{+b, +bs1}:
      (p, q) = h
      ({\{Tuple: p2 => k => (hold.ext(Fl.Atom.val(e, a), g, g2, b, x, p2), k); \{}} : @h2: K.P2(Hold(Fl.Atom.val(e, a), g, b), Kept(a, b)) -> K.P2(Hold(Fl.Atom.val(e, a), g2, b), Kept(a, b))}(p), vals.ext(as1, e, bs1, g, g2, x, q))
    case Nil{} Con{_, _}:
      Empty.absurd(Vals(as, e, bs, g2), h)
    case Con{_, _} Nil{}:
      Empty.absurd(Vals(as, e, bs, g2), h)

def cons.some(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, +vs: Fl.Val, -G: Type, h: {Fl.Atom.vals.con(a, b) == Some{vs} : Mv()},
  k: @+x: Fl.Val -> @+xs: Fl.Val -> @p: {a == Some{x} : Mv()} -> @q: {b == Some{xs} : Mv()} -> @r: {vs == Fl.Val.con{x, xs} : Fl.Val} -> G) -> G:
  match a b:
    case Some{+x} Some{+xs}:
      k(x, xs, {==}, {==}, Equal.sym(Fl.Val, Fl.Val.con{x, xs}, vs, K.some.inj(Fl.Val, Fl.Val.con{x, xs}, vs, h)))
    case Some{_} None{}:
      none.at(G, vs, h)
    case None{} +b0:
      none.at(G, vs, h)

def vals.hold(as: Atms(), +e: Fl.Val, bs: Atms(), +g: Fl.Val, +vs: Fl.Val, h: Vals(as, e, bs, g), s: {Fl.Atom.vals(e, as) == Some{vs} : Mv()}) -> {Fl.Atom.vals(g, bs) == Some{vs} : Mv()}:
  match as bs:
    case Nil{} Nil{}:
      s
    case Con{+a, +as1} Con{+b, +bs1}:
      (p, q) = h
      cons.some(Fl.Atom.val(e, a), Fl.Atom.vals(e, as1), vs, {Fl.Atom.vals(g, bs) == Some{vs} : Mv()}, s, x => xs => ex => es => ev =>
        (%Equal.sym(Fl.Val, vs, Fl.Val.con{x, xs}, ev) : {Fl.Atom.vals(g, bs) == Some{_} : Mv()};
        %Equal.sym(Mv(), Fl.Atom.val(g, b), Some{x}, hold.of(Fl.Atom.val(e, a), g, b, x, held.of(a, e, b, g, p), ex)) : {Fl.Atom.vals.con(_, Fl.Atom.vals(g, bs1)) == Some{Fl.Val.con{x, xs}} : Mv()};
        %Equal.sym(Mv(), Fl.Atom.vals(g, bs1), Some{xs}, vals.hold(as1, e, bs1, g, xs, q, es)) : {Fl.Atom.vals.con(Some{x}, _) == Some{Fl.Val.con{x, xs}} : Mv()};
        {==}))
    case Nil{} Con{_, _}:
      Empty.absurd({Fl.Atom.vals(g, bs) == Some{vs} : Mv()}, h)
    case Con{+a, _} Nil{}:
      Empty.absurd({Fl.Atom.vals(g, bs) == Some{vs} : Mv()}, h)

def term.get(+e: Fl.Val, +a: Fl.Atom, -G: Type, h: K.Yes(Fl.Atom.is_term(e, a)), k: @+v: Fl.Val -> @x: {Fl.Atom.val(e, a) == Some{v} : Mv()} -> @y: K.Yes(Fl.Val.is_term(v)) -> G) -> G:
  By.maybe(Fl.Val, Fl.Atom.val(e, a), m => @e2: {Fl.Atom.val(e, a) == m : Mv()} -> @h2: K.Yes(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{}))) -> G, e2 => h2 => K.ff(G, h2), v2 => e2 => h2 => k(v2, e2, h2))({==})(h)

def term.put(+e: Fl.Val, +a: Fl.Atom, +v: Fl.Val, x: {Fl.Atom.val(e, a) == Some{v} : Mv()}, h: K.Yes(Fl.Val.is_term(v))) -> K.Yes(Fl.Atom.is_term(e, a)):
  %Equal.sym(Mv(), Fl.Atom.val(e, a), Some{v}, x) : K.Yes(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
  h

def term.hold(+e: Fl.Val, +a: Fl.Atom, +g: Fl.Val, +b: Fl.Atom, +h: Hold(Fl.Atom.val(e, a), g, b), t: K.Yes(Fl.Atom.is_term(e, a))) -> K.Yes(Fl.Atom.is_term(g, b)):
  term.get(e, a, K.Yes(Fl.Atom.is_term(g, b)), t, v => x => y => term.put(g, b, v, hold.of(Fl.Atom.val(e, a), g, b, v, h, x), y))

def terms.hold(as: Atms(), +e: Fl.Val, bs: Atms(), +g: Fl.Val, h: Vals(as, e, bs, g), +t: K.Yes(Fl.Atoms.are_terms(e, as))) -> K.Yes(Fl.Atoms.are_terms(g, bs)):
  match as bs:
    case _ Nil{}:
      {==}
    case Con{+a, +as1} Con{+b, +bs1}:
      (+p, q) = h
      K.and.i(Fl.Atom.is_term(g, b), Fl.Atoms.are_terms(g, bs1), term.hold(e, a, g, b, held.of(a, e, b, g, p), K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, as1), t)), terms.hold(as1, e, bs1, g, q, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, as1), t)))
    case Nil{} Con{_, _}:
      Empty.absurd(K.Yes(Fl.Atoms.are_terms(g, bs)), h)
# atoms of g are themselves in more levels
def vals.self(as: Atms(), +e: Fl.Val, +g: Fl.Val, +x: Ext(e, g)) -> Vals(as, e, as, g):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +as1}:
      ((By.maybe(Fl.Val, Fl.Atom.val(e, a), m => @h: {Fl.Atom.val(e, a) == m : Mv()} -> Hold(m, g, a), h => Unit{}, v => h => ext.val(e, g, a, v, x, h))({==}), kept.self(a)), vals.self(as1, e, g, x))

# a write that is fine
# --------------------

def Fine.put(+e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom) -> Bool:
  Fl.Atom.is_term(e, a) && (Fl.Atom.is_term(e, x) || Te.skips.is_nil(n, e, a, i))

def fine.put(+e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, ta: K.Yes(Fl.Atom.is_term(e, a)), tx: K.Yes(Fl.Atom.is_term(e, x))) -> K.Yes(Fine.put(e, a, n, i, x)):
  +s = Te.skips.is_nil(n, e, a, i)
  K.and.i(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, x) || s, ta, Bo.or.l(Fl.Atom.is_term(e, x), s, tx))

def skips.if(z: Bool, z2: Bool, m: Maybe<&2, Fl.Val>, +v: Fl.Val, +g: Fl.Val, +b: Fl.Atom, k: K.Yes.of2(z, z2), h: Hold(m, g, b), t: K.Yes(Fl.Val.skips(z, v, m))) -> K.Yes(Fl.Val.skips(z2, v, Fl.Atom.val(g, b))):
  match z z2 m:
    case True{} True{} Some{+y}:
      %Equal.sym(Mv(), Fl.Atom.val(g, b), m, h) : K.Yes(Fl.Val.skips(z, v, _))
      t
    case True{} True{} None{}:
      K.ff(K.Yes(Fl.Val.skips(z, v, Fl.Atom.val(g, b))), t)
    case True{} False{} _:
      K.ff(K.Yes(Fl.Val.skips(z2, v, Fl.Atom.val(g, b))), k)
    case False{} +z3 _:
      K.ff(K.Yes(Fl.Val.skips(z3, v, Fl.Atom.val(g, b))), t)

def put.hold(+e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, +g: Fl.Val, +a2: Fl.Atom, +n2: Fl.Atom, +i2: Fl.Atom, +x2: Fl.Atom, +ha: Hold(Fl.Atom.val(e, a), g, a2), kn: Kept(n, n2), hi: Hold(Fl.Atom.val(e, i), g, i2), hx: Hold(Fl.Atom.val(e, x), g, x2), +t: K.Yes(Fine.put(e, a, n, i, x))) -> K.Yes(Fine.put(g, a2, n2, i2, x2)):
  +t3 = Fl.Atom.is_term(e, a)
  +t2 = Fl.Atom.is_term(e, x)
  +t1 = Fl.Atom.is_term(g, x2)
  +s = Te.skips.is_nil(n, e, a, i)
  +s2 = Te.skips.is_nil(n2, g, a2, i2)
  +ta = {K.and.l(t3, t2 || s, t) : K.Yes(t3)}
  +tx = {K.and.r(t3, t2 || s, t) : K.Yes(t2 || s)}
  K.and.i(Fl.Atom.is_term(g, a2), t1 || s2, term.hold(e, a, g, a2, ha, ta),
    By.bool.of(t2, a3 => @h: K.Yes(a3 || s) -> K.Yes(t1 || s2), q => h => Bo.or.l(t1, s2, term.hold(e, x, g, x2, hx, q)), q => h => term.get(e, a, K.Yes(t1 || s2), ta, +v => +ea => w => Bo.or.r(t1, s2, (%Equal.sym(Mv(), Fl.Atom.val(g, a2), Some{v}, hold.of(Fl.Atom.val(e, a), g, a2, v, ha, ea)) : K.Yes(Fl.Val.skips(Fl.Atom.is_nil(n2), Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}), Fl.Atom.val(g, i2))); skips.if(Fl.Atom.is_nil(n), Fl.Atom.is_nil(n2), Fl.Atom.val(e, i), v, g, i2, kn, hi, (%ea : K.Yes(Fl.Val.skips(Fl.Atom.is_nil(n), Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}), Fl.Atom.val(e, i))); h))))))(tx))
def T(b: Bool) -> Data:
  {b == True{} : Bool}

# selection: the levels of a joined code
# ======================================
#
# e: the values of the old code; g: those of the joined one. A level of e is an atom of g, or a
# pair that g has no cell for yet. This file says what an atom of the old code is in g, and that
# more levels change nothing of it.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Mv() -> Data:
  Maybe<&2, Fl.Val>

# Cases
# -----

def opt.go(-A: Data, +m: Maybe<&2, A>, -G: Type, r: Maybe<&2, A>, e: {m == r : Maybe<&2, A>}, n: {m == None{} : Maybe<&2, A>} -> G, s: @+x: A -> @+e: {m == Some{x} : Maybe<&2, A>} -> G) -> G:
  match r:
    case None{}:
      n(e)
    case Some{+x}:
      s(x, e)

# a value that is there or not
def opt(-A: Data, +m: Maybe<&2, A>, -G: Type, n: {m == None{} : Maybe<&2, A>} -> G, s: @+x: A -> @+e: {m == Some{x} : Maybe<&2, A>} -> G) -> G:
  opt.go(A, m, G, m, {==}, n, s)

def two.go(+b: Bool, -G: Type, r: Bool, e: {b == r : Bool}, t: {b == True{} : Bool} -> G, f: {b == False{} : Bool} -> G) -> G:
  match r:
    case True{}:
      t(e)
    case False{}:
      f(e)

def two(+b: Bool, -G: Type, t: {b == True{} : Bool} -> G, f: {b == False{} : Bool} -> G) -> G:
  two.go(b, G, b, {==}, t, f)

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
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.lab{_}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.rfl{}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.opq{}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.tup{_, _, _}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.ctor{_, _}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.nat{_}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.u32{_}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.word{_, _}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.odd{_}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.fun{_, _}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.exp{_, _}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} Fl.Val.nil{}:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k), y)
    case Fl.Val.con{+a, +g1} Fl.Val.lab{_} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.rfl{} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.opq{} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.tup{_, _, _} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.ctor{_, _} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.nat{_} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.u32{_} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.word{_, _} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.odd{_} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.fun{_, _} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.exp{_, _} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
    case Fl.Val.con{+a, +g1} Fl.Val.nil{} +k0:
      Empty.absurd(Ext(Fl.Val.con{a, g1}, k0), x)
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
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} 0n:
      (p, _) = x
      %p : {Some{_} == Some{v} : Mv()}
      e
    case Fl.Val.con{+a, +g1} Fl.Val.con{+b, +h1} 1n+(+j):
      (_, q) = x
      ext.at(g1, h1, j, v, q, e)
    case Fl.Val.con{+a, +g1} Fl.Val.lab{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.rfl{} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.opq{} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.tup{_, _, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.ctor{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.nat{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.u32{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.word{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.odd{_} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.fun{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.exp{_, _} +j:
      Empty.absurd({Fl.Val.at(h, j) == Some{v} : Mv()}, x)
    case Fl.Val.con{+a, +g1} Fl.Val.nil{} +j:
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
      Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(Fl.Val.snoc(g1, x)), 1n+Fl.Val.length(g1), len.snoc(g1, x))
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
      Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(Fl.Val.append(g1, x)), Nat.add(Fl.Val.length(g1), Fl.Val.length(x)), len.app(g1, x))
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
      Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{a, y}, Fl.Val.append(Fl.Val.snoc(g1, v), x), Fl.Val.append(g1, Fl.Val.con{v, x}), app.snoc(g1, v, x))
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
      Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{a, y}, Fl.Val.append(g1, Fl.Val.con{v, Fl.Val.nil{}}), Fl.Val.snoc(g1, v), snoc.app(g1, v))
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
    case Some{v}:
      {Fl.Atom.val(g, b) == Some{v} : Mv()}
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
def nil.is(a: Fl.Atom, e: {Fl.Atom.is_nil(a) == True{} : Bool}) -> {a == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{+i}:
      K.ff({Fl.Atom.loc{i} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
    case Fl.Atom.imm{v}:
      match v:
        case Fl.Val.lab{+k1}:
          K.ff({Fl.Atom.imm{Fl.Val.lab{k1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.rfl{}:
          K.ff({Fl.Atom.imm{Fl.Val.rfl{}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.opq{}:
          K.ff({Fl.Atom.imm{Fl.Val.opq{}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.tup{+q1, +a1, +b1}:
          K.ff({Fl.Atom.imm{Fl.Val.tup{q1, a1, b1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.ctor{+k1, +vs1}:
          K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, vs1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.nat{+n1}:
          K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.u32{+u1}:
          K.ff({Fl.Atom.imm{Fl.Val.u32{u1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.word{+n1, +w1}:
          K.ff({Fl.Atom.imm{Fl.Val.word{n1, w1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.odd{+k1}:
          K.ff({Fl.Atom.imm{Fl.Val.odd{k1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.fun{+f1, +vs1}:
          K.ff({Fl.Atom.imm{Fl.Val.fun{f1, vs1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.exp{+f1, +vs1}:
          K.ff({Fl.Atom.imm{Fl.Val.exp{f1, vs1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)
        case Fl.Val.nil{}:
          {==}
        case Fl.Val.con{+a1, +b1}:
          K.ff({Fl.Atom.imm{Fl.Val.con{a1, b1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, e)

def val.at.nil(+g: Fl.Val, +b: Fl.Atom, +y: Fl.Val, +h: {Fl.Atom.val(g, b) == Some{y} : Maybe<&2, Fl.Val>}, e: {Fl.Atom.is_nil(b) == True{} : Bool}) -> {y == Fl.Val.nil{} : Fl.Val}:
  Equal.sym(Fl.Val, Fl.Val.nil{}, y, K.some.inj(Fl.Val, Fl.Val.nil{}, y, (%nil.is(b, e) : {Fl.Atom.val(g, _) == Some{y} : Maybe<&2, Fl.Val>}; h)))

def Val.is_num(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.u32{_}:
      True{}
    case _:
      False{}

# a number is no place of a size
def num.not.nil(+g: Fl.Val, +b: Fl.Atom, +X: U32, +h: {Fl.Atom.val(g, b) == Some{Fl.Val.u32{X}} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.is_nil(b) == False{} : Bool}:
  two(Fl.Atom.is_nil(b), {Fl.Atom.is_nil(b) == False{} : Bool},
    e => K.ft({Fl.Atom.is_nil(b) == False{} : Bool}, Equal.cong(Fl.Val, Bool, v => Val.is_num(v), Fl.Val.u32{X}, Fl.Val.nil{}, val.at.nil(g, b, Fl.Val.u32{X}, h, e))),
    e => e)

# b holds the place of the size of an array, when a does (Fl.Atom.is_nil)
def Kept(+a: Fl.Atom, +b: Fl.Atom) -> Data:
  T(Bool.or(Bool.not(Fl.Atom.is_nil(a)), Fl.Atom.is_nil(b)))

def kept.if(z: Bool) -> T(Bool.or(Bool.not(z), z)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def kept.self(+a: Fl.Atom) -> Kept(a, a):
  kept.if(Fl.Atom.is_nil(a))

def kept.no(-b: Fl.Atom, +a: Fl.Atom, e: {Fl.Atom.is_nil(a) == False{} : Bool}) -> Kept(a, b):
  %Equal.sym(Bool, Fl.Atom.is_nil(a), False{}, e) : T(Bool.or(Bool.not(_), Fl.Atom.is_nil(b)))
  {==}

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

def held.ext(+a: Fl.Atom, +e: Fl.Val, +b: Fl.Atom, +g: Fl.Val, +g2: Fl.Val, x: Ext(g, g2), h: K.P2(Hold(Fl.Atom.val(e, a), g, b), Kept(a, b))) -> K.P2(Hold(Fl.Atom.val(e, a), g2, b), Kept(a, b)):
  (p, k) = h
  (hold.ext(Fl.Atom.val(e, a), g, g2, b, x, p), k)

def held.of(-a: Fl.Atom, -e: Fl.Val, -b: Fl.Atom, -g: Fl.Val, h: K.P2(Hold(Fl.Atom.val(e, a), g, b), Kept(a, b))) -> Hold(Fl.Atom.val(e, a), g, b):
  (p, _) = h
  p

def vals.ext(as: Atms(), +e: Fl.Val, bs: Atms(), +g: Fl.Val, +g2: Fl.Val, +x: Ext(g, g2), h: Vals(as, e, bs, g)) -> Vals(as, e, bs, g2):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+a, +as1} Con{+b, +bs1}:
      (p, q) = h
      (held.ext(a, e, b, g, g2, x, p), vals.ext(as1, e, bs1, g, g2, x, q))
    case Nil{} Con{+b, +bs1}:
      Empty.absurd(Vals(Nil{}, e, Con{b, bs1}, g2), h)
    case Con{+a, +as1} Nil{}:
      Empty.absurd(Vals(Con{a, as1}, e, Nil{}, g2), h)

def cons.some(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, +vs: Fl.Val, -G: Type, h: {Fl.Atom.vals.con(a, b) == Some{vs} : Mv()},
  k: @+x: Fl.Val -> @+xs: Fl.Val -> @p: {a == Some{x} : Mv()} -> @q: {b == Some{xs} : Mv()} -> @r: {vs == Fl.Val.con{x, xs} : Fl.Val} -> G) -> G:
  match a b:
    case Some{+x} Some{+xs}:
      k(x, xs, {==}, {==}, Equal.sym(Fl.Val, Fl.Val.con{x, xs}, vs, K.some.inj(Fl.Val, Fl.Val.con{x, xs}, vs, h)))
    case Some{+x} None{}:
      none.at(G, vs, h)
    case None{} +b0:
      none.at(G, vs, h)

def vals.hold(as: Atms(), +e: Fl.Val, bs: Atms(), +g: Fl.Val, +vs: Fl.Val, h: Vals(as, e, bs, g), s: {Fl.Atom.vals(e, as) == Some{vs} : Mv()}) -> {Fl.Atom.vals(g, bs) == Some{vs} : Mv()}:
  match as bs:
    case Nil{} Nil{}:
      s
    case Con{+a, +as1} Con{+b, +bs1}:
      (p, q) = h
      cons.some(Fl.Atom.val(e, a), Fl.Atom.vals(e, as1), vs, {Fl.Atom.vals(g, Con{b, bs1}) == Some{vs} : Mv()}, s, x => xs => ex => es => ev =>
        (%Equal.sym(Fl.Val, vs, Fl.Val.con{x, xs}, ev) : {Fl.Atom.vals(g, Con{b, bs1}) == Some{_} : Mv()};
        %Equal.sym(Mv(), Fl.Atom.val(g, b), Some{x}, hold.of(Fl.Atom.val(e, a), g, b, x, held.of(a, e, b, g, p), ex)) : {Fl.Atom.vals.con(_, Fl.Atom.vals(g, bs1)) == Some{Fl.Val.con{x, xs}} : Mv()};
        %Equal.sym(Mv(), Fl.Atom.vals(g, bs1), Some{xs}, vals.hold(as1, e, bs1, g, xs, q, es)) : {Fl.Atom.vals.con(Some{x}, _) == Some{Fl.Val.con{x, xs}} : Mv()};
        {==}))
    case Nil{} Con{+b, +bs1}:
      Empty.absurd({Fl.Atom.vals(g, Con{b, bs1}) == Some{vs} : Mv()}, h)
    case Con{+a, +as1} Nil{}:
      Empty.absurd({Fl.Atom.vals(g, Nil{}) == Some{vs} : Mv()}, h)

def vals.len(as: Atms(), +e: Fl.Val, bs: Atms(), +g: Fl.Val, h: Vals(as, e, bs, g)) -> {List.length(&2, Fl.Atom, as) == List.length(&2, Fl.Atom, bs) : Nat}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +as1} Con{+b, +bs1}:
      (_, q) = h
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Atom, as1), List.length(&2, Fl.Atom, bs1), vals.len(as1, e, bs1, g, q))
    case Nil{} Con{+b, +bs1}:
      Empty.absurd({0n == 1n+List.length(&2, Fl.Atom, bs1) : Nat}, h)
    case Con{+a, +as1} Nil{}:
      Empty.absurd({1n+List.length(&2, Fl.Atom, as1) == 0n : Nat}, h)

# an atom that is a term
def term.get.go(m: Maybe<&2, Fl.Val>, +q: Maybe<&2, Fl.Val>, -G: Type, e: {q == m : Mv()}, h: T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{}))), k: @+v: Fl.Val -> @a: {q == Some{v} : Mv()} -> @b: T(Fl.Val.is_term(v)) -> G) -> G:
  match m:
    case Some{+v}:
      k(v, e, h)
    case None{}:
      K.ff(G, h)

def term.get(+e: Fl.Val, +a: Fl.Atom, -G: Type, h: T(Fl.Atom.is_term(e, a)), k: @+v: Fl.Val -> @x: {Fl.Atom.val(e, a) == Some{v} : Mv()} -> @y: T(Fl.Val.is_term(v)) -> G) -> G:
  term.get.go(Fl.Atom.val(e, a), Fl.Atom.val(e, a), G, {==}, h, k)

def term.put(+e: Fl.Val, +a: Fl.Atom, +v: Fl.Val, x: {Fl.Atom.val(e, a) == Some{v} : Mv()}, h: T(Fl.Val.is_term(v))) -> T(Fl.Atom.is_term(e, a)):
  %Equal.sym(Mv(), Fl.Atom.val(e, a), Some{v}, x) : T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
  h

def term.hold(+e: Fl.Val, +a: Fl.Atom, +g: Fl.Val, +b: Fl.Atom, +h: Hold(Fl.Atom.val(e, a), g, b), t: T(Fl.Atom.is_term(e, a))) -> T(Fl.Atom.is_term(g, b)):
  term.get(e, a, T(Fl.Atom.is_term(g, b)), t, v => x => y => term.put(g, b, v, hold.of(Fl.Atom.val(e, a), g, b, v, h, x), y))

def terms.hold(as: Atms(), +e: Fl.Val, bs: Atms(), +g: Fl.Val, h: Vals(as, e, bs, g), +t: T(Fl.Atoms.are_terms(e, as))) -> T(Fl.Atoms.are_terms(g, bs)):
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +as1} Con{+b, +bs1}:
      (+p, q) = h
      K.and.i(Fl.Atom.is_term(g, b), Fl.Atoms.are_terms(g, bs1), term.hold(e, a, g, b, held.of(a, e, b, g, p), K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, as1), t)), terms.hold(as1, e, bs1, g, q, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, as1), t)))
    case Nil{} Con{+b, +bs1}:
      Empty.absurd(T(Fl.Atoms.are_terms(g, Con{b, bs1})), h)
    case Con{+a, +as1} Nil{}:
      {==}

def self.go(m: Maybe<&2, Fl.Val>, +e: Fl.Val, +g: Fl.Val, +a: Fl.Atom, x: Ext(e, g), h: {Fl.Atom.val(e, a) == m : Mv()}) -> Hold(m, g, a):
  match m:
    case Some{+v}:
      ext.val(e, g, a, v, x, h)
    case None{}:
      Unit{}

# atoms of g are themselves in more levels
def vals.self(as: Atms(), +e: Fl.Val, +g: Fl.Val, +x: Ext(e, g)) -> Vals(as, e, as, g):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +as1}:
      ((self.go(Fl.Atom.val(e, a), e, g, a, x, {==}), kept.self(a)), vals.self(as1, e, g, x))

# a write that is fine
# --------------------

def or.l(a: Bool, -b: Bool, h: T(a)) -> T(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(T(False{} || b), h)

def or.r(a: Bool, -b: Bool, h: T(b)) -> T(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.no(+a: Bool, +b: Bool, n: {a == False{} : Bool}, h: T(a || b)) -> T(b):
  %n : T(_ || b)
  h

def Fine.put(+e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom) -> Bool:
  Fl.Atom.is_term(e, a) && (Fl.Atom.is_term(e, x) || Fl.Val.skips(Fl.Atom.is_nil(n), Maybe.default(&2, Fl.Val, Fl.Atom.val(e, a), Fl.Val.nil{}), Fl.Atom.val(e, i)))

def fine.put(+e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, ta: T(Fl.Atom.is_term(e, a)), tx: T(Fl.Atom.is_term(e, x))) -> T(Fine.put(e, a, n, i, x)):
  +s = Fl.Val.skips(Fl.Atom.is_nil(n), Maybe.default(&2, Fl.Val, Fl.Atom.val(e, a), Fl.Val.nil{}), Fl.Atom.val(e, i))
  K.and.i(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, x) || s, ta, or.l(Fl.Atom.is_term(e, x), s, tx))

def skips.if(z: Bool, z2: Bool, m: Maybe<&2, Fl.Val>, +v: Fl.Val, +g: Fl.Val, +b: Fl.Atom, k: T(Bool.or(Bool.not(z), z2)), h: Hold(m, g, b), t: T(Fl.Val.skips(z, v, m))) -> T(Fl.Val.skips(z2, v, Fl.Atom.val(g, b))):
  match z z2 m:
    case True{} True{} Some{+y}:
      %Equal.sym(Mv(), Fl.Atom.val(g, b), Some{y}, h) : T(Fl.Val.skips(True{}, v, _))
      t
    case True{} True{} None{}:
      K.ff(T(Fl.Val.skips(True{}, v, Fl.Atom.val(g, b))), t)
    case True{} False{} _:
      K.ff(T(Fl.Val.skips(False{}, v, Fl.Atom.val(g, b))), k)
    case False{} +z3 _:
      K.ff(T(Fl.Val.skips(z3, v, Fl.Atom.val(g, b))), t)

def put.skips(+e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +g: Fl.Val, +a2: Fl.Atom, +n2: Fl.Atom, +i2: Fl.Atom, +v: Fl.Val, +ea: {Fl.Atom.val(e, a) == Some{v} : Mv()}, +ha: Hold(Fl.Atom.val(e, a), g, a2), kn: Kept(n, n2), hi: Hold(Fl.Atom.val(e, i), g, i2),
  t: T(Fl.Val.skips(Fl.Atom.is_nil(n), Maybe.default(&2, Fl.Val, Fl.Atom.val(e, a), Fl.Val.nil{}), Fl.Atom.val(e, i)))) -> T(Fl.Val.skips(Fl.Atom.is_nil(n2), Maybe.default(&2, Fl.Val, Fl.Atom.val(g, a2), Fl.Val.nil{}), Fl.Atom.val(g, i2))):
  %Equal.sym(Mv(), Fl.Atom.val(g, a2), Some{v}, hold.of(Fl.Atom.val(e, a), g, a2, v, ha, ea)) : T(Fl.Val.skips(Fl.Atom.is_nil(n2), Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}), Fl.Atom.val(g, i2)))
  skips.if(Fl.Atom.is_nil(n), Fl.Atom.is_nil(n2), Fl.Atom.val(e, i), v, g, i2, kn, hi, (%ea : T(Fl.Val.skips(Fl.Atom.is_nil(n), Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}), Fl.Atom.val(e, i))); t))

def or.case(a: Bool, +c: Bool, +b: Bool, -G: Type, q: {c == a : Bool}, h: T(a || b), l: T(c) -> G, r: T(b) -> G) -> G:
  match a:
    case True{}:
      l(q)
    case False{}:
      r(h)

def put.hold(+e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, +g: Fl.Val, +a2: Fl.Atom, +n2: Fl.Atom, +i2: Fl.Atom, +x2: Fl.Atom, +ha: Hold(Fl.Atom.val(e, a), g, a2), kn: Kept(n, n2), hi: Hold(Fl.Atom.val(e, i), g, i2), hx: Hold(Fl.Atom.val(e, x), g, x2), +t: T(Fine.put(e, a, n, i, x))) -> T(Fine.put(g, a2, n2, i2, x2)):
  +s = Fl.Val.skips(Fl.Atom.is_nil(n), Maybe.default(&2, Fl.Val, Fl.Atom.val(e, a), Fl.Val.nil{}), Fl.Atom.val(e, i))
  +s2 = Fl.Val.skips(Fl.Atom.is_nil(n2), Maybe.default(&2, Fl.Val, Fl.Atom.val(g, a2), Fl.Val.nil{}), Fl.Atom.val(g, i2))
  +ta = {K.and.l(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, x) || s, t) : T(Fl.Atom.is_term(e, a))}
  +tx = {K.and.r(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, x) || s, t) : T(Fl.Atom.is_term(e, x) || s)}
  K.and.i(Fl.Atom.is_term(g, a2), Fl.Atom.is_term(g, x2) || s2, term.hold(e, a, g, a2, ha, ta),
    or.case(Fl.Atom.is_term(e, x), Fl.Atom.is_term(e, x), s, T(Fl.Atom.is_term(g, x2) || s2), {==}, tx,
      p => or.l(Fl.Atom.is_term(g, x2), s2, term.hold(e, x, g, x2, hx, p)),
      p => term.get(e, a, T(Fl.Atom.is_term(g, x2) || s2), ta, v => ea => w => or.r(Fl.Atom.is_term(g, x2), s2, put.skips(e, a, n, i, g, a2, n2, i2, v, ea, ha, kn, hi, p)))))

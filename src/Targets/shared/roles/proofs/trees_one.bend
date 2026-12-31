# The tree of a value says which value it is
# ==========================================
#
# In memory a list of one value is this value (rel.bend: List.tree). So a tree does not say all: fun{f, [[x]]} and fun{f, [x]}
# have one tree. But for such lists it says the value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re

# Levels
# ------

# Level.is_like and Levels.are_like of ../../../Pair/role.bend as Data
def Level.same(sent: Fl.Val, +real: Fl.Val) -> Data:
  Gc.Alt({sent == real : Fl.Val}, {Fl.Val.con{sent, Fl.Val.nil{}} == real : Fl.Val})

def Levels.same(sent: Fl.Val, real: Fl.Val) -> Data:
  match sent real:
    case Fl.Val.con{+x, xs} Fl.Val.con{+y, ys}:
      Gc.And(Level.same(x, y), Levels.same(xs, ys))
    case Fl.Val.nil{} Fl.Val.nil{}:
      Unit
    case _ _:
      Empty

# LAW: a value and the list of only this value have one tree
def level.tree(+x: Fl.Val, +y: Fl.Val, h: Level.same(x, y)) -> {Re.Tree.of(x) == Re.Tree.of(y) : Gc.Tree}:
  match h:
    case Inl{e}:
      Equal.cong(Fl.Val, Gc.Tree, v => Re.Tree.of(v), x, y, e)
    case Inr{e}:
      Equal.cong(Fl.Val, Gc.Tree, v => Re.Tree.of(v), Fl.Val.con{x, Fl.Val.nil{}}, y, e)

# as many levels, with the same trees
def Alike(+vs: Fl.Val, +us: Fl.Val) -> Data:
  Gc.And({Fl.Val.length(vs) == Fl.Val.length(us) : Nat}, {Re.Val.tree(vs, True{}) == Re.Val.tree(us, True{}) : Gc.Tree})

def alike.con(+x: Fl.Val, +xs: Fl.Val, +y: Fl.Val, +ys: Fl.Val, a: {Re.Tree.of(x) == Re.Tree.of(y) : Gc.Tree}, b: Alike(xs, ys)) -> Alike(Fl.Val.con{x, xs}, Fl.Val.con{y, ys}):
  (l, t) = b
  (Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(xs), Fl.Val.length(ys), l),
    K.cong2(Gc.Tree, Gc.Tree, Gc.Tree, u => us => Gc.Tree.con{u, us}, Re.Tree.of(x), Re.Tree.of(y), Re.Val.tree(xs, True{}), Re.Val.tree(ys, True{}), a, t))

# LAW: the levels of an offer, and those that it stands for
def levels.alike(vs: Fl.Val, us: Fl.Val, h: Levels.same(vs, us)) -> Alike(vs, us):
  match vs us h:
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{a, b}:
      alike.con(x, xs, y, ys, level.tree(x, y, a), levels.alike(xs, ys, b))
    case Fl.Val.nil{} Fl.Val.nil{} _:
      ({==}, {==})
    case Fl.Val.lab{+k1} +u e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, u), e)
    case Fl.Val.rfl{} +u e:
      Empty.absurd(Alike(Fl.Val.rfl{}, u), e)
    case Fl.Val.opq{} +u e:
      Empty.absurd(Alike(Fl.Val.opq{}, u), e)
    case Fl.Val.nat{+n1} +u e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, u), e)
    case Fl.Val.u32{U32{+w1}} +u e:
      Empty.absurd(Alike(Fl.Val.u32{U32{w1}}, u), e)
    case Fl.Val.word{+n1, +w1} +u e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, u), e)
    case Fl.Val.odd{+k1} +u e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, u), e)
    case Fl.Val.tup{+q1, +c1, +d1} +u e:
      Empty.absurd(Alike(Fl.Val.tup{q1, c1, d1}, u), e)
    case Fl.Val.ctor{+k1, +c1} +u e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, c1}, u), e)
    case Fl.Val.fun{+f1, +c1} +u e:
      Empty.absurd(Alike(Fl.Val.fun{f1, c1}, u), e)
    case Fl.Val.exp{+f1, +c1} +u e:
      Empty.absurd(Alike(Fl.Val.exp{f1, c1}, u), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.lab{k2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.rfl{}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.opq{}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.nat{n2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.u32{U32{+w2}} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.u32{U32{w2}}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.odd{k2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.tup{+q2, +c2, +d2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.tup{q2, c2, d2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.ctor{+k2, +c2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.ctor{k2, c2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.fun{+f2, +c2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.fun{f2, c2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.exp{+f2, +c2} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.exp{f2, c2}), e)
    case Fl.Val.con{+c1, +d1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.con{c1, d1}, Fl.Val.nil{}), e)
    case Fl.Val.nil{} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.lab{k2}), e)
    case Fl.Val.nil{} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.rfl{}), e)
    case Fl.Val.nil{} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.opq{}), e)
    case Fl.Val.nil{} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.nat{n2}), e)
    case Fl.Val.nil{} Fl.Val.u32{U32{+w2}} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.u32{U32{w2}}), e)
    case Fl.Val.nil{} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.nil{} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.odd{k2}), e)
    case Fl.Val.nil{} Fl.Val.tup{+q2, +c2, +d2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.tup{q2, c2, d2}), e)
    case Fl.Val.nil{} Fl.Val.ctor{+k2, +c2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.ctor{k2, c2}), e)
    case Fl.Val.nil{} Fl.Val.fun{+f2, +c2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.fun{f2, c2}), e)
    case Fl.Val.nil{} Fl.Val.exp{+f2, +c2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.exp{f2, c2}), e)
    case Fl.Val.nil{} Fl.Val.con{+c2, +d2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.con{c2, d2}), e)

def two.con(+a: Fl.Val, +b: Fl.Val, +c: Fl.Val, +d: Fl.Val, e: {a == b : Fl.Val}, g: {c == d : Fl.Val}) -> {Fl.Val.con{a, c} == Fl.Val.con{b, d} : Fl.Val}:
  K.cong2(Fl.Val, Fl.Val, Fl.Val, x => y => Fl.Val.con{x, y}, a, b, c, d, e, g)


def alike.fun(+g: Nt.Fn, +vs: Fl.Val, +us: Fl.Val, h: Alike(vs, us)) -> {Re.Tree.of(Fl.Val.fun{g, vs}) == Re.Tree.of(Fl.Val.fun{g, us}) : Gc.Tree}:
  (l, t) = h
  K.cong2(Nat, Gc.Tree, Gc.Tree, n => z => Re.Held.tree(n, Nt.Wd.fun{g}, Nt.Cell.fun{}, g, z), Fl.Val.length(vs), Fl.Val.length(us), Re.Val.tree(vs, True{}), Re.Val.tree(us, True{}), l, t)

# LAW: so the function that a helper makes of the offer has the tree of the real one
def levels.fun(+g: Nt.Fn, +vs: Fl.Val, +us: Fl.Val, h: Levels.same(vs, us)) -> {Re.Tree.of(Fl.Val.fun{g, vs}) == Re.Tree.of(Fl.Val.fun{g, us}) : Gc.Tree}:
  alike.fun(g, vs, us, levels.alike(vs, us, h))

# What a tree says of a value
# ---------------------------

# the list b of n entries: what is no list has none
def Held.norm(n: Nat, b: Fl.Val) -> Fl.Val:
  match n:
    case 0n:
      Fl.Val.nil{}
    case 1n+_:
      b

# the list of x and b, which is y
def List.norm(b: Fl.Val, x: Fl.Val, y: Fl.Val) -> Fl.Val:
  match b:
    case Fl.Val.nil{}:
      x
    case _:
      Fl.Val.con{x, y}

# v, where each list of one value is this value, but for the lists of what a constructor, a function or a thunk has. in: v is such a list
def Val.norm(v: Fl.Val, in: Bool) -> Fl.Val:
  match v in:
    case Fl.Val.con{a, b} True{}:
      Fl.Val.con{Val.norm(a, False{}), Val.norm(b, True{})}
    case Fl.Val.nil{} True{}:
      Fl.Val.nil{}
    case Fl.Val.con{a, +b} False{}:
      List.norm(b, Val.norm(a, False{}), Val.norm(b, False{}))
    case Fl.Val.tup{q, a, b} _:
      Fl.Val.tup{q, Val.norm(a, False{}), Val.norm(b, False{})}
    case Fl.Val.ctor{k, +vs} _:
      Fl.Val.ctor{k, Held.norm(Fl.Val.length(vs), Val.norm(vs, True{}))}
    case Fl.Val.fun{f, +vs} _:
      Fl.Val.fun{f, Held.norm(Fl.Val.length(vs), Val.norm(vs, True{}))}
    case Fl.Val.exp{f, +vs} _:
      Fl.Val.exp{f, Held.norm(Fl.Val.length(vs), Val.norm(vs, True{}))}
    case v0 _:
      v0

# the value of a word with no cell. A header stands for its function
def Wd.val(w: Nt.Wd) -> Fl.Val:
  match w:
    case Nt.Wd.ctor{k}:
      Fl.Val.ctor{k, Fl.Val.nil{}}
    case Nt.Wd.odd{k}:
      Fl.Val.odd{k}
    case Nt.Wd.lab{k}:
      Fl.Val.lab{k}
    case Nt.Wd.rfl{}:
      Fl.Val.rfl{}
    case Nt.Wd.opq{}:
      Fl.Val.opq{}
    case Nt.Wd.nat{n}:
      Fl.Val.nat{n}
    case Nt.Wd.word{n, w0}:
      Fl.Val.word{n, w0}
    case Nt.Wd.u32{w0}:
      Fl.Val.u32{U32{w0}}
    case Nt.Wd.fun{f}:
      Fl.Val.fun{f, Fl.Val.nil{}}
    case Nt.Wd.exp{f}:
      Fl.Val.exp{f, Fl.Val.nil{}}
    case Nt.Wd.hdr{_, f}:
      Fl.Val.fun{f, Fl.Val.nil{}}
    case _:
      Fl.Val.nil{}

# the value of a cell whose words have the values xs
def Cell.val(t: Nt.Cell, xs: Fl.Val) -> Fl.Val:
  match t xs:
    case Nt.Cell.ctor{k, _} vs:
      Fl.Val.ctor{k, vs}
    case Nt.Cell.pair{q} Fl.Val.con{a, Fl.Val.con{b, _}}:
      Fl.Val.tup{q, a, b}
    case Nt.Cell.con{} Fl.Val.con{a, Fl.Val.con{b, _}}:
      Fl.Val.con{a, b}
    case Nt.Cell.fun{} Fl.Val.con{Fl.Val.fun{f, _}, vs}:
      Fl.Val.fun{f, vs}
    case Nt.Cell.exp{} Fl.Val.con{Fl.Val.fun{f, _}, vs}:
      Fl.Val.exp{f, vs}
    case _ _:
      Fl.Val.nil{}

def Tree.val(z: Gc.Tree) -> Fl.Val:
  match z:
    case Gc.Tree.leaf{w}:
      Wd.val(w)
    case Gc.Tree.cell{t, _, xs}:
      Cell.val(t, Tree.val(xs))
    case Gc.Tree.nil{}:
      Fl.Val.nil{}
    case Gc.Tree.con{x, xs}:
      Fl.Val.con{Tree.val(x), Tree.val(xs)}

def ctor.back(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +y: Fl.Val, e: {Tree.val(xs) == y : Fl.Val}) -> {Tree.val(Re.Ctor.tree(n, k, d, xs)) == Fl.Val.ctor{k, Held.norm(n, y)} : Fl.Val}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      Equal.cong(Fl.Val, Fl.Val, v => Fl.Val.ctor{k, v}, Tree.val(xs), y, e)

def fun.back(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +y: Fl.Val, e: {Tree.val(xs) == y : Fl.Val}) -> {Tree.val(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs)) == Fl.Val.fun{f, Held.norm(n, y)} : Fl.Val}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      Equal.cong(Fl.Val, Fl.Val, v => Fl.Val.fun{f, v}, Tree.val(xs), y, e)

def exp.back(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +y: Fl.Val, e: {Tree.val(xs) == y : Fl.Val}) -> {Tree.val(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs)) == Fl.Val.exp{f, Held.norm(n, y)} : Fl.Val}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      Equal.cong(Fl.Val, Fl.Val, v => Fl.Val.exp{f, v}, Tree.val(xs), y, e)

def list.back(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, +v: Fl.Val, +w: Fl.Val, e: {Tree.val(x) == v : Fl.Val}, g: {Tree.val(y) == w : Fl.Val}) -> {Tree.val(Re.List.tree(b, x, y)) == List.norm(b, v, w) : Fl.Val}:
  match b:
    case Fl.Val.nil{}:
      e
    case Fl.Val.lab{+k1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.rfl{}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.opq{}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.nat{+n1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.u32{U32{+w1}}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.word{+n1, +w1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.odd{+k1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.tup{+q1, +c1, +d1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.ctor{+k1, +c1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.fun{+f1, +c1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.exp{+f1, +c1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)
    case Fl.Val.con{+c1, +d1}:
      two.con(Tree.val(x), v, Tree.val(y), w, e, g)

# LAW: a tree says its value, but for lists of one value
def tree.back(v: Fl.Val, in: Bool) -> {Tree.val(Re.Val.tree(v, in)) == Val.norm(v, in) : Fl.Val}:
  match v in:
    case Fl.Val.con{+a, +b} True{}:
      two.con(Tree.val(Re.Val.tree(a, False{})), Val.norm(a, False{}), Tree.val(Re.Val.tree(b, True{})), Val.norm(b, True{}), tree.back(a, False{}), tree.back(b, True{}))
    case Fl.Val.nil{} True{}:
      {==}
    case Fl.Val.nil{} False{}:
      {==}
    case Fl.Val.con{+a, +b} False{}:
      list.back(b, Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), Val.norm(a, False{}), Val.norm(b, False{}), tree.back(a, False{}), tree.back(b, False{}))
    case Fl.Val.tup{+q, +a, +b} _:
      K.cong2(Fl.Val, Fl.Val, Fl.Val, x => y => Fl.Val.tup{q, x, y}, Tree.val(Re.Val.tree(a, False{})), Val.norm(a, False{}), Tree.val(Re.Val.tree(b, False{})), Val.norm(b, False{}), tree.back(a, False{}), tree.back(b, False{}))
    case Fl.Val.ctor{+k, +vs} _:
      ctor.back(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), Val.norm(vs, True{}), tree.back(vs, True{}))
    case Fl.Val.fun{+f, +vs} _:
      fun.back(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), Val.norm(vs, True{}), tree.back(vs, True{}))
    case Fl.Val.exp{+f, +vs} _:
      exp.back(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), Val.norm(vs, True{}), tree.back(vs, True{}))
    case Fl.Val.lab{+k} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.nat{+n} _:
      {==}
    case Fl.Val.u32{U32{+w}} _:
      {==}
    case Fl.Val.word{+n, +w} _:
      {==}
    case Fl.Val.odd{+k} _:
      {==}

# LAW: values with one tree differ only by lists of one value
def tree.one(+v: Fl.Val, +u: Fl.Val, e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> {Val.norm(v, False{}) == Val.norm(u, False{}) : Fl.Val}:
  K.trans3(Fl.Val, Val.norm(v, False{}), Tree.val(Re.Tree.of(v)), Tree.val(Re.Tree.of(u)), Val.norm(u, False{}),
    Equal.sym(Fl.Val, Tree.val(Re.Tree.of(v)), Val.norm(v, False{}), tree.back(v, False{})), Equal.cong(Gc.Tree, Fl.Val, z => Tree.val(z), Re.Tree.of(v), Re.Tree.of(u), e), tree.back(u, False{}))

# Values that a tree says in full
# -------------------------------

def Val.is_nil(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nil{}:
      True{}
    case _:
      False{}

def Val.is_list(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nil{}:
      True{}
    case Fl.Val.con{_, _}:
      True{}
    case _:
      False{}

# v has no list of one value, but as what a constructor, a function or a thunk has. in: v is such a list
def Val.is_full(v: Fl.Val, in: Bool) -> Bool:
  match v in:
    case Fl.Val.con{a, b} True{}:
      Val.is_full(a, False{}) && Val.is_full(b, True{})
    case Fl.Val.nil{} True{}:
      True{}
    case Fl.Val.con{a, +b} False{}:
      Bool.not(Val.is_nil(b)) && (Val.is_full(a, False{}) && Val.is_full(b, False{}))
    case Fl.Val.tup{_, a, b} _:
      Val.is_full(a, False{}) && Val.is_full(b, False{})
    case Fl.Val.ctor{_, +vs} _:
      Val.is_list(vs) && Val.is_full(vs, True{})
    case Fl.Val.fun{_, +vs} _:
      Val.is_list(vs) && Val.is_full(vs, True{})
    case Fl.Val.exp{_, +vs} _:
      Val.is_list(vs) && Val.is_full(vs, True{})
    case _ _:
      True{}

def held.same(vs: Fl.Val, +w: Fl.Val, h: {Val.is_list(vs) == True{} : Bool}, e: {w == vs : Fl.Val}) -> {Held.norm(Fl.Val.length(vs), w) == vs : Fl.Val}:
  match vs h:
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.con{_, _} _:
      e
    case Fl.Val.lab{+k1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.lab{k1} : Fl.Val}, f0)
    case Fl.Val.rfl{} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.rfl{} : Fl.Val}, f0)
    case Fl.Val.opq{} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.opq{} : Fl.Val}, f0)
    case Fl.Val.nat{+n1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.nat{n1} : Fl.Val}, f0)
    case Fl.Val.u32{U32{+w1}} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.u32{U32{w1}} : Fl.Val}, f0)
    case Fl.Val.word{+n1, +w1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.word{n1, w1} : Fl.Val}, f0)
    case Fl.Val.odd{+k1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.odd{k1} : Fl.Val}, f0)
    case Fl.Val.tup{+q1, +c1, +d1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.tup{q1, c1, d1} : Fl.Val}, f0)
    case Fl.Val.ctor{+k1, +c1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.ctor{k1, c1} : Fl.Val}, f0)
    case Fl.Val.fun{+f1, +c1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.fun{f1, c1} : Fl.Val}, f0)
    case Fl.Val.exp{+f1, +c1} f0:
      K.ff({Held.norm(0n, w) == Fl.Val.exp{f1, c1} : Fl.Val}, f0)

def list.same(b: Fl.Val, +x: Fl.Val, +y: Fl.Val, +a: Fl.Val, h: {Bool.not(Val.is_nil(b)) == True{} : Bool}, e: {x == a : Fl.Val}, g: {y == b : Fl.Val}) -> {List.norm(b, x, y) == Fl.Val.con{a, b} : Fl.Val}:
  match b h g:
    case Fl.Val.nil{} f0 _:
      K.ff({x == Fl.Val.con{a, Fl.Val.nil{}} : Fl.Val}, f0)
    case Fl.Val.lab{+k1} _ g0:
      two.con(x, a, y, Fl.Val.lab{k1}, e, g0)
    case Fl.Val.rfl{} _ g0:
      two.con(x, a, y, Fl.Val.rfl{}, e, g0)
    case Fl.Val.opq{} _ g0:
      two.con(x, a, y, Fl.Val.opq{}, e, g0)
    case Fl.Val.nat{+n1} _ g0:
      two.con(x, a, y, Fl.Val.nat{n1}, e, g0)
    case Fl.Val.u32{U32{+w1}} _ g0:
      two.con(x, a, y, Fl.Val.u32{U32{w1}}, e, g0)
    case Fl.Val.word{+n1, +w1} _ g0:
      two.con(x, a, y, Fl.Val.word{n1, w1}, e, g0)
    case Fl.Val.odd{+k1} _ g0:
      two.con(x, a, y, Fl.Val.odd{k1}, e, g0)
    case Fl.Val.tup{+q1, +c1, +d1} _ g0:
      two.con(x, a, y, Fl.Val.tup{q1, c1, d1}, e, g0)
    case Fl.Val.ctor{+k1, +c1} _ g0:
      two.con(x, a, y, Fl.Val.ctor{k1, c1}, e, g0)
    case Fl.Val.fun{+f1, +c1} _ g0:
      two.con(x, a, y, Fl.Val.fun{f1, c1}, e, g0)
    case Fl.Val.exp{+f1, +c1} _ g0:
      two.con(x, a, y, Fl.Val.exp{f1, c1}, e, g0)
    case Fl.Val.con{+c1, +d1} _ g0:
      two.con(x, a, y, Fl.Val.con{c1, d1}, e, g0)

def norm.same(v: Fl.Val, in: Bool, h: {Val.is_full(v, in) == True{} : Bool}) -> {Val.norm(v, in) == v : Fl.Val}:
  match v in h:
    case Fl.Val.con{+a, +b} True{} +e:
      two.con(Val.norm(a, False{}), a, Val.norm(b, True{}), b, norm.same(a, False{}, K.and.l(Val.is_full(a, False{}), Val.is_full(b, True{}), e)), norm.same(b, True{}, K.and.r(Val.is_full(a, False{}), Val.is_full(b, True{}), e)))
    case Fl.Val.nil{} True{} _:
      {==}
    case Fl.Val.nil{} False{} _:
      {==}
    case Fl.Val.con{+a, +b} False{} +e:
      +g = {K.and.r(Bool.not(Val.is_nil(b)), Val.is_full(a, False{}) && Val.is_full(b, False{}), e) : {Val.is_full(a, False{}) && Val.is_full(b, False{}) == True{} : Bool}}
      list.same(b, Val.norm(a, False{}), Val.norm(b, False{}), a, K.and.l(Bool.not(Val.is_nil(b)), Val.is_full(a, False{}) && Val.is_full(b, False{}), e),
        norm.same(a, False{}, K.and.l(Val.is_full(a, False{}), Val.is_full(b, False{}), g)), norm.same(b, False{}, K.and.r(Val.is_full(a, False{}), Val.is_full(b, False{}), g)))
    case Fl.Val.tup{+q, +a, +b} _ +e:
      K.cong2(Fl.Val, Fl.Val, Fl.Val, x => y => Fl.Val.tup{q, x, y}, Val.norm(a, False{}), a, Val.norm(b, False{}), b, norm.same(a, False{}, K.and.l(Val.is_full(a, False{}), Val.is_full(b, False{}), e)), norm.same(b, False{}, K.and.r(Val.is_full(a, False{}), Val.is_full(b, False{}), e)))
    case Fl.Val.ctor{+k, +vs} _ +e:
      Equal.cong(Fl.Val, Fl.Val, w => Fl.Val.ctor{k, w}, Held.norm(Fl.Val.length(vs), Val.norm(vs, True{})), vs, held.same(vs, Val.norm(vs, True{}), K.and.l(Val.is_list(vs), Val.is_full(vs, True{}), e), norm.same(vs, True{}, K.and.r(Val.is_list(vs), Val.is_full(vs, True{}), e))))
    case Fl.Val.fun{+f, +vs} _ +e:
      Equal.cong(Fl.Val, Fl.Val, w => Fl.Val.fun{f, w}, Held.norm(Fl.Val.length(vs), Val.norm(vs, True{})), vs, held.same(vs, Val.norm(vs, True{}), K.and.l(Val.is_list(vs), Val.is_full(vs, True{}), e), norm.same(vs, True{}, K.and.r(Val.is_list(vs), Val.is_full(vs, True{}), e))))
    case Fl.Val.exp{+f, +vs} _ +e:
      Equal.cong(Fl.Val, Fl.Val, w => Fl.Val.exp{f, w}, Held.norm(Fl.Val.length(vs), Val.norm(vs, True{})), vs, held.same(vs, Val.norm(vs, True{}), K.and.l(Val.is_list(vs), Val.is_full(vs, True{}), e), norm.same(vs, True{}, K.and.r(Val.is_list(vs), Val.is_full(vs, True{}), e))))
    case Fl.Val.lab{+k} _ _:
      {==}
    case Fl.Val.rfl{} _ _:
      {==}
    case Fl.Val.opq{} _ _:
      {==}
    case Fl.Val.nat{+n} _ _:
      {==}
    case Fl.Val.u32{U32{+w}} _ _:
      {==}
    case Fl.Val.word{+n, +w} _ _:
      {==}
    case Fl.Val.odd{+k} _ _:
      {==}

# LAW: on such values a tree is that of one value only
def full.one(+v: Fl.Val, +u: Fl.Val, fv: {Val.is_full(v, False{}) == True{} : Bool}, fu: {Val.is_full(u, False{}) == True{} : Bool}, e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> {v == u : Fl.Val}:
  K.trans3(Fl.Val, v, Val.norm(v, False{}), Val.norm(u, False{}), u, Equal.sym(Fl.Val, Val.norm(v, False{}), v, norm.same(v, False{}, fv)), tree.one(v, u, e), norm.same(u, False{}, fu))

# LAW: the tree of such a value v is that of v and of the list of v, as Level.is_like says it
def full.like(+v: Fl.Val, +u: Fl.Val, +fv: {Val.is_full(v, False{}) == True{} : Bool}, h: Gc.Alt({Val.is_full(u, False{}) == True{} : Bool}, Hp.Ex(Fl.Val, x => Gc.And({u == Fl.Val.con{x, Fl.Val.nil{}} : Fl.Val}, {Val.is_full(x, False{}) == True{} : Bool}))), +e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> Level.same(v, u):
  match h:
    case Inl{fu}:
      Inl{full.one(v, u, fv, fu, e)}
    case Inr{Tuple{+x, Tuple{+g, fx}}}:
      Inr{(%Equal.sym(Fl.Val, u, Fl.Val.con{x, Fl.Val.nil{}}, g) : {Fl.Val.con{v, Fl.Val.nil{}} == _ : Fl.Val};
        Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{y, Fl.Val.nil{}}, v, x, full.one(v, x, fv, fx, (%g : {Re.Tree.of(v) == Re.Tree.of(_) : Gc.Tree}; e : {Re.Tree.of(v) == Re.Tree.of(Fl.Val.con{x, Fl.Val.nil{}}) : Gc.Tree}))))}

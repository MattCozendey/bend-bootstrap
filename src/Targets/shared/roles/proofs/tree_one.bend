# What the tree of a value says of it
# ===================================
#
# FACT levels: levels that are the same but for lists of one value have one tree. FACT term: a term without functions is known by its tree. It is not so with
# functions: they keep any values, and a list of one value has the tree of this value (two.terms). FACT level: a value that can be a list is known by its
# tree as Level.same says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./block_spec.bend as S
import ./state.bend as St

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Tr() -> Data:
  Gc.Tree

# FACT: two good terms with one tree
def two.terms(+f: Nt.Fn, +x: List<&2, Word(8n)>) -> K.P2({Re.Tree.of(Fl.Val.fun{f, Fl.Val.con{Fl.Val.con{Fl.Val.lab{x}, Fl.Val.nil{}}, Fl.Val.nil{}}}) == Re.Tree.of(Fl.Val.fun{f, Fl.Val.con{Fl.Val.lab{x}, Fl.Val.nil{}}}) : Tr()},
  K.P2(T(Re.Val.is_good(Fl.Val.fun{f, Fl.Val.con{Fl.Val.con{Fl.Val.lab{x}, Fl.Val.nil{}}, Fl.Val.nil{}}}, Re.Place.value{})), T(Re.Val.is_good(Fl.Val.fun{f, Fl.Val.con{Fl.Val.lab{x}, Fl.Val.nil{}}}, Re.Place.value{})))):
  ({==}, ({==}, {==}))

# Levels
# ------

def level.tree(+x: Fl.Val, +y: Fl.Val, h: St.Level.same(x, y)) -> {Re.Tree.of(x) == Re.Tree.of(y) : Tr()}:
  match h:
    case Inl{e}:
      %e : {Re.Tree.of(x) == Re.Tree.of(_) : Tr()}
      {==}
    case Inr{e}:
      %e : {Re.Tree.of(x) == Re.Tree.of(_) : Tr()}
      {==}

def Alike(+us: Fl.Val, +vs: Fl.Val) -> Data:
  K.P2({Re.Val.tree(us, True{}) == Re.Val.tree(vs, True{}) : Tr()}, {Fl.Val.length(us) == Fl.Val.length(vs) : Nat})

def con.alike(+x: Fl.Val, +xs: Fl.Val, +y: Fl.Val, +ys: Fl.Val, e: {Re.Tree.of(x) == Re.Tree.of(y) : Tr()}, h: Alike(xs, ys)) -> Alike(Fl.Val.con{x, xs}, Fl.Val.con{y, ys}):
  (a, b) = h
  ((%e : {Re.Val.tree(Fl.Val.con{x, xs}, True{}) == Gc.Tree.con{_, Re.Val.tree(ys, True{})} : Tr()}; Equal.cong(Tr(), Tr(), z => Gc.Tree.con{Re.Tree.of(x), z}, Re.Val.tree(xs, True{}), Re.Val.tree(ys, True{}), a)),
    Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(xs), Fl.Val.length(ys), b))

# FACT
def levels(us: Fl.Val, vs: Fl.Val, h: St.Levels.same(us, vs)) -> Alike(us, vs):
  match us vs h:
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{a, b}:
      con.alike(x, xs, y, ys, level.tree(x, y, a), levels(xs, ys, b))
    case Fl.Val.nil{} Fl.Val.nil{} _:
      ({==}, {==})
    case Fl.Val.lab{+k1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.lab{k2}), e)
    case Fl.Val.lab{+k1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.rfl{}), e)
    case Fl.Val.lab{+k1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.opq{}), e)
    case Fl.Val.lab{+k1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.lab{+k1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.lab{+k1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.nat{n2}), e)
    case Fl.Val.lab{+k1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.u32{n2}), e)
    case Fl.Val.lab{+k1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.lab{+k1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.odd{k2}), e)
    case Fl.Val.lab{+k1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.lab{+k1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.lab{+k1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.nil{}), e)
    case Fl.Val.lab{+k1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.lab{k1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.rfl{} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.lab{k2}), e)
    case Fl.Val.rfl{} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.rfl{}), e)
    case Fl.Val.rfl{} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.opq{}), e)
    case Fl.Val.rfl{} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.rfl{} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.rfl{} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.nat{n2}), e)
    case Fl.Val.rfl{} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.u32{n2}), e)
    case Fl.Val.rfl{} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.rfl{} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.odd{k2}), e)
    case Fl.Val.rfl{} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.rfl{} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.rfl{} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.nil{}), e)
    case Fl.Val.rfl{} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.rfl{}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.opq{} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.lab{k2}), e)
    case Fl.Val.opq{} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.rfl{}), e)
    case Fl.Val.opq{} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.opq{}), e)
    case Fl.Val.opq{} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.opq{} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.opq{} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.nat{n2}), e)
    case Fl.Val.opq{} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.u32{n2}), e)
    case Fl.Val.opq{} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.opq{} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.odd{k2}), e)
    case Fl.Val.opq{} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.opq{} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.opq{} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.nil{}), e)
    case Fl.Val.opq{} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.opq{}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.lab{k2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.rfl{}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.opq{}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.nat{n2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.u32{n2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.odd{k2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.nil{}), e)
    case Fl.Val.tup{+q1, +a1, +b1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.tup{q1, a1, b1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.lab{k2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.rfl{}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.opq{}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.nat{n2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.u32{n2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.odd{k2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.nil{}), e)
    case Fl.Val.ctor{+k1, +vs1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.ctor{k1, vs1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.nat{+n1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.lab{k2}), e)
    case Fl.Val.nat{+n1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.rfl{}), e)
    case Fl.Val.nat{+n1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.opq{}), e)
    case Fl.Val.nat{+n1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.nat{+n1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.nat{+n1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.nat{n2}), e)
    case Fl.Val.nat{+n1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.u32{n2}), e)
    case Fl.Val.nat{+n1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.nat{+n1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.odd{k2}), e)
    case Fl.Val.nat{+n1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.nat{+n1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.nat{+n1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.nil{}), e)
    case Fl.Val.nat{+n1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.nat{n1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.u32{+n1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.lab{k2}), e)
    case Fl.Val.u32{+n1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.rfl{}), e)
    case Fl.Val.u32{+n1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.opq{}), e)
    case Fl.Val.u32{+n1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.u32{+n1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.u32{+n1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.nat{n2}), e)
    case Fl.Val.u32{+n1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.u32{n2}), e)
    case Fl.Val.u32{+n1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.u32{+n1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.odd{k2}), e)
    case Fl.Val.u32{+n1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.u32{+n1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.u32{+n1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.nil{}), e)
    case Fl.Val.u32{+n1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.u32{n1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.lab{k2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.rfl{}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.opq{}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.nat{n2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.u32{n2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.odd{k2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.nil{}), e)
    case Fl.Val.word{+n1, +w1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.word{n1, w1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.odd{+k1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.lab{k2}), e)
    case Fl.Val.odd{+k1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.rfl{}), e)
    case Fl.Val.odd{+k1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.opq{}), e)
    case Fl.Val.odd{+k1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.odd{+k1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.odd{+k1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.nat{n2}), e)
    case Fl.Val.odd{+k1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.u32{n2}), e)
    case Fl.Val.odd{+k1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.odd{+k1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.odd{k2}), e)
    case Fl.Val.odd{+k1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.odd{+k1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.odd{+k1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.nil{}), e)
    case Fl.Val.odd{+k1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.odd{k1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.lab{k2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.rfl{}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.opq{}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.nat{n2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.u32{n2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.odd{k2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.nil{}), e)
    case Fl.Val.fun{+f1, +vs1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.fun{f1, vs1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.lab{k2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.rfl{}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.opq{}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.nat{n2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.u32{n2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.odd{k2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.nil{}), e)
    case Fl.Val.exp{+f1, +vs1} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.exp{f1, vs1}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.nil{} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.lab{k2}), e)
    case Fl.Val.nil{} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.rfl{}), e)
    case Fl.Val.nil{} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.opq{}), e)
    case Fl.Val.nil{} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.nil{} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.nil{} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.nat{n2}), e)
    case Fl.Val.nil{} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.u32{n2}), e)
    case Fl.Val.nil{} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.nil{} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.odd{k2}), e)
    case Fl.Val.nil{} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.nil{} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.nil{} Fl.Val.con{+a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.nil{}, Fl.Val.con{a2, b2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.lab{+k2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.lab{k2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.rfl{} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.rfl{}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.opq{} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.opq{}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.tup{+q2, +a2, +b2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.tup{q2, a2, b2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.ctor{+k2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.ctor{k2, vs2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.nat{+n2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.nat{n2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.u32{+n2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.u32{n2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.word{+n2, +w2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.word{n2, w2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.odd{+k2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.odd{k2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.fun{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.fun{f2, vs2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.exp{+f2, +vs2} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.exp{f2, vs2}), e)
    case Fl.Val.con{+a1, +b1} Fl.Val.nil{} e:
      Empty.absurd(Alike(Fl.Val.con{a1, b1}, Fl.Val.nil{}), e)

# FACT: so a function that keeps them has one tree
def fun.tree(+f: Nt.Fn, +us: Fl.Val, +vs: Fl.Val, h: Alike(us, vs)) -> {Re.Tree.of(Fl.Val.fun{f, us}) == Re.Tree.of(Fl.Val.fun{f, vs}) : Tr()}:
  (a, b) = h
  %a : {Re.Tree.of(Fl.Val.fun{f, us}) == Re.Held.tree(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, _) : Tr()}
  %b : {Re.Tree.of(Fl.Val.fun{f, us}) == Re.Held.tree(_, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(us, True{})) : Tr()}
  {==}

# FACT: and so have the frames
def frame.tree(+f: Nt.Fn, +us: Fl.Val, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, h: Alike(us, vs)) -> {Re.Frames.tree(Con{Fl.Frame{f, us}, fs}) == Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}) : Tr()}:
  (a, b) = h
  %a : {Re.Frames.tree(Con{Fl.Frame{f, us}, fs}) == Re.Cell.tree(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(fs), _}}) : Tr()}
  %b : {Re.Frames.tree(Con{Fl.Frame{f, us}, fs}) == Re.Cell.tree(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+_, f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(us, True{})}}) : Tr()}
  {==}

# Simple values
# -------------

def Val.is_list(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nil{}:
      True{}
    case Fl.Val.con{_, _}:
      True{}
    case _:
      False{}

# v has no function and no thunk, each list in it has terms and ends in nil, and pairs and constructors have terms
def Val.simple(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.con{+a, +b}:
      (Fl.Val.is_term(a) && Val.is_list(b)) && (Val.simple(a) && Val.simple(b))
    case Fl.Val.tup{_, +a, +b}:
      (Fl.Val.is_term(a) && Fl.Val.is_term(b)) && (Val.simple(a) && Val.simple(b))
    case Fl.Val.ctor{_, +vs}:
      Val.is_list(vs) && Val.simple(vs)
    case Fl.Val.fun{_, _}:
      False{}
    case Fl.Val.exp{_, _}:
      False{}
    case _:
      True{}

# From the tree to the value
# --------------------------

def Wd.back(w: Nt.Wd) -> Fl.Val:
  match w:
    case Nt.Wd.lab{k}:
      Fl.Val.lab{k}
    case Nt.Wd.rfl{}:
      Fl.Val.rfl{}
    case Nt.Wd.nil{}:
      Fl.Val.nil{}
    case Nt.Wd.odd{k}:
      Fl.Val.odd{k}
    case Nt.Wd.nat{n}:
      Fl.Val.nat{n}
    case Nt.Wd.u32{w}:
      Fl.Val.u32{U32{w}}
    case Nt.Wd.word{n, w}:
      Fl.Val.word{n, w}
    case Nt.Wd.ctor{k}:
      Fl.Val.ctor{k, Fl.Val.nil{}}
    case _:
      Fl.Val.opq{}

# the tail of a list
def Tail.back(v: Fl.Val) -> Fl.Val:
  match v:
    case Fl.Val.con{a, b}:
      Fl.Val.con{a, b}
    case v:
      Fl.Val.con{v, Fl.Val.nil{}}

def Cell.back(t: Nt.Cell, xs: Fl.Val) -> Fl.Val:
  match t xs:
    case Nt.Cell.ctor{k, _} vs:
      Fl.Val.ctor{k, vs}
    case Nt.Cell.pair{q} Fl.Val.con{a, Fl.Val.con{b, _}}:
      Fl.Val.tup{q, a, b}
    case Nt.Cell.con{} Fl.Val.con{a, Fl.Val.con{b, _}}:
      Fl.Val.con{a, Tail.back(b)}
    case _ _:
      Fl.Val.opq{}

def back(z: Gc.Tree) -> Fl.Val:
  match z:
    case Gc.Tree.leaf{w}:
      Wd.back(w)
    case Gc.Tree.nil{}:
      Fl.Val.nil{}
    case Gc.Tree.con{x, xs}:
      Fl.Val.con{back(x), back(xs)}
    case Gc.Tree.cell{t, _, xs}:
      Cell.back(t, back(xs))

# a list of one value as this value
def One(v: Fl.Val) -> Fl.Val:
  match v:
    case Fl.Val.con{a, Fl.Val.nil{}}:
      a
    case w:
      w

def term.one(v: Fl.Val, h: T(Fl.Val.is_term(v))) -> {One(v) == v : Fl.Val}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +b}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {==}
    case Fl.Val.nat{+n}:
      {==}
    case Fl.Val.u32{+n}:
      {==}
    case Fl.Val.word{+n, +w}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({One(Fl.Val.odd{k}) == Fl.Val.odd{k} : Fl.Val}, h)
    case Fl.Val.fun{+f, +vs}:
      {==}
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.nil{}:
      K.ff({One(Fl.Val.nil{}) == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+a, +b}:
      K.ff({One(Fl.Val.con{a, b}) == Fl.Val.con{a, b} : Fl.Val}, h)

def is.nil(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nil{}:
      True{}
    case _:
      False{}

def tail.term(v: Fl.Val, h: T(Fl.Val.is_term(v))) -> {Tail.back(v) == Fl.Val.con{v, Fl.Val.nil{}} : Fl.Val}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +b}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {==}
    case Fl.Val.nat{+n}:
      {==}
    case Fl.Val.u32{+n}:
      {==}
    case Fl.Val.word{+n, +w}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Tail.back(Fl.Val.odd{k}) == Fl.Val.con{Fl.Val.odd{k}, Fl.Val.nil{}} : Fl.Val}, h)
    case Fl.Val.fun{+f, +vs}:
      {==}
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.nil{}:
      K.ff({Tail.back(Fl.Val.nil{}) == Fl.Val.con{Fl.Val.nil{}, Fl.Val.nil{}} : Fl.Val}, h)
    case Fl.Val.con{+a, +b}:
      K.ff({Tail.back(Fl.Val.con{a, b}) == Fl.Val.con{Fl.Val.con{a, b}, Fl.Val.nil{}} : Fl.Val}, h)

def tail.one(v: Fl.Val, +a: Fl.Val, +l: T(Val.is_list(v)), +s: T(Val.simple(v)), +n: {is.nil(v) == False{} : Bool}) -> {Fl.Val.con{a, Tail.back(One(v))} == Fl.Val.con{a, v} : Fl.Val}:
  match v:
    case Fl.Val.lab{+k}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.lab{k}))} == Fl.Val.con{a, Fl.Val.lab{k}} : Fl.Val}, l)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.rfl{}))} == Fl.Val.con{a, Fl.Val.rfl{}} : Fl.Val}, l)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.opq{}))} == Fl.Val.con{a, Fl.Val.opq{}} : Fl.Val}, l)
    case Fl.Val.tup{+q, +c, +d}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.tup{q, c, d}))} == Fl.Val.con{a, Fl.Val.tup{q, c, d}} : Fl.Val}, l)
    case Fl.Val.ctor{+k, +vs}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.ctor{k, vs}))} == Fl.Val.con{a, Fl.Val.ctor{k, vs}} : Fl.Val}, l)
    case Fl.Val.nat{+n1}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.nat{n1}))} == Fl.Val.con{a, Fl.Val.nat{n1}} : Fl.Val}, l)
    case Fl.Val.u32{+n1}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.u32{n1}))} == Fl.Val.con{a, Fl.Val.u32{n1}} : Fl.Val}, l)
    case Fl.Val.word{+n1, +w}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.word{n1, w}))} == Fl.Val.con{a, Fl.Val.word{n1, w}} : Fl.Val}, l)
    case Fl.Val.odd{+k}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.odd{k}))} == Fl.Val.con{a, Fl.Val.odd{k}} : Fl.Val}, l)
    case Fl.Val.fun{+f, +vs}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.fun{f, vs}))} == Fl.Val.con{a, Fl.Val.fun{f, vs}} : Fl.Val}, l)
    case Fl.Val.exp{+f, +vs}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.exp{f, vs}))} == Fl.Val.con{a, Fl.Val.exp{f, vs}} : Fl.Val}, l)
    case Fl.Val.nil{}:
      K.ft({Fl.Val.con{a, Tail.back(One(Fl.Val.nil{}))} == Fl.Val.con{a, Fl.Val.nil{}} : Fl.Val}, n)
    case Fl.Val.con{+c, Fl.Val.nil{}}:
      Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{a, z}, Tail.back(c), Fl.Val.con{c, Fl.Val.nil{}}, tail.term(c, K.and.l(Fl.Val.is_term(c), True{}, K.and.l(Fl.Val.is_term(c) && True{}, Val.simple(c) && True{}, s))))
    case Fl.Val.con{+c, Fl.Val.con{+d, +e}}:
      {==}
    case Fl.Val.con{+c, Fl.Val.lab{+k}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.lab{k}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.lab{k}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.lab{k}), s)))
    case Fl.Val.con{+c, Fl.Val.rfl{}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.rfl{}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.rfl{}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.rfl{}), s)))
    case Fl.Val.con{+c, Fl.Val.opq{}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.opq{}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.opq{}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.opq{}), s)))
    case Fl.Val.con{+c, Fl.Val.tup{+q, +c2, +d2}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.tup{q, c2, d2}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.tup{q, c2, d2}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.tup{q, c2, d2}), s)))
    case Fl.Val.con{+c, Fl.Val.ctor{+k, +vs}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.ctor{k, vs}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.ctor{k, vs}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.ctor{k, vs}), s)))
    case Fl.Val.con{+c, Fl.Val.nat{+n1}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.nat{n1}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nat{n1}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.nat{n1}), s)))
    case Fl.Val.con{+c, Fl.Val.u32{+n1}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.u32{n1}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.u32{n1}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.u32{n1}), s)))
    case Fl.Val.con{+c, Fl.Val.word{+n1, +w}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.word{n1, w}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.word{n1, w}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.word{n1, w}), s)))
    case Fl.Val.con{+c, Fl.Val.odd{+k}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.odd{k}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.odd{k}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.odd{k}), s)))
    case Fl.Val.con{+c, Fl.Val.fun{+f, +vs}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.fun{f, vs}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.fun{f, vs}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.fun{f, vs}), s)))
    case Fl.Val.con{+c, Fl.Val.exp{+f, +vs}}:
      K.ff({Fl.Val.con{a, Tail.back(One(Fl.Val.con{c, Fl.Val.exp{f, vs}}))} == Fl.Val.con{a, Fl.Val.con{c, Fl.Val.exp{f, vs}}} : Fl.Val}, K.and.r(Fl.Val.is_term(c), False{}, K.and.l(Fl.Val.is_term(c) && False{}, Val.simple(c) && Val.simple(Fl.Val.exp{f, vs}), s)))

# the con cell of a and b
def con.back(b: Fl.Val, +a: Fl.Val, +l: T(Val.is_list(b)), +s: T(Val.simple(b)), +x: Gc.Tree, +y: Gc.Tree, +ea: {back(x) == a : Fl.Val}, +eb: {back(y) == One(b) : Fl.Val}) -> {back(Re.List.tree(b, x, y)) == One(Fl.Val.con{a, b}) : Fl.Val}:
  match b:
    case Fl.Val.nil{}:
      ea
    case Fl.Val.con{+c, +d}:
      +v = {Fl.Val.con{c, d} : Fl.Val}
      %Equal.sym(Fl.Val, back(x), a, ea) : {Fl.Val.con{_, Tail.back(back(y))} == Fl.Val.con{a, v} : Fl.Val}
      %Equal.sym(Fl.Val, back(y), One(v), eb) : {Fl.Val.con{a, Tail.back(_)} == Fl.Val.con{a, v} : Fl.Val}
      tail.one(v, a, l, s, {==})
    case Fl.Val.lab{+k}:
      K.ff({back(Re.List.tree(Fl.Val.lab{k}, x, y)) == One(Fl.Val.con{a, Fl.Val.lab{k}}) : Fl.Val}, l)
    case Fl.Val.rfl{}:
      K.ff({back(Re.List.tree(Fl.Val.rfl{}, x, y)) == One(Fl.Val.con{a, Fl.Val.rfl{}}) : Fl.Val}, l)
    case Fl.Val.opq{}:
      K.ff({back(Re.List.tree(Fl.Val.opq{}, x, y)) == One(Fl.Val.con{a, Fl.Val.opq{}}) : Fl.Val}, l)
    case Fl.Val.tup{+q, +c, +d}:
      K.ff({back(Re.List.tree(Fl.Val.tup{q, c, d}, x, y)) == One(Fl.Val.con{a, Fl.Val.tup{q, c, d}}) : Fl.Val}, l)
    case Fl.Val.ctor{+k, +vs}:
      K.ff({back(Re.List.tree(Fl.Val.ctor{k, vs}, x, y)) == One(Fl.Val.con{a, Fl.Val.ctor{k, vs}}) : Fl.Val}, l)
    case Fl.Val.nat{+n1}:
      K.ff({back(Re.List.tree(Fl.Val.nat{n1}, x, y)) == One(Fl.Val.con{a, Fl.Val.nat{n1}}) : Fl.Val}, l)
    case Fl.Val.u32{+n1}:
      K.ff({back(Re.List.tree(Fl.Val.u32{n1}, x, y)) == One(Fl.Val.con{a, Fl.Val.u32{n1}}) : Fl.Val}, l)
    case Fl.Val.word{+n1, +w}:
      K.ff({back(Re.List.tree(Fl.Val.word{n1, w}, x, y)) == One(Fl.Val.con{a, Fl.Val.word{n1, w}}) : Fl.Val}, l)
    case Fl.Val.odd{+k}:
      K.ff({back(Re.List.tree(Fl.Val.odd{k}, x, y)) == One(Fl.Val.con{a, Fl.Val.odd{k}}) : Fl.Val}, l)
    case Fl.Val.fun{+f, +vs}:
      K.ff({back(Re.List.tree(Fl.Val.fun{f, vs}, x, y)) == One(Fl.Val.con{a, Fl.Val.fun{f, vs}}) : Fl.Val}, l)
    case Fl.Val.exp{+f, +vs}:
      K.ff({back(Re.List.tree(Fl.Val.exp{f, vs}, x, y)) == One(Fl.Val.con{a, Fl.Val.exp{f, vs}}) : Fl.Val}, l)

def zero.not(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

def empty(vs: Fl.Val, l: T(Val.is_list(vs)), e: {Fl.Val.length(vs) == 0n : Nat}) -> {vs == Fl.Val.nil{} : Fl.Val}:
  match vs:
    case Fl.Val.lab{+k}:
      K.ff({Fl.Val.lab{k} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.rfl{} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.opq{} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.tup{+q, +a, +b}:
      K.ff({Fl.Val.tup{q, a, b} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.ctor{+k, +vs}:
      K.ff({Fl.Val.ctor{k, vs} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.nat{+n}:
      K.ff({Fl.Val.nat{n} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.u32{+n}:
      K.ff({Fl.Val.u32{n} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.word{+n, +w}:
      K.ff({Fl.Val.word{n, w} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.odd{+k}:
      K.ff({Fl.Val.odd{k} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.fun{+f, +vs}:
      K.ff({Fl.Val.fun{f, vs} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.exp{+f, +vs}:
      K.ff({Fl.Val.exp{f, vs} == Fl.Val.nil{} : Fl.Val}, l)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K.ft({Fl.Val.con{a, b} == Fl.Val.nil{} : Fl.Val}, Equal.cong(Nat, Bool, n => zero.not(n), 1n+Fl.Val.length(b), 0n, e))

def ctor.back(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +vs: Fl.Val, +xs: Gc.Tree, +en: {Fl.Val.length(vs) == n : Nat}, +l: T(Val.is_list(vs)), +e: {back(xs) == vs : Fl.Val}) -> {back(Re.Ctor.tree(n, k, d, xs)) == Fl.Val.ctor{k, vs} : Fl.Val}:
  match n:
    case 0n:
      %Equal.sym(Fl.Val, vs, Fl.Val.nil{}, empty(vs, l, en)) : {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{k, _} : Fl.Val}
      {==}
    case 1n+_:
      Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.ctor{k, z}, back(xs), vs, e)

# in: v as the list of its values
def Goal(v: Fl.Val, in: Bool) -> Data:
  match in:
    case True{}:
      {back(Re.Val.tree(v, True{})) == v : Fl.Val}
    case False{}:
      {back(Re.Val.tree(v, False{})) == One(v) : Fl.Val}

# only a list is looked at as one
def Fit(v: Fl.Val, in: Bool) -> Bool:
  match in:
    case True{}:
      Val.is_list(v)
    case False{}:
      True{}

def term.back(+a: Fl.Val, +t: T(Fl.Val.is_term(a)), h: Goal(a, False{})) -> {back(Re.Tree.of(a)) == a : Fl.Val}:
  Equal.trans(Fl.Val, back(Re.Tree.of(a)), One(a), a, h, term.one(a, t))

def both.back(+a: Fl.Val, +b: Fl.Val, +q: Bk.Quan, +d: Bool, ea: {back(Re.Tree.of(a)) == a : Fl.Val}, eb: {back(Re.Tree.of(b)) == b : Fl.Val}) -> {back(Re.Cell.tree(Nt.Cell.pair{q}, d, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)))) == Fl.Val.tup{q, a, b} : Fl.Val}:
  %Equal.sym(Fl.Val, back(Re.Tree.of(a)), a, ea) : {Fl.Val.tup{q, _, back(Re.Tree.of(b))} == Fl.Val.tup{q, a, b} : Fl.Val}
  %Equal.sym(Fl.Val, back(Re.Tree.of(b)), b, eb) : {Fl.Val.tup{q, a, _} == Fl.Val.tup{q, a, b} : Fl.Val}
  {==}

def list.back(+a: Fl.Val, +b: Fl.Val, ea: {back(Re.Tree.of(a)) == a : Fl.Val}, eb: {back(Re.Val.tree(b, True{})) == b : Fl.Val}) -> {Fl.Val.con{back(Re.Tree.of(a)), back(Re.Val.tree(b, True{}))} == Fl.Val.con{a, b} : Fl.Val}:
  %Equal.sym(Fl.Val, back(Re.Tree.of(a)), a, ea) : {Fl.Val.con{_, back(Re.Val.tree(b, True{}))} == Fl.Val.con{a, b} : Fl.Val}
  %Equal.sym(Fl.Val, back(Re.Val.tree(b, True{})), b, eb) : {Fl.Val.con{a, _} == Fl.Val.con{a, b} : Fl.Val}
  {==}

# FACT: a simple value comes back from its tree
def backs(v: Fl.Val, in: Bool, +s: T(Val.simple(v)), +l: T(Fit(v, in))) -> Goal(v, in):
  match v in:
    case Fl.Val.con{+a, +b} True{}:
      +t1 = Fl.Val.is_term(a) && Val.is_list(b)
      +t2 = Val.simple(a) && Val.simple(b)
      +h1 = {K.and.l(t1, t2, s) : T(t1)}
      +h2 = {K.and.r(t1, t2, s) : T(t2)}
      list.back(a, b, term.back(a, K.and.l(Fl.Val.is_term(a), Val.is_list(b), h1), backs(a, False{}, K.and.l(Val.simple(a), Val.simple(b), h2), {==})), backs(b, True{}, K.and.r(Val.simple(a), Val.simple(b), h2), K.and.r(Fl.Val.is_term(a), Val.is_list(b), h1)))
    case Fl.Val.con{+a, +b} False{}:
      +t1 = Fl.Val.is_term(a) && Val.is_list(b)
      +t2 = Val.simple(a) && Val.simple(b)
      +h1 = {K.and.l(t1, t2, s) : T(t1)}
      +h2 = {K.and.r(t1, t2, s) : T(t2)}
      con.back(b, a, K.and.r(Fl.Val.is_term(a), Val.is_list(b), h1), K.and.r(Val.simple(a), Val.simple(b), h2), Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), term.back(a, K.and.l(Fl.Val.is_term(a), Val.is_list(b), h1), backs(a, False{}, K.and.l(Val.simple(a), Val.simple(b), h2), {==})),
        backs(b, False{}, K.and.r(Val.simple(a), Val.simple(b), h2), {==}))
    case Fl.Val.tup{+q, +a, +b} False{}:
      +t1 = Fl.Val.is_term(a) && Fl.Val.is_term(b)
      +t2 = Val.simple(a) && Val.simple(b)
      +h1 = {K.and.l(t1, t2, s) : T(t1)}
      +h2 = {K.and.r(t1, t2, s) : T(t2)}
      both.back(a, b, q, Fl.Val.is_data(Fl.Val.tup{q, a, b}), term.back(a, K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), h1), backs(a, False{}, K.and.l(Val.simple(a), Val.simple(b), h2), {==})),
        term.back(b, K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), h1), backs(b, False{}, K.and.r(Val.simple(a), Val.simple(b), h2), {==})))
    case Fl.Val.ctor{+k, +vs} False{}:
      +h1 = {K.and.l(Val.is_list(vs), Val.simple(vs), s) : T(Val.is_list(vs))}
      ctor.back(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), vs, Re.Val.tree(vs, True{}), {==}, h1, backs(vs, True{}, K.and.r(Val.is_list(vs), Val.simple(vs), s), h1))
    case Fl.Val.nil{} True{}:
      {==}
    case Fl.Val.lab{+k} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.lab{k}, True{})) == Fl.Val.lab{k} : Fl.Val}, l)
    case Fl.Val.lab{+k} False{}:
      {==}
    case Fl.Val.rfl{} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.rfl{}, True{})) == Fl.Val.rfl{} : Fl.Val}, l)
    case Fl.Val.rfl{} False{}:
      {==}
    case Fl.Val.opq{} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.opq{}, True{})) == Fl.Val.opq{} : Fl.Val}, l)
    case Fl.Val.opq{} False{}:
      {==}
    case Fl.Val.tup{+q, +a, +b} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.tup{q, a, b}, True{})) == Fl.Val.tup{q, a, b} : Fl.Val}, l)
    case Fl.Val.ctor{+k, +vs} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.ctor{k, vs}, True{})) == Fl.Val.ctor{k, vs} : Fl.Val}, l)
    case Fl.Val.nat{+n} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.nat{n}, True{})) == Fl.Val.nat{n} : Fl.Val}, l)
    case Fl.Val.nat{+n} False{}:
      {==}
    case Fl.Val.u32{+n} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.u32{n}, True{})) == Fl.Val.u32{n} : Fl.Val}, l)
    case Fl.Val.u32{U32{+n}} False{}:
      {==}
    case Fl.Val.word{+n, +w} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.word{n, w}, True{})) == Fl.Val.word{n, w} : Fl.Val}, l)
    case Fl.Val.word{+n, +w} False{}:
      {==}
    case Fl.Val.odd{+k} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.odd{k}, True{})) == Fl.Val.odd{k} : Fl.Val}, l)
    case Fl.Val.odd{+k} False{}:
      {==}
    case Fl.Val.fun{+f, +vs} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.fun{f, vs}, True{})) == Fl.Val.fun{f, vs} : Fl.Val}, l)
    case Fl.Val.fun{+f, +vs} False{}:
      K.ff({back(Re.Val.tree(Fl.Val.fun{f, vs}, False{})) == Fl.Val.fun{f, vs} : Fl.Val}, s)
    case Fl.Val.exp{+f, +vs} True{}:
      K.ff({back(Re.Val.tree(Fl.Val.exp{f, vs}, True{})) == Fl.Val.exp{f, vs} : Fl.Val}, l)
    case Fl.Val.exp{+f, +vs} False{}:
      K.ff({back(Re.Val.tree(Fl.Val.exp{f, vs}, False{})) == Fl.Val.exp{f, vs} : Fl.Val}, s)
    case Fl.Val.nil{} False{}:
      {==}

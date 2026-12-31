# The value that a block has, and those that its word stands for
# ==============================================================
#
# The writer of a block refuses functions and thunks (../block.bend). Without them only the list of a value has the tree of another
# value, as Level.is_like of ../../../Pair/role.bend says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ./state.bend as St
import ./tree_one.bend as O
import ./word_one.bend as W

# Values without functions
# ------------------------

# v has no function and no thunk
def Val.is_own(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.ctor{_, vs}:
      Val.is_own(vs)
    case Fl.Val.tup{_, a, b}:
      Val.is_own(a) && Val.is_own(b)
    case Fl.Val.con{a, b}:
      Val.is_own(a) && Val.is_own(b)
    case Fl.Val.fun{_, _}:
      False{}
    case Fl.Val.exp{_, _}:
      False{}
    case _:
      True{}

def own.simple(w: Fl.Val, in: Bool, +g: O.T(Re.Val.is_good(w, O.At.place(in))), +t: O.T(O.Terms(w, in)), +h: O.T(Val.is_own(w))) -> O.Simple(w, in):
  match w in:
    case Fl.Val.con{+a, +b} True{}:
      +ga = Re.Val.is_good(a, Re.Place.value{})
      +gb = Re.Val.is_good(b, Re.Place.fields{})
      +g1 = {K.and.l(Fl.Val.is_term(a) && ga, gb, g) : O.T(Fl.Val.is_term(a) && ga)}
      +ta = {K.and.l(Fl.Val.is_term(a), ga, g1) : O.T(Fl.Val.is_term(a))}
      O.con.simple(a, b, ta, own.simple(a, False{}, K.and.r(Fl.Val.is_term(a), ga, g1), ta, K.and.l(Val.is_own(a), Val.is_own(b), h)), own.simple(b, True{}, K.and.r(Fl.Val.is_term(a) && ga, gb, g), {==}, K.and.r(Val.is_own(a), Val.is_own(b), h)))
    case Fl.Val.con{+a, +b} False{}:
      K.ff(O.Simple(Fl.Val.con{a, b}, False{}), t)
    case Fl.Val.nil{} True{}:
      ({==}, {==})
    case Fl.Val.nil{} False{}:
      ({==}, {==})
    case Fl.Val.odd{+k} False{}:
      ({==}, {==})
    case Fl.Val.odd{+k} True{}:
      K.ff(O.Simple(Fl.Val.odd{k}, True{}), g)
    case Fl.Val.tup{+q, +a, +b} True{}:
      K.ff(O.Simple(Fl.Val.tup{q, a, b}, True{}), g)
    case Fl.Val.ctor{+k, +vs} True{}:
      K.ff(O.Simple(Fl.Val.ctor{k, vs}, True{}), g)
    case Fl.Val.fun{+f, +vs} True{}:
      K.ff(O.Simple(Fl.Val.fun{f, vs}, True{}), g)
    case Fl.Val.exp{+f, +vs} True{}:
      K.ff(O.Simple(Fl.Val.exp{f, vs}, True{}), g)
    case Fl.Val.fun{+f, +vs} False{}:
      K.ff(O.Simple(Fl.Val.fun{f, vs}, False{}), h)
    case Fl.Val.exp{+f, +vs} False{}:
      K.ff(O.Simple(Fl.Val.exp{f, vs}, False{}), h)
    case Fl.Val.tup{+q, +a, +b} False{}:
      +ga = Re.Val.is_good(a, Re.Place.value{})
      +gb = Re.Val.is_good(b, Re.Place.value{})
      +tt = Fl.Val.is_term(a) && Fl.Val.is_term(b)
      +g2 = {K.and.l(tt && ga, gb, g) : O.T(tt && ga)}
      +g1 = {K.and.l(tt, ga, g2) : O.T(tt)}
      +ta = {K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), g1) : O.T(Fl.Val.is_term(a))}
      +tb = {K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), g1) : O.T(Fl.Val.is_term(b))}
      O.tup.simple(q, a, b, ta, tb, own.simple(a, False{}, K.and.r(tt, ga, g2), ta, K.and.l(Val.is_own(a), Val.is_own(b), h)), own.simple(b, False{}, K.and.r(tt && ga, gb, g), tb, K.and.r(Val.is_own(a), Val.is_own(b), h)))
    case Fl.Val.ctor{+k, +vs} False{}:
      O.ctor.simple(k, vs, own.simple(vs, True{}, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), g), {==}, h))
    case Fl.Val.lab{+k} True{}:
      K.ff(O.Simple(Fl.Val.lab{k}, True{}), g)
    case Fl.Val.lab{+k} False{}:
      ({==}, {==})
    case Fl.Val.rfl{} True{}:
      K.ff(O.Simple(Fl.Val.rfl{}, True{}), g)
    case Fl.Val.rfl{} False{}:
      ({==}, {==})
    case Fl.Val.opq{} True{}:
      K.ff(O.Simple(Fl.Val.opq{}, True{}), g)
    case Fl.Val.opq{} False{}:
      ({==}, {==})
    case Fl.Val.nat{+n} True{}:
      K.ff(O.Simple(Fl.Val.nat{n}, True{}), g)
    case Fl.Val.nat{+n} False{}:
      ({==}, {==})
    case Fl.Val.u32{+n} True{}:
      K.ff(O.Simple(Fl.Val.u32{n}, True{}), g)
    case Fl.Val.u32{+n} False{}:
      ({==}, {==})
    case Fl.Val.word{+n, +w} True{}:
      K.ff(O.Simple(Fl.Val.word{n, w}, True{}), g)
    case Fl.Val.word{+n, +w} False{}:
      ({==}, {==})

# LAW: such a good term is the only good term with its tree
def own.term(+v: Fl.Val, +w: Fl.Val, +tv: O.T(Fl.Val.is_term(v)), +gv: O.T(Re.Val.is_good(v, Re.Place.value{})), +h: O.T(Val.is_own(v)), +tw: O.T(Fl.Val.is_term(w)), +gw: O.T(Re.Val.is_good(w, Re.Place.value{})), +e: {Re.Tree.of(v) == Re.Tree.of(w) : Gc.Tree}) -> {v == w : Fl.Val}:
  +s = {O.simple.of(v, False{}, own.simple(v, False{}, gv, tv, h)) : O.T(O.Val.simple(v))}
  +t = {O.simple.of(w, False{}, O.of.free(w, False{}, gw, tw, (%e : O.T(O.Tree.is_free(_)); O.free(v, False{}, s, {==})))) : O.T(O.Val.simple(w))}
  Equal.trans(Fl.Val, v, O.One(v), w, Equal.sym(Fl.Val, O.One(v), v, O.term.one(v, tv)), Equal.trans(Fl.Val, O.One(v), O.One(w), w, O.simple.one(v, w, s, t, e), O.term.one(w, tw)))

# Lists of one value
# ------------------

# the tree z is that of a term
def Tree.is_term(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.cell{Nt.Cell.con{}, _, _}:
      False{}
    case Gc.Tree.leaf{Nt.Wd.nil{}}:
      False{}
    case Gc.Tree.leaf{Nt.Wd.odd{_}}:
      False{}
    case _:
      True{}

def ctor.term(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree) -> O.T(Tree.is_term(Re.Ctor.tree(n, k, d, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def fun.term(n: Nat, +f: Nt.Fn, +xs: Gc.Tree) -> O.T(Tree.is_term(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def exp.term(n: Nat, +f: Nt.Fn, +xs: Gc.Tree) -> O.T(Tree.is_term(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def tree.term(v: Fl.Val, t: O.T(Fl.Val.is_term(v))) -> O.T(Tree.is_term(Re.Tree.of(v))):
  match v t:
    case Fl.Val.ctor{+k, +vs} _:
      ctor.term(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}))
    case Fl.Val.fun{+f, +vs} _:
      fun.term(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}))
    case Fl.Val.exp{+f, +vs} _:
      exp.term(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}))
    case Fl.Val.tup{_, _, _} _:
      {==}
    case Fl.Val.lab{+k} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.nat{+n} _:
      {==}
    case Fl.Val.u32{U32{+w1}} _:
      {==}
    case Fl.Val.word{+n, +w1} _:
      {==}
    case Fl.Val.odd{+k} e:
      K.ff(O.T(Tree.is_term(Re.Tree.of(Fl.Val.odd{k}))), e)
    case Fl.Val.nil{} e:
      K.ff(O.T(Tree.is_term(Re.Tree.of(Fl.Val.nil{}))), e)
    case Fl.Val.con{+c, +d} e:
      K.ff(O.T(Tree.is_term(Re.Tree.of(Fl.Val.con{c, d}))), e)

def not.term(-G: Data, +v: Fl.Val, +z: Gc.Tree, t: O.T(Fl.Val.is_term(v)), e: {Re.Tree.of(v) == z : Gc.Tree}, no: {Tree.is_term(z) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Tree.is_term(z), True{}, Equal.sym(Bool, Tree.is_term(z), False{}, no), (%e : O.T(Tree.is_term(_)); tree.term(v, t))))

# what is known of the value v of a row
def Sent(+v: Fl.Val) -> Data:
  Gc.And(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))))

def like.term(+v: Fl.Val, +u: Fl.Val, s: Sent(v), +t: O.T(Fl.Val.is_term(u)), +g: O.T(Re.Val.is_good(u, Re.Place.value{})), +e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> {v == u : Fl.Val}:
  (+a, (+b, +c)) = s
  own.term(v, u, a, b, c, t, g, e)

def like.con(+v: Fl.Val, +a: Fl.Val, b: Fl.Val, +s: Sent(v), +g: O.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{})), +e: {Re.Tree.of(v) == Re.Tree.of(Fl.Val.con{a, b}) : Gc.Tree}) -> St.Level.same(v, Fl.Val.con{a, b}):
  match b g e:
    case Fl.Val.nil{} +g0 +e0:
      +ta = {Fl.Val.is_term(a) : Bool}
      +ga = {Re.Val.is_good(a, Re.Place.value{}) : Bool}
      +h = {K.and.l(ta && ga, True{}, g0) : O.T(ta && ga)}
      Inr{Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.con{x, Fl.Val.nil{}}, v, a, like.term(v, a, s, K.and.l(ta, ga, h), K.and.r(ta, ga, h), e0))}
    case Fl.Val.lab{+k} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.lab{k}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.lab{k}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.rfl{} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.rfl{}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.rfl{}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.opq{} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.opq{}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.opq{}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.nat{+n} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.nat{n}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.nat{n}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.u32{U32{+w1}} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.u32{U32{w1}}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.u32{U32{w1}}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.word{+n, +w1} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.word{n, w1}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.word{n, w1}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.odd{+k} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.odd{k}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.odd{k}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.tup{+q, +c, +d} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.tup{q, c, d}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.tup{q, c, d}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.ctor{+l, +c} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.ctor{l, c}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.ctor{l, c}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.fun{+f, +c} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.fun{f, c}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.fun{f, c}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.exp{+f, +c} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.exp{f, c}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.exp{f, c}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.con{+c, +d} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.con{c, d}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.con{c, d}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})

# LAW: v is a good term with no function. Then a good value with its tree is v or the list of v
def tree.like(+v: Fl.Val, u: Fl.Val, +s: Sent(v), g: O.T(Re.Val.is_good(u, Re.Place.value{})), e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> St.Level.same(v, u):
  match u g e:
    case Fl.Val.con{+a, +b} +g0 +e0:
      like.con(v, a, b, s, g0, e0)
    case Fl.Val.odd{+k} _ e0:
      not.term(St.Level.same(v, Fl.Val.odd{k}), v, Re.Tree.of(Fl.Val.odd{k}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.nil{} _ e0:
      not.term(St.Level.same(v, Fl.Val.nil{}), v, Re.Tree.of(Fl.Val.nil{}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(Val.is_own(v))), s), e0, {==})
    case Fl.Val.lab{+k} +g0 +e0:
      Inl{like.term(v, Fl.Val.lab{k}, s, {==}, g0, e0)}
    case Fl.Val.rfl{} +g0 +e0:
      Inl{like.term(v, Fl.Val.rfl{}, s, {==}, g0, e0)}
    case Fl.Val.opq{} +g0 +e0:
      Inl{like.term(v, Fl.Val.opq{}, s, {==}, g0, e0)}
    case Fl.Val.nat{+n} +g0 +e0:
      Inl{like.term(v, Fl.Val.nat{n}, s, {==}, g0, e0)}
    case Fl.Val.u32{U32{+w1}} +g0 +e0:
      Inl{like.term(v, Fl.Val.u32{U32{w1}}, s, {==}, g0, e0)}
    case Fl.Val.word{+n, +w1} +g0 +e0:
      Inl{like.term(v, Fl.Val.word{n, w1}, s, {==}, g0, e0)}
    case Fl.Val.tup{+q, +c, +d} +g0 +e0:
      Inl{like.term(v, Fl.Val.tup{q, c, d}, s, {==}, g0, e0)}
    case Fl.Val.ctor{+l, +c} +g0 +e0:
      Inl{like.term(v, Fl.Val.ctor{l, c}, s, {==}, g0, e0)}
    case Fl.Val.fun{+f, +c} +g0 +e0:
      Inl{like.term(v, Fl.Val.fun{f, c}, s, {==}, g0, e0)}
    case Fl.Val.exp{+f, +c} +g0 +e0:
      Inl{like.term(v, Fl.Val.exp{f, c}, s, {==}, g0, e0)}

# LAW: so a word that holds such a v stands for each good value u that it holds, as the law of a pair allows
def word.like(+v: Fl.Val, +u: Fl.Val, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd, +s: Sent(v), +g: O.T(Re.Val.is_good(u, Re.Place.value{})),
  a: Ah.Holds(Re.Tree.of(v), m, new, old, w), b: Ah.Holds(Re.Tree.of(u), m, new, old, w)) -> St.Level.same(v, u):
  tree.like(v, u, s, g, W.word(v, u, m, new, old, w, a, b))

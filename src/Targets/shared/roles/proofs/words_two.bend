# roles: the words of a call and more words behind them
# =====================================================
#
# A list of trees, then leaves: what holds the words of both holds each of them, and the words of the leaves are the leaves.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Select/proofs/rel.bend as Re

def Ws() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# FACT: both lists
def join(zs: Gc.Tree, +ys: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), ws: Ws(), +us: Ws(), h: Ah.Holds.all(zs, m, new, old, ws), g: Ah.Holds.all(ys, m, new, old, us)) -> Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, List.append(&2, Nt.Wd, ws, us)):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      g
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (a, join(rest, ys, m, new, old, more, us, b, g))
    case Gc.Tree.nil{} Con{_, _} h:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, List.append(&2, Nt.Wd, ws, us)), h)
    case Gc.Tree.con{_, _} Nil{} h:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, List.append(&2, Nt.Wd, ws, us)), h)
    case Gc.Tree.leaf{_} Nil{} h:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, List.append(&2, Nt.Wd, ws, us)), h)
    case Gc.Tree.leaf{_} Con{_, _} h:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, List.append(&2, Nt.Wd, ws, us)), h)
    case Gc.Tree.cell{_, _, _} Nil{} h:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, List.append(&2, Nt.Wd, ws, us)), h)
    case Gc.Tree.cell{_, _, _} Con{_, _} h:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, List.append(&2, Nt.Wd, ws, us)), h)

# a list of trees
def Is.list(zs: Gc.Tree) -> Data:
  match zs:
    case Gc.Tree.nil{}:
      Unit
    case Gc.Tree.con{_, rest}:
      Is.list(rest)
    case _:
      Empty

# FACT: what holds words is one
def is.list(zs: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), ws: Ws(), h: Ah.Holds.all(zs, m, new, old, ws)) -> Is.list(zs):
  match zs ws h:
    case Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, b}:
      is.list(rest, m, new, old, more, b)
    case Gc.Tree.con{_, _} Nil{} h:
      Empty.absurd(Is.list(zs), h)
    case Gc.Tree.leaf{_} Nil{} h:
      h
    case Gc.Tree.leaf{_} Con{_, _} h:
      h
    case Gc.Tree.cell{_, _, _} Nil{} h:
      h
    case Gc.Tree.cell{_, _, _} Con{_, _} h:
      h

def Cut(+zs: Gc.Tree, +ys: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), +vs: Ws()) -> Data:
  Hp.Ex(Ws(), ws => Hp.Ex(Ws(), us => Gc.And({vs == List.append(&2, Nt.Wd, ws, us) : Ws()}, Gc.And(Ah.Holds.all(zs, m, new, old, ws), Ah.Holds.all(ys, m, new, old, us)))))

def cut.con(+x: Gc.Tree, +rest: Gc.Tree, +ys: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +more: Ws(), a: Ah.Holds(x, m, new, old, w), h: Cut(rest, ys, m, new, old, more)) -> Cut(Gc.Tree.con{x, rest}, ys, m, new, old, Con{w, more}):
  (+ws, (+us, (e, (b, c)))) = h
  (Con{w, ws}, (us, (Equal.cong(Ws(), Ws(), l => Con{w, l}, more, List.append(&2, Nt.Wd, ws, us), e), ((a, b), c))))

# FACT: and back
def cut(zs: Gc.Tree, +ys: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), vs: Ws(), l: Is.list(zs), h: Ah.Holds.all(Re.Trees.append(zs, ys), m, new, old, vs)) -> Cut(zs, ys, m, new, old, vs):
  match zs vs l h:
    case Gc.Tree.nil{} +vs _ h:
      (Nil{}, (vs, ({==}, (Unit{}, h))))
    case Gc.Tree.con{+x, +rest} Con{+w, +more} l Tuple{a, b}:
      cut.con(x, rest, ys, m, new, old, w, more, a, cut(rest, ys, m, new, old, more, l, b))
    case Gc.Tree.con{_, _} Nil{} _ h:
      Empty.absurd(Cut(zs, ys, m, new, old, Nil{}), h)
    case Gc.Tree.leaf{_} +vs l _:
      Empty.absurd(Cut(zs, ys, m, new, old, vs), l)
    case Gc.Tree.cell{_, _, _} +vs l _:
      Empty.absurd(Cut(zs, ys, m, new, old, vs), l)

# FACT: no array is in both
def pure(zs: Gc.Tree, +ys: Gc.Tree, l: Is.list(zs), h: Ak.Pure(zs), g: Ak.Pure(ys)) -> Ak.Pure(Re.Trees.append(zs, ys)):
  match zs l h:
    case Gc.Tree.nil{} _ _:
      g
    case Gc.Tree.con{+x, +rest} l Tuple{a, b}:
      (a, pure(rest, ys, l, b, g))
    case Gc.Tree.leaf{_} l _:
      Empty.absurd(Ak.Pure(Re.Trees.append(zs, ys)), l)
    case Gc.Tree.cell{_, _, _} l _:
      Empty.absurd(Ak.Pure(Re.Trees.append(zs, ys)), l)

# Leaves
# ------

def Leaves(us: Ws()) -> Gc.Tree:
  match us:
    case Nil{}:
      Gc.Tree.nil{}
    case Con{+u, rest}:
      Gc.Tree.con{Gc.Tree.leaf{u}, Leaves(rest)}

def leaf.is(+u: Nt.Wd, +w: Nt.Wd, +m: Ws(), +new: Spots(), +old: Spots(), h: Gc.Holds(Gc.Tree.leaf{u}, m, new, old, w)) -> {w == u : Nt.Wd}:
  (e, _) = h
  Equal.sym(Nt.Wd, u, w, e)

def con.is(+u: Nt.Wd, +w: Nt.Wd, +us: Ws(), +vs: Ws(), a: {w == u : Nt.Wd}, b: {vs == us : Ws()}) -> {Con{w, vs} == Con{u, us} : Ws()}:
  %Equal.sym(Nt.Wd, w, u, a) : {Con{_, vs} == Con{u, us} : Ws()}
  Equal.cong(Ws(), Ws(), l => Con{u, l}, vs, us, b)

# FACT: words that hold leaves are they
def leaves.are(us: Ws(), +m: Ws(), +new: Spots(), +old: Spots(), vs: Ws(), h: Ah.Holds.all(Leaves(us), m, new, old, vs)) -> {vs == us : Ws()}:
  match us vs h:
    case Nil{} Nil{} _:
      {==}
    case Con{+u, +rest} Con{+w, +more} Tuple{a, b}:
      con.is(u, w, rest, more, leaf.is(u, w, m, new, old, Ah.leaf(u, m, new, old, w, a)), leaves.are(rest, m, new, old, more, b))
    case Nil{} Con{_, _} h:
      Empty.absurd({vs == us : Ws()}, h)
    case Con{_, _} Nil{} h:
      Empty.absurd({vs == us : Ws()}, h)

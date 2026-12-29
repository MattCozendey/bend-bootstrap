# selection: the tree of an array
# ===============================
#
# The value that has the tree of 2^k elements is an array, and what the functions of arrays give
# has the trees that those of the runtime make.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_tree.bend as At
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_open.bend as So
import ./sim_ctor.bend as Ct
import ./walk_val.bend as W
import ./walk_flow.bend as Wf

# Constructors
# ------------

# 1 for the cell of a constructor
def Tree.sort(z: Gc.Tree) -> Nat:
  match z:
    case Gc.Tree.cell{Nt.Cell.ctor{_, _}, _, _}:
      1n
    case _:
      0n

def Tree.name(z: Gc.Tree) -> List<&2, Word(8n)>:
  match z:
    case Gc.Tree.cell{Nt.Cell.ctor{k, _}, _, _}:
      k
    case _:
      Nil{}

def Tree.size(z: Gc.Tree) -> Nat:
  match z:
    case Gc.Tree.cell{Nt.Cell.ctor{_, n}, _, _}:
      n
    case _:
      0n

def Tree.data(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.cell{_, d, _}:
      d
    case _:
      False{}

def Tree.parts(z: Gc.Tree) -> Gc.Tree:
  match z:
    case Gc.Tree.cell{_, _, zs}:
      zs
    case _:
      z

def Tree.head(z: Gc.Tree) -> Gc.Tree:
  match z:
    case Gc.Tree.con{x, _}:
      x
    case _:
      z

def Tree.tail(z: Gc.Tree) -> Gc.Tree:
  match z:
    case Gc.Tree.con{_, y}:
      y
    case _:
      z

def Ctor(+v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +d: Bool, +zs: Gc.Tree) -> Data:
  Hp.Ex(Fl.Val, vs => K.P2({v == Fl.Val.ctor{k, vs} : Fl.Val}, K.P2({Fl.Val.length(vs) == 1n+n : Nat}, K.P2({Fl.Val.is_data(v) == d : Bool}, {Re.Val.tree(vs, True{}) == zs : Gc.Tree}))))

def not.ctor(-T: Data, z: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +d: Bool, +zs: Gc.Tree, s: {Tree.sort(z) == 0n : Nat}, e: {z == Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs} : Gc.Tree}) -> T:
  K.zero.succ(T, 0n, Equal.trans(Nat, 0n, Tree.sort(z), 1n, Equal.sym(Nat, Tree.sort(z), 0n, s), Equal.cong(Gc.Tree, Nat, x => Tree.sort(x), z, Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs}, e)))

def held.sort(n: Nat, w: Nt.Wd, t: Nt.Cell, f: Nt.Fn, xs: Gc.Tree, s: {Tree.sort(Gc.Tree.cell{t, False{}, Gc.Tree.nil{}}) == 0n : Nat}) -> {Tree.sort(Re.Held.tree(n, w, t, f, xs)) == 0n : Nat}:
  match n t:
    case 0n _:
      {==}
    case 1n+_ Nt.Cell.ctor{_, _}:
      s
    case 1n+_ Nt.Cell.pair{_}:
      {==}
    case 1n+_ Nt.Cell.fun{}:
      {==}
    case 1n+_ Nt.Cell.exp{}:
      {==}
    case 1n+_ Nt.Cell.con{}:
      {==}
    case 1n+_ Nt.Cell.frame{}:
      {==}

def ctor.go(m: Nat, +j: List<&2, Word(8n)>, +vs: Fl.Val, +el: {Fl.Val.length(vs) == m : Nat}, +k: List<&2, Word(8n)>, +n: Nat, +d: Bool, +zs: Gc.Tree,
  +e: {Re.Ctor.tree(m, j, Fl.Val.is_data(Fl.Val.ctor{j, vs}), Re.Val.tree(vs, True{})) == Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs} : Gc.Tree}) -> Ctor(Fl.Val.ctor{j, vs}, k, n, d, zs):
  match m:
    case 0n:
      not.ctor(Ctor(Fl.Val.ctor{j, vs}, k, n, d, zs), Gc.Tree.leaf{Nt.Wd.ctor{j}}, k, n, d, zs, {==}, e)
    case 1n+(+p):
      +one = {Gc.Tree.cell{Nt.Cell.ctor{j, 1n+p}, Fl.Val.is_data(Fl.Val.ctor{j, vs}), Re.Val.tree(vs, True{})} : Gc.Tree}
      +two = {Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs} : Gc.Tree}
      (vs, (Equal.cong(Gc.Tree, Fl.Val, x => Fl.Val.ctor{Tree.name(x), vs}, one, two, e),
        (Equal.trans(Nat, Fl.Val.length(vs), 1n+p, 1n+n, el, Equal.cong(Gc.Tree, Nat, x => Tree.size(x), one, two, e)),
          (Equal.cong(Gc.Tree, Bool, x => Tree.data(x), one, two, e), Equal.cong(Gc.Tree, Gc.Tree, x => Tree.parts(x), one, two, e)))))

# the value whose tree is the cell of a constructor
def ctor(v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +d: Bool, +zs: Gc.Tree, term: Ss.T(Fl.Val.is_term(v)), +e: {Re.Tree.of(v) == Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs} : Gc.Tree}) -> Ctor(v, k, n, d, zs):
  match v:
    case Fl.Val.ctor{+j, +vs}:
      ctor.go(Fl.Val.length(vs), j, vs, {==}, k, n, d, zs, e)
    case Fl.Val.fun{+f, +vs}:
      not.ctor(Ctor(Fl.Val.fun{f, vs}, k, n, d, zs), Re.Tree.of(Fl.Val.fun{f, vs}), k, n, d, zs, held.sort(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==}), e)
    case Fl.Val.exp{+f, +vs}:
      not.ctor(Ctor(Fl.Val.exp{f, vs}, k, n, d, zs), Re.Tree.of(Fl.Val.exp{f, vs}), k, n, d, zs, held.sort(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==}), e)
    case Fl.Val.con{+a, +b}:
      K.ff(Ctor(Fl.Val.con{a, b}, k, n, d, zs), term)
    case Fl.Val.nil{}:
      K.ff(Ctor(Fl.Val.nil{}, k, n, d, zs), term)
    case Fl.Val.lab{+u}:
      not.ctor(Ctor(Fl.Val.lab{u}, k, n, d, zs), Re.Tree.of(Fl.Val.lab{u}), k, n, d, zs, {==}, e)
    case Fl.Val.rfl{}:
      not.ctor(Ctor(Fl.Val.rfl{}, k, n, d, zs), Re.Tree.of(Fl.Val.rfl{}), k, n, d, zs, {==}, e)
    case Fl.Val.opq{}:
      not.ctor(Ctor(Fl.Val.opq{}, k, n, d, zs), Re.Tree.of(Fl.Val.opq{}), k, n, d, zs, {==}, e)
    case Fl.Val.tup{+q, +a, +b}:
      not.ctor(Ctor(Fl.Val.tup{q, a, b}, k, n, d, zs), Re.Tree.of(Fl.Val.tup{q, a, b}), k, n, d, zs, {==}, e)
    case Fl.Val.nat{+u}:
      not.ctor(Ctor(Fl.Val.nat{u}, k, n, d, zs), Re.Tree.of(Fl.Val.nat{u}), k, n, d, zs, {==}, e)
    case Fl.Val.u32{+u}:
      not.ctor(Ctor(Fl.Val.u32{u}, k, n, d, zs), Re.Tree.of(Fl.Val.u32{u}), k, n, d, zs, {==}, e)
    case Fl.Val.word{+u, +w}:
      not.ctor(Ctor(Fl.Val.word{u, w}, k, n, d, zs), Re.Tree.of(Fl.Val.word{u, w}), k, n, d, zs, {==}, e)
    case Fl.Val.odd{+u}:
      not.ctor(Ctor(Fl.Val.odd{u}, k, n, d, zs), Re.Tree.of(Fl.Val.odd{u}), k, n, d, zs, {==}, e)

# An array
# --------

# v is an array of 2^k elements that is good
def Is(+k: Nat, +v: Fl.Val) -> Data:
  Hp.Ex(Lf.Leaf<Fl.Val>, t => K.P2({v == W.Tr.val(t) : Fl.Val}, Ss.T(W.Tr.is(k, t))))

def leaf.of(+v: Fl.Val, +vs: Fl.Val, +u: Fl.Val, +ev: {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}, +eu: {vs == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +data: Ss.T(Fl.Val.is_data.go(vs, True{}))) -> Is(0n, v):
  +g = {(%eu : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}))}
  +d = {(%eu : Ss.T(Fl.Val.is_data.go(_, True{})); data) : Ss.T(Fl.Val.is_data.go(Fl.Val.con{u, Fl.Val.nil{}}, True{}))}
  (Lf.Leaf.one{u}, (Equal.trans(Fl.Val, v, Fl.Val.ctor{Sl.Name.leaf(), vs}, W.Leaf(u), ev, Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.ctor{Sl.Name.leaf(), x}, vs, Fl.Val.con{u, Fl.Val.nil{}}, eu)),
    K.and.i(Fl.Val.is_term(u), Fl.Val.is_data(u), So.first.term(u, Fl.Val.nil{}, g), K.and.l(Fl.Val.is_data(u), True{}, d))))

def node.of(+p: Nat, +v: Fl.Val, +vs: Fl.Val, +a: Fl.Val, +b: Fl.Val, +ev: {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}, +eu: {vs == Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}} : Fl.Val}, x: Is(p, a), y: Is(p, b)) -> Is(1n+p, v):
  match x y:
    case Tuple{+t, Tuple{+et, it}} Tuple{+u, Tuple{+eq, iu}}:
      (Lf.Leaf.two{t, u}, (Equal.trans(Fl.Val, v, Fl.Val.ctor{Sl.Name.node(), vs}, W.Node(W.Tr.val(t), W.Tr.val(u)), ev,
        (%et : {Fl.Val.ctor{Sl.Name.node(), vs} == W.Node(_, W.Tr.val(u)) : Fl.Val}; %eq : {Fl.Val.ctor{Sl.Name.node(), vs} == W.Node(a, _) : Fl.Val}; Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.ctor{Sl.Name.node(), x}, vs, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, eu))),
        K.and.i(W.Tr.is(p, t), W.Tr.is(p, u), it, iu)))

# the fields of a constructor that is good
def fields.good(+v: Fl.Val, +k: List<&2, Word(8n)>, +vs: Fl.Val, e: {v == Fl.Val.ctor{k, vs} : Fl.Val}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), (%e : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good))

def fields.data(+v: Fl.Val, +k: List<&2, Word(8n)>, +vs: Fl.Val, e: {v == Fl.Val.ctor{k, vs} : Fl.Val}, data: {Fl.Val.is_data(v) == True{} : Bool}) -> Ss.T(Fl.Val.is_data.go(vs, True{})):
  %e : {Fl.Val.is_data(_) == True{} : Bool}
  data

def is.leaf.of(+v: Fl.Val, +vs: Fl.Val, +ev: {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}, +g: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +d: Ss.T(Fl.Val.is_data.go(vs, True{})), f: Hp.Ex(Fl.Val, u => {vs == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val})) -> Is(0n, v):
  match f:
    case Tuple{+u, eu}:
      leaf.of(v, vs, u, ev, eu, g, d)

def is.leaf(+v: Fl.Val, +w: Gc.Tree, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), c: Ctor(v, Sl.Name.leaf(), 0n, True{}, Gc.Tree.con{w, Gc.Tree.nil{}})) -> Is(0n, v):
  match c:
    case Tuple{+vs, Tuple{+ev, Tuple{len, Tuple{data, _}}}}:
      +g = fields.good(v, Sl.Name.leaf(), vs, ev, good)
      is.leaf.of(v, vs, ev, g, fields.data(v, Sl.Name.leaf(), vs, ev, data), So.one.field(vs, g, len))

def is.node.at(+p: Nat, +v: Fl.Val, +vs: Fl.Val, +z1: Gc.Tree, +z2: Gc.Tree, +ev: {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +a: Fl.Val, +b: Fl.Val, +eu: {vs == Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}} : Fl.Val}, +et: {Re.Val.tree(vs, True{}) == Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}} : Gc.Tree},
  one: @+u: Fl.Val -> Ss.T(Fl.Val.is_term(u)) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {Re.Tree.of(u) == z1 : Gc.Tree} -> Is(p, u), two: @+u: Fl.Val -> Ss.T(Fl.Val.is_term(u)) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {Re.Tree.of(u) == z2 : Gc.Tree} -> Is(p, u)) -> Is(1n+p, v):
  +g = {(%eu : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, Re.Place.fields{}))}
  +g2 = So.rest.good(a, Fl.Val.con{b, Fl.Val.nil{}}, g)
  +t1 = {Gc.Tree.con{Re.Tree.of(a), Gc.Tree.con{Re.Tree.of(b), Gc.Tree.nil{}}} : Gc.Tree}
  +t2 = {Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}} : Gc.Tree}
  +e = {(%eu : {Re.Val.tree(_, True{}) == t2 : Gc.Tree}; et) : {t1 == t2 : Gc.Tree}}
  node.of(p, v, vs, a, b, ev, eu, one(a, So.first.term(a, Fl.Val.con{b, Fl.Val.nil{}}, g), So.first.good(a, Fl.Val.con{b, Fl.Val.nil{}}, g), Equal.cong(Gc.Tree, Gc.Tree, x => Tree.head(x), t1, t2, e)),
    two(b, So.first.term(b, Fl.Val.nil{}, g2), So.first.good(b, Fl.Val.nil{}, g2), Equal.cong(Gc.Tree, Gc.Tree, x => Tree.head(Tree.tail(x)), t1, t2, e)))

def is.node.of(+p: Nat, +v: Fl.Val, +vs: Fl.Val, +z1: Gc.Tree, +z2: Gc.Tree, +ev: {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), f: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {vs == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val})), et: {Re.Val.tree(vs, True{}) == Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}} : Gc.Tree},
  one: @+u: Fl.Val -> Ss.T(Fl.Val.is_term(u)) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {Re.Tree.of(u) == z1 : Gc.Tree} -> Is(p, u), two: @+u: Fl.Val -> Ss.T(Fl.Val.is_term(u)) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {Re.Tree.of(u) == z2 : Gc.Tree} -> Is(p, u)) -> Is(1n+p, v):
  match f:
    case Tuple{+a, Tuple{+b, eu}}:
      is.node.at(p, v, vs, z1, z2, ev, good, a, b, eu, et, one, two)

def is.node(+p: Nat, +v: Fl.Val, +z1: Gc.Tree, +z2: Gc.Tree, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), c: Ctor(v, Sl.Name.node(), 1n, True{}, Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}}),
  one: @+u: Fl.Val -> Ss.T(Fl.Val.is_term(u)) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {Re.Tree.of(u) == z1 : Gc.Tree} -> Is(p, u), two: @+u: Fl.Val -> Ss.T(Fl.Val.is_term(u)) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {Re.Tree.of(u) == z2 : Gc.Tree} -> Is(p, u)) -> Is(1n+p, v):
  match c:
    case Tuple{+vs, Tuple{+ev, Tuple{len, Tuple{_, et}}}}:
      +g = fields.good(v, Sl.Name.node(), vs, ev, good)
      is.node.of(p, v, vs, z1, z2, ev, g, So.two.fields(vs, g, len), et, one, two)

# a value with the tree of 2^k elements is an array of them
def is.array(k: Nat, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +e: {Re.Tree.of(v) == A.Els.tree(sh, k, s, es) : Gc.Tree}) -> Is(k, v):
  match k:
    case 0n:
      is.leaf(v, A.Row.tree(sh, A.Row.or(A.Els.get(es, s))), good, ctor(v, Sl.Name.leaf(), 0n, True{}, Gc.Tree.con{A.Row.tree(sh, A.Row.or(A.Els.get(es, s))), Gc.Tree.nil{}}, term, e))
    case 1n+(+p):
      +z1 = {A.Els.tree(sh, p, s, es) : Gc.Tree}
      +z2 = {A.Els.tree(sh, p, Nat.add(Nt.Flat.size(p), s), es) : Gc.Tree}
      is.node(p, v, z1, z2, good, ctor(v, Sl.Name.node(), 1n, True{}, Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}}, term, e), +u => t => g => f => is.array(p, sh, s, es, u, t, g, f), +u => t => g => f => is.array(p, sh, Nat.add(Nt.Flat.size(p), s), es, u, t, g, f))

# The trees
# ---------

def val.data(k: Nat, t: Lf.Leaf<Fl.Val>, +is1: Ss.T(W.Tr.is(k, t))) -> {Fl.Val.is_data(W.Tr.val(t)) == True{} : Bool}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      K.and.i(Fl.Val.is_data(e), True{}, K.and.r(Fl.Val.is_term(e), Fl.Val.is_data(e), is1), {==})
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      K.and.i(Fl.Val.is_data(W.Tr.val(x)), Fl.Val.is_data(W.Tr.val(y)) && True{}, val.data(p, x, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), is1)), K.and.i(Fl.Val.is_data(W.Tr.val(y)), True{}, val.data(p, y, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), is1)), {==}))
    case 0n Lf.Leaf.two{_, _}:
      K.ff({Fl.Val.is_data(W.Tr.val(t)) == True{} : Bool}, is1)
    case 1n+_ Lf.Leaf.one{+e}:
      K.ff({Fl.Val.is_data(W.Leaf(e)) == True{} : Bool}, is1)

def leaf.tree(+e: Fl.Val, +w: Gc.Tree, data: {Fl.Val.is_data(e) == True{} : Bool}, tree: {Re.Tree.of(e) == w : Gc.Tree}) -> {Re.Tree.of(W.Leaf(e)) == A.Leaf.tree(w) : Gc.Tree}:
  %tree : {Re.Tree.of(W.Leaf(e)) == Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, Gc.Tree.con{_, Gc.Tree.nil{}}} : Gc.Tree}
  %K.and.i(Fl.Val.is_data(e), True{}, data, {==}) : {Re.Tree.of(W.Leaf(e)) == Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, _, Gc.Tree.con{Re.Tree.of(e), Gc.Tree.nil{}}} : Gc.Tree}
  {==}

def node.tree(+x: Fl.Val, +y: Fl.Val, dx: {Fl.Val.is_data(x) == True{} : Bool}, dy: {Fl.Val.is_data(y) == True{} : Bool}) -> {Re.Tree.of(W.Node(x, y)) == A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)) : Gc.Tree}:
  %K.and.i(Fl.Val.is_data(x), Fl.Val.is_data(y) && True{}, dx, K.and.i(Fl.Val.is_data(y), True{}, dy, {==})) : {Re.Tree.of(W.Node(x, y)) == Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, _, Gc.Tree.con{Re.Tree.of(x), Gc.Tree.con{Re.Tree.of(y), Gc.Tree.nil{}}}} : Gc.Tree}
  {==}

# Parts
# -----

def node.good(+x: Fl.Val, +y: Fl.Val, +tx: Ss.T(Fl.Val.is_term(x)), +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{})), +ty: Ss.T(Fl.Val.is_term(y)), +gy: Ss.T(Re.Val.is_good(y, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(W.Node(x, y), Re.Place.value{})):
  Ct.ctor.good(Sl.Name.node(), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.nil{}}}, {==}, Ct.two.good(x, y, tx, gx, ty, gy))

def leaf.good(+x: Fl.Val, +tx: Ss.T(Fl.Val.is_term(x)), +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(W.Leaf(x), Re.Place.value{})):
  Ct.ctor.good(Sl.Name.leaf(), Fl.Val.con{x, Fl.Val.nil{}}, {==}, Ct.one.good(x, tx, gx))

def good.leaf(+x: Fl.Val, g: Ss.T(Re.Val.is_good(W.Leaf(x), Re.Place.value{}))) -> Ss.T(Re.Val.is_good(x, Re.Place.value{})):
  So.first.good(x, Fl.Val.nil{}, fields.good(W.Leaf(x), Sl.Name.leaf(), Fl.Val.con{x, Fl.Val.nil{}}, {==}, g))

def good.low(+x: Fl.Val, +y: Fl.Val, g: Ss.T(Re.Val.is_good(W.Node(x, y), Re.Place.value{}))) -> Ss.T(Re.Val.is_good(x, Re.Place.value{})):
  So.first.good(x, Fl.Val.con{y, Fl.Val.nil{}}, fields.good(W.Node(x, y), Sl.Name.node(), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.nil{}}}, {==}, g))

def good.high(+x: Fl.Val, +y: Fl.Val, g: Ss.T(Re.Val.is_good(W.Node(x, y), Re.Place.value{}))) -> Ss.T(Re.Val.is_good(y, Re.Place.value{})):
  So.first.good(y, Fl.Val.nil{}, So.rest.good(x, Fl.Val.con{y, Fl.Val.nil{}}, fields.good(W.Node(x, y), Sl.Name.node(), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.nil{}}}, {==}, g)))

def T3(+v: Fl.Val, +z: Gc.Tree) -> Data:
  K.P2(Ss.T(Re.Val.is_good(v, Re.Place.value{})), {Re.Tree.of(v) == z : Gc.Tree})

def low.tree(+x: Fl.Val, +y: Fl.Val, +z1: Gc.Tree, +z2: Gc.Tree, dx: {Fl.Val.is_data(x) == True{} : Bool}, dy: {Fl.Val.is_data(y) == True{} : Bool}, e: {Re.Tree.of(W.Node(x, y)) == A.Node.tree(z1, z2) : Gc.Tree}) -> {Re.Tree.of(x) == z1 : Gc.Tree}:
  Equal.cong(Gc.Tree, Gc.Tree, x => Tree.head(Tree.parts(x)), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), A.Node.tree(z1, z2), Equal.trans(Gc.Tree, A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), Re.Tree.of(W.Node(x, y)), A.Node.tree(z1, z2), Equal.sym(Gc.Tree, Re.Tree.of(W.Node(x, y)), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), node.tree(x, y, dx, dy)), e))

def high.tree(+x: Fl.Val, +y: Fl.Val, +z1: Gc.Tree, +z2: Gc.Tree, dx: {Fl.Val.is_data(x) == True{} : Bool}, dy: {Fl.Val.is_data(y) == True{} : Bool}, e: {Re.Tree.of(W.Node(x, y)) == A.Node.tree(z1, z2) : Gc.Tree}) -> {Re.Tree.of(y) == z2 : Gc.Tree}:
  Equal.cong(Gc.Tree, Gc.Tree, x => Tree.head(Tree.tail(Tree.parts(x))), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), A.Node.tree(z1, z2), Equal.trans(Gc.Tree, A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), Re.Tree.of(W.Node(x, y)), A.Node.tree(z1, z2), Equal.sym(Gc.Tree, Re.Tree.of(W.Node(x, y)), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), node.tree(x, y, dx, dy)), e))

# The element i
# -------------

def At(+v: Fl.Val, +w: Gc.Tree) -> Data:
  K.P2(Ss.T(Fl.Val.is_term(v)), K.P2(Ss.T(Re.Val.is_good(v, Re.Place.value{})), {Re.Tree.of(v) == w : Gc.Tree}))

def back.add(+i: Nat, +n: Nat, +s: Nat, le: Ss.T(Nat.is_le(n, i))) -> {Nat.add(Nat.sub(i, n), Nat.add(n, s)) == Nat.add(i, s) : Nat}:
  +j = Nat.sub(i, n)
  %K.le.sub(n, i, le) : {Nat.add(j, Nat.add(n, s)) == Nat.add(_, s) : Nat}
  L.ring([j, n, s], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==}, {==})

def at.half(b: Bool, +i: Nat, +n: Nat, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +x: Fl.Val, +y: Fl.Val, +eb: {Nat.is_lt(i, n) == b : Bool}, +lt: Wf.Lt(i, Nat.double(n)), low: Wf.Lt(i, n) -> At(x, A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))), high: Wf.Lt(Nat.sub(i, n), n) -> At(y, A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(Nat.sub(i, n), Nat.add(n, s))))))) -> At(W.At.if(b, x, y), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))):
  match b:
    case True{}:
      low(K.lt.le(i, n, eb))
    case False{}:
      %back.add(i, n, s, K.lt.not(i, n, eb)) : At(y, A.Row.tree(sh, A.Row.or(A.Els.get(es, _))))
      high(Wf.rest.lt(i, n, K.lt.not(i, n, eb), lt))

def at.leaf(+e: Fl.Val, +i: Nat, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +ist: Ss.T(W.Tr.is(0n, Lf.Leaf.one{e})), +good: Ss.T(Re.Val.is_good(W.Leaf(e), Re.Place.value{})), z: {i == 0n : Nat}, et: {Re.Tree.of(W.Leaf(e)) == A.Els.tree(sh, 0n, s, es) : Gc.Tree}) -> At(e, A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))):
  %Equal.sym(Nat, i, 0n, z) : At(e, A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(_, s)))))
  (K.and.l(Fl.Val.is_term(e), Fl.Val.is_data(e), ist), (good.leaf(e, good), Equal.cong(Gc.Tree, Gc.Tree, x => Tree.head(Tree.parts(x)), Re.Tree.of(W.Leaf(e)), A.Els.tree(sh, 0n, s, es), et)))

def at.tree(k: Nat, t: Lf.Leaf<Fl.Val>, +i: Nat, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +ist: Ss.T(W.Tr.is(k, t)), +good: Ss.T(Re.Val.is_good(W.Tr.val(t), Re.Place.value{})), +lt: Wf.Lt(i, W.Size(k)), +e: {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}) -> At(W.Tr.at(k, t, i), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))):
  match k t:
    case 0n Lf.Leaf.one{+v}:
      at.leaf(v, i, sh, s, es, ist, good, K.le.zero(i, lt), e)
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      +ix = K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      +iy = K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      +dx = val.data(p, x, ix)
      +dy = val.data(p, y, iy)
      +z1 = {A.Els.tree(sh, p, s, es) : Gc.Tree}
      +z2 = {A.Els.tree(sh, p, Nat.add(Nt.Flat.size(p), s), es) : Gc.Tree}
      at.half(Nat.is_lt(i, Nt.Flat.size(p)), i, Nt.Flat.size(p), sh, s, es, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, Nt.Flat.size(p))), {==}, lt,
        +l => at.tree(p, x, i, sh, s, es, ix, good.low(W.Tr.val(x), W.Tr.val(y), good), l, low.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, dx, dy, e)),
        +l => at.tree(p, y, Nat.sub(i, Nt.Flat.size(p)), sh, Nat.add(Nt.Flat.size(p), s), es, iy, good.high(W.Tr.val(x), W.Tr.val(y), good), l, high.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, dx, dy, e)))
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(At(W.Tr.at(0n, Lf.Leaf.two{x, y}, i), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))), ist)
    case 1n+(+p) Lf.Leaf.one{+v}:
      K.ff(At(W.Tr.at(1n+p, Lf.Leaf.one{v}, i), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))), ist)

# An array with v in place of the element i
# -----------------------------------------

# t is an array of 2^k elements, is good, and has the tree z
def Has(+k: Nat, +t: Lf.Leaf<Fl.Val>, +z: Gc.Tree) -> Data:
  K.P2(Ss.T(W.Tr.is(k, t)), K.P2(Ss.T(Re.Val.is_good(W.Tr.val(t), Re.Place.value{})), {Re.Tree.of(W.Tr.val(t)) == z : Gc.Tree}))

def leaf.has(+v: Fl.Val, +w: Gc.Tree, +term: Ss.T(Fl.Val.is_term(v)), +data: {Fl.Val.is_data(v) == True{} : Bool}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +tree: {Re.Tree.of(v) == w : Gc.Tree}) -> Has(0n, Lf.Leaf.one{v}, A.Leaf.tree(w)):
  (K.and.i(Fl.Val.is_term(v), Fl.Val.is_data(v), term, data), (leaf.good(v, term, good), leaf.tree(v, w, data, tree)))

def node.has(+p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +z1: Gc.Tree, +z2: Gc.Tree, a: Has(p, x, z1), b: Has(p, y, z2)) -> Has(1n+p, Lf.Leaf.two{x, y}, A.Node.tree(z1, z2)):
  match a b:
    case Tuple{+ix, Tuple{gx, ex}} Tuple{+iy, Tuple{gy, ey}}:
      (K.and.i(W.Tr.is(p, x), W.Tr.is(p, y), ix, iy), (node.good(W.Tr.val(x), W.Tr.val(y), W.val.term(x), gx, W.val.term(y), gy),
        Equal.trans(Gc.Tree, Re.Tree.of(W.Node(W.Tr.val(x), W.Tr.val(y))), A.Node.tree(Re.Tree.of(W.Tr.val(x)), Re.Tree.of(W.Tr.val(y))), A.Node.tree(z1, z2), node.tree(W.Tr.val(x), W.Tr.val(y), val.data(p, x, ix), val.data(p, y, iy)),
          At.node.eq(Re.Tree.of(W.Tr.val(x)), Re.Tree.of(W.Tr.val(y)), z1, z2, ex, ey))))

def has.low(+p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +z1: Gc.Tree, +z2: Gc.Tree, h: Has(1n+p, Lf.Leaf.two{x, y}, A.Node.tree(z1, z2))) -> Has(p, x, z1):
  match h:
    case Tuple{+ist, Tuple{good, e}}:
      (K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist), (good.low(W.Tr.val(x), W.Tr.val(y), good), low.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, val.data(p, x, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)), val.data(p, y, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)), e)))

def has.high(+p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +z1: Gc.Tree, +z2: Gc.Tree, h: Has(1n+p, Lf.Leaf.two{x, y}, A.Node.tree(z1, z2))) -> Has(p, y, z2):
  match h:
    case Tuple{+ist, Tuple{good, e}}:
      (K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist), (good.high(W.Tr.val(x), W.Tr.val(y), good), high.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, val.data(p, x, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)), val.data(p, y, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)), e)))

def put.half(b: Bool, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +z1: Gc.Tree, +z2: Gc.Tree, low: Has(1n+p, x, z1), high: Has(1n+p, y, z2)) -> Has(1n+p, W.Put.if(b, x, y), At.Tree.put.if(b, z1, z2)):
  match b:
    case True{}:
      low
    case False{}:
      high

def put.has(k: Nat, t: Lf.Leaf<Fl.Val>, +i: Nat, +v: Fl.Val, +w: Gc.Tree, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +h: Has(k, t, A.Els.tree(sh, k, s, es)), +leaf: Has(0n, Lf.Leaf.one{v}, A.Leaf.tree(w))) -> Has(k, W.Tr.put(k, t, i, v), At.Tree.put(k, i, w, A.Els.tree(sh, k, s, es))):
  match k t:
    case 0n Lf.Leaf.one{_}:
      leaf
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      +n = Nt.Flat.size(p)
      +z1 = {A.Els.tree(sh, p, s, es) : Gc.Tree}
      +z2 = {A.Els.tree(sh, p, Nat.add(n, s), es) : Gc.Tree}
      +hx = has.low(p, x, y, z1, z2, h)
      +hy = has.high(p, x, y, z1, z2, h)
      put.half(Nat.is_lt(i, n), p, Lf.Leaf.two{W.Tr.put(p, x, i, v), y}, Lf.Leaf.two{x, W.Tr.put(p, y, Nat.sub(i, n), v)}, A.Node.tree(At.Tree.put(p, i, w, z1), z2), A.Node.tree(z1, At.Tree.put(p, Nat.sub(i, n), w, z2)),
        node.has(p, W.Tr.put(p, x, i, v), y, At.Tree.put(p, i, w, z1), z2, put.has(p, x, i, v, w, sh, s, es, hx, leaf), hy), node.has(p, x, W.Tr.put(p, y, Nat.sub(i, n), v), z1, At.Tree.put(p, Nat.sub(i, n), w, z2), hx, put.has(p, y, Nat.sub(i, n), v, w, sh, Nat.add(n, s), es, hy, leaf)))
    case 0n Lf.Leaf.two{_, _}:
      leaf
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Has(1n+p, W.Tr.put(1n+p, Lf.Leaf.one{e}, i, v), At.Tree.put(1n+p, i, w, A.Els.tree(sh, 1n+p, s, es))), K.p2.fst(Ss.T(W.Tr.is(1n+p, Lf.Leaf.one{e})), K.P2(Ss.T(Re.Val.is_good(W.Tr.val(Lf.Leaf.one{e}), Re.Place.value{})), {Re.Tree.of(W.Tr.val(Lf.Leaf.one{e})) == A.Els.tree(sh, 1n+p, s, es) : Gc.Tree}), h))

# an array of 2^k times v
def all.has(k: Nat, +v: Fl.Val, +w: Gc.Tree, +leaf: Has(0n, Lf.Leaf.one{v}, A.Leaf.tree(w))) -> Has(k, W.Tr.all(k, v), At.Tree.all(k, w)):
  match k:
    case 0n:
      leaf
    case 1n+(+p):
      node.has(p, W.Tr.all(p, v), W.Tr.all(p, v), At.Tree.all(p, w), At.Tree.all(p, w), all.has(p, v, w, leaf), all.has(p, v, w, leaf))

# selection: the tree of an array
# ===============================
#
# The value that has the tree of 2^k elements is an array, and what the functions of arrays give
# has the trees that those of the runtime make.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_tree.bend as At
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_open.bend as So
import ./sim_ctor.bend as Ct
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ../../../Shared/proofs/split.bend as By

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

# the value whose tree is the cell of a constructor
def ctor(v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +d: Bool, +zs: Gc.Tree, term: Ss.T(Fl.Val.is_term(v)), +e: {Re.Tree.of(v) == Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs} : Gc.Tree}) -> Ctor(v, k, n, d, zs):
  match v:
    case Fl.Val.ctor{+j, +vs}:
      By.nat.of(Fl.Val.length(vs), m => @+e2: {Re.Ctor.tree(m, j, Fl.Val.is_data(Fl.Val.ctor{j, vs}), Re.Val.tree(vs, True{})) == Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs} : Gc.Tree} -> Ctor(Fl.Val.ctor{j, vs}, k, n, d, zs), +el => +e2 => not.ctor(Ctor(Fl.Val.ctor{j, vs}, k, n, d, zs), Gc.Tree.leaf{Nt.Wd.ctor{j}}, k, n, d, zs, {==}, e2), +p => +el => +e2 => (+one = {Gc.Tree.cell{Nt.Cell.ctor{j, 1n+p}, Fl.Val.is_data(Fl.Val.ctor{j, vs}), Re.Val.tree(vs, True{})} : Gc.Tree}; +two = {Gc.Tree.cell{Nt.Cell.ctor{k, 1n+n}, d, zs} : Gc.Tree}; (vs, (Equal.cong(Gc.Tree, Fl.Val, x => Fl.Val.ctor{Tree.name(x), vs}, one, two, e2), (Equal.trans(Nat, Fl.Val.length(vs), 1n+p, 1n+n, el, Equal.cong(Gc.Tree, Nat, x => Tree.size(x), one, two, e2)), (Equal.cong(Gc.Tree, Bool, x => Tree.data(x), one, two, e2), Equal.cong(Gc.Tree, Gc.Tree, x => Tree.parts(x), one, two, e2)))))))(e)
    case Fl.Val.fun{+f, +vs}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, held.sort(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==}), e)
    case Fl.Val.exp{+f, +vs}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, held.sort(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==}), e)
    case Fl.Val.con{_, _}:
      K.ff(Ctor(v, k, n, d, zs), term)
    case Fl.Val.nil{}:
      K.ff(Ctor(v, k, n, d, zs), term)
    case Fl.Val.lab{+u}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)
    case Fl.Val.rfl{}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)
    case Fl.Val.opq{}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)
    case Fl.Val.tup{+q, +a, +b}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)
    case Fl.Val.nat{+u}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)
    case Fl.Val.u32{+u}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)
    case Fl.Val.word{+u, +w}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)
    case Fl.Val.odd{+u}:
      not.ctor(Ctor(v, k, n, d, zs), Re.Tree.of(v), k, n, d, zs, {==}, e)

# An array
# --------

# v is an array of 2^k elements that is good
def Is(+k: Nat, +v: Fl.Val) -> Data:
  Hp.Ex(W.Tr, t => K.P2({v == W.Tr.val(t) : Fl.Val}, Ss.T(W.Tr.is(k, t))))

# the fields of a constructor that is good
def fields.good(+v: Fl.Val, +k: List<&2, Word(8n)>, +vs: Fl.Val, e: {v == Fl.Val.ctor{k, vs} : Fl.Val}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), (%e : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good))

# a value with the tree of 2^k elements is an array of them
def is.array(k: Nat, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +e: {Re.Tree.of(v) == A.Els.tree(sh, k, s, es) : Gc.Tree}) -> Is(k, v):
  match k:
    case 0n:
      {\{Tuple: +vs => \{Tuple: +ev => \{Tuple: len => \{Tuple: data => _ => (+g3 = fields.good(v, Sl.Name.leaf(), vs, ev, good); {\{Tuple: +u3 => +eu => (+g2 = {(%eu : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); g3) : Ss.T(Re.Val.is_good(Fl.Val.con{u3, Fl.Val.nil{}}, Re.Place.fields{}))}; +d2 = {(%eu : Ss.T(Fl.Val.is_data.go(_, True{})); (%ev : {Fl.Val.is_data(_) == True{} : Bool}; data)) : Ss.T(Fl.Val.is_data.go(Fl.Val.con{u3, Fl.Val.nil{}}, True{}))}; (W.Tr.leaf{u3}, (Equal.trans(Fl.Val, v, Fl.Val.ctor{Sl.Name.leaf(), vs}, W.Leaf(u3), ev, Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.ctor{Sl.Name.leaf(), x}, vs, Fl.Val.con{u3, Fl.Val.nil{}}, eu)), K.and.i(Fl.Val.is_term(u3), Fl.Val.is_data(u3), So.first.term(u3, Fl.Val.nil{}, g2), K.and.l(Fl.Val.is_data(u3), True{}, d2))))); \{}} : @f2: Hp.Ex(Fl.Val, u2 => {vs == Fl.Val.con{u2, Fl.Val.nil{}} : Fl.Val}) -> Is(0n, v)}(So.one.field(vs, g3, len))); \{}}; \{}}; \{}}; \{}} : @c2: Ctor(v, Sl.Name.leaf(), 0n, True{}, Gc.Tree.con{A.Row.tree(sh, A.Row.or(A.Els.get(es, s))), Gc.Tree.nil{}}) -> Is(0n, v)}(ctor(v, Sl.Name.leaf(), 0n, True{}, Gc.Tree.con{A.Row.tree(sh, A.Row.or(A.Els.get(es, s))), Gc.Tree.nil{}}, term, e))
    case 1n+(+p):
      +z1 = {A.Els.tree(sh, p, s, es) : Gc.Tree}
      +z2 = {A.Els.tree(sh, p, Nat.add(Nt.Flat.size(p), s), es) : Gc.Tree}
      {\{Tuple: +vs2 => \{Tuple: +ev2 => \{Tuple: len2 => \{Tuple: _ => et => (+g4 = fields.good(v, Sl.Name.node(), vs2, ev2, good); {\{Tuple: +a => \{Tuple: +b => +eu2 => (+g32 = {(%eu2 : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); g4) : Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, Re.Place.fields{}))}; +g22 = So.rest.good(a, Fl.Val.con{b, Fl.Val.nil{}}, g32); +t1 = {Gc.Tree.con{Re.Tree.of(a), Gc.Tree.con{Re.Tree.of(b), Gc.Tree.nil{}}} : Gc.Tree}; +t2 = {Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}} : Gc.Tree}; +e2 = {(%eu2 : {Re.Val.tree(_, True{}) == t2 : Gc.Tree}; et) : {t1 == t2 : Gc.Tree}}; {\{Tuple: +t3 => \{Tuple: +et2 => it => \{Tuple: +u22 => \{Tuple: +eq => iu => (W.Tr.node{t3, u22}, (Equal.trans(Fl.Val, v, Fl.Val.ctor{Sl.Name.node(), vs2}, W.Node(W.Tr.val(t3), W.Tr.val(u22)), ev2, (%et2 : {Fl.Val.ctor{Sl.Name.node(), vs2} == W.Node(_, W.Tr.val(u22)) : Fl.Val}; %eq : {Fl.Val.ctor{Sl.Name.node(), vs2} == W.Node(a, _) : Fl.Val}; Equal.cong(Fl.Val, Fl.Val, x2 => Fl.Val.ctor{Sl.Name.node(), x2}, vs2, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, eu2))), K.and.i(W.Tr.is(p, t3), W.Tr.is(p, u22), it, iu))); \{}}; \{}}; \{}}; \{}} : @x3: Is(p, a) -> @y2: Is(p, b) -> Is(1n+p, v)}(is.array(p, sh, s, es, a, So.first.term(a, Fl.Val.con{b, Fl.Val.nil{}}, g32), So.first.good(a, Fl.Val.con{b, Fl.Val.nil{}}, g32), Equal.cong(Gc.Tree, Gc.Tree, x4 => Tree.head(x4), t1, t2, e2)), is.array(p, sh, Nat.add(Nt.Flat.size(p), s), es, b, So.first.term(b, Fl.Val.nil{}, g22), So.first.good(b, Fl.Val.nil{}, g22), Equal.cong(Gc.Tree, Gc.Tree, x4 => Tree.head(Tree.tail(x4)), t1, t2, e2)))); \{}}; \{}} : @f22: Hp.Ex(Fl.Val, u32 => Hp.Ex(Fl.Val, v2 => {vs2 == Fl.Val.con{u32, Fl.Val.con{v2, Fl.Val.nil{}}} : Fl.Val})) -> Is(1n+p, v)}(So.two.fields(vs2, g4, len2))); \{}}; \{}}; \{}}; \{}} : @c3: Ctor(v, Sl.Name.node(), 1n, True{}, Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}}) -> Is(1n+p, v)}(ctor(v, Sl.Name.node(), 1n, True{}, Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}}, term, e))

# The trees
# ---------

def val.data(k: Nat, t: W.Tr, +is1: Ss.T(W.Tr.is(k, t))) -> {Fl.Val.is_data(W.Tr.val(t)) == True{} : Bool}:
  match k t:
    case 0n W.Tr.leaf{+e}:
      K.and.i(Fl.Val.is_data(e), True{}, K.and.r(Fl.Val.is_term(e), Fl.Val.is_data(e), is1), {==})
    case 1n+(+p) W.Tr.node{+x, +y}:
      K.and.i(Fl.Val.is_data(W.Tr.val(x)), Fl.Val.is_data(W.Tr.val(y)) && True{}, val.data(p, x, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), is1)), K.and.i(Fl.Val.is_data(W.Tr.val(y)), True{}, val.data(p, y, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), is1)), {==}))
    case 0n W.Tr.node{_, _}:
      K.ff({Fl.Val.is_data(W.Tr.val(t)) == True{} : Bool}, is1)
    case 1n+_ W.Tr.leaf{+e}:
      K.ff({Fl.Val.is_data(W.Leaf(e)) == True{} : Bool}, is1)

def node.tree(+x: Fl.Val, +y: Fl.Val, dx: {Fl.Val.is_data(x) == True{} : Bool}, dy: {Fl.Val.is_data(y) == True{} : Bool}) -> {Re.Tree.of(W.Node(x, y)) == A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)) : Gc.Tree}:
  %K.and.i(Fl.Val.is_data(x), Fl.Val.is_data(y) && True{}, dx, K.and.i(Fl.Val.is_data(y), True{}, dy, {==})) : {Re.Tree.of(W.Node(x, y)) == Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, _, Gc.Tree.con{Re.Tree.of(x), Gc.Tree.con{Re.Tree.of(y), Gc.Tree.nil{}}}} : Gc.Tree}
  {==}

def good.low(+x: Fl.Val, +y: Fl.Val, g: Ss.T(Re.Val.is_good(W.Node(x, y), Re.Place.value{}))) -> Ss.T(Re.Val.is_good(x, Re.Place.value{})):
  So.first.good(x, Fl.Val.con{y, Fl.Val.nil{}}, fields.good(W.Node(x, y), Sl.Name.node(), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.nil{}}}, {==}, g))

def good.high(+x: Fl.Val, +y: Fl.Val, g: Ss.T(Re.Val.is_good(W.Node(x, y), Re.Place.value{}))) -> Ss.T(Re.Val.is_good(y, Re.Place.value{})):
  So.first.good(y, Fl.Val.nil{}, So.rest.good(x, Fl.Val.con{y, Fl.Val.nil{}}, fields.good(W.Node(x, y), Sl.Name.node(), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.nil{}}}, {==}, g)))

def low.tree(+x: Fl.Val, +y: Fl.Val, +z1: Gc.Tree, +z2: Gc.Tree, dx: {Fl.Val.is_data(x) == True{} : Bool}, dy: {Fl.Val.is_data(y) == True{} : Bool}, e: {Re.Tree.of(W.Node(x, y)) == A.Node.tree(z1, z2) : Gc.Tree}) -> {Re.Tree.of(x) == z1 : Gc.Tree}:
  Equal.cong(Gc.Tree, Gc.Tree, x => Tree.head(Tree.parts(x)), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), A.Node.tree(z1, z2), Equal.trans(Gc.Tree, A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), Re.Tree.of(W.Node(x, y)), A.Node.tree(z1, z2), Equal.sym(Gc.Tree, Re.Tree.of(W.Node(x, y)), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), node.tree(x, y, dx, dy)), e))

def high.tree(+x: Fl.Val, +y: Fl.Val, +z1: Gc.Tree, +z2: Gc.Tree, dx: {Fl.Val.is_data(x) == True{} : Bool}, dy: {Fl.Val.is_data(y) == True{} : Bool}, e: {Re.Tree.of(W.Node(x, y)) == A.Node.tree(z1, z2) : Gc.Tree}) -> {Re.Tree.of(y) == z2 : Gc.Tree}:
  Equal.cong(Gc.Tree, Gc.Tree, x => Tree.head(Tree.tail(Tree.parts(x))), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), A.Node.tree(z1, z2), Equal.trans(Gc.Tree, A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), Re.Tree.of(W.Node(x, y)), A.Node.tree(z1, z2), Equal.sym(Gc.Tree, Re.Tree.of(W.Node(x, y)), A.Node.tree(Re.Tree.of(x), Re.Tree.of(y)), node.tree(x, y, dx, dy)), e))

# The element i
# -------------

def At(+v: Fl.Val, +w: Gc.Tree) -> Data:
  K.P2(Ss.T(Fl.Val.is_term(v)), K.P2(Ss.T(Re.Val.is_good(v, Re.Place.value{})), {Re.Tree.of(v) == w : Gc.Tree}))

def at.tree(k: Nat, t: W.Tr, +i: Nat, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +ist: Ss.T(W.Tr.is(k, t)), +good: Ss.T(Re.Val.is_good(W.Tr.val(t), Re.Place.value{})), +lt: Wf.Lt(i, W.Size(k)), +e: {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}) -> At(W.Tr.at(k, t, i), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))):
  match k t:
    case 0n W.Tr.leaf{+v}:
      %Equal.sym(Nat, i, 0n, K.le.zero(i, lt)) : At(v, A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(_, s)))))
      (K.and.l(Fl.Val.is_term(v), Fl.Val.is_data(v), ist), (So.first.good(v, Fl.Val.nil{}, fields.good(W.Leaf(v), Sl.Name.leaf(), Fl.Val.con{v, Fl.Val.nil{}}, {==}, good)), Equal.cong(Gc.Tree, Gc.Tree, x2 => Tree.head(Tree.parts(x2)), Re.Tree.of(W.Leaf(v)), A.Els.tree(sh, 0n, s, es), e)))
    case 1n+(+p) W.Tr.node{+x, +y}:
      +ix = K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      +iy = K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      +dx = val.data(p, x, ix)
      +dy = val.data(p, y, iy)
      +z1 = {A.Els.tree(sh, p, s, es) : Gc.Tree}
      +z2 = {A.Els.tree(sh, p, Nat.add(Nt.Flat.size(p), s), es) : Gc.Tree}
      By.bool.of(Nat.is_lt(i, Nt.Flat.size(p)), b => At(W.At.if(b, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, Nt.Flat.size(p)))), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))), +eb => at.tree(p, x, i, sh, s, es, ix, good.low(W.Tr.val(x), W.Tr.val(y), good), K.lt.le(i, Nt.Flat.size(p), eb), low.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, dx, dy, e)), +eb => (%{(+j = Nat.sub(i, Nt.Flat.size(p)); %K.le.sub(Nt.Flat.size(p), i, K.lt.not(i, Nt.Flat.size(p), eb)) : {Nat.add(j, Nat.add(Nt.Flat.size(p), s)) == Nat.add(_, s) : Nat}; L.eq([j, Nt.Flat.size(p), s], [], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==})) : {Nat.add(Nat.sub(i, Nt.Flat.size(p)), Nat.add(Nt.Flat.size(p), s)) == Nat.add(i, s) : Nat}} : At(W.Tr.at(p, y, Nat.sub(i, Nt.Flat.size(p))), A.Row.tree(sh, A.Row.or(A.Els.get(es, _)))); at.tree(p, y, Nat.sub(i, Nt.Flat.size(p)), sh, Nat.add(Nt.Flat.size(p), s), es, iy, good.high(W.Tr.val(x), W.Tr.val(y), good), Wf.rest.lt(i, Nt.Flat.size(p), K.lt.not(i, Nt.Flat.size(p), eb), lt), high.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, dx, dy, e))))
    case 0n W.Tr.node{_, _}:
      K.ff(At(W.Tr.at(0n, t, i), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))), ist)
    case 1n+(+p) W.Tr.leaf{+v}:
      K.ff(At(W.Tr.at(1n+p, t, i), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))), ist)

# An array with v in place of the element i
# -----------------------------------------

# t is an array of 2^k elements, is good, and has the tree z
def Has(+k: Nat, +t: W.Tr, +z: Gc.Tree) -> Data:
  K.P2(Ss.T(W.Tr.is(k, t)), K.P2(Ss.T(Re.Val.is_good(W.Tr.val(t), Re.Place.value{})), {Re.Tree.of(W.Tr.val(t)) == z : Gc.Tree}))

def leaf.has(+v: Fl.Val, +w: Gc.Tree, +term: Ss.T(Fl.Val.is_term(v)), +data: {Fl.Val.is_data(v) == True{} : Bool}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +tree: {Re.Tree.of(v) == w : Gc.Tree}) -> Has(0n, W.Tr.leaf{v}, A.Leaf.tree(w)):
  (K.and.i(Fl.Val.is_term(v), Fl.Val.is_data(v), term, data), (Ct.ctor.good(Sl.Name.leaf(), Fl.Val.con{v, Fl.Val.nil{}}, {==}, Ct.one.good(v, term, good)), (%tree : {Re.Tree.of(W.Leaf(v)) == Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, Gc.Tree.con{_, Gc.Tree.nil{}}} : Gc.Tree}; %K.and.i(Fl.Val.is_data(v), True{}, data, {==}) : {Re.Tree.of(W.Leaf(v)) == Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, _, Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}} : Gc.Tree}; {==})))

def node.has(+p: Nat, +x: W.Tr, +y: W.Tr, +z1: Gc.Tree, +z2: Gc.Tree, a: Has(p, x, z1), b: Has(p, y, z2)) -> Has(1n+p, W.Tr.node{x, y}, A.Node.tree(z1, z2)):
  match a b:
    case Tuple{+ix, Tuple{gx, ex}} Tuple{+iy, Tuple{gy, ey}}:
      (K.and.i(W.Tr.is(p, x), W.Tr.is(p, y), ix, iy), (Ct.ctor.good(Sl.Name.node(), Fl.Val.con{W.Tr.val(x), Fl.Val.con{W.Tr.val(y), Fl.Val.nil{}}}, {==}, Ct.two.good(W.Tr.val(x), W.Tr.val(y), W.val.term(x), gx, W.val.term(y), gy)),
        Equal.trans(Gc.Tree, Re.Tree.of(W.Node(W.Tr.val(x), W.Tr.val(y))), A.Node.tree(Re.Tree.of(W.Tr.val(x)), Re.Tree.of(W.Tr.val(y))), A.Node.tree(z1, z2), node.tree(W.Tr.val(x), W.Tr.val(y), val.data(p, x, ix), val.data(p, y, iy)),
          At.node.eq(Re.Tree.of(W.Tr.val(x)), Re.Tree.of(W.Tr.val(y)), z1, z2, ex, ey))))

def put.has(k: Nat, t: W.Tr, +i: Nat, +v: Fl.Val, +w: Gc.Tree, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +h: Has(k, t, A.Els.tree(sh, k, s, es)), +leaf: Has(0n, W.Tr.leaf{v}, A.Leaf.tree(w))) -> Has(k, W.Tr.put(k, t, i, v), At.Tree.put(k, i, w, A.Els.tree(sh, k, s, es))):
  match k t:
    case 0n W.Tr.leaf{_}:
      leaf
    case 1n+(+p) W.Tr.node{+x, +y}:
      +n = Nt.Flat.size(p)
      +z1 = {A.Els.tree(sh, p, s, es) : Gc.Tree}
      +z2 = {A.Els.tree(sh, p, Nat.add(n, s), es) : Gc.Tree}
      +hx = {\{Tuple: +ist => \{Tuple: good => e2 => (K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist), (good.low(W.Tr.val(x), W.Tr.val(y), good), low.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, val.data(p, x, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)), val.data(p, y, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)), e2))); \{}}; \{}} : @h2: Has(1n+p, W.Tr.node{x, y}, A.Node.tree(z1, z2)) -> Has(p, x, z1)}(h)
      +hy = {\{Tuple: +ist2 => \{Tuple: good2 => e3 => (K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist2), (good.high(W.Tr.val(x), W.Tr.val(y), good2), high.tree(W.Tr.val(x), W.Tr.val(y), z1, z2, val.data(p, x, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist2)), val.data(p, y, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist2)), e3))); \{}}; \{}} : @h3: Has(1n+p, W.Tr.node{x, y}, A.Node.tree(z1, z2)) -> Has(p, y, z2)}(h)
      By.bool(Nat.is_lt(i, n), b => Has(1n+p, W.Put.if(b, W.Tr.node{W.Tr.put(p, x, i, v), y}, W.Tr.node{x, W.Tr.put(p, y, Nat.sub(i, n), v)}), At.Tree.put.if(b, A.Node.tree(At.Tree.put(p, i, w, z1), z2), A.Node.tree(z1, At.Tree.put(p, Nat.sub(i, n), w, z2)))), node.has(p, W.Tr.put(p, x, i, v), y, At.Tree.put(p, i, w, z1), z2, put.has(p, x, i, v, w, sh, s, es, hx, leaf), hy), node.has(p, x, W.Tr.put(p, y, Nat.sub(i, n), v), z1, At.Tree.put(p, Nat.sub(i, n), w, z2), hx, put.has(p, y, Nat.sub(i, n), v, w, sh, Nat.add(n, s), es, hy, leaf)))
    case 0n W.Tr.node{_, _}:
      leaf
    case 1n+(+p) W.Tr.leaf{+e}:
      K.ff(Has(1n+p, W.Tr.put(1n+p, t, i, v), At.Tree.put(1n+p, i, w, A.Els.tree(sh, 1n+p, s, es))), K.p2.fst(Ss.T(W.Tr.is(1n+p, t)), K.P2(Ss.T(Re.Val.is_good(W.Tr.val(t), Re.Place.value{})), {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, 1n+p, s, es) : Gc.Tree}), h))

# an array of 2^k times v
def all.has(k: Nat, +v: Fl.Val, +w: Gc.Tree, +leaf: Has(0n, W.Tr.leaf{v}, A.Leaf.tree(w))) -> Has(k, W.Tr.all(k, v), At.Tree.all(k, w)):
  match k:
    case 0n:
      leaf
    case 1n+(+p):
      node.has(p, W.Tr.all(p, v), W.Tr.all(p, v), At.Tree.all(p, w), At.Tree.all(p, w), all.has(p, v, w, leaf), all.has(p, v, w, leaf))

# arrays: elements and their trees
# ================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_ops.bend as O
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_push.bend as Au

# Sizes
# -----

def double.add(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.double(1n+p), 2n+Nat.add(p, p), Nat.add(1n+p, 1n+p), Equal.cong(Nat, Nat, x => 2n+x, Nat.double(p), Nat.add(p, p), double.add(p)), L.ring([p], L.P{L.C{2n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, {==}, {==}))

def size.succ(+k: Nat) -> {Nt.Flat.size(1n+k) == Nat.add(Nt.Flat.size(k), Nt.Flat.size(k)) : Nat}:
  double.add(Nt.Flat.size(k))

def size.some(k: Nat) -> Sp.Le(1n, Nt.Flat.size(k)):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +n = Nt.Flat.size(p)
      %Equal.sym(Nat, Nt.Flat.size(1n+p), Nat.add(n, n), size.succ(p)) : Sp.Le(1n, _)
      L.lin([n], L.C{1n}, L.P{L.V{0n}, L.V{0n}}, [L.F{L.C{1n}, L.V{0n}}], (size.some(p), Unit{}), {==})

# Trees
# -----

def Tree.put.if(b: Bool, x: Sp.Tree, y: Sp.Tree) -> Sp.Tree:
  match b:
    case True{}:
      x
    case False{}:
      y

# the tree z of 2^k elements with v in place of the element i
def Tree.put(k: Nat, +i: Nat, +v: Sp.Tree, z: Sp.Tree) -> Sp.Tree:
  match k z:
    case 0n _:
      A.Leaf.tree(v)
    case 1n+(+p) Sp.Tree.cell{_, _, Sp.Tree.con{+x, Sp.Tree.con{+y, _}}}:
      Tree.put.if(Nat.is_lt(i, Nt.Flat.size(p)), A.Node.tree(Tree.put(p, i, v, x), y), A.Node.tree(x, Tree.put(p, Nat.sub(i, Nt.Flat.size(p)), v, y)))
    case _ z0:
      z0

def node.eq(-x: Sp.Tree, -y: Sp.Tree, -v: Sp.Tree, -w: Sp.Tree, e: {x == v : Sp.Tree}, g: {y == w : Sp.Tree}) -> {A.Node.tree(x, y) == A.Node.tree(v, w) : Sp.Tree}:
  %e : {A.Node.tree(x, y) == A.Node.tree(_, w) : Sp.Tree}
  %g : {A.Node.tree(x, y) == A.Node.tree(x, _) : Sp.Tree}
  {==}

def ne.of(+j: Nat, +s: Nat, h: Sp.Alt(Sp.Le(1n+j, s), Sp.Le(1n+s, j))) -> {Nat.is_eq(j, s) == False{} : Bool}:
  match h:
    case Inl{l}:
      M.ne.lt(j, s, l)
    case Inr{l}:
      M.ne.gt(j, s, l)

def alt.low(+j: Nat, +s: Nat, +n: Nat, h: Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(Nat.add(n, n), s), j))) -> Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(n, s), j)):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{L.lin([n, s, j], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (l, Unit{}), {==})}

def alt.high(+j: Nat, +s: Nat, +n: Nat, h: Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(Nat.add(n, n), s), j))) -> Sp.Alt(Sp.Le(1n+j, Nat.add(n, s)), Sp.Le(Nat.add(n, Nat.add(n, s)), j)):
  match h:
    case Inl{l}:
      Inl{L.lin([j, n, s], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (l, Unit{}), {==})}
    case Inr{l}:
      Inr{L.lin([n, s, j], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (l, Unit{}), {==})}

# an element that is none of these
def tree.other(+t: A.Sh, k: Nat, +s: Nat, +es: List<&2, A.El>, +j: Nat, +e: A.El, +h: Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(Nt.Flat.size(k), s), j))) -> {A.Els.tree(t, k, s, A.Els.set(es, j, e)) == A.Els.tree(t, k, s, es) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(Maybe<&2, A.El>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.El.wd(x))), A.Els.get(A.Els.set(es, j, e), s), A.Els.get(es, s), Ae.get.other(es, j, s, e, ne.of(j, s, h)))
    case 1n+(+p):
      +n = Nt.Flat.size(p)
      +h2 = {(%size.succ(p) : Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(_, s), j)); h) : Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(Nat.add(n, n), s), j))}
      node.eq(A.Els.tree(t, p, s, A.Els.set(es, j, e)), A.Els.tree(t, p, Nat.add(n, s), A.Els.set(es, j, e)), A.Els.tree(t, p, s, es), A.Els.tree(t, p, Nat.add(n, s), es),
        tree.other(t, p, s, es, j, e, alt.low(j, s, n, h2)), tree.other(t, p, Nat.add(n, s), es, j, e, alt.high(j, s, n, h2)))

def put.low(+i: Nat, +n: Nat, +x: Sp.Tree, +y: Sp.Tree, lt: Sp.Le(1n+i, n)) -> {Tree.put.if(Nat.is_lt(i, n), x, y) == x : Sp.Tree}:
  %Equal.sym(Bool, Nat.is_lt(i, n), True{}, K.le.lt(i, n, lt)) : {Tree.put.if(_, x, y) == x : Sp.Tree}
  {==}

def put.high(+i: Nat, +n: Nat, +x: Sp.Tree, +y: Sp.Tree, le: Sp.Le(n, i)) -> {Tree.put.if(Nat.is_lt(i, n), x, y) == y : Sp.Tree}:
  %Equal.sym(Bool, Nat.is_lt(i, n), False{}, O.not.lt(i, n, le)) : {Tree.put.if(_, x, y) == y : Sp.Tree}
  {==}

def set.at(es: List<&2, A.El>, j: Nat, +e: A.El, lt: Sp.Le(1n+j, A.Els.len(es))) -> {A.Els.get(A.Els.set(es, j, e), j) == Some{e} : Maybe<&2, A.El>}:
  match es j:
    case Nil{} +j0:
      K.ff({A.Els.get(A.Els.set(Nil{}, j0, e), j0) == Some{e} : Maybe<&2, A.El>}, lt)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      set.at(rest, p, e, lt)

def set.half(+t: A.Sh, +p: Nat, +s: Nat, +i: Nat, +es: List<&2, A.El>, +v: List<&2, Nt.Wd>, +q: Nat, +lt: Sp.Le(1n+i, Nat.add(Nt.Flat.size(p), Nt.Flat.size(p))), o: Sp.Alt(Sp.Le(Nt.Flat.size(p), i), Sp.Le(1n+i, Nt.Flat.size(p))),
  low: @+j: Nat -> Sp.Le(1n+j, Nt.Flat.size(p)) -> Sp.Le(1n+Nat.add(j, s), A.Els.len(es)) -> {A.Els.tree(t, p, s, A.Els.set(es, Nat.add(j, s), A.El{v, q})) == Tree.put(p, j, A.Row.tree(t, v), A.Els.tree(t, p, s, es)) : Sp.Tree},
  high: @+j: Nat -> Sp.Le(1n+j, Nt.Flat.size(p)) -> Sp.Le(1n+Nat.add(j, Nat.add(Nt.Flat.size(p), s)), A.Els.len(es)) ->
    {A.Els.tree(t, p, Nat.add(Nt.Flat.size(p), s), A.Els.set(es, Nat.add(j, Nat.add(Nt.Flat.size(p), s)), A.El{v, q})) == Tree.put(p, j, A.Row.tree(t, v), A.Els.tree(t, p, Nat.add(Nt.Flat.size(p), s), es)) : Sp.Tree},
  +in: Sp.Le(1n+Nat.add(i, s), A.Els.len(es))) -> {A.Els.tree(t, 1n+p, s, A.Els.set(es, Nat.add(i, s), A.El{v, q})) == Tree.put(1n+p, i, A.Row.tree(t, v), A.Els.tree(t, 1n+p, s, es)) : Sp.Tree}:
  match o:
    case Inr{+l}:
      +n = Nt.Flat.size(p)
      +e = {A.El{v, q} : A.El}
      +es2 = A.Els.set(es, Nat.add(i, s), e)
      +x = A.Els.tree(t, p, s, es)
      +y = A.Els.tree(t, p, Nat.add(n, s), es)
      Equal.trans(Sp.Tree, A.Node.tree(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n, s), es2)), A.Node.tree(Tree.put(p, i, A.Row.tree(t, v), x), y), Tree.put(1n+p, i, A.Row.tree(t, v), A.Node.tree(x, y)),
        node.eq(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n, s), es2), Tree.put(p, i, A.Row.tree(t, v), x), y, low(i, l, in), tree.other(t, p, Nat.add(n, s), es, Nat.add(i, s), e, Inl{L.lin([i, s, n], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (l, Unit{}), {==})})),
        Equal.sym(Sp.Tree, Tree.put(1n+p, i, A.Row.tree(t, v), A.Node.tree(x, y)), A.Node.tree(Tree.put(p, i, A.Row.tree(t, v), x), y), put.low(i, n, A.Node.tree(Tree.put(p, i, A.Row.tree(t, v), x), y), A.Node.tree(x, Tree.put(p, Nat.sub(i, n), A.Row.tree(t, v), y)), l)))
    case Inl{+l}:
      +n = Nt.Flat.size(p)
      +e = {A.El{v, q} : A.El}
      +es2 = A.Els.set(es, Nat.add(i, s), e)
      +x = A.Els.tree(t, p, s, es)
      +y = A.Els.tree(t, p, Nat.add(n, s), es)
      +j = Nat.sub(i, n)
      +ij = {K.le.sub(n, i, l) : {Nat.add(n, j) == i : Nat}}
      +at = {Equal.trans(Nat, Nat.add(j, Nat.add(n, s)), Nat.add(Nat.add(n, j), s), Nat.add(i, s), L.ring([j, n, s], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==}, {==}), Equal.cong(Nat, Nat, z => Nat.add(z, s), Nat.add(n, j), i, ij)) : {Nat.add(j, Nat.add(n, s)) == Nat.add(i, s) : Nat}}
      +jn = {L.le.less(n, 1n+j, n, (%Equal.sym(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j)) : Sp.Le(_, Nat.add(n, n)); %Equal.sym(Nat, Nat.add(n, j), i, ij) : Sp.Le(1n+_, Nat.add(n, n)); lt)) : Sp.Le(1n+j, n)}
      Equal.trans(Sp.Tree, A.Node.tree(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n, s), es2)), A.Node.tree(x, Tree.put(p, j, A.Row.tree(t, v), y)), Tree.put(1n+p, i, A.Row.tree(t, v), A.Node.tree(x, y)),
        node.eq(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n, s), es2), x, Tree.put(p, j, A.Row.tree(t, v), y), tree.other(t, p, s, es, Nat.add(i, s), e, Inr{L.lin([n, s, i], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{2n}}], (l, Unit{}), {==})}),
          (%at : {A.Els.tree(t, p, Nat.add(n, s), A.Els.set(es, _, e)) == Tree.put(p, j, A.Row.tree(t, v), y) : Sp.Tree}; high(j, jn, (%Equal.sym(Nat, Nat.add(j, Nat.add(n, s)), Nat.add(i, s), at) : Sp.Le(1n+_, A.Els.len(es)); in)))),
        Equal.sym(Sp.Tree, Tree.put(1n+p, i, A.Row.tree(t, v), A.Node.tree(x, y)), A.Node.tree(x, Tree.put(p, j, A.Row.tree(t, v), y)), put.high(i, n, A.Node.tree(Tree.put(p, i, A.Row.tree(t, v), x), y), A.Node.tree(x, Tree.put(p, j, A.Row.tree(t, v), y)), l)))

# the element i of these
def tree.set(+t: A.Sh, k: Nat, +s: Nat, +i: Nat, +es: List<&2, A.El>, +v: List<&2, Nt.Wd>, +q: Nat, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +in: Sp.Le(1n+Nat.add(i, s), A.Els.len(es))) ->
  {A.Els.tree(t, k, s, A.Els.set(es, Nat.add(i, s), A.El{v, q})) == Tree.put(k, i, A.Row.tree(t, v), A.Els.tree(t, k, s, es)) : Sp.Tree}:
  match k:
    case 0n:
      %Equal.sym(Nat, i, 0n, K.le.zero(i, lt)) : {A.Els.tree(t, 0n, s, A.Els.set(es, Nat.add(_, s), A.El{v, q})) == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}
      Equal.cong(Maybe<&2, A.El>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.El.wd(x))), A.Els.get(A.Els.set(es, s, A.El{v, q}), s), Some{A.El{v, q}}, set.at(es, s, A.El{v, q}, (%K.le.zero(i, lt) : Sp.Le(1n+Nat.add(_, s), A.Els.len(es)); in)))
    case 1n+(+p):
      +n = Nt.Flat.size(p)
      set.half(t, p, s, i, es, v, q, (%size.succ(p) : Sp.Le(1n+i, _); lt), M.le.or(n, i), +j => l => o => tree.set(t, p, s, j, es, v, q, l, o), +j => l => o => tree.set(t, p, Nat.add(n, s), j, es, v, q, l, o), in)

# Copies
# ------

# n elements of es from the element s on, all with the mark q
def Els.cut(n: Nat, +s: Nat, +es: List<&2, A.El>, +q: Nat) -> List<&2, A.El>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{A.El{A.El.wd(A.Els.get(es, s)), q}, Els.cut(p, 1n+s, es, q)}

# n times v
def Els.all(n: Nat, +v: List<&2, Nt.Wd>, +q: Nat) -> List<&2, A.El>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{A.El{v, q}, Els.all(p, v, q)}

def Els.app(xs: List<&2, A.El>, ys: List<&2, A.El>) -> List<&2, A.El>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Con{x, Els.app(rest, ys)}

def cut.len(n: Nat, +s: Nat, +es: List<&2, A.El>, +q: Nat) -> {A.Els.len(Els.cut(n, s, es, q)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, A.Els.len(Els.cut(p, 1n+s, es, q)), p, cut.len(p, 1n+s, es, q))

def all.len(n: Nat, +v: List<&2, Nt.Wd>, +q: Nat) -> {A.Els.len(Els.all(n, v, q)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, A.Els.len(Els.all(p, v, q)), p, all.len(p, v, q))

def app.len(xs: List<&2, A.El>, +ys: List<&2, A.El>) -> {A.Els.len(Els.app(xs, ys)) == Nat.add(A.Els.len(xs), A.Els.len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, A.Els.len(Els.app(rest, ys)), Nat.add(A.Els.len(rest), A.Els.len(ys)), app.len(rest, ys))

def cut.get(n: Nat, +s: Nat, +es: List<&2, A.El>, +q: Nat, i: Nat, lt: Sp.Le(1n+i, n)) -> {A.El.wd(A.Els.get(Els.cut(n, s, es, q), i)) == A.El.wd(A.Els.get(es, Nat.add(i, s))) : List<&2, Nt.Wd>}:
  match n i:
    case 0n +i0:
      K.ff({A.El.wd(A.Els.get(Nil{}, i0)) == A.El.wd(A.Els.get(es, Nat.add(i0, s))) : List<&2, Nt.Wd>}, lt)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+(+j):
      %K.add.succ(j, s) : {A.El.wd(A.Els.get(Els.cut(p, 1n+s, es, q), j)) == A.El.wd(A.Els.get(es, _)) : List<&2, Nt.Wd>}
      cut.get(p, 1n+s, es, q, j, lt)

def all.get(n: Nat, +v: List<&2, Nt.Wd>, +q: Nat, i: Nat, lt: Sp.Le(1n+i, n)) -> {A.El.wd(A.Els.get(Els.all(n, v, q), i)) == v : List<&2, Nt.Wd>}:
  match n i:
    case 0n +i0:
      K.ff({A.El.wd(A.Els.get(Nil{}, i0)) == v : List<&2, Nt.Wd>}, lt)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+j:
      all.get(p, v, q, j, lt)

def app.low(xs: List<&2, A.El>, +ys: List<&2, A.El>, i: Nat, lt: Sp.Le(1n+i, A.Els.len(xs))) -> {A.Els.get(Els.app(xs, ys), i) == A.Els.get(xs, i) : Maybe<&2, A.El>}:
  match xs i:
    case Nil{} +i0:
      K.ff({A.Els.get(ys, i0) == A.Els.get(Nil{}, i0) : Maybe<&2, A.El>}, lt)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      app.low(rest, ys, j, lt)

def app.high(xs: List<&2, A.El>, +ys: List<&2, A.El>, +i: Nat) -> {A.Els.get(Els.app(xs, ys), Nat.add(A.Els.len(xs), i)) == A.Els.get(ys, i) : Maybe<&2, A.El>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      app.high(rest, ys, i)

# the tree of a copy
def tree.cut(+t: A.Sh, k: Nat, +n: Nat, +s: Nat, +es: List<&2, A.El>, +q: Nat, +i: Nat, +le: Sp.Le(Nat.add(Nt.Flat.size(k), i), n)) -> {A.Els.tree(t, k, i, Els.cut(n, s, es, q)) == A.Els.tree(t, k, Nat.add(i, s), es) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(List<&2, Nt.Wd>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, x)), A.El.wd(A.Els.get(Els.cut(n, s, es, q), i)), A.El.wd(A.Els.get(es, Nat.add(i, s))), cut.get(n, s, es, q, i, le))
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      +le2 = {(%size.succ(p) : Sp.Le(Nat.add(_, i), n); le) : Sp.Le(Nat.add(Nat.add(m, m), i), n)}
      node.eq(A.Els.tree(t, p, i, Els.cut(n, s, es, q)), A.Els.tree(t, p, Nat.add(m, i), Els.cut(n, s, es, q)), A.Els.tree(t, p, Nat.add(i, s), es), A.Els.tree(t, p, Nat.add(m, Nat.add(i, s)), es),
        tree.cut(t, p, n, s, es, q, i, L.lin([m, i, n], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le2, Unit{}), {==})),
        (%K.add.assoc(m, i, s) : {A.Els.tree(t, p, Nat.add(m, i), Els.cut(n, s, es, q)) == A.Els.tree(t, p, _, es) : Sp.Tree}; tree.cut(t, p, n, s, es, q, Nat.add(m, i), L.lin([m, i, n], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le2, Unit{}), {==}))))

# the tree of 2^k times v
def Tree.all(k: Nat, +v: Sp.Tree) -> Sp.Tree:
  match k:
    case 0n:
      A.Leaf.tree(v)
    case 1n+(+p):
      A.Node.tree(Tree.all(p, v), Tree.all(p, v))

def tree.all(+t: A.Sh, k: Nat, +n: Nat, +v: List<&2, Nt.Wd>, +q: Nat, +i: Nat, +le: Sp.Le(Nat.add(Nt.Flat.size(k), i), n)) -> {A.Els.tree(t, k, i, Els.all(n, v, q)) == Tree.all(k, A.Row.tree(t, v)) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(List<&2, Nt.Wd>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, x)), A.El.wd(A.Els.get(Els.all(n, v, q), i)), v, all.get(n, v, q, i, le))
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      +le2 = {(%size.succ(p) : Sp.Le(Nat.add(_, i), n); le) : Sp.Le(Nat.add(Nat.add(m, m), i), n)}
      node.eq(A.Els.tree(t, p, i, Els.all(n, v, q)), A.Els.tree(t, p, Nat.add(m, i), Els.all(n, v, q)), Tree.all(p, A.Row.tree(t, v)), Tree.all(p, A.Row.tree(t, v)),
        tree.all(t, p, n, v, q, i, L.lin([m, i, n], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le2, Unit{}), {==})), tree.all(t, p, n, v, q, Nat.add(m, i), L.lin([m, i, n], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le2, Unit{}), {==})))

# the two parts of a list
def tree.low(+t: A.Sh, k: Nat, +xs: List<&2, A.El>, +ys: List<&2, A.El>, +i: Nat, +le: Sp.Le(Nat.add(Nt.Flat.size(k), i), A.Els.len(xs))) -> {A.Els.tree(t, k, i, Els.app(xs, ys)) == A.Els.tree(t, k, i, xs) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(Maybe<&2, A.El>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.El.wd(x))), A.Els.get(Els.app(xs, ys), i), A.Els.get(xs, i), app.low(xs, ys, i, le))
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      +n = A.Els.len(xs)
      +le2 = {(%size.succ(p) : Sp.Le(Nat.add(_, i), n); le) : Sp.Le(Nat.add(Nat.add(m, m), i), n)}
      node.eq(A.Els.tree(t, p, i, Els.app(xs, ys)), A.Els.tree(t, p, Nat.add(m, i), Els.app(xs, ys)), A.Els.tree(t, p, i, xs), A.Els.tree(t, p, Nat.add(m, i), xs),
        tree.low(t, p, xs, ys, i, L.lin([m, i, n], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le2, Unit{}), {==})), tree.low(t, p, xs, ys, Nat.add(m, i), L.lin([m, i, n], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le2, Unit{}), {==})))

def tree.high(+t: A.Sh, k: Nat, +xs: List<&2, A.El>, +ys: List<&2, A.El>, +i: Nat) -> {A.Els.tree(t, k, Nat.add(A.Els.len(xs), i), Els.app(xs, ys)) == A.Els.tree(t, k, i, ys) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(Maybe<&2, A.El>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.El.wd(x))), A.Els.get(Els.app(xs, ys), Nat.add(A.Els.len(xs), i)), A.Els.get(ys, i), app.high(xs, ys, i))
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      +n = A.Els.len(xs)
      node.eq(A.Els.tree(t, p, Nat.add(n, i), Els.app(xs, ys)), A.Els.tree(t, p, Nat.add(m, Nat.add(n, i)), Els.app(xs, ys)), A.Els.tree(t, p, i, ys), A.Els.tree(t, p, Nat.add(m, i), ys),
        tree.high(t, p, xs, ys, i), (%L.ring([n, m, i], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, {==}, {==}) : {A.Els.tree(t, p, _, Els.app(xs, ys)) == A.Els.tree(t, p, Nat.add(m, i), ys) : Sp.Tree}; tree.high(t, p, xs, ys, Nat.add(m, i))))

# arrays: elements and their trees
# ================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_ops.bend as O
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_push.bend as Au
import ../../../Shared/proofs/numop.bend as Q

# Sizes
# -----

def size.some(k: Nat) -> Sp.Le(1n, Nt.Flat.size(k)):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +n = Nt.Flat.size(p)
      %Equal.sym(Nat, Nt.Flat.size(1n+p), Nat.add(n, n), Q.twice(Nt.Flat.size(p))) : Sp.Le(1n, _)
      L.le([n], [L.F{L.C{1n}, L.V{0n}}], L.C{1n}, L.P{L.V{0n}, L.V{0n}}, (size.some(p), {==}))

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

# an element that is none of these
def tree.other(+t: A.Sh, k: Nat, +s: Nat, +es: List<&2, A.Row()>, +j: Nat, +e: A.Row(), +h: Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(Nt.Flat.size(k), s), j))) -> {A.Els.tree(t, k, s, A.Els.set(es, j, e)) == A.Els.tree(t, k, s, es) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(Maybe<&2, A.Row()>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.Row.or(x))), A.Els.get(A.Els.set(es, j, e), s), A.Els.get(es, s), Ae.get.other(es, j, s, e, {\{Inl: l => M.ne.lt(j, s, l); \{Inr: l => M.ne.gt(j, s, l); \{}}} : @h3: Sp.Alt(Sp.Le(1n+j, s), Sp.Le(1n+s, j)) -> K.No(Nat.is_eq(j, s))}(h)))
    case 1n+(+p):
      +n = Nt.Flat.size(p)
      -t1 = Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(Nat.add(n, n), s), j))
      +h2 = {(%Q.twice(Nt.Flat.size(p)) : Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(_, s), j)); h) : t1}
      node.eq(A.Els.tree(t, p, s, A.Els.set(es, j, e)), A.Els.tree(t, p, Nat.add(n, s), A.Els.set(es, j, e)), A.Els.tree(t, p, s, es), A.Els.tree(t, p, Nat.add(n, s), es),
        tree.other(t, p, s, es, j, e, {\{Inl: w1730 => Inl{w1730}; \{Inr: l2 => Inr{L.le([n, s, j], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (l2, {==}))}; \{}}} : @h4: t1 -> Sp.Alt(Sp.Le(1n+j, s), Sp.Le(Nat.add(n, s), j))}(h2)), tree.other(t, p, Nat.add(n, s), es, j, e, {\{Inl: l3 => Inl{L.le([j, n, s], [L.f.P8()], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}, (l3, {==}))}; \{Inr: l3 => Inr{L.le([n, s, j], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, (l3, {==}))}; \{}}} : @h5: t1 -> Sp.Alt(Sp.Le(1n+j, Nat.add(n, s)), Sp.Le(Nat.add(n, Nat.add(n, s)), j))}(h2)))

def set.at(es: List<&2, A.Row()>, j: Nat, +e: A.Row(), lt: Sp.Le(1n+j, A.Els.len(es))) -> {A.Els.get(A.Els.set(es, j, e), j) == Some{e} : Maybe<&2, A.Row()>}:
  match es j:
    case Nil{} +j0:
      K.ff({A.Els.get(A.Els.set(es, j0, e), j0) == Some{e} : Maybe<&2, A.Row()>}, lt)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      set.at(rest, p, e, lt)

# the element i of these
def tree.set(+t: A.Sh, k: Nat, +s: Nat, +i: Nat, +es: List<&2, A.Row()>, +v: List<&2, Nt.Wd>, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +in: Sp.Le(1n+Nat.add(i, s), A.Els.len(es))) ->
  {A.Els.tree(t, k, s, A.Els.set(es, Nat.add(i, s), v)) == Tree.put(k, i, A.Row.tree(t, v), A.Els.tree(t, k, s, es)) : Sp.Tree}:
  match k:
    case 0n:
      %Equal.sym(Nat, i, 0n, K.le.zero(i, lt)) : {A.Els.tree(t, 0n, s, A.Els.set(es, Nat.add(_, s), v)) == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}
      Equal.cong(Maybe<&2, A.Row()>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.Row.or(x))), A.Els.get(A.Els.set(es, s, v), s), Some{v}, set.at(es, s, v, (%K.le.zero(i, lt) : Sp.Le(1n+Nat.add(_, s), A.Els.len(es)); in)))
    case 1n+(+p):
      -t1 = A.Row.tree(t, v)
      +n = Nt.Flat.size(p)
      {\{Inr: +l2 => (+n2 = Nt.Flat.size(p); +e = v; +es2 = A.Els.set(es, Nat.add(i, s), e); +x2 = A.Els.tree(t, p, s, es); +y = A.Els.tree(t, p, Nat.add(n2, s), es); -t3 = A.Node.tree(Tree.put(p, i, t1, x2), y); (%Equal.sym(Sp.Tree, Tree.put(1n+p, i, t1, A.Node.tree(x2, y)), t3, (%Equal.sym(Bool, Nat.is_lt(i, n2), True{}, K.le.lt(i, n2, l2)) : {Tree.put.if(_, t3, A.Node.tree(x2, Tree.put(p, Nat.sub(i, n2), t1, y))) == t3 : Sp.Tree}; {==})) : {A.Node.tree(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n2, s), es2)) == _ : Sp.Tree}; node.eq(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n2, s), es2), Tree.put(p, i, t1, x2), y, tree.set(t, p, s, i, es, v, l2, in), tree.other(t, p, Nat.add(n2, s), es, Nat.add(i, s), e, Inl{L.le([i, s, n2], [L.f.P8()], L.p.C(), L.P{L.V{2n}, L.V{1n}}, (l2, {==}))})))); \{Inl: +l2 => (+n2 = Nt.Flat.size(p); +e = v; +es2 = A.Els.set(es, Nat.add(i, s), e); +x2 = A.Els.tree(t, p, s, es); +y = A.Els.tree(t, p, Nat.add(n2, s), es); +j2 = Nat.sub(i, n2); -t5 = Nat.add(j2, Nat.add(n2, s)); -t4 = Nat.add(n2, j2); -t2 = Tree.put(p, j2, t1, y); +ij = {K.le.sub(n2, i, l2) : {t4 == i : Nat}}; +at = {Equal.trans(Nat, t5, Nat.add(t4, s), Nat.add(i, s), L.eq([j2, n2, s], [], L.p.V(), L.p.P13(), {==}), Equal.cong(Nat, Nat, z => Nat.add(z, s), t4, i, ij)) : {t5 == Nat.add(i, s) : Nat}}; +jn = {L.le.cancel(n2, 1n+j2, n2, (%Equal.sym(Nat, Nat.add(n2, 1n+j2), 1n+t4, K.add.succ(n2, j2)) : Sp.Le(_, Nat.add(n2, n2)); %Equal.sym(Nat, t4, i, ij) : Sp.Le(1n+_, Nat.add(n2, n2)); (%Q.twice(Nt.Flat.size(p)) : Sp.Le(1n+i, _); lt))) : Sp.Le(1n+j2, n2)}; (%Equal.sym(Sp.Tree, Tree.put(1n+p, i, t1, A.Node.tree(x2, y)), A.Node.tree(x2, t2), (%Equal.sym(Bool, Nat.is_lt(i, n2), False{}, O.not.lt(i, n2, l2)) : {Tree.put.if(_, A.Node.tree(Tree.put(p, i, t1, x2), y), A.Node.tree(x2, t2)) == A.Node.tree(x2, t2) : Sp.Tree}; {==})) : {A.Node.tree(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n2, s), es2)) == _ : Sp.Tree}; node.eq(A.Els.tree(t, p, s, es2), A.Els.tree(t, p, Nat.add(n2, s), es2), x2, t2, tree.other(t, p, s, es, Nat.add(i, s), e, Inr{L.le([n2, s, i], [L.F{L.V{0n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{1n}}, (l2, {==}))}), (%at : {A.Els.tree(t, p, Nat.add(n2, s), A.Els.set(es, _, e)) == t2 : Sp.Tree}; tree.set(t, p, Nat.add(n, s), j2, es, v, jn, (%Equal.sym(Nat, t5, Nat.add(i, s), at) : Sp.Le(1n+_, A.Els.len(es)); in)))))); \{}}} : @o2: Sp.Alt(Sp.Le(Nt.Flat.size(p), i), Sp.Le(1n+i, Nt.Flat.size(p))) -> {A.Els.tree(t, 1n+p, s, A.Els.set(es, Nat.add(i, s), v)) == Tree.put(1n+p, i, t1, A.Els.tree(t, 1n+p, s, es)) : Sp.Tree}}(M.le.or(n, i))

# Copies
# ------

# n elements of es from the element s on
def Els.cut(n: Nat, +s: Nat, +es: List<&2, A.Row()>) -> List<&2, A.Row()>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{A.Row.or(A.Els.get(es, s)), Els.cut(p, 1n+s, es)}

# n times v
def Els.all(n: Nat, +v: List<&2, Nt.Wd>) -> List<&2, A.Row()>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{v, Els.all(p, v)}

def Els.app(xs: List<&2, A.Row()>, ys: List<&2, A.Row()>) -> List<&2, A.Row()>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Con{x, Els.app(rest, ys)}

def cut.len(n: Nat, +s: Nat, +es: List<&2, A.Row()>) -> {A.Els.len(Els.cut(n, s, es)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %cut.len(p, 1n+s, es) : {1n+A.Els.len(Els.cut(p, 1n+s, es)) == 1n+_ : Nat}
      {==}

def all.len(n: Nat, +v: List<&2, Nt.Wd>) -> {A.Els.len(Els.all(n, v)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %all.len(p, v) : {1n+A.Els.len(Els.all(p, v)) == 1n+_ : Nat}
      {==}

def app.len(xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>) -> {A.Els.len(Els.app(xs, ys)) == Nat.add(A.Els.len(xs), A.Els.len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %app.len(rest, ys) : {1n+A.Els.len(Els.app(rest, ys)) == 1n+_ : Nat}
      {==}

def cut.get(n: Nat, +s: Nat, +es: List<&2, A.Row()>, i: Nat, lt: Sp.Le(1n+i, n)) -> {A.Row.or(A.Els.get(Els.cut(n, s, es), i)) == A.Row.or(A.Els.get(es, Nat.add(i, s))) : List<&2, Nt.Wd>}:
  match n i:
    case 0n +i0:
      K.ff({A.Row.or(A.Els.get(Nil{}, i0)) == A.Row.or(A.Els.get(es, Nat.add(i0, s))) : List<&2, Nt.Wd>}, lt)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+(+j):
      %K.add.succ(j, s) : {A.Row.or(A.Els.get(Els.cut(p, 1n+s, es), j)) == A.Row.or(A.Els.get(es, _)) : List<&2, Nt.Wd>}
      cut.get(p, 1n+s, es, j, lt)

def all.get(n: Nat, +v: List<&2, Nt.Wd>, i: Nat, lt: Sp.Le(1n+i, n)) -> {A.Row.or(A.Els.get(Els.all(n, v), i)) == v : List<&2, Nt.Wd>}:
  match n i:
    case 0n +i0:
      K.ff({A.Row.or(A.Els.get(Nil{}, i0)) == v : List<&2, Nt.Wd>}, lt)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+j:
      all.get(p, v, j, lt)

def app.low(xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, i: Nat, lt: Sp.Le(1n+i, A.Els.len(xs))) -> {A.Els.get(Els.app(xs, ys), i) == A.Els.get(xs, i) : Maybe<&2, A.Row()>}:
  match xs i:
    case Nil{} +i0:
      K.ff({A.Els.get(ys, i0) == A.Els.get(xs, i0) : Maybe<&2, A.Row()>}, lt)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      app.low(rest, ys, j, lt)

def app.high(xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, +i: Nat) -> {A.Els.get(Els.app(xs, ys), Nat.add(A.Els.len(xs), i)) == A.Els.get(ys, i) : Maybe<&2, A.Row()>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      app.high(rest, ys, i)

# the tree of a copy
def tree.cut(+t: A.Sh, k: Nat, +n: Nat, +s: Nat, +es: List<&2, A.Row()>, +i: Nat, +le: Sp.Le(Nat.add(Nt.Flat.size(k), i), n)) -> {A.Els.tree(t, k, i, Els.cut(n, s, es)) == A.Els.tree(t, k, Nat.add(i, s), es) : Sp.Tree}:
  match k:
    case 0n:
      %cut.get(n, s, es, i, le) : {A.Leaf.tree(A.Row.tree(t, A.Row.or(A.Els.get(Els.cut(n, s, es), i)))) == A.Leaf.tree(A.Row.tree(t, _)) : Sp.Tree}
      {==}
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      -t1 = A.Els.tree(t, p, Nat.add(m, i), Els.cut(n, s, es))
      +le2 = {(%Q.twice(Nt.Flat.size(p)) : Sp.Le(Nat.add(_, i), n); le) : Sp.Le(Nat.add(Nat.add(m, m), i), n)}
      node.eq(A.Els.tree(t, p, i, Els.cut(n, s, es)), t1, A.Els.tree(t, p, Nat.add(i, s), es), A.Els.tree(t, p, Nat.add(m, Nat.add(i, s)), es),
        tree.cut(t, p, n, s, es, i, L.le([m, i, n], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (le2, {==}))),
        (%K.add.assoc(m, i, s) : {t1 == A.Els.tree(t, p, _, es) : Sp.Tree}; tree.cut(t, p, n, s, es, Nat.add(m, i), L.le([m, i, n], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, (le2, {==})))))

# the tree of 2^k times v
def Tree.all(k: Nat, +v: Sp.Tree) -> Sp.Tree:
  match k:
    case 0n:
      A.Leaf.tree(v)
    case 1n+(+p):
      A.Node.tree(Tree.all(p, v), Tree.all(p, v))

def tree.all(+t: A.Sh, k: Nat, +n: Nat, +v: List<&2, Nt.Wd>, +i: Nat, +le: Sp.Le(Nat.add(Nt.Flat.size(k), i), n)) -> {A.Els.tree(t, k, i, Els.all(n, v)) == Tree.all(k, A.Row.tree(t, v)) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(List<&2, Nt.Wd>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, x)), A.Row.or(A.Els.get(Els.all(n, v), i)), v, all.get(n, v, i, le))
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      +le2 = {(%Q.twice(Nt.Flat.size(p)) : Sp.Le(Nat.add(_, i), n); le) : Sp.Le(Nat.add(Nat.add(m, m), i), n)}
      node.eq(A.Els.tree(t, p, i, Els.all(n, v)), A.Els.tree(t, p, Nat.add(m, i), Els.all(n, v)), Tree.all(p, A.Row.tree(t, v)), Tree.all(p, A.Row.tree(t, v)),
        tree.all(t, p, n, v, i, L.le([m, i, n], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (le2, {==}))), tree.all(t, p, n, v, Nat.add(m, i), L.le([m, i, n], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, (le2, {==}))))

# the two parts of a list
def tree.low(+t: A.Sh, k: Nat, +xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, +i: Nat, +le: A.le.size(k, i, xs)) -> {A.Els.tree(t, k, i, Els.app(xs, ys)) == A.Els.tree(t, k, i, xs) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(Maybe<&2, A.Row()>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.Row.or(x))), A.Els.get(Els.app(xs, ys), i), A.Els.get(xs, i), app.low(xs, ys, i, le))
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      +n = A.Els.len(xs)
      +le2 = {(%Q.twice(Nt.Flat.size(p)) : Sp.Le(Nat.add(_, i), n); le) : Sp.Le(Nat.add(Nat.add(m, m), i), n)}
      node.eq(A.Els.tree(t, p, i, Els.app(xs, ys)), A.Els.tree(t, p, Nat.add(m, i), Els.app(xs, ys)), A.Els.tree(t, p, i, xs), A.Els.tree(t, p, Nat.add(m, i), xs),
        tree.low(t, p, xs, ys, i, L.le([m, i, n], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (le2, {==}))), tree.low(t, p, xs, ys, Nat.add(m, i), L.le([m, i, n], [L.F{L.p.P6(), L.V{2n}}], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, (le2, {==}))))

def tree.high(+t: A.Sh, k: Nat, +xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, +i: Nat) -> {A.Els.tree(t, k, Nat.add(A.Els.len(xs), i), Els.app(xs, ys)) == A.Els.tree(t, k, i, ys) : Sp.Tree}:
  match k:
    case 0n:
      Equal.cong(Maybe<&2, A.Row()>, Sp.Tree, x => A.Leaf.tree(A.Row.tree(t, A.Row.or(x))), A.Els.get(Els.app(xs, ys), Nat.add(A.Els.len(xs), i)), A.Els.get(ys, i), app.high(xs, ys, i))
    case 1n+(+p):
      +m = Nt.Flat.size(p)
      +n = A.Els.len(xs)
      node.eq(A.Els.tree(t, p, Nat.add(n, i), Els.app(xs, ys)), A.Els.tree(t, p, Nat.add(m, Nat.add(n, i)), Els.app(xs, ys)), A.Els.tree(t, p, i, ys), A.Els.tree(t, p, Nat.add(m, i), ys),
        tree.high(t, p, xs, ys, i), (%L.eq([n, m, i], [], L.p.V(), L.p.V8(), {==}) : {A.Els.tree(t, p, _, Els.app(xs, ys)) == A.Els.tree(t, p, Nat.add(m, i), ys) : Sp.Tree}; tree.high(t, p, xs, ys, Nat.add(m, i))))

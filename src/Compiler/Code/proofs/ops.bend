# Kinds: the instructions that take and build lists
# =================================================

import Base
import ../impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./vals.bend as V

# Sorts of an environment that grows
# ----------------------------------

def len(ks: List<&2, K.Sort>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+len(rest)

def at.old(X: List<&2, K.Sort>, i: Nat, +w: K.Sort, -v: K.Sort, h: {K.Sorts.at(X, i) == Some{v} : Maybe<&2, K.Sort>}) ->
  {K.Sorts.at(K.Sorts.snoc(X, w), i) == Some{v} : Maybe<&2, K.Sort>}:
  match X:
    case Con{+a, +b}:
      match i:
        case 0n:
          h
        case 1n+p:
          at.old(b, p, w, v, h)
    case Nil{}:
      V.some.no(K.Sort, {K.Sorts.at([w], i) == Some{v} : Maybe<&2, K.Sort>}, v, h)

def at.new(X: List<&2, K.Sort>, +w: K.Sort) -> {K.Sorts.at(K.Sorts.snoc(X, w), len(X)) == Some{w} : Maybe<&2, K.Sort>}:
  match X:
    case Con{_, b}:
      at.new(b, w)
    case Nil{}:
      {==}

def len.snoc(X: List<&2, K.Sort>, +w: K.Sort) -> {len(K.Sorts.snoc(X, w)) == 1n+len(X) : Nat}:
  match X:
    case Con{_, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, len(K.Sorts.snoc(b, w)), 1n+len(b), len.snoc(b, w))
    case Nil{}:
      {==}

# the sort of the new level, when the length is known
def at.new2(+X: List<&2, K.Sort>, +w: K.Sort, -n: Nat, h: {len(X) == n : Nat}) -> {K.Sorts.at(K.Sorts.snoc(X, w), n) == Some{w} : Maybe<&2, K.Sort>}:
  %h : {K.Sorts.at(K.Sorts.snoc(X, w), _) == Some{w} : Maybe<&2, K.Sort>}
  at.new(X, w)

def len.snoc2(+X: List<&2, K.Sort>, +w: K.Sort, -n: Nat, h: {len(X) == n : Nat}) -> {len(K.Sorts.snoc(X, w)) == 1n+n : Nat}:
  %h : {len(K.Sorts.snoc(X, w)) == 1n+_ : Nat}
  len.snoc(X, w)

# X with the sorts W at its end
def snocs(W: List<&2, K.Sort>, X: List<&2, K.Sort>) -> List<&2, K.Sort>:
  match W:
    case Nil{}:
      X
    case Con{w, rest}:
      snocs(rest, K.Sorts.snoc(X, w))

# Y is X with more sorts at its end
def Ext(-X: List<&2, K.Sort>, -Y: List<&2, K.Sort>) -> Data:
  Sigma<&2, &2, List<&2, K.Sort>, W => {snocs(W, X) == Y : List<&2, K.Sort>}>

def as.old(a: Cd.Atom, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, +w: K.Sort, -v: K.Sort, h: K.As(a, kd, X, v)) -> K.As(a, kd, K.Sorts.snoc(X, w), v):
  match a:
    case Cd.Atom.loc{i}:
      at.old(X, i, w, v, h)
    case Cd.Atom.lab{_}:
      h
    case Cd.Atom.rfl{}:
      h
    case Cd.Atom.opq{}:
      h
    case Cd.Atom.nil{}:
      h
    case Cd.Atom.glo{_}:
      h
    case Cd.Atom.bad{}:
      h

def as.snocs(W: List<&2, K.Sort>, +a: Cd.Atom, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, -v: K.Sort, h: K.As(a, kd, X, v)) -> K.As(a, kd, snocs(W, X), v):
  match W:
    case Nil{}:
      h
    case Con{+w, rest}:
      as.snocs(rest, a, kd, K.Sorts.snoc(X, w), v, as.old(a, kd, X, w, v, h))

def as.ext(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, -Y: List<&2, K.Sort>, -v: K.Sort, x: Ext(X, Y), h: K.As(a, kd, X, v)) -> K.As(a, kd, Y, v):
  (W, e) = x
  %e : K.As(a, kd, _, v)
  as.snocs(W, a, kd, X, v, h)

def ext.refl(-X: List<&2, K.Sort>) -> Ext(X, X):
  ([], {==})

# X with one sort more goes on to Y
def ext.con(-X: List<&2, K.Sort>, +w: K.Sort, -Y: List<&2, K.Sort>, x: Ext(K.Sorts.snoc(X, w), Y)) -> Ext(X, Y):
  (W, e) = x
  (Con{w, W}, e)

def ext.con2(-X: List<&2, K.Sort>, +v: K.Sort, +w: K.Sort, -Y: List<&2, K.Sort>, x: Ext(K.Sorts.snoc(K.Sorts.snoc(X, v), w), Y)) -> Ext(X, Y):
  ext.con(X, v, Y, ext.con(K.Sorts.snoc(X, v), w, Y, x))

# Runs of instructions
# --------------------

# the instruction op makes the sorts Y from X
def OpS(op: Nv.Op, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -Y: List<&2, K.Sort>) -> Data:
  match op:
    case Nv.Op.open{a}:
      K.P2(K.As(a, kd, X, K.Sort.list{}), {K.Sorts.snoc(K.Sorts.snoc(X, K.Sort.term{}), K.Sort.list{}) == Y : List<&2, K.Sort>})
    case Nv.Op.con{a, b}:
      K.P3(K.As(a, kd, X, K.Sort.term{}), K.As(b, kd, X, K.Sort.list{}), {K.Sorts.snoc(X, K.Sort.list{}) == Y : List<&2, K.Sort>})
    case Nv.Op.unpair{a}:
      K.P2(K.As(a, kd, X, K.Sort.term{}), {K.Sorts.snoc(K.Sorts.snoc(K.Sorts.snoc(X, K.Sort.term{}), K.Sort.term{}), K.Sort.term{}) == Y : List<&2, K.Sort>})

# the instructions ops, the last one first, make the sorts X from X0
def Ex(ops: List<&2, Nv.Op>, -kd: List<&2, Cd.Def>, -X0: List<&2, K.Sort>, -X: List<&2, K.Sort>) -> Data:
  match ops:
    case Nil{}:
      {X0 == X : List<&2, K.Sort>}
    case Con{op, rest}:
      Sigma<&2, &2, List<&2, K.Sort>, X1 => K.P2(Ex(rest, kd, X0, X1), OpS(op, kd, X1, X))>

def kd.eq(-c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -Y: List<&2, K.Sort>, -r: K.Sort, e: {X == Y : List<&2, K.Sort>}, h: K.Kd(c, kd, Y, r)) -> K.Kd(c, kd, X, r):
  %Equal.sym(List<&2, K.Sort>, X, Y, e) : K.Kd(c, kd, _, r)
  h

# the instructions ops, then c
def ex.kd(ops: List<&2, Nv.Op>, -kd: List<&2, Cd.Def>, -X0: List<&2, K.Sort>, -X: List<&2, K.Sort>, +c: Cd.Code, -r: K.Sort, h: Ex(ops, kd, X0, X), k: K.Kd(c, kd, X, r)) ->
  K.Kd(Nv.Ops.code(ops, c), kd, X0, r):
  match ops:
    case Nil{}:
      kd.eq(c, kd, X0, X, r, h, k)
    case Con{Nv.Op.open{+a}, +rest}:
      (X1, he, ha, e) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.open{a, c}, r, he, (ha, kd.eq(c, kd, K.Sorts.snoc(K.Sorts.snoc(X1, K.Sort.term{}), K.Sort.list{}), X, r, e, k)))
    case Con{Nv.Op.con{+a, +b}, +rest}:
      (X1, he, ha, hb, e) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.con{a, b, c}, r, he, (ha, hb, kd.eq(c, kd, K.Sorts.snoc(X1, K.Sort.list{}), X, r, e, k)))
    case Con{Nv.Op.unpair{+a}, +rest}:
      (X1, he, ha, e) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.unpair{a, c}, r, he, (ha, kd.eq(c, kd, K.Sorts.snoc(K.Sorts.snoc(K.Sorts.snoc(X1, K.Sort.term{}), K.Sort.term{}), K.Sort.term{}), X, r, e, k)))

# Built lists
# -----------

def oo(o: Nv.Ops) -> List<&2, Nv.Op>:
  match o:
    case Nv.Ops{ops, _, _}:
      ops

def oa(o: Nv.Ops) -> Cd.Atom:
  match o:
    case Nv.Ops{_, a, _}:
      a

def on(o: Nv.Ops) -> Nat:
  match o:
    case Nv.Ops{_, _, n}:
      n

# the instructions of o, from X0, end in sorts that have X1 at their start, the sort
# k at the atom of o, and its length
def Tr(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sort>, -X1: List<&2, K.Sort>, -o: Nv.Ops, -k: K.Sort) -> Data:
  Sigma<&2, &2, List<&2, K.Sort>, X => K.P2(Ex(oo(o), kd, X0, X), K.P3(Ext(X1, X), K.As(oa(o), kd, X, k), {len(X) == on(o) : Nat}))>

def tr.ext2(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sort>, -X1: List<&2, K.Sort>, +v: K.Sort, +w: K.Sort, -o: Nv.Ops, -k: K.Sort,
  h: Tr(kd, X0, K.Sorts.snoc(K.Sorts.snoc(X1, v), w), o, k)) -> Tr(kd, X0, X1, o, k):
  (X, e, x, a, n) = h
  (X, e, ext.con2(X1, v, w, X, x), a, n)

def tr.ext1(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sort>, -X1: List<&2, K.Sort>, +v: K.Sort, -o: Nv.Ops, -k: K.Sort,
  h: Tr(kd, X0, K.Sorts.snoc(X1, v), o, k)) -> Tr(kd, X0, X1, o, k):
  (X, e, x, a, n) = h
  (X, e, ext.con(X1, v, X, x), a, n)

def terms.old(xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, +w: K.Sort, h: K.Terms(xs, kd, X)) -> K.Terms(xs, kd, K.Sorts.snoc(X, w)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (hx, hr) = h
      (as.old(x, kd, X, w, K.Sort.term{}, hx), terms.old(rest, kd, X, w, hr))

def tr.rebuild(xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sort>, +X: List<&2, K.Sort>, +b: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>,
  he: Ex(ops, kd, X0, X), +hn: {len(X) == n : Nat}, +hb: K.As(b, kd, X, K.Sort.list{}), hw: K.Terms(xs, kd, X)) -> Tr(kd, X0, X, Nv.Ops.rebuild(xs, b, n, ops), K.Sort.list{}):
  match xs:
    case Nil{}:
      (X, he, ext.refl(X), hb, hn)
    case Con{+x, +rest}:
      (hx, hr) = hw
      tr.ext1(kd, X0, X, K.Sort.list{}, Nv.Ops.rebuild(rest, Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}), K.Sort.list{},
        tr.rebuild(rest, kd, X0, K.Sorts.snoc(X, K.Sort.list{}), Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}, (X, he, hx, hb, {==}),
          len.snoc2(X, K.Sort.list{}, n, hn), at.new2(X, K.Sort.list{}, n, hn), terms.old(rest, kd, X, K.Sort.list{}, hr)))

# The sorts after Code.open
# -------------------------

def Xo(X: List<&2, K.Sort>) -> List<&2, K.Sort>:
  K.Sorts.snoc(K.Sorts.snoc(X, K.Sort.term{}), K.Sort.list{})

def open.n(+X: List<&2, K.Sort>, -n: Nat, h: {len(X) == n : Nat}) -> {len(Xo(X)) == 2n+n : Nat}:
  len.snoc2(K.Sorts.snoc(X, K.Sort.term{}), K.Sort.list{}, 1n+n, len.snoc2(X, K.Sort.term{}, n, h))

def open.head(+kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, +n: Nat, h: {len(X) == n : Nat}) -> K.As(Cd.Atom.loc{n}, kd, Xo(X), K.Sort.term{}):
  at.old(K.Sorts.snoc(X, K.Sort.term{}), n, K.Sort.list{}, K.Sort.term{}, at.new2(X, K.Sort.term{}, n, h))

def open.tail(-kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, -n: Nat, h: {len(X) == n : Nat}) -> K.As(Cd.Atom.loc{1n+n}, kd, Xo(X), K.Sort.list{}):
  at.new2(K.Sorts.snoc(X, K.Sort.term{}), K.Sort.list{}, 1n+n, len.snoc2(X, K.Sort.term{}, n, h))

def terms.open(+xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, h: K.Terms(xs, kd, X)) -> K.Terms(xs, kd, Xo(X)):
  terms.old(xs, kd, K.Sorts.snoc(X, K.Sort.term{}), K.Sort.list{}, terms.old(xs, kd, X, K.Sort.term{}, h))

# Parts of a list
# ---------------

def tr.trim.go(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +xs: List<&2, Cd.Atom>, +X0: List<&2, K.Sort>, +X: List<&2, K.Sort>,
  +he: Ex(ops, kd, X0, X), +hn: {len(X) == n : Nat}, +hb: K.As(e, kd, X, K.Sort.list{}), +hw: K.Terms(xs, kd, X)) -> Tr(kd, X0, X, Nv.Ops.trim.go(a, b, r, e, n, ops, xs), K.Sort.list{}):
  match a b r:
    case _ _ 0n:
      tr.rebuild(xs, kd, X0, X, e, n, ops, he, hn, hb, hw)
    case Nil{} _ 1n+_:
      tr.rebuild(xs, kd, X0, X, Cd.Atom.nil{}, n, ops, he, hn, {==}, hw)
    case Con{True{}, +a2} Nil{} 1n+ +r2:
      tr.ext2(kd, X0, X, K.Sort.term{}, K.Sort.list{}, Nv.Ops.trim.go(a2, Nil{}, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}), K.Sort.list{},
        tr.trim.go(a2, Nil{}, 1n+r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, X0, Xo(X), (X, he, hb, {==}), open.n(X, n, hn), open.tail(kd, X, n, hn),
          (open.head(kd, X, n, hn), terms.open(xs, kd, X, hw))))
    case Con{True{}, +a2} Con{_, +b2} 1n+ +r2:
      tr.ext2(kd, X0, X, K.Sort.term{}, K.Sort.list{}, Nv.Ops.trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}), K.Sort.list{},
        tr.trim.go(a2, b2, 1n+r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, X0, Xo(X), (X, he, hb, {==}), open.n(X, n, hn), open.tail(kd, X, n, hn),
          (open.head(kd, X, n, hn), terms.open(xs, kd, X, hw))))
    case Con{False{}, +a2} Nil{} 1n+ +r2:
      tr.trim.go(a2, Nil{}, 1n+r2, kd, e, n, ops, xs, X0, X, he, hn, hb, hw)
    case Con{False{}, +a2} Con{True{}, +b2} 1n+ +r2:
      tr.ext2(kd, X0, X, K.Sort.term{}, K.Sort.list{}, Nv.Ops.trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs), K.Sort.list{},
        tr.trim.go(a2, b2, r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs, X0, Xo(X), (X, he, hb, {==}), open.n(X, n, hn), open.tail(kd, X, n, hn), terms.open(xs, kd, X, hw)))
    case Con{False{}, +a2} Con{False{}, +b2} 1n+ +r2:
      tr.trim.go(a2, b2, 1n+r2, kd, e, n, ops, xs, X0, X, he, hn, hb, hw)

def tr.trim(+a: List<&2, Bool>, +b: List<&2, Bool>, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sort>, +X: List<&2, K.Sort>,
  he: Ex(ops, kd, X0, X), hn: {len(X) == n : Nat}, hb: K.As(e, kd, X, K.Sort.list{})) -> Tr(kd, X0, X, Nv.Ops.trim(a, b, e, n, ops), K.Sort.list{}):
  tr.trim.go(a, b, Nv.Mask.gone(a, b), kd, e, n, ops, Nil{}, X0, X, he, hn, hb, Unit{})

# an entry of a list is a term
def tr.entry(p: Nat, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sort>, +X: List<&2, K.Sort>,
  he: Ex(ops, kd, X0, X), +hn: {len(X) == n : Nat}, hb: K.As(e, kd, X, K.Sort.list{})) -> Tr(kd, X0, X, Nv.Ops.entry(p, e, n, ops), K.Sort.term{}):
  match p:
    case 0n:
      (Xo(X), (X, he, hb, {==}), ([K.Sort.term{}, K.Sort.list{}], {==}), open.head(kd, X, n, hn), open.n(X, n, hn))
    case 1n+ +q:
      tr.ext2(kd, X0, X, K.Sort.term{}, K.Sort.list{}, Nv.Ops.entry(q, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}), K.Sort.term{},
        tr.entry(q, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, X0, Xo(X), (X, he, hb, {==}), open.n(X, n, hn), open.tail(kd, X, n, hn)))

def tr.bind(has: Bool, +kd: List<&2, Cd.Def>, -x: Cd.Atom, -e: Cd.Atom, -n: Nat, -ops: List<&2, Nv.Op>, -X0: List<&2, K.Sort>, +X: List<&2, K.Sort>,
  he: Ex(ops, kd, X0, X), +hn: {len(X) == n : Nat}, hx: K.As(x, kd, X, K.Sort.term{}), hb: K.As(e, kd, X, K.Sort.list{})) -> Tr(kd, X0, X, Nv.Ops.bind(has, x, e, n, ops), K.Sort.list{}):
  match has:
    case True{}:
      (K.Sorts.snoc(X, K.Sort.list{}), (X, he, hx, hb, {==}), ([K.Sort.list{}], {==}), at.new2(X, K.Sort.list{}, n, hn), len.snoc2(X, K.Sort.list{}, n, hn))
    case False{}:
      (X, he, ext.refl(X), hb, hn)

# The arguments of a pair
# -----------------------

def tr.args.two(+t: Bool, +rest: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +p: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sort>, +X: List<&2, K.Sort>,
  he: Ex(ops, kd, X0, X), +h0: {len(X) == n : Nat}, hb: K.As(p, kd, X, K.Sort.list{})) -> Tr(kd, X0, X, Nv.Pend.args.ops(Con{Nv.Pend.two{t}, rest}, p, n, ops), K.Sort.list{}):
  +T = {K.Sort.term{} : K.Sort}
  +L = {K.Sort.list{} : K.Sort}
  +X1 = K.Sorts.snoc(X, T)
  +h1 = len.snoc2(X, T, n, h0)
  +X2 = K.Sorts.snoc(X1, L)
  +h2 = len.snoc2(X1, L, 1n+n, h1)
  +X3 = K.Sorts.snoc(X2, T)
  +h3 = len.snoc2(X2, T, 2n+n, h2)
  +X4 = K.Sorts.snoc(X3, T)
  +h4 = len.snoc2(X3, T, 3n+n, h3)
  +X5 = K.Sorts.snoc(X4, T)
  +h5 = len.snoc2(X4, T, 4n+n, h4)
  +X6 = K.Sorts.snoc(X5, L)
  +h6 = len.snoc2(X5, L, 5n+n, h5)
  +X7 = K.Sorts.snoc(X6, L)
  +h7 = len.snoc2(X6, L, 6n+n, h6)
  +X8 = K.Sorts.snoc(X7, L)
  +h8 = len.snoc2(X7, L, 7n+n, h7)
  (K.Sorts.snoc(X8, L),
    (X8, (X7, (X6, (X5, (X2, (X, he, hb, {==}), as.snocs([L], Cd.Atom.loc{n}, kd, X1, T, at.new2(X, T, n, h0)), {==}),
      at.new2(X4, T, 4n+n, h4), as.snocs([T, T, T], Cd.Atom.loc{1n+n}, kd, X2, L, at.new2(X1, L, 1n+n, h1)), {==}),
      {==}, at.new2(X5, L, 5n+n, h5), {==}),
      as.snocs([T, L, L], Cd.Atom.loc{3n+n}, kd, X4, T, at.new2(X3, T, 3n+n, h3)), at.new2(X6, L, 6n+n, h6), {==}),
      as.snocs([T, T, L, L, L], Cd.Atom.loc{2n+n}, kd, X3, T, at.new2(X2, T, 2n+n, h2)), at.new2(X7, L, 7n+n, h7), {==}),
    ([T, L, T, T, T, L, L, L, L], {==}), at.new2(X8, L, 8n+n, h8), len.snoc2(X8, L, 8n+n, h8))

def tr.args(ps: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +p: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sort>, +X: List<&2, K.Sort>,
  he: Ex(ops, kd, X0, X), +h0: {len(X) == n : Nat}, hb: K.As(p, kd, X, K.Sort.list{})) -> Tr(kd, X0, X, Nv.Pend.args.ops(ps, p, n, ops), K.Sort.list{}):
  match ps:
    case Nil{}:
      (X, he, ext.refl(X), hb, h0)
    case Con{Nv.Pend.two{+t}, +rest}:
      tr.args.two(t, rest, kd, p, n, ops, X0, X, he, h0, hb)
    case Con{Nv.Pend.arg{_}, _}:
      (X, he, ext.refl(X), hb, h0)
    case Con{Nv.Pend.field{_}, _}:
      (X, he, ext.refl(X), hb, h0)
    case Con{Nv.Pend.fields{_, _}, _}:
      (X, he, ext.refl(X), hb, h0)

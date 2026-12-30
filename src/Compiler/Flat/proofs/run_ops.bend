# flat: the instructions that take and build lists, and the lengths of these lists
# ==================================================================================

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mono.bend as Mo
import ./run_mask.bend as M
import ../../Code/proofs/view.bend as Cv

# Environments that grow
# ----------------------

def app.nil(X: List<&2, K.Sh>) -> {K.Shs.append(X, Nil{}) == X : List<&2, K.Sh>}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, r => Con{x, r}, K.Shs.append(rest, Nil{}), rest, app.nil(rest))

def app.assoc(X: List<&2, K.Sh>, +Y: List<&2, K.Sh>, +Z: List<&2, K.Sh>) -> {K.Shs.append(K.Shs.append(X, Y), Z) == K.Shs.append(X, K.Shs.append(Y, Z)) : List<&2, K.Sh>}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, r => Con{x, r}, K.Shs.append(K.Shs.append(rest, Y), Z), K.Shs.append(rest, K.Shs.append(Y, Z)), app.assoc(rest, Y, Z))

def len.app(X: List<&2, K.Sh>, +Y: List<&2, K.Sh>, +n: Nat, h: {K.Shs.length(X) == n : Nat}) -> {K.Shs.length(K.Shs.append(X, Y)) == Nat.add(K.Shs.length(Y), n) : Nat}:
  match X:
    case Nil{}:
      %h : {K.Shs.length(Y) == Nat.add(K.Shs.length(Y), _) : Nat}
      Equal.sym(Nat, Nat.add(K.Shs.length(Y), 0n), K.Shs.length(Y), Kt.add.zero(K.Shs.length(Y)))
    case Con{_, +rest}:
      +m = K.Shs.length(rest)
      %h : {1n+K.Shs.length(K.Shs.append(rest, Y)) == Nat.add(K.Shs.length(Y), _) : Nat}
      %Equal.sym(Nat, Nat.add(K.Shs.length(Y), 1n+m), 1n+Nat.add(K.Shs.length(Y), m), Kt.add.succ(K.Shs.length(Y), m)) : {1n+K.Shs.length(K.Shs.append(rest, Y)) == _ : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, K.Shs.length(K.Shs.append(rest, Y)), Nat.add(K.Shs.length(Y), m), len.app(rest, Y, m, {==}))

def at.old(X: List<&2, K.Sh>, i: Nat, -Y: List<&2, K.Sh>, -v: K.Sh, h: {K.Shs.at(X, i) == Some{v} : Maybe<&2, K.Sh>}) -> {K.Shs.at(K.Shs.append(X, Y), i) == Some{v} : Maybe<&2, K.Sh>}:
  match X i:
    case Nil{} +j:
      B.none.some(K.Sh, {K.Shs.at(Y, j) == Some{v} : Maybe<&2, K.Sh>}, v, h)
    case Con{_, _} 0n:
      h
    case Con{_, rest} 1n+p:
      at.old(rest, p, Y, v, h)

# the value j of those that came after the first n ones
def at.new(X: List<&2, K.Sh>, +Y: List<&2, K.Sh>, +j: Nat, +n: Nat, -v: K.Sh, hn: {K.Shs.length(X) == n : Nat}, h: {K.Shs.at(Y, j) == Some{v} : Maybe<&2, K.Sh>}) ->
  {K.Shs.at(K.Shs.append(X, Y), Nat.add(j, n)) == Some{v} : Maybe<&2, K.Sh>}:
  match X:
    case Nil{}:
      %hn : {K.Shs.at(Y, Nat.add(j, _)) == Some{v} : Maybe<&2, K.Sh>}
      %Equal.sym(Nat, Nat.add(j, 0n), j, Kt.add.zero(j)) : {K.Shs.at(Y, _) == Some{v} : Maybe<&2, K.Sh>}
      h
    case Con{+x, +rest}:
      +m = K.Shs.length(rest)
      %hn : {K.Shs.at(Con{x, K.Shs.append(rest, Y)}, Nat.add(j, _)) == Some{v} : Maybe<&2, K.Sh>}
      %Equal.sym(Nat, Nat.add(j, 1n+m), 1n+Nat.add(j, m), Kt.add.succ(j, m)) : {K.Shs.at(Con{x, K.Shs.append(rest, Y)}, _) == Some{v} : Maybe<&2, K.Sh>}
      at.new(rest, Y, j, m, v, {==}, h)

# Atoms
# -----

# the shape of the atom a is s
def As(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -s: K.Sh) -> Data:
  {K.Atom.sh(a, kd, X) == Some{s} : Maybe<&2, K.Sh>}

# it says all that w says
def Sees(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -w: K.Sh) -> Data:
  Sigma<&2, &2, K.Sh, s => K.P2(As(a, kd, X, s), L.Le(w, s))>

# Y is X with more shapes at its end
def Ext(-X: List<&2, K.Sh>, -Y: List<&2, K.Sh>) -> Data:
  Sigma<&2, &2, List<&2, K.Sh>, Z => {K.Shs.append(X, Z) == Y : List<&2, K.Sh>}>

def ext.refl(+X: List<&2, K.Sh>) -> Ext(X, X):
  (Nil{}, app.nil(X))

def ext.app(+X: List<&2, K.Sh>, +V: List<&2, K.Sh>, -Y: List<&2, K.Sh>, x: Ext(K.Shs.append(X, V), Y)) -> Ext(X, Y):
  (+Z, e) = x
  (K.Shs.append(V, Z), (%app.assoc(X, V, Z) : {_ == Y : List<&2, K.Sh>}; e))

def as.app(a: Cd.Atom, -kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -s: K.Sh, h: As(a, kd, X, s)) -> As(a, kd, K.Shs.append(X, Y), s):
  Cv.atom.at.f(0n, Data, a,
    it => As(it, kd, K.Shs.append(X, Y), s),
    it => As(it, kd, X, s),
    it => result => @h: As(it, kd, X, s) -> result,
    _ => h => h, {==},
    i => h => at.old(X, i, Y, s, h))(h)

def as.ext(+a: Cd.Atom, -kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -s: K.Sh, x: Ext(X, Y), h: As(a, kd, X, s)) -> As(a, kd, Y, s):
  (Z, e) = x
  %e : As(a, kd, _, s)
  as.app(a, kd, X, Z, s, h)

def sees.ext(+a: Cd.Atom, -kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -w: K.Sh, x: Ext(X, Y), h: Sees(a, kd, X, w)) -> Sees(a, kd, Y, w):
  (s, (e, l)) = h
  (s, (as.ext(a, kd, X, Y, s, x, e), l))

# the value of a term has a shape
def term.some(s: Maybe<&2, K.Sh>, h: K.True(K.Sh.is_term(s))) -> Sigma<&2, &2, K.Sh, x => K.P2({s == Some{x} : Maybe<&2, K.Sh>}, K.True(K.Sh.is_term(Some{x})))>:
  match s:
    case Some{+x}:
      (x, ({==}, h))
    case None{}:
      B.ff(Sigma<&2, &2, K.Sh, x => K.P2({None{} == Some{x} : Maybe<&2, K.Sh>}, K.True(K.Sh.is_term(Some{x})))>, h)

def got(s: Maybe<&2, K.Sh>) -> K.Sh:
  match s:
    case Some{x}:
      x
    case None{}:
      K.Sh.term{}

def got.is(s: Maybe<&2, K.Sh>, h: K.True(K.Sh.is_term(s))) -> {s == Some{got(s)} : Maybe<&2, K.Sh>}:
  match s:
    case Some{_}:
      {==}
    case None{}:
      B.ff({None{} == Some{K.Sh.term{}} : Maybe<&2, K.Sh>}, h)

def got.term(s: Maybe<&2, K.Sh>, h: K.True(K.Sh.is_term(s))) -> K.True(K.Sh.is_term(Some{got(s)})):
  match s:
    case Some{_}:
      h
    case None{}:
      {==}

def term.of(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -s: K.Sh, e: As(a, kd, X, s), h: K.True(K.Sh.is_term(Some{s}))) -> K.True(K.Sh.is_term(K.Atom.sh(a, kd, X))):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{s}, e) : K.True(K.Sh.is_term(_))
  h

def term.app.of(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, h: Sigma<&2, &2, K.Sh, x => K.P2(As(a, kd, X, x), K.True(K.Sh.is_term(Some{x})))>) ->
  K.True(K.Sh.is_term(K.Atom.sh(a, kd, K.Shs.append(X, Y)))):
  (s, (e, t)) = h
  term.of(a, kd, K.Shs.append(X, Y), s, as.app(a, kd, X, Y, s, e), t)

def term.app(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, h: K.True(K.Sh.is_term(K.Atom.sh(a, kd, X)))) -> K.True(K.Sh.is_term(K.Atom.sh(a, kd, K.Shs.append(X, Y)))):
  term.app.of(a, kd, X, Y, term.some(K.Atom.sh(a, kd, X), h))

def terms.app(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +Y: List<&2, K.Sh>, +h: K.True(K.Atoms.are_terms(as, kd, X))) -> K.True(K.Atoms.are_terms(as, kd, K.Shs.append(X, Y))):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      B.and.i(K.Sh.is_term(K.Atom.sh(a, kd, K.Shs.append(X, Y))), K.Atoms.are_terms(rest, kd, K.Shs.append(X, Y)),
        term.app(a, kd, X, Y, B.and.l(K.Sh.is_term(K.Atom.sh(a, kd, X)), K.Atoms.are_terms(rest, kd, X), h)), terms.app(rest, kd, X, Y, B.and.r(K.Sh.is_term(K.Atom.sh(a, kd, X)), K.Atoms.are_terms(rest, kd, X), h)))

# Runs of instructions
# --------------------

# after the instruction op, the environment of the shapes X has the shapes Y
def OpS(op: Nv.Op, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -Y: List<&2, K.Sh>) -> Data:
  match op:
    case Nv.Op.open{a}:
      Sigma<&2, &2, Nat, n => K.P2(As(a, kd, X, K.Sh.list{n}), {K.Shs.append(X, [K.Sh.term{}, K.Sh.list{Ps.Nat.less(n)}]) == Y : List<&2, K.Sh>})>
    case Nv.Op.con{a, b}:
      Sigma<&2, &2, K.Sh, x => Sigma<&2, &2, K.Sh, y => K.P2(K.P2(As(a, kd, X, x), K.True(K.Sh.is_term(Some{x}))), K.P3(As(b, kd, X, y), K.True(K.Sh.is_list(Some{y})), {K.Shs.append(X, [K.Sh.con{x, y}]) == Y : List<&2, K.Sh>}))>>
    case Nv.Op.unpair{a}:
      K.P2(As(a, kd, X, K.Sh.term{}), {K.Shs.append(X, K.Shs.terms(3n)) == Y : List<&2, K.Sh>})

# the same for the instructions ops, the last one first, from the shapes X0 on
def Ex(ops: List<&2, Nv.Op>, -kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, -X: List<&2, K.Sh>) -> Data:
  match ops:
    case Nil{}:
      {X0 == X : List<&2, K.Sh>}
    case Con{op, rest}:
      Sigma<&2, &2, List<&2, K.Sh>, X1 => K.P2(Ex(rest, kd, X0, X1), OpS(op, kd, X1, X))>

def kd.eq(-c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -g: Bool, e: {X == Y : List<&2, K.Sh>}, h: K.Kd(c, kd, Y, g)) -> K.Kd(c, kd, X, g):
  %Equal.sym(List<&2, K.Sh>, X, Y, e) : K.Kd(c, kd, _, g)
  h

def open.kd(-a: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -g: Bool, -n: Nat, ha: As(a, kd, X, K.Sh.list{n}), e: {K.Shs.append(X, [K.Sh.term{}, K.Sh.list{Ps.Nat.less(n)}]) == Y : List<&2, K.Sh>},
  k: K.Kd(c, kd, Y, g)) -> K.Kd(Cd.Code.open{a, c}, kd, X, g):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{K.Sh.list{n}}, ha) : K.Open(_, vs => K.Kd(c, kd, K.Shs.append(X, vs), g))
  kd.eq(c, kd, K.Shs.append(X, [K.Sh.term{}, K.Sh.list{Ps.Nat.less(n)}]), Y, g, e, k)

def con.kd(-a: Cd.Atom, -b: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -g: Bool, -x: K.Sh, -y: K.Sh, ha: As(a, kd, X, x), ta: K.True(K.Sh.is_term(Some{x})), hb: As(b, kd, X, y), tb: K.True(K.Sh.is_list(Some{y})),
  e: {K.Shs.append(X, [K.Sh.con{x, y}]) == Y : List<&2, K.Sh>}, k: K.Kd(c, kd, Y, g)) -> K.Kd(Cd.Code.con{a, b, c}, kd, X, g):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{x}, ha) : K.Made(_, K.Atom.sh(b, kd, X), s => K.Kd(c, kd, K.Shs.append(X, [s]), g))
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(b, kd, X), Some{y}, hb) : K.Made(Some{x}, _, s => K.Kd(c, kd, K.Shs.append(X, [s]), g))
  (ta, (tb, kd.eq(c, kd, K.Shs.append(X, [K.Sh.con{x, y}]), Y, g, e, k)))

def unpair.kd(-a: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -g: Bool, ha: As(a, kd, X, K.Sh.term{}), e: {K.Shs.append(X, K.Shs.terms(3n)) == Y : List<&2, K.Sh>}, k: K.Kd(c, kd, Y, g)) -> K.Kd(Cd.Code.unpair{a, c}, kd, X, g):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{K.Sh.term{}}, ha) : K.Apart(_, K.Kd(c, kd, K.Shs.append(X, K.Shs.terms(3n)), g))
  kd.eq(c, kd, K.Shs.append(X, K.Shs.terms(3n)), Y, g, e, k)

# the instructions ops, then c
def ex.kd(ops: List<&2, Nv.Op>, -kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, -X: List<&2, K.Sh>, +c: Cd.Code, -g: Bool, h: Ex(ops, kd, X0, X), k: K.Kd(c, kd, X, g)) -> K.Kd(Nv.Ops.code(ops, c), kd, X0, g):
  match ops:
    case Nil{}:
      kd.eq(c, kd, X0, X, g, h, k)
    case Con{Nv.Op.open{+a}, +rest}:
      (X1, (he, (n, (ha, e)))) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.open{a, c}, g, he, open.kd(a, c, kd, X1, X, g, n, ha, e, k))
    case Con{Nv.Op.con{+a, +b}, +rest}:
      (X1, (he, (x, (y, ((ha, ta), (hb, (tb, e))))))) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.con{a, b, c}, g, he, con.kd(a, b, c, kd, X1, X, g, x, y, ha, ta, hb, tb, e, k))
    case Con{Nv.Op.unpair{+a}, +rest}:
      (X1, (he, (ha, e))) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.unpair{a, c}, g, he, unpair.kd(a, c, kd, X1, X, g, ha, e, k))

# What instructions give
# ----------------------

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

# the instructions of o, from X0 on, give shapes that have X1 at their start; the atom of o
# says all that w says; and o counts the levels
def Tr(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, -X1: List<&2, K.Sh>, -o: Nv.Ops, -w: K.Sh) -> Data:
  Sigma<&2, &2, List<&2, K.Sh>, X => K.P4(Ex(oo(o), kd, X0, X), Ext(X1, X), Sees(oa(o), kd, X, w), {K.Shs.length(X) == on(o) : Nat})>

def tr.ext(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, +X1: List<&2, K.Sh>, +V: List<&2, K.Sh>, -o: Nv.Ops, -w: K.Sh, h: Tr(kd, X0, K.Shs.append(X1, V), o, w)) -> Tr(kd, X0, X1, o, w):
  (X, (e, (x, r))) = h
  (X, (e, (ext.app(X1, V, X, x), r)))

# Built lists
# -----------

# the length of a list of m values once the values xs are in front of it
def acc(xs: List<&2, Cd.Atom>, m: Nat) -> Nat:
  match xs:
    case Nil{}:
      m
    case Con{_, rest}:
      acc(rest, 1n+m)

def tr.rebuild(xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, +b: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +y: K.Sh, +m: Nat,
  he: Ex(ops, kd, X0, X), +hn: {K.Shs.length(X) == n : Nat}, +hb: As(b, kd, X, y), +hy: L.Le(K.Sh.list{m}, y), +hw: K.True(K.Atoms.are_terms(xs, kd, X))) -> Tr(kd, X0, X, Nv.Ops.rebuild(xs, b, n, ops), K.Sh.list{acc(xs, m)}):
  match xs:
    case Nil{}:
      (X, (he, (ext.refl(X), ((y, (hb, hy)), hn))))
    case Con{+x, +rest}:
      +t = K.Atoms.are_terms(rest, kd, X)
      +s = got(K.Atom.sh(x, kd, X))
      +hx = {B.and.l(K.Sh.is_term(K.Atom.sh(x, kd, X)), t, hw) : K.True(K.Sh.is_term(K.Atom.sh(x, kd, X)))}
      +ts = {got.term(K.Atom.sh(x, kd, X), hx) : K.True(K.Sh.is_term(Some{s}))}
      +V = {[K.Sh.con{s, y}] : List<&2, K.Sh>}
      tr.ext(kd, X0, X, V, Nv.Ops.rebuild(rest, Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}), K.Sh.list{acc(rest, 1n+m)},
        tr.rebuild(rest, kd, X0, K.Shs.append(X, V), Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}, K.Sh.con{s, y}, 1n+m,
          (X, (he, (s, (y, ((got.is(K.Atom.sh(x, kd, X), hx), ts), (hb, (L.list.le(Some{K.Sh.list{m}}, Some{y}, hy, {==}), {==}))))))), len.app(X, V, n, hn), at.new(X, V, 0n, n, K.Sh.con{s, y}, hn, {==}), (ts, hy),
          terms.app(rest, kd, X, V, B.and.r(K.Sh.is_term(K.Atom.sh(x, kd, X)), t, hw))))

# Parts of a list
# ---------------

# the shapes after Code.open of a list of k values or more
def Xo(k: Nat) -> List<&2, K.Sh>:
  [K.Sh.term{}, K.Sh.list{Ps.Nat.less(k)}]

def open.ex(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, -e: Cd.Atom, -ops: List<&2, Nv.Op>, +k: Nat, he: Ex(ops, kd, X0, X), hb: As(e, kd, X, K.Sh.list{k})) -> Ex(Con{Nv.Op.open{e}, ops}, kd, X0, K.Shs.append(X, Xo(k))):
  (X, (he, (k, (hb, {==}))))

def head.term(+kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +n: Nat, +k: Nat, hn: {K.Shs.length(X) == n : Nat}) -> K.True(K.Sh.is_term(K.Atom.sh(Cd.Atom.loc{n}, kd, K.Shs.append(X, Xo(k))))):
  term.of(Cd.Atom.loc{n}, kd, K.Shs.append(X, Xo(k)), K.Sh.term{}, at.new(X, Xo(k), 0n, n, K.Sh.term{}, hn, {==}), {==})

def tr.trim.go(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +xs: List<&2, Cd.Atom>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, +k: Nat,
  +he: Ex(ops, kd, X0, X), +hn: {K.Shs.length(X) == n : Nat}, +hb: As(e, kd, X, K.Sh.list{k}), +hk: W.Le(M.count(Nv.Mask.or(a, b)), k), +hw: K.True(K.Atoms.are_terms(xs, kd, X))) ->
  Tr(kd, X0, X, Nv.Ops.trim.go(a, b, r, e, n, ops, xs), K.Sh.list{acc(xs, M.count(a))}):
  match a b r:
    case +a0 +b0 0n:
      tr.rebuild(xs, kd, X0, X, e, n, ops, K.Sh.list{k}, M.count(a0), he, hn, hb, W.le.trans(M.count(a0), M.count(Nv.Mask.or(a0, b0)), k, M.count.or(a0, b0), hk), hw)
    case Nil{} _ 1n+_:
      tr.rebuild(xs, kd, X0, X, Cd.Atom.nil{}, n, ops, K.Sh.nil{}, 0n, he, hn, {==}, {==}, hw)
    case Con{True{}, +a2} Nil{} 1n+(+r2):
      +V = Xo(k)
      tr.ext(kd, X0, X, V, Nv.Ops.trim.go(a2, Nil{}, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}), K.Sh.list{acc(xs, 1n+M.count(a2))},
        tr.trim.go(a2, Nil{}, 1n+r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, X0, K.Shs.append(X, V), Ps.Nat.less(k), open.ex(kd, X0, X, e, ops, k, he, hb), len.app(X, V, n, hn),
          at.new(X, V, 1n, n, K.Sh.list{Ps.Nat.less(k)}, hn, {==}), (%Equal.sym(List<&2, Bool>, Nv.Mask.or(a2, Nil{}), a2, M.or.nil(a2)) : W.Le(M.count(_), Ps.Nat.less(k)); Mo.less.le(1n+M.count(a2), k, hk)),
          B.and.i(K.Sh.is_term(K.Atom.sh(Cd.Atom.loc{n}, kd, K.Shs.append(X, V))), K.Atoms.are_terms(xs, kd, K.Shs.append(X, V)), head.term(kd, X, n, k, hn), terms.app(xs, kd, X, V, hw))))
    case Con{True{}, +a2} Con{_, +b2} 1n+(+r2):
      +V = Xo(k)
      tr.ext(kd, X0, X, V, Nv.Ops.trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}), K.Sh.list{acc(xs, 1n+M.count(a2))},
        tr.trim.go(a2, b2, 1n+r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, X0, K.Shs.append(X, V), Ps.Nat.less(k), open.ex(kd, X0, X, e, ops, k, he, hb), len.app(X, V, n, hn),
          at.new(X, V, 1n, n, K.Sh.list{Ps.Nat.less(k)}, hn, {==}), Mo.less.le(1n+M.count(Nv.Mask.or(a2, b2)), k, hk),
          B.and.i(K.Sh.is_term(K.Atom.sh(Cd.Atom.loc{n}, kd, K.Shs.append(X, V))), K.Atoms.are_terms(xs, kd, K.Shs.append(X, V)), head.term(kd, X, n, k, hn), terms.app(xs, kd, X, V, hw))))
    case Con{False{}, +a2} Nil{} 1n+(+r2):
      tr.trim.go(a2, Nil{}, 1n+r2, kd, e, n, ops, xs, X0, X, k, he, hn, hb, (%Equal.sym(List<&2, Bool>, Nv.Mask.or(a2, Nil{}), a2, M.or.nil(a2)) : W.Le(M.count(_), k); hk), hw)
    case Con{False{}, +a2} Con{True{}, +b2} 1n+(+r2):
      +V = Xo(k)
      tr.ext(kd, X0, X, V, Nv.Ops.trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs), K.Sh.list{acc(xs, M.count(a2))},
        tr.trim.go(a2, b2, r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs, X0, K.Shs.append(X, V), Ps.Nat.less(k), open.ex(kd, X0, X, e, ops, k, he, hb), len.app(X, V, n, hn),
          at.new(X, V, 1n, n, K.Sh.list{Ps.Nat.less(k)}, hn, {==}), Mo.less.le(1n+M.count(Nv.Mask.or(a2, b2)), k, hk), terms.app(xs, kd, X, V, hw)))
    case Con{False{}, +a2} Con{False{}, +b2} 1n+(+r2):
      tr.trim.go(a2, b2, 1n+r2, kd, e, n, ops, xs, X0, X, k, he, hn, hb, hk, hw)

# LEMMA: the part a of the list e, which has the variables of a and of b
def tr.trim(a: List<&2, Bool>, b: List<&2, Bool>, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>,
  he: Ex(ops, kd, X0, X), hn: {K.Shs.length(X) == n : Nat}, hb: As(e, kd, X, M.Wk(Nv.Mask.or(a, b)))) -> Tr(kd, X0, X, Nv.Ops.trim(a, b, e, n, ops), M.Wk(a)):
  match a b:
    case Nil{} Nil{}:
      (X, (he, (ext.refl(X), ((K.Sh.nil{}, (hb, Unit{})), hn))))
    case Nil{} Con{_, _}:
      (X, (he, (ext.refl(X), ((K.Sh.nil{}, ({==}, Unit{})), hn))))
    case Con{+x, +a2} Nil{}:
      tr.trim.go(Con{x, a2}, Nil{}, Nv.Mask.gone(Con{x, a2}, Nil{}), kd, e, n, ops, Nil{}, X0, X, M.count(Con{x, a2}), he, hn, hb, W.le.refl(M.count(Con{x, a2})), {==})
    case Con{+x, +a2} Con{+y, +b2}:
      tr.trim.go(Con{x, a2}, Con{y, b2}, Nv.Mask.gone(Con{x, a2}, Con{y, b2}), kd, e, n, ops, Nil{}, X0, X, M.count(Nv.Mask.or(Con{x, a2}, Con{y, b2})), he, hn, hb, W.le.refl(M.count(Nv.Mask.or(Con{x, a2}, Con{y, b2}))), {==})

# an entry of a list is the value of a term
def tr.entry(p: Nat, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, +k: Nat,
  he: Ex(ops, kd, X0, X), +hn: {K.Shs.length(X) == n : Nat}, hb: As(e, kd, X, K.Sh.list{k})) -> Tr(kd, X0, X, Nv.Ops.entry(p, e, n, ops), K.Sh.term{}):
  match p:
    case 0n:
      (K.Shs.append(X, Xo(k)), (open.ex(kd, X0, X, e, ops, k, he, hb), ((Xo(k), {==}), ((K.Sh.term{}, (at.new(X, Xo(k), 0n, n, K.Sh.term{}, hn, {==}), Unit{})), len.app(X, Xo(k), n, hn)))))
    case 1n+(+q):
      +V = Xo(k)
      tr.ext(kd, X0, X, V, Nv.Ops.entry(q, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}), K.Sh.term{},
        tr.entry(q, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, X0, K.Shs.append(X, V), Ps.Nat.less(k), open.ex(kd, X0, X, e, ops, k, he, hb), len.app(X, V, n, hn), at.new(X, V, 1n, n, K.Sh.list{Ps.Nat.less(k)}, hn, {==})))

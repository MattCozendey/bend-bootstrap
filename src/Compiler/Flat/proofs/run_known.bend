# flat: lists that a code knows in full
# =====================================
#
# In the case tree of a def that is no function, each argument is a variable that no binder
# has: its value is the thunk that is stuck, a constant. So the code knows its lists in full,
# and nothing comes after a test of such a value. Here is what the instructions of
# run_ops.bend do with these lists.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_kit.bend as B
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mask.bend as M
import ./run_ops.bend as O

# the list of n values that are stuck
def Fs(n: Nat) -> K.Sh:
  match n:
    case 0n:
      K.Sh.nil{}
    case 1n+p:
      K.Sh.con{K.Sh.bad{}, Fs(p)}

def fs.list(n: Nat) -> K.True(K.Sh.is_list(Some{Fs(n)})):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def list.fs(n: Nat) -> L.Le(K.Sh.list{n}, Fs(n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      ({==}, list.fs(p))

# it says all that is known of the list of the variables m
def wk.fs(m: List<&2, Bool>) -> L.Le(M.Wk(m), Fs(M.count(m))):
  match m:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      list.fs(M.count(Con{b, rest}))

# Runs of instructions
# --------------------

def OpK(op: Nv.Op, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -Y: List<&2, K.Sh>) -> Data:
  match op:
    case Nv.Op.open{a}:
      Sigma<&2, &2, K.Sh, x => Sigma<&2, &2, K.Sh, y => K.P2(O.As(a, kd, X, K.Sh.con{x, y}), {K.Shs.append(X, [x, y]) == Y : List<&2, K.Sh>})>>
    case Nv.Op.con{a, b}:
      Sigma<&2, &2, K.Sh, x => Sigma<&2, &2, K.Sh, y => K.P2(K.P2(O.As(a, kd, X, x), K.True(K.Sh.is_term(Some{x}))), K.P3(O.As(b, kd, X, y), K.True(K.Sh.is_list(Some{y})), {K.Shs.append(X, [K.Sh.con{x, y}]) == Y : List<&2, K.Sh>}))>>
    case Nv.Op.unpair{_}:
      Empty

def Ex(ops: List<&2, Nv.Op>, -kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, -X: List<&2, K.Sh>) -> Data:
  match ops:
    case Nil{}:
      {X0 == X : List<&2, K.Sh>}
    case Con{op, rest}:
      Sigma<&2, &2, List<&2, K.Sh>, X1 => K.P2(Ex(rest, kd, X0, X1), OpK(op, kd, X1, X))>

def open.kd(-a: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, -g: Bool, -x: K.Sh, -y: K.Sh, ha: O.As(a, kd, X, K.Sh.con{x, y}), e: {K.Shs.append(X, [x, y]) == Y : List<&2, K.Sh>}, k: K.Kd(c, kd, Y, g)) ->
  K.Kd(Cd.Code.open{a, c}, kd, X, g):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{K.Sh.con{x, y}}, ha) : K.Open(_, vs => K.Kd(c, kd, K.Shs.append(X, vs), g))
  O.kd.eq(c, kd, K.Shs.append(X, [x, y]), Y, g, e, k)

def ex.kd(ops: List<&2, Nv.Op>, -kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, -X: List<&2, K.Sh>, +c: Cd.Code, -g: Bool, h: Ex(ops, kd, X0, X), k: K.Kd(c, kd, X, g)) -> K.Kd(Nv.Ops.code(ops, c), kd, X0, g):
  match ops:
    case Nil{}:
      O.kd.eq(c, kd, X0, X, g, h, k)
    case Con{Nv.Op.open{+a}, +rest}:
      (X1, (he, (x, (y, (ha, e))))) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.open{a, c}, g, he, open.kd(a, c, kd, X1, X, g, x, y, ha, e, k))
    case Con{Nv.Op.con{+a, +b}, +rest}:
      (X1, (he, (x, (y, ((ha, ta), (hb, (tb, e))))))) = h
      ex.kd(rest, kd, X0, X1, Cd.Code.con{a, b, c}, g, he, O.con.kd(a, b, c, kd, X1, X, g, x, y, ha, ta, hb, tb, e, k))
    case Con{Nv.Op.unpair{+a}, +rest}:
      (_, (_, no)) = h
      Empty.absurd(K.Kd(Nv.Ops.code(rest, Cd.Code.unpair{a, c}), kd, X0, g), no)

# the instructions of o, from X0 on, give shapes that have X1 at their start, and the atom of
# o is z
def Tr(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, -X1: List<&2, K.Sh>, -o: Nv.Ops, -z: K.Sh) -> Data:
  Sigma<&2, &2, List<&2, K.Sh>, X => K.P4(Ex(O.oo(o), kd, X0, X), O.Ext(X1, X), O.As(O.oa(o), kd, X, z), {K.Shs.length(X) == O.on(o) : Nat})>

def tr.ext(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, +X1: List<&2, K.Sh>, +V: List<&2, K.Sh>, -o: Nv.Ops, -z: K.Sh, h: Tr(kd, X0, K.Shs.append(X1, V), o, z)) -> Tr(kd, X0, X1, o, z):
  (X, (e, (x, r))) = h
  (X, (e, (O.ext.app(X1, V, X, x), r)))

# Built lists
# -----------

def Bads(xs: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(O.As(x, kd, X, K.Sh.bad{}), Bads(rest, kd, X))

def bads.app(xs: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, h: Bads(xs, kd, X)) -> Bads(xs, kd, K.Shs.append(X, Y)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      (a, r) = h
      (O.as.app(x, kd, X, Y, K.Sh.bad{}, a), bads.app(rest, kd, X, Y, r))

def tr.rebuild(xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, +b: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +m: Nat,
  he: Ex(ops, kd, X0, X), +hn: {K.Shs.length(X) == n : Nat}, hb: O.As(b, kd, X, Fs(m)), hw: Bads(xs, kd, X)) -> Tr(kd, X0, X, Nv.Ops.rebuild(xs, b, n, ops), Fs(O.acc(xs, m))):
  match xs:
    case Nil{}:
      (X, (he, (O.ext.refl(X), (hb, hn))))
    case Con{+x, +rest}:
      (hx, hr) = hw
      +V = {[Fs(1n+m)] : List<&2, K.Sh>}
      tr.ext(kd, X0, X, V, Nv.Ops.rebuild(rest, Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}), Fs(O.acc(rest, 1n+m)),
        tr.rebuild(rest, kd, X0, K.Shs.append(X, V), Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}, 1n+m, (X, (he, (K.Sh.bad{}, (Fs(m), ((hx, {==}), (hb, (fs.list(m), {==}))))))),
          O.len.app(X, V, n, hn), O.at.new(X, V, 0n, n, Fs(1n+m), hn, {==}), bads.app(rest, kd, X, V, hr)))

# Parts of a list
# ---------------

# the shapes after Code.open of a list of 1 + m values
def Xo(m: Nat) -> List<&2, K.Sh>:
  [K.Sh.bad{}, Fs(m)]

def open.ex(-kd: List<&2, Cd.Def>, -X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, -e: Cd.Atom, -ops: List<&2, Nv.Op>, +m: Nat, he: Ex(ops, kd, X0, X), hb: O.As(e, kd, X, Fs(1n+m))) -> Ex(Con{Nv.Op.open{e}, ops}, kd, X0, K.Shs.append(X, Xo(m))):
  (X, (he, (K.Sh.bad{}, (Fs(m), (hb, {==})))))

# nothing of b is to go
def gone.none(a: List<&2, Bool>, b: List<&2, Bool>, e: {Nv.Mask.gone(a, b) == 0n : Nat}) -> {M.count(Nv.Mask.or(a, b)) == M.count(a) : Nat}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      L.nat.no({M.count(Con{y, ys}) == 0n : Nat}, 0n, e)
    case Con{_, _} Nil{}:
      {==}
    case Con{False{}, +xs} Con{True{}, +ys}:
      L.nat.no({1n+M.count(Nv.Mask.or(xs, ys)) == M.count(xs) : Nat}, Nv.Mask.gone(xs, ys), e)
    case Con{False{}, xs} Con{False{}, ys}:
      gone.none(xs, ys, e)
    case Con{True{}, +xs} Con{_, +ys}:
      Equal.cong(Nat, Nat, n => 1n+n, M.count(Nv.Mask.or(xs, ys)), M.count(xs), gone.none(xs, ys, e))

def pred(+m: Nat, +n: Nat, e: {1n+m == 1n+n : Nat}) -> {m == n : Nat}:
  Equal.cong(Nat, Nat, x => Ps.Nat.less(x), 1n+m, 1n+n, e)

def zero.no(-G: Type, +n: Nat, e: {0n == 1n+n : Nat}) -> G:
  L.nat.no(G, n, Equal.sym(Nat, 0n, 1n+n, e))

def tr.trim.go(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +xs: List<&2, Cd.Atom>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, er: {Nv.Mask.gone(a, b) == r : Nat},
  +he: Ex(ops, kd, X0, X), +hn: {K.Shs.length(X) == n : Nat}, +hb: O.As(e, kd, X, Fs(M.count(Nv.Mask.or(a, b)))), +hw: Bads(xs, kd, X)) -> Tr(kd, X0, X, Nv.Ops.trim.go(a, b, r, e, n, ops, xs), Fs(O.acc(xs, M.count(a)))):
  match a b r:
    case +a0 +b0 0n:
      tr.rebuild(xs, kd, X0, X, e, n, ops, M.count(a0), he, hn, (%gone.none(a0, b0, er) : O.As(e, kd, X, Fs(_)); hb), hw)
    case Nil{} _ 1n+_:
      tr.rebuild(xs, kd, X0, X, Cd.Atom.nil{}, n, ops, 0n, he, hn, {==}, hw)
    case Con{True{}, +a2} Nil{} 1n+(+r2):
      zero.no(Tr(kd, X0, X, Nv.Ops.trim.go(Con{True{}, a2}, Nil{}, 1n+r2, e, n, ops, xs), Fs(O.acc(xs, 1n+M.count(a2)))), r2, er)
    case Con{True{}, +a2} Con{_, +b2} 1n+(+r2):
      +m = M.count(Nv.Mask.or(a2, b2))
      +V = Xo(m)
      tr.ext(kd, X0, X, V, Nv.Ops.trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}), Fs(O.acc(xs, 1n+M.count(a2))),
        tr.trim.go(a2, b2, 1n+r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, X0, K.Shs.append(X, V), er, open.ex(kd, X0, X, e, ops, m, he, hb), O.len.app(X, V, n, hn),
          O.at.new(X, V, 1n, n, Fs(m), hn, {==}), (O.at.new(X, V, 0n, n, K.Sh.bad{}, hn, {==}), bads.app(xs, kd, X, V, hw))))
    case Con{False{}, +a2} Nil{} 1n+(+r2):
      zero.no(Tr(kd, X0, X, Nv.Ops.trim.go(Con{False{}, a2}, Nil{}, 1n+r2, e, n, ops, xs), Fs(O.acc(xs, M.count(a2)))), r2, er)
    case Con{False{}, +a2} Con{True{}, +b2} 1n+(+r2):
      +m = M.count(Nv.Mask.or(a2, b2))
      +V = Xo(m)
      tr.ext(kd, X0, X, V, Nv.Ops.trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs), Fs(O.acc(xs, M.count(a2))),
        tr.trim.go(a2, b2, r2, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs, X0, K.Shs.append(X, V), pred(Nv.Mask.gone(a2, b2), r2, er), open.ex(kd, X0, X, e, ops, m, he, hb), O.len.app(X, V, n, hn),
          O.at.new(X, V, 1n, n, Fs(m), hn, {==}), bads.app(xs, kd, X, V, hw)))
    case Con{False{}, +a2} Con{False{}, +b2} 1n+(+r2):
      tr.trim.go(a2, b2, 1n+r2, kd, e, n, ops, xs, X0, X, er, he, hn, hb, hw)

# LEMMA: the part a of the list e, which has the variables of a and of b
def tr.trim(+a: List<&2, Bool>, +b: List<&2, Bool>, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>,
  he: Ex(ops, kd, X0, X), hn: {K.Shs.length(X) == n : Nat}, hb: O.As(e, kd, X, Fs(M.count(Nv.Mask.or(a, b))))) -> Tr(kd, X0, X, Nv.Ops.trim(a, b, e, n, ops), Fs(M.count(a))):
  tr.trim.go(a, b, Nv.Mask.gone(a, b), kd, e, n, ops, Nil{}, X0, X, {==}, he, hn, hb, Unit{})

# an entry of the list of m values
def tr.entry(p: Nat, m: Nat, +kd: List<&2, Cd.Def>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>, lt: K.True(Nat.is_lt(p, m)),
  he: Ex(ops, kd, X0, X), +hn: {K.Shs.length(X) == n : Nat}, hb: O.As(e, kd, X, Fs(m))) -> Tr(kd, X0, X, Nv.Ops.entry(p, e, n, ops), K.Sh.bad{}):
  match p m:
    case 0n 0n:
      B.ff(Tr(kd, X0, X, Nv.Ops.entry(0n, e, n, ops), K.Sh.bad{}), lt)
    case 1n+(+q) 0n:
      B.ff(Tr(kd, X0, X, Nv.Ops.entry(1n+q, e, n, ops), K.Sh.bad{}), lt)
    case 0n 1n+(+j):
      (K.Shs.append(X, Xo(j)), (open.ex(kd, X0, X, e, ops, j, he, hb), ((Xo(j), {==}), (O.at.new(X, Xo(j), 0n, n, K.Sh.bad{}, hn, {==}), O.len.app(X, Xo(j), n, hn)))))
    case 1n+(+q) 1n+(+j):
      +V = Xo(j)
      tr.ext(kd, X0, X, V, Nv.Ops.entry(q, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}), K.Sh.bad{},
        tr.entry(q, j, kd, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, X0, K.Shs.append(X, V), lt, open.ex(kd, X0, X, e, ops, j, he, hb), O.len.app(X, V, n, hn), O.at.new(X, V, 1n, n, Fs(j), hn, {==})))

# the list of the variables s and i has the entry of i
def rank.lt(s: List<&2, Bool>, i: Nat) -> K.True(Nat.is_lt(Nv.Mask.rank(s, i), M.count(Nv.Mask.or(s, Nv.Mask.one(i))))):
  match s i:
    case Nil{} +j:
      %Equal.sym(Nat, M.count(Nv.Mask.one(j)), 1n, M.one.count(j)) : K.True(Nat.is_lt(0n, _))
      {==}
    case Con{True{}, _} 0n:
      {==}
    case Con{False{}, _} 0n:
      {==}
    case Con{True{}, rest} 1n+p:
      rank.lt(rest, p)
    case Con{False{}, rest} 1n+p:
      rank.lt(rest, p)

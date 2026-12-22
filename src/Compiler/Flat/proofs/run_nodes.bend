# flat: the shapes in Lam and Prj
# ===============================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mono.bend as Mo
import ./run_mask.bend as M
import ./run_ops.bend as O
import ./run_codes.bend as C
import ./run_outs.bend as Ou

# The shapes after the instructions of a node
# -------------------------------------------
#
# u: the environment list. c: how many values the pending list has. z: the list of all
# arguments.

def X5(u: K.Sh, +c: Nat, z: Nat) -> List<&2, K.Sh>:
  [u, K.Sh.list{c}, K.Sh.list{z}, K.Sh.term{}, K.Sh.list{Ps.Nat.less(c)}]

# after a label and a value of the pending list
def X7(u: K.Sh, +c: Nat, z: Nat) -> List<&2, K.Sh>:
  [u, K.Sh.list{c}, K.Sh.list{z}, K.Sh.term{}, K.Sh.list{Ps.Nat.less(c)}, K.Sh.term{}, K.Sh.list{Ps.Nat.less(Ps.Nat.less(c))}]

# a list whose first component is a dead or live value
def S2(a: K.Sh, b: K.Sh) -> K.Sh:
  K.Sh.con{K.Sh.lab{Cd.Name.quan(False{})}, K.Sh.con{a, b}}

# after a pair, whose second component is an argument again
def X9(u: K.Sh, +c: Nat, z: Nat) -> List<&2, K.Sh>:
  [u, K.Sh.list{c}, K.Sh.list{z}, K.Sh.term{}, K.Sh.list{Ps.Nat.less(c)}, K.Sh.term{}, K.Sh.term{}, K.Sh.con{K.Sh.term{}, K.Sh.list{Ps.Nat.less(c)}}, S2(K.Sh.term{}, K.Sh.list{Ps.Nat.less(c)})]

# How many arguments are left
# ---------------------------

def left.arg(rest: List<&2, Nv.Pend>, -t: Bool) -> W.Le(C.cnt(rest), Ps.Nat.less(Ps.Nat.less(C.cnt(Con{Nv.Pend.arg{t}, rest})))):
  match rest:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      W.le.refl(C.cnt(Con{d, r}))

def left.two(rest: List<&2, Nv.Pend>, -t: Bool) -> W.Le(C.cnt(rest), Ps.Nat.less(C.cnt(Con{Nv.Pend.two{t}, rest}))):
  match rest:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      W.le.refl(C.cnt(Con{d, r}))

# an argument taken apart is a pair in one entry
def left.pair(rest: List<&2, Nv.Pend>, -t: Bool) -> W.Le(C.cnt(Con{Nv.Pend.two{t}, rest}), Ps.Nat.less(C.cnt(Con{Nv.Pend.arg{t}, rest}))):
  match rest:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      W.le.refl(1n+C.cnt(Con{d, r}))

# The label of an argument
# ------------------------

def gives.expect(dead: Bool, -a: Cd.Atom, -c: Cd.Code) -> K.False(Ps.Code.gives(Nv.Code.expect(dead, a, c))):
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

def expect.at(dead: Bool, -a: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, ha: O.As(a, kd, X, K.Sh.term{}), k: K.Kd(c, kd, X, False{})) -> K.Kd(Nv.Code.expect(dead, a, c), kd, X, False{}):
  match dead:
    case True{}:
      %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{K.Sh.term{}}, ha) : K.Mat(_, Cd.Name.quan(True{}), K.Kd(c, kd, X, False{}), Unit)
      (k, Unit{})
    case False{}:
      %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{K.Sh.term{}}, ha) : K.Mat(_, Cd.Name.quan(True{}), Unit, K.Kd(c, kd, X, False{}))
      (Unit{}, k)

# Lam
# ---

# the list of the variables m has a value for each
def wk.list(m: List<&2, Bool>) -> L.Le(K.Sh.list{M.count(m)}, M.Wk(m)):
  match m:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      W.le.refl(M.count(Con{b, rest}))

# the environment list of the body, which needs the variables s
def tr.bind(s: List<&2, Bool>, +kd: List<&2, Cd.Def>, +x: Cd.Atom, +e: Cd.Atom, +n: Nat, +X: List<&2, K.Sh>, hn: {K.Shs.length(X) == n : Nat}, hx: O.As(x, kd, X, K.Sh.term{}), hb: O.As(e, kd, X, M.Wk(Nv.Mask.tail(s)))) ->
  O.Tr(kd, X, X, Nv.Ops.bind(Nv.Mask.head(s), x, e, n, Nil{}), M.Wk(s)):
  match s:
    case Nil{}:
      (X, ({==}, (O.ext.refl(X), ((K.Sh.nil{}, (hb, Unit{})), hn))))
    case Con{False{}, +m}:
      (X, ({==}, (O.ext.refl(X), ((M.Wk(m), (hb, wk.list(m))), hn))))
    case Con{True{}, +m}:
      +u = M.Wk(m)
      +V = {[K.Sh.con{K.Sh.term{}, u}] : List<&2, K.Sh>}
      +hn2 = hn
      (K.Shs.append(X, V), ((X, ({==}, (K.Sh.term{}, (u, ((hx, {==}), (hb, (L.list.le(Some{K.Sh.list{M.count(m)}}, Some{u}, wk.list(m), {==}), {==}))))))),
        ((V, {==}), ((K.Sh.con{K.Sh.term{}, u}, (O.at.new(X, V, 0n, n, K.Sh.con{K.Sh.term{}, u}, hn2, {==}), ({==}, wk.list(m)))), O.len.app(X, V, n, hn2)))))

def data.k(q: Bk.Quan, -x: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, hx: O.As(x, kd, X, K.Sh.term{}), k: Ou.Fits(c, kd, X)) -> Ou.Fits(Nv.Lam.data(q, x, c), kd, X):
  match q:
    case Bk.Quan.Q2{}:
      (_, kc) = k
      %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(x, kd, X), Some{K.Sh.term{}}, hx) : K.P2(K.False(False{}), K.Apart(_, K.Kd(c, kd, X, False{})))
      ({==}, kc)
    case Bk.Quan.Q0{}:
      k
    case Bk.Quan.Q1{}:
      k

# LEMMA: the code c of a body, whose variable 0 is x
def bind.k(+me: Maybe<&2, List<&2, Word(8n)>>, q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>,
  hn: {K.Shs.length(X) == n : Nat}, +hx: O.As(x, kd, X, K.Sh.term{}), he: O.As(Nv.Atom.e(), kd, X, M.Wk(Nv.Mask.tail(s))), hp: C.Pv(ps, me, kd, X, p), k: Ou.Fits(c, kd, C.Env(s, ps, me))) ->
  Ou.Fits(Nv.Lam.bind(me, q, s, x, n, ps, p, c), kd, X):
  (gc, kc) = k
  +o = Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{})
  data.k(q, x, Nv.Ops.enter(me, o, ps, p, c), kd, X, hx,
    (Equal.trans(Bool, Ps.Code.gives(Nv.Ops.enter(me, o, ps, p, c)), Ps.Code.gives(c), False{}, C.gives.ops.enter(me, o, ps, p, c), gc),
      C.ops.enter(ps, me, o, p, c, kd, X, X, s, False{}, tr.bind(s, kd, x, Nv.Atom.e(), n, X, hn, hx, he), hp, kc)))

# a value that is what is asked of it
def see(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, +s: K.Sh, h: O.As(a, kd, X, s)) -> O.Sees(a, kd, X, s):
  (s, (h, L.le.refl(s)))

def lam.arg(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.Env(s, rest, me))) ->
  Ou.Fits(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), kd, C.E3(Nv.Mask.tail(s), Con{Nv.Pend.arg{t}, rest}, me)):
  +n = C.cnt(Con{Nv.Pend.arg{t}, rest})
  +X = X7(M.Wk(Nv.Mask.tail(s)), n, C.all(me))
  +d = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)
  (gives.expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, d}),
    expect.at(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, d}, kd, X5(M.Wk(Nv.Mask.tail(s)), n, C.all(me)), {==},
      Mo.right(K.False(Ps.Code.gives(d)), K.Kd(d, kd, X, False{}), K.Kd(d, kd, X, False{}),
        bind.k(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, kd, X, {==}, {==}, {==},
          C.pv.of(rest, me, kd, X, Cd.Atom.loc{6n}, (K.Sh.list{Ps.Nat.less(Ps.Nat.less(n))}, ({==}, left.arg(rest, t))), see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==})), k), h => h)))

def lam.two(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.Env(s, Con{Nv.Pend.arg{t}, rest}, me))) ->
  Ou.Fits(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), kd, C.E3(Nv.Mask.tail(s), Con{Nv.Pend.two{t}, rest}, me)):
  +n = C.cnt(Con{Nv.Pend.two{t}, rest})
  +X = X9(M.Wk(Nv.Mask.tail(s)), n, C.all(me))
  +d = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c)
  ({==}, ({==}, ({==}, ({==}, ({==},
    Mo.right(K.False(Ps.Code.gives(d)), K.Kd(d, kd, X, False{}), K.Kd(d, kd, X, False{}),
      bind.k(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, kd, X, {==}, {==}, {==},
        ((S2(K.Sh.term{}, K.Sh.list{Ps.Nat.less(n)}), ({==}, Ou.two.size(rest, t))), see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==})), k), h => h))))))

def lam.field(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.Env(s, rest, me))) ->
  Ou.Fits(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), kd, C.E3(Nv.Mask.tail(s), Con{Nv.Pend.field{t}, rest}, me)):
  +n = {1n+C.cnt(rest) : Nat}
  +X = X5(M.Wk(Nv.Mask.tail(s)), n, C.all(me))
  bind.k(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, kd, X, {==}, {==}, {==},
    C.pv.of(rest, me, kd, X, Cd.Atom.loc{4n}, see(Cd.Atom.loc{4n}, kd, X, K.Sh.list{C.cnt(rest)}, {==}), see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==})), k)

def lam.code(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, ps: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.Env(s, Nv.Lam.rest(ps), me))) ->
  Ou.Fits(Nv.Lam.code(me, q, ps, s, c), kd, C.Env(Nv.Mask.tail(s), ps, me)):
  match ps:
    case Con{Nv.Pend.arg{+t}, +rest}:
      lam.arg(me, q, t, rest, s, c, kd, k)
    case Con{Nv.Pend.two{+t}, +rest}:
      lam.two(me, q, t, rest, s, c, kd, k)
    case Con{Nv.Pend.field{+t}, +rest}:
      lam.field(me, q, t, rest, s, c, kd, k)
    case Con{Nv.Pend.fields{_, _}, _}:
      ({==}, Unit{})
    case Nil{}:
      ({==}, Unit{})

def lam.k(+me: Maybe<&2, List<&2, Word(8n)>>, +ps: List<&2, Nv.Pend>, +q: Bk.Quan, b: Nv.Out, +kd: List<&2, Cd.Def>, hm: Ou.IsFun(me, kd), h: Ou.OutK(b, kd, Nv.Lam.rest(Nv.Pend.some(ps)), me)) -> Ou.OutK(Nv.Lam.out(me, ps, q, b), kd, ps, me):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      (g, (k, _)) = h
      Ou.fun.k(ps, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ps), s, c), kd, hm, M.tail.good(s, g), lam.code(me, q, Nv.Pend.some(ps), s, c, kd, k))

# Prj
# ---

def prj.arg(+me: Maybe<&2, List<&2, Word(8n)>>, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.E3(s, Con{Nv.Pend.two{t}, rest}, me))) ->
  Ou.Fits(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), kd, C.E3(s, Con{Nv.Pend.arg{t}, rest}, me)):
  (gc, kc) = k
  +n = C.cnt(Con{Nv.Pend.arg{t}, rest})
  +X = X5(M.Wk(s), n, C.all(me))
  ({==}, (Unit{}, C.cut.three(Nv.Atom.e(), Cd.Atom.loc{4n}, Nv.Atom.all(), c, kd, X, M.Wk(s), K.Sh.list{C.cnt(Con{Nv.Pend.two{t}, rest})}, K.Sh.list{C.all(me)}, False{},
    see(Nv.Atom.e(), kd, X, M.Wk(s), {==}), (K.Sh.list{Ps.Nat.less(n)}, ({==}, left.pair(rest, t))), see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==}), kc)))

def prj.two(+me: Maybe<&2, List<&2, Word(8n)>>, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.E3(s, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me))) ->
  Ou.Fits(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), kd, C.E3(s, Con{Nv.Pend.two{t}, rest}, me)):
  (gc, kc) = k
  +n = C.cnt(Con{Nv.Pend.two{t}, rest})
  +S = S2(K.Sh.term{}, K.Sh.list{Ps.Nat.less(n)})
  +X = K.Shs.append(X9(M.Wk(s), n, C.all(me)), [K.Sh.con{K.Sh.term{}, S}])
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, C.cut.three(Nv.Atom.e(), Cd.Atom.loc{9n}, Nv.Atom.all(), c, kd, X, M.Wk(s), K.Sh.list{C.cnt(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}})}, K.Sh.list{C.all(me)}, False{},
    see(Nv.Atom.e(), kd, X, M.Wk(s), {==}), (K.Sh.con{K.Sh.term{}, S}, ({==}, ({==}, Ou.two.size(rest, t)))), see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==}), kc))))))))

def prj.code(ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.Env(s, Nv.Prj.rest(ps), me))) -> Ou.Fits(Nv.Prj.code(ps, c), kd, C.Env(s, ps, me)):
  match ps:
    case Con{Nv.Pend.arg{+t}, +rest}:
      prj.arg(me, t, rest, s, c, kd, k)
    case Con{Nv.Pend.two{+t}, +rest}:
      prj.two(me, t, rest, s, c, kd, k)
    case Con{Nv.Pend.field{_}, _}:
      ({==}, Unit{})
    case Con{Nv.Pend.fields{0n, _}, _}:
      ({==}, Unit{})
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      k
    case Nil{}:
      ({==}, Unit{})

def prj.k(+me: Maybe<&2, List<&2, Word(8n)>>, +ps: List<&2, Nv.Pend>, h: Nv.Out, +kd: List<&2, Cd.Def>, hm: Ou.IsFun(me, kd), w: Ou.OutK(h, kd, Nv.Prj.rest(Nv.Pend.some(ps)), me)) -> Ou.OutK(Nv.Prj.out(me, ps, h), kd, ps, me):
  match h:
    case Nv.Out{+s, +c, _, _, _}:
      (g, (k, _)) = w
      Ou.fun.k(ps, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ps), c), kd, hm, g, prj.code(Nv.Pend.some(ps), me, s, c, kd, k))

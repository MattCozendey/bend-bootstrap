# Kinds: Lam, Prj and Mat
# =======================

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./ops.bend as O
import ./codes.bend as C
import ./outs.bend as Ou

# The sorts after the instructions of a node
# ------------------------------------------

def X5() -> List<&2, K.Sort>:
  [K.Sort.list{}, K.Sort.list{}, K.Sort.list{}, K.Sort.term{}, K.Sort.list{}]

# after a label and a value of the pending list
def X7() -> List<&2, K.Sort>:
  [K.Sort.list{}, K.Sort.list{}, K.Sort.list{}, K.Sort.term{}, K.Sort.list{}, K.Sort.term{}, K.Sort.list{}]

# after a pair, whose second component is an argument again
def X9() -> List<&2, K.Sort>:
  [K.Sort.list{}, K.Sort.list{}, K.Sort.list{}, K.Sort.term{}, K.Sort.list{}, K.Sort.term{}, K.Sort.term{}, K.Sort.list{}, K.Sort.list{}]

def X11() -> List<&2, K.Sort>:
  [K.Sort.list{}, K.Sort.list{}, K.Sort.list{}, K.Sort.term{}, K.Sort.list{}, K.Sort.term{}, K.Sort.term{}, K.Sort.list{}, K.Sort.list{}, K.Sort.list{}, K.Sort.list{}]

def expect.kd(dead: Bool, -a: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -r: K.Sort, ha: K.As(a, kd, X, K.Sort.term{}), k: K.Kd(c, kd, X, r)) ->
  K.Kd(Nv.Code.expect(dead, a, c), kd, X, r):
  match dead:
    case True{}:
      (ha, k, Unit{})
    case False{}:
      (ha, Unit{}, k)

# Lam
# ---

def lam.data(q: Bk.Quan, -x: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -r: K.Sort, hx: K.As(x, kd, X, K.Sort.term{}), k: K.Kd(c, kd, X, r)) ->
  K.Kd(Nv.Lam.data(q, x, c), kd, X, r):
  match q:
    case Bk.Quan.Q2{}:
      (hx, k)
    case Bk.Quan.Q0{}:
      k
    case Bk.Quan.Q1{}:
      k

def lam.bind(+me: Maybe<&2, List<&2, Word(8n)>>, q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, -r: K.Sort,
  +hx: K.As(x, kd, X, K.Sort.term{}), he: K.As(Nv.Atom.e(), kd, X, K.Sort.list{}), hn: {O.len(X) == n : Nat}, hp: C.Pv(ps, me, kd, X, p), k: K.Kd(c, kd, C.Env(ps, me), r)) ->
  K.Kd(Nv.Lam.bind(me, q, s, x, n, ps, p, c), kd, X, r):
  lam.data(q, x, Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ps, p, c), kd, X, r, hx,
    C.ops.enter(ps, me, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), p, c, kd, X, X, r, O.tr.bind(Nv.Mask.head(s), kd, x, Nv.Atom.e(), n, Nil{}, X, X, {==}, hn, hx, he), hp, k))

def lam.code(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, ps: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: K.Kd(c, kd, C.Env(Nv.Lam.rest(ps), me), K.Sort.term{})) ->
  K.Kd(Nv.Lam.code(me, q, ps, s, c), kd, C.E3(), K.Sort.term{}):
  match ps:
    case Con{Nv.Pend.arg{_}, +rest}:
      ({==}, expect.kd(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)}, kd, X5(), K.Sort.term{}, {==},
        ({==}, lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, kd, X7(), K.Sort.term{}, {==}, {==}, {==}, C.pv.of(rest, me, kd, X7(), Cd.Atom.loc{6n}, {==}, {==}), k))))
    case Con{Nv.Pend.two{+t}, +rest}:
      ({==}, {==}, {==}, {==}, {==}, {==},
        lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, kd, X9(), K.Sort.term{}, {==}, {==}, {==}, ({==}, {==}), k))
    case Con{Nv.Pend.field{_}, +rest}:
      ({==}, lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, kd, X5(), K.Sort.term{}, {==}, {==}, {==}, C.pv.of(rest, me, kd, X5(), Cd.Atom.loc{4n}, {==}, {==}), k))
    case Con{Nv.Pend.fields{_, _}, _}:
      Unit{}
    case Nil{}:
      Unit{}

def lam.k(+me: Maybe<&2, List<&2, Word(8n)>>, +ps: List<&2, Nv.Pend>, +q: Bk.Quan, b: Nv.Out, +kd: List<&2, Cd.Def>, h: Ou.OutK(b, kd, C.Env(Nv.Lam.rest(Nv.Pend.some(ps)), me))) ->
  Ou.OutK(Nv.Lam.out(me, ps, q, b), kd, C.Env(ps, me)):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      (k, _, _) = h
      Ou.fun.k(ps, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ps), s, c), kd, lam.code(me, q, Nv.Pend.some(ps), s, c, kd, k))

# Prj
# ---

def prj.code(ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, -c: Cd.Code, -kd: List<&2, Cd.Def>, k: K.Kd(c, kd, C.Env(Nv.Prj.rest(ps), me), K.Sort.term{})) -> K.Kd(Nv.Prj.code(ps, c), kd, C.E3(), K.Sort.term{}):
  match ps:
    case Con{Nv.Pend.arg{_}, _}:
      ({==}, {==}, Unit{}, k)
    case Con{Nv.Pend.two{_}, _}:
      ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, k)
    case Con{Nv.Pend.field{_}, _}:
      Unit{}
    case Con{Nv.Pend.fields{0n, _}, _}:
      Unit{}
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      k
    case Nil{}:
      Unit{}

def prj.k(+me: Maybe<&2, List<&2, Word(8n)>>, +ps: List<&2, Nv.Pend>, h: Nv.Out, +kd: List<&2, Cd.Def>, w: Ou.OutK(h, kd, C.Env(Nv.Prj.rest(Nv.Pend.some(ps)), me))) ->
  Ou.OutK(Nv.Prj.out(me, ps, h), kd, C.Env(ps, me)):
  match h:
    case Nv.Out{s, +c, _, _, _}:
      (k, _, _) = w
      Ou.fun.k(ps, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ps), c), kd, prj.code(Nv.Pend.some(ps), me, c, kd, k))

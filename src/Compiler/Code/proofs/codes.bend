# Kinds: what the naive codes are made of
# =======================================
#
# A code of Naive starts with its environment list. When arguments wait, or in the case
# tree of a def, it has two lists more.

import Base
import ../impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./ops.bend as O
import ../../../Shared/proofs/kit.bend as K1

# Environments
# ------------

def E1() -> List<&2, K.Sort>:
  [K.Sort.list{}]

def E3() -> List<&2, K.Sort>:
  [K.Sort.list{}, K.Sort.list{}, K.Sort.list{}]

def Env(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, K.Sort>:
  match ps me:
    case Nil{} None{}:
      E1()
    case _ _:
      E3()

# p is a list, and so is the value 2, when a code has them
def Pv(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -p: Cd.Atom) -> Data:
  match ps me:
    case Nil{} None{}:
      Unit
    case _ _:
      K1.P2(K.As(p, kd, X, K.Sort.list{}), K.As(Nv.Atom.all(), kd, X, K.Sort.list{}))

def pv.of(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -p: Cd.Atom,
  h: K.As(p, kd, X, K.Sort.list{}), g: K.As(Nv.Atom.all(), kd, X, K.Sort.list{})) -> Pv(ps, me, kd, X, p):
  match ps me:
    case Nil{} None{}:
      Unit{}
    case Nil{} Some{_}:
      (h, g)
    case Con{_, _} _:
      (h, g)

def pv.ext(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, -Y: List<&2, K.Sort>, +p: Cd.Atom, +x: O.Ext(X, Y), h: Pv(ps, me, kd, X, p)) ->
  Pv(ps, me, kd, Y, p):
  match ps me:
    case Nil{} None{}:
      Unit{}
    case Nil{} Some{_}:
      (hp, ha) = h
      (O.as.ext(p, kd, X, Y, K.Sort.list{}, x, hp), O.as.ext(Nv.Atom.all(), kd, X, Y, K.Sort.list{}, x, ha))
    case Con{_, _} _:
      (hp, ha) = h
      (O.as.ext(p, kd, X, Y, K.Sort.list{}, x, hp), O.as.ext(Nv.Atom.all(), kd, X, Y, K.Sort.list{}, x, ha))

# a list of atoms whose sorts are known
def one.at(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -k: K.Sort, -F: List<&2, K.Sort> -> Data, h: K.As(a, kd, X, k), g: F([k])) -> K.With(K.Atoms.sorts([a], kd, X), F):
  %Equal.sym(Maybe<&2, K.Sort>, K.Atom.sort(a, kd, X), Some{k}, h) : K.With(K.Atoms.sorts.con(_, Some{Nil{}}), F)
  g

def three.at(-a: Cd.Atom, -b: Cd.Atom, -c: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -i: K.Sort, -j: K.Sort, -k: K.Sort, -F: List<&2, K.Sort> -> Data,
  ha: K.As(a, kd, X, i), hb: K.As(b, kd, X, j), hc: K.As(c, kd, X, k), g: F([i, j, k])) -> K.With(K.Atoms.sorts([a, b, c], kd, X), F):
  -t1 = K.Atoms.sorts.con(K.Atom.sort(c, kd, X), Some{Nil{}})
  %Equal.sym(Maybe<&2, K.Sort>, K.Atom.sort(a, kd, X), Some{i}, ha) :
    K.With(K.Atoms.sorts.con(_, K.Atoms.sorts.con(K.Atom.sort(b, kd, X), t1)), F)
  %Equal.sym(Maybe<&2, K.Sort>, K.Atom.sort(b, kd, X), Some{j}, hb) : K.With(K.Atoms.sorts.con(Some{i}, K.Atoms.sorts.con(_, t1)), F)
  %Equal.sym(Maybe<&2, K.Sort>, K.Atom.sort(c, kd, X), Some{k}, hc) : K.With(K.Atoms.sorts.con(Some{i}, K.Atoms.sorts.con(Some{j}, K.Atoms.sorts.con(_, Some{Nil{}}))), F)
  g

# c with the lists a and p
def enter.kd(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -r: K.Sort,
  ha: K.As(a, kd, X, K.Sort.list{}), hp: Pv(ps, me, kd, X, p), k: K.Kd(c, kd, Env(ps, me), r)) -> K.Kd(Nv.Code.enter(ps, me, a, p, c), kd, X, r):
  match ps me:
    case Nil{} None{}:
      one.at(a, kd, X, K.Sort.list{}, {vs => K.Kd(c, kd, vs, r) : List<&2, K.Sort> -> Data}, ha, k)
    case Nil{} Some{_}:
      (hq, hz) = hp
      three.at(a, p, Nv.Atom.all(), kd, X, K.Sort.list{}, K.Sort.list{}, K.Sort.list{}, {vs => K.Kd(c, kd, vs, r) : List<&2, K.Sort> -> Data}, ha, hq, hz, k)
    case Con{_, _} _:
      (hq, hz) = hp
      three.at(a, p, Nv.Atom.all(), kd, X, K.Sort.list{}, K.Sort.list{}, K.Sort.list{}, {vs => K.Kd(c, kd, vs, r) : List<&2, K.Sort> -> Data}, ha, hq, hz, k)

def ops.enter(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, -X0: List<&2, K.Sort>, +X1: List<&2, K.Sort>, -r: K.Sort,
  t: O.Tr(kd, X0, X1, o, K.Sort.list{}), hp: Pv(ps, me, kd, X1, p), k: K.Kd(c, kd, Env(ps, me), r)) -> K.Kd(Nv.Ops.enter(me, o, ps, p, c), kd, X0, r):
  match o:
    case Nv.Ops{+ops, +a, _}:
      (X, he, hx, ha, hn) = t
      O.ex.kd(ops, kd, X0, X, Nv.Code.enter(ps, me, a, p, c), r, he, enter.kd(ps, me, a, p, c, kd, X, r, ha, pv.ext(ps, me, kd, X1, X, p, hx, hp), k))

def trim.kd(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>, -r: K.Sort,
  he: K.As(e, kd, X, K.Sort.list{}), hn: {O.len(X) == n : Nat}, hp: Pv(ps, me, kd, X, p), k: K.Kd(c, kd, Env(ps, me), r)) -> K.Kd(Nv.Code.trim(me, a, b, e, n, ps, p, c), kd, X, r):
  ops.enter(ps, me, Nv.Ops.trim(a, b, e, n, Nil{}), p, c, kd, X, X, r, O.tr.trim(a, b, kd, e, n, Nil{}, X, X, {==}, hn, he), hp, k)

# Frames
# ------

def wait.of(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, -r: K.Sort, +k: K.Sort,
  t: O.Tr(kd, E1(), E1(), o, K.Sort.list{}), hf: K.Kd(f, kd, [K.Sort.list{}, k], r), hc: K.Kd(c, kd, E1(), k)) -> K.Kd(Nv.Code.wait.of(o, a, b, f, c), kd, E1(), r):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+X, he, hx, ha, hn) = t
      +c2 = Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)
      O.ex.kd(ops, kd, E1(), X, Cd.Code.push{f, [x], c2}, r, he,
        one.at(x, kd, X, K.Sort.list{}, vs => Sigma<&2, &2, K.Sort, j => K1.P2(K.Kd(c2, kd, X, j), K.Kd(f, kd, K.Sorts.snoc(vs, j), r))>, ha,
          (k, trim.kd(Nil{}, None{}, b, a, Nv.Atom.e(), n, Nv.Atom.p(), c, kd, X, k, O.as.ext(Nv.Atom.e(), kd, E1(), X, K.Sort.list{}, hx, {==}), hn, Unit{}, hc), hf)))

# c, then the frame f, which waits for a value of the sort k
def wait.kd(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, -r: K.Sort, +k: K.Sort,
  hf: K.Kd(f, kd, [K.Sort.list{}, k], r), hc: K.Kd(c, kd, E1(), k)) -> K.Kd(Nv.Code.wait(a, b, f, c), kd, E1(), r):
  wait.of(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, kd, r, k, O.tr.trim(a, b, kd, Nv.Atom.e(), 1n, Nil{}, E1(), E1(), {==}, {==}, {==}), hf, hc)

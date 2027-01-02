# Kinds: what each value of a code is
# ===================================
#
# A value is the value of a term, or a list of such values. A code is right when it
# uses each value of its environment for what it is. Then it gives a value of one
# known sort: the frame below waits for a term, or for a list.

import Base
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../../Shared/proofs/kit.bend as K

# Pairs
# -----


# Sorts
# -----

type Sort is Data:
  # the value of a term
  Sort.term{}
  # a list of values of terms
  Sort.list{}

# the sort at the level i
def Sorts.at(ks: List<&2, Sort>, i: Nat) -> Maybe<&2, Sort>:
  match ks:
    case Nil{}:
      None{}
    case Con{k, rest}:
      match i:
        case 0n:
          Some{k}
        case 1n+p:
          Sorts.at(rest, p)

def Sorts.snoc(ks: List<&2, Sort>, k: Sort) -> List<&2, Sort>:
  match ks:
    case Nil{}:
      [k]
    case Con{j, rest}:
      Con{j, Sorts.snoc(rest, k)}

def snoc.term(ks: List<&2, Sort>) -> List<&2, Sort>:
  Sorts.snoc(ks, Sort.term{})


def Sorts.append(ks: List<&2, Sort>, js: List<&2, Sort>) -> List<&2, Sort>:
  match ks:
    case Nil{}:
      js
    case Con{k, rest}:
      Con{k, Sorts.append(rest, js)}

# n terms
def Sorts.terms(n: Nat) -> List<&2, Sort>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Sort.term{}, Sorts.terms(p)}

def Sort.glo(d: Maybe<&2, Cd.Def>) -> Maybe<&2, Sort>:
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      Some{Sort.term{}}
    case _:
      None{}

# the sort of the atom a, in an environment of the sorts ks
def Atom.sort(a: Cd.Atom, kd: List<&2, Cd.Def>, ks: List<&2, Sort>) -> Maybe<&2, Sort>:
  match a:
    case Cd.Atom.loc{i}:
      Sorts.at(ks, i)
    case Cd.Atom.nil{}:
      Some{Sort.list{}}
    case Cd.Atom.glo{k}:
      Sort.glo(Cd.Def.find(kd, k))
    case _:
      Some{Sort.term{}}

def Atoms.sorts.con(k: Maybe<&2, Sort>, ks: Maybe<&2, List<&2, Sort>>) -> Maybe<&2, List<&2, Sort>>:
  match k ks:
    case Some{x} Some{xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

def Atoms.sorts(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ks: List<&2, Sort>) -> Maybe<&2, List<&2, Sort>>:
  match as:
    case Nil{}:
      Some{as}
    case Con{a, rest}:
      Atoms.sorts.con(Atom.sort(a, kd, ks), Atoms.sorts(rest, kd, ks))

# Codes
# -----

# the atom a is of the sort k
def As(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -ks: List<&2, Sort>, -k: Sort) -> Data:
  {Atom.sort(a, kd, ks) == Some{k} : Maybe<&2, Sort>}

# the atoms as are terms
def Terms(as: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, -ks: List<&2, Sort>) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(As(a, kd, ks, Sort.term{}), Terms(rest, kd, ks))

# m is some sorts, and f holds for them
def With(m: Maybe<&2, List<&2, Sort>>, f: List<&2, Sort> -> Data) -> Data:
  match m:
    case Some{ks}:
      f(ks)
    case None{}:
      Empty

# the sort r is that of a term
def Term(-r: Sort) -> Data:
  {Sort.term{} == r : Sort}

# the code c is right in an environment of the sorts ks, and gives a value of the
# sort r
def Kd(c: Cd.Code, +kd: List<&2, Cd.Def>, +ks: List<&2, Sort>, -r: Sort) -> Data:
  match c:
    case Cd.Code.ret{a}:
      As(a, kd, ks, r)
    case Cd.Code.lit{v}:
      K.P2(K.Yes(Ks.Val.is_const(v)), Term(r))
    case Cd.Code.eval{a}:
      K.P2(As(a, kd, ks, Sort.term{}), Term(r))
    case Cd.Code.app{_, f, x}:
      K.P3(As(f, kd, ks, Sort.term{}), As(x, kd, ks, Sort.term{}), Term(r))
    case Cd.Code.apply{_, f, p}:
      K.P3(As(f, kd, ks, Sort.term{}), As(p, kd, ks, Sort.list{}), Term(r))
    case Cd.Code.call{_, as}:
      K.P2(Terms(as, kd, ks), Term(r))
    case Cd.Code.jump{_}:
      Term(r)
    case Cd.Code.push{f, as, c2}:
      With(Atoms.sorts(as, kd, ks), vs => Sigma<&2, &2, Sort, k => K.P2(Kd(c2, kd, ks, k), Kd(f, kd, Sorts.snoc(vs, k), r))>)
    case Cd.Code.tup{_, a, b, c2}:
      K.P3(As(a, kd, ks, Sort.term{}), As(b, kd, ks, Sort.term{}), Kd(c2, kd, Sorts.snoc(ks, Sort.term{}), r))
    case Cd.Code.con{a, b, c2}:
      K.P3(As(a, kd, ks, Sort.term{}), As(b, kd, ks, Sort.list{}), Kd(c2, kd, Sorts.snoc(ks, Sort.list{}), r))
    case Cd.Code.clo{_, f, as, c2}:
      K.P2(With(Atoms.sorts(as, kd, ks), vs => Kd(f, kd, Sorts.snoc(vs, Sort.term{}), Sort.term{})), Kd(c2, kd, Sorts.snoc(ks, Sort.term{}), r))
    case Cd.Code.exp{f, as, c2}:
      K.P2(With(Atoms.sorts(as, kd, ks), vs => Kd(f, kd, vs, Sort.term{})), Kd(c2, kd, Sorts.snoc(ks, Sort.term{}), r))
    case Cd.Code.pap{_, _, a, c2}:
      K.P2(As(a, kd, ks, Sort.list{}), Kd(c2, kd, Sorts.snoc(ks, Sort.term{}), r))
    case Cd.Code.open{a, c2}:
      K.P2(As(a, kd, ks, Sort.list{}), Kd(c2, kd, Sorts.snoc(Sorts.snoc(ks, Sort.term{}), Sort.list{}), r))
    case Cd.Code.split{_, a, c2}:
      K.P2(As(a, kd, ks, Sort.term{}), Kd(c2, kd, Sorts.snoc(Sorts.snoc(ks, Sort.term{}), Sort.term{}), r))
    case Cd.Code.unpair{a, c2}:
      K.P2(As(a, kd, ks, Sort.term{}), Kd(c2, kd, Sorts.snoc(Sorts.snoc(Sorts.snoc(ks, Sort.term{}), Sort.term{}), Sort.term{}), r))
    case Cd.Code.data{a, c2}:
      K.P2(As(a, kd, ks, Sort.term{}), Kd(c2, kd, ks, r))
    case Cd.Code.mat{a, _, h, m}:
      K.P3(As(a, kd, ks, Sort.term{}), Kd(h, kd, ks, r), Kd(m, kd, ks, r))
    case Cd.Code.case{a, _, n, h, m}:
      K.P3(As(a, kd, ks, Sort.term{}), Kd(h, kd, Sorts.append(ks, Sorts.terms(n)), r), Kd(m, kd, ks, r))
    case Cd.Code.rfl{a, c2}:
      K.P2(As(a, kd, ks, Sort.term{}), Kd(c2, kd, ks, r))
    case Cd.Code.min{a, b}:
      K.P3(As(a, kd, ks, Sort.term{}), As(b, kd, ks, Sort.term{}), Term(r))
    case Cd.Code.cut{as, c2}:
      With(Atoms.sorts(as, kd, ks), vs => Kd(c2, kd, vs, r))
    case Cd.Code.more{a, h, m}:
      K.P3(As(a, kd, ks, Sort.list{}), Kd(h, kd, ks, r), Kd(m, kd, ks, r))
    case Cd.Code.stuck{}:
      Unit

# Values
# ------

# what a value must be
type Shape is Data:
  Shape.one{k: Sort}
  # an environment whose values are of the sorts ks
  Shape.env{ks: List<&2, Sort>}

# the value v has the shape s, and so has each value in it: the code of a function
# and of a thunk is right for what it captured
def Wf(v: Cd.Val, -kd: List<&2, Cd.Def>, s: Shape) -> Data:
  match v s:
    case Cd.Val.lab{_} Shape.one{Sort.term{}}:
      Unit
    case Cd.Val.rfl{} Shape.one{Sort.term{}}:
      Unit
    case Cd.Val.opq{} Shape.one{Sort.term{}}:
      Unit
    case Cd.Val.tup{_, a, b} Shape.one{Sort.term{}}:
      K.P2(Wf(a, kd, s), Wf(b, kd, s))
    case Cd.Val.fun{_, f, vs} Shape.one{Sort.term{}}:
      Sigma<&2, &2, List<&2, Sort>, ks => K.P2(Wf(vs, kd, Shape.env{ks}), Kd(f, kd, Sorts.snoc(ks, Sort.term{}), Sort.term{}))>
    case Cd.Val.exp{f, vs} Shape.one{Sort.term{}}:
      Sigma<&2, &2, List<&2, Sort>, ks => K.P2(Wf(vs, kd, Shape.env{ks}), Kd(f, kd, ks, Sort.term{}))>
    case Cd.Val.pap{_, _, vs} Shape.one{Sort.term{}}:
      Wf(vs, kd, Shape.one{Sort.list{}})
    case Cd.Val.nil{} Shape.one{Sort.list{}}:
      Unit
    case Cd.Val.con{a, b} Shape.one{Sort.list{}}:
      K.P2(Wf(a, kd, Shape.one{Sort.term{}}), Wf(b, kd, s))
    case Cd.Val.nil{} Shape.env{Nil{}}:
      Unit
    case Cd.Val.con{a, b} Shape.env{Con{k, ks}}:
      K.P2(Wf(a, kd, Shape.one{k}), Wf(b, kd, Shape.env{ks}))
    case _ _:
      Empty

def wf.list(v: Cd.Val, -kd: List<&2, Cd.Def>) -> Data:
  Wf(v, kd, Shape.one{Sort.list{}})


def wf.one(v: Cd.Val, -kd: List<&2, Cd.Def>) -> Data:
  Wf(v, kd, Shape.one{Sort.term{}})


# States
# ------

# the frame on top waits for a value of the sort r, each other frame for what the
# one above it gives, and the last one gives a term
def Fr(fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, -r: Sort) -> Data:
  match fs:
    case Nil{}:
      Term(r)
    case Con{Cd.Frame{f, vs}, rest}:
      Sigma<&2, &2, List<&2, Sort>, ks => Sigma<&2, &2, Sort, k =>
        K.P3(Wf(vs, kd, Shape.env{ks}), Kd(f, kd, Sorts.snoc(ks, r), k), Fr(rest, kd, k))>>

def Ws(s: Cd.State, -kd: List<&2, Cd.Def>) -> Data:
  match s:
    case Cd.State{c, e, fs}:
      Sigma<&2, &2, List<&2, Sort>, ks => Sigma<&2, &2, Sort, r =>
        K.P3(Wf(e, kd, Shape.env{ks}), Kd(c, kd, ks, r), Fr(fs, kd, r))>>

# a place of a run
def Wp(s: Cd.Step, -kd: List<&2, Cd.Def>) -> Data:
  match s:
    case Cd.Step.next{t}:
      Ws(t, kd)
    case Cd.Step.done{v}:
      wf.one(v, kd)
    case _:
      Unit

# Programs
# --------

# the code of a def starts with a list, and gives a term
def Df(d: Cd.Def, +kd: List<&2, Cd.Def>) -> Data:
  match d:
    case Cd.Def.fun{_, _, c}:
      Kd(c, kd, [Sort.list{}], Sort.term{})
    case Cd.Def.run{_, c}:
      Kd(c, kd, [Sort.list{}], Sort.term{})

# so is each def of ds, in the program kd
def Dfs(ds: List<&2, Cd.Def>, +kd: List<&2, Cd.Def>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2(Df(d, kd), Dfs(rest, kd))
def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, {_ => B : @-x: A -> Data}>

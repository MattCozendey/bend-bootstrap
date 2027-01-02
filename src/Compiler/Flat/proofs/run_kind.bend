# flat: what the plain code knows of the values of a naive code
# =============================================================
#
# A block knows some values of K's environment: constants, lists that it made itself, and
# how many values a list has at least. It leaves out what it knows, and it never captures an
# empty list, for which K counts no word. Here is when a naive code fits this, whatever its
# block is. ../../Code/proofs/kinds.bend says less: only which values are lists.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Build/impl.bend as Bd
import ../../Build/proofs/whole.bend as Bw
import ./specs.bend as Ps
import ../../../Shared/proofs/kit.bend as K

# Pairs
# -----



# Shapes
# ------

# what a code knows of a value
type Sh is Data:
  # it is the value of a term
  Sh.term{}
  # it is the constant k
  Sh.lab{k: List<&2, Word(8n)>}
  # it is the thunk that is stuck, a constant
  Sh.bad{}
  # it is the empty list, a constant
  Sh.nil{}
  # it is a list of n values or more
  Sh.list{n: Nat}
  # it is the list of the value a and the list b, which the code made itself
  Sh.con{a: Sh, b: Sh}

def True(-b: Bool) -> Data:
  {b == True{} : Bool}

def False(-b: Bool) -> Data:
  {b == False{} : Bool}

def Sh.is_term(s: Maybe<&2, Sh>) -> Bool:
  match s:
    case Some{Sh.term{}}:
      True{}
    case Some{Sh.lab{_}}:
      True{}
    case Some{Sh.bad{}}:
      True{}
    case _:
      False{}

def Sh.is_list(s: Maybe<&2, Sh>) -> Bool:
  match s:
    case Some{Sh.nil{}}:
      True{}
    case Some{Sh.list{_}}:
      True{}
    case Some{Sh.con{_, _}}:
      True{}
    case _:
      False{}

# a list with a value
def Sh.is_full(s: Maybe<&2, Sh>) -> Bool:
  match s:
    case Some{Sh.list{1n+_}}:
      True{}
    case Some{Sh.con{_, _}}:
      True{}
    case _:
      False{}

# how many values the list s has at least
def Sh.size(s: Sh) -> Nat:
  match s:
    case Sh.list{n}:
      n
    case Sh.con{_, b}:
      1n+Sh.size(b)
    case _:
      0n

def Shs.at(ss: List<&2, Sh>, i: Nat) -> Maybe<&2, Sh>:
  match ss i:
    case Nil{} _:
      None{}
    case Con{s, _} 0n:
      Some{s}
    case Con{_, rest} 1n+p:
      Shs.at(rest, p)

def Shs.append(ss: List<&2, Sh>, ts: List<&2, Sh>) -> List<&2, Sh>:
  match ss:
    case Nil{}:
      ts
    case Con{s, rest}:
      Con{s, Shs.append(rest, ts)}

def append.term(vs: List<&2, Sh>) -> List<&2, Sh>:
  Shs.append(vs, [Sh.term{}])


def Shs.terms(n: Nat) -> List<&2, Sh>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Sh.term{}, Shs.terms(p)}

# a test said that the list s has a value
def Sh.fill(s: Sh) -> Sh:
  match s:
    case Sh.list{0n}:
      Sh.list{1n}
    case s0:
      s0

def Shs.fill(ss: List<&2, Sh>, i: Nat) -> List<&2, Sh>:
  match ss i:
    case Nil{} _:
      ss
    case Con{s, rest} 0n:
      Con{Sh.fill(s), rest}
    case Con{s, rest} 1n+p:
      Con{s, Shs.fill(rest, p)}

def Atom.fill(ss: List<&2, Sh>, a: Cd.Atom) -> List<&2, Sh>:
  match a:
    case Cd.Atom.loc{i}:
      Shs.fill(ss, i)
    case _:
      ss

# Atoms
# -----

# the def d is a function
def Def.is_fun(d: Maybe<&2, Cd.Def>) -> Bool:
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      True{}
    case _:
      False{}

def Sh.when(ok: Bool) -> Maybe<&2, Sh>:
  match ok:
    case True{}:
      Some{Sh.term{}}
    case False{}:
      None{}

def Atom.sh(a: Cd.Atom, kd: List<&2, Cd.Def>, ss: List<&2, Sh>) -> Maybe<&2, Sh>:
  match a:
    case Cd.Atom.loc{i}:
      Shs.at(ss, i)
    case Cd.Atom.lab{k}:
      Some{Sh.lab{k}}
    case Cd.Atom.nil{}:
      Some{Sh.nil{}}
    case Cd.Atom.bad{}:
      Some{Sh.bad{}}
    case Cd.Atom.glo{k}:
      Sh.when(Def.is_fun(Cd.Def.find(kd, k)))
    case _:
      Some{Sh.term{}}

def Shs.con(s: Maybe<&2, Sh>, ss: Maybe<&2, List<&2, Sh>>) -> Maybe<&2, List<&2, Sh>>:
  match s ss:
    case Some{x} Some{xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

def Atoms.shs(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ss: List<&2, Sh>) -> Maybe<&2, List<&2, Sh>>:
  match as:
    case Nil{}:
      Some{as}
    case Con{a, rest}:
      Shs.con(Atom.sh(a, kd, ss), Atoms.shs(rest, kd, ss))

# the atoms as are values of terms
def Atoms.are_terms(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ss: List<&2, Sh>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Sh.is_term(Atom.sh(a, kd, ss)), Atoms.are_terms(rest, kd, ss))

# what the code of a block knows of a value that the block captured
def Sh.held(s: Maybe<&2, Sh>) -> Maybe<&2, Sh>:
  match s:
    # it may be empty
    case Some{Sh.list{0n}}:
      None{}
    case Some{Sh.con{_, b}}:
      Some{Sh.list{1n+Sh.size(b)}}
    case s0:
      s0

def Atoms.held(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ss: List<&2, Sh>) -> Maybe<&2, List<&2, Sh>>:
  match as:
    case Nil{}:
      Some{as}
    case Con{a, rest}:
      Shs.con(Sh.held(Atom.sh(a, kd, ss)), Atoms.held(rest, kd, ss))

# the value that a frame waited for, a list (l) or a term
def Sh.first(l: Bool) -> Sh:
  match l:
    case True{}:
      Sh.list{1n}
    case False{}:
      Sh.term{}

def append.first(vs: List<&2, Sh>, c2: Cd.Code) -> List<&2, Sh>:
  Shs.append(vs, [Sh.first(Ps.Code.gives(c2))])


# Codes
# -----

# m is some shapes, and f holds for them
def With(m: Maybe<&2, List<&2, Sh>>, f: List<&2, Sh> -> Data) -> Data:
  match m:
    case Some{ss}:
      f(ss)
    case None{}:
      Empty

# a value that a code ends with: a list with a value (g), or the value of a term
def Sh.gives(s: Maybe<&2, Sh>, g: Bool) -> Bool:
  match g:
    case True{}:
      Sh.is_full(s)
    case False{}:
      Sh.is_term(s)

# what follows an instruction that takes the value s of a term apart. Nothing follows the
# thunk that is stuck
def Apart(s: Maybe<&2, Sh>, A: Data) -> Data:
  match s:
    case Some{Sh.bad{}}:
      Unit
    case Some{Sh.term{}}:
      A
    case Some{Sh.lab{_}}:
      A
    case _:
      Empty

# only one way follows a match on a constant
def Mat(s: Maybe<&2, Sh>, k: List<&2, Word(8n)>, H: Data, M: Data) -> Data:
  match s:
    case Some{Sh.lab{j}}:
      K.Data.if(Sd.Name.is_eq(j, k), H, M)
    case Some{Sh.term{}}:
      K.P2(H, M)
    case Some{Sh.bad{}}:
      Unit
    case _:
      Empty

# the same for a test whether a list has a value
def More(s: Maybe<&2, Sh>, H: Data, M: Data) -> Data:
  match s:
    case Some{Sh.nil{}}:
      M
    case Some{Sh.con{_, _}}:
      H
    case Some{Sh.list{_}}:
      K.P2(H, M)
    case _:
      Empty

# the head and the tail of the list s. No run opens the empty list
def Open(s: Maybe<&2, Sh>, f: List<&2, Sh> -> Data) -> Data:
  match s:
    case Some{Sh.con{a, b}}:
      f([a, b])
    case Some{Sh.list{n}}:
      f([Sh.term{}, Sh.list{K.pred(n)}])
    case Some{Sh.nil{}}:
      f([Sh.term{}, Sh.list{0n}])
    case _:
      Empty

# a list that the code makes
def Made(a: Maybe<&2, Sh>, b: Maybe<&2, Sh>, f: Sh -> Data) -> Data:
  match a b:
    case Some{+x} Some{+y}:
      K.P3(K.Yes(Sh.is_term(a)), K.Yes(Sh.is_list(b)), f(Sh.con{x, y}))
    case _ _:
      Empty

def Shs.length(ss: List<&2, Sh>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Shs.length(rest)

# c ends with the value that the instruction before it bound, at the level n
def Last(c: Cd.Code, -n: Nat) -> Data:
  match c:
    case Cd.Code.ret{Cd.Atom.loc{i}}:
      {i == n : Nat}
    case _:
      Empty

# the code c fits an environment of the shapes ss, and ends with a list (g) or a term
def Kd(c: Cd.Code, +kd: List<&2, Cd.Def>, +ss: List<&2, Sh>, +g: Bool) -> Data:
  match c:
    case Cd.Code.ret{a}:
      K.Yes(Sh.gives(Atom.sh(a, kd, ss), g))
    case Cd.Code.lit{v}:
      K.P2(K.No(g), K.Yes(Ks.Val.is_const(v)))
    case Cd.Code.eval{a}:
      K.P2(K.No(g), K.Yes(Sh.is_term(Atom.sh(a, kd, ss))))
    case Cd.Code.app{_, f, x}:
      K.P3(K.No(g), K.Yes(Sh.is_term(Atom.sh(f, kd, ss))), K.Yes(Sh.is_term(Atom.sh(x, kd, ss))))
    case Cd.Code.apply{_, f, p}:
      K.P3(K.No(g), K.Yes(Sh.is_term(Atom.sh(f, kd, ss))), K.Yes(Sh.is_list(Atom.sh(p, kd, ss))))
    case Cd.Code.call{_, Nil{}}:
      Empty
    case Cd.Code.call{_, Con{a, as}}:
      K.P2(K.No(g), K.Yes(Atoms.are_terms(Con{a, as}, kd, ss)))
    case Cd.Code.jump{_}:
      K.No(g)
    case Cd.Code.min{a, b}:
      K.P3(K.No(g), K.Yes(Sh.is_term(Atom.sh(a, kd, ss))), K.Yes(Sh.is_term(Atom.sh(b, kd, ss))))
    # the frame waits for what c2 gives
    case Cd.Code.push{+f, as, +c2}:
      With(Atoms.held(as, kd, ss), vs => K.P3({Ps.Code.gives(f) == g : Bool}, Kd(c2, kd, ss, Ps.Code.gives(c2)), Kd(f, kd, append.first(vs, c2), g)))
    case Cd.Code.clo{_, +f, as, c2}:
      With(Atoms.held(as, kd, ss), vs => K.P4(K.No(g), Last(c2, Shs.length(ss)), K.No(Ps.Code.gives(f)), Kd(f, kd, Shs.append(vs, [Sh.term{}]), False{})))
    case Cd.Code.exp{+f, as, c2}:
      With(Atoms.held(as, kd, ss), vs => K.P4(K.No(g), Last(c2, Shs.length(ss)), K.No(Ps.Code.gives(f)), Kd(f, kd, vs, False{})))
    case Cd.Code.tup{_, a, b, c2}:
      K.P3(K.Yes(Sh.is_term(Atom.sh(a, kd, ss))), K.Yes(Sh.is_term(Atom.sh(b, kd, ss))), Kd(c2, kd, Shs.append(ss, [Sh.term{}]), g))
    case Cd.Code.con{a, b, c2}:
      Made(Atom.sh(a, kd, ss), Atom.sh(b, kd, ss), s => Kd(c2, kd, Shs.append(ss, [s]), g))
    case Cd.Code.pap{k, _, a, c2}:
      K.P4(Last(c2, Shs.length(ss)), K.Yes(Def.is_fun(Cd.Def.find(kd, k))), K.Yes(Sh.is_full(Atom.sh(a, kd, ss))), Kd(c2, kd, Shs.append(ss, [Sh.term{}]), g))
    case Cd.Code.open{a, c2}:
      Open(Atom.sh(a, kd, ss), vs => Kd(c2, kd, Shs.append(ss, vs), g))
    case Cd.Code.split{_, a, c2}:
      Apart(Atom.sh(a, kd, ss), Kd(c2, kd, Shs.append(ss, Shs.terms(2n)), g))
    case Cd.Code.unpair{a, c2}:
      Apart(Atom.sh(a, kd, ss), Kd(c2, kd, Shs.append(ss, Shs.terms(3n)), g))
    case Cd.Code.data{a, c2}:
      Apart(Atom.sh(a, kd, ss), Kd(c2, kd, ss, g))
    case Cd.Code.rfl{a, c2}:
      Apart(Atom.sh(a, kd, ss), Kd(c2, kd, ss, g))
    # Flow reads at most 15 fields
    case Cd.Code.case{a, _, +n, h, m}:
      K.P2(K.Yes(Nat.is_lt(n, 16n)), Apart(Atom.sh(a, kd, ss), K.P2(Kd(h, kd, Shs.append(ss, Shs.terms(n)), g), Kd(m, kd, ss, g))))
    case Cd.Code.mat{a, k, h, m}:
      Mat(Atom.sh(a, kd, ss), k, Kd(h, kd, ss, g), Kd(m, kd, ss, g))
    case Cd.Code.more{+a, h, m}:
      More(Atom.sh(a, kd, ss), Kd(h, kd, Atom.fill(ss, a), g), Kd(m, kd, ss, g))
    case Cd.Code.cut{as, c2}:
      With(Atoms.shs(as, kd, ss), vs => Kd(c2, kd, vs, g))
    case Cd.Code.stuck{}:
      Unit

# Defs
# ----

# the code c of a def or of a start gets one value of the shape s, and ends with a term
def Root(-c: Cd.Code, -kd: List<&2, Cd.Def>, -s: Sh) -> Data:
  K.P2(K.No(Ps.Code.gives(c)), Kd(c, kd, [s], False{}))

# a function gets the list of its arguments, one at least
def Df(d: Cd.Def, -kd: List<&2, Cd.Def>) -> Data:
  match d:
    case Cd.Def.fun{_, _, c}:
      Root(c, kd, Sh.list{1n})
    case Cd.Def.run{_, c}:
      Root(c, kd, Sh.nil{})

# LAW: the code of each def fits, if it is the def that its name stands for
law def.kinds:
  for +ds: List<&2, Bk.Def>
  for +d: Bk.Def
  for at: {Cd.Def.find(Bw.Book.made(ds), Cd.Def.name(Bd.Def.code(Bw.Book.found(ds), Nv.Sigs.of(ds), d))) == Some{Bd.Def.code(Bw.Book.found(ds), Nv.Sigs.of(ds), d)} : Maybe<&2, Cd.Def>}
  Df(Bd.Def.code(Bw.Book.found(ds), Nv.Sigs.of(ds), d), Bw.Book.made(ds))

# LAW: so does the code that starts a program with the def k
law start.kinds:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  Root(Nv.Book.start(Nv.Sigs.of(ds), k), Bw.Book.made(ds), Sh.term{})
def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, {_ => B : @-x: A -> Data}>

def P3(-A: Data, -B: Data, -C: Data) -> Data:
  P2(A, P2(B, C))

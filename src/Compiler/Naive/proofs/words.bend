# Naive: the words of a value and the size of its term
# ====================================================
#
# A value holds at most 5/2 of a word for each node of Eval's term, and a node
# of the term stays free (Vb).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./kit.bend as K
import ./ghost.bend as Gh
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz

def w(v: Cd.Val) -> Nat:
  Sp.Val.words(v, False{})

# the words of an environment
def ew(v: Cd.Val) -> Nat:
  Sp.Val.words(v, True{})

def Vb(-v: Cd.Val, -t: Bk.Term) -> Data:
  Li.Le(Nat.add(Nat.mul(2n, w(v)), 5n), Nat.mul(5n, Sz.sz(t)))

# an environment of one value
def ew.one(v: Cd.Val) -> Li.Le(ew(P.en1(v)), 1n+w(v)):
  match v:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{+y0}:
      Li.lin([w(Cd.Val.lab{y0})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.rfl{}:
      Li.lin([w(Cd.Val.rfl{})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.opq{}:
      Li.lin([w(Cd.Val.opq{})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.tup{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.tup{y0, y1, y2})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.fun{y0, y1, y2})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.exp{+y0, +y1}:
      Li.lin([w(Cd.Val.exp{y0, y1})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.pap{y0, y1, y2})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.con{+y0, +y1}:
      Li.lin([w(Cd.Val.con{y0, y1})], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})

# Lists of values
# ---------------

# the list b holds at most 5/2 of a word for each of m nodes, and one node stays free
def Lb(b: Cd.Val, -m: Nat) -> Data:
  match b:
    case Cd.Val.nil{}:
      Gh.Tt()
    case Cd.Val.lab{+y0}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.lab{y0})), 5n), Nat.mul(5n, m))
    case Cd.Val.rfl{}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.rfl{})), 5n), Nat.mul(5n, m))
    case Cd.Val.opq{}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.opq{})), 5n), Nat.mul(5n, m))
    case Cd.Val.tup{+y0, +y1, +y2}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.tup{y0, y1, y2})), 5n), Nat.mul(5n, m))
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.fun{y0, y1, y2})), 5n), Nat.mul(5n, m))
    case Cd.Val.exp{+y0, +y1}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.exp{y0, y1})), 5n), Nat.mul(5n, m))
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.pap{y0, y1, y2})), 5n), Nat.mul(5n, m))
    case Cd.Val.con{+y0, +y1}:
      Li.Le(Nat.add(Nat.mul(2n, w(Cd.Val.con{y0, y1})), 5n), Nat.mul(5n, m))

def lb.con(+h: Cd.Val, r: Cd.Val, +z: Nat, +m: Nat, p: Li.Le(Nat.add(Nat.mul(2n, w(h)), 5n), Nat.mul(5n, z)), q: Lb(r, m)) -> Lb(Cd.Val.con{h, r}, Nat.add(z, m)):
  match r:
    case Cd.Val.nil{}:
      Li.lin([w(h), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (p, {==}))
    case Cd.Val.lab{+y0}:
      Li.lin([w(h), w(Cd.Val.lab{y0}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))
    case Cd.Val.rfl{}:
      Li.lin([w(h), w(Cd.Val.rfl{}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))
    case Cd.Val.opq{}:
      Li.lin([w(h), w(Cd.Val.opq{}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))
    case Cd.Val.tup{+y0, +y1, +y2}:
      Li.lin([w(h), w(Cd.Val.tup{y0, y1, y2}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.lin([w(h), w(Cd.Val.fun{y0, y1, y2}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))
    case Cd.Val.exp{+y0, +y1}:
      Li.lin([w(h), w(Cd.Val.exp{y0, y1}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.lin([w(h), w(Cd.Val.pap{y0, y1, y2}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))
    case Cd.Val.con{+y0, +y1}:
      Li.lin([w(h), w(Cd.Val.con{y0, y1}), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p, q, {==}))

def lb.if(b: Bool, +h: Cd.Val, +r: Cd.Val, +z: Nat, +m: Nat, p: Li.Le(Nat.add(Nat.mul(2n, w(h)), 5n), Nat.mul(5n, z)), q: Lb(r, m)) -> Lb(P.pick.if(b, h, r), Nat.add(Sz.bz(b, z), m)):
  match b:
    case True{}:
      lb.con(h, r, z, m, p, q)
    case False{}:
      q

# the words of a cell, and of a frame, that hold the list b
def lb.cell(b: Cd.Val, +m: Nat, q: Lb(b, m)) -> Li.Le(Nat.mul(2n, Sp.Cell.words(ew(P.en1(b)))), Nat.mul(5n, m)):
  match b:
    case Cd.Val.nil{}:
      Li.le.zero(Nat.mul(5n, m))
    case Cd.Val.lab{+y0}:
      Li.lin([w(Cd.Val.lab{y0}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.rfl{}:
      Li.lin([w(Cd.Val.rfl{}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.opq{}:
      Li.lin([w(Cd.Val.opq{}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.tup{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.tup{y0, y1, y2}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.fun{y0, y1, y2}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.exp{+y0, +y1}:
      Li.lin([w(Cd.Val.exp{y0, y1}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.pap{y0, y1, y2}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.con{+y0, +y1}:
      Li.lin([w(Cd.Val.con{y0, y1}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))

def lb.env(b: Cd.Val, +m: Nat, q: Lb(b, m)) -> Li.Le(Nat.mul(2n, ew(P.en1(b))), Nat.mul(5n, m)):
  match b:
    case Cd.Val.nil{}:
      Li.le.zero(Nat.mul(5n, m))
    case Cd.Val.lab{+y0}:
      Li.lin([w(Cd.Val.lab{y0}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.rfl{}:
      Li.lin([w(Cd.Val.rfl{}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.opq{}:
      Li.lin([w(Cd.Val.opq{}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.tup{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.tup{y0, y1, y2}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.fun{y0, y1, y2}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.exp{+y0, +y1}:
      Li.lin([w(Cd.Val.exp{y0, y1}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.pap{y0, y1, y2}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))
    case Cd.Val.con{+y0, +y1}:
      Li.lin([w(Cd.Val.con{y0, y1}), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q, {==}))

# Environments
# ------------

# the values of the environment es
def En(es: Gh.G, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match es:
    case Gh.G.con{_, a, b}:
      K.P2(Vb(Gh.val(sg, a), Gh.tm(a)), En(b, sg))
    case _:
      Gh.Tt()

# the arguments xs
def An(xs: Gh.G, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match xs:
    case Gh.G.arg{_, a, b}:
      K.P2(Vb(Gh.val(sg, a), Gh.tm(a)), An(b, sg))
    case _:
      Gh.Tt()

def pick.lb(s: List<&2, Bool>, es: Gh.G, +sg: Nm.Trie<Nv.Sig>, h: En(es, sg)) -> Lb(P.pick(s, Gh.val(sg, es)), Sz.msum(s, Sz.szs(Gh.te(es)))):
  match s es:
    case Nil{} _:
      {==}
    case Con{+b, +r} Gh.G.con{+t, +a, +c}:
      (h1, h2) = h
      lb.if(b, Gh.val(sg, a), P.pick(r, Gh.val(sg, c)), Sz.sz(Gh.tm(a)), Sz.msum(r, Sz.szs(Gh.te(c))), h1, pick.lb(r, c, sg, h2))
    case Con{+b, +r} Gh.G.lab{_}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.rfl{}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.opq{_}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.tup{_, _, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.bad{_}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.ref{_, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.fun{_, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.par{_, _, _, _, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.thk{_, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.nil{}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.arg{_, _, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))

# Lists of arguments
# ------------------

# the words of a partial application of the arguments l
def pw(+l: Cd.Val) -> Nat:
  Sp.List.words(l, 0n, w(l))

def two(+a: Nat, +b: Nat) -> {Nat.add(2n+a, 2n+b) == 4n+Nat.add(a, b) : Nat}:
  Equal.cong(Nat, Nat, n => 2n+n, Nat.add(a, 2n+b), 2n+Nat.add(a, b), Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), K.add_succ(a, 1n+b), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add_succ(a, b))))

def pw.con(+z: Cd.Val, r: Cd.Val) -> {pw(Cd.Val.con{z, r}) == Nat.add(2n+w(z), pw(r)) : Nat}:
  match r:
    case Cd.Val.nil{}:
      Equal.sym(Nat, Nat.add(2n+w(z), 0n), 2n+w(z), K.add_zero(2n+w(z)))
    case Cd.Val.lab{+y0}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.lab{y0})), 4n+Nat.add(w(z), w(Cd.Val.lab{y0})), two(w(z), w(Cd.Val.lab{y0})))
    case Cd.Val.rfl{}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.rfl{})), 4n+Nat.add(w(z), w(Cd.Val.rfl{})), two(w(z), w(Cd.Val.rfl{})))
    case Cd.Val.opq{}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.opq{})), 4n+Nat.add(w(z), w(Cd.Val.opq{})), two(w(z), w(Cd.Val.opq{})))
    case Cd.Val.tup{+y0, +y1, +y2}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.tup{y0, y1, y2})), 4n+Nat.add(w(z), w(Cd.Val.tup{y0, y1, y2})), two(w(z), w(Cd.Val.tup{y0, y1, y2})))
    case Cd.Val.fun{+y0, +y1, +y2}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.fun{y0, y1, y2})), 4n+Nat.add(w(z), w(Cd.Val.fun{y0, y1, y2})), two(w(z), w(Cd.Val.fun{y0, y1, y2})))
    case Cd.Val.exp{+y0, +y1}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.exp{y0, y1})), 4n+Nat.add(w(z), w(Cd.Val.exp{y0, y1})), two(w(z), w(Cd.Val.exp{y0, y1})))
    case Cd.Val.pap{+y0, +y1, +y2}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.pap{y0, y1, y2})), 4n+Nat.add(w(z), w(Cd.Val.pap{y0, y1, y2})), two(w(z), w(Cd.Val.pap{y0, y1, y2})))
    case Cd.Val.con{+y0, +y1}:
      Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(Cd.Val.con{y0, y1})), 4n+Nat.add(w(z), w(Cd.Val.con{y0, y1})), two(w(z), w(Cd.Val.con{y0, y1})))

# a list that is not empty
def w.app(+z: Cd.Val, r: Cd.Val, +f: Cd.Val, +x: Cd.Val) -> {w(Cd.Val.con{z, Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})}) == 2n+Nat.add(w(z), w(Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}}))) : Nat}:
  match r:
    case Cd.Val.lab{+y0}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{+y0, +y1, +y2}:
      {==}
    case Cd.Val.fun{+y0, +y1, +y2}:
      {==}
    case Cd.Val.exp{+y0, +y1}:
      {==}
    case Cd.Val.pap{+y0, +y1, +y2}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+y0, +y1}:
      {==}

def app.w(l: Cd.Val, +f: Cd.Val, +x: Cd.Val) -> Li.Le(w(Cd.Val.append(l, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})), Nat.add(pw(l), 2n+Nat.add(w(f), w(x)))):
  match l:
    case Cd.Val.con{+z, +r}:
      +a = Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})
      %Equal.sym(Nat, w(Cd.Val.con{z, a}), 2n+Nat.add(w(z), w(a)), w.app(z, r, f, x)) : Li.Le(_, Nat.add(pw(Cd.Val.con{z, r}), 2n+Nat.add(w(f), w(x))))
      %Equal.sym(Nat, pw(Cd.Val.con{z, r}), Nat.add(2n+w(z), pw(r)), pw.con(z, r)) : Li.Le(2n+Nat.add(w(z), w(a)), Nat.add(_, 2n+Nat.add(w(f), w(x))))
      Li.lin([w(z), w(a), pw(r), w(f), w(x)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (app.w(r, f, x), {==}))
    case Cd.Val.lab{+y0}:
      Li.lin([pw(Cd.Val.lab{y0}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Cd.Val.rfl{}:
      Li.lin([pw(Cd.Val.rfl{}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Cd.Val.opq{}:
      Li.lin([pw(Cd.Val.opq{}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Cd.Val.tup{+y0, +y1, +y2}:
      Li.lin([pw(Cd.Val.tup{y0, y1, y2}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.lin([pw(Cd.Val.fun{y0, y1, y2}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Cd.Val.exp{+y0, +y1}:
      Li.lin([pw(Cd.Val.exp{y0, y1}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.lin([pw(Cd.Val.pap{y0, y1, y2}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Cd.Val.nil{}:
      Li.lin([pw(Cd.Val.nil{}), w(f), w(x)], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})

def pw.app(l: Cd.Val, +f: Cd.Val, +x: Cd.Val) -> {pw(Cd.Val.append(l, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})) == 2n+w(Cd.Val.append(l, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})) : Nat}:
  match l:
    case Cd.Val.lab{+y0}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{+y0, +y1, +y2}:
      {==}
    case Cd.Val.fun{+y0, +y1, +y2}:
      {==}
    case Cd.Val.exp{+y0, +y1}:
      {==}
    case Cd.Val.pap{+y0, +y1, +y2}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+y0, +y1}:
      {==}

# one argument more
def args.go(+d: Bool, +l: Cd.Val, +x: Cd.Val, +s: Nat, +z: Nat, ih: Li.Le(Nat.add(Nat.mul(2n, pw(l)), 5n), Nat.mul(5n, s)), h: Li.Le(Nat.add(Nat.mul(2n, w(x)), 5n), Nat.mul(5n, z))) ->
  Li.Le(Nat.add(Nat.mul(2n, pw(Cd.Val.append(l, N.ar(d, x, Cd.Val.nil{})))), 5n), Nat.mul(5n, 1n+Nat.add(s, z))):
  +a = Cd.Val.append(l, N.ar(d, x, Cd.Val.nil{}))
  %Equal.sym(Nat, pw(a), 2n+w(a), pw.app(l, N.fl(d), x)) : Li.Le(Nat.add(Nat.mul(2n, _), 5n), Nat.mul(5n, 1n+Nat.add(s, z)))
  Li.lin([w(a), pw(l), w(x), s, z], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (app.w(l, N.fl(d), x), ih, h, {==}))

# a partial application of k
def args.pw(xs: Gh.G, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, h: An(xs, sg)) -> Li.Le(Nat.add(Nat.mul(2n, pw(Gh.vl(sg, xs))), 5n), Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(xs), k)))):
  match xs:
    case Gh.G.arg{+q, +a, +b}:
      (h1, h2) = h
      args.go(Cd.Quan.is_dead(q), Gh.vl(sg, b), Gh.val(sg, a), Sz.sz(Gh.rt(Gh.xa(b), k)), Sz.sz(Gh.tm(a)), args.pw(b, sg, k, h2), h1)
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

# the list itself
def list.pw(l: Cd.Val) -> Li.Le(w(l), pw(l)):
  match l:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{+y0}:
      Li.lin([w(Cd.Val.lab{y0})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.rfl{}:
      Li.lin([w(Cd.Val.rfl{})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.opq{}:
      Li.lin([w(Cd.Val.opq{})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.tup{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.tup{y0, y1, y2})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.fun{y0, y1, y2})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.exp{+y0, +y1}:
      Li.lin([w(Cd.Val.exp{y0, y1})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.lin([w(Cd.Val.pap{y0, y1, y2})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Cd.Val.con{+y0, +y1}:
      Li.lin([w(Cd.Val.con{y0, y1})], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})

# Values
# ------

def sz.pos(t: Bk.Term) -> Li.Le(1n, Sz.sz(t)):
  match t:
    case Bk.Term.Var{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Ref{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Ann{+z0, +z1}:
      Li.le.zero(Nat.add(Sz.sz(z0), Sz.sz(z1)))
    case Bk.Term.Let{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Typ{+z0}:
      Li.le.zero(Sz.sz(z0))
    case Bk.Term.Min{+z0, +z1}:
      Li.le.zero(Nat.add(Sz.sz(z0), Sz.sz(z1)))
    case Bk.Term.All{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Lam{+z0, +z1}:
      Li.le.zero(Sz.sz(z1))
    case Bk.Term.App{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Prj{+z0}:
      Li.le.zero(Sz.sz(z0))
    case Bk.Term.Enu{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Lab{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Efq{}:
      Li.le.zero(0n)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z0), Nat.add(Sz.sz(z1), Sz.sz(z2))))
    case Bk.Term.Rfl{}:
      Li.le.zero(0n)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z0), Nat.add(Sz.sz(z1), Sz.sz(z2))))

def nv.takes(u: Bk.Term, h: {El.Term.takes(u) == True{} : Bool}) -> {Sz.nv(u) == 1n : Nat}:
  match u:
    case Bk.Term.Var{_}:
      K.ff({0n == 1n : Nat}, h)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def nv.runs(u: Bk.Term, h: {Gh.runs(u) == True{} : Bool}) -> {Sz.nv(u) == 1n : Nat}:
  match u:
    case Bk.Term.Var{_}:
      K.ff({0n == 1n : Nat}, h)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# what the code of u captures, for a term u that is no variable
def cap(+u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, h: En(es, sg), e: {Sz.nv(u) == 1n : Nat}) ->
  Li.Le(Nat.add(Nat.mul(2n, Sp.Cell.words(ew(P.en1(P.pick(N.ms(Nv.Term.out(sg, u, Gh.tns(es), me, None{}, ds)), Gh.val(sg, es)))))), 5n), Nat.mul(5n, Sz.sz(El.Term.subst(u, Gh.te(es), 0n)))):
  +s = N.ms(Nv.Term.out(sg, u, Gh.tns(es), me, None{}, ds))
  +m = Sz.msum(s, Sz.szs(Gh.te(es)))
  +b = P.pick(s, Gh.val(sg, es))
  +nd = {(%e : Li.Le(Nat.add(_, m), Sz.sz(El.Term.subst(u, Gh.te(es), 0n))); Sz.out.sz(u, sg, Gh.tns(es), me, None{}, ds, Gh.te(es), 0n) : Li.Le(1n+m, Sz.sz(El.Term.subst(u, Gh.te(es), 0n)))) : Li.Le(1n+m, Sz.sz(El.Term.subst(u, Gh.te(es), 0n)))}
  Li.lin([Sp.Cell.words(ew(P.en1(b))), m, Sz.sz(El.Term.subst(u, Gh.te(es), 0n))], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}, Li.Hy{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}, {==}, (lb.cell(b, m, pick.lb(s, es, sg, h)), nd, {==}))

def Wg(g: Gh.G, m: Gh.Md, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match m:
    case Gh.Md.val{}:
      Vb(Gh.val(sg, g), Gh.tm(g))
    case Gh.Md.env{}:
      En(g, sg)
    case Gh.Md.args{}:
      An(g, sg)

def wg(g: Gh.G, m: Gh.Md, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.wfm(g, m, ds)) -> Wg(g, m, sg):
  match g m:
    case Gh.G.opq{+t} Gh.Md.val{}:
      Li.lin([Sz.sz(t)], [Li.Hy{5n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.k{5n}, Li.Ex.mul{5n, Li.Ex.v{0n}}, {==}, (sz.pos(t), {==}))
    case Gh.G.tup{+q, +a, +b} Gh.Md.val{}:
      (ha, hb) = h
      Li.lin([w(Gh.val(sg, a)), w(Gh.val(sg, b)), Sz.sz(Gh.tm(a)), Sz.sz(Gh.tm(b))], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, {==}, (wg(a, Gh.Md.val{}, ds, sg, ha), wg(b, Gh.Md.val{}, ds, sg, hb), {==}))
    case Gh.G.fun{+u, +es} Gh.Md.val{}:
      (hu, hs) = h
      cap(u, sg, es, None{}, L.arg0(), wg(es, Gh.Md.env{}, ds, sg, hs), nv.takes(u, hu))
    case Gh.G.thk{+u, +es} Gh.Md.val{}:
      (hu, hs) = h
      cap(u, sg, es, None{}, Nil{}, wg(es, Gh.Md.env{}, ds, sg, hs), nv.runs(u, hu))
    case Gh.G.par{+k, +v, +xs, +u, +e} Gh.Md.val{}:
      (_, _, _, hx) = h
      args.pw(xs, sg, k, wg(xs, Gh.Md.args{}, ds, sg, hx))
    case Gh.G.con{+t, +a, +b} Gh.Md.env{}:
      (_, ha, hb) = h
      (wg(a, Gh.Md.val{}, ds, sg, ha), wg(b, Gh.Md.env{}, ds, sg, hb))
    case Gh.G.arg{+q, +a, +b} Gh.Md.args{}:
      (_, ha, hb) = h
      (wg(a, Gh.Md.val{}, ds, sg, ha), wg(b, Gh.Md.args{}, ds, sg, hb))
    case Gh.G.nil{} Gh.Md.val{}:
      Empty.absurd(Vb(Cd.Val.nil{}, Gh.tm(Gh.G.nil{})), h)
    case Gh.G.con{+t, +a, +b} Gh.Md.val{}:
      Empty.absurd(Vb(Gh.val(sg, Gh.G.con{t, a, b}), Gh.tm(Gh.G.con{t, a, b})), h)
    case Gh.G.arg{+t, +a, +b} Gh.Md.val{}:
      Empty.absurd(Vb(Gh.val(sg, Gh.G.arg{t, a, b}), Gh.tm(Gh.G.arg{t, a, b})), h)
    case Gh.G.lab{_} Gh.Md.val{}:
      {==}
    case Gh.G.lab{_} Gh.Md.env{}:
      {==}
    case Gh.G.lab{_} Gh.Md.args{}:
      {==}
    case Gh.G.rfl{} Gh.Md.val{}:
      {==}
    case Gh.G.rfl{} Gh.Md.env{}:
      {==}
    case Gh.G.rfl{} Gh.Md.args{}:
      {==}
    case Gh.G.opq{_} Gh.Md.env{}:
      {==}
    case Gh.G.opq{_} Gh.Md.args{}:
      {==}
    case Gh.G.tup{_, _, _} Gh.Md.env{}:
      {==}
    case Gh.G.tup{_, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.bad{_} Gh.Md.val{}:
      {==}
    case Gh.G.bad{_} Gh.Md.env{}:
      {==}
    case Gh.G.bad{_} Gh.Md.args{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.val{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.fun{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.fun{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.par{_, _, _, _, _} Gh.Md.env{}:
      {==}
    case Gh.G.par{_, _, _, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.nil{} Gh.Md.env{}:
      {==}
    case Gh.G.nil{} Gh.Md.args{}:
      {==}
    case Gh.G.con{_, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.arg{_, _, _} Gh.Md.env{}:
      {==}

# the value g
def val(+g: Gh.G, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.wf(g, ds)) -> Vb(Gh.val(sg, g), Gh.tm(g)):
  wg(g, Gh.Md.val{}, ds, sg, h)

def env(+es: Gh.G, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.we(es, ds)) -> En(es, sg):
  wg(es, Gh.Md.env{}, ds, sg, h)

def args(+xs: Gh.G, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.wa(xs, ds)) -> An(xs, sg):
  wg(xs, Gh.Md.args{}, ds, sg, h)

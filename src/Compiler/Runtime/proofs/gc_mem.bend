# collector: words of a memory after writes
# =========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/numop.bend as Q

# Order
# -----

def lt.of(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> Sp.Lt(a, b):
  K.le.lt(a, b, h)

def lt.to(+a: Nat, +b: Nat, h: Sp.Lt(a, b)) -> Sp.Le(1n+a, b):
  K.lt.le(a, b, h)

# a < b: they are not the same, in both orders
def ne.lt(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> K.No(Nat.is_eq(a, b)):
  K.lt.ne(a, b, lt.of(a, b, h))

def ne.gt(+a: Nat, +b: Nat, h: Sp.Le(1n+b, a)) -> K.No(Nat.is_eq(a, b)):
  %Equal.sym(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), Q.neq.sym(a, b)) : K.No(_)
  ne.lt(b, a, h)

# a <= b or b < a
def le.or(a: Nat, b: Nat) -> Sp.Alt(Sp.Le(a, b), Sp.Le(1n+b, a)):
  match a b:
    case 0n +b0:
      Inl{K.le.of_zero(b0)}
    case 1n+(+p) 0n:
      Inr{K.le.of_zero(p)}
    case 1n+p 1n+q:
      le.or(p, q)

# One word
# --------

def get.same(m: List<&2, Nt.Wd>, a: Nat, +w: Nt.Wd) -> {Nt.Mem.get(Nt.Wds.set(m, a, w), a) == w : Nt.Wd}:
  match m a:
    case _ 0n:
      {==}
    case Nil{} 1n+p:
      get.same(m, p, w)
    case Con{_, rest} 1n+p:
      get.same(rest, p, w)

def get.other(m: List<&2, Nt.Wd>, a: Nat, b: Nat, +w: Nt.Wd, h: K.No(Nat.is_eq(a, b))) -> {Nt.Mem.get(Nt.Wds.set(m, a, w), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match m a b:
    case Nil{} 0n 0n:
      K.ft({w == Nt.Wd.raw{m} : Nt.Wd}, h)
    case _ 0n 1n+_:
      {==}
    case _ 1n+_ 0n:
      {==}
    case Nil{} 1n+p 1n+q:
      get.other(m, p, q, w, h)
    case Con{+x, _} 0n 0n:
      K.ft({w == x : Nt.Wd}, h)
    case Con{_, rest} 1n+p 1n+q:
      get.other(rest, p, q, w, h)

# Some words
# ----------

def words.eq(-w: Nt.Wd, -v: Nt.Wd, -ws: List<&2, Nt.Wd>, -vs: List<&2, Nt.Wd>, h: {w == v : Nt.Wd}, g: {ws == vs : List<&2, Nt.Wd>}) -> {Con{w, ws} == Con{v, vs} : List<&2, Nt.Wd>}:
  %h : {Con{w, ws} == Con{_, vs} : List<&2, Nt.Wd>}
  %g : {Con{w, ws} == Con{w, _} : List<&2, Nt.Wd>}
  {==}

# the k words from b on, after a write to the word a, which is not one of them
def words.low(k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +b: Nat, +h: Sp.Le(Nat.add(k, b), a)) ->
  {Hp.Mem.words(k, Nt.Wds.set(m, a, w), b) == Hp.Mem.words(k, m, b) : List<&2, Nt.Wd>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      words.eq(Nt.Mem.get(Nt.Wds.set(m, a, w), b), Nt.Mem.get(m, b), Hp.Mem.words(p, Nt.Wds.set(m, a, w), 1n+b), Hp.Mem.words(p, m, 1n+b),
        get.other(m, a, b, w, ne.gt(a, b, L.le([a, b, p], [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}, L.V{0n}}], L.P{L.C{1n}, L.V{1n}}, L.V{0n}, (h, {==})))),
        words.low(p, m, a, w, 1n+b, L.le([a, b, p], [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}, L.V{0n}}], L.P{L.V{2n}, L.P{L.C{1n}, L.V{1n}}}, L.V{0n}, (h, {==}))))

def words.high(k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +b: Nat, +h: Sp.Le(1n+a, b)) ->
  {Hp.Mem.words(k, Nt.Wds.set(m, a, w), b) == Hp.Mem.words(k, m, b) : List<&2, Nt.Wd>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      words.eq(Nt.Mem.get(Nt.Wds.set(m, a, w), b), Nt.Mem.get(m, b), Hp.Mem.words(p, Nt.Wds.set(m, a, w), 1n+b), Hp.Mem.words(p, m, 1n+b),
        get.other(m, a, b, w, ne.lt(a, b, h)), words.high(p, m, a, w, 1n+b, K.le.succ(1n+a, b, h)))

def len(ws: List<&2, Nt.Wd>) -> Nat:
  List.length(&2, Nt.Wd, ws)

# the same after a write of the words vs from a on
def put.low(vs: List<&2, Nt.Wd>, +k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +h: Sp.Le(Nat.add(k, b), a)) ->
  {Hp.Mem.words(k, Nt.Mem.put(vs, m, a), b) == Hp.Mem.words(k, m, b) : List<&2, Nt.Wd>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      %words.low(k, m, a, v, b, h) : {Hp.Mem.words(k, Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), b) == _ : List<&2, Nt.Wd>}
      put.low(rest, k, Nt.Wds.set(m, a, v), 1n+a, b, K.le.succ(Nat.add(k, b), a, h))

def put.high(vs: List<&2, Nt.Wd>, +k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +h: Sp.Le(Nat.add(len(vs), a), b)) ->
  {Hp.Mem.words(k, Nt.Mem.put(vs, m, a), b) == Hp.Mem.words(k, m, b) : List<&2, Nt.Wd>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      +n = len(rest)
      %words.high(k, m, a, v, b, L.le([n, a, b], [L.F{L.p.P2(), L.V{2n}}], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, (h, {==}))) : {Hp.Mem.words(k, Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), b) == _ : List<&2, Nt.Wd>}
      put.high(rest, k, Nt.Wds.set(m, a, v), 1n+a, b, L.le([n, a, b], [L.F{L.p.P2(), L.V{2n}}], L.p.P(), L.V{2n}, (h, {==})))

# one word of them
def get.low(+vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +h: Sp.Le(1n+b, a)) -> {Nt.Mem.get(Nt.Mem.put(vs, m, a), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  %put.low(vs, 1n, m, a, b, h) : {Nt.Mem.get(Hp.Mem.words(1n, Nt.Mem.put(vs, m, a), b), 0n) == Nt.Mem.get(_, 0n) : Nt.Wd}
  {==}

# the words that were written
def Hp.put.words(vs, m, a):
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      words.eq(Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), a), v, Hp.Mem.words(len(rest), Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), 1n+a), rest,
        (%get.same(m, a, v) : {Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), a) == _ : Nt.Wd}; get.low(rest, Nt.Wds.set(m, a, v), 1n+a, a, K.le.refl(a))),
        Hp.put.words(rest, Nt.Wds.set(m, a, v), 1n+a))

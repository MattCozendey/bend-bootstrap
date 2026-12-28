# collector: words of a memory after writes
# =========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L

# Order
# -----

def lt.of(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> Sp.Lt(a, b):
  K.le.lt(a, b, h)

def lt.to(+a: Nat, +b: Nat, h: Sp.Lt(a, b)) -> Sp.Le(1n+a, b):
  K.lt.le(a, b, h)

def eq.flip(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.flip(p, q)

# a < b: they are not the same, in both orders
def ne.lt(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  K.lt.ne(a, b, lt.of(a, b, h))

def ne.gt(+a: Nat, +b: Nat, h: Sp.Le(1n+b, a)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), eq.flip(a, b)) : {_ == False{} : Bool}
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
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      get.same(Nil{}, p, w)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      get.same(rest, p, w)

def get.other(m: List<&2, Nt.Wd>, a: Nat, b: Nat, +w: Nt.Wd, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nt.Mem.get(Nt.Wds.set(m, a, w), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match m a b:
    case Nil{} 0n 0n:
      K.ft({w == Nt.Wd.raw{Nil{}} : Nt.Wd}, h)
    case Nil{} 0n 1n+_:
      {==}
    case Nil{} 1n+_ 0n:
      {==}
    case Nil{} 1n+p 1n+q:
      get.other(Nil{}, p, q, w, h)
    case Con{+x, _} 0n 0n:
      K.ft({w == x : Nt.Wd}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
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
        get.other(m, a, b, w, ne.gt(a, b, L.lin([a, b, p], L.P{L.C{1n}, L.V{1n}}, L.V{0n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}, L.V{0n}}], (h, Unit{}), {==}))),
        words.low(p, m, a, w, 1n+b, L.lin([a, b, p], L.P{L.V{2n}, L.P{L.C{1n}, L.V{1n}}}, L.V{0n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}, L.V{0n}}], (h, Unit{}), {==})))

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
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), b), Hp.Mem.words(k, Nt.Wds.set(m, a, v), b), Hp.Mem.words(k, m, b),
        put.low(rest, k, Nt.Wds.set(m, a, v), 1n+a, b, K.le.succ(Nat.add(k, b), a, h)), words.low(k, m, a, v, b, h))

def put.high(vs: List<&2, Nt.Wd>, +k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +h: Sp.Le(Nat.add(len(vs), a), b)) ->
  {Hp.Mem.words(k, Nt.Mem.put(vs, m, a), b) == Hp.Mem.words(k, m, b) : List<&2, Nt.Wd>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      +n = len(rest)
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), b), Hp.Mem.words(k, Nt.Wds.set(m, a, v), b), Hp.Mem.words(k, m, b),
        put.high(rest, k, Nt.Wds.set(m, a, v), 1n+a, b, L.lin([n, a, b], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (h, Unit{}), {==})),
        words.high(k, m, a, v, b, L.lin([n, a, b], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (h, Unit{}), {==})))

# one word of them
def get.low(+vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +h: Sp.Le(1n+b, a)) -> {Nt.Mem.get(Nt.Mem.put(vs, m, a), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, Nt.Mem.put(vs, m, a), b), Hp.Mem.words(1n, m, b), put.low(vs, 1n, m, a, b, h))

def get.high(+vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +h: Sp.Le(Nat.add(len(vs), a), b)) -> {Nt.Mem.get(Nt.Mem.put(vs, m, a), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, Nt.Mem.put(vs, m, a), b), Hp.Mem.words(1n, m, b), put.high(vs, 1n, m, a, b, h))

# the words that were written
def Hp.put.words(vs, m, a):
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      words.eq(Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), a), v, Hp.Mem.words(len(rest), Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), 1n+a), rest,
        Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(m, a, v), 1n+a), a), Nt.Mem.get(Nt.Wds.set(m, a, v), a), v,
          get.low(rest, Nt.Wds.set(m, a, v), 1n+a, a, K.le.refl(a)), get.same(m, a, v)),
        Hp.put.words(rest, Nt.Wds.set(m, a, v), 1n+a))

# Link: the words of a new cell in the memory
# ===========================================
#
# Put: the memory of Native with the words of a new cell. Store: the bytes of the host with them.

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./state.bend as Sa
import ./writes.bend as Wr
import ./ins_store.bend as Iw

# Memory
# ------
#
# The code writes the last word first, Native the first one.

# m with the words us from the address i + a on
def Put(us: Sa.Wds(), +a: Nat, +i: Nat, m: Sa.Wds()) -> Sa.Wds():
  match us:
    case Nil{}:
      m
    case Con{w, rest}:
      Nt.Wds.set(Put(rest, a, 1n+i, m), Nat.add(i, a), w)

def set.swap(ws: Sa.Wds(), i: Nat, j: Nat, +v: Nt.Wd, +w: Nt.Wd, h: {Nat.is_eq(i, j) == False{} : Bool}) -> {Nt.Wds.set(Nt.Wds.set(ws, i, v), j, w) == Nt.Wds.set(Nt.Wds.set(ws, j, w), i, v) : Sa.Wds()}:
  match ws i j:
    case Nil{} 0n 0n:
      K.ft({[w] == [v] : Sa.Wds()}, h)
    case Nil{} 0n 1n+_:
      {==}
    case Nil{} 1n+_ 0n:
      {==}
    case Nil{} 1n++p 1n++q:
      Equal.cong(Sa.Wds(), Sa.Wds(), l => Con{Nt.Wd.raw{Nil{}}, l}, Nt.Wds.set(Nt.Wds.set(Nil{}, p, v), q, w), Nt.Wds.set(Nt.Wds.set(Nil{}, q, w), p, v), set.swap(Nil{}, p, q, v, w, h))
    case Con{+x, +rest} 0n 0n:
      K.ft({Con{w, rest} == Con{v, rest} : Sa.Wds()}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{+x, +rest} 1n++p 1n++q:
      Equal.cong(Sa.Wds(), Sa.Wds(), l => Con{x, l}, Nt.Wds.set(Nt.Wds.set(rest, p, v), q, w), Nt.Wds.set(Nt.Wds.set(rest, q, w), p, v), set.swap(rest, p, q, v, w, h))

def put.past(us: Sa.Wds(), +a: Nat, +i: Nat, +j: Nat, +m: Sa.Wds(), +w: Nt.Wd, +l: {Nat.is_lt(j, Nat.add(i, a)) == True{} : Bool}) -> {Put(us, a, i, Nt.Wds.set(m, j, w)) == Nt.Wds.set(Put(us, a, i, m), j, w) : Sa.Wds()}:
  match us:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Sa.Wds(), Nt.Wds.set(Put(rest, a, 1n+i, Nt.Wds.set(m, j, w)), Nat.add(i, a), x), Nt.Wds.set(Nt.Wds.set(Put(rest, a, 1n+i, m), j, w), Nat.add(i, a), x), Nt.Wds.set(Nt.Wds.set(Put(rest, a, 1n+i, m), Nat.add(i, a), x), j, w),
        Equal.cong(Sa.Wds(), Sa.Wds(), y => Nt.Wds.set(y, Nat.add(i, a), x), Put(rest, a, 1n+i, Nt.Wds.set(m, j, w)), Nt.Wds.set(Put(rest, a, 1n+i, m), j, w), put.past(rest, a, 1n+i, j, m, w, K.lt.le.lt(j, Nat.add(i, a), 1n+Nat.add(i, a), l, K.lt.weak(Nat.add(i, a), 1n+Nat.add(i, a), Sa.next(Nat.add(i, a)))))),
        set.swap(Put(rest, a, 1n+i, m), j, Nat.add(i, a), w, x, K.lt.ne(j, Nat.add(i, a), l)))

def put.native(us: Sa.Wds(), +a: Nat, +i: Nat, +m: Sa.Wds()) -> {Nt.Mem.put(us, m, Nat.add(i, a)) == Put(us, a, i, m) : Sa.Wds()}:
  match us:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Sa.Wds(), Nt.Mem.put(rest, Nt.Wds.set(m, Nat.add(i, a), w), 1n+Nat.add(i, a)), Put(rest, a, 1n+i, Nt.Wds.set(m, Nat.add(i, a), w)), Nt.Wds.set(Put(rest, a, 1n+i, m), Nat.add(i, a), w),
        put.native(rest, a, 1n+i, Nt.Wds.set(m, Nat.add(i, a), w)), put.past(rest, a, 1n+i, Nat.add(i, a), m, w, Sa.next(Nat.add(i, a))))

# The words of the expressions
# ----------------------------

# xs are the halves of the words us, which are those of the expressions es
def Fit(+n: Nu.Nums, es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els()) -> Data:
  match es us xs:
    case Nil{} Nil{} Nil{}:
      Unit
    case Con{_, er} Con{+w, ur} Con{Fg.El.w{+hi, +lo}, xr}:
      K.P2(Re.Is(n, w, hi, lo), Fit(n, er, ur, xr))
    case _ _ _:
      {False{} == True{} : Bool}

# the bytes mem with the words xs from the address a + i on
def Store(xs: Pc.Els(), +a: Nat, +i: Nat, mem: Mm.Wasm.Bytes()) -> Mm.Wasm.Bytes():
  match xs:
    case Con{Fg.El.w{hi, lo}, rest}:
      A.Mem.set(Nat.add(a, i), Store(rest, a, 1n+i, mem), H.W64(hi, lo))
    case _:
      mem

def bound.next(+k: Nat, +i: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(1n+Nat.add(k, Nat.add(i, a)), b) == True{} : Bool}) -> {Nat.is_le(Nat.add(k, Nat.add(1n+i, a)), b) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(k, 1n+Nat.add(i, a)), 1n+Nat.add(k, Nat.add(i, a)), K.add.succ(k, Nat.add(i, a))) : {Nat.is_le(_, b) == True{} : Bool}
  h

def bound.has(+k: Nat, +i: Nat, +a: Nat, +pages: Nat, h: {Nat.is_le(1n+Nat.add(k, Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}) -> A.Has(pages, Nat.add(i, a)):
  K.lt.le.lt(Nat.add(i, a), 1n+Nat.add(k, Nat.add(i, a)), A.Pages.words(pages), K.le.lt(Nat.add(i, a), 1n+Nat.add(k, Nat.add(i, a)), Co.add.r(k, Nat.add(i, a))), h)

def put.one(+w: Nt.Wd, +hi: U32, +lo: U32, +a: Nat, +i: Nat, +pages: Nat, +m: Sa.Wds(), +mem: Mm.Wasm.Bytes(), -n: Nu.Nums, +few: A.Few(pages), +has: A.Has(pages, Nat.add(i, a)), ri: Re.Is(n, w, hi, lo), r: K.P2(Sa.InMem(m, 0n, pages), Sa.Mems(m, 0n, mem, n))) ->
  K.P2(Sa.InMem(Nt.Wds.set(m, Nat.add(i, a), w), 0n, pages), Sa.Mems(Nt.Wds.set(m, Nat.add(i, a), w), 0n, A.Mem.set(Nat.add(a, i), mem, H.W64(hi, lo)), n)):
  (+q, r2) = r
  (Wr.set.in(m, Nat.add(i, a), w, pages, q, has), Iw.mems.store(m, a, i, pages, mem, w, hi, lo, n, few, (%K.add.comm(i, a) : A.Has(pages, _); has : A.Has(pages, Nat.add(a, i))), q, r2, ri))

# the state of Native after the words are written
def put.mems(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +a: Nat, +i: Nat, +pages: Nat, +m: Sa.Wds(), +mem: Mm.Wasm.Bytes(), -n: Nu.Nums, +few: A.Few(pages), h: Fit(n, es, us, xs), +b: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool},
  q: Sa.InMem(m, 0n, pages), r: Sa.Mems(m, 0n, mem, n)) -> K.P2(Sa.InMem(Put(us, a, i, m), 0n, pages), Sa.Mems(Put(us, a, i, m), 0n, Store(xs, a, i, mem), n)):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      (q, r)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (ri, h2) = h
      put.one(w, hi, lo, a, i, pages, Put(ur, a, 1n+i, m), Store(xr, a, 1n+i, mem), n, few, bound.has(Sa.Len(ur), i, a, pages, b), ri, put.mems(er, ur, xr, a, 1n+i, pages, m, mem, n, few, h2, bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), b), q, r))
    case Nil{} Nil{} Con{+x, +xr}:
      K.ff(K.P2(Sa.InMem(Put(Nil{}, a, i, m), 0n, pages), Sa.Mems(Put(Nil{}, a, i, m), 0n, Store(Con{x, xr}, a, i, mem), n)), h)
    case Nil{} Con{+w, +ur} +xs0:
      K.ff(K.P2(Sa.InMem(Put(Con{w, ur}, a, i, m), 0n, pages), Sa.Mems(Put(Con{w, ur}, a, i, m), 0n, Store(xs0, a, i, mem), n)), h)
    case Con{+e, +er} Nil{} +xs0:
      K.ff(K.P2(Sa.InMem(Put(Nil{}, a, i, m), 0n, pages), Sa.Mems(Put(Nil{}, a, i, m), 0n, Store(xs0, a, i, mem), n)), h)
    case Con{+e, +er} Con{+w, +ur} Nil{}:
      K.ff(K.P2(Sa.InMem(Put(Con{w, ur}, a, i, m), 0n, pages), Sa.Mems(Put(Con{w, ur}, a, i, m), 0n, Store(Nil{}, a, i, mem), n)), h)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.u{+x}, +xr}:
      K.ff(K.P2(Sa.InMem(Put(Con{w, ur}, a, i, m), 0n, pages), Sa.Mems(Put(Con{w, ur}, a, i, m), 0n, Store(Con{Fg.El.u{x}, xr}, a, i, mem), n)), h)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.t{+x}, +xr}:
      K.ff(K.P2(Sa.InMem(Put(Con{w, ur}, a, i, m), 0n, pages), Sa.Mems(Put(Con{w, ur}, a, i, m), 0n, Store(Con{Fg.El.t{x}, xr}, a, i, mem), n)), h)

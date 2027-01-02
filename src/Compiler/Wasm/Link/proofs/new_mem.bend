# Link: the words of a new cell in the memory
# ===========================================
#
# Put: the memory of Native with the words of a new cell. Store: the bytes of the host with them.

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./state.bend as Sa
import ./writes.bend as Wr
import ./ins_store.bend as Iw
import ../../../../Shared/proofs/arith.bend as A1
import ../../shared/proofs/memstep.bend as Me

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

def set.swap(ws: Sa.Wds(), i: Nat, j: Nat, +v: Nt.Wd, +w: Nt.Wd, h: K.No(Nat.is_eq(i, j))) -> {Nt.Wds.set(Nt.Wds.set(ws, i, v), j, w) == Nt.Wds.set(Nt.Wds.set(ws, j, w), i, v) : Sa.Wds()}:
  match ws i j:
    case Nil{} 0n 0n:
      K.ft({[w] == [v] : Sa.Wds()}, h)
    case _ 0n 1n+_:
      {==}
    case _ 1n+_ 0n:
      {==}
    case Nil{} 1n++p 1n++q:
      %set.swap(ws, p, q, v, w, h) : {Con{Nt.Wd.raw{ws}, Nt.Wds.set(Nt.Wds.set(ws, p, v), q, w)} == Con{Nt.Wd.raw{ws}, _} : Sa.Wds()}
      {==}
    case Con{_, +rest} 0n 0n:
      K.ft({Con{w, rest} == Con{v, rest} : Sa.Wds()}, h)
    case Con{+x, +rest} 1n++p 1n++q:
      %set.swap(rest, p, q, v, w, h) : {Con{x, Nt.Wds.set(Nt.Wds.set(rest, p, v), q, w)} == Con{x, _} : Sa.Wds()}
      {==}

def put.past(us: Sa.Wds(), +a: Nat, +i: Nat, +j: Nat, +m: Sa.Wds(), +w: Nt.Wd, +l: K.Yes(Nat.is_lt(j, Nat.add(i, a)))) -> {Put(us, a, i, Nt.Wds.set(m, j, w)) == Nt.Wds.set(Put(us, a, i, m), j, w) : Sa.Wds()}:
  match us:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t1 = Nt.Wds.set(Put(rest, a, 1n+i, Nt.Wds.set(m, j, w)), Nat.add(i, a), x)
      %set.swap(Put(rest, a, 1n+i, m), j, Nat.add(i, a), w, x, K.lt.ne(j, Nat.add(i, a), l)) : {t1 == _ : Sa.Wds()}
      %put.past(rest, a, 1n+i, j, m, w, K.lt.le.lt(j, Nat.add(i, a), 1n+Nat.add(i, a), l, K.lt.weak(Nat.add(i, a), 1n+Nat.add(i, a), A1.lt.next(Nat.add(i, a))))) : {t1 == Nt.Wds.set(_, Nat.add(i, a), x) : Sa.Wds()}
      {==}

def put.native(us: Sa.Wds(), +a: Nat, +i: Nat, +m: Sa.Wds()) -> {Nt.Mem.put(us, m, Nat.add(i, a)) == Put(us, a, i, m) : Sa.Wds()}:
  match us:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      %put.past(rest, a, 1n+i, Nat.add(i, a), m, w, A1.lt.next(Nat.add(i, a))) : {Nt.Mem.put(rest, Nt.Wds.set(m, Nat.add(i, a), w), 1n+Nat.add(i, a)) == _ : Sa.Wds()}
      put.native(rest, a, 1n+i, Nt.Wds.set(m, Nat.add(i, a), w))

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
      K.Yes(False{})

# the bytes mem with the words xs from the address a + i on
def Store(xs: Pc.Els(), +a: Nat, +i: Nat, mem: Mm.Wasm.Bytes) -> Mm.Wasm.Bytes:
  match xs:
    case Con{Fg.El.w{hi, lo}, rest}:
      A.Mem.set(Nat.add(a, i), Store(rest, a, 1n+i, mem), H.W64(hi, lo))
    case _:
      mem


def bound.next(+k: Nat, +i: Nat, +a: Nat, +b: Nat, h: K.Yes(Nat.is_le(1n+Nat.add(k, Nat.add(i, a)), b))) -> K.Yes(Nat.is_le(Nat.add(k, Nat.add(1n+i, a)), b)):
  %Equal.sym(Nat, Nat.add(k, 1n+Nat.add(i, a)), 1n+Nat.add(k, Nat.add(i, a)), K.add.succ(k, Nat.add(i, a))) : K.Yes(Nat.is_le(_, b))
  h

# the state of Native after the words are written
def put.mems(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +a: Nat, +i: Nat, +pages: Nat, +m: Sa.Wds(), +mem: Mm.Wasm.Bytes, -n: Nu.Nums, +few: A.Few(pages), h: Fit(n, es, us, xs), +b: Sa.Yes.words(us, i, a, pages),
  q: Sa.InMem(m, 0n, pages), r: Sa.Mems(m, 0n, mem, n)) -> K.P2(Sa.InMem(Put(us, a, i, m), 0n, pages), Sa.Mems(Put(us, a, i, m), 0n, Store(xs, a, i, mem), n)):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      (q, r)
    case Con{_, +er} Con{+w, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (ri, h2) = h
      +t3 = Store(xr, a, 1n+i, mem)
      +t2 = A1.lt.back(Sa.Len(ur), Nat.add(i, a), A.Pages.words(pages), b)
      +t1 = Put(ur, a, 1n+i, m)
      {\{Tuple: +q2 => r2 => (Wr.set.in(t1, Nat.add(i, a), w, pages, q2, t2), Iw.mems.store(t1, a, i, pages, t3, w, hi, lo, n, few, (%K.add.comm(i, a) : A.Has(pages, _); t2 : A.Has(pages, Nat.add(a, i))), q2, r2, ri)); \{}} : @r3: K.P2(Sa.InMem(t1, 0n, pages), Sa.Mems(t1, 0n, t3, n)) -> K.P2(Sa.InMem(Nt.Wds.set(t1, Nat.add(i, a), w), 0n, pages), Sa.Mems(Nt.Wds.set(t1, Nat.add(i, a), w), 0n, A.Mem.set(Nat.add(a, i), t3, H.W64(hi, lo)), n))}(put.mems(er, ur, xr, a, 1n+i, pages, m, mem, n, few, h2, bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), b), q, r))
    case Nil{} Nil{} Con{_, _}:
      K.ff(K.P2(Sa.InMem(Put(es, a, i, m), 0n, pages), Sa.Mems(Put(es, a, i, m), 0n, Store(xs, a, i, mem), n)), h)
    case Nil{} Con{_, _} +xs0:
      K.ff(K.P2(Sa.InMem(Put(us, a, i, m), 0n, pages), Sa.Mems(Put(us, a, i, m), 0n, Store(xs0, a, i, mem), n)), h)
    case Con{_, _} Nil{} +xs0:
      K.ff(K.P2(Sa.InMem(Put(us, a, i, m), 0n, pages), Sa.Mems(Put(us, a, i, m), 0n, Store(xs0, a, i, mem), n)), h)
    case Con{_, _} Con{_, _} Nil{}:
      K.ff(K.P2(Sa.InMem(Put(us, a, i, m), 0n, pages), Sa.Mems(Put(us, a, i, m), 0n, Store(xs, a, i, mem), n)), h)
    case Con{_, _} Con{_, _} Con{Fg.El.u{_}, _}:
      K.ff(K.P2(Sa.InMem(Put(us, a, i, m), 0n, pages), Sa.Mems(Put(us, a, i, m), 0n, Store(xs, a, i, mem), n)), h)
    case Con{_, _} Con{_, _} Con{Fg.El.t{_}, _}:
      K.ff(K.P2(Sa.InMem(Put(us, a, i, m), 0n, pages), Sa.Mems(Put(us, a, i, m), 0n, Store(xs, a, i, mem), n)), h)

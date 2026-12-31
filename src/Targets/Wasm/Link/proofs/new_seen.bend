# Link: the words of a new cell are in the memory
# ===============================================
#
# stored: the words that the code has written are where the code reads them.

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./new_mem.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms

# The words in the memory
# -----------------------

# the words xs are in the memory mem from the address a + i on
def Stored(xs: Pc.Els(), +a: Nat, +i: Nat, +mem: Mm.Wasm.Bytes()) -> Data:
  match xs:
    case Con{Fg.El.w{hi, lo}, rest}:
      K.P2({A.Mem.word(Nat.add(a, i), mem) == H.W64(hi, lo) : Word(Nms.n64())}, Stored(rest, a, 1n+i, mem))
    case _:
      Unit

def apart(+a: Nat, +j: Nat, +i: Nat, l: {Nat.is_lt(j, i) == True{} : Bool}) -> {Nat.is_eq(Nat.add(a, j), Nat.add(a, i)) == False{} : Bool}:
  K.lt.ne(Nat.add(a, j), Nat.add(a, i), K.le.lt(Nat.add(a, j), Nat.add(a, i), (%K.add.succ(a, j) : {Nat.is_le(_, Nat.add(a, i)) == True{} : Bool}; K.le.mono(a, 1n+j, i, K.lt.le(j, i, l)) : {Nat.is_le(1n+Nat.add(a, j), Nat.add(a, i)) == True{} : Bool})))

# a write before them changes none of them
def kept(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +a: Nat, +i: Nat, +j: Nat, +pages: Nat, +mem: Mm.Wasm.Bytes(), +v: Word(Nms.n64()), -n: Nu.Nums, +few: A.Few(pages), fit: Nm.Fit(n, es, us, xs), +b: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool},
  +l: {Nat.is_lt(j, i) == True{} : Bool}, +hj: A.Has(pages, Nat.add(a, j)), s: Stored(xs, a, i, mem)) -> Stored(xs, a, i, A.Mem.set(Nat.add(a, j), mem, v)):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      Unit{}
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (_, fit2) = fit
      (s1, s2) = s
      +has = {(%K.add.comm(i, a) : A.Has(pages, _); Nm.bound.has(Sa.Len(ur), i, a, pages, b) : A.Has(pages, Nat.add(a, i))) : A.Has(pages, Nat.add(a, i))}
      (Equal.trans(Word(Nms.n64()), A.Mem.word(Nat.add(a, i), A.Mem.set(Nat.add(a, j), mem, v)), A.Mem.word(Nat.add(a, i), mem), H.W64(hi, lo), Sa.word.other(Nat.add(a, j), Nat.add(a, i), pages, mem, v, few, hj, has, apart(a, j, i, l)), s1),
        kept(er, ur, xr, a, 1n+i, j, pages, mem, v, n, few, fit2, Nm.bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), b), K.lt.le.lt(j, i, 1n+i, l, K.lt.weak(i, 1n+i, K.lt.next(i))), hj, s2))
    case Nil{} Nil{} Con{+x, +xr}:
      K.ff(Stored(Con{x, xr}, a, i, A.Mem.set(Nat.add(a, j), mem, v)), fit)
    case Nil{} Con{+w, +ur} +xs0:
      K.ff(Stored(xs0, a, i, A.Mem.set(Nat.add(a, j), mem, v)), fit)
    case Con{+e, +er} Nil{} +xs0:
      K.ff(Stored(xs0, a, i, A.Mem.set(Nat.add(a, j), mem, v)), fit)
    case Con{+e, +er} Con{+w, +ur} Nil{}:
      K.ff(Stored(Nil{}, a, i, A.Mem.set(Nat.add(a, j), mem, v)), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.u{+x}, +xr}:
      K.ff(Stored(Con{Fg.El.u{x}, xr}, a, i, A.Mem.set(Nat.add(a, j), mem, v)), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.t{+x}, +xr}:
      K.ff(Stored(Con{Fg.El.t{x}, xr}, a, i, A.Mem.set(Nat.add(a, j), mem, v)), fit)

# the words are there after the code writes them
def stored(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +a: Nat, +i: Nat, +pages: Nat, +mem: Mm.Wasm.Bytes(), -n: Nu.Nums, +few: A.Few(pages), +fit: Nm.Fit(n, es, us, xs), +b: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}) -> Stored(xs, a, i, Nm.Store(xs, a, i, mem)):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      Unit{}
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (_, +fit2) = fit
      +has = {(%K.add.comm(i, a) : A.Has(pages, _); Nm.bound.has(Sa.Len(ur), i, a, pages, b) : A.Has(pages, Nat.add(a, i))) : A.Has(pages, Nat.add(a, i))}
      +b2 = Nm.bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), b)
      (A.word.set(Nat.add(a, i), Nm.Store(xr, a, 1n+i, mem), H.W64(hi, lo)), kept(er, ur, xr, a, 1n+i, i, pages, Nm.Store(xr, a, 1n+i, mem), H.W64(hi, lo), n, few, fit2, b2, K.lt.next(i), has, stored(er, ur, xr, a, 1n+i, pages, mem, n, few, fit2, b2)))
    case Nil{} Nil{} Con{+x, +xr}:
      K.ff(Stored(Con{x, xr}, a, i, Nm.Store(Con{x, xr}, a, i, mem)), fit)
    case Nil{} Con{+w, +ur} +xs0:
      K.ff(Stored(xs0, a, i, Nm.Store(xs0, a, i, mem)), fit)
    case Con{+e, +er} Nil{} +xs0:
      K.ff(Stored(xs0, a, i, Nm.Store(xs0, a, i, mem)), fit)
    case Con{+e, +er} Con{+w, +ur} Nil{}:
      K.ff(Stored(Nil{}, a, i, Nm.Store(Nil{}, a, i, mem)), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.u{+x}, +xr}:
      K.ff(Stored(Con{Fg.El.u{x}, xr}, a, i, Nm.Store(Con{Fg.El.u{x}, xr}, a, i, mem)), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.t{+x}, +xr}:
      K.ff(Stored(Con{Fg.El.t{x}, xr}, a, i, Nm.Store(Con{Fg.El.t{x}, xr}, a, i, mem)), fit)

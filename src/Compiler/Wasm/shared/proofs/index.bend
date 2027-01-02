# Facts about Wasm: items by index
# ================================
#
# The model counts and finds items with an U32. With the number U32.from_nat(i)
# that is Base's List.get and List.set at i, when 32 bits hold i.

import Base
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U321

# Counters
# --------

# Execution
# ---------

def at(-A: Data, xs: List<&2, A>, i: Nat, +h: K.Yes(N.fits(32n, i))) -> {Ex.Wasm.at(A, xs, U32.from_nat(i)) == List.get(&2, A, xs, i) : Maybe<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, U321.succ.zero(p, h)) :
        {Ex.Wasm.at.if(A, _, x, u => Ex.Wasm.at(A, rest, U32.sub(U32.from_nat(1n+p), 1))) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), U321.succ.pred(p)) : {Ex.Wasm.at(A, rest, _) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      at(A, rest, p, N.fits.pred(32n, p, h))

def put(-A: Data, xs: List<&2, A>, i: Nat, +y: A, +h: K.Yes(N.fits(32n, i))) -> {Ex.Wasm.put(A, xs, U32.from_nat(i), y) == List.set(&2, A, xs, i, y) : List<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, U321.succ.zero(p, h)) :
        {Ex.Wasm.put.if(A, _, x, y, rest, u => Ex.Wasm.put(A, rest, U32.sub(U32.from_nat(1n+p), 1), y)) == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), U321.succ.pred(p)) : {Con{x, Ex.Wasm.put(A, rest, _, y)} == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      %put(A, rest, p, y, N.fits.pred(32n, p, h)) : {Con{x, Ex.Wasm.put(A, rest, U32.from_nat(p), y)} == Con{x, _} : List<&2, A>}
      {==}

# Validation
# ----------

def vat(-A: Data, xs: List<&2, A>, i: Nat, +h: K.Yes(N.fits(32n, i))) -> {Vd.Wasm.at(A, xs, U32.from_nat(i)) == List.get(&2, A, xs, i) : Maybe<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, U321.succ.zero(p, h)) :
        {Vd.Wasm.at.if(A, _, x, u => Vd.Wasm.at(A, rest, U32.sub(U32.from_nat(1n+p), 1))) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), U321.succ.pred(p)) : {Vd.Wasm.at(A, rest, _) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      vat(A, rest, p, N.fits.pred(32n, p, h))

def vput(-A: Data, xs: List<&2, A>, i: Nat, +y: A, +h: K.Yes(N.fits(32n, i))) -> {Vd.Wasm.put(A, xs, U32.from_nat(i), y) == List.set(&2, A, xs, i, y) : List<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, U321.succ.zero(p, h)) :
        {Vd.Wasm.put.if(A, _, x, y, rest, u => Vd.Wasm.put(A, rest, U32.sub(U32.from_nat(1n+p), 1), y)) == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), U321.succ.pred(p)) : {Con{x, Vd.Wasm.put(A, rest, _, y)} == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      %vput(A, rest, p, y, N.fits.pred(32n, p, h)) : {Con{x, Vd.Wasm.put(A, rest, U32.from_nat(p), y)} == Con{x, _} : List<&2, A>}
      {==}

# Get and set
# -----------

def get.set(-A: Data, xs: List<&2, A>, i: Nat, +y: A, h: K.Yes(Nat.is_lt(i, List.length(&2, A, xs)))) -> {List.get(&2, A, List.set(&2, A, xs, i, y), i) == Some{y} : Maybe<&2, A>}:
  match xs i:
    case Nil{} 0n:
      K.ff({List.get(&2, A, List.set(&2, A, xs, 0n, y), 0n) == Some{y} : Maybe<&2, A>}, h)
    case Nil{} 1n++p:
      K.ff({List.get(&2, A, List.set(&2, A, xs, 1n+p, y), 1n+p) == Some{y} : Maybe<&2, A>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+p:
      get.set(A, rest, p, y, h)

def get.other(-A: Data, xs: List<&2, A>, i: Nat, j: Nat, +y: A, h: K.No(Nat.is_eq(i, j))) -> {List.get(&2, A, List.set(&2, A, xs, i, y), j) == List.get(&2, A, xs, j) : Maybe<&2, A>}:
  match xs i j:
    case Nil{} _ _:
      {==}
    case Con{_, _} 0n 0n:
      K.ft({List.get(&2, A, List.set(&2, A, xs, 0n, y), 0n) == List.get(&2, A, xs, 0n) : Maybe<&2, A>}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, +rest} 1n+p 1n+q:
      get.other(A, rest, p, q, y, h)

def set.len(-A: Data, xs: List<&2, A>, i: Nat, +y: A) -> {List.length(&2, A, List.set(&2, A, xs, i, y)) == List.length(&2, A, xs) : Nat}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n++p:
      %set.len(A, rest, p, y) : {1n+List.length(&2, A, List.set(&2, A, rest, p, y)) == 1n+_ : Nat}
      {==}

# an item that is there already
def set.same(-A: Data, xs: List<&2, A>, i: Nat, +y: A, h: {List.get(&2, A, xs, i) == Some{y} : Maybe<&2, A>}) -> {List.set(&2, A, xs, i, y) == xs : List<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      Equal.cong(A, List<&2, A>, z => Con{z, rest}, y, x, Equal.sym(A, x, y, K.some.inj(A, x, y, h)))
    case Con{+x, +rest} 1n++p:
      %set.same(A, rest, p, y, h) : {Con{x, List.set(&2, A, rest, p, y)} == Con{x, _} : List<&2, A>}
      {==}

def get.rep(-A: Data, n: Nat, +x: A, i: Nat, h: K.Yes(Nat.is_lt(i, n))) -> {List.get(&2, A, List.replicate(A, n, x), i) == Some{x} : Maybe<&2, A>}:
  match n i:
    case 0n 0n:
      K.ff({List.get(&2, A, List.replicate(A, 0n, x), 0n) == Some{x} : Maybe<&2, A>}, h)
    case 0n 1n++q:
      K.ff({List.get(&2, A, List.replicate(A, 0n, x), 1n+q) == Some{x} : Maybe<&2, A>}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      get.rep(A, p, x, q, h)

def get.past(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +i: Nat) ->
  {List.get(&2, A, K.app(A, xs, ys), Nat.add(List.length(&2, A, xs), i)) == List.get(&2, A, ys, i) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      get.past(A, rest, ys, i)

# Counts of bytes
# ---------------

# xs has k bytes or more
def has(xs: List<&2, Word(8n)>, k: Nat, +h: K.Yes(N.fits(32n, k)), g: K.Yes(Nat.is_le(k, List.length(&2, Word(8n), xs)))) ->
  K.Yes(Dc.Wasm.has(xs, U32.from_nat(k))):
  match xs k:
    case _ 0n:
      {==}
    case Nil{} 1n++p:
      K.ff(K.Yes(Dc.Wasm.has(xs, U32.from_nat(1n+p))), g)
    case Con{_, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, U321.succ.zero(p, h)) :
        {Dc.Wasm.has.if(_, u => Dc.Wasm.has(rest, U32.sub(U32.from_nat(1n+p), 1))) == True{} : Bool}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), U321.succ.pred(p)) : K.Yes(Dc.Wasm.has(rest, _))
      has(rest, p, N.fits.pred(32n, p, h), g)

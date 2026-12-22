# Facts about Wasm: items by index
# ================================
#
# The model counts and finds items with an U32. With the number U32.from_nat(i)
# that is Base's List.get and List.set at i, when 32 bits hold i.

import Base
import ../../../Wasm/shared/decode.bend as Dc
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/shared/valid.bend as Vd
import ./kit.bend as K
import ./word.bend as W
import ./num.bend as N
import ./numop.bend as Q

# Counters
# --------

def zero.fits() -> {N.fits(32n, 0n) == True{} : Bool}:
  {==}

# a count that is not 0
def succ.zero(+k: Nat, h: {N.fits(32n, 1n+k) == True{} : Bool}) -> {U32.is_zero(U32.from_nat(1n+k)) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(1n+k), U32{N.from(32n, 1n+k)}, N.u32.from(1n+k)) : {U32.is_zero(_) == False{} : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, N.from(32n, 1n+k), N.from(32n, 0n)), GT{}, Q.cmp(32n, 1n+k, 0n, h, zero.fits()))

# one less
def succ.pred(+k: Nat) -> {U32.sub(U32.from_nat(1n+k), 1) == U32.from_nat(k) : U32}:
  %Equal.sym(U32, U32.from_nat(1n+k), U32{N.from(32n, 1n+k)}, N.u32.from(1n+k)) : {U32.sub(_, 1) == U32.from_nat(k) : U32}
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.sub(U32{N.from(32n, 1n+k)}, 1) == _ : U32}
  %K.add.comm(k, 1n) : {U32.sub(U32{N.from(32n, _)}, 1) == U32{N.from(32n, k)} : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.sub(32n, N.from(32n, Nat.add(k, 1n)), N.from(32n, 1n)), N.from(32n, k), N.sub(k, 1n, 32n))

def to.from(+k: Nat, +h: {N.fits(32n, k) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.to_nat(_) == k : Nat}
  N.fits.eq(32n, k, h)

# Execution
# ---------

def at(-A: Data, xs: List<&2, A>, i: Nat, +h: {N.fits(32n, i) == True{} : Bool}) -> {Ex.Wasm.at(A, xs, U32.from_nat(i)) == List.get(&2, A, xs, i) : Maybe<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, succ.zero(p, h)) :
        {Ex.Wasm.at.if(A, _, x, u => Ex.Wasm.at(A, rest, U32.sub(U32.from_nat(1n+p), 1))) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), succ.pred(p)) : {Ex.Wasm.at(A, rest, _) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      at(A, rest, p, N.fits.pred(32n, p, h))

def put(-A: Data, xs: List<&2, A>, i: Nat, +y: A, +h: {N.fits(32n, i) == True{} : Bool}) -> {Ex.Wasm.put(A, xs, U32.from_nat(i), y) == List.set(&2, A, xs, i, y) : List<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, succ.zero(p, h)) :
        {Ex.Wasm.put.if(A, _, x, y, rest, u => Ex.Wasm.put(A, rest, U32.sub(U32.from_nat(1n+p), 1), y)) == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), succ.pred(p)) : {Con{x, Ex.Wasm.put(A, rest, _, y)} == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, Ex.Wasm.put(A, rest, U32.from_nat(p), y), List.set(&2, A, rest, p, y), put(A, rest, p, y, N.fits.pred(32n, p, h)))

# Validation
# ----------

def vat(-A: Data, xs: List<&2, A>, i: Nat, +h: {N.fits(32n, i) == True{} : Bool}) -> {Vd.Wasm.at(A, xs, U32.from_nat(i)) == List.get(&2, A, xs, i) : Maybe<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, succ.zero(p, h)) :
        {Vd.Wasm.at.if(A, _, x, u => Vd.Wasm.at(A, rest, U32.sub(U32.from_nat(1n+p), 1))) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), succ.pred(p)) : {Vd.Wasm.at(A, rest, _) == List.get(&2, A, rest, p) : Maybe<&2, A>}
      vat(A, rest, p, N.fits.pred(32n, p, h))

def vput(-A: Data, xs: List<&2, A>, i: Nat, +y: A, +h: {N.fits(32n, i) == True{} : Bool}) -> {Vd.Wasm.put(A, xs, U32.from_nat(i), y) == List.set(&2, A, xs, i, y) : List<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, succ.zero(p, h)) :
        {Vd.Wasm.put.if(A, _, x, y, rest, u => Vd.Wasm.put(A, rest, U32.sub(U32.from_nat(1n+p), 1), y)) == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), succ.pred(p)) : {Con{x, Vd.Wasm.put(A, rest, _, y)} == Con{x, List.set(&2, A, rest, p, y)} : List<&2, A>}
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, Vd.Wasm.put(A, rest, U32.from_nat(p), y), List.set(&2, A, rest, p, y), vput(A, rest, p, y, N.fits.pred(32n, p, h)))

# Get and set
# -----------

def get.set(-A: Data, xs: List<&2, A>, i: Nat, +y: A, h: {Nat.is_lt(i, List.length(&2, A, xs)) == True{} : Bool}) -> {List.get(&2, A, List.set(&2, A, xs, i, y), i) == Some{y} : Maybe<&2, A>}:
  match xs i:
    case Nil{} 0n:
      K.ff({List.get(&2, A, List.set(&2, A, Nil{}, 0n, y), 0n) == Some{y} : Maybe<&2, A>}, h)
    case Nil{} 1n++p:
      K.ff({List.get(&2, A, List.set(&2, A, Nil{}, 1n+p, y), 1n+p) == Some{y} : Maybe<&2, A>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+p:
      get.set(A, rest, p, y, h)

def get.other(-A: Data, xs: List<&2, A>, i: Nat, j: Nat, +y: A, h: {Nat.is_eq(i, j) == False{} : Bool}) -> {List.get(&2, A, List.set(&2, A, xs, i, y), j) == List.get(&2, A, xs, j) : Maybe<&2, A>}:
  match xs i j:
    case Nil{} _ _:
      {==}
    case Con{+x, +rest} 0n 0n:
      K.ft({List.get(&2, A, List.set(&2, A, Con{x, rest}, 0n, y), 0n) == List.get(&2, A, Con{x, rest}, 0n) : Maybe<&2, A>}, h)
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
    case Con{+x, +rest} 1n++p:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, A, List.set(&2, A, rest, p, y)), List.length(&2, A, rest), set.len(A, rest, p, y))

# an item that is there already
def set.same(-A: Data, xs: List<&2, A>, i: Nat, +y: A, h: {List.get(&2, A, xs, i) == Some{y} : Maybe<&2, A>}) -> {List.set(&2, A, xs, i, y) == xs : List<&2, A>}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      Equal.cong(A, List<&2, A>, z => Con{z, rest}, y, x, Equal.sym(A, x, y, K.some.inj(A, x, y, h)))
    case Con{+x, +rest} 1n++p:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.set(&2, A, rest, p, y), rest, set.same(A, rest, p, y, h))

def get.len(-A: Data, xs: List<&2, A>, i: Nat, -y: A, h: {List.get(&2, A, xs, i) == Some{y} : Maybe<&2, A>}) -> {Nat.is_lt(i, List.length(&2, A, xs)) == True{} : Bool}:
  match xs i:
    case Nil{} +i0:
      K.none.some(A, {Nat.is_lt(i0, 0n) == True{} : Bool}, y, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+p:
      get.len(A, rest, p, y, h)

def get.rep(-A: Data, n: Nat, +x: A, i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> {List.get(&2, A, List.replicate(A, n, x), i) == Some{x} : Maybe<&2, A>}:
  match n i:
    case 0n 0n:
      K.ff({List.get(&2, A, List.replicate(A, 0n, x), 0n) == Some{x} : Maybe<&2, A>}, h)
    case 0n 1n++q:
      K.ff({List.get(&2, A, List.replicate(A, 0n, x), 1n+q) == Some{x} : Maybe<&2, A>}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      get.rep(A, p, x, q, h)

# the items of xs, then those of ys
def get.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, i: Nat, h: {Nat.is_lt(i, List.length(&2, A, xs)) == True{} : Bool}) ->
  {List.get(&2, A, K.app(A, xs, ys), i) == List.get(&2, A, xs, i) : Maybe<&2, A>}:
  match xs i:
    case Nil{} 0n:
      K.ff({List.get(&2, A, ys, 0n) == None{} : Maybe<&2, A>}, h)
    case Nil{} 1n++q:
      K.ff({List.get(&2, A, ys, 1n+q) == None{} : Maybe<&2, A>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+p:
      get.app(A, rest, ys, p, h)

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
def has(xs: List<&2, Word(8n)>, k: Nat, +h: {N.fits(32n, k) == True{} : Bool}, g: {Nat.is_le(k, List.length(&2, Word(8n), xs)) == True{} : Bool}) ->
  {Dc.Wasm.has(xs, U32.from_nat(k)) == True{} : Bool}:
  match xs k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n++p:
      K.ff({Dc.Wasm.has(Nil{}, U32.from_nat(1n+p)) == True{} : Bool}, g)
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, succ.zero(p, h)) :
        {Dc.Wasm.has.if(_, u => Dc.Wasm.has(rest, U32.sub(U32.from_nat(1n+p), 1))) == True{} : Bool}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), succ.pred(p)) : {Dc.Wasm.has(rest, _) == True{} : Bool}
      has(rest, p, N.fits.pred(32n, p, h), g)

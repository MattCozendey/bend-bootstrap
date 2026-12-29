# Link: a word of the low language in 64 bits
# ===========================================
#
# Is(n, w, hi, lo) says that the halves hi and lo are the word w (Native), in a module with
# the numbers n: they are what Emit writes for the constant w. Of bytes of the host (raw)
# only the first ones are known.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./low.bend as Lo
import ./tag.bend as Tg
import ./flat.bend as Ft
import ../../../../Shared/proofs/u32.bend as U321

def Bs() -> Data:
  List<&2, Word(8n)>

# The word of a constant
# ----------------------

# the halves of the constant that a code pushes first
def As.hi(xs: List<&2, C.As>) -> U32:
  match xs:
    case Con{C.As.i64{hi, _}, _}:
      hi
    case Con{C.As.ten{hi, _}, _}:
      hi
    case Con{C.As.low{hi, _}, _}:
      hi
    case Con{C.As.mask{m}, _}:
      Fg.Mask.hi(m)
    case _:
      0

def As.lo(xs: List<&2, C.As>) -> U32:
  match xs:
    case Con{C.As.i64{_, lo}, _}:
      lo
    case Con{C.As.ten{_, lo}, _}:
      lo
    case Con{C.As.low{_, lo}, _}:
      lo
    case Con{C.As.mask{m}, _}:
      Fg.Mask.lo(m)
    case _:
      0

def Hi(+n: Nu.Nums, w: Nt.Wd) -> U32:
  As.hi(Lo.Low.code(Em.Wd.put(w, Nil{}), n))

def Lw(+n: Nu.Nums, w: Nt.Wd) -> U32:
  As.lo(Lo.Low.code(Em.Wd.put(w, Nil{}), n))

# Words of a run
# --------------

# a run has cells of the kind t: with labels of the program, and few fields
def Held(+n: Nu.Nums, t: Nt.Cell) -> Data:
  match t:
    case Nt.Cell.ctor{+k, +m}:
      K.P2(Nu.Used(n, k), K.P2({Nat.is_lt(0n, m) == True{} : Bool}, {Nat.is_lt(m, 16n) == True{} : Bool}))
    case _:
      Unit

def Sound(+n: Nu.Nums, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.ptr{t, _, _, uw1609}:
      Held(n, t)
    case Nt.Wd.ctor{+k}:
      Nu.Used(n, k)
    case Nt.Wd.odd{+k}:
      Nu.Used(n, k)
    case Nt.Wd.lab{+k}:
      Nu.Used(n, k)
    case Nt.Wd.hdr{+m, _}:
      {N.fits(18n, m) == True{} : Bool}
    # bytes of the host are not a word that a code makes, and neither is the memory of arrays
    case Nt.Wd.raw{_}:
      {False{} == True{} : Bool}
    case Nt.Wd.flat{_, _}:
      {False{} == True{} : Bool}
    case _:
      Unit

# w has its word: 64 bits can hold it
def Ok(+n: Nu.Nums, +w: Nt.Wd) -> Data:
  K.P2({Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Sound(n, w))

# the bytes bs are those of the word v from the byte i on
def Bytes(bs: Bs(), +i: Nat, +v: Word(64n)) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2({Mw.nth(i, 8n, v) == b : Word(8n)}, Bytes(rest, 1n+i, v))

def Whole(+n: Nu.Nums, +w: Nt.Wd, -hi: U32, -lo: U32) -> Data:
  K.P2(Ok(n, w), K.P2({hi == Hi(n, w) : U32}, {lo == Lw(n, w) : U32}))

def Is(+n: Nu.Nums, w: Nt.Wd, +hi: U32, +lo: U32) -> Data:
  match w:
    case Nt.Wd.raw{+bs}:
      K.P2({Nat.is_le(List.length(&2, Word(8n), bs), 8n) == True{} : Bool}, Bytes(bs, 0n, H.W64(hi, lo)))
    case Nt.Wd.flat{_, _}:
      Unit
    case +w0:
      Whole(n, w0, hi, lo)

# a word that a code makes, with its own halves
def own(+n: Nu.Nums, w: Nt.Wd, h: Ok(n, w)) -> Is(n, w, Hi(n, w), Lw(n, w)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      (h, ({==}, {==}))
    case Nt.Wd.ctor{_}:
      (h, ({==}, {==}))
    case Nt.Wd.odd{_}:
      (h, ({==}, {==}))
    case Nt.Wd.lab{_}:
      (h, ({==}, {==}))
    case Nt.Wd.rfl{}:
      (h, ({==}, {==}))
    case Nt.Wd.opq{}:
      (h, ({==}, {==}))
    case Nt.Wd.nil{}:
      (h, ({==}, {==}))
    case Nt.Wd.nat{_}:
      (h, ({==}, {==}))
    case Nt.Wd.word{_, _}:
      (h, ({==}, {==}))
    case Nt.Wd.u32{_}:
      (h, ({==}, {==}))
    case Nt.Wd.fun{_}:
      (h, ({==}, {==}))
    case Nt.Wd.exp{_}:
      (h, ({==}, {==}))
    case Nt.Wd.none{}:
      (h, ({==}, {==}))
    case Nt.Wd.hdr{_, _}:
      (h, ({==}, {==}))
    case Nt.Wd.fwd{_}:
      (h, ({==}, {==}))
    case Nt.Wd.adr{_}:
      (h, ({==}, {==}))
    case Nt.Wd.num{_}:
      (h, ({==}, {==}))
    case Nt.Wd.slot{_, _}:
      (h, ({==}, {==}))
    case Nt.Wd.arr{_, _, _, _}:
      (h, ({==}, {==}))
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.raw{+bs}:
      (_, x) = h
      K.ff(Is(n, Nt.Wd.raw{bs}, Hi(n, Nt.Wd.raw{bs}), Lw(n, Nt.Wd.raw{bs})), x)
    case Nt.Wd.flat{+ws, +pg}:
      (_, x) = h
      K.ff(Is(n, Nt.Wd.flat{ws, pg}, Hi(n, Nt.Wd.flat{ws, pg}), Lw(n, Nt.Wd.flat{ws, pg})), x)
    case Nt.Wd.arr{_, _, _, _}:
      (h, ({==}, {==}))

# What fits
# ---------

def fit.if(b: Bool, -w: Nt.Wd, -v: Nt.Wd, h: {Nt.Op.fit(b, w) == Some{v} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, v, h)

# Labels
# ------

def few(+n: Nu.Nums, +k: Tb.Key(), m: Nu.Made(n)) -> Tg.Few(Nu.Lab(n, k)):
  Q.lt.trans(Nu.Lab(n, k), 33554431, 33554432, Nu.label(n, k, m), {==})

# the kind of a word of the label k
def lab.kind(+n: Nu.Nums, +k: Tb.Key(), +f: U32, m: Nu.Made(n), hf: Tg.Seven(f)) -> {U32.shrn(Em.Hi(Nu.Lab(n, k), f), 7n) == Nu.Lab(n, k) : U32}:
  Tg.kind(Nu.Lab(n, k), f, few(n, k, m), hf)

# it is none of the first 64, and not that of none{}
def lab.past(+n: Nu.Nums, +k: Tb.Key(), +j: U32, m: Nu.Made(n), u: Nu.Used(n, k), hj: {U32.is_lt(j, 64) == True{} : Bool}) -> {U32.is_lt(j, Nu.Lab(n, k)) == True{} : Bool}:
  Q.lt.le.trans(j, 64, Nu.Lab(n, k), hj, Nu.used(n, k, m, u))

def lab.ne(+n: Nu.Nums, +k: Tb.Key(), +j: U32, m: Nu.Made(n), u: Nu.Used(n, k), hj: {U32.is_lt(j, 64) == True{} : Bool}) -> {U32.is_eq(Nu.Lab(n, k), j) == False{} : Bool}:
  Q.eq.sym(j, Nu.Lab(n, k), False{}, Q.lt.ne(j, Nu.Lab(n, k), lab.past(n, k, j, m, u, hj)))

def lab.none(+n: Nu.Nums, +k: Tb.Key(), m: Nu.Made(n)) -> {U32.is_eq(33554431, Nu.Lab(n, k)) == False{} : Bool}:
  Q.eq.sym(Nu.Lab(n, k), 33554431, False{}, Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m)))

def u32.refl(x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Np.u32.refl(x)

def lab.eq.of(b: Bool, c: Bool, +n: Nu.Nums, +j: Tb.Key(), +k: Tb.Key(), m: Nu.Made(n), uj: Nu.Used(n, j), uk: Nu.Used(n, k), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +ec: {U32.is_eq(Nu.Lab(n, j), Nu.Lab(n, k)) == c : Bool}) -> {c == b : Bool}:
  match b c:
    case True{} _:
      %ec : {_ == True{} : Bool}
      %Np.name.eq(j, k, eb) : {U32.is_eq(Nu.Lab(n, j), Nu.Lab(n, _)) == True{} : Bool}
      u32.refl(Nu.Lab(n, j))
    case False{} True{}:
      %eb : {True{} == _ : Bool}
      %Nu.apart(n, j, k, m, uj, uk, U321.u32.eq(Nu.Lab(n, j), Nu.Lab(n, k), ec)) : {True{} == Sd.Name.is_eq(j, _) : Bool}
      Equal.sym(Bool, Sd.Name.is_eq(j, j), True{}, Np.name.refl(j))
    case False{} False{}:
      {==}

# two labels have the same number when they are the same
def lab.eq(+n: Nu.Nums, +j: Tb.Key(), +k: Tb.Key(), m: Nu.Made(n), uj: Nu.Used(n, j), uk: Nu.Used(n, k)) -> {U32.is_eq(Nu.Lab(n, j), Nu.Lab(n, k)) == Sd.Name.is_eq(j, k) : Bool}:
  lab.eq.of(Sd.Name.is_eq(j, k), U32.is_eq(Nu.Lab(n, j), Nu.Lab(n, k)), n, j, k, m, uj, uk, {==}, {==})

# Flat arrays
# -----------

def arr.fits(-n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, o: Ok(n, Nt.Wd.arr{a, s, k, u})) -> {Nt.Flat.fits(s, k) == True{} : Bool}:
  (e, _) = o
  K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, e))

def arr.few(-n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, o: Ok(n, Nt.Wd.arr{a, s, k, u})) -> Tg.Few(Em.Flat.kind(s, k)):
  Ft.few(s, k, arr.fits(n, a, s, k, u, o))

# its kind is none of the first 64, and not that of none{}
def arr.past(-n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +j: U32, o: Ok(n, Nt.Wd.arr{a, s, k, u}), hj: {U32.is_lt(j, 64) == True{} : Bool}) -> {U32.is_lt(j, Em.Flat.kind(s, k)) == True{} : Bool}:
  Ft.past(j, s, k, arr.fits(n, a, s, k, u, o), Q.lt.trans(j, 64, 16777216, hj, {==}))

def arr.ne(-n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +j: U32, o: Ok(n, Nt.Wd.arr{a, s, k, u}), hj: {U32.is_lt(j, 64) == True{} : Bool}) -> {U32.is_eq(Em.Flat.kind(s, k), j) == False{} : Bool}:
  Ft.ne(s, k, j, arr.fits(n, a, s, k, u, o), Q.lt.trans(j, 64, 16777216, hj, {==}))

def arr.big(-n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, o: Ok(n, Nt.Wd.arr{a, s, k, u})) -> {U32.is_le(64, Em.Flat.kind(s, k)) == True{} : Bool}:
  Ft.not.lt(Em.Flat.kind(s, k), 64, Q.lt.not(64, Em.Flat.kind(s, k), Ft.past(64, s, k, arr.fits(n, a, s, k, u, o), {==})))

# it is not the number of a label
def arr.lab(+n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +j: Tb.Key(), m: Nu.Made(n), o: Ok(n, Nt.Wd.arr{a, s, k, u})) -> {U32.is_eq(Em.Flat.kind(s, k), Nu.Lab(n, j)) == False{} : Bool}:
  Ft.ne(s, k, Nu.Lab(n, j), arr.fits(n, a, s, k, u, o), Nu.below(n, j, m))

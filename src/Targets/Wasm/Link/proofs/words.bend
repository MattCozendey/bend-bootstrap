# Link: the constants of a code fit
# =================================
#
# Emit writes a word that a code may have (Nt.Wd.is_const) as a constant whose halves fit
# the form of the instruction (put).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/fixed.bend as Fx
import ./nums.bend as Nu
import ./limit.bend as Li
import ./adds.bend as Ad

# Small numbers
# -------------

# P holds for i, i + 1 and so on, up to m more
def Each(~P: Nat -> Bool, m: Nat, +i: Nat) -> Bool:
  match m:
    case 0n:
      P(i)
    case 1n+p:
      P(i) && Each(~P, p, 1n+i)

def each.go(~P: Nat -> Bool, m: Nat, +i: Nat, j: Nat, +h: {Each(~P, m, i) == True{} : Bool}, +e: {Nat.is_le(j, m) == True{} : Bool}) -> {P(Nat.add(j, i)) == True{} : Bool}:
  match m j:
    case 0n 0n:
      h
    case 1n+p 0n:
      K.and.l(P(i), Each(~P, p, 1n+i), h)
    case 0n 1n+q:
      K.ff({P(Nat.add(1n+q, i)) == True{} : Bool}, e)
    case 1n++p 1n++q:
      %K.add.succ(q, i) : {P(_) == True{} : Bool}
      each.go(~P, p, 1n+i, q, K.and.r(P(i), Each(~P, p, 1n+i), h), e)

# P holds for n <= m, as it does for each number up to m
def each(~P: Nat -> Bool, +m: Nat, +n: Nat, h: {Each(~P, m, 0n) == True{} : Bool}, e: {Nat.is_le(n, m) == True{} : Bool}) -> {P(n) == True{} : Bool}:
  %K.add.zero(n) : {P(_) == True{} : Bool}
  each.go(~P, m, 0n, n, h, e)

# High halves
# -----------

# hi is the high half of a number that is not negative
def Plus(-hi: U32) -> Data:
  {Bool.not(H.sign(hi)) == True{} : Bool}

def Word.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(Em.Kind.word(n), 16)))

def word.plus(+n: Nat, e: {Nat.is_le(n, 32n) == True{} : Bool}) -> Plus(Em.Hi(Em.Kind.word(n), 16)):
  each(~Word.plus, 32n, n, {==}, e)

def shrn.plus(x: U32) -> Plus(U32.shrn(x, 29n)):
  match x:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def hdr.bits(w: Word(18n)) -> K.P2({Fx.High(Em.Hi(U32.or(15, U32.shln(U32{Sd.Word.pad(18n, 14n, w)}, 6n)), 0)) == True{} : Bool}, Plus(Em.Hi(U32.or(15, U32.shln(U32{Sd.Word.pad(18n, 14n, w)}, 6n)), 0))):
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WNil{}}}}}}}}}}}}}}}}}}}:
      ({==}, {==})

# the first word of a cell
def hdr.fits(+n: Nat, h: {N.fits(18n, n) == True{} : Bool}) -> K.P2({Fx.High(Em.Hi(Em.Kind.hdr(n), 0)) == True{} : Bool}, Plus(Em.Hi(Em.Kind.hdr(n), 0))):
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : K.P2({Fx.High(Em.Hi(U32.or(15, U32.shln(_, 6n)), 0)) == True{} : Bool}, Plus(Em.Hi(U32.or(15, U32.shln(_, 6n)), 0)))
  %N.pad(n, 18n, 14n, h) : K.P2({Fx.High(Em.Hi(U32.or(15, U32.shln(U32{_}, 6n)), 0)) == True{} : Bool}, Plus(Em.Hi(U32.or(15, U32.shln(U32{_}, 6n)), 0)))
  hdr.bits(N.from(18n, n))

# Words
# -----

# the constant with the halves hi and lo
def i64(+hi: U32, -lo: U32, -ps: Ad.Is(), -vs: Ad.Vs(), +c: Ad.Cx, h: Plus(hi)) -> Ad.Adds(Em.I64(hi, lo, ps), ps, vs, Con{True{}, vs}, c):
  ({==}, ({==}, (Ad.and(Bool.not(H.sign(hi)), Ad.Fits(ps, c), Ad.Fits(ps, c), h, {==}), (0n, {==}))))

# a word for the function f
def ref(+hi: U32, f: Nt.Fn, -ps: Ad.Is(), -vs: Ad.Vs(), +c: Ad.Cx, +h: {Fx.High(hi) == True{} : Bool}, g: Plus(hi)) -> Ad.Adds(Em.Ref.put(hi, f, ps), ps, vs, Con{True{}, vs}, c):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +x = Nu.Fun(Ad.Cx.n(c), s, k, u)
      ({==}, ({==}, (Ad.and(Fx.High(hi) && Fx.is_cut(Fx.Cut(x)), Ad.Fits(ps, c), Ad.Fits(ps, c), K.and.i(Fx.High(hi), Fx.is_cut(Fx.Cut(x)), h, Fx.cut.is_cut(x)), {==}), (0n, {==}))))
    case Nt.Fn.rt{+u}:
      i64(hi, U32.from_nat(u), ps, vs, c, g)

# the label k
def lab(+k: List<&2, Word(8n)>, -ps: Ad.Is(), -vs: Ad.Vs(), +c: Ad.Cx) -> Ad.Adds(Con{Em.Instr.lab{k}, ps}, ps, vs, Con{True{}, vs}, c):
  ({==}, ({==}, (Ad.and(Fx.is_cut(Fx.Cut(Nu.Lab(Ad.Cx.n(c), k))), Ad.Fits(ps, c), Ad.Fits(ps, c), Fx.cut.is_cut(Nu.Lab(Ad.Cx.n(c), k)), {==}), (0n, {==}))))

def ptr(t: Nt.Cell, d: Bool, u: Bool, -a: U32, -ps: Ad.Is(), -vs: Ad.Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Ptr.put(t, d, u, a, ps), ps, vs, Con{True{}, vs}, c):
  match t d u:
    case Nt.Cell.ctor{_, _} _ False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.ctor{_, _} _ True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q0{}} True{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q0{}} True{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q0{}} False{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q0{}} False{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q1{}} True{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q1{}} True{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q1{}} False{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q1{}} False{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q2{}} True{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q2{}} True{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q2{}} False{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.pair{Bk.Quan.Q2{}} False{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.con{} True{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.con{} True{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.con{} False{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.con{} False{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.fun{} True{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.fun{} True{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.fun{} False{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.fun{} False{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.exp{} True{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.exp{} True{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.exp{} False{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.exp{} False{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.frame{} True{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.frame{} True{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.frame{} False{} False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Cell.frame{} False{} True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

# the word of n <= 32 bits
def word(+n: Nat, -w: Word(n), -ps: Ad.Is(), -vs: Ad.Vs(), +c: Ad.Cx, h: {Nat.is_le(n, 32n) == True{} : Bool}) -> Ad.Adds(Em.Wd.put(Nt.Wd.word{n, w}, ps), ps, vs, Con{True{}, vs}, c):
  i64(Em.Hi(Em.Kind.word(n), 16), U32{Sd.Word.resize(n, 32n, w)}, ps, vs, c, word.plus(n, h))

def head(+n: Nat, f: Nt.Fn, -ps: Ad.Is(), -vs: Ad.Vs(), +c: Ad.Cx, +h: K.P2({Fx.High(Em.Hi(Em.Kind.hdr(n), 0)) == True{} : Bool}, Plus(Em.Hi(Em.Kind.hdr(n), 0)))) -> Ad.Adds(Em.Wd.put(Nt.Wd.hdr{n, f}, ps), ps, vs, Con{True{}, vs}, c):
  (h1, h2) = h
  ref(Em.Hi(Em.Kind.hdr(n), 0), f, ps, vs, c, h1, h2)

# a number of bytes, for a count of words that 32 bits may not hold
def eight(+n: Nat, -ps: Ad.Is(), -vs: Ad.Vs(), +c: Ad.Cx) -> Ad.Adds(Em.Eight.put(n, ps), ps, vs, Con{True{}, vs}, c):
  +x = U32.from_nat(n)
  i64(U32.shrn(x, 29n), U32.shln(x, 3n), ps, vs, c, shrn.plus(x))

def fit.word(ok: Bool, -w: Nt.Wd, h: {Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(ok, w)) == True{} : Bool}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      h

# a word that a code may have
def put(w: Nt.Wd, -ps: Ad.Is(), -vs: Ad.Vs(), +c: Ad.Cx, h: {Nt.Wd.is_const(w) == True{} : Bool}) -> Ad.Adds(Em.Wd.put(w, ps), ps, vs, Con{True{}, vs}, c):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      ptr(t, d, u, Em.Eight(a), ps, vs, c)
    case Nt.Wd.ctor{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.odd{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.lab{+k}:
      lab(k, ps, vs, c)
    case Nt.Wd.rfl{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.opq{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.nil{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.nat{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.word{+n, +w0}:
      word(n, w0, ps, vs, c, fit.word(Nat.is_le(n, 32n), Nt.Wd.word{n, w0}, h))
    case Nt.Wd.u32{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.fun{+f}:
      ref(Em.Hi(Em.Kind.fun(), 0), f, ps, vs, c, {==}, {==})
    case Nt.Wd.exp{+f}:
      ref(Em.Hi(Em.Kind.exp(), 0), f, ps, vs, c, {==}, {==})
    case Nt.Wd.none{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.hdr{+n, +f}:
      head(n, f, ps, vs, c, hdr.fits(n, Li.head(n, f, h)))
    case Nt.Wd.fwd{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.adr{+a}:
      eight(a, ps, vs, c)
    case Nt.Wd.num{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Wd.slot{+a, +n}:
      K.ff(Ad.Adds(Em.Wd.put(Nt.Wd.slot{a, n}, ps), ps, vs, Con{True{}, vs}, c), h)
    case Nt.Wd.raw{+bs}:
      K.ff(Ad.Adds(Em.Wd.put(Nt.Wd.raw{bs}, ps), ps, vs, Con{True{}, vs}, c), h)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff(Ad.Adds(Em.Wd.put(Nt.Wd.flat{ws, pg}, ps), ps, vs, Con{True{}, vs}, c), h)
    case Nt.Wd.arr{+a, +s, +k, +uw1695}:
      K.ff(Ad.Adds(Em.Wd.put(Nt.Wd.arr{a, s, k, uw1695}, ps), ps, vs, Con{True{}, vs}, c), h)

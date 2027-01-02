# Link: what a code finds in its module
# =====================================
#
# Funs says that each function of the program is in the module under its number, with the
# type of its words. A call, a jump and a goto that Nt.Ins.is_valid allows then have a type.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/valid.bend as V
import ../../Module/proof.bend as Mp
import ../../../../Wasm/shared/valid.bend as Vd
import ./nums.bend as Nu
import ./adds.bend as Ad
import ../../../Native/proofs/same.bend as Sam
import ../../../../Shared/proofs/split.bend as By

# Names of functions
# ------------------

# Functions
# ---------

# the module has f, of n words, under its number
def Typed.at(f: Nt.Fn, +n: Nat, +cn: V.Cn, +ns: Nu.Nums) -> Data:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      K.P2({V.Cn.sig(cn, Nu.Fun(ns, s, k, u)) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}, {Fx.small(Nu.Fun(ns, s, k, u)) == True{} : Bool})
    case Nt.Fn.rt{u}:
      {V.Cn.sig(cn, U32.from_nat(u)) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}

def Typed(+f: Nt.Fn, +n: Nat, +c: Ad.Cx) -> Data:
  Typed.at(f, n, Ad.Cx.cn(c), Ad.Cx.n(c))

def Funs.at(fs: List<&2, Nt.Fun>, +cn: V.Cn, +ns: Nu.Nums) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{f, n, _}, rest}:
      K.P2(Typed.at(f, n, cn, ns), Funs.at(rest, cn, ns))

def Funs(+fs: List<&2, Nt.Fun>, +c: Ad.Cx) -> Data:
  Funs.at(fs, Ad.Cx.cn(c), Ad.Cx.n(c))

def funs(fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat, +c: Ad.Cx, h: Funs(fs, c), v: {Nt.Fun.is_in(fs, f, n) == True{} : Bool}) -> Typed(f, n, c):
  match fs:
    case Nil{}:
      K.ff(Typed(f, n, c), v)
    case Con{Nt.Fun{+g, +m, +k}, +rest}:
      (hd, tl) = h
      By.bool.of(Nt.Fn.is_eq(g, f), b => @v2: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, Nt.Fun{g, m, k}, u => Nt.Fun.find(rest, f)), n)) == True{} : Bool} -> Typed(f, n, c), e => v2 => (%Sam.fn.eq(g, f, e) : Typed(_, n, c); %K.eq.nat(m, n, By.bool(Nat.is_eq(m, n), ok => @h2: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, k)) == True{} : Bool} -> {ok == True{} : Bool}, h2 => {==}, h2 => h2)(v2)) : Typed(g, _, c); hd), e => v2 => funs(rest, f, n, c, tl, v2))(v)

# Types
# -----

def Cn.ts(n: V.Cn) -> List<&2, It.Ty>:
  match n:
    case V.Cn{ts, _, _, _, _, _, _}:
      ts

# each function takes fewer than w words
def Below(fs: List<&2, Nt.Fun>, +w: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{_, n, _}, rest}:
      Nat.is_lt(n, w) && Below(rest, w)

# w: the module has the types of the functions of fewer than w words
def Types(+c: Ad.Cx, +w: Nat) -> Data:
  K.P2({Cn.ts(Ad.Cx.cn(c)) == Mp.Types(w) : List<&2, It.Ty>}, {N.fits(32n, 2n+w) == True{} : Bool})

def words.at(w: Nat, n: Nat, +i: Nat, h: {Nat.is_lt(n, w) == True{} : Bool}) -> {List.get(&2, It.Ty, Mp.Types.words(w, i), n) == Some{It.Ty{Nat.add(n, i), True{}}} : Maybe<&2, It.Ty>}:
  match w n:
    case 0n +m:
      K.lt.zero({List.get(&2, It.Ty, Nil{}, m) == Some{It.Ty{Nat.add(m, i), True{}}} : Maybe<&2, It.Ty>}, m, h)
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++m:
      %K.add.succ(m, i) : {List.get(&2, It.Ty, Mp.Types.words(p, 1n+i), m) == Some{It.Ty{_, True{}}} : Maybe<&2, It.Ty>}
      words.at(p, m, 1n+i, h)

def type.nat(+n: Nat) -> {Em.Type.words(n) == U32.from_nat(2n+n) : U32}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.add(2, _) == U32.from_nat(2n+n) : U32}
  %Equal.sym(U32, U32.from_nat(2n+n), U32{N.from(32n, 2n+n)}, N.u32.from(2n+n)) : {U32.add(2, U32{N.from(32n, n)}) == _ : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.add(32n, N.from(32n, 2n), N.from(32n, n)), N.from(32n, 2n+n), N.add(2n, n, 32n))

# the type of n words
def type.at(+c: Ad.Cx, +w: Nat, +n: Nat, h: Types(c, w), +e: {Nat.is_lt(n, w) == True{} : Bool}) -> {V.Cn.type(Ad.Cx.cn(c), Em.Type.words(n)) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}:
  (ht, hw) = h
  %Equal.sym(U32, Em.Type.words(n), U32.from_nat(2n+n), type.nat(n)) : {V.Cn.type(Ad.Cx.cn(c), _) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}
  %Equal.sym(Maybe<&2, It.Ty>, V.Cn.type(Ad.Cx.cn(c), U32.from_nat(2n+n)), Vd.Wasm.at(It.Ty, Cn.ts(Ad.Cx.cn(c)), U32.from_nat(2n+n)), {\{V.Cn: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @n2: V.Cn -> {V.Cn.type(n2, U32.from_nat(2n+n)) == Vd.Wasm.at(It.Ty, Cn.ts(n2), U32.from_nat(2n+n)) : Maybe<&2, It.Ty>}}(Ad.Cx.cn(c))) : {_ == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}
  %Equal.sym(List<&2, It.Ty>, Cn.ts(Ad.Cx.cn(c)), Mp.Types(w), ht) : {Vd.Wasm.at(It.Ty, _, U32.from_nat(2n+n)) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}
  Equal.trans(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(w), U32.from_nat(2n+n)), List.get(&2, It.Ty, Mp.Types.words(w, 0n), n), Some{It.Ty{n, True{}}},
    I.vat(It.Ty, Mp.Types(w), 2n+n, N.fits.le(32n, 2n+n, 2n+w, K.lt.weak(n, w, e), hw)),
    (%K.add.zero(n) : {List.get(&2, It.Ty, Mp.Types.words(w, 0n), n) == Some{It.Ty{_, True{}}} : Maybe<&2, It.Ty>}; words.at(w, n, 0n, e) : {List.get(&2, It.Ty, Mp.Types.words(w, 0n), n) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}))

# a function of the program takes n words or more, so this type is there
def takes(fs: List<&2, Nt.Fun>, +n: Nat, +w: Nat, h: {Nt.Fun.any_takes(fs, n) == True{} : Bool}, +b: {Below(fs, w) == True{} : Bool}) -> {Nat.is_lt(n, w) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.ff({Nat.is_lt(n, w) == True{} : Bool}, h)
    case Con{Nt.Fun{_, +m, _}, +rest}:
      By.bool(Nat.is_le(n, m), a => @h2: {Bool.or(a, Nt.Fun.any_takes(rest, n)) == True{} : Bool} -> @f: ({a == True{} : Bool} -> {Nat.is_lt(n, w) == True{} : Bool}) -> {Nat.is_lt(n, w) == True{} : Bool}, h2 => f => f({==}), h2 => f => takes(rest, n, w, h2, K.and.r(Nat.is_lt(m, w), Below(rest, w), b)))(h)(e => K.le.lt(n, w, K.le.trans(1n+n, 1n+m, w, e, K.lt.le(m, w, K.and.l(Nat.is_lt(m, w), Below(rest, w), b)))))

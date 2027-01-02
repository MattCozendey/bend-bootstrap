# Link: each section of a module fits in 32 bits
# ==============================================
#
# When the code and the names do (fit).

import Base
import ../../shared/bytes.bend as By
import ../../shared/leb.bend as Lb
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/head.bend as Nh
import ../../Emit/impl.bend as Em
import ../../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/sections.bend as Sc
import ../../shared/proofs/module.bend as M
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/lin.bend as L1
import ../../../../Shared/proofs/sums.bend as Su
import ../../../Spirv/Link/proofs/terms.bend as Te

def Bs() -> Data:
  List<&2, Word(8n)>

# Lists
# -----

def leb.size.if(z: Bool, -b: U32, +r: Bs(), -more: Bs() -> Bs(), +m: Bs(), e: {more(r) == m : Bs()}, +k: Nat, h: K.Yes(Nat.is_le(Sd.Name.len(m), Nat.add(k, Sd.Name.len(r))))) ->
  K.Yes(Nat.is_le(Sd.Name.len(Lb.Leb.if(~Word(8n), ~By.Put, z, b, r, more)), 1n+Nat.add(k, Sd.Name.len(r)))):
  match z:
    case True{}:
      L1.le.up(k, Sd.Name.len(r))
    case False{}:
      %Equal.sym(Bs(), more(r), m, e) : K.Yes(Nat.is_le(Sd.Name.len(_), Nat.add(k, Sd.Name.len(r))))
      h

# x is k bytes or fewer
def leb.size(k: Nat, +x: U32, +r: Bs()) -> K.Yes(Nat.is_le(Sd.Name.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x, r)), Nat.add(k, Sd.Name.len(r)))):
  match k:
    case 0n:
      K.le.refl(Sd.Name.len(r))
    case 1n++p:
      %L.unsigned.if(p, U32.is_lt(x, 128), x, r) : K.Yes(Nat.is_le(Sd.Name.len(_), 1n+Nat.add(p, Sd.Name.len(r))))
      leb.size.if(U32.is_lt(x, 128), U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), r), {==}, p, leb.size(p, U32.shrn(x, 7n), r))

def uleb.size(+x: U32, +r: Bs()) -> K.Yes(Nat.is_le(Sd.Name.len(L.Uleb(x, r)), 5n+Sd.Name.len(r))):
  leb.size(5n, x, r)

# a before what is no longer than b
def le.app(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: K.Yes.of5(a, b, c), g: K.Yes(Nat.is_le(c, d))) -> K.Yes.of5(a, b, d):
  K.le.trans(a, Nat.add(b, c), Nat.add(b, d), h, K.le.mono(b, c, d, g))

# numbers
def nums.size(xs: List<&2, U32>) -> K.Yes(Nat.is_le(Sd.Name.len(It.Nums.bytes(xs, Nil{})), Nat.mul(List.length(&2, U32, xs), 5n))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +m = It.Nums.bytes(rest, Nil{})
      +n = List.length(&2, U32, rest)
      le.app(Sd.Name.len(L.Uleb(x, m)), 5n, Sd.Name.len(m), Nat.mul(n, 5n), uleb.size(x, m), nums.size(rest))

def times.len(n: Nat, -b: U32, +r: Bs()) -> {Sd.Name.len(It.Times(n, b, r)) == Nat.add(n, Sd.Name.len(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %times.len(p, b, r) : {1n+Sd.Name.len(It.Times(p, b, r)) == 1n+_ : Nat}
      {==}

# those of i words, i + 1, and so on, n of them: b bounds the size of each one
def words.size(n: Nat, +i: Nat, +b: Nat, +h: K.Yes(Nat.is_le(Nat.add(n, 8n+i), b))) -> K.Yes(Nat.is_le(Sd.Name.len(It.Tys.bytes(Mp.Types.words(n, i), Nil{})), Nat.mul(n, b))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      +m = It.Tys.bytes(Mp.Types.words(p, 1n+i), Nil{})
      +q = {(%Equal.sym(Nat, Nat.add(p, 9n+i), 1n+Nat.add(p, 8n+i), K.add.succ(p, 8n+i)) : K.Yes(Nat.is_le(_, b)); h : K.Yes(Nat.is_le(Nat.add(p, 9n+i), b))) : K.Yes(Nat.is_le(Nat.add(p, 9n+i), b))}
      +z = Nat.mul(p, b)
      +one = {K.le.trans(8n+i, Nat.add(1n+p, 8n+i), b, (%K.add.comm(8n+i, 1n+p) : K.Yes(Nat.is_le(8n+i, _)); K.le.add(8n+i, 1n+p) : K.Yes(Nat.is_le(8n+i, Nat.add(1n+p, 8n+i)))), h) : K.Yes(Nat.is_le(8n+i, b))}
      K.le.trans(Sd.Name.len(It.Ty.bytes(It.Ty{i, True{}}, m)), Nat.add(8n+i, Sd.Name.len(m)), Nat.add(b, z), (+s = It.Times(i, 126, Sd.Byte.put(1, Sd.Byte.put(126, m))); +e = {Equal.trans(Nat, Sd.Name.len(s), Nat.add(i, 2n+Sd.Name.len(m)), 2n+Nat.add(i, Sd.Name.len(m)), times.len(i, 126, Sd.Byte.put(1, Sd.Byte.put(126, m))), (%K.add.succ(i, Sd.Name.len(m)) : {Nat.add(i, 2n+Sd.Name.len(m)) == 1n+_ : Nat}; K.add.succ(i, 1n+Sd.Name.len(m)))) : {Sd.Name.len(s) == 2n+Nat.add(i, Sd.Name.len(m)) : Nat}}; %e : K.Yes(Nat.is_le(Sd.Name.len(L.Uleb(U32.from_nat(i), s)), 5n+_)); uleb.size(U32.from_nat(i), s)), K.both.le(8n+i, Sd.Name.len(m), b, z, one, words.size(p, 1n+i, b, q)))

# Numbers of 32 bits
# ------------------

def mul.le(p: Nat, +x: Nat, +y: Nat, +h: K.Yes(Nat.is_le(x, y))) -> K.Yes(Nat.is_le(Nat.mul(p, x), Nat.mul(p, y))):
  match p:
    case 0n:
      {==}
    case 1n++q:
      K.both.le(x, Nat.mul(q, x), y, Nat.mul(q, y), h, mul.le(q, x, y, h))

# 2^k times a number of w bits
def mul.fits(+k: Nat, +w: Nat, +p: Nat, +x: Nat, h: K.Yes(Nat.is_le(x, Q.times2(k, 1n))), g: K.Yes(N.fits(w, p))) -> K.Yes(N.fits(Nat.add(k, w), Nat.mul(p, x))):
  N.fits.le(Nat.add(k, w), Nat.mul(p, x), Q.times2(k, p), (%Dou.mul.times2(k, p) : K.Yes(Nat.is_le(Nat.mul(p, x), _)); mul.le(p, x, Q.times2(k, 1n), h) : K.Yes(Nat.is_le(Nat.mul(p, x), Q.times2(k, p)))), Dou.fits.times2(k, w, p, g))

# the types of the functions of fewer than w words
def types.fit(+w: Nat, +h: K.Yes(Nat.is_le(w, Nt.Fun.limit()))) -> K.Yes(N.fits(32n, Sd.Name.len(Mp.of.Types(w)))):
  +m = It.Tys.bytes(Mp.Types.words(w, 0n), Nil{})
  +c = It.Tys.bytes(Mp.Types(w), Nil{})
  +j = U32.from_nat(List.length(&2, It.Ty, Mp.Types(w)))
  +b = Nat.add(w, 16n)
  +z = Nat.mul(w, b)
  +s1 = {words.size(w, 0n, b, K.le.mono(w, 8n, 16n, {==})) : K.Yes(Nat.is_le(Sd.Name.len(m), z))}
  +s2 = {K.le.trans(Sd.Name.len(L.Uleb(j, c)), 16n+Sd.Name.len(m), 16n+z, uleb.size(j, c), s1) : K.Yes(Nat.is_le(Sd.Name.len(L.Uleb(j, c)), 16n+z))}
  +s3 = {K.both.le(16n, z, b, z, (%K.add.comm(16n, w) : K.Yes(Nat.is_le(16n, _)); K.le.add(16n, w) : K.Yes(Nat.is_le(16n, b))), K.le.refl(z)) : K.Yes(Nat.is_le(16n+z, Nat.add(b, z)))}
  +fb = {K.le.trans(b, Nat.add(Nt.Fun.limit(), 16n), Q.times2(16n, 1n), K.both.le(w, 16n, Nt.Fun.limit(), 16n, h, {==}), {==}) : K.Yes(Nat.is_le(b, Q.times2(16n, 1n)))}
  N.fits.le(32n, Sd.Name.len(L.Uleb(j, c)), Nat.mul(1n+w, b), K.le.trans(Sd.Name.len(L.Uleb(j, c)), 16n+z, Nat.add(b, z), s2, s3), mul.fits(16n, 16n, 1n+w, b, fb, N.fits.le(16n, 1n+w, 1n+Nt.Fun.limit(), K.le.both(w, Nt.Fun.limit(), h), N.fits.pred(16n, 1n+Nt.Fun.limit(), Nh.limit.fits()))))

# 5 bytes for each of n numbers of functions, and some more
def nums.fit(+n: Nat, +h: K.Yes(N.fits(27n, n))) -> K.Yes(N.fits(32n, 15n+Nat.mul(n, 5n))):
  +z = Nat.mul(n, 5n)
  Su.fits.sum(15n, z, 31n, {==}, N.fits.le(31n, z, z, K.le.refl(z), mul.fits(4n, 27n, n, 5n, {==}, h)))

# the sections of the types of the functions, of the table and of what is in it
def funcs.fit(+n: Nat, +xs: List<&2, U32>, +e: {List.length(&2, U32, xs) == n : Nat}, +h: K.Yes(N.fits(27n, n))) -> K.Yes(N.fits(32n, Sd.Name.len(Sc.List.of(n, It.Nums.bytes(xs, Nil{}))))):
  +m = It.Nums.bytes(xs, Nil{})
  +z = Nat.mul(n, 5n)
  +s = {(%e : K.Yes(Nat.is_le(Sd.Name.len(m), Nat.mul(_, 5n))); nums.size(xs) : K.Yes(Nat.is_le(Sd.Name.len(m), z))) : K.Yes(Nat.is_le(Sd.Name.len(m), z))}
  N.fits.le(32n, Sd.Name.len(L.Uleb(U32.from_nat(n), m)), 15n+z, K.le.trans(Sd.Name.len(L.Uleb(U32.from_nat(n), m)), 5n+Sd.Name.len(m), 15n+z, uleb.size(U32.from_nat(n), m), K.le.trans(Sd.Name.len(m), z, 10n+z, s, (%K.add.comm(z, 10n) : K.Yes(Nat.is_le(z, _)); K.le.add(z, 10n) : K.Yes(Nat.is_le(z, 10n+z))))), nums.fit(n, h))

def table.fit(+x: U32) -> K.Yes(N.fits(32n, Sd.Name.len(Sc.Table.bytes(x)))):
  N.fits.le(32n, Sd.Name.len(Sc.Table.bytes(x)), 8n, uleb.size(x, Nil{}), {==})

def elem.fit(+n: Nat, +h: K.Yes(N.fits(27n, n))) -> K.Yes(N.fits(32n, Sd.Name.len(Sc.Elem.bytes(M.Upto(n, 0n))))):
  +xs = M.Upto(n, 0n)
  +m = It.Nums.bytes(xs, Nil{})
  +z = Nat.mul(n, 5n)
  +j = Te.from_nat.of5(xs)
  +s = {(%M.upto.len(n, 0n) : K.Yes(Nat.is_le(Sd.Name.len(m), Nat.mul(_, 5n))); nums.size(xs) : K.Yes(Nat.is_le(Sd.Name.len(m), z))) : K.Yes(Nat.is_le(Sd.Name.len(m), z))}
  N.fits.le(32n, Sd.Name.len(Sc.Elem.bytes(xs)), 15n+z, K.le.trans(5n+Sd.Name.len(L.Uleb(j, m)), 10n+Sd.Name.len(m), 15n+z, uleb.size(j, m), K.le.trans(10n+Sd.Name.len(m), 10n+z, 15n+z, s, K.le.succ(z, 4n+z, K.le.succ(z, 3n+z, K.le.succ(z, 2n+z, K.succ.succ(z)))))), nums.fit(n, h))

# the functions
def code.fit(+n: Nat, +m: Bs(), +h: K.Yes(N.fits(32n, 5n+Sd.Name.len(m)))) -> K.Yes(N.fits(32n, Sd.Name.len(Sc.List.of(n, m)))):
  N.fits.le(32n, Sd.Name.len(Sc.List.of(n, m)), 5n+Sd.Name.len(m), uleb.size(U32.from_nat(n), m), h)

# The registers: a bound for any addresses, so that no checker evaluates the real ones
# a signed number is k bytes or fewer
def sleb.size(k: Nat, +hi: U32, +lo: U32, +r: Bs()) -> K.Yes(Nat.is_le(Sd.Name.len(Lb.Leb.signed.go(~Word(8n), ~By.Put, k, hi, lo, r)), Nat.add(k, Sd.Name.len(r)))):
  match k:
    case 0n:
      K.le.refl(Sd.Name.len(r))
    case 1n++p:
      %L.signed.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, r) : K.Yes(Nat.is_le(Sd.Name.len(_), 1n+Nat.add(p, Sd.Name.len(r))))
      leb.size.if(U32.is_zero(hi) && U32.is_lt(lo, 64), U32.and(lo, 127), r, s => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s), Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), r), {==}, p,
        sleb.size(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), r))

def reg.size(+hi: U32, +lo: U32, +m: Bs()) -> K.Yes(Nat.is_le(Sd.Name.len(It.Gl.bytes([C.As.i64{hi, lo}], m)), 14n+Sd.Name.len(m))):
  sleb.size(10n, hi, lo, Sd.Byte.put(11, m))

def regs.size(as: List<&2, U32>) -> K.Yes(Nat.is_le(Sd.Name.len(It.Gls.bytes(Mp.Regs(as), Nil{})), 14n+Nat.mul(List.length(&2, U32, as), 14n))):
  match as:
    case Nil{}:
      reg.size(Em.Hi(Em.Kind.nil(), 0), 0, as)
    case Con{+a, +rest}:
      +m = It.Gls.bytes(Mp.Regs(rest), Nil{})
      le.app(Sd.Name.len(It.Gl.bytes(Mp.Reg(a), m)), 14n, Sd.Name.len(m), 14n+Nat.mul(List.length(&2, U32, rest), 14n), reg.size(0, U32.shln(a, 3n), m), regs.size(rest))

# the names
def names.fit(+ns: Bs(), +h: K.Yes(N.fits(32n, 11n+Sd.Name.len(ns)))) -> K.Yes(N.fits(32n, Sd.Name.len(F.Sized(M.Name.names(), Mp.Names(ns))))):
  +s = F.Sized(ns, Nil{})
  N.fits.le(32n, Sd.Name.len(F.Sized(M.Name.names(), Mp.Names(ns))), 11n+Sd.Name.len(ns),
    (%Equal.sym(Bs(), List.append(&2, Word(8n), ns, Nil{}), ns, K.app.nil(Word(8n), ns)) : K.Yes(Nat.is_le(6n+Sd.Name.len(L.Uleb(U32.from_nat(Sd.Name.len(ns)), _)), 11n+Sd.Name.len(ns)));
      uleb.size(U32.from_nat(Sd.Name.len(ns)), ns) : K.Yes(Nat.is_le(Sd.Name.len(F.Sized(M.Name.names(), Mp.Names(ns))), 11n+Sd.Name.len(ns)))), h)

# the exports
def exports.fit(+a: Nat, +r: Nat) -> K.Yes(N.fits(32n, Sd.Name.len(Mp.of.Exports(a, r)))):
  +t = F.Sized(Mp.Name.flat(), Sd.Byte.put(2, Sd.Byte.put(1, Nil{})))
  +l = F.Sized(Mp.Name.load(), Sd.Byte.put(0, L.Uleb(U32.from_nat(2n+r), t)))
  +s = F.Sized(Mp.Name.save(), Sd.Byte.put(0, L.Uleb(U32.from_nat(1n+r), l)))
  +y = F.Sized(Mp.Name.run(), Sd.Byte.put(0, L.Uleb(U32.from_nat(r), s)))
  N.fits.le(32n, Sd.Name.len(Mp.of.Exports(a, r)), 61n,
    K.le.trans(17n+Sd.Name.len(L.Uleb(U32.from_nat(a), y)), 22n+Sd.Name.len(y), 61n, uleb.size(U32.from_nat(a), y),
      K.le.trans(27n+Sd.Name.len(L.Uleb(U32.from_nat(r), s)), 32n+Sd.Name.len(s), 61n, uleb.size(U32.from_nat(r), s),
        K.le.trans(38n+Sd.Name.len(L.Uleb(U32.from_nat(1n+r), l)), 43n+Sd.Name.len(l), 61n, uleb.size(U32.from_nat(1n+r), l), uleb.size(U32.from_nat(2n+r), t)))), {==})

# A closed fact, a module of any parts, and the parts of one: each stands alone, since the kernel
# in Lean computes a part anew at each place where it is not the same text on both sides
def regs.fit() -> K.Yes(N.fits(32n, Sd.Name.len(Mp.of.Regs()))):
  +m = It.Gls.bytes(Mp.Regs.start(), Nil{})
  code.fit(List.length(&2, List<&2, C.As>, Mp.Regs.start()), m, N.fits.le(32n, 5n+Sd.Name.len(m), 19n+Nat.mul(List.length(&2, U32, Md.Regs.start(Rt.Layout.main())), 14n), regs.size(Md.Regs.start(Rt.Layout.main())), {==}))

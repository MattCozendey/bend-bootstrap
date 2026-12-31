# Link: each section of a module fits in 32 bits
# ==============================================
#
# When the code and the names do (fit).

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/bits.bend as Bi
import ../../shared/bytes.bend as By
import ../../shared/leb.bend as Lb
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/sections.bend as Sc
import ../../shared/proofs/module.bend as M
import ./bodies.bend as Bo
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nums.bend as Nu

def Bs() -> Data:
  List<&2, Word(8n)>

# Lists
# -----

def le.more(k: Nat, +m: Nat) -> {Nat.is_le(1n+m, 1n+Nat.add(k, m)) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(m)
    case 1n++p:
      K.le.succ(m, Nat.add(p, m), le.more(p, m))

def leb.size.if(z: Bool, -b: U32, +r: Bs(), -more: Bs() -> Bs(), +m: Bs(), e: {more(r) == m : Bs()}, +k: Nat, h: {Nat.is_le(F.len(m), Nat.add(k, F.len(r))) == True{} : Bool}) ->
  {Nat.is_le(F.len(Lb.Leb.if(~Word(8n), ~By.Put, z, b, r, more)), 1n+Nat.add(k, F.len(r))) == True{} : Bool}:
  match z:
    case True{}:
      le.more(k, F.len(r))
    case False{}:
      %Equal.sym(Bs(), more(r), m, e) : {Nat.is_le(F.len(_), Nat.add(k, F.len(r))) == True{} : Bool}
      h

# x is k bytes or fewer
def leb.size(k: Nat, +x: U32, +r: Bs()) -> {Nat.is_le(F.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x, r)), Nat.add(k, F.len(r))) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(F.len(r))
    case 1n++p:
      %L.unsigned.if(p, U32.is_lt(x, 128), x, r) : {Nat.is_le(F.len(_), 1n+Nat.add(p, F.len(r))) == True{} : Bool}
      leb.size.if(U32.is_lt(x, 128), U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), r), {==}, p, leb.size(p, U32.shrn(x, 7n), r))

def uleb.size(+x: U32, +r: Bs()) -> {Nat.is_le(F.len(L.Uleb(x, r)), 5n+F.len(r)) == True{} : Bool}:
  leb.size(5n, x, r)

# a before what is no longer than b
def le.app(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: {Nat.is_le(a, Nat.add(b, c)) == True{} : Bool}, g: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(b, d)) == True{} : Bool}:
  K.le.trans(a, Nat.add(b, c), Nat.add(b, d), h, K.le.mono(b, c, d, g))

# numbers
def nums.size(xs: List<&2, U32>) -> {Nat.is_le(F.len(It.Nums.bytes(xs, Nil{})), Nat.mul(List.length(&2, U32, xs), 5n)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +m = It.Nums.bytes(rest, Nil{})
      +n = List.length(&2, U32, rest)
      le.app(F.len(L.Uleb(x, m)), 5n, F.len(m), Nat.mul(n, 5n), uleb.size(x, m), nums.size(rest))

def times.len(n: Nat, -b: U32, +r: Bs()) -> {F.len(It.Times(n, b, r)) == Nat.add(n, F.len(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, F.len(It.Times(p, b, r)), Nat.add(p, F.len(r)), times.len(p, b, r))

# one type of i words
def ty.size(+i: Nat, +m: Bs()) -> {Nat.is_le(F.len(It.Ty.bytes(It.Ty{i, True{}}, m)), Nat.add(8n+i, F.len(m))) == True{} : Bool}:
  +s = It.Times(i, 126, U321.Put(1, U321.Put(126, m)))
  +e = {Equal.trans(Nat, F.len(s), Nat.add(i, 2n+F.len(m)), 2n+Nat.add(i, F.len(m)), times.len(i, 126, U321.Put(1, U321.Put(126, m))),
    Equal.trans(Nat, Nat.add(i, 2n+F.len(m)), 1n+Nat.add(i, 1n+F.len(m)), 2n+Nat.add(i, F.len(m)), K.add.succ(i, 1n+F.len(m)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(i, 1n+F.len(m)), 1n+Nat.add(i, F.len(m)), K.add.succ(i, F.len(m)))))
      : {F.len(s) == 2n+Nat.add(i, F.len(m)) : Nat}}
  %e : {Nat.is_le(F.len(L.Uleb(U32.from_nat(i), s)), 5n+_) == True{} : Bool}
  uleb.size(U32.from_nat(i), s)

# those of i words, i + 1, and so on, n of them: b bounds the size of each one
def words.size(n: Nat, +i: Nat, +b: Nat, +h: {Nat.is_le(Nat.add(n, 8n+i), b) == True{} : Bool}) -> {Nat.is_le(F.len(It.Tys.bytes(Mp.Types.words(n, i), Nil{})), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +m = It.Tys.bytes(Mp.Types.words(p, 1n+i), Nil{})
      +q = {(%Equal.sym(Nat, Nat.add(p, 9n+i), 1n+Nat.add(p, 8n+i), K.add.succ(p, 8n+i)) : {Nat.is_le(_, b) == True{} : Bool}; h : {Nat.is_le(Nat.add(p, 9n+i), b) == True{} : Bool}) : {Nat.is_le(Nat.add(p, 9n+i), b) == True{} : Bool}}
      +z = Nat.mul(p, b)
      +one = {K.le.trans(8n+i, Nat.add(1n+p, 8n+i), b, (%K.add.comm(8n+i, 1n+p) : {Nat.is_le(8n+i, _) == True{} : Bool}; K.le.add(8n+i, 1n+p) : {Nat.is_le(8n+i, Nat.add(1n+p, 8n+i)) == True{} : Bool}), h) : {Nat.is_le(8n+i, b) == True{} : Bool}}
      K.le.trans(F.len(It.Ty.bytes(It.Ty{i, True{}}, m)), Nat.add(8n+i, F.len(m)), Nat.add(b, z), ty.size(i, m), Bi.le.add2(8n+i, F.len(m), b, z, one, words.size(p, 1n+i, b, q)))

# Numbers of 32 bits
# ------------------

def mul.le(p: Nat, +x: Nat, +y: Nat, +h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_le(Nat.mul(p, x), Nat.mul(p, y)) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      Bi.le.add2(x, Nat.mul(q, x), y, Nat.mul(q, y), h, mul.le(q, x, y, h))

# 2^k times a number of w bits
def mul.fits(+k: Nat, +w: Nat, +p: Nat, +x: Nat, h: {Nat.is_le(x, Q.times2(k, 1n)) == True{} : Bool}, g: {N.fits(w, p) == True{} : Bool}) -> {N.fits(Nat.add(k, w), Nat.mul(p, x)) == True{} : Bool}:
  N.fits.le(Nat.add(k, w), Nat.mul(p, x), Q.times2(k, p), (%A.mul.times2(k, p) : {Nat.is_le(Nat.mul(p, x), _) == True{} : Bool}; mul.le(p, x, Q.times2(k, 1n), h) : {Nat.is_le(Nat.mul(p, x), Q.times2(k, p)) == True{} : Bool}), Dou.fits.times2(k, w, p, g))

def ten.le(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(10n+a, 15n+b) == True{} : Bool}:
  K.le.trans(10n+a, 10n+b, 15n+b, h, K.le.succ(b, 4n+b, K.le.succ(b, 3n+b, K.le.succ(b, 2n+b, K.le.succ(b, 1n+b, K.le.succ(b, b, K.le.refl(b)))))))

def both.go(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, 5n+b) == True{} : Bool}, g: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, 15n+c) == True{} : Bool}:
  K.le.trans(a, 5n+b, 15n+c, h, K.le.trans(b, c, 10n+c, g, (%K.add.comm(c, 10n) : {Nat.is_le(c, _) == True{} : Bool}; K.le.add(c, 10n) : {Nat.is_le(c, 10n+c) == True{} : Bool})))

def limit.words() -> {N.fits(Nu.n16(), 1n+Nt.Fun.limit()) == True{} : Bool}:
  N.fits.pred(Nu.n16(), 1n+Nt.Fun.limit(), Nh.limit.fits())

def limit.type() -> {Nat.is_le(Nat.add(Nt.Fun.limit(), Nu.n16()), Q.times2(Nu.n16(), 1n)) == True{} : Bool}:
  {==}

# the types of the functions of fewer than w words
def types.fit(+w: Nat, +h: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}) -> {N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, It.Ty, Mp.Types(w)), It.Tys.bytes(Mp.Types(w), Nil{})))) == True{} : Bool}:
  +m = It.Tys.bytes(Mp.Types.words(w, 0n), Nil{})
  +c = It.Tys.bytes(Mp.Types(w), Nil{})
  +j = U32.from_nat(List.length(&2, It.Ty, Mp.Types(w)))
  +b = Nat.add(w, Nu.n16())
  +z = Nat.mul(w, b)
  +s1 = {words.size(w, 0n, b, K.le.mono(w, 8n, Nu.n16(), {==})) : {Nat.is_le(F.len(m), z) == True{} : Bool}}
  +s2 = {K.le.trans(F.len(L.Uleb(j, c)), 16n+F.len(m), 16n+z, uleb.size(j, c), s1) : {Nat.is_le(F.len(L.Uleb(j, c)), 16n+z) == True{} : Bool}}
  +s3 = {Bi.le.add2(Nu.n16(), z, b, z, (%K.add.comm(Nu.n16(), w) : {Nat.is_le(Nu.n16(), _) == True{} : Bool}; K.le.add(Nu.n16(), w) : {Nat.is_le(Nu.n16(), b) == True{} : Bool}), K.le.refl(z)) : {Nat.is_le(16n+z, Nat.add(b, z)) == True{} : Bool}}
  +fb = {K.le.trans(b, Nat.add(Nt.Fun.limit(), Nu.n16()), Q.times2(Nu.n16(), 1n), Bi.le.add2(w, Nu.n16(), Nt.Fun.limit(), Nu.n16(), h, {==}), limit.type()) : {Nat.is_le(b, Q.times2(Nu.n16(), 1n)) == True{} : Bool}}
  N.fits.le(Nu.n32(), F.len(L.Uleb(j, c)), Nat.mul(1n+w, b), K.le.trans(F.len(L.Uleb(j, c)), 16n+z, Nat.add(b, z), s2, s3), mul.fits(Nu.n16(), Nu.n16(), 1n+w, b, fb, N.fits.le(Nu.n16(), 1n+w, 1n+Nt.Fun.limit(), K.le.both(w, Nt.Fun.limit(), h), limit.words())))

# 5 bytes for each of n numbers of functions, and some more
def nums.fit(+n: Nat, +h: {N.fits(Nu.n27(), n) == True{} : Bool}) -> {N.fits(Nu.n32(), 15n+Nat.mul(n, 5n)) == True{} : Bool}:
  +z = Nat.mul(n, 5n)
  Bo.fits.sum(15n, z, Nu.n31(), {==}, N.fits.le(Nu.n31(), z, z, K.le.refl(z), mul.fits(4n, Nu.n27(), n, 5n, {==}, h)))

# the sections of the types of the functions, of the table and of what is in it
def funcs.fit(+n: Nat, +xs: List<&2, U32>, +e: {List.length(&2, U32, xs) == n : Nat}, +h: {N.fits(Nu.n27(), n) == True{} : Bool}) -> {N.fits(Nu.n32(), F.len(Sc.List.of(n, It.Nums.bytes(xs, Nil{})))) == True{} : Bool}:
  +m = It.Nums.bytes(xs, Nil{})
  +z = Nat.mul(n, 5n)
  +s = {(%e : {Nat.is_le(F.len(m), Nat.mul(_, 5n)) == True{} : Bool}; nums.size(xs) : {Nat.is_le(F.len(m), z) == True{} : Bool}) : {Nat.is_le(F.len(m), z) == True{} : Bool}}
  N.fits.le(Nu.n32(), F.len(L.Uleb(U32.from_nat(n), m)), 15n+z, both.go(F.len(L.Uleb(U32.from_nat(n), m)), F.len(m), z, uleb.size(U32.from_nat(n), m), s), nums.fit(n, h))

def table.fit(+x: U32) -> {N.fits(Nu.n32(), F.len(Sc.Table.bytes(x))) == True{} : Bool}:
  N.fits.le(Nu.n32(), F.len(Sc.Table.bytes(x)), 8n, uleb.size(x, Nil{}), {==})

def elem.fit(+n: Nat, +h: {N.fits(Nu.n27(), n) == True{} : Bool}) -> {N.fits(Nu.n32(), F.len(Sc.Elem.bytes(M.Upto(n, 0n)))) == True{} : Bool}:
  +xs = M.Upto(n, 0n)
  +m = It.Nums.bytes(xs, Nil{})
  +z = Nat.mul(n, 5n)
  +j = U32.from_nat(List.length(&2, U32, xs))
  +s = {(%M.upto.len(n, 0n) : {Nat.is_le(F.len(m), Nat.mul(_, 5n)) == True{} : Bool}; nums.size(xs) : {Nat.is_le(F.len(m), z) == True{} : Bool}) : {Nat.is_le(F.len(m), z) == True{} : Bool}}
  N.fits.le(Nu.n32(), F.len(Sc.Elem.bytes(xs)), 15n+z, K.le.trans(5n+F.len(L.Uleb(j, m)), 10n+F.len(m), 15n+z, uleb.size(j, m), ten.le(F.len(m), z, s)), nums.fit(n, h))

# the functions
def code.fit(+n: Nat, +m: Bs(), +h: {N.fits(Nu.n32(), 5n+F.len(m)) == True{} : Bool}) -> {N.fits(Nu.n32(), F.len(Sc.List.of(n, m))) == True{} : Bool}:
  N.fits.le(Nu.n32(), F.len(Sc.List.of(n, m)), 5n+F.len(m), uleb.size(U32.from_nat(n), m), h)

# The registers: a bound for any addresses, so that no checker evaluates the real ones
# a signed number is k bytes or fewer
def sleb.size(k: Nat, +hi: U32, +lo: U32, +r: Bs()) -> {Nat.is_le(F.len(Lb.Leb.signed.go(~Word(8n), ~By.Put, k, hi, lo, r)), Nat.add(k, F.len(r))) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(F.len(r))
    case 1n++p:
      %L.signed.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, r) : {Nat.is_le(F.len(_), 1n+Nat.add(p, F.len(r))) == True{} : Bool}
      leb.size.if(U32.is_zero(hi) && U32.is_lt(lo, 64), U32.and(lo, 127), r, s => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s), Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), r), {==}, p,
        sleb.size(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), r))

def reg.size(+hi: U32, +lo: U32, +m: Bs()) -> {Nat.is_le(F.len(It.Gl.bytes([C.As.i64{hi, lo}], m)), 14n+F.len(m)) == True{} : Bool}:
  sleb.size(10n, hi, lo, U321.Put(11, m))

def regs.size(as: List<&2, U32>) -> {Nat.is_le(F.len(It.Gls.bytes(Mp.Regs(as), Nil{})), 14n+Nat.mul(List.length(&2, U32, as), 14n)) == True{} : Bool}:
  match as:
    case Nil{}:
      reg.size(Em.Hi(Em.Kind.nil(), 0), 0, Nil{})
    case Con{+a, +rest}:
      +m = It.Gls.bytes(Mp.Regs(rest), Nil{})
      le.app(F.len(It.Gl.bytes(Mp.Reg(a), m)), 14n, F.len(m), 14n+Nat.mul(List.length(&2, U32, rest), 14n), reg.size(0, U32.shln(a, 3n), m), regs.size(rest))

def regs.any(+as: List<&2, U32>, h: {N.fits(Nu.n32(), 19n+Nat.mul(List.length(&2, U32, as), 14n)) == True{} : Bool}) ->
  {N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(as)), It.Gls.bytes(Mp.Regs(as), Nil{})))) == True{} : Bool}:
  +m = It.Gls.bytes(Mp.Regs(as), Nil{})
  code.fit(List.length(&2, List<&2, C.As>, Mp.Regs(as)), m, N.fits.le(Nu.n32(), 5n+F.len(m), 19n+Nat.mul(List.length(&2, U32, as), 14n), regs.size(as), h))

# the names
def names.fit(+ns: Bs(), +h: {N.fits(Nu.n32(), 11n+F.len(ns)) == True{} : Bool}) -> {N.fits(Nu.n32(), F.len(F.Sized(M.Name.names(), Mp.Names(ns)))) == True{} : Bool}:
  +s = F.Sized(ns, Nil{})
  N.fits.le(Nu.n32(), F.len(F.Sized(M.Name.names(), Mp.Names(ns))), 11n+F.len(ns),
    (%Equal.sym(Bs(), List.append(&2, Word(8n), ns, Nil{}), ns, K.app.nil(Word(8n), ns)) : {Nat.is_le(6n+F.len(L.Uleb(U32.from_nat(F.len(ns)), _)), 11n+F.len(ns)) == True{} : Bool};
      uleb.size(U32.from_nat(F.len(ns)), ns) : {Nat.is_le(F.len(F.Sized(M.Name.names(), Mp.Names(ns))), 11n+F.len(ns)) == True{} : Bool}), h)

# the exports
def exports.fit(+a: Nat, +r: Nat) -> {N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{})))) == True{} : Bool}:
  +t = F.Sized(Mp.Name.flat(), U321.Put(2, U321.Put(1, Nil{})))
  +l = F.Sized(Mp.Name.load(), U321.Put(0, L.Uleb(U32.from_nat(2n+r), t)))
  +s = F.Sized(Mp.Name.save(), U321.Put(0, L.Uleb(U32.from_nat(1n+r), l)))
  +y = F.Sized(Mp.Name.run(), U321.Put(0, L.Uleb(U32.from_nat(r), s)))
  N.fits.le(Nu.n32(), F.len(Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{}))), Nu.n61(),
    K.le.trans(17n+F.len(L.Uleb(U32.from_nat(a), y)), 22n+F.len(y), Nu.n61(), uleb.size(U32.from_nat(a), y),
      K.le.trans(27n+F.len(L.Uleb(U32.from_nat(r), s)), 32n+F.len(s), Nu.n61(), uleb.size(U32.from_nat(r), s),
        K.le.trans(38n+F.len(L.Uleb(U32.from_nat(1n+r), l)), 43n+F.len(l), Nu.n61(), uleb.size(U32.from_nat(1n+r), l), uleb.size(U32.from_nat(2n+r), t)))), {==})

# A closed fact, a module of any parts, and the parts of one: each stands alone, since the kernel
# in Lean computes a part anew at each place where it is not the same text on both sides
def regs.fit() -> {N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Mp.Regs(Md.Regs.start(Tune.layout())), Nil{})))) == True{} : Bool}:
  regs.any(Md.Regs.start(Tune.layout()), {==})

def mod.fit(+ts: List<&2, It.Ty>, +fs: List<&2, F.Fn>, +p: U32, +gs: List<&2, List<&2, C.As>>, +xs: List<&2, It.Xp>, +ns: Maybe<&2, Bs()>) ->
  {N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, It.Ty, ts), It.Tys.bytes(ts, Nil{})))) && (N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})))) && (N.fits(Nu.n32(), F.len(Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs))))) && (N.fits(Nu.n32(), F.len(Sc.Mem.bytes(p))) && (N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, List<&2, C.As>, gs), It.Gls.bytes(gs, Nil{})))) && (N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{})))) && (N.fits(Nu.n32(), F.len(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)))) && (N.fits(Nu.n32(), F.len(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})))) && Sc.Secs.fit(M.names.secs(ns))))))))) == Sc.Secs.fit(M.Mod.secs(M.Mod{ts, fs, p, gs, xs, ns})) : Bool}:
  {==}

def mod.of(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs()) ->
  {M.Mod{Mp.Types(w), fs, U32.from_nat(Rt.Start.pages(~Tune.layout())), Mp.Regs(Md.Regs.start(Tune.layout())), Mp.Exports(a, r), Some{Mp.Names(ns)}} == Mp.Mod(w, fs, a, r, ns) : M.Mod}:
  {==}

# all sections
def fit(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}, +hn: {N.fits(Nu.n27(), List.length(&2, F.Fn, fs)) == True{} : Bool},
  +hc: {N.fits(Nu.n32(), 5n+F.len(F.Fns.bytes(fs, Nil{}))) == True{} : Bool}, +hs: {N.fits(Nu.n32(), 11n+F.len(ns)) == True{} : Bool}) -> {Sc.Secs.fit(M.Mod.secs(Mp.Mod(w, fs, a, r, ns))) == True{} : Bool}:
  +n = List.length(&2, F.Fn, fs)
  +rg = Mp.Regs(Md.Regs.start(Tune.layout()))
  +c1 = Sc.List.of(List.length(&2, It.Ty, Mp.Types(w)), It.Tys.bytes(Mp.Types(w), Nil{}))
  +c3 = Sc.List.of(n, It.Nums.bytes(F.Fns.types(fs), Nil{}))
  +c4 = Sc.Table.bytes(U32.from_nat(n))
  +c5 = Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))
  +c6 = Sc.List.of(List.length(&2, List<&2, C.As>, rg), It.Gls.bytes(rg, Nil{}))
  +c7 = Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{}))
  +c9 = Sc.Elem.bytes(M.Upto(n, 0n))
  +c10 = Sc.List.of(n, F.Fns.bytes(fs, Nil{}))
  +c0 = F.Sized(M.Name.names(), Mp.Names(ns))
  +f0 = {K.and.i(N.fits(Nu.n32(), F.len(c0)), True{}, names.fit(ns, hs), {==}) : {Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)})) == True{} : Bool}}
  +f10 = K.and.i(N.fits(Nu.n32(), F.len(c10)), Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)})), code.fit(n, F.Fns.bytes(fs, Nil{}), hc), f0)
  +f9 = K.and.i(N.fits(Nu.n32(), F.len(c9)), N.fits(Nu.n32(), F.len(c10)) && Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)})), elem.fit(n, hn), f10)
  +t9 = N.fits(Nu.n32(), F.len(c9)) && (N.fits(Nu.n32(), F.len(c10)) && Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)})))
  +f7 = K.and.i(N.fits(Nu.n32(), F.len(c7)), t9, exports.fit(a, r), f9)
  +t7 = N.fits(Nu.n32(), F.len(c7)) && t9
  +f6 = K.and.i(N.fits(Nu.n32(), F.len(c6)), t7, regs.fit(), f7)
  +t6 = N.fits(Nu.n32(), F.len(c6)) && t7
  +f5 = K.and.i(N.fits(Nu.n32(), F.len(c5)), t6, {==}, f6)
  +t5 = N.fits(Nu.n32(), F.len(c5)) && t6
  +f4 = K.and.i(N.fits(Nu.n32(), F.len(c4)), t5, table.fit(U32.from_nat(n)), f5)
  +t4 = N.fits(Nu.n32(), F.len(c4)) && t5
  +f3 = K.and.i(N.fits(Nu.n32(), F.len(c3)), t4, funcs.fit(n, F.Fns.types(fs), M.types.len(fs), hn), f4)
  %mod.of(w, fs, a, r, ns) : {Sc.Secs.fit(M.Mod.secs(_)) == True{} : Bool}
  %mod.fit(Mp.Types(w), fs, U32.from_nat(Rt.Start.pages(~Tune.layout())), rg, Mp.Exports(a, r), Some{Mp.Names(ns)}) : {_ == True{} : Bool}
  K.and.i(N.fits(Nu.n32(), F.len(c1)), N.fits(Nu.n32(), F.len(c3)) && t4, types.fit(w, hw), f3)

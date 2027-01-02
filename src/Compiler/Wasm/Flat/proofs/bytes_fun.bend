# flat: the bound of a function
# =============================
#
# What a function takes besides its code: its size, its locals, the register hp in a local, and
# the test for room.

import Base
import ../../shared/leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ../../../Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ../../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# Locals
# ------

# Emit counts the locals of a code right, when there are fewer than 2^32
def max.le(+n: Nat, +m: Nat, +x: Nat, +e: {Nat.is_le(Nat.max(n, m), x) == True{} : Bool}, +f: K.Yes(N.fits(32n, x))) -> {U32.max(U32.from_nat(n), U32.from_nat(( m))) == U32.from_nat(Nat.max(n, ( m))) : U32}:
  Lc.max(n, m, N.fits.le(32n, n, x, K.le.trans(n, Nat.max(n, m), x, A.max.l(n, m), e), f), N.fits.le(32n, m, x, K.le.trans(m, Nat.max(n, m), x, A.max.r(n, m), e), f))

def seen(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +x: Nat, +e: K.Yes(Nat.is_le(Lc.Last(c, n, m), x)), +f: K.Yes(N.fits(32n, x))) -> {Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Lc.Last(c, n, m)), Lc.Cells(c, b)} : Em.Seen}:
  match c:
    case Nt.Ins.let{_, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)
    case Nt.Ins.if{_, _, _, +h, +k}:
      -t1 = Em.Ins.seen(k, U32.from_nat(n), Em.Ins.seen(h, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}))
      +y = Lc.Last(h, n, m)
      %seen(k, n, y, Lc.Cells(h, b), x, e, f) : {t1 == _ : Em.Seen}
      %seen(h, n, m, b, x, K.le.trans(y, Lc.Last(k, n, y), x, Lc.last.m(k, n, y), e), f) : {t1 == Em.Ins.seen(k, U32.from_nat(n), _) : Em.Seen}
      {==}
    case Nt.Ins.cell{_, _, +c2}:
      seen(c2, 1n+n, m, True{}, x, e, f)
    case Nt.Ins.call{_, _, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)
    case Nt.Ins.store{_, _, _, +c2}:
      seen(c2, n, m, b, x, e, f)
    case Nt.Ins.set{_, _, +c2}:
      seen(c2, n, m, b, x, e, f)
    case Nt.Ins.put{_, _, _, +c2}:
      seen(c2, n, m, b, x, e, f)
    case Nt.Ins.grow{_, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)
    case Nt.Ins.jump{_, _}:
      %max.le(n, m, x, e, f) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.goto{_, _}:
      %max.le(n, m, x, e, f) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.ret{_}:
      %max.le(n, m, x, e, f) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.trap{}:
      %max.le(n, m, x, e, f) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.flat_grow{_, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)
    case Nt.Ins.flat_set{_, _, +c2}:
      seen(c2, n, m, b, x, e, f)
    case Nt.Ins.flat_get{_, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)

# Constants
# ---------

# 8 times a number has 3 bits more

def fits.eight(+w: Nat, +n: Nat, f: K.Yes(N.fits(w, n))) -> K.Yes(N.fits(3n+w, Q.times2(3n, n))):
  Q.fits.double(Nat.double(Nat.double(n)), 2n+w, Q.fits.double(Nat.double(n), 1n+w, Q.fits.double(n, w, f)))

# m words, when there are 32 for each of at most x locals
def fits.words(+w: Nat, +m: Nat, +x: Nat, +h: K.Yes(Nat.is_le(m, Nat.mul(32n, x))), +f: K.Yes(N.fits(w, 1n+x))) -> K.Yes(N.fits(Nat.add(6n, w), m)):
  N.fits.le(Nat.add(6n, w), m, Nat.mul(32n, 1n+x), L.le([m, x], [L.F{L.V{0n}, L.M{32n, L.V{1n}}}], L.V{0n}, L.M{32n, L.P{L.C{1n}, L.V{1n}}}, (h, {==})), U.fits.mul(6n, w, 32n, 1n+x, {==}, f))

# any number of 32 bits, times 8
def shift.zero(x: U32) -> {U32.shrn(U32.shrn(x, 29n), 7n) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# the names of a function
def hdr0(f: Nt.Fn) -> K.Yes(Nat.is_le(In.Z(Em.Wd.put(Nt.Wd.hdr{0n, f}, Nil{})), 8n)):
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      In.plain(Sc.Sleb.room(10n, Em.Hi(Em.Kind.hdr(0n), 0), U32.from_nat(u)), 7n, Nu.high(Em.Hi(Em.Kind.hdr(0n), 0), U32.from_nat(u), {==}, {==}, {==}))

def fun.word(f: Nt.Fn) -> K.Yes(Nat.is_le(In.Z(Em.Wd.put(Nt.Wd.fun{f}, Nil{})), 8n)):
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      In.plain(Sc.Sleb.room(10n, Em.Hi(Em.Kind.fun(), 0), U32.from_nat(u)), 7n, Nu.high(Em.Hi(Em.Kind.fun(), 0), U32.from_nat(u), {==}, {==}, {==}))

def exp.word(f: Nt.Fn) -> K.Yes(Nat.is_le(In.Z(Em.Wd.put(Nt.Wd.exp{f}, Nil{})), 8n)):
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      In.plain(Sc.Sleb.room(10n, Em.Hi(Em.Kind.exp(), 0), U32.from_nat(u)), 7n, Nu.high(Em.Hi(Em.Kind.exp(), 0), U32.from_nat(u), {==}, {==}, {==}))

# The test for room
# -----------------

# the code i of the function f of nw words, which asks for m words
def Tested(m: Nat, +f: Nt.Fn, +nw: Nat, i: Nt.Ins) -> Nt.Ins:
  match m:
    case 0n:
      i
    case 1n+(+q):
      Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+q}}},
        Te.jump.rt(nw, q, f), i}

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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# Locals
# ------

# Emit counts the locals of a code right, when there are fewer than 2^32
def seen(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +x: Nat, +e: {Nat.is_le(Lc.Last(c, n, m), x) == True{} : Bool}, +f: Ok(N.fits(32n, x))) -> {Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Lc.Last(c, n, m)), Lc.Cells(c, b)} : Em.Seen}:
  match c:
    case Nt.Ins.let{_, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)
    case Nt.Ins.if{_, _, _, +h, +k}:
      +y = Lc.Last(h, n, m)
      Equal.trans(Em.Seen, Em.Ins.seen(k, U32.from_nat(n), Em.Ins.seen(h, U32.from_nat(n), Em.Seen{U32.from_nat(m), b})), Em.Ins.seen(k, U32.from_nat(n), Em.Seen{U32.from_nat(y), Lc.Cells(h, b)}), Em.Seen{U32.from_nat(Lc.Last(k, n, y)), Lc.Cells(k, Lc.Cells(h, b))},
        Equal.cong(Em.Seen, Em.Seen, r => Em.Ins.seen(k, U32.from_nat(n), r), Em.Ins.seen(h, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}), Em.Seen{U32.from_nat(y), Lc.Cells(h, b)}, seen(h, n, m, b, x, K.le.trans(y, Lc.Last(k, n, y), x, Lc.last.m(k, n, y), e), f)),
        seen(k, n, y, Lc.Cells(h, b), x, e, f))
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
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)),
        Lc.max(n, m, N.fits.le(32n, n, x, K.le.trans(n, Nat.max(n, m), x, Lc.max.l(n, m), e), f), N.fits.le(32n, m, x, K.le.trans(m, Nat.max(n, m), x, Lc.max.r(n, m), e), f)))
    case Nt.Ins.goto{_, _}:
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)),
        Lc.max(n, m, N.fits.le(32n, n, x, K.le.trans(n, Nat.max(n, m), x, Lc.max.l(n, m), e), f), N.fits.le(32n, m, x, K.le.trans(m, Nat.max(n, m), x, Lc.max.r(n, m), e), f)))
    case Nt.Ins.ret{_}:
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)),
        Lc.max(n, m, N.fits.le(32n, n, x, K.le.trans(n, Nat.max(n, m), x, Lc.max.l(n, m), e), f), N.fits.le(32n, m, x, K.le.trans(m, Nat.max(n, m), x, Lc.max.r(n, m), e), f)))
    case Nt.Ins.trap{}:
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)),
        Lc.max(n, m, N.fits.le(32n, n, x, K.le.trans(n, Nat.max(n, m), x, Lc.max.l(n, m), e), f), N.fits.le(32n, m, x, K.le.trans(m, Nat.max(n, m), x, Lc.max.r(n, m), e), f)))
    case Nt.Ins.flat_grow{_, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)
    case Nt.Ins.flat_set{_, _, +c2}:
      seen(c2, n, m, b, x, e, f)
    case Nt.Ins.flat_get{_, +c2}:
      seen(c2, 1n+n, m, b, x, e, f)

# Constants
# ---------

# 8 times a number has 3 bits more
def fits.double(+w: Nat, +n: Nat, +f: Ok(N.fits(w, n))) -> Ok(N.fits(1n+w, Nat.double(n))):
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : Ok(N.fits(1n+w, _))
  U.fits.sum(n, n, w, f, f)

def fits.eight(+w: Nat, +n: Nat, f: Ok(N.fits(w, n))) -> Ok(N.fits(3n+w, Q.times2(3n, n))):
  fits.double(2n+w, Nat.double(Nat.double(n)), fits.double(1n+w, Nat.double(n), fits.double(w, n, f)))

# m words, when there are 32 for each of at most x locals
def fits.words(+w: Nat, +m: Nat, +x: Nat, +h: {Nat.is_le(m, Nat.mul(32n, x)) == True{} : Bool}, +f: Ok(N.fits(w, 1n+x))) -> Ok(N.fits(Nat.add(6n, w), m)):
  N.fits.le(Nat.add(6n, w), m, Nat.mul(32n, 1n+x), Li.lin([m, x], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}], Li.Ex.v{0n}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (h, {==})), U.fits.mul(6n, w, 32n, 1n+x, {==}, f))

# any number of 32 bits, times 8
def shift.zero(x: U32) -> {U32.shrn(U32.shrn(x, 29n), 7n) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def eight.any(+x: U32) -> {Nat.is_le(Sc.Sleb.room(10n, U32.shrn(x, 29n), U32.shln(x, 3n)), 6n) == True{} : Bool}:
  +hi = U32.shrn(x, 29n)
  +lo = U32.shln(x, 3n)
  Nu.sleb.any(9n, hi, lo, 5n,
    (%Equal.sym(U32, U32.shrn(hi, 7n), 0, shift.zero(x)) : {Nat.is_le(Sc.Sleb.room(9n, _, Lb.Leb.next(hi, lo)), 5n) == True{} : Bool}; Nu.low(4n, Lb.Leb.next(hi, lo)) : {Nat.is_le(Sc.Sleb.room(9n, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)), 5n) == True{} : Bool}))

# the names of a function
def hdr0(f: Nt.Fn) -> {Nat.is_le(In.Z(Em.Wd.put(Nt.Wd.hdr{0n, f}, Nil{})), 8n) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      In.plain(Sc.Sleb.room(10n, Em.Hi(Em.Kind.hdr(0n), 0), U32.from_nat(u)), 7n, In.ins.high(Em.Hi(Em.Kind.hdr(0n), 0), U32.from_nat(u), {==}, {==}, {==}))

def fun.word(f: Nt.Fn) -> {Nat.is_le(In.Z(Em.Wd.put(Nt.Wd.fun{f}, Nil{})), 8n) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      In.plain(Sc.Sleb.room(10n, Em.Hi(Em.Kind.fun(), 0), U32.from_nat(u)), 7n, In.ins.high(Em.Hi(Em.Kind.fun(), 0), U32.from_nat(u), {==}, {==}, {==}))

def exp.word(f: Nt.Fn) -> {Nat.is_le(In.Z(Em.Wd.put(Nt.Wd.exp{f}, Nil{})), 8n) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      In.plain(Sc.Sleb.room(10n, Em.Hi(Em.Kind.exp(), 0), U32.from_nat(u)), 7n, In.ins.high(Em.Hi(Em.Kind.exp(), 0), U32.from_nat(u), {==}, {==}, {==}))

# The test for room
# -----------------

# the code i of the function f of nw words, which asks for m words
def Tested(m: Nat, +f: Nt.Fn, +nw: Nat, i: Nt.Ins) -> Nt.Ins:
  match m:
    case 0n:
      i
    case 1n+(+q):
      Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+q}}},
        Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(nw)}, Sl.Exp.locs(nw, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+q}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, i}

# the test for room of a function of 1 word, where hp is in a local or in its global
def test1.l(+r: Nat, +o: Nat, +l: Nat, +t: U32, +h: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.local{h}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 1n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n))), Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))))))) == True{} : Bool}:
  +hh = In.hp(r, o, False{}, t, h, 0n, cx)
  In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(1n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, (hh, (h8, (({==}, (h1, (hdr0(f), ({==}, Unit{})))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))), Unit{})))), {==})

def test1.g(+r: Nat, +o: Nat, +l: Nat, +t: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.global{}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 1n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n))), Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))))))) == True{} : Bool}:
  In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(1n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))], cx, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, (h8, (({==}, (h1, (hdr0(f), ({==}, Unit{})))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))), Unit{}))), {==})

# the test for room of a function of 2 words, where hp is in a local or in its global
def test2.l(+r: Nat, +o: Nat, +l: Nat, +t: U32, +h: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.local{h}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 2n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n))), Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(2n, 2n), In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))))))) == True{} : Bool}:
  +hh = In.hp(r, o, False{}, t, h, 0n, cx)
  In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(2n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}}, (hh, (h8, (({==}, ({==}, (h1, (hdr0(f), ({==}, Unit{}))))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))), Unit{})))), {==})

def test2.g(+r: Nat, +o: Nat, +l: Nat, +t: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.global{}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 2n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n))), Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(2n, 2n), In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))))))) == True{} : Bool}:
  In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(2n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))], cx, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}}, (h8, (({==}, ({==}, (h1, (hdr0(f), ({==}, Unit{}))))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))), Unit{}))), {==})

# the test for room of a function of 3 words, where hp is in a local or in its global
def test3.l(+r: Nat, +o: Nat, +l: Nat, +t: U32, +h: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.local{h}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 3n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n))), Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(3n, 2n), In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))))))) == True{} : Bool}:
  +hh = In.hp(r, o, False{}, t, h, 0n, cx)
  In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(3n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}}, (hh, (h8, (({==}, ({==}, ({==}, (h1, (hdr0(f), ({==}, Unit{})))))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))), Unit{})))), {==})

def test3.g(+r: Nat, +o: Nat, +l: Nat, +t: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.global{}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 3n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n))), Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(3n, 2n), In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))))))) == True{} : Bool}:
  In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(3n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))], cx, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}}, (h8, (({==}, ({==}, ({==}, (h1, (hdr0(f), ({==}, Unit{})))))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))), Unit{}))), {==})

# the test for room of a function of 4 words, where hp is in a local or in its global
def test4.l(+r: Nat, +o: Nat, +l: Nat, +t: U32, +h: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.local{h}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 4n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n))), Nat.add(Nat.add(19n, r), Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(4n, 2n), In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))))))) == True{} : Bool}:
  +hh = In.hp(r, o, False{}, t, h, 0n, cx)
  In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{3n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(4n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}}, (hh, (h8, (({==}, ({==}, ({==}, ({==}, (h1, (hdr0(f), ({==}, Unit{}))))))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, 0n)))), Unit{})))), {==})

def test4.g(+r: Nat, +o: Nat, +l: Nat, +t: U32, +q: Nat, +f: Nt.Fn, +c: Nt.Ins, +x8: Nat, +x1: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.global{}, 0n), +h8: Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), +h1: Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Tested(1n+q, f, 4n, c), U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n))), Nat.add(20n, Nat.add(x8, Nat.add(x1, Nat.add(Nat.mul(4n, 2n), In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))))))) == True{} : Bool}:
  In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{3n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(4n)}, 1n}], [Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)), 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))], cx, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}}, (h8, (({==}, ({==}, ({==}, ({==}, (h1, (hdr0(f), ({==}, Unit{}))))))), (K.le.refl(In.Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n)))), Unit{}))), {==})

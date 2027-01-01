import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/proofs/room.bend as Rm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/spots_far.bend as Fa
import ../../Machine/proofs/writes.bend as W
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_like_host.bend as Lh
import ./lanes_done_bytes.bend as By
import ./lanes_done_grow.bend as Gw
import ./lanes_done_input.bend as In

# The bytes that a question names, in two memories
# ================================================
#
# For Done.law. m: the buffers of the way, u: the real ones. LEMMA said: the host reads the same bytes in both

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  List<&2, Word(8n)>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Bs()>

def Mu() -> Data:
  Maybe<&2, U32>

# A word
# ------

# a word of whole pages has an address
def low(b: Bool, +i: U32, +y: U32, +ly: Yes(U32.is_lt(y, 65536)), +eb: {U32.is_lt(i, 1073741824) == b : Bool}, h: Yes(U32.is_lt(i, U32.mul(y, 16384)))) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd(Yes(False{}), Gw.words.lt(y, ly, Gw.le.trans(1073741824, i, U32.mul(y, 16384), Lh.big(i, 1073741824, eb), Lh.le.of.nat(i, U32.mul(y, 16384), Gw.lt.le(U32.to_nat(i), U32.to_nat(U32.mul(y, 16384)), Q.lt.nat(i, U32.mul(y, 16384), h))))))

def has(+b: Mm.Buffer, +i: U32, +y: U32, +ly: Yes(U32.is_lt(y, 65536)), +e: {Mm.Buffer.size(b) == U32.mul(y, 16384) : U32}, +h: Yes(U32.is_lt(i, U32.mul(y, 16384)))) -> Yes(Me.Has(b, i)):
  %Equal.sym(U32, Mm.Buffer.size(b), U32.mul(y, 16384), e) : Yes(Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, _)))
  K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, U32.mul(y, 16384)), low(U32.is_lt(i, 1073741824), i, y, ly, {==}, h), h)

def Pick(p: Bool, +x: U32) -> Mu():
  Bool.pick(Mu(), p, Some{x}, None{})

def word.of(+p: Bool, +q: Bool, +x: U32, +y: U32, +hp: Yes(p), +hq: Yes(q), +e: {Pick(p, x) == Pick(q, y) : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, (%hp : {Pick(_, x) == Some{y} : Mu()}; (%hq : {Pick(p, x) == Pick(_, y) : Mu()}; e)))

def bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def word(+b: Mm.Buffer, +c: Mm.Buffer, +i: U32, +hb: Yes(Me.Has(b, i)), +hc: Yes(Me.Has(c, i)), +e: {Me.Read.of(b, i) == Me.Read.of(c, i) : Mu()}) -> {Mm.Buffer.word(b, i) == Mm.Buffer.word(c, i) : Word(32n)}:
  Equal.cong(U32, Word(32n), u => bits(u), U32{Mm.Buffer.word(b, i)}, U32{Mm.Buffer.word(c, i)}, word.of(Me.Has(b, i), Me.Has(c, i), U32{Mm.Buffer.word(b, i)}, U32{Mm.Buffer.word(c, i)}, hb, hc, e))

# The bytes of some words
# -----------------------

def Four(+w: Word(32n), rest: Bs()) -> Bs():
  Con{Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, w)), Con{Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, w)), Con{Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Con{Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w)), rest}}}}

def at.of(+m: Mm.Buffers, +b: Mm.Buffer, +i: U32, +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}) -> {Me.Read(m, 1, i) == Me.Read.of(b, i) : Mu()}:
  %Equal.sym(MB(), Mm.Buffers.at(m, 1), Some{b}, e) : {W.Read.at(_, i) == Me.Read.of(b, i) : Mu()}
  {==}

def same.at(+m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +i: U32, +eb: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +ec: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1)) -> {Me.Read.of(b, i) == Me.Read.of(c, i) : Mu()}:
  Equal.trans(Mu(), Me.Read.of(b, i), Me.Read(m, 1, i), Me.Read.of(c, i), Equal.sym(Mu(), Me.Read(m, 1, i), Me.Read.of(b, i), at.of(m, b, i, eb)),
    Equal.trans(Mu(), Me.Read(m, 1, i), Me.Read(u, 1, i), Me.Read.of(c, i), By.reads(m, u, i, w, s), at.of(u, c, i, ec)))

def under(+q: Nat, +z: U32, +h: Yes(Nat.is_lt(q, U32.to_nat(z)))) -> Yes(U32.is_lt(Gr.U(q), z)):
  Lh.lt.of.nat(Gr.U(q), z, (%Equal.sym(Nat, U32.to_nat(Gr.U(q)), q, Nm.fits.eq(Nu.n32(), q, Nm.fits.le(Nu.n32(), q, U32.to_nat(z), Gw.lt.le(q, U32.to_nat(z), h), Na.to.fits(z)))) : Yes(Nat.is_lt(_, U32.to_nat(z))); h))

def bytes(k: Nat, +q: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +y: U32, +ly: Yes(U32.is_lt(y, 65536)), +eb: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +ec: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1),
  +sb: {Mm.Buffer.size(b) == U32.mul(y, 16384) : U32}, +sc: {Mm.Buffer.size(c) == U32.mul(y, 16384) : U32}, +h: Gc.Le(Nat.add(q, k), U32.to_nat(U32.mul(y, 16384)))) -> {Sv.Spirv.bytes(k, Gr.U(q), b) == Sv.Spirv.bytes(k, Gr.U(q), c) : Bs()}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +z = U32.mul(y, 16384)
      +h1 = {(%K.add.succ(q, p) : Gc.Le(_, U32.to_nat(z)); h) : Gc.Le(1n+Nat.add(q, p), U32.to_nat(z))}
      +l = {under(q, z, K.le.lt(q, U32.to_nat(z), K.le.trans(1n+q, 1n+Nat.add(q, p), U32.to_nat(z), K.le.add(q, p), h1))) : Yes(U32.is_lt(Gr.U(q), z))}
      +r = {(%Equal.sym(U32, U32.inc(Gr.U(q)), Gr.U(1n+q), Fa.next(q)) : {Sv.Spirv.bytes(p, _, b) == Sv.Spirv.bytes(p, _, c) : Bs()}; bytes(p, 1n+q, m, u, b, c, y, ly, eb, ec, w, s, sb, sc, h1)) : {Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), b) == Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), c) : Bs()}}
      Equal.trans(Bs(), Four(Mm.Buffer.word(b, Gr.U(q)), Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), b)), Four(Mm.Buffer.word(c, Gr.U(q)), Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), b)), Four(Mm.Buffer.word(c, Gr.U(q)), Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), c)),
        Equal.cong(Word(32n), Bs(), x => Four(x, Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), b)), Mm.Buffer.word(b, Gr.U(q)), Mm.Buffer.word(c, Gr.U(q)), word(b, c, Gr.U(q), has(b, Gr.U(q), y, ly, sb, l), has(c, Gr.U(q), y, ly, sc, l), same.at(m, u, b, c, Gr.U(q), eb, ec, w, s))),
        Equal.cong(Bs(), Bs(), x => Four(Mm.Buffer.word(c, Gr.U(q)), x), Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), b), Sv.Spirv.bytes(p, U32.inc(Gr.U(q)), c), r))

# How many words
# --------------

def quarter(v: Nat, c: Nat, h: Gc.Le(v, 3n+Nat.mul(c, 4n))) -> Gc.Le(Q.half(Q.half(v)), c):
  match v c:
    case 0n +c:
      K.le.of_zero(c)
    case 1n +c:
      K.le.of_zero(c)
    case 2n +c:
      K.le.of_zero(c)
    case 3n +c:
      K.le.of_zero(c)
    case 4n++v 0n:
      K.ff(Gc.Le(Q.half(Q.half(4n+v)), 0n), h)
    case 4n+v 1n+c:
      quarter(v, c, h)

def add.le(+n: U32) -> Gc.Le(U32.to_nat(U32.add(n, 3)), 3n+U32.to_nat(n)):
  %Ar.as.nat(n) : Gc.Le(U32.to_nat(U32.add(_, 3)), 3n+U32.to_nat(n))
  %Equal.sym(U32, U32.add(Gr.U(U32.to_nat(n)), Gr.U(3n)), Gr.U(Nat.add(U32.to_nat(n), 3n)), Gr.add.nat(U32.to_nat(n), 3n)) : Gc.Le(U32.to_nat(_), 3n+U32.to_nat(n))
  %K.add.comm(U32.to_nat(n), 3n) : Gc.Le(U32.to_nat(Gr.U(Nat.add(U32.to_nat(n), 3n))), _)
  %Nm.u32.from(Nat.add(U32.to_nat(n), 3n)) : Gc.Le(U32.to_nat(_), Nat.add(U32.to_nat(n), 3n))
  Na.bits.le(Nat.add(U32.to_nat(n), 3n))

def count(+b: Mm.Buffer, +a: U32, +n: U32, +h: Yes(Sv.Spirv.has(b, a, n))) -> Gc.Le(Nat.add(U32.to_nat(Ln.U32.div4(a)), U32.to_nat(Ln.U32.div4(U32.add(n, 3)))), U32.to_nat(Mm.Buffer.size(b))):
  +s = Mm.Buffer.size(b)
  +w = Ln.U32.div4(a)
  +z = U32.to_nat(s)
  +v = U32.to_nat(w)
  +one = Bool.not(U32.is_lt(s, w))
  +two = Bool.not(U32.is_lt(U32.mul(U32.sub(s, w), 4), n))
  +al = Ln.U32.fits(a, 3)
  +le = {Rm.not.lt(s, w, K.and.r(al, one, K.and.l(Bool.and(al, one), two, h))) : Gc.Le(v, z)}
  +ge = {Rm.not.lt(U32.mul(U32.sub(s, w), 4), n, K.and.r(Bool.and(al, one), two, h)) : Gc.Le(U32.to_nat(n), U32.to_nat(U32.mul(U32.sub(s, w), 4)))}
  +up = {K.le.trans(U32.to_nat(n), U32.to_nat(U32.mul(U32.sub(s, w), 4)), Nat.mul(Nat.sub(z, v), 4n), ge, Rm.bytes.le(s, w, le)) : Gc.Le(U32.to_nat(n), Nat.mul(Nat.sub(z, v), 4n))}
  +c = {(%Equal.sym(Nat, U32.to_nat(Ln.U32.div4(U32.add(n, 3))), Q.half(Q.half(U32.to_nat(U32.add(n, 3)))), Rm.quarter(U32.add(n, 3))) : Gc.Le(_, Nat.sub(z, v));
    quarter(U32.to_nat(U32.add(n, 3)), Nat.sub(z, v), K.le.trans(U32.to_nat(U32.add(n, 3)), 3n+U32.to_nat(n), 3n+Nat.mul(Nat.sub(z, v), 4n), add.le(n), up))) : Gc.Le(U32.to_nat(Ln.U32.div4(U32.add(n, 3))), Nat.sub(z, v))}
  (%K.le.sub(v, z, le) : Gc.Le(Nat.add(v, U32.to_nat(Ln.U32.div4(U32.add(n, 3)))), _); K.le.mono(v, U32.to_nat(Ln.U32.div4(U32.add(n, 3))), Nat.sub(z, v), c))

# The question
# ------------

def Words(+b: Mm.Buffer, +a: U32, +n: U32) -> Bs():
  Sv.Spirv.bytes(U32.to_nat(Ln.U32.div4(U32.add(n, 3))), Ln.U32.div4(a), b)

def Cut(t: Bool, xs: Bs(), +n: U32) -> Ms():
  Bool.pick(Ms(), t, Some{List.take(&2, Word(8n), xs, U32.to_nat(n))}, None{})

def words(+a: U32, +n: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +y: U32, +ly: Yes(U32.is_lt(y, 65536)), +eb: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +ec: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1),
  +sb: {Mm.Buffer.size(b) == U32.mul(y, 16384) : U32}, +sc: {Mm.Buffer.size(c) == U32.mul(y, 16384) : U32}, +h: Yes(Sv.Spirv.has(b, a, n))) -> {Words(b, a, n) == Words(c, a, n) : Bs()}:
  +k = {U32.to_nat(Ln.U32.div4(U32.add(n, 3))) : Nat}
  +q = {U32.to_nat(Ln.U32.div4(a)) : Nat}
  %Ar.as.nat(Ln.U32.div4(a)) : {Sv.Spirv.bytes(k, _, b) == Sv.Spirv.bytes(k, _, c) : Bs()}
  bytes(k, q, m, u, b, c, y, ly, eb, ec, w, s, sb, sc, (%sb : Gc.Le(Nat.add(q, k), U32.to_nat(_)); count(b, a, n, h)))

def read.if(t: Bool, +a: U32, +n: U32, +x: Bs(), +m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +y: U32, +ly: Yes(U32.is_lt(y, 65536)), +eb: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +ec: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1),
  +sb: {Mm.Buffer.size(b) == U32.mul(y, 16384) : U32}, +sc: {Mm.Buffer.size(c) == U32.mul(y, 16384) : U32}, +et: {Sv.Spirv.has(b, a, n) == t : Bool}, e: {Cut(t, Words(b, a, n), n) == Some{x} : Ms()}) -> {Sv.Spirv.read(c, a, n) == Some{x} : Ms()}:
  match t:
    case False{}:
      K.none.some(Bs(), {Sv.Spirv.read(c, a, n) == Some{x} : Ms()}, x, e)
    case True{}:
      %Equal.sym(Bool, Sv.Spirv.has(c, a, n), True{}, In.has.same(b, c, a, n, Equal.trans(U32, Mm.Buffer.size(b), U32.mul(y, 16384), Mm.Buffer.size(c), sb, Equal.sym(U32, Mm.Buffer.size(c), U32.mul(y, 16384), sc)), et)) : {Cut(_, Words(c, a, n), n) == Some{x} : Ms()}
      (%words(a, n, m, u, b, c, y, ly, eb, ec, w, s, sb, sc, et) : {Cut(True{}, _, n) == Some{x} : Ms()}; e)

def said.of(p: MB(), q: MB(), +a: U32, +n: U32, +x: Bs(), +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +ly: Yes(U32.is_lt(y, 65536)), +ep: {Mm.Buffers.at(m, 1) == p : MB()}, +eq: {Mm.Buffers.at(u, 1) == q : MB()}, +w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1),
  +sp: {W.Size.of(p) == Some{U32.mul(y, 16384)} : Mu()}, +sq: {W.Size.of(q) == Some{U32.mul(y, 16384)} : Mu()}, e: {Maybe.bind(&2, Mm.Buffer, Bs(), p, b => Sv.Spirv.read(b, a, n)) == Some{x} : Ms()}) -> {Maybe.bind(&2, Mm.Buffer, Bs(), q, b => Sv.Spirv.read(b, a, n)) == Some{x} : Ms()}:
  match p q:
    case Some{+b} Some{+c}:
      read.if(Sv.Spirv.has(b, a, n), a, n, x, m, u, b, c, y, ly, ep, eq, w, s, K.some.inj(U32, Mm.Buffer.size(b), U32.mul(y, 16384), sp), K.some.inj(U32, Mm.Buffer.size(c), U32.mul(y, 16384), sq), {==}, e)
    case None{} q:
      K.none.some(U32, {Maybe.bind(&2, Mm.Buffer, Bs(), q, b => Sv.Spirv.read(b, a, n)) == Some{x} : Ms()}, U32.mul(y, 16384), sp)
    case Some{_} None{}:
      K.none.some(U32, {None{} == Some{x} : Ms()}, U32.mul(y, 16384), sq)

# LEMMA
def said(+a: U32, +n: U32, +x: Bs(), +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +ly: Yes(U32.is_lt(y, 65536)), +sz: {W.Size(m, 1) == Some{U32.mul(y, 16384)} : Mu()}, +w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1), e: {Sv.Spirv.said(m, a, n) == Some{x} : Ms()}) -> {Sv.Spirv.said(u, a, n) == Some{x} : Ms()}:
  said.of(Mm.Buffers.at(m, 1), Mm.Buffers.at(u, 1), a, n, x, m, u, y, ly, {==}, {==}, w, s, sz, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), Some{U32.mul(y, 16384)}, s, sz), e)

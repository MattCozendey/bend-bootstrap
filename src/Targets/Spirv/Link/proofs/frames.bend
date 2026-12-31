import Base
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/fetch.bend as F
import ../../Shader/proofs/meaning.bend as Me
import ./rel.bend as Re
import ./state.bend as St
import ../../../../Shared/proofs/nums.bend as Nms

# Call frames and control-buffer room
# ===================================
#
# Buffer 0 holds 64-bit slots:
# - 0..7: host control / status words
# - 8..15: Native registers
# - 16..19: page counts (cells, arrays)
# - 32..47: saved (pc, fp) for calls at depth 0..15
# - 64..: two banks of size `top` for each depth sp < 16

def Base(sp: Nat, top: Nat) -> Nat:
  Nat.add(Nms.n64(), Nat.mul(sp, Nat.double(top)))

def Fp(+sp: Nat, +top: Nat, bank: Bool) -> Nat:
  Bool.pick(Nat, bank, Nat.add(Base(sp, top), top), Base(sp, top))

def Alt(+sp: Nat, +top: Nat, bank: Bool) -> Nat:
  Bool.pick(Nat, bank, Base(sp, top), Nat.add(Base(sp, top), top))

def Frame.end(top: Nat) -> Nat:
  Nat.add(Nms.n64(), Nat.mul(Nms.n16(), Nat.double(top)))

# Buffer b has z words (z < 2^30), enough for e slots
def Space(+m: Mm.Buffers, +b: U32, +e: Nat) -> Data:
  Sigma<&2, &2, Nat, z => K.P2({W.Size(m, b) == Some{Gr.U(z)} : Maybe<&2, U32>},
    K.P2({N.fits(Nms.n30(), z) == True{} : Bool}, Li.Le(Nat.double(e), z)))>

# Buffer 0 has space for all 16 call frames of 2 * top slots, and the code says that a frame has these
def Room(+m: Mm.Buffers, +top: Nat) -> Data:
  K.P2(Space(m, 0, Frame.end(top)), F.At(m, 3, 4, U32.from_nat(Nat.double(top))))

# One pending call frame on the stack. Floor: nothing is known of the caller. A lane starts at the depth 1, and has none
type Saved is Data:
  Saved{pc: U32, bank: Bool, vs: List<&2, Nt.Wd>}
  Floor{}

def Call.at(+n: Re.Nums, +top: Nat, +d: Nat, c: Saved, +m: Mm.Buffers) -> Data:
  match c:
    case Saved{pc, bank, vs}:
      K.P2(Li.Le(Nv.Wds.length(vs), top),
        K.P2(W.Holds(m, 0, St.At(Nat.add(Nms.n32(), d)), pc, U32.from_nat(Fp(d, top, bank))),
          St.Words(vs, n, m, 0, Fp(d, top, bank))))
    case Floor{}:
      Unit

def Depth(cs: List<&2, Saved>) -> Nat:
  List.length(&2, Saved, cs)

def Calls(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, rest}:
      K.P2(Call.at(n, top, List.length(&2, Saved, rest), c, m), Calls(rest, n, top, m))

# Power-of-two fits and U32 page arithmetic
# -----------------------------------------

def cmp.cat.lt(k: Nat, a: Word(k), b: Word(k), +ha: Word(2n), +hb: Word(2n), h: {Word.cmp(2n, ha, hb) == LT{} : Cmp}) ->
  {Word.cmp(Nat.add(k, 2n), Sd.Word.cat(k, 2n, a, ha), Sd.Word.cat(k, 2n, b, hb)) == LT{} : Cmp}:
  match k a b:
    case 0n WNil{} WNil{}:
      h
    case 1n+p WCon{x, xr} WCon{y, yr}:
      %Equal.sym(Cmp, Word.cmp(Nat.add(p, 2n), Sd.Word.cat(p, 2n, xr, ha), Sd.Word.cat(p, 2n, yr, hb)), LT{}, cmp.cat.lt(p, xr, yr, ha, hb, h)) :
        {Word.cmp.fin(x, y, _) == LT{} : Cmp}
      {==}

def lt.pow30(+a: Nat, +ha: {N.fits(Nms.n30(), a) == True{} : Bool}) -> {U32.is_lt(Gr.U(a), 1073741824) == True{} : Bool}:
  +w = N.from(Nms.n30(), a)
  +e1 = Equal.trans(Word(Nms.n32()), N.from(Nms.n32(), a), Sd.Word.pad(Nms.n30(), 2n, w), Sd.Word.cat(Nms.n30(), 2n, w, Word.zero(2n)),
    Equal.sym(Word(Nms.n32()), Sd.Word.pad(Nms.n30(), 2n, w), N.from(Nms.n32(), a), N.pad(a, Nms.n30(), 2n, ha)), Wd.pad.cat(Nms.n30(), 2n, w))
  %Equal.sym(Word(Nms.n32()), N.from(Nms.n32(), a), Sd.Word.cat(Nms.n30(), 2n, w, Word.zero(2n)), e1) :
    {U32.is_lt(U32{_}, U32{Sd.Word.cat(Nms.n30(), 2n, Word.zero(Nms.n30()), WCon{True{}, WCon{False{}, WNil{}}})}) == True{} : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c),
    Word.cmp(Nms.n32(), Sd.Word.cat(Nms.n30(), 2n, w, Word.zero(2n)), Sd.Word.cat(Nms.n30(), 2n, Word.zero(Nms.n30()), WCon{True{}, WCon{False{}, WNil{}}})),
    LT{}, cmp.cat.lt(Nms.n30(), w, Word.zero(Nms.n30()), Word.zero(2n), WCon{True{}, WCon{False{}, WNil{}}}, {==}))

def mul.times2(k: Nat, +q: Nat) -> {Nat.mul(q, Q.times2(k, 1n)) == Q.times2(k, q) : Nat}:
  match k:
    case 0n:
      Li.mul.one(q)
    case 1n++p:
      %Q.times2.out(p, 1n) : {Nat.mul(q, _) == Q.times2(1n+p, q) : Nat}
      %Q.times2.out(p, q) : {Nat.mul(q, Nat.double(Q.times2(p, 1n))) == _ : Nat}
      Equal.trans(Nat, Nat.mul(q, Nat.double(Q.times2(p, 1n))), Nat.double(Nat.mul(q, Q.times2(p, 1n))), Nat.double(Q.times2(p, q)),
        Equal.trans(Nat, Nat.mul(q, Nat.double(Q.times2(p, 1n))), Nat.mul(Nat.double(q), Q.times2(p, 1n)), Nat.double(Nat.mul(q, Q.times2(p, 1n))),
          Su.mul.move(q, Q.times2(p, 1n)), Su.mul.even(q, Q.times2(p, 1n))),
        Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(q, Q.times2(p, 1n)), Q.times2(p, q), mul.times2(p, q)))

def u32.mul.page(+q: Nat, +hq: {N.fits(Nms.n16(), q) == True{} : Bool}) -> {U32.mul(U32.from_nat(q), 16384) == Gr.U(Q.times2(14n, q)) : U32}:
  %Equal.sym(U32, U32.from_nat(q), Gr.U(q), N.u32.from(q)) : {U32.mul(_, 16384) == Gr.U(Q.times2(14n, q)) : U32}
  +hf = Nu.small(Nms.n16(), q, {==}, hq)
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Word.mul(Nms.n32(), N.from(Nms.n32(), q), N.from(Nms.n32(), Q.times2(14n, 1n))), N.from(Nms.n32(), Q.times2(14n, q)),
    Equal.trans(Word(Nms.n32()), Word.mul(Nms.n32(), N.from(Nms.n32(), q), N.from(Nms.n32(), Q.times2(14n, 1n))), N.from(Nms.n32(), Nat.mul(q, Q.times2(14n, 1n))), N.from(Nms.n32(), Q.times2(14n, q)),
      Su.mul(Nms.n32(), q, Q.times2(14n, 1n), hf),
      Equal.cong(Nat, Word(Nms.n32()), x => N.from(Nms.n32(), x), Nat.mul(q, Q.times2(14n, 1n)), Q.times2(14n, q), mul.times2(14n, q))))

# Room lemmas
# -----------

def space.move(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +e: Nat, eq: {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>}, h: Space(m, b, e)) -> Space(m2, b, e):
  (+z, h1) = h
  (sz, h2) = h1
  (z, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{Gr.U(z)}, eq, sz), h2))

def room.move(+m: Mm.Buffers, +m2: Mm.Buffers, +top: Nat, e: {W.Size(m2, 0) == W.Size(m, 0) : Maybe<&2, U32>}, e4: {Me.Read(m2, 3, 4) == Me.Read(m, 3, 4) : Maybe<&2, U32>}, hr: Room(m, top)) -> Room(m2, top):
  (h, r4) = hr
  (space.move(m, m2, 0, Frame.end(top), e, h), Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{U32.from_nat(Nat.double(top))}, e4, r4))

# q pages (q < 2^16)
def space.pages(+m: Mm.Buffers, +b: U32, +e: Nat, +q: Nat, sz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  +le: Li.Le(e, Q.times2(13n, q))) -> Space(m, b, e):
  (Q.times2(14n, q), (Equal.trans(Maybe<&2, U32>, W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gr.U(Q.times2(14n, q))}, sz,
      Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), u32.mul.page(q, fq))),
    (Dou.fits.times2(14n, Nms.n16(), q, fq), (%Q.times2.out(13n, q) : Li.Le(Nat.double(e), _); Dou.times2.le(1n, e, Q.times2(13n, q), le)))))

def room.pages(+m: Mm.Buffers, +top: Nat, +q: Nat, sz: {W.Size(m, 0) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  +le: Li.Le(Frame.end(top), Q.times2(13n, q)), r4: F.At(m, 3, 4, U32.from_nat(Nat.double(top)))) -> Room(m, top):
  (space.pages(m, 0, Frame.end(top), q, sz, fq, le), r4)

def room.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +top: Nat, +l: Lo.Lows(vs, m, m2), hr: Room(m, top)) -> Room(m2, top):
  room.move(m, m2, top, Lo.size(vs, m, m2, 0, l), Lo.other(vs, m, m2, 3, 4, l, {==}), hr)

def room.put(+m: Mm.Buffers, +b: U32, +e: {U32.is_eq(3, b) == False{} : Bool}, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +top: Nat, +p: W.Put(m, b, j, l0, h0, m2), hr: Room(m, top)) -> Room(m2, top):
  room.move(m, m2, top, W.puts.size(m, b, j, l0, h0, m2, 0, p),
    W.puts.other(m, b, j, l0, h0, m2, 3, 4, p, (%Equal.sym(Bool, U32.is_eq(3, b), False{}, e) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(4, j))) == True{} : Bool}; {==}),
      (%Equal.sym(Bool, U32.is_eq(3, b), False{}, e) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(4, U32.add(j, 1)))) == True{} : Bool}; {==})), hr)

# both halves of a slot k < Frame.end(top) are before the end z
def slot.le(+k: Nat, +e: Nat, +z: Nat, +hlt: Li.Le(1n+k, e), +le: Li.Le(Nat.double(e), z)) -> Li.Le(2n+Nat.double(k), z):
  %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)) : Li.Le(2n+_, z)
  Li.le([k, e, z], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, Li.E.v{2n}}],
    Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.v{2n}, (hlt, (hlt, ((%Q.twice(e) : Li.Le(_, z); le), Unit{}))), {==})

def room.space(+m: Mm.Buffers, +top: Nat, hr: Room(m, top)) -> Space(m, 0, Frame.end(top)):
  (h, _) = hr
  h

# any slot k < Frame.end(top) fits in 31 bits (in fact 29 bits)
def room.fits(+m: Mm.Buffers, +top: Nat, +k: Nat, hr: Room(m, top), hlt: Li.Le(1n+k, Frame.end(top))) -> {N.fits(Nms.n31(), k) == True{} : Bool}:
  (h0, _) = hr
  (+z, h1) = h0
  (_, h2) = h1
  (+fz, le) = h2
  +l = slot.le(k, Frame.end(top), z, hlt, le)
  N.fits.le(Nms.n31(), k, z, Li.le([k, z], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, ((%Q.twice(k) : Li.Le(2n+_, z); l), Unit{}), {==}),
    N.fits.more(Nms.n30(), 1n, z, fz))

def space.in(+m: Mm.Buffers, +b: U32, +e: Nat, +k: Nat, hr: Space(m, b, e), hlt: Li.Le(1n+k, e)) ->
  K.P2(W.In(m, b, St.At(k)), W.In(m, b, U32.add(St.At(k), 1))):
  (+z, h1) = hr
  (+sz, h2) = h1
  (+fz, le) = h2
  +f32z = Nu.small(Nms.n30(), z, {==}, fz)
  +le1 = slot.le(k, e, z, hlt, le)
  +le0 = Li.le([Nat.double(k), z], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (le1, Unit{}), {==})
  +f30_0 = N.fits.le(Nms.n30(), Nat.double(k), z, Li.le([Nat.double(k), z], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (le0, Unit{}), {==}), fz)
  +f30_1 = N.fits.le(Nms.n30(), 1n+Nat.double(k), z, Li.le([Nat.double(k), z], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (le1, Unit{}), {==}), fz)
  +in0 = {(Gr.U(z), (sz,
    (%Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, Gr.U(z))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.double(k)), 1073741824), True{}, lt.pow30(Nat.double(k), f30_0)) : {Bool.and(_, U32.is_lt(Gr.U(Nat.double(k)), Gr.U(z))) == True{} : Bool};
     Nu.lt.yes(Nat.double(k), z, Nu.small(Nms.n30(), Nat.double(k), {==}, f30_0), f32z, le0)))) : W.In(m, b, St.At(k))}
  +in1 = {(Gr.U(z), (sz,
    (%Equal.sym(U32, U32.add(St.At(k), 1), Gr.U(1n+Nat.double(k)), St.at.next.u(k)) : {Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, Gr.U(z))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(1n+Nat.double(k)), 1073741824), True{}, lt.pow30(1n+Nat.double(k), f30_1)) : {Bool.and(_, U32.is_lt(Gr.U(1n+Nat.double(k)), Gr.U(z))) == True{} : Bool};
     Nu.lt.yes(1n+Nat.double(k), z, Nu.small(Nms.n30(), 1n+Nat.double(k), {==}, f30_1), f32z, le1)))) : W.In(m, b, U32.add(St.At(k), 1))}
  (in0, in1)

def room.in.slot(+m: Mm.Buffers, +top: Nat, +k: Nat, hr: Room(m, top), hlt: Li.Le(1n+k, Frame.end(top))) ->
  K.P2(W.In(m, 0, St.At(k)), W.In(m, 0, U32.add(St.At(k), 1))):
  space.in(m, 0, Frame.end(top), k, room.space(m, top, hr), hlt)

def room.can.of(+m: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32, h: K.P2(W.In(m, 0, St.At(k)), W.In(m, 0, U32.add(St.At(k), 1)))) -> W.Can.two(m, 0, St.At(k), lo, hi):
  (in0, in1) = h
  W.puts.can(m, 0, St.At(k), lo, hi, in0, in1)

# LAW: writing a 64-bit word to any slot k < Frame.end(top) in buffer 0 succeeds
def room.can(+m: Mm.Buffers, +top: Nat, +k: Nat, +lo: U32, +hi: U32, hr: Room(m, top), hlt: Li.Le(1n+k, Frame.end(top))) -> W.Can.two(m, 0, St.At(k), lo, hi):
  room.can.of(m, k, lo, hi, room.in.slot(m, top, k, hr, hlt))

# Frame bounds
# ------------

def mul.le.l(a: Nat, b: Nat, +c: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b h:
    case 0n _ _:
      Li.le([Nat.mul(b, c)], [], Li.E.k{0n}, Li.E.v{0n}, Unit{}, {==})
    case 1n++p 0n h0:
      K.ff(Li.Le(Nat.add(c, Nat.mul(p, c)), 0n), h0)
    case 1n++p 1n++q h0:
      Li.le([c, Nat.mul(p, c), Nat.mul(q, c)], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (mul.le.l(p, q, c, h0), Unit{}), {==})

def fp.ge64(+sp: Nat, +top: Nat, bank: Bool) -> Li.Le(Nms.n64(), Fp(sp, top, bank)):
  match bank:
    case False{}:
      Li.le([Nat.mul(sp, Nat.double(top))], [], Li.E.k{Nms.n64()}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Unit{}, {==})
    case True{}:
      Li.le([Nat.mul(sp, Nat.double(top)), top], [], Li.E.k{Nms.n64()}, Li.E.a{Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Li.E.v{1n}}, Unit{}, {==})

def fp.ge.base(+sp: Nat, +top: Nat, bank: Bool) -> Li.Le(Base(sp, top), Fp(sp, top, bank)):
  match bank:
    case False{}:
      K.le.refl(Base(sp, top))
    case True{}:
      Li.le([Base(sp, top), top], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})

# Fp(sp, top, bank) + top <= Base(1 + sp, top)
def fp.end(+sp: Nat, +top: Nat, bank: Bool) -> Li.Le(Nat.add(Fp(sp, top, bank), top), Base(1n+sp, top)):
  match bank:
    case False{}:
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : Li.Le(Nat.add(Base(sp, top), top), Nat.add(Nms.n64(), Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      Li.le([top, Nat.mul(sp, Nat.double(top))], [],
        Li.E.a{Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{1n}}, Li.E.v{0n}},
        Li.E.a{Li.E.k{Nms.n64()}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==})
    case True{}:
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : Li.Le(Nat.add(Nat.add(Base(sp, top), top), top), Nat.add(Nms.n64(), Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      Li.le([top, Nat.mul(sp, Nat.double(top))], [],
        Li.E.a{Li.E.a{Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.v{0n}},
        Li.E.a{Li.E.k{Nms.n64()}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==})

# for any depth sp < 16 and local offset i < top, Fp(sp, top, bank) + i < Frame.end(top)
def local.lt.end(+sp: Nat, +top: Nat, +bank: Bool, +i: Nat, hsp: Li.Le(1n+sp, Nms.n16()), hi: Li.Le(1n+i, top)) ->
  Li.Le(1n+Nat.add(Fp(sp, top, bank), i), Frame.end(top)):
  +h1 = mul.le.l(1n+sp, Nms.n16(), Nat.double(top), hsp)
  +h2 = fp.end(sp, top, bank)
  Li.le([Fp(sp, top, bank), i, top, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
    [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hi, (h2, (h1, Unit{}))), {==})

# Fp(sp, top, bank) is never 0 (as a U32), needed by Awake.wake
def fp.ne0(+m: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, hr: Room(m, top), hsp: Li.Le(1n+sp, Nms.n16()), htop: Li.Le(1n, top)) ->
  {U32.is_ne(U32.from_nat(Fp(sp, top, bank)), 0) == True{} : Bool}:
  +f = Fp(sp, top, bank)
  +hlt = local.lt.end(sp, top, bank, 0n, hsp, htop)
  +hlt2 = {(%K.add.zero(f) : Li.Le(1n+_, Frame.end(top)); hlt) : Li.Le(1n+f, Frame.end(top))}
  +ff = Nu.small(Nms.n31(), f, {==}, room.fits(m, top, f, hr, hlt2))
  +he = Nu.eq(f, 0n, ff, {==})
  +hge = fp.ge64(sp, top, bank)
  +hne = K.lt.ne(0n, f, K.le.lt(0n, f, Li.le([f], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (hge, Unit{}), {==})))
  +hne2 = Equal.trans(Bool, Nat.is_eq(f, 0n), Nat.is_eq(0n, f), False{}, Q.neq.sym(f, 0n), hne)
  %Equal.sym(U32, U32.from_nat(f), Gr.U(f), N.u32.from(f)) : {Bool.not(U32.is_eq(_, 0)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(f), 0), False{}, Equal.trans(Bool, U32.is_eq(Gr.U(f), 0), Nat.is_eq(f, 0n), False{}, he, hne2)) : {Bool.not(_) == True{} : Bool}
  {==}

def space.fits(+m: Mm.Buffers, +b: U32, +e: Nat, hr: Space(m, b, e)) -> {N.fits(Nms.n31(), e) == True{} : Bool}:
  (+z, h1) = hr
  (_, h2) = h1
  (+fz, le) = h2
  N.fits.le(Nms.n31(), e, z, Li.le([e, z], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, ((%Q.twice(e) : Li.Le(_, z); le), Unit{}), {==}), N.fits.more(Nms.n30(), 1n, z, fz))

def room.fits.end(+m: Mm.Buffers, +top: Nat, hr: Room(m, top)) -> {N.fits(Nms.n31(), Frame.end(top)) == True{} : Bool}:
  space.fits(m, 0, Frame.end(top), room.space(m, top, hr))

# Calls preservation under Lows and writes above Base(sp, top)
# ------------------------------------------------------------

# LAW: Lows preserves Calls (all saved frames live at slots >= 32)
def calls.low(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +l: Lo.Lows(vs, m, m2), +hr: Room(m, top), +hsp: Li.Le(List.length(&2, Saved, cs), Nms.n16()),
  h: Calls(cs, n, top, m)) -> Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +hd16 = hsp
      +h6 = Li.le([d], [], Li.E.k{6n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}, Unit{}, {==})
      +h32end = Li.le([d, Nat.mul(Nms.n16(), Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{1n}}, (hd16, Unit{}), {==})
      +hd = room.fits(m, top, Nat.add(Nms.n32(), d), hr, h32end)
      +h6f = Li.le([Fp(d, top, bank)], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (fp.ge64(d, top, bank), Unit{}), {==})
      +hend = Li.le([Nv.Wds.length(ws), top, Fp(d, top, bank), Nat.mul(1n+d, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
        [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hle, (fp.end(d, top, bank), (mul.le.l(1n+d, Nms.n16(), Nat.double(top), hd16), Unit{}))), {==})
      +hf = N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(ws), Fp(d, top, bank)), Frame.end(top), hend, room.fits.end(m, top, hr))
      ((hle,
        (St.holds.low(vs, m, m2, 0, St.At(Nat.add(Nms.n32(), d)), pc, U32.from_nat(Fp(d, top, bank)), l, St.at.far.lo(Nat.add(Nms.n32(), d), hd, h6), St.at.far.hi(Nat.add(Nms.n32(), d), hd, h6), hh),
         St.words.low.ctl(ws, vs, n, m, m2, Fp(d, top, bank), l, h6f, hf, hw))),
       calls.low(rest, n, top, vs, m, m2, l, hr, Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hd16, Unit{}), {==}), more))
    case Con{Floor{}, +rest} Tuple{_, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +hd16 = hsp
      (Unit{}, calls.low(rest, n, top, vs, m, m2, l, hr, Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hd16, Unit{}), {==}), more))

# LAW: writing to buffer 0 at slot k >= Base(len(cs), top) leaves Calls unchanged
def calls.put.above(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool},
  +hsp: Li.Le(List.length(&2, Saved, cs), Nms.n16()), +hle: Li.Le(Base(List.length(&2, Saved, cs), top), k),
  h: Calls(cs, n, top, m)) -> Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +h32lt = Li.le([d, Nat.mul(1n+d, Nat.double(top)), k],
        [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}, Li.Two{Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{1n}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}}, Li.E.v{2n}, (hsp, (hle, Unit{})), {==})
      +hd = N.fits.le(Nms.n31(), Nat.add(Nms.n32(), d), k, Li.le([Nat.add(Nms.n32(), d), k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (h32lt, Unit{}), {==}), hk)
      +hne = K.lt.ne(Nat.add(Nms.n32(), d), k, K.le.lt(Nat.add(Nms.n32(), d), k, h32lt))
      +hwk = Li.le([Nv.Wds.length(ws), top, Fp(d, top, bank), Base(1n+d, top), k],
        [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}, (hwle, (fp.end(d, top, bank), (hle, Unit{}))), {==})
      +hle_rest = Li.le([Nat.mul(d, Nat.double(top)), Nat.double(top), k],
        [Li.Two{Li.E.a{Li.E.k{Nms.n64()}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      ((hwle,
        (St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(Nat.add(Nms.n32(), d)), pc, U32.from_nat(Fp(d, top, bank)), p,
          St.apart.at.ll(0, k, Nat.add(Nms.n32(), d), hk, hd, hne), St.apart.at.hl(0, k, Nat.add(Nms.n32(), d), hk, hd),
          St.apart.at.lh(0, k, Nat.add(Nms.n32(), d), hk, hd), St.apart.at.hh(0, k, Nat.add(Nms.n32(), d), hk, hd, hne), hh),
         St.words.put.above(ws, m, 0, k, l0, h0, m2, n, Fp(d, top, bank), p, hk, hwk, hw))),
       calls.put.above(rest, n, top, m, k, l0, h0, m2, p, hk,
         Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==}), hle_rest, more))
    case Con{Floor{}, +rest} Tuple{_, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +hle_rest = Li.le([Nat.mul(d, Nat.double(top)), Nat.double(top), k],
        [Li.Two{Li.E.a{Li.E.k{Nms.n64()}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      (Unit{}, calls.put.above(rest, n, top, m, k, l0, h0, m2, p, hk,
         Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==}), hle_rest, more))

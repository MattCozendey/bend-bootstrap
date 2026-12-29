import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/low.bend as Lo
import ./rel.bend as Re
import ./state.bend as St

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
  Nat.add(64n, Nat.mul(sp, Nat.double(top)))

def Fp(+sp: Nat, +top: Nat, bank: Bool) -> Nat:
  Bool.pick(Nat, bank, Nat.add(Base(sp, top), top), Base(sp, top))

def Alt(+sp: Nat, +top: Nat, bank: Bool) -> Nat:
  Bool.pick(Nat, bank, Base(sp, top), Nat.add(Base(sp, top), top))

def Frame.end(top: Nat) -> Nat:
  Nat.add(64n, Nat.mul(16n, Nat.double(top)))

# Buffer 0 has q pages (q < 2^16), enough for all 16 call frames of 2 * top slots
def Room(+m: Mm.Buffers, +top: Nat) -> Data:
  Sigma<&2, &2, Nat, q => K.P2({W.Size(m, 0) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
    K.P2({N.fits(16n, q) == True{} : Bool}, Li.Le(Frame.end(top), Q.times2(13n, q))))>

# One pending call frame on the stack
type Saved is Data:
  Saved{pc: U32, bank: Bool, vs: List<&2, Nt.Wd>}

def Call.at(+n: Re.Nums, +top: Nat, +d: Nat, c: Saved, +m: Mm.Buffers) -> Data:
  match c:
    case Saved{pc, bank, vs}:
      K.P2(Li.Le(List.length(&2, Nt.Wd, vs), top),
        K.P2(W.Holds(m, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fp(d, top, bank))),
          St.Words(vs, n, m, 0, Fp(d, top, bank))))

def Calls(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, rest}:
      K.P2(Call.at(n, top, List.length(&2, Saved, rest), c, m), Calls(rest, n, top, m))

# Power-of-two fits and U32 page arithmetic
# -----------------------------------------

def fits.times2(k: Nat, +w: Nat, +n: Nat, h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      %Q.times2.out(p, n) : {N.fits(1n+Nat.add(p, w), _) == True{} : Bool}
      Q.fits.double(Q.times2(p, n), Nat.add(p, w), fits.times2(p, w, n, h))

def cmp.cat.lt(k: Nat, a: Word(k), b: Word(k), +ha: Word(2n), +hb: Word(2n), h: {Word.cmp(2n, ha, hb) == LT{} : Cmp}) ->
  {Word.cmp(Nat.add(k, 2n), Sd.Word.cat(k, 2n, a, ha), Sd.Word.cat(k, 2n, b, hb)) == LT{} : Cmp}:
  match k a b:
    case 0n WNil{} WNil{}:
      h
    case 1n+p WCon{x, xr} WCon{y, yr}:
      %Equal.sym(Cmp, Word.cmp(Nat.add(p, 2n), Sd.Word.cat(p, 2n, xr, ha), Sd.Word.cat(p, 2n, yr, hb)), LT{}, cmp.cat.lt(p, xr, yr, ha, hb, h)) :
        {Word.cmp.fin(x, y, _) == LT{} : Cmp}
      {==}

def lt.pow30(+a: Nat, +ha: {N.fits(30n, a) == True{} : Bool}) -> {U32.is_lt(Gr.U(a), 1073741824) == True{} : Bool}:
  +w = N.from(30n, a)
  +e1 = Equal.trans(Word(32n), N.from(32n, a), Sd.Word.pad(30n, 2n, w), Sd.Word.cat(30n, 2n, w, Word.zero(2n)),
    Equal.sym(Word(32n), Sd.Word.pad(30n, 2n, w), N.from(32n, a), N.pad(a, 30n, 2n, ha)), Wd.pad.cat(30n, 2n, w))
  %Equal.sym(Word(32n), N.from(32n, a), Sd.Word.cat(30n, 2n, w, Word.zero(2n)), e1) :
    {U32.is_lt(U32{_}, U32{Sd.Word.cat(30n, 2n, Word.zero(30n), WCon{True{}, WCon{False{}, WNil{}}})}) == True{} : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c),
    Word.cmp(32n, Sd.Word.cat(30n, 2n, w, Word.zero(2n)), Sd.Word.cat(30n, 2n, Word.zero(30n), WCon{True{}, WCon{False{}, WNil{}}})),
    LT{}, cmp.cat.lt(30n, w, Word.zero(30n), Word.zero(2n), WCon{True{}, WCon{False{}, WNil{}}}, {==}))

def mul.one(q: Nat) -> {Nat.mul(q, 1n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(p, 1n), p, mul.one(p))

def mul.times2(k: Nat, +q: Nat) -> {Nat.mul(q, Q.times2(k, 1n)) == Q.times2(k, q) : Nat}:
  match k:
    case 0n:
      mul.one(q)
    case 1n++p:
      %Q.times2.out(p, 1n) : {Nat.mul(q, _) == Q.times2(1n+p, q) : Nat}
      %Q.times2.out(p, q) : {Nat.mul(q, Nat.double(Q.times2(p, 1n))) == _ : Nat}
      Equal.trans(Nat, Nat.mul(q, Nat.double(Q.times2(p, 1n))), Nat.double(Nat.mul(q, Q.times2(p, 1n))), Nat.double(Q.times2(p, q)),
        Equal.trans(Nat, Nat.mul(q, Nat.double(Q.times2(p, 1n))), Nat.mul(Nat.double(q), Q.times2(p, 1n)), Nat.double(Nat.mul(q, Q.times2(p, 1n))),
          Su.mul.move(q, Q.times2(p, 1n)), Su.mul.even(q, Q.times2(p, 1n))),
        Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(q, Q.times2(p, 1n)), Q.times2(p, q), mul.times2(p, q)))

def u32.mul.page(+q: Nat, +hq: {N.fits(16n, q) == True{} : Bool}) -> {U32.mul(U32.from_nat(q), 16384) == Gr.U(Q.times2(14n, q)) : U32}:
  %Equal.sym(U32, U32.from_nat(q), Gr.U(q), N.u32.from(q)) : {U32.mul(_, 16384) == Gr.U(Q.times2(14n, q)) : U32}
  +hf = Nu.small(16n, q, {==}, hq)
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, N.from(32n, q), N.from(32n, Q.times2(14n, 1n))), N.from(32n, Q.times2(14n, q)),
    Equal.trans(Word(32n), Word.mul(32n, N.from(32n, q), N.from(32n, Q.times2(14n, 1n))), N.from(32n, Nat.mul(q, Q.times2(14n, 1n))), N.from(32n, Q.times2(14n, q)),
      Su.mul(32n, q, Q.times2(14n, 1n), hf),
      Equal.cong(Nat, Word(32n), x => N.from(32n, x), Nat.mul(q, Q.times2(14n, 1n)), Q.times2(14n, q), mul.times2(14n, q))))

# Room lemmas
# -----------

def room.move(+m: Mm.Buffers, +m2: Mm.Buffers, +top: Nat, e: {W.Size(m2, 0) == W.Size(m, 0) : Maybe<&2, U32>}, hr: Room(m, top)) -> Room(m2, top):
  (+q, h1) = hr
  (sz, h2) = h1
  (fq, le) = h2
  (q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m, 0), Some{U32.mul(U32.from_nat(q), 16384)}, e, sz), (fq, le)))

def room.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +top: Nat, l: Lo.Lows(vs, m, m2), hr: Room(m, top)) -> Room(m2, top):
  room.move(m, m2, top, Lo.size(vs, m, m2, 0, l), hr)

def room.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +top: Nat, p: W.Put(m, b, j, l0, h0, m2), hr: Room(m, top)) -> Room(m2, top):
  room.move(m, m2, top, W.puts.size(m, b, j, l0, h0, m2, 0, p), hr)

# any slot k < Frame.end(top) fits in 31 bits (in fact 29 bits)
def room.fits(+m: Mm.Buffers, +top: Nat, +k: Nat, hr: Room(m, top), hlt: Li.Le(1n+k, Frame.end(top))) -> {N.fits(31n, k) == True{} : Bool}:
  (+q, h1) = hr
  (_, h2) = h1
  (+fq, le) = h2
  +ltq = K.le.trans(1n+k, Frame.end(top), Q.times2(13n, q), hlt, le)
  +f29 = fits.times2(13n, 16n, q, fq)
  +f31 = {N.fits.more(29n, 2n, Q.times2(13n, q), f29) : {N.fits(31n, Q.times2(13n, q)) == True{} : Bool}}
  N.fits.le(31n, k, Q.times2(13n, q), Li.le([k, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (ltq, Unit{}), {==}), f31)

def dbl.add(x: Nat) -> {Nat.double(x) == Nat.add(x, x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, y => 2n+y, Nat.double(p), Nat.add(p, p), dbl.add(p))

def room.in.slot(+m: Mm.Buffers, +top: Nat, +k: Nat, hr: Room(m, top), hlt: Li.Le(1n+k, Frame.end(top))) ->
  K.P2(W.In(m, 0, St.At(k)), W.In(m, 0, U32.add(St.At(k), 1))):
  (+q, h1) = hr
  (+sz, h2) = h1
  (+fq, le) = h2
  +ltq = K.le.trans(1n+k, Frame.end(top), Q.times2(13n, q), hlt, le)
  +f30q = fits.times2(14n, 16n, q, fq)
  +f32q = Nu.small(30n, Q.times2(14n, q), {==}, f30q)
  +le0 : Li.Le(1n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : Li.Le(1n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), dbl.add(k)) : Li.Le(1n+_, Nat.double(Q.times2(13n, q)));
     %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Nat.add(Q.times2(13n, q), Q.times2(13n, q)), dbl.add(Q.times2(13n, q))) : Li.Le(1n+Nat.add(k, k), _);
     Li.le([k, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
       Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ltq, (ltq, Unit{})), {==}))
  +le1 : Li.Le(2n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : Li.Le(2n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), dbl.add(k)) : Li.Le(2n+_, Nat.double(Q.times2(13n, q)));
     %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Nat.add(Q.times2(13n, q), Q.times2(13n, q)), dbl.add(Q.times2(13n, q))) : Li.Le(2n+Nat.add(k, k), _);
     Li.le([k, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
       Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ltq, (ltq, Unit{})), {==}))
  +f30_0 = N.fits.le(30n, Nat.double(k), Q.times2(14n, q), Li.le([Nat.double(k), Q.times2(14n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (le0, Unit{}), {==}), f30q)
  +f30_1 = N.fits.le(30n, 1n+Nat.double(k), Q.times2(14n, q), Li.le([1n+Nat.double(k), Q.times2(14n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (le1, Unit{}), {==}), f30q)
  +emq = u32.mul.page(q, fq)
  +sz2 = {Equal.trans(Maybe<&2, U32>, W.Size(m, 0), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gr.U(Q.times2(14n, q))}, sz, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), emq)) : {W.Size(m, 0) == Some{Gr.U(Q.times2(14n, q))} : Maybe<&2, U32>}}
  +in0 = {(Gr.U(Q.times2(14n, q)), (sz2,
    (%Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.double(k)), 1073741824), True{}, lt.pow30(Nat.double(k), f30_0)) : {Bool.and(_, U32.is_lt(Gr.U(Nat.double(k)), Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     Nu.lt.yes(Nat.double(k), Q.times2(14n, q), Nu.small(30n, Nat.double(k), {==}, f30_0), f32q, le0)))) : W.In(m, 0, St.At(k))}
  +in1 = {(Gr.U(Q.times2(14n, q)), (sz2,
    (%Equal.sym(U32, U32.add(St.At(k), 1), Gr.U(1n+Nat.double(k)), St.at.next.u(k)) : {Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(1n+Nat.double(k)), 1073741824), True{}, lt.pow30(1n+Nat.double(k), f30_1)) : {Bool.and(_, U32.is_lt(Gr.U(1n+Nat.double(k)), Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     Nu.lt.yes(1n+Nat.double(k), Q.times2(14n, q), Nu.small(30n, 1n+Nat.double(k), {==}, f30_1), f32q, le1)))) : W.In(m, 0, U32.add(St.At(k), 1))}
  (in0, in1)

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

def fp.ge64(+sp: Nat, +top: Nat, bank: Bool) -> Li.Le(64n, Fp(sp, top, bank)):
  match bank:
    case False{}:
      Li.le([Nat.mul(sp, Nat.double(top))], [], Li.E.k{64n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Unit{}, {==})
    case True{}:
      Li.le([Nat.mul(sp, Nat.double(top)), top], [], Li.E.k{64n}, Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.v{1n}}, Unit{}, {==})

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
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), dbl.add(top)) : Li.Le(Nat.add(Base(sp, top), top), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      Li.le([top, Nat.mul(sp, Nat.double(top))], [],
        Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, Li.E.v{0n}},
        Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==})
    case True{}:
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), dbl.add(top)) : Li.Le(Nat.add(Nat.add(Base(sp, top), top), top), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      Li.le([top, Nat.mul(sp, Nat.double(top))], [],
        Li.E.a{Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.v{0n}},
        Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==})

# for any depth sp < 16 and local offset i < top, Fp(sp, top, bank) + i < Frame.end(top)
def local.lt.end(+sp: Nat, +top: Nat, +bank: Bool, +i: Nat, hsp: Li.Le(1n+sp, 16n), hi: Li.Le(1n+i, top)) ->
  Li.Le(1n+Nat.add(Fp(sp, top, bank), i), Frame.end(top)):
  +h1 = mul.le.l(1n+sp, 16n, Nat.double(top), hsp)
  +h2 = fp.end(sp, top, bank)
  Li.le([Fp(sp, top, bank), i, top, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hi, (h2, (h1, Unit{}))), {==})

# Fp(sp, top, bank) is never 0 (as a U32), needed by Awake.wake
def fp.ne0(+m: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, hr: Room(m, top), hsp: Li.Le(1n+sp, 16n), htop: Li.Le(1n, top)) ->
  {U32.is_ne(U32.from_nat(Fp(sp, top, bank)), 0) == True{} : Bool}:
  +f = Fp(sp, top, bank)
  +hlt = local.lt.end(sp, top, bank, 0n, hsp, htop)
  +hlt2 = {(%K.add.zero(f) : Li.Le(1n+_, Frame.end(top)); hlt) : Li.Le(1n+f, Frame.end(top))}
  +ff = Nu.small(31n, f, {==}, room.fits(m, top, f, hr, hlt2))
  +he = Nu.eq(f, 0n, ff, {==})
  +hge = fp.ge64(sp, top, bank)
  +hne = K.lt.ne(0n, f, K.le.lt(0n, f, Li.le([f], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (hge, Unit{}), {==})))
  +hne2 = Equal.trans(Bool, Nat.is_eq(f, 0n), Nat.is_eq(0n, f), False{}, Q.neq.sym(f, 0n), hne)
  %Equal.sym(U32, U32.from_nat(f), Gr.U(f), N.u32.from(f)) : {Bool.not(U32.is_eq(_, 0)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(f), 0), False{}, Equal.trans(Bool, U32.is_eq(Gr.U(f), 0), Nat.is_eq(f, 0n), False{}, he, hne2)) : {Bool.not(_) == True{} : Bool}
  {==}

def room.fits.end(+m: Mm.Buffers, +top: Nat, hr: Room(m, top)) -> {N.fits(31n, Frame.end(top)) == True{} : Bool}:
  (+q, h1) = hr
  (_, h2) = h1
  (+fq, le) = h2
  N.fits.le(31n, Frame.end(top), Q.times2(13n, q), le, N.fits.more(29n, 2n, Q.times2(13n, q), fits.times2(13n, 16n, q, fq)))

# Calls preservation under Lows and writes above Base(sp, top)
# ------------------------------------------------------------

# LAW: Lows preserves Calls (all saved frames live at slots >= 32)
def calls.low(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +l: Lo.Lows(vs, m, m2), +hr: Room(m, top), +hsp: Li.Le(List.length(&2, Saved, cs), 16n),
  h: Calls(cs, n, top, m)) -> Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +hd16 = hsp
      +h6 = Li.le([d], [], Li.E.k{6n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}, Unit{}, {==})
      +h32end = Li.le([d, Nat.mul(16n, Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (hd16, Unit{}), {==})
      +hd = room.fits(m, top, Nat.add(32n, d), hr, h32end)
      +h6f = Li.le([Fp(d, top, bank)], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (fp.ge64(d, top, bank), Unit{}), {==})
      +hend = Li.le([List.length(&2, Nt.Wd, ws), top, Fp(d, top, bank), Nat.mul(1n+d, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
        [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hle, (fp.end(d, top, bank), (mul.le.l(1n+d, 16n, Nat.double(top), hd16), Unit{}))), {==})
      +hf = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, ws), Fp(d, top, bank)), Frame.end(top), hend, room.fits.end(m, top, hr))
      ((hle,
        (St.holds.low(vs, m, m2, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fp(d, top, bank)), l, St.at.far.lo(Nat.add(32n, d), hd, h6), St.at.far.hi(Nat.add(32n, d), hd, h6), hh),
         St.words.low.ctl(ws, vs, n, m, m2, Fp(d, top, bank), l, h6f, hf, hw))),
       calls.low(rest, n, top, vs, m, m2, l, hr, Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hd16, Unit{}), {==}), more))

# LAW: writing to buffer 0 at slot k >= Base(len(cs), top) leaves Calls unchanged
def calls.put.above(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool},
  +hsp: Li.Le(List.length(&2, Saved, cs), 16n), +hle: Li.Le(Base(List.length(&2, Saved, cs), top), k),
  h: Calls(cs, n, top, m)) -> Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +h32lt = Li.le([d, Nat.mul(1n+d, Nat.double(top)), k],
        [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}, Li.Two{Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}}, Li.E.v{2n}, (hsp, (hle, Unit{})), {==})
      +hd = N.fits.le(31n, Nat.add(32n, d), k, Li.le([Nat.add(32n, d), k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (h32lt, Unit{}), {==}), hk)
      +hne = K.lt.ne(Nat.add(32n, d), k, K.le.lt(Nat.add(32n, d), k, h32lt))
      +hwk = Li.le([List.length(&2, Nt.Wd, ws), top, Fp(d, top, bank), Base(1n+d, top), k],
        [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}, (hwle, (fp.end(d, top, bank), (hle, Unit{}))), {==})
      +hle_rest = Li.le([Nat.mul(d, Nat.double(top)), Nat.double(top), k],
        [Li.Two{Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      ((hwle,
        (St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fp(d, top, bank)), p,
          St.apart.at.ll(0, k, Nat.add(32n, d), hk, hd, hne), St.apart.at.hl(0, k, Nat.add(32n, d), hk, hd),
          St.apart.at.lh(0, k, Nat.add(32n, d), hk, hd), St.apart.at.hh(0, k, Nat.add(32n, d), hk, hd, hne), hh),
         St.words.put.above(ws, m, 0, k, l0, h0, m2, n, Fp(d, top, bank), p, hk, hwk, hw))),
       calls.put.above(rest, n, top, m, k, l0, h0, m2, p, hk,
         Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==}), hle_rest, more))

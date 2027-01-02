import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as L
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/low.bend as Lo
import ./rel.bend as Re
import ./state.bend as St
import ../../../../Shared/proofs/double.bend as Dou
import ../../Machine/proofs/host/model.bend as Mo
import ../../Machine/proofs/host/awake.bend as Aw
import ./terms.bend as Te
import ../../Machine/proofs/step.bend as St2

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

def from_nat.of7(top: Nat, bank: Bool) -> U32:
  U32.from_nat(Fp(0n, top, bank))


def from_nat.of6(d: Nat, top: Nat, bank: Bool) -> U32:
  U32.from_nat(Fp(d, top, bank))

def of6.of2(d: Nat, top: Nat, bank2: Bool) -> U32:
  from_nat.of6(d, top, bank2)


def Alt(+sp: Nat, +top: Nat, bank: Bool) -> Nat:
  Bool.pick(Nat, bank, Base(sp, top), Nat.add(Base(sp, top), top))

def from_nat.of8(top: Nat, bank: Bool) -> U32:
  U32.from_nat(Alt(0n, top, Bool.not(bank)))


def from_nat.of5(top: Nat, lt1: Bool) -> U32:
  U32.from_nat(Alt(0n, top, lt1))


def from_nat.of4(d: Nat, top: Nat, bank: Bool) -> U32:
  U32.from_nat(Alt(d, top, bank))

def of4.of2(d: Nat, top: Nat, bank2: Bool) -> U32:
  from_nat.of4(d, top, bank2)


def Frame.end(top: Nat) -> Nat:
  Nat.add(64n, Nat.mul(16n, Nat.double(top)))

# Buffer 0 has q pages (q < 2^16), enough for all 16 call frames of 2 * top slots
def Room(+m: Mm.Buffers, +top: Nat) -> Data:
  Sigma<&2, &2, Nat, q => K.P2({W.Size(m, 0) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
    K.P2(K.Yes(N.fits(16n, q)), L.Le(Frame.end(top), Q.times2(13n, q))))>

# One pending call frame on the stack
type Saved is Data:
  Saved{pc: U32, bank: Bool, vs: List<&2, Nt.Wd>}

def Base.of2(cs: List<&2, Saved>, top: Nat) -> Nat:
  Base(1n+List.length(&2, Saved, cs), top)


def le.of3(-cs: List<&2, Saved>) -> Data:
  L.Le(2n+List.length(&2, Saved, cs), 16n)


def le.of2(-cs: List<&2, Saved>) -> Data:
  L.Le(1n+List.length(&2, Saved, cs), 16n)


def length.of2(rest: List<&2, Saved>) -> Nat:
  List.length(&2, Saved, rest)

def le.of22(-rest_cs: List<&2, Saved>) -> Data:
  L.Le(2n+length.of2(rest_cs), 16n)

def from_nat.of10(rest_cs: List<&2, Saved>) -> U32:
  U32.from_nat(1n+length.of2(rest_cs))

def from_nat.of23(rest_cs: List<&2, Saved>, top: Nat, bank: Bool) -> U32:
  U32.from_nat(Fp(1n+length.of2(rest_cs), top, bank))

def from_nat.of22(rest_cs: List<&2, Saved>, top: Nat, bank: Bool) -> U32:
  U32.from_nat(Alt(1n+length.of2(rest_cs), top, bank))


def Alt.of2(cs: List<&2, Saved>, top: Nat, bank: Bool) -> Nat:
  Alt(List.length(&2, Saved, cs), top, bank)


def from_nat.of3(cs: List<&2, Saved>) -> U32:
  U32.from_nat(List.length(&2, Saved, cs))


def from_nat.of2(cs: List<&2, Saved>, top: Nat, bank: Bool) -> U32:
  U32.from_nat(Alt(List.length(&2, Saved, cs), top, bank))

def of2.of2(cs: List<&2, Saved>, top: Nat, bank: Bool) -> U32:
  from_nat.of2(cs, top, bank)


def fp.of2(cs: List<&2, Saved>, top: Nat, bank: Bool) -> Nat:
  Fp(List.length(&2, Saved, cs), top, bank)

def add.of2(vs: List<&2, Nt.Wd>, cs: List<&2, Saved>, top: Nat, bank: Bool) -> Nat:
  Nat.add(List.length(&2, Nt.Wd, vs), fp.of2(cs, top, bank))

def of9.of2(cs: List<&2, Saved>, top: Nat, bank: Bool) -> U32:
  U32.from_nat(fp.of2(cs, top, bank))

def Turns.of2(two: U32, pc: U32, +cs: List<&2, Saved>, +top: Nat, +bank: Bool, acc: U32, m1: Mm.Buffers, pc2: U32, acc2: U32, m2: Mm.Buffers) -> Type:
  St2.Turns(two, pc, of9.of2(cs, top, bank), of2.of2(cs, top, bank), from_nat.of3(cs), acc, m1, False{}, pc2, of9.of2(cs, top, bank), of2.of2(cs, top, bank), from_nat.of3(cs), acc2, m2)


def at.Fp(-c: Mo.Cfg, m: Mm.Buffers, pc: U32, +cs: List<&2, Saved>, +top: Nat, +bank: Bool, two: U32, acc: U32, -mgs: List<&2, Maybe<&2, Nat>>, -mxs: Mo.Bytes(), -mqs: Mo.Bytes()) -> Data:
  Aw.At(c, m, pc, U32.from_nat(Fp(List.length(&2, Saved, cs), top, bank)), U32.from_nat(Alt(List.length(&2, Saved, cs), top, bank)), U32.from_nat(List.length(&2, Saved, cs)), two, acc, mgs, mxs, mqs)


def Call.at(+n: Re.Nums, +top: Nat, +d: Nat, c: Saved, +m: Mm.Buffers) -> Data:
  match c:
    case Saved{pc, bank, vs}:
      K.P2(L.Le(List.length(&2, Nt.Wd, vs), top),
        K.P2(W.Holds(m, 0, St.At(Nat.add(32n, d)), pc, from_nat.of6(d, top, bank)),
          St.Words(vs, n, m, 0, Fp(d, top, bank))))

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

def lt.pow30(+a: Nat, +ha: K.Yes(N.fits(30n, a))) -> K.Yes(U32.is_lt(Gr.U(a), 1073741824)):
  -t2 = Sd.Word.cat(30n, 2n, Word.zero(30n), WCon{True{}, WCon{False{}, WNil{}}})
  +w = N.from(30n, a)
  -t1 = Sd.Word.cat(30n, 2n, w, Word.zero(2n))
  +e1 = Equal.trans(Word(32n), N.from(32n, a), Sd.Word.pad(30n, 2n, w), t1,
    Equal.sym(Word(32n), Sd.Word.pad(30n, 2n, w), N.from(32n, a), N.pad(a, 30n, 2n, ha)), Wd.pad.cat(30n, 2n, w))
  %Equal.sym(Word(32n), N.from(32n, a), t1, e1) :
    K.Yes(U32.is_lt(U32{_}, U32{t2}))
  %cmp.cat.lt(30n, w, Word.zero(30n), Word.zero(2n), WCon{True{}, WCon{False{}, WNil{}}}, {==}) : {Cmp.is_lt(Word.cmp(32n, t1, t2)) == Cmp.is_lt(_) : Bool}
  {==}

def u32.mul.page(+q: Nat, +hq: K.Yes(N.fits(16n, q))) -> {Te.mul.of2(q) == Gr.U(Q.times2(14n, q)) : U32}:
  -t1 = Word.mul(32n, N.from(32n, q), N.from(32n, Q.times2(14n, 1n)))
  %Equal.sym(U32, U32.from_nat(q), Gr.U(q), N.u32.from(q)) : {U32.mul(_, 16384) == Gr.U(Q.times2(14n, q)) : U32}
  +hf = Nu.small(16n, q, {==}, hq)
  %Dou.mul.times2(14n, q) : {U32{t1} == U32{N.from(32n, _)} : U32}
  %Su.mul(32n, q, Q.times2(14n, 1n), hf) : {U32{t1} == U32{_} : U32}
  {==}

# Room lemmas
# -----------

def room.move(+m: Mm.Buffers, +m2: Mm.Buffers, +top: Nat, e: {W.Size(m2, 0) == W.Size(m, 0) : Maybe<&2, U32>}, hr: Room(m, top)) -> Room(m2, top):
  (+q, h1) = hr
  (sz, h2) = h1
  (fq, le) = h2
  (q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m, 0), Some{Te.mul.of2(q)}, e, sz), (fq, le)))

def room.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +top: Nat, l: Lo.Lows(vs, m, m2), hr: Room(m, top)) -> Room(m2, top):
  room.move(m, m2, top, Lo.size(vs, m, m2, 0, l), hr)

def room.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +top: Nat, p: W.Put(m, b, j, l0, h0, m2), hr: Room(m, top)) -> Room(m2, top):
  room.move(m, m2, top, W.puts.size(m, b, j, l0, h0, m2, 0, p), hr)

# any slot k < Frame.end(top) fits in 31 bits (in fact 29 bits)
def room.fits(+m: Mm.Buffers, +top: Nat, +k: Nat, hr: Room(m, top), hlt: L.Le(1n+k, Frame.end(top))) -> K.Yes(N.fits(31n, k)):
  (+q, h1) = hr
  (_, h2) = h1
  (+fq, le) = h2
  +ltq = K.le.trans(1n+k, Frame.end(top), Q.times2(13n, q), hlt, le)
  +f29 = Dou.fits.times2(13n, 16n, q, fq)
  +f31 = {N.fits.more(29n, 2n, Q.times2(13n, q), f29) : K.Yes(N.fits(31n, Q.times2(13n, q)))}
  N.fits.le(31n, k, Q.times2(13n, q), L.le([k, Q.times2(13n, q)], [L.f.P()], L.V{0n}, L.V{1n}, (ltq, {==})), f31)

def room.in.slot(+m: Mm.Buffers, +top: Nat, +k: Nat, hr: Room(m, top), hlt: L.Le(1n+k, Frame.end(top))) ->
  K.P2(W.In(m, 0, St.At(k)), W.In(m, 0, U32.add(St.At(k), 1))):
  (+q, h1) = hr
  (+sz, h2) = h1
  (+fq, le) = h2
  -t4 = Gr.U(1n+Nat.double(k))
  -t3 = Nat.add(Q.times2(13n, q), Q.times2(13n, q))
  -t2 = Nat.double(Q.times2(13n, q))
  +t1 = Gr.U(Q.times2(14n, q))
  +ltq = K.le.trans(1n+k, Frame.end(top), Q.times2(13n, q), hlt, le)
  +f30q = Dou.fits.times2(14n, 16n, q, fq)
  +f32q = Nu.small(30n, Q.times2(14n, q), {==}, f30q)
  +le0 : L.Le(1n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : L.Le(1n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)) : L.Le(1n+_, t2);
     %Equal.sym(Nat, t2, t3, Q.twice(Q.times2(13n, q))) : L.Le(1n+Nat.add(k, k), _);
     L.le([k, Q.times2(13n, q)], [L.f.P(), L.f.P()], L.p.C7(), L.P{L.V{1n}, L.V{1n}}, (ltq, (ltq, {==}))))
  +le1 : L.Le(2n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : L.Le(2n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)) : L.Le(2n+_, t2);
     %Equal.sym(Nat, t2, t3, Q.twice(Q.times2(13n, q))) : L.Le(2n+Nat.add(k, k), _);
     L.le([k, Q.times2(13n, q)], [L.f.P(), L.f.P()], L.P{L.C{2n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{1n}}, (ltq, (ltq, {==}))))
  +f30_0 = N.fits.le(30n, Nat.double(k), Q.times2(14n, q), L.le([Nat.double(k), Q.times2(14n, q)], [L.f.P()], L.V{0n}, L.V{1n}, (le0, {==})), f30q)
  +f30_1 = N.fits.le(30n, 1n+Nat.double(k), Q.times2(14n, q), L.le([1n+Nat.double(k), Q.times2(14n, q)], [L.f.P()], L.V{0n}, L.V{1n}, (le1, {==})), f30q)
  +emq = u32.mul.page(q, fq)
  +sz2 = {Equal.trans(Maybe<&2, U32>, W.Size(m, 0), Some{Te.mul.of2(q)}, Some{t1}, sz, (%emq : {Some{Te.mul.of2(q)} == Some{_} : Maybe<&2, U32>}; {==})) : {W.Size(m, 0) == Some{t1} : Maybe<&2, U32>}}
  +in0 = {(t1, (sz2,
    (%Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : K.Yes(Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, t1)));
     %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.double(k)), 1073741824), True{}, lt.pow30(Nat.double(k), f30_0)) : K.Yes(Bool.and(_, U32.is_lt(Gr.U(Nat.double(k)), t1)));
     Nu.lt.yes(Nat.double(k), Q.times2(14n, q), Nu.small(30n, Nat.double(k), {==}, f30_0), f32q, le0)))) : W.In(m, 0, St.At(k))}
  +in1 = {(t1, (sz2,
    (%Equal.sym(U32, U32.add(St.At(k), 1), t4, St.at.next.u(k)) : K.Yes(Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, t1)));
     %Equal.sym(Bool, U32.is_lt(t4, 1073741824), True{}, lt.pow30(1n+Nat.double(k), f30_1)) : K.Yes(Bool.and(_, U32.is_lt(t4, t1)));
     Nu.lt.yes(1n+Nat.double(k), Q.times2(14n, q), Nu.small(30n, 1n+Nat.double(k), {==}, f30_1), f32q, le1)))) : W.In(m, 0, U32.add(St.At(k), 1))}
  (in0, in1)

# LAW: writing a 64-bit word to any slot k < Frame.end(top) in buffer 0 succeeds
def room.can(+m: Mm.Buffers, +top: Nat, +k: Nat, +lo: U32, +hi: U32, hr: Room(m, top), hlt: L.Le(1n+k, Frame.end(top))) -> W.Can.two(m, 0, St.At(k), lo, hi):
  {\{Tuple: in0 => in1 => W.puts.can(m, 0, St.At(k), lo, hi, in0, in1); \{}} : @h2: K.P2(W.In(m, 0, St.At(k)), W.In(m, 0, U32.add(St.At(k), 1))) -> W.Can.two(m, 0, St.At(k), lo, hi)}(room.in.slot(m, top, k, hr, hlt))

# Frame bounds
# ------------

def fp.ge64(+sp: Nat, +top: Nat, bank: Bool) -> L.Le(64n, Fp(sp, top, bank)):
  match bank:
    case False{}:
      L.le([Nat.mul(sp, Nat.double(top))], [], L.C{64n}, L.P{L.C{64n}, L.V{0n}}, {==})
    case True{}:
      L.le([Nat.mul(sp, Nat.double(top)), top], [], L.C{64n}, L.P{L.P{L.C{64n}, L.V{0n}}, L.V{1n}}, {==})

def fp.ge.base(+sp: Nat, +top: Nat, bank: Bool) -> L.Le(Base(sp, top), Fp(sp, top, bank)):
  match bank:
    case False{}:
      K.le.refl(Base(sp, top))
    case True{}:
      L.le([Base(sp, top), top], [], L.V{0n}, L.P{L.V{0n}, L.V{1n}}, {==})

# Fp(sp, top, bank) + top <= Base(1 + sp, top)
def fp.end(+sp: Nat, +top: Nat, bank: Bool) -> L.Le(Nat.add(Fp(sp, top, bank), top), Base(1n+sp, top)):
  match bank:
    case False{}:
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : L.Le(Nat.add(Base(sp, top), top), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      L.le([top, Nat.mul(sp, Nat.double(top))], [], L.P{L.P{L.C{64n}, L.V{1n}}, L.V{0n}}, L.P{L.C{64n}, L.p.P6()}, {==})
    case True{}:
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : L.Le(Nat.add(Nat.add(Base(sp, top), top), top), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      L.le([top, Nat.mul(sp, Nat.double(top))], [], L.P{L.P{L.P{L.C{64n}, L.V{1n}}, L.V{0n}}, L.V{0n}}, L.P{L.C{64n}, L.p.P6()}, {==})

# for any depth sp < 16 and local offset i < top, Fp(sp, top, bank) + i < Frame.end(top)
def local.lt.end(+sp: Nat, +top: Nat, +bank: Bool, +i: Nat, hsp: L.Le(1n+sp, 16n), hi: L.Le(1n+i, top)) ->
  L.Le(1n+Nat.add(Fp(sp, top, bank), i), Frame.end(top)):
  +h1 = L.mul.of2(sp, top, hsp)
  +h2 = fp.end(sp, top, bank)
  L.le([Fp(sp, top, bank), i, top, Te.mul.of3(sp, top), Nat.mul(16n, Nat.double(top))], [L.f.P6(), L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.C{64n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.p.C(), L.P{L.C{64n}, L.V{4n}}, (hi, (h2, (h1, {==}))))

# Fp(sp, top, bank) is never 0 (as a U32), needed by Awake.wake
def fp.ne0(+m: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, hr: Room(m, top), hsp: L.Le(1n+sp, 16n), htop: L.Le(1n, top)) ->
  K.Yes(U32.is_ne(from_nat.of6(sp, top, bank), 0)):
  +f = Fp(sp, top, bank)
  +hlt = local.lt.end(sp, top, bank, 0n, hsp, htop)
  +hlt2 = {(%K.add.zero(f) : L.Le(1n+_, Frame.end(top)); hlt) : L.Le(1n+f, Frame.end(top))}
  +ff = Nu.small(31n, f, {==}, room.fits(m, top, f, hr, hlt2))
  +he = Nu.eq(f, 0n, ff, {==})
  +hge = fp.ge64(sp, top, bank)
  +hne = K.lt.ne(0n, f, K.le.lt(0n, f, L.le([f], [L.F{L.C{64n}, L.V{0n}}], L.C{1n}, L.V{0n}, (hge, {==}))))
  +hne2 = Equal.trans(Bool, Nat.is_eq(f, 0n), Nat.is_eq(0n, f), False{}, Q.neq.sym(f, 0n), hne)
  %Equal.sym(U32, U32.from_nat(f), Gr.U(f), N.u32.from(f)) : K.Yes(Bool.not(U32.is_eq(_, 0)))
  %Equal.sym(Bool, U32.is_eq(Gr.U(f), 0), False{}, (%hne2 : {U32.is_eq(Gr.U(f), 0) == _ : Bool}; he)) : K.Yes(Bool.not(_))
  {==}

def room.fits.end(+m: Mm.Buffers, +top: Nat, hr: Room(m, top)) -> K.Yes(N.fits(31n, Frame.end(top))):
  (+q, h1) = hr
  (_, h2) = h1
  (+fq, le) = h2
  N.fits.le(31n, Frame.end(top), Q.times2(13n, q), le, Dou.more.times2(q, fq))

def le.end(vs: List<&2, Nt.Wd>, fp: Nat, +top: Nat, hend: K.Yes(Nat.is_le(Te.add.of2(vs, fp), Frame.end(top))), m: Mm.Buffers, hroom: Room(m, top)) -> K.Yes(N.fits(31n, ( Te.add.of2(vs, fp)))):
  N.fits.le(31n, Te.add.of2(vs, fp), Frame.end(top), hend, room.fits.end(m, top, hroom))


# Calls preservation under Lows and writes above Base(sp, top)
# ------------------------------------------------------------

# LAW: Lows preserves Calls (all saved frames live at slots >= 32)
def calls.low(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +l: Lo.Lows(vs, m, m2), +hr: Room(m, top), +hsp: L.Le(List.length(&2, Saved, cs), 16n),
  h: Calls(cs, n, top, m)) -> Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +hd16 = hsp
      +h6 = L.le([d], [], L.C{6n}, L.P{L.C{32n}, L.V{0n}}, {==})
      +h32end = L.le([d, Nat.mul(16n, Nat.double(top))], [L.f.V()], L.P{L.C{1n}, L.P{L.C{32n}, L.V{0n}}}, L.P{L.C{64n}, L.V{1n}}, (hd16, {==}))
      +hd = room.fits(m, top, Nat.add(32n, d), hr, h32end)
      +h6f = L.le([Fp(d, top, bank)], [L.F{L.C{64n}, L.V{0n}}], L.C{6n}, L.V{0n}, (fp.ge64(d, top, bank), {==}))
      +hend = L.le([List.length(&2, Nt.Wd, ws), top, Fp(d, top, bank), Te.mul.of3(d, top), Nat.mul(16n, Nat.double(top))], [L.F{L.V{0n}, L.V{1n}}, L.f.P5(), L.F{L.V{3n}, L.V{4n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{64n}, L.V{4n}}, (hle, (fp.end(d, top, bank), (L.mul.of2(d, top, hd16), {==}))))
      +hf = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, ws), Fp(d, top, bank)), Frame.end(top), hend, room.fits.end(m, top, hr))
      ((hle,
        (St.holds.low(vs, m, m2, 0, St.At(Nat.add(32n, d)), pc, from_nat.of6(d, top, bank), l, St.at.far.lo(Nat.add(32n, d), hd, h6), St.at.far.hi(Nat.add(32n, d), hd, h6), hh),
         St.words.low.ctl(ws, vs, n, m, m2, Fp(d, top, bank), l, h6f, hf, hw))),
       calls.low(rest, n, top, vs, m, m2, l, hr, L.le([d], [L.f.V()], L.V{0n}, L.C{16n}, (hd16, {==})), more))

# LAW: writing to buffer 0 at slot k >= Base(len(cs), top) leaves Calls unchanged
def calls.put.above(cs: List<&2, Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: K.Yes(N.fits(31n, k)),
  +hsp: L.Le(List.length(&2, Saved, cs), 16n), +hle: L.Le(Base(List.length(&2, Saved, cs), top), k),
  h: Calls(cs, n, top, m)) -> Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Saved, rest)
      +h32lt = L.le([d, Te.mul.of3(d, top), k], [L.f.V(), L.F{L.P{L.C{64n}, L.V{1n}}, L.V{2n}}], L.P{L.C{1n}, L.P{L.C{32n}, L.V{0n}}}, L.V{2n}, (hsp, (hle, {==})))
      +hd = N.fits.le(31n, Nat.add(32n, d), k, L.le([Nat.add(32n, d), k], [L.f.P()], L.V{0n}, L.V{1n}, (h32lt, {==})), hk)
      +hne = K.lt.ne(Nat.add(32n, d), k, K.le.lt(Nat.add(32n, d), k, h32lt))
      +hwk = L.le([List.length(&2, Nt.Wd, ws), top, Fp(d, top, bank), Base(1n+d, top), k], [L.F{L.V{0n}, L.V{1n}}, L.f.P10(), L.F{L.V{3n}, L.V{4n}}], L.P{L.V{0n}, L.V{2n}}, L.V{4n}, (hwle, (fp.end(d, top, bank), (hle, {==}))))
      +hle_rest = L.le([Nat.mul(d, Nat.double(top)), Nat.double(top), k], [L.F{L.P{L.C{64n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], L.P{L.C{64n}, L.V{0n}}, L.V{2n}, (hle, {==}))
      ((hwle,
        (St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(Nat.add(32n, d)), pc, from_nat.of6(d, top, bank), p,
          St.apart.at.ll(0, k, Nat.add(32n, d), hk, hd, hne), St.apart.at.hl(0, k, Nat.add(32n, d), hk, hd),
          St.apart.at.lh(0, k, Nat.add(32n, d), hk, hd), St.apart.at.hh(0, k, Nat.add(32n, d), hk, hd, hne), hh),
         St.words.put.above(ws, m, 0, k, l0, h0, m2, n, Fp(d, top, bank), p, hk, hwk, hw))),
       calls.put.above(rest, n, top, m, k, l0, h0, m2, p, hk,
         L.le([d], [L.f.V()], L.V{0n}, L.C{16n}, (hsp, {==})), hle_rest, more))

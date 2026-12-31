# The high half of a header: its kind and the two flags
# =====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../shared/word.bend as Wo
import ../../../shared/proofs/word.bend as Wp
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Build/group.bend as Bg
import ./rel.bend as Re

# The flags
# ---------

# what holds of 0, 1, 2 and 3 holds of the flags
def bits.two(-P: U32 -> Data, a: Bool, b: Bool, h0: P(0), h1: P(1), h2: P(2), h3: P(3)) -> P(Re.Bits(a, b)):
  match a b:
    case False{} False{}: h0
    case True{} False{}: h1
    case False{} True{}: h2
    case True{} True{}: h3

def bits.pick(-P: U32 -> Data, z: Bool, -x: U32, -y: U32, hx: P(x), hy: P(y)) -> P(Bool.pick(U32, z, x, y)):
  match z:
    case True{}: hx
    case False{}: hy

def bits.find(-P: U32 -> Data, ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn, +o: U32, +ho: P(o), +h0: P(0), +h1: P(1), +h2: P(2), +h3: P(3)) -> P(Re.Marks.find(ms, c, f, o)):
  match ms:
    case Nil{}: ho
    case Con{Re.Mark.at{_}, rest}: bits.find(P, rest, c, f, o, ho, h0, h1, h2, h3)
    case Con{Re.Mark.lane{}, rest}: bits.find(P, rest, c, f, o, ho, h0, h1, h2, h3)
    case Con{Re.Mark{+d, +g, +a, +b}, +rest}:
      +o2 = Bool.pick(U32, Nt.Fn.is_eq(g, f), Re.Bits(a, b), o)
      bits.pick(P, Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)), Re.Bits(a, b), Re.Marks.find(rest, c, f, o2), bits.two(P, a, b, h0, h1, h2, h3),
        bits.find(P, rest, c, f, o2, bits.pick(P, Nt.Fn.is_eq(g, f), Re.Bits(a, b), o, bits.two(P, a, b, h0, h1, h2, h3), ho), h0, h1, h2, h3))

def bits.all(-P: U32 -> Data, ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn, +h0: P(0), +h1: P(1), +h2: P(2), +h3: P(3)) -> P(Re.Marks.bits(ms, c, f)):
  bits.find(P, ms, c, f, 0, h0, h0, h1, h2, h3)

def Flags(+n: Re.Nums, +c: Nt.Fn, +f: Nt.Fn, +m: Nat) -> U32:
  Bool.pick(U32, Bg.High.is_frame(Wo.High.hdr(m)), Re.Marks.bits(Re.Nums.marks(n), c, f), 0)

def flags.all(-P: U32 -> Data, +n: Re.Nums, +c: Nt.Fn, +f: Nt.Fn, +m: Nat, +h0: P(0), +h1: P(1), +h2: P(2), +h3: P(3)) -> P(Flags(n, c, f, m)):
  bits.pick(P, Bg.High.is_frame(Wo.High.hdr(m)), Re.Marks.bits(Re.Nums.marks(n), c, f), 0, bits.all(P, Re.Nums.marks(n), c, f, h0, h1, h2, h3), h0)

def number.k(n: Re.Nums, +x: U32) -> {Re.Number(n, Cd.Word32.k{x}) == x : U32}:
  match n:
    case Re.Nums{_, _, _}: {==}

def flagged.pick(z: Bool, +s: U32, +b: U32) -> {Bool.pick(U32, z, U32.or(U32.or(s, 0), b), U32.or(s, 0)) == U32.or(s, Bool.pick(U32, z, b, 0)) : U32}:
  match z:
    case True{}: Equal.cong(U32, U32, v => U32.or(v, b), U32.or(s, 0), s, H.u32.or.zero(s))
    case False{}: {==}

def flagged.high(+n: Re.Nums, +c: Nt.Fn, +f: Nt.Fn, +m: Nat) -> {Re.Flagged(n, c, f, Wo.High.hdr(m)) == Wo.High(Wo.Kind.hdr(m), Flags(n, c, f, m)) : U32}:
  +z = Bg.High.is_frame(Wo.High.hdr(m))
  +b = Re.Marks.bits(Re.Nums.marks(n), c, f)
  Equal.trans(U32, Re.Flagged(n, c, f, Wo.High.hdr(m)), Bool.pick(U32, z, U32.or(Wo.High.hdr(m), b), Wo.High.hdr(m)), Wo.High(Wo.Kind.hdr(m), Flags(n, c, f, m)),
    number.k(n, Bool.pick(U32, z, U32.or(Wo.High.hdr(m), b), Wo.High.hdr(m))),
    flagged.pick(z, U32.shln(Wo.Kind.hdr(m), 7n), b))

# The header
# ----------

def flags.fits(+n: Re.Nums, +c: Nt.Fn, +f: Nt.Fn, +m: Nat) -> {N.fits(7n, U32.to_nat(Flags(n, c, f, m))) == True{} : Bool}:
  flags.all(x => {N.fits(7n, U32.to_nat(x)) == True{} : Bool}, n, c, f, m, {==}, {==}, {==}, {==})

# a header of m words has the high half hi, whose flags are g
def Shape(+m: Nat, +hi: U32) -> Data:
  Sigma<&2, &2, U32, g => K.P2({N.fits(Nms.n18(), m) == True{} : Bool}, K.P2(Wp.HiShape(hi, Wo.Kind.hdr(m), g), {U32.and(g, 32) == 0 : U32}))>

def shape(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, h: Re.Header(n, m, f, lo, hi)) -> Shape(m, hi):
  match h:
    case Tuple{+c, Tuple{Tuple{_, +hm}, Tuple{_, eh}}}:
      (Flags(n, c, f, m), (hm, ((Equal.trans(U32, hi, Re.Flagged(n, c, f, Wo.High.hdr(m)), Wo.High(Wo.Kind.hdr(m), Flags(n, c, f, m)), eh, flagged.high(n, c, f, m)),
        (Wp.lt24.fits25(Wo.Kind.hdr(m), Wp.hdr.kind.lt24(m, hm)), flags.fits(n, c, f, m))),
        flags.all(x => {U32.and(x, 32) == 0 : U32}, n, c, f, m, {==}, {==}, {==}, {==}))))

# Whole gives Is
# --------------

def whole.seen(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, h: Re.Whole(n, w, lo, hi)) -> Re.Seen(n, w, lo, hi):
  Nv.wd.at.f(13n, Data, w, x => Re.Seen(n, x, lo, hi), x => Re.Whole(n, x, lo, hi), x => T => Re.Whole(n, x, lo, hi) -> T, _ => hx => hx, {==},
    +m => +f => hx => (Re.Marks.here(Re.Nums.marks(n)), hx))(h)

def raw.no(-R: Type, +n: Re.Nums, +bs: Re.Bs(), +lo: U32, +hi: U32, h: Re.Whole(n, Nt.Wd.raw{bs}, lo, hi)) -> R:
  ((_, bad), _) = h
  Empty.absurd(R, bad)

def seen.is(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, h: Re.Seen(n, w, lo, hi)) -> Re.Is(n, w, lo, hi):
  Nv.wd.at.f2(Nms.n18(), Nms.n20(), Data, w, x => Re.Is(n, x, lo, hi), x => Re.Seen(n, x, lo, hi), x => T => Re.Seen(n, x, lo, hi) -> T, _ => hx => hx, {==},
    +ws => +pg => _ => Unit{}, +bs => hx => raw.no(Re.Is(n, Nt.Wd.raw{bs}, lo, hi), n, bs, lo, hi, hx))(h)

def whole.is(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, h: Re.Whole(n, w, lo, hi)) -> Re.Is(n, w, lo, hi):
  seen.is(n, w, lo, hi, whole.seen(n, w, lo, hi, h))

# Without marks nothing changes
# -----------------------------

def pick.zero(z: Bool, +x: U32) -> {Bool.pick(U32, z, U32.or(x, 0), x) == x : U32}:
  match z:
    case True{}: H.u32.or.zero(x)
    case False{}: {==}

def hi.plain(l: Cd.Word32, h: Cd.Word32, +ps: Pl.Places, +ls: Lb.Labels) -> {Re.Hi.word(Re.Nums{ps, ls, Nil{}}, l, h) == h : Cd.Word32}:
  match l h:
    case Cd.Word32.fn{_} Cd.Word32.k{+x}: Equal.cong(U32, Cd.Word32, v => Cd.Word32.k{v}, Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, 0), x), x, pick.zero(Bg.High.is_frame(x), x))
    case Cd.Word32.fn{_} Cd.Word32.label{_}: {==}
    case Cd.Word32.fn{_} Cd.Word32.high{_, _}: {==}
    case Cd.Word32.fn{_} Cd.Word32.fn{_}: {==}
    case Cd.Word32.k{_} _: {==}
    case Cd.Word32.label{_} _: {==}
    case Cd.Word32.high{_, _} _: {==}

def words.plain(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels) -> {Re.Words.here(Re.Nums{ps, ls, Nil{}}, ws) == ws : List<&2, Cd.Word32>}:
  match ws:
    case Nil{}: {==}
    case Con{_, Nil{}}: {==}
    case Con{+l, Con{+h, +rest}}:
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      %Equal.sym(Cd.Word32, Re.Hi.word(n, l, h), h, hi.plain(l, h, ps, ls)) : {Con{l, Con{_, Re.Words.here(n, rest)}} == Con{l, Con{h, rest}} : List<&2, Cd.Word32>}
      Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, v => Con{l, Con{h, v}}, Re.Words.here(n, rest), rest, words.plain(rest, ps, ls))

def body.plain(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels) -> {Re.Body.here(Re.Nums{ps, ls, Nil{}}, ws) == ws : List<&2, Cd.Word32>}:
  match ws:
    case Nil{}: {==}
    case Con{+w, +rest}: Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, v => Con{w, v}, Re.Words.here(Re.Nums{ps, ls, Nil{}}, rest), rest, words.plain(rest, ps, ls))

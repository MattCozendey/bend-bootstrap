# Link: the Data flag of a word
# =============================
#
# word.flag: bit 4 of the high half of a word says whether it is Data.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./nums.bend as Nu
import ./rel.bend as Re
import ./ops_tag.bend as Ot
import ./look.bend as Lk
import ./tag.bend as Tg
import ./seen.bend as Sn
import ./finds.bend as Fi

# The flag of a word
# ------------------

def Flag(b: Bool) -> U32:
  Bool.pick(U32, b, 16, 0)

def and.both(+p: Nat, x: Bool, y: Bool, +s: Word(p), +t: Word(p), e: {Word.and(p, s, t) == Word.and(p, t, s) : Word(p)}) -> {WCon{Bool.and(x, y), Word.and(p, s, t)} == WCon{Bool.and(y, x), Word.and(p, t, s)} : Word(1n+p)}:
  match x y:
    case True{} True{}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, s, t), Word.and(p, t, s), e)
    case True{} False{}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, s, t), Word.and(p, t, s), e)
    case False{} True{}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, s, t), Word.and(p, t, s), e)
    case False{} False{}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, s, t), Word.and(p, t, s), e)

def and.comm(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +s} WCon{+y, +t}:
      and.both(p, x, y, s, t, and.comm(p, s, t))

def u32.and.comm(a: U32, b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, x, y), Word.and(32n, y, x), and.comm(32n, x, y))

# of a pointer to a cell of fewer than 16 words
def cell.flag(d: Bool, m: Nat, u: Bool, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 16) == Flag(d) : U32}:
  match d m u:
    case True{} 0n False{}:
      {==}
    case True{} 0n True{}:
      {==}
    case True{} 1n False{}:
      {==}
    case True{} 1n True{}:
      {==}
    case True{} 2n False{}:
      {==}
    case True{} 2n True{}:
      {==}
    case True{} 3n False{}:
      {==}
    case True{} 3n True{}:
      {==}
    case True{} 4n False{}:
      {==}
    case True{} 4n True{}:
      {==}
    case True{} 5n False{}:
      {==}
    case True{} 5n True{}:
      {==}
    case True{} 6n False{}:
      {==}
    case True{} 6n True{}:
      {==}
    case True{} 7n False{}:
      {==}
    case True{} 7n True{}:
      {==}
    case True{} 8n False{}:
      {==}
    case True{} 8n True{}:
      {==}
    case True{} 9n False{}:
      {==}
    case True{} 9n True{}:
      {==}
    case True{} 10n False{}:
      {==}
    case True{} 10n True{}:
      {==}
    case True{} 11n False{}:
      {==}
    case True{} 11n True{}:
      {==}
    case True{} 12n False{}:
      {==}
    case True{} 12n True{}:
      {==}
    case True{} 13n False{}:
      {==}
    case True{} 13n True{}:
      {==}
    case True{} 14n False{}:
      {==}
    case True{} 14n True{}:
      {==}
    case True{} 15n False{}:
      {==}
    case True{} 15n True{}:
      {==}
    case True{} 16n++m0 +u0:
      K.lt.zero({U32.and(Tg.Owned(u0, Em.Wd.ptr.flags(True{}, 16n+m0)), 16) == Flag(True{}) : U32}, m0, h)
    case False{} 0n False{}:
      {==}
    case False{} 0n True{}:
      {==}
    case False{} 1n False{}:
      {==}
    case False{} 1n True{}:
      {==}
    case False{} 2n False{}:
      {==}
    case False{} 2n True{}:
      {==}
    case False{} 3n False{}:
      {==}
    case False{} 3n True{}:
      {==}
    case False{} 4n False{}:
      {==}
    case False{} 4n True{}:
      {==}
    case False{} 5n False{}:
      {==}
    case False{} 5n True{}:
      {==}
    case False{} 6n False{}:
      {==}
    case False{} 6n True{}:
      {==}
    case False{} 7n False{}:
      {==}
    case False{} 7n True{}:
      {==}
    case False{} 8n False{}:
      {==}
    case False{} 8n True{}:
      {==}
    case False{} 9n False{}:
      {==}
    case False{} 9n True{}:
      {==}
    case False{} 10n False{}:
      {==}
    case False{} 10n True{}:
      {==}
    case False{} 11n False{}:
      {==}
    case False{} 11n True{}:
      {==}
    case False{} 12n False{}:
      {==}
    case False{} 12n True{}:
      {==}
    case False{} 13n False{}:
      {==}
    case False{} 13n True{}:
      {==}
    case False{} 14n False{}:
      {==}
    case False{} 14n True{}:
      {==}
    case False{} 15n False{}:
      {==}
    case False{} 15n True{}:
      {==}
    case False{} 16n++m0 +u0:
      K.lt.zero({U32.and(Tg.Owned(u0, Em.Wd.ptr.flags(False{}, 16n+m0)), 16) == Flag(False{}) : U32}, m0, h)

# a high part of three bits has no flag
def high.none(x: U32) -> {U32.and(16, U32.shrn(x, 29n)) == 0 : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def tagged(+w: Nt.Wd, +n: Nu.Nums, +hi: U32, +lo: U32, +md: Nu.Made(n), +ri: Re.Whole(n, w, hi, lo), +t: {Lk.Wd.is_tagged(w) == True{} : Bool}, +b: Bool, e: {U32.and(Lk.Wd.flags(w), 16) == Flag(b) : U32}) -> {U32.and(16, hi) == Flag(b) : U32}:
  +o = Sn.Whole.ok(n, w, hi, lo, ri)
  Equal.trans(U32, U32.and(16, hi), U32.and(hi, 16), Flag(b), u32.and.comm(16, hi),
    (%Equal.sym(U32, hi, Re.Hi(n, w), Fi.hx.eq(w, n, hi, lo, ri)) : {U32.and(_, 16) == Flag(b) : U32};
     %Equal.sym(U32, Re.Hi(n, w), Em.Hi(Lk.Wd.kind(n, w), Lk.Wd.flags(w)), Lk.hi(w, n, t)) : {U32.and(_, 16) == Flag(b) : U32};
     Equal.trans(U32, U32.and(Em.Hi(Lk.Wd.kind(n, w), Lk.Wd.flags(w)), 16), U32.and(Lk.Wd.flags(w), 16), Flag(b), Tg.mask(Lk.Wd.kind(n, w), Lk.Wd.flags(w), 16, Lk.few(w, n, md, o), Lk.seven(w, n, o), {==}), e)
     : {U32.and(hi, 16) == Flag(b) : U32}))

def held(+t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, +hi: U32, +lo: U32, +md: Nu.Made(n), +ri: Re.Whole(n, Nt.Wd.ptr{t, d, a, u}, hi, lo)) -> {U32.and(16, hi) == Flag(d) : U32}:
  tagged(Nt.Wd.ptr{t, d, a, u}, n, hi, lo, md, ri, {==}, d, cell.flag(d, Lk.Cell.count(t), u, Ot.cell.small(t, n, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, u}) == Some{Nt.Wd.ptr{t, d, a, u}} : Maybe<&2, Nt.Wd>}, Re.Held(n, t), Sn.Whole.ok(n, Nt.Wd.ptr{t, d, a, u}, hi, lo, ri)))))

# the flag of the word w is in its high half
def word.flag(w: Nt.Wd, +n: Nu.Nums, +hi: U32, +lo: U32, +md: Nu.Made(n), ri: Re.Is(n, w, hi, lo), f: {Nt.Wd.is_flagged(w) == True{} : Bool}) -> {U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}:
  match w:
    case Nt.Wd.ptr{+t0, +d0, +a0, +uw845}:
      held(t0, d0, a0, uw845, n, hi, lo, md, ri)
    case Nt.Wd.ctor{+k}:
      tagged(Nt.Wd.ctor{k}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.odd{+k}:
      tagged(Nt.Wd.odd{k}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.lab{+k}:
      tagged(Nt.Wd.lab{k}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.rfl{}:
      tagged(Nt.Wd.rfl{}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.opq{}:
      tagged(Nt.Wd.opq{}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.nil{}:
      tagged(Nt.Wd.nil{}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.nat{+c}:
      tagged(Nt.Wd.nat{c}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.word{+c, +x0}:
      tagged(Nt.Wd.word{c, x0}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.u32{+x0}:
      tagged(Nt.Wd.u32{x0}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.fun{+f}:
      tagged(Nt.Wd.fun{f}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.exp{+f}:
      tagged(Nt.Wd.exp{f}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.none{}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(Nt.Wd.none{})) : U32}, f)
    case Nt.Wd.hdr{+c, +f}:
      tagged(Nt.Wd.hdr{c, f}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.fwd{+a}:
      tagged(Nt.Wd.fwd{a}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.adr{+a}:
      (_, k) = ri
      (eh, _) = k
      %Equal.sym(U32, hi, U32.shrn(U32.from_nat(a), 29n), eh) : {U32.and(16, _) == 0 : U32}
      high.none(U32.from_nat(a))
    case Nt.Wd.num{+c}:
      (_, k) = ri
      (eh, _) = k
      %Equal.sym(U32, hi, 0, eh) : {U32.and(16, _) == 0 : U32}
      {==}
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(Nt.Wd.slot{a, c})) : U32}, f)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(Nt.Wd.raw{bs})) : U32}, f)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(Nt.Wd.flat{ws, pg})) : U32}, f)
    case Nt.Wd.arr{+ax, +sx, +kx, False{}}:
      tagged(Nt.Wd.arr{ax, sx, kx, False{}}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.arr{+ax, +sx, +kx, True{}}:
      tagged(Nt.Wd.arr{ax, sx, kx, True{}}, n, hi, lo, md, ri, {==}, True{}, {==})

# the flag so far, b, and that of the word w
def flag.and(b: Bool, +w: Nt.Wd, +hi: U32, e: {U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}) -> {U32.and(Flag(b), hi) == Flag(Bool.and(b, Nt.Wd.is_data(w))) : U32}:
  match b:
    case True{}:
      e
    case False{}:
      Equal.trans(U32, U32.and(0, hi), U32.and(hi, 0), 0, u32.and.comm(0, hi), H.u32.and.zero(hi))

# Link: the Data flag of a word
# =============================
#
# word.flag: bit 4 of the high half of a word says whether it is Data.

import Base
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/proofs/logic.bend as Lo
import ../../../Spirv/Link/proofs/terms.bend as Te

# The flag of a word
# ------------------

def Flag(b: Bool) -> U32:
  Bool.pick(U32, b, 16, 0)

# of a pointer to a cell of fewer than 16 words
def cell.flag(d: Bool, m: Nat, u: Bool, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.and(Tg.Owned.flags(u, d, m), 16) == Flag(d) : U32}:
  match d m u:
    case True{} 0n False{}:
      {==}
    case _ 0n True{}:
      {==}
    case _ 1n False{}:
      {==}
    case _ 1n True{}:
      {==}
    case _ 2n False{}:
      {==}
    case _ 2n True{}:
      {==}
    case _ 3n False{}:
      {==}
    case _ 3n True{}:
      {==}
    case _ 4n False{}:
      {==}
    case _ 4n True{}:
      {==}
    case _ 5n False{}:
      {==}
    case _ 5n True{}:
      {==}
    case _ 6n False{}:
      {==}
    case _ 6n True{}:
      {==}
    case _ 7n False{}:
      {==}
    case _ 7n True{}:
      {==}
    case _ 8n False{}:
      {==}
    case _ 8n True{}:
      {==}
    case _ 9n False{}:
      {==}
    case _ 9n True{}:
      {==}
    case _ 10n False{}:
      {==}
    case _ 10n True{}:
      {==}
    case _ 11n False{}:
      {==}
    case _ 11n True{}:
      {==}
    case _ 12n False{}:
      {==}
    case _ 12n True{}:
      {==}
    case _ 13n False{}:
      {==}
    case _ 13n True{}:
      {==}
    case _ 14n False{}:
      {==}
    case _ 14n True{}:
      {==}
    case _ 15n False{}:
      {==}
    case _ 15n True{}:
      {==}
    case _ 16n++m0 +u0:
      K.lt.zero({U32.and(Tg.Owned(u0, Em.Wd.ptr.flags(d, 16n+m0)), 16) == Flag(d) : U32}, m0, h)
    case False{} 0n False{}:
      {==}
# a high part of three bits has no flag
def high.none(x: U32) -> {U32.and(16, U32.shrn(x, 29n)) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def tagged(+w: Nt.Wd, +n: Nu.Nums, +hi: U32, +lo: U32, +md: Nu.Made(n), +ri: Re.Whole(n, w, hi, lo), +t: K.Yes(Lk.Wd.is_tagged(w)), +b: Bool, e: {U32.and(Lk.Wd.flags(w), 16) == Flag(b) : U32}) -> {U32.and(16, hi) == Flag(b) : U32}:
  +o = Sn.Whole.ok(n, w, hi, lo, ri)
  Equal.trans(U32, U32.and(16, hi), U32.and(hi, 16), Flag(b), Lo.u32.and.comm(16, hi),
    (%Equal.sym(U32, hi, Re.Hi(n, w), Fi.hx.eq(w, n, hi, lo, ri)) : {U32.and(_, 16) == Flag(b) : U32};
     %Equal.sym(U32, Re.Hi(n, w), Lk.hi.kind(n, w), Lk.hi(w, n, t)) : {U32.and(_, 16) == Flag(b) : U32};
     %e : {U32.and(Lk.hi.kind(n, w), 16) == _ : U32}
     Tg.mask(Lk.Wd.kind(n, w), Lk.Wd.flags(w), 16, Lk.few(w, n, md, o), Lk.seven(w, n, o), {==})
     : {U32.and(hi, 16) == Flag(b) : U32}))

# the flag of the word w is in its high half
def word.flag(w: Nt.Wd, +n: Nu.Nums, +hi: U32, +lo: U32, +md: Nu.Made(n), +ri: Re.Is(n, w, hi, lo), f: K.Yes(Nt.Wd.is_flagged(w))) -> {U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}:
  match w:
    case Nt.Wd.ptr{+t0, +d0, +a0, +uw845}:
      +t1: Nt.Wd = Nt.Wd.ptr{t0, d0, a0, uw845}
      tagged(t1, n, hi, lo, md, ri, {==}, d0, cell.flag(d0, Lk.Cell.count(t0), uw845, Ot.cell.small(t0, n, K.p2.snd({Nt.Wd.fit(t1) == Some{t1} : Maybe<&2, Nt.Wd>}, Re.Held(n, t0), Sn.Whole.ok(n, t1, hi, lo, ri)))))
    case Nt.Wd.ctor{+k}:
      tagged(Nt.Wd.ctor{k}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.odd{+k}:
      tagged(Nt.Wd.odd{k}, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.lab{+k}:
      tagged(Nt.Wd.lab{k}, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.rfl{}:
      tagged(w, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.opq{}:
      tagged(w, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.nil{}:
      tagged(w, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.nat{+c}:
      tagged(w, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.word{+c, +x0}:
      tagged(w, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.u32{+x0}:
      tagged(w, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.fun{+f}:
      tagged(w, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.exp{+f}:
      tagged(w, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.none{}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}, f)
    case Nt.Wd.hdr{+c, +f}:
      tagged(w, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.fwd{+a}:
      tagged(w, n, hi, lo, md, ri, {==}, False{}, {==})
    case Nt.Wd.adr{+a}:
      (_, k) = ri
      (eh, _) = k
      %Equal.sym(U32, hi, Te.shrn.of2(a), eh) : {U32.and(16, _) == 0 : U32}
      high.none(U32.from_nat(a))
    case Nt.Wd.num{_}:
      (_, k) = ri
      (eh, _) = k
      %Equal.sym(U32, hi, 0, eh) : {U32.and(16, _) == 0 : U32}
      {==}
    case Nt.Wd.slot{_, _}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}, f)
    case Nt.Wd.raw{_}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}, f)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}, f)
    case Nt.Wd.arr{+ax, +sx, +kx, False{}}:
      tagged(w, n, hi, lo, md, ri, {==}, True{}, {==})
    case Nt.Wd.arr{+ax, +sx, +kx, True{}}:
      tagged(w, n, hi, lo, md, ri, {==}, True{}, {==})

# the flag so far, b, and that of the word w
def flag.and(b: Bool, +w: Nt.Wd, +hi: U32, e: {U32.and(16, hi) == Flag(Nt.Wd.is_data(w)) : U32}) -> {U32.and(Flag(b), hi) == Flag(Bool.and(b, Nt.Wd.is_data(w))) : U32}:
  match b:
    case True{}:
      e
    case False{}:
      %H.u32.and.zero(hi) : {U32.and(0, hi) == _ : U32}
      Lo.u32.and.comm(0, hi)

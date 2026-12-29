# Link: the halves of a word give what the code finds of it
# =========================================================
#
# Each short code computes one Bool on the halves hx and lx of the word x. It is what
# ctors.bend says of x.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./seen.bend as Se
import ./sim_test.bend as St
import ./ctors.bend as Ct
import ../../../../Shared/proofs/u32.bend as U321

# The word
# --------

def seen.tagged(x: Nt.Wd, h: {Ct.is_seen(x) == True{} : Bool}) -> {Lk.Wd.is_tagged(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h
    case Nt.Wd.flat{_, _}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def hx.eq(-x: Nt.Wd, -n: Nu.Nums, -hx: U32, -lx: U32, w: Re.Whole(n, x, hx, lx)) -> {hx == Re.Hi(n, x) : U32}:
  (_, r) = w
  (e, _) = r
  e

def lx.eq(-x: Nt.Wd, -n: Nu.Nums, -hx: U32, -lx: U32, w: Re.Whole(n, x, hx, lx)) -> {lx == Re.Lw(n, x) : U32}:
  (_, r) = w
  (_, e) = r
  e

# Kinds
# -----

def label(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, j)) == Ct.Lab(x, j) : Bool}:
  %Equal.sym(U32, U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, seen.tagged(x, v))) : {U32.is_eq(_, Nu.Lab(n, j)) == Ct.Lab(x, j) : Bool}
  Ct.label(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v, j, uj)

def wcon(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}) -> {Ra.Range(U32.shrn(hx, 7n), 19, 32) == Ct.Is(Nt.Special.wcon{}, x) : Bool}:
  %Equal.sym(U32, U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, seen.tagged(x, v))) : {Ra.Range(_, 19, 32) == Ct.Is(Nt.Special.wcon{}, x) : Bool}
  Ct.wcon(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v)

def u32(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}) -> {U32.is_eq(U32.shrn(hx, 7n), 17) == Ct.Is(Nt.Special.u32{}, x) : Bool}:
  %Equal.sym(U32, U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, seen.tagged(x, v))) : {U32.is_eq(_, 17) == Ct.Is(Nt.Special.u32{}, x) : Bool}
  Ct.u32(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v)

def packed(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}) -> {U321.Lt(hx, lx, 8192, 0) == Ct.Packed(x) : Bool}:
  Equal.trans(Bool, U321.Lt(hx, lx, 8192, 0), U32.is_lt(Lk.Wd.kind(n, x), 64), Ct.Packed(x), St.below(n, x, hx, lx, 64, m, w, seen.tagged(x, Ct.seen(x, v)), {==}), Ct.packed(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v))

# Whole words
# -----------

def zero(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}) -> {Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)) == Ct.Is(Nt.Special.zero{}, x) : Bool}:
  %Equal.sym(U32, hx, Re.Hi(n, x), hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 2064), U32.is_eq(lx, 0)) == Ct.Is(Nt.Special.zero{}, x) : Bool}
  %Equal.sym(U32, lx, Re.Lw(n, x), lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(_, 0)) == Ct.Is(Nt.Special.zero{}, x) : Bool}
  Ct.zero(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v)

def wnil(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}) -> {Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)) == Ct.Is(Nt.Special.wnil{}, x) : Bool}:
  %Equal.sym(U32, hx, Re.Hi(n, x), hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 2320), U32.is_eq(lx, 0)) == Ct.Is(Nt.Special.wnil{}, x) : Bool}
  %Equal.sym(U32, lx, Re.Lw(n, x), lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(_, 0)) == Ct.Is(Nt.Special.wnil{}, x) : Bool}
  Ct.wnil(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v)

def succ(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}) -> {Ct.Next(hx, lx) == Ct.Is(Nt.Special.succ{}, x) : Bool}:
  %Equal.sym(U32, hx, Re.Hi(n, x), hx.eq(x, n, hx, lx, w)) : {Ct.Next(_, lx) == Ct.Is(Nt.Special.succ{}, x) : Bool}
  %Equal.sym(U32, lx, Re.Lw(n, x), lx.eq(x, n, hx, lx, w)) : {Ct.Next(Re.Hi(n, x), _) == Ct.Is(Nt.Special.succ{}, x) : Bool}
  Ct.succ(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v)

def bare(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(lx, 0)) == Ct.Bare(x, j) : Bool}:
  %Equal.sym(U32, hx, Re.Hi(n, x), hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(lx, 0)) == Ct.Bare(x, j) : Bool}
  %Equal.sym(U32, lx, Re.Lw(n, x), lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(_, 0)) == Ct.Bare(x, j) : Bool}
  Ct.bare(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v, j, uj)

def celled(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j), +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) -> {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, j), Tg.Count(i))), U32.is_eq(U32.and(lx, 0), 0)) == Ct.Celled(x, j, i) : Bool}:
  +a = Em.Hi(Nu.Lab(n, j), Tg.Count(i))
  %Equal.sym(U32, U32.and(lx, 0), 0, H.u32.and.zero(lx)) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), a), U32.is_eq(_, 0)) == Ct.Celled(x, j, i) : Bool}
  %Equal.sym(U32, hx, Re.Hi(n, x), hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(U32.and(_, 4294967215), a), True{}) == Ct.Celled(x, j, i) : Bool}
  Equal.trans(Bool, Bool.and(U32.is_eq(U32.and(Re.Hi(n, x), 4294967215), a), True{}), U32.is_eq(U32.and(Re.Hi(n, x), 4294967215), a), Ct.Celled(x, j, i), K.and.t(U32.is_eq(U32.and(Re.Hi(n, x), 4294967215), a)), Ct.celled(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v, seen.tagged(x, Ct.seen(x, v)), j, uj, i, hi))

# Flags
# -----

def plain(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}) -> {U32.is_eq(U32.and(hx, 63), 16) == Ct.Plain(x) : Bool}:
  +a = Lk.Wd.kind(n, x)
  +f = Lk.Wd.flags(x)
  +o = Se.Whole.ok(n, x, hx, lx, w)
  %Equal.sym(U32, hx, Em.Hi(a, f), Se.high(n, x, hx, lx, w, seen.tagged(x, Ct.seen(x, v)))) : {U32.is_eq(U32.and(_, 63), 16) == Ct.Plain(x) : Bool}
  %Equal.sym(U32, U32.and(Em.Hi(a, f), 63), U32.and(f, 63), Tg.mask(a, f, 63, Lk.few(x, n, m, o), Lk.seven(x, n, o), {==})) : {U32.is_eq(_, 16) == Ct.Plain(x) : Bool}
  Ct.plain(x, n, m, o, v)

def counts(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) -> {U32.is_eq(U32.and(hx, 47), Tg.Count(i)) == Ct.Counts(x, i) : Bool}:
  +a = Lk.Wd.kind(n, x)
  +f = Lk.Wd.flags(x)
  +o = Se.Whole.ok(n, x, hx, lx, w)
  %Equal.sym(U32, hx, Em.Hi(a, f), Se.high(n, x, hx, lx, w, seen.tagged(x, Ct.seen(x, v)))) : {U32.is_eq(U32.and(_, 47), Tg.Count(i)) == Ct.Counts(x, i) : Bool}
  %Equal.sym(U32, U32.and(Em.Hi(a, f), 47), U32.and(f, 47), Tg.mask(a, f, 47, Lk.few(x, n, m, o), Lk.seven(x, n, o), {==})) : {U32.is_eq(_, Tg.Count(i)) == Ct.Counts(x, i) : Bool}
  Ct.counts(x, n, m, o, v, i, hi)

# nothing is below 0
def never(+h: U32, +l: U32) -> {U321.Lt(h, l, 0, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(h, 0), False{}, Tg.ge.lt(U32.cmp(h, 0), H.ge.zero(h))) : {Bool.or(_, Bool.and(U32.is_eq(h, 0), U32.is_lt(l, 0))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(l, 0), False{}, Tg.ge.lt(U32.cmp(l, 0), H.ge.zero(l))) : {Bool.and(U32.is_eq(h, 0), _) == False{} : Bool}
  K.and.f(U32.is_eq(h, 0))

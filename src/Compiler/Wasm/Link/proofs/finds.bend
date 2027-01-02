# Link: the halves of a word give what the code finds of it
# =========================================================
#
# Each short code computes one Bool on the halves hx and lx of the word x. It is what
# ctors.bend says of x.

import Base
import ../../../Native/impl.bend as Nt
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

def seen.tagged(x: Nt.Wd, h: K.Yes(Ct.is_seen(x))) -> K.Yes(Lk.Wd.is_tagged(x)):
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

def label(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: K.Yes(Ct.is_seen(x)), +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, j)) == Ct.Lab(x, j) : Bool}:
  %Equal.sym(U32, U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, seen.tagged(x, v))) : {U32.is_eq(_, Nu.Lab(n, j)) == Ct.Lab(x, j) : Bool}
  Ct.label(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v, j, uj)

def packed(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: K.Yes(Ct.is_value(x))) -> {U321.Lt(hx, lx, 8192, 0) == Ct.Packed(x) : Bool}:
  %Ct.packed(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v) : {U321.Lt(hx, lx, 8192, 0) == _ : Bool}
  St.below(n, x, hx, lx, 64, m, w, seen.tagged(x, Ct.seen(x, v)), {==})
# Whole words
# -----------


def bare(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: K.Yes(Ct.is_value(x)), +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(lx, 0)) == Ct.Bare(x, j) : Bool}:
  %Equal.sym(U32, hx, Re.Hi(n, x), hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(lx, 0)) == Ct.Bare(x, j) : Bool}
  %Equal.sym(U32, lx, Re.Lw(n, x), lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(_, 0)) == Ct.Bare(x, j) : Bool}
  Ct.bare(x, n, m, Se.Whole.ok(n, x, hx, lx, w), v, j, uj)
# Flags
# -----


# nothing is below 0
def never(+h: U32, +l: U32) -> K.No(U321.Lt(h, l, 0, 0)):
  %Equal.sym(Bool, U32.is_lt(h, 0), False{}, Tg.ge.lt(U32.cmp(h, 0), H.ge.zero(h))) : K.No(Bool.or(_, Bool.and(U32.is_eq(h, 0), U32.is_lt(l, 0))))
  %Equal.sym(Bool, U32.is_lt(l, 0), False{}, Tg.ge.lt(U32.cmp(l, 0), H.ge.zero(l))) : K.No(Bool.and(U32.is_eq(h, 0), _))
  K.and.f(U32.is_eq(h, 0))

# Link: bodies that are equal
# ===========================
#
# The linker leaves a function in its page when its home has the same body at its number. The
# test for this (Lk.Body.is_eq) is an equality. A script wrote the cases of the parts

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ./num_func.bend as F
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/shared.bend as Sd
import ./terms.bend as Te

def Ps() -> Data:
  List<&2, Ob.Part>

def place.eq(p: Ob.Place, q: Ob.Place, h: K.Yes(Lk.Place.is_eq(p, q))) -> {p == q : Ob.Place}:
  match p q:
    case Ob.Place.here{} Ob.Place.here{}:
      {==}
    case Ob.Place.lo{+a} Ob.Place.lo{+b}:
      Equal.cong(Ob.Place, Ob.Place, x => Ob.Place.lo{x}, a, b, place.eq(a, b, h))
    case Ob.Place.hi{+a} Ob.Place.hi{+b}:
      Equal.cong(Ob.Place, Ob.Place, x => Ob.Place.hi{x}, a, b, place.eq(a, b, h))
    case Ob.Place.here{} Ob.Place.lo{_}:
      K.ff({p == q : Ob.Place}, h)
    case Ob.Place.here{} Ob.Place.hi{_}:
      K.ff({p == q : Ob.Place}, h)
    case Ob.Place.lo{_} Ob.Place.here{}:
      K.ff({p == q : Ob.Place}, h)
    case Ob.Place.lo{_} Ob.Place.hi{_}:
      K.ff({p == q : Ob.Place}, h)
    case Ob.Place.hi{_} Ob.Place.here{}:
      K.ff({p == q : Ob.Place}, h)
    case Ob.Place.hi{_} Ob.Place.lo{_}:
      K.ff({p == q : Ob.Place}, h)

def part.eq(p: Ob.Part, q: Ob.Part, +h: K.Yes(Lk.Part.is_eq(p, q))) -> {p == q : Ob.Part}:
  match p q:
    case Ob.Part.four{+w1} Ob.Part.four{+w2}:
      %Q.eq.of(w1, w2, h) : {p == Ob.Part.four{_} : Ob.Part}
      {==}
    case Ob.Part.four{_} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.four{_} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{+b1} Ob.Part.byte{+b2}:
      %Q.eq.of(b1, b2, h) : {p == Ob.Part.byte{_} : Ob.Part}
      {==}
    case Ob.Part.byte{_} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.byte{_} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{+x1} Ob.Part.two{+x2}:
      %Q.eq.of(x1, x2, h) : {p == Ob.Part.two{_} : Ob.Part}
      {==}
    case Ob.Part.two{_} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.two{_} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{+x1} Ob.Part.three{+x2}:
      %Q.eq.of(x1, x2, h) : {p == Ob.Part.three{_} : Ob.Part}
      {==}
    case Ob.Part.three{_} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.three{_} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.fn{+s2, +p2, +u2}:
      -t1 = Sd.Bool.then(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2))
      %place.eq(p1, p2, Bo.then.l(Lk.Place.is_eq(p1, p2), y0 => t1, h)) : {p == Ob.Part.fn{s2, _, u2} : Ob.Part}
      %F.side.eq(s1, s2, Bo.then.l(Nt.Side.is_eq(s1, s2), y0 => Nat.is_eq(u1, u2), Bo.then.r(Lk.Place.is_eq(p1, p2), y0 => t1, h))) : {p == Ob.Part.fn{_, p1, u2} : Ob.Part}
      %K.eq.nat(u1, u2, Bo.then.r(Nt.Side.is_eq(s1, s2), y0 => Nat.is_eq(u1, u2), Bo.then.r(Lk.Place.is_eq(p1, p2), y0 => t1, h))) : {p == Ob.Part.fn{s1, p1, _} : Ob.Part}
      {==}
    case Ob.Part.fn{_, _, _} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn{_, _, _} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.fn_low{+s2, +p2, +u2}:
      -t2 = Sd.Bool.then(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2))
      %place.eq(p1, p2, Bo.then.l(Lk.Place.is_eq(p1, p2), y0 => t2, h)) : {p == Ob.Part.fn_low{s2, _, u2} : Ob.Part}
      %F.side.eq(s1, s2, Bo.then.l(Nt.Side.is_eq(s1, s2), y0 => Nat.is_eq(u1, u2), Bo.then.r(Lk.Place.is_eq(p1, p2), y0 => t2, h))) : {p == Ob.Part.fn_low{_, p1, u2} : Ob.Part}
      %K.eq.nat(u1, u2, Bo.then.r(Nt.Side.is_eq(s1, s2), y0 => Nat.is_eq(u1, u2), Bo.then.r(Lk.Place.is_eq(p1, p2), y0 => t2, h))) : {p == Ob.Part.fn_low{s1, p1, _} : Ob.Part}
      {==}
    case Ob.Part.fn_low{_, _, _} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.fn_low{_, _, _} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{+p1} Ob.Part.kind{+p2}:
      %place.eq(p1, p2, h) : {p == Ob.Part.kind{_} : Ob.Part}
      {==}
    case Ob.Part.kind{_} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind{_} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{+p1} Ob.Part.kind_low{+p2}:
      %place.eq(p1, p2, h) : {p == Ob.Part.kind_low{_} : Ob.Part}
      {==}
    case Ob.Part.kind_low{_} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.kind_low{_} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.ctor{+p2, +f2, +l2}:
      -t3 = Sd.Bool.then(U32.is_eq(f1, f2), x => U32.is_eq(l1, l2))
      %place.eq(p1, p2, Bo.then.l(Lk.Place.is_eq(p1, p2), y0 => t3, h)) : {p == Ob.Part.ctor{_, f2, l2} : Ob.Part}
      %Q.eq.of(f1, f2, Bo.then.l(U32.is_eq(f1, f2), y0 => U32.is_eq(l1, l2), Bo.then.r(Lk.Place.is_eq(p1, p2), y0 => t3, h))) : {p == Ob.Part.ctor{p1, _, l2} : Ob.Part}
      %Q.eq.of(l1, l2, Bo.then.r(U32.is_eq(f1, f2), y0 => U32.is_eq(l1, l2), Bo.then.r(Lk.Place.is_eq(p1, p2), y0 => t3, h))) : {p == Ob.Part.ctor{p1, f1, _} : Ob.Part}
      {==}
    case Ob.Part.ctor{_, _, _} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.ctor{_, _, _} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{+a1, +b1, +c1, +d1, +e1, +f1, +g1, +h1} Ob.Part.eight{+a2, +b2, +c2, +d2, +e2, +f2, +g2, +h2}:
      -t8 = Te.and.of2(g1, g2, h1, h2)
      +t7 = Te.and.of2(e1, e2, f1, f2)
      +t6 = Te.and.of2(c1, c2, d1, d2)
      +t5 = Te.and.of2(a1, a2, b1, b2)
      -t4: Ob.Part = Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}
      +hl = K.and.l(Bool.and(t5, t6), Bool.and(t7, t8), h)
      +hr = K.and.r(Bool.and(t5, t6), Bool.and(t7, t8), h)
      +hab = K.and.l(t5, t6, hl)
      +hcd = K.and.r(t5, t6, hl)
      +hef = K.and.l(t7, t8, hr)
      +hgh = K.and.r(t7, t8, hr)
      +qa = Q.eq.of(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab))
      +qb = Q.eq.of(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab))
      +qc = Q.eq.of(c1, c2, K.and.l(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd))
      +qd = Q.eq.of(d1, d2, K.and.r(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd))
      +qe = Q.eq.of(e1, e2, K.and.l(U32.is_eq(e1, e2), U32.is_eq(f1, f2), hef))
      +qf = Q.eq.of(f1, f2, K.and.r(U32.is_eq(e1, e2), U32.is_eq(f1, f2), hef))
      +qg = Q.eq.of(g1, g2, K.and.l(U32.is_eq(g1, g2), U32.is_eq(h1, h2), hgh))
      +qh = Q.eq.of(h1, h2, K.and.r(U32.is_eq(g1, g2), U32.is_eq(h1, h2), hgh))
      %qa : {t4 == Ob.Part.eight{_, b2, c2, d2, e2, f2, g2, h2} : Ob.Part}
      %qb : {t4 == Ob.Part.eight{a1, _, c2, d2, e2, f2, g2, h2} : Ob.Part}
      %qc : {t4 == Ob.Part.eight{a1, b1, _, d2, e2, f2, g2, h2} : Ob.Part}
      %qd : {t4 == Ob.Part.eight{a1, b1, c1, _, e2, f2, g2, h2} : Ob.Part}
      %qe : {t4 == Ob.Part.eight{a1, b1, c1, d1, _, f2, g2, h2} : Ob.Part}
      %qf : {t4 == Ob.Part.eight{a1, b1, c1, d1, e1, _, g2, h2} : Ob.Part}
      %qg : {t4 == Ob.Part.eight{a1, b1, c1, d1, e1, f1, _, h2} : Ob.Part}
      %qh : {t4 == Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, _} : Ob.Part}
      {==}
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.eight{_, _, _, _, _, _, _, _} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{_, _, _, _} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.half{+a1, +b1, +c1, +d1} Ob.Part.half{+a2, +b2, +c2, +d2}:
      -t9: Ob.Part = Ob.Part.half{a1, b1, c1, d1}
      +hab2 = K.and.l(Te.and.of2(a1, a2, b1, b2), Te.and.of2(c1, c2, d1, d2), h)
      +hcd2 = K.and.r(Te.and.of2(a1, a2, b1, b2), Te.and.of2(c1, c2, d1, d2), h)
      +qa2 = Q.eq.of(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab2))
      +qb2 = Q.eq.of(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab2))
      +qc2 = Q.eq.of(c1, c2, K.and.l(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd2))
      +qd2 = Q.eq.of(d1, d2, K.and.r(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd2))
      %qa2 : {t9 == Ob.Part.half{_, b2, c2, d2} : Ob.Part}
      %qb2 : {t9 == Ob.Part.half{a1, _, c2, d2} : Ob.Part}
      %qc2 : {t9 == Ob.Part.half{a1, b1, _, d2} : Ob.Part}
      %qd2 : {t9 == Ob.Part.half{a1, b1, c1, _} : Ob.Part}
      {==}
    case Ob.Part.half{_, _, _, _} Ob.Part.pair{_, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.four{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.byte{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.two{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.three{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.fn{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.fn_low{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.kind{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.kind_low{_}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.ctor{_, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.eight{_, _, _, _, _, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{_, _} Ob.Part.half{_, _, _, _}:
      K.ff({p == q : Ob.Part}, h)
    case Ob.Part.pair{+a1, +b1} Ob.Part.pair{+a2, +b2}:
      +qa3 = Q.eq.of(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), h))
      +qb3 = Q.eq.of(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), h))
      %qa3 : {Ob.Part.pair{a1, b1} == Ob.Part.pair{_, b2} : Ob.Part}
      %qb3 : {Ob.Part.pair{a1, b1} == Ob.Part.pair{a1, _} : Ob.Part}
      {==}

def parts.eq(ps: Ps(), qs: Ps(), +h: K.Yes(Lk.Parts.are_eq(ps, qs))) -> {ps == qs : Ps()}:
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.four{+w2}, +s}:
      %Q.eq.of(w1, w2, Bo.then.l(U32.is_eq(w1, w2), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.four{_}, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(U32.is_eq(w1, w2), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.four{w1}, _} : Ps()}
      {==}
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.byte{_}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.two{_}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.three{_}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.fn{_, _, _}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.fn_low{_, _, _}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.kind{_}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.kind_low{_}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.ctor{_, _, _}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.half{_, _, _, _}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{_}, _} Con{Ob.Part.pair{_, _}, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.byte{+b1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.byte{b1}, q, Bo.then.l(Lk.Part.is_eq(Ob.Part.byte{b1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(Ob.Part.byte{b1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.byte{b1}, _} : Ps()}
      {==}
    case Con{Ob.Part.two{+x1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.two{x1}, q, Bo.then.l(Lk.Part.is_eq(Ob.Part.two{x1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(Ob.Part.two{x1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.two{x1}, _} : Ps()}
      {==}
    case Con{Ob.Part.three{+x1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.three{x1}, q, Bo.then.l(Lk.Part.is_eq(Ob.Part.three{x1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(Ob.Part.three{x1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.three{x1}, _} : Ps()}
      {==}
    case Con{Ob.Part.fn{+s1, +p1, +u1}, +r} Con{+q, +s}:
      +t1: Ob.Part = Ob.Part.fn{s1, p1, u1}
      %part.eq(t1, q, Bo.then.l(Lk.Part.is_eq(t1, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(t1, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{t1, _} : Ps()}
      {==}
    case Con{Ob.Part.fn_low{+s1, +p1, +u1}, +r} Con{+q, +s}:
      +t2: Ob.Part = Ob.Part.fn_low{s1, p1, u1}
      %part.eq(t2, q, Bo.then.l(Lk.Part.is_eq(t2, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(t2, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{t2, _} : Ps()}
      {==}
    case Con{Ob.Part.kind{+p1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.kind{p1}, q, Bo.then.l(Lk.Part.is_eq(Ob.Part.kind{p1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(Ob.Part.kind{p1}, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.kind{p1}, _} : Ps()}
      {==}
    case Con{Ob.Part.kind_low{+p1}, +r} Con{+q, +s}:
      +t3: Ob.Part = Ob.Part.kind_low{p1}
      %part.eq(t3, q, Bo.then.l(Lk.Part.is_eq(t3, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(t3, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{t3, _} : Ps()}
      {==}
    case Con{Ob.Part.ctor{+p1, +f1, +l1}, +r} Con{+q, +s}:
      +t4: Ob.Part = Ob.Part.ctor{p1, f1, l1}
      %part.eq(t4, q, Bo.then.l(Lk.Part.is_eq(t4, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(t4, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{t4, _} : Ps()}
      {==}
    case Con{Ob.Part.eight{+a1, +b1, +c1, +d1, +e1, +f1, +g1, +h1}, +r} Con{+q, +s}:
      +t5: Ob.Part = Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}
      %part.eq(t5, q, Bo.then.l(Lk.Part.is_eq(t5, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(t5, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{t5, _} : Ps()}
      {==}
    case Con{Ob.Part.half{+a1, +b1, +c1, +d1}, +r} Con{+q, +s}:
      +t6: Ob.Part = Ob.Part.half{a1, b1, c1, d1}
      %part.eq(t6, q, Bo.then.l(Lk.Part.is_eq(t6, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(t6, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{t6, _} : Ps()}
      {==}
    case Con{Ob.Part.pair{+a1, +b1}, +r} Con{+q, +s}:
      +t7: Ob.Part = Ob.Part.pair{a1, b1}
      %part.eq(t7, q, Bo.then.l(Lk.Part.is_eq(t7, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, Bo.then.r(Lk.Part.is_eq(t7, q), y0 => Lk.Parts.are_eq(r, s), h)) : {ps == Con{t7, _} : Ps()}
      {==}
    case Con{Ob.Part.four{_}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.byte{_}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.two{_}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.three{_}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.fn{_, _, _}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.fn_low{_, _, _}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.kind{_}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.kind_low{_}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.ctor{_, _, _}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.half{_, _, _, _}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.pair{_, _}, _} Nil{}:
      K.ff({ps == qs : Ps()}, h)

# FACT: bodies that the linker finds equal are equal
def body.eq(b: Ob.Body, c: Ob.Body, +h: K.Yes(Lk.Body.is_eq(b, c))) -> {b == c : Ob.Body}:
  match b c:
    case Ob.Body{+t, +m, +ps} Ob.Body{+s, +n, +qs}:
      -t2 = Lk.Parts.are_eq(ps, qs)
      -t1 = Sd.Bool.then(U32.is_eq(t, s), y => t2)
      +g = {Bo.then.r(Nat.is_eq(m, n), y0 => t1, h) : {t1 == True{} : Bool}}
      %K.eq.nat(m, n, Bo.then.l(Nat.is_eq(m, n), y0 => t1, h)) : {b == Ob.Body{s, _, qs} : Ob.Body}
      %Q.eq.of(t, s, Bo.then.l(U32.is_eq(t, s), y0 => t2, g)) : {b == Ob.Body{_, m, qs} : Ob.Body}
      %parts.eq(ps, qs, Bo.then.r(U32.is_eq(t, s), y0 => t2, g)) : {b == Ob.Body{t, m, _} : Ob.Body}
      {==}

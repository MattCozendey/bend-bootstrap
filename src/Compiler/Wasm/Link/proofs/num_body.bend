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
import ../../../../Shared/proofs/u32.bend as U321

def Ps() -> Data:
  List<&2, Ob.Part>

def place.eq(p: Ob.Place, q: Ob.Place, h: {Lk.Place.is_eq(p, q) == True{} : Bool}) -> {p == q : Ob.Place}:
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

# the words of two Part.eight that Lk.Eight.is_eq finds the same are the same
def eight.eq(+a1: U32, +b1: U32, +c1: U32, +d1: U32, +e1: U32, +f1: U32, +g1: U32, +h1: U32, +a2: U32, +b2: U32, +c2: U32, +d2: U32, +e2: U32, +f2: U32, +g2: U32, +h2: U32, +h: {Lk.Eight.is_eq(a1, b1, c1, d1, e1, f1, g1, h1, a2, b2, c2, d2, e2, f2, g2, h2) == True{} : Bool}) -> {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a2, b2, c2, d2, e2, f2, g2, h2} : Ob.Part}:
  +hl = K.and.l(Bool.and(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2))), Bool.and(Bool.and(U32.is_eq(e1, e2), U32.is_eq(f1, f2)), Bool.and(U32.is_eq(g1, g2), U32.is_eq(h1, h2))), h)
  +hr = K.and.r(Bool.and(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2))), Bool.and(Bool.and(U32.is_eq(e1, e2), U32.is_eq(f1, f2)), Bool.and(U32.is_eq(g1, g2), U32.is_eq(h1, h2))), h)
  +hab = K.and.l(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), hl)
  +hcd = K.and.r(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), hl)
  +hef = K.and.l(Bool.and(U32.is_eq(e1, e2), U32.is_eq(f1, f2)), Bool.and(U32.is_eq(g1, g2), U32.is_eq(h1, h2)), hr)
  +hgh = K.and.r(Bool.and(U32.is_eq(e1, e2), U32.is_eq(f1, f2)), Bool.and(U32.is_eq(g1, g2), U32.is_eq(h1, h2)), hr)
  +qa = U321.u32.eq(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab))
  +qb = U321.u32.eq(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab))
  +qc = U321.u32.eq(c1, c2, K.and.l(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd))
  +qd = U321.u32.eq(d1, d2, K.and.r(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd))
  +qe = U321.u32.eq(e1, e2, K.and.l(U32.is_eq(e1, e2), U32.is_eq(f1, f2), hef))
  +qf = U321.u32.eq(f1, f2, K.and.r(U32.is_eq(e1, e2), U32.is_eq(f1, f2), hef))
  +qg = U321.u32.eq(g1, g2, K.and.l(U32.is_eq(g1, g2), U32.is_eq(h1, h2), hgh))
  +qh = U321.u32.eq(h1, h2, K.and.r(U32.is_eq(g1, g2), U32.is_eq(h1, h2), hgh))
  %qa : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{_, b2, c2, d2, e2, f2, g2, h2} : Ob.Part}
  %qb : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, _, c2, d2, e2, f2, g2, h2} : Ob.Part}
  %qc : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, _, d2, e2, f2, g2, h2} : Ob.Part}
  %qd : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, _, e2, f2, g2, h2} : Ob.Part}
  %qe : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, _, f2, g2, h2} : Ob.Part}
  %qf : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, e1, _, g2, h2} : Ob.Part}
  %qg : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, e1, f1, _, h2} : Ob.Part}
  %qh : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, _} : Ob.Part}
  {==}

# the words of two Part.half and of two Part.pair that Lk finds the same are the same
def half.eq(+a1: U32, +b1: U32, +c1: U32, +d1: U32, +a2: U32, +b2: U32, +c2: U32, +d2: U32, +h: {Lk.Half.is_eq(a1, b1, c1, d1, a2, b2, c2, d2) == True{} : Bool}) -> {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a2, b2, c2, d2} : Ob.Part}:
  +hab = K.and.l(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), h)
  +hcd = K.and.r(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), h)
  +qa = U321.u32.eq(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab))
  +qb = U321.u32.eq(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab))
  +qc = U321.u32.eq(c1, c2, K.and.l(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd))
  +qd = U321.u32.eq(d1, d2, K.and.r(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd))
  %qa : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{_, b2, c2, d2} : Ob.Part}
  %qb : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a1, _, c2, d2} : Ob.Part}
  %qc : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a1, b1, _, d2} : Ob.Part}
  %qd : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a1, b1, c1, _} : Ob.Part}
  {==}

def pair.eq(+a1: U32, +b1: U32, +a2: U32, +b2: U32, +h: {Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)) == True{} : Bool}) -> {Ob.Part.pair{a1, b1} == Ob.Part.pair{a2, b2} : Ob.Part}:
  +qa = U321.u32.eq(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), h))
  +qb = U321.u32.eq(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), h))
  %qa : {Ob.Part.pair{a1, b1} == Ob.Part.pair{_, b2} : Ob.Part}
  %qb : {Ob.Part.pair{a1, b1} == Ob.Part.pair{a1, _} : Ob.Part}
  {==}

def part.eq(p: Ob.Part, q: Ob.Part, +h: {Lk.Part.is_eq(p, q) == True{} : Bool}) -> {p == q : Ob.Part}:
  match p q:
    case Ob.Part.four{+w1} Ob.Part.four{+w2}:
      %U321.u32.eq(w1, w2, h) : {p == Ob.Part.four{_} : Ob.Part}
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
      %U321.u32.eq(b1, b2, h) : {p == Ob.Part.byte{_} : Ob.Part}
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
      %U321.u32.eq(x1, x2, h) : {p == Ob.Part.two{_} : Ob.Part}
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
      %U321.u32.eq(x1, x2, h) : {p == Ob.Part.three{_} : Ob.Part}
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
      %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h)) : {p == Ob.Part.fn{s2, _, u2} : Ob.Part}
      %F.side.eq(s1, s2, F.first(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {p == Ob.Part.fn{_, p1, u2} : Ob.Part}
      %K.eq.nat(u1, u2, F.second(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {p == Ob.Part.fn{s1, p1, _} : Ob.Part}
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
      %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h)) : {p == Ob.Part.fn_low{s2, _, u2} : Ob.Part}
      %F.side.eq(s1, s2, F.first(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {p == Ob.Part.fn_low{_, p1, u2} : Ob.Part}
      %K.eq.nat(u1, u2, F.second(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {p == Ob.Part.fn_low{s1, p1, _} : Ob.Part}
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
      %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), x => U32.is_eq(l1, l2)), h)) : {p == Ob.Part.ctor{_, f2, l2} : Ob.Part}
      %U321.u32.eq(f1, f2, F.first(U32.is_eq(f1, f2), U32.is_eq(l1, l2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), x => U32.is_eq(l1, l2)), h))) : {p == Ob.Part.ctor{p1, _, l2} : Ob.Part}
      %U321.u32.eq(l1, l2, F.second(U32.is_eq(f1, f2), U32.is_eq(l1, l2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), x => U32.is_eq(l1, l2)), h))) : {p == Ob.Part.ctor{p1, f1, _} : Ob.Part}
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
      eight.eq(a1, b1, c1, d1, e1, f1, g1, h1, a2, b2, c2, d2, e2, f2, g2, h2, h)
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
      half.eq(a1, b1, c1, d1, a2, b2, c2, d2, h)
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
      pair.eq(a1, b1, a2, b2, h)

def parts.eq(ps: Ps(), qs: Ps(), +h: {Lk.Parts.are_eq(ps, qs) == True{} : Bool}) -> {ps == qs : Ps()}:
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({ps == qs : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.four{+w2}, +s}:
      %U321.u32.eq(w1, w2, F.first(U32.is_eq(w1, w2), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.four{_}, s} : Ps()}
      %parts.eq(r, s, F.second(U32.is_eq(w1, w2), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.four{w1}, _} : Ps()}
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
      %part.eq(Ob.Part.byte{b1}, q, F.first(Lk.Part.is_eq(Ob.Part.byte{b1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.byte{b1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.byte{b1}, _} : Ps()}
      {==}
    case Con{Ob.Part.two{+x1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.two{x1}, q, F.first(Lk.Part.is_eq(Ob.Part.two{x1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.two{x1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.two{x1}, _} : Ps()}
      {==}
    case Con{Ob.Part.three{+x1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.three{x1}, q, F.first(Lk.Part.is_eq(Ob.Part.three{x1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.three{x1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.three{x1}, _} : Ps()}
      {==}
    case Con{Ob.Part.fn{+s1, +p1, +u1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.fn{s1, p1, u1}, q, F.first(Lk.Part.is_eq(Ob.Part.fn{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.fn{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.fn{s1, p1, u1}, _} : Ps()}
      {==}
    case Con{Ob.Part.fn_low{+s1, +p1, +u1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.fn_low{s1, p1, u1}, q, F.first(Lk.Part.is_eq(Ob.Part.fn_low{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.fn_low{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.fn_low{s1, p1, u1}, _} : Ps()}
      {==}
    case Con{Ob.Part.kind{+p1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.kind{p1}, q, F.first(Lk.Part.is_eq(Ob.Part.kind{p1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.kind{p1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.kind{p1}, _} : Ps()}
      {==}
    case Con{Ob.Part.kind_low{+p1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.kind_low{p1}, q, F.first(Lk.Part.is_eq(Ob.Part.kind_low{p1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.kind_low{p1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.kind_low{p1}, _} : Ps()}
      {==}
    case Con{Ob.Part.ctor{+p1, +f1, +l1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.ctor{p1, f1, l1}, q, F.first(Lk.Part.is_eq(Ob.Part.ctor{p1, f1, l1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.ctor{p1, f1, l1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.ctor{p1, f1, l1}, _} : Ps()}
      {==}
    case Con{Ob.Part.eight{+a1, +b1, +c1, +d1, +e1, +f1, +g1, +h1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}, q, F.first(Lk.Part.is_eq(Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}, _} : Ps()}
      {==}
    case Con{Ob.Part.half{+a1, +b1, +c1, +d1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.half{a1, b1, c1, d1}, q, F.first(Lk.Part.is_eq(Ob.Part.half{a1, b1, c1, d1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.half{a1, b1, c1, d1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.half{a1, b1, c1, d1}, _} : Ps()}
      {==}
    case Con{Ob.Part.pair{+a1, +b1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.pair{a1, b1}, q, F.first(Lk.Part.is_eq(Ob.Part.pair{a1, b1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.pair{a1, b1}, q), Lk.Parts.are_eq(r, s), h)) : {ps == Con{Ob.Part.pair{a1, b1}, _} : Ps()}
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
def body.eq(b: Ob.Body, c: Ob.Body, +h: {Lk.Body.is_eq(b, c) == True{} : Bool}) -> {b == c : Ob.Body}:
  match b c:
    case Ob.Body{+t, +m, +ps} Ob.Body{+s, +n, +qs}:
      +g = {F.second(Nat.is_eq(m, n), Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)), h) : {Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)) == True{} : Bool}}
      %K.eq.nat(m, n, F.first(Nat.is_eq(m, n), Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)), h)) : {b == Ob.Body{s, _, qs} : Ob.Body}
      %U321.u32.eq(t, s, F.first(U32.is_eq(t, s), Lk.Parts.are_eq(ps, qs), g)) : {b == Ob.Body{_, m, qs} : Ob.Body}
      %parts.eq(ps, qs, F.second(U32.is_eq(t, s), Lk.Parts.are_eq(ps, qs), g)) : {b == Ob.Body{t, m, _} : Ob.Body}
      {==}

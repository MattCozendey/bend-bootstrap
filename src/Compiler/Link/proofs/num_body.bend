# Link: bodies that are equal
# ===========================
#
# The linker leaves a function in its page when its home has the same body at its number. The
# test for this (Lk.Body.is_eq) is an equality. A script wrote the cases of the parts

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/frag.bend as Fr
import ../impl.bend as Lk
import ./num_func.bend as F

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
    case Ob.Place.here{} Ob.Place.lo{b}:
      K.ff({Ob.Place.here{} == Ob.Place.lo{b} : Ob.Place}, h)
    case Ob.Place.here{} Ob.Place.hi{b}:
      K.ff({Ob.Place.here{} == Ob.Place.hi{b} : Ob.Place}, h)
    case Ob.Place.lo{a} Ob.Place.here{}:
      K.ff({Ob.Place.lo{a} == Ob.Place.here{} : Ob.Place}, h)
    case Ob.Place.lo{a} Ob.Place.hi{b}:
      K.ff({Ob.Place.lo{a} == Ob.Place.hi{b} : Ob.Place}, h)
    case Ob.Place.hi{a} Ob.Place.here{}:
      K.ff({Ob.Place.hi{a} == Ob.Place.here{} : Ob.Place}, h)
    case Ob.Place.hi{a} Ob.Place.lo{b}:
      K.ff({Ob.Place.hi{a} == Ob.Place.lo{b} : Ob.Place}, h)

def part.eq(p: Ob.Part, q: Ob.Part, +h: {Lk.Part.is_eq(p, q) == True{} : Bool}) -> {p == q : Ob.Part}:
  match p q:
    case Ob.Part.four{+w1} Ob.Part.four{+w2}:
      %Fr.u32.eq(w1, w2, h) : {Ob.Part.four{w1} == Ob.Part.four{_} : Ob.Part}
      {==}
    case Ob.Part.four{+w1} Ob.Part.byte{+b2}:
      K.ff({Ob.Part.four{w1} == Ob.Part.byte{b2} : Ob.Part}, h)
    case Ob.Part.four{+w1} Ob.Part.fn{+s2, +p2, +u2}:
      K.ff({Ob.Part.four{w1} == Ob.Part.fn{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.four{+w1} Ob.Part.fn_low{+s2, +p2, +u2}:
      K.ff({Ob.Part.four{w1} == Ob.Part.fn_low{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.four{+w1} Ob.Part.kind{+p2}:
      K.ff({Ob.Part.four{w1} == Ob.Part.kind{p2} : Ob.Part}, h)
    case Ob.Part.four{+w1} Ob.Part.kind_low{+p2}:
      K.ff({Ob.Part.four{w1} == Ob.Part.kind_low{p2} : Ob.Part}, h)
    case Ob.Part.four{+w1} Ob.Part.ctor{+p2, +f2, +l2}:
      K.ff({Ob.Part.four{w1} == Ob.Part.ctor{p2, f2, l2} : Ob.Part}, h)
    case Ob.Part.byte{+b1} Ob.Part.four{+w2}:
      K.ff({Ob.Part.byte{b1} == Ob.Part.four{w2} : Ob.Part}, h)
    case Ob.Part.byte{+b1} Ob.Part.byte{+b2}:
      %Fr.u32.eq(b1, b2, h) : {Ob.Part.byte{b1} == Ob.Part.byte{_} : Ob.Part}
      {==}
    case Ob.Part.byte{+b1} Ob.Part.fn{+s2, +p2, +u2}:
      K.ff({Ob.Part.byte{b1} == Ob.Part.fn{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.byte{+b1} Ob.Part.fn_low{+s2, +p2, +u2}:
      K.ff({Ob.Part.byte{b1} == Ob.Part.fn_low{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.byte{+b1} Ob.Part.kind{+p2}:
      K.ff({Ob.Part.byte{b1} == Ob.Part.kind{p2} : Ob.Part}, h)
    case Ob.Part.byte{+b1} Ob.Part.kind_low{+p2}:
      K.ff({Ob.Part.byte{b1} == Ob.Part.kind_low{p2} : Ob.Part}, h)
    case Ob.Part.byte{+b1} Ob.Part.ctor{+p2, +f2, +l2}:
      K.ff({Ob.Part.byte{b1} == Ob.Part.ctor{p2, f2, l2} : Ob.Part}, h)
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.four{+w2}:
      K.ff({Ob.Part.fn{s1, p1, u1} == Ob.Part.four{w2} : Ob.Part}, h)
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.byte{+b2}:
      K.ff({Ob.Part.fn{s1, p1, u1} == Ob.Part.byte{b2} : Ob.Part}, h)
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.fn{+s2, +p2, +u2}:
      %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h)) : {Ob.Part.fn{s1, p1, u1} == Ob.Part.fn{s2, _, u2} : Ob.Part}
      %F.side.eq(s1, s2, F.first(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {Ob.Part.fn{s1, p1, u1} == Ob.Part.fn{_, p1, u2} : Ob.Part}
      %K.eq.nat(u1, u2, F.second(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {Ob.Part.fn{s1, p1, u1} == Ob.Part.fn{s1, p1, _} : Ob.Part}
      {==}
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.fn_low{+s2, +p2, +u2}:
      K.ff({Ob.Part.fn{s1, p1, u1} == Ob.Part.fn_low{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.kind{+p2}:
      K.ff({Ob.Part.fn{s1, p1, u1} == Ob.Part.kind{p2} : Ob.Part}, h)
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.kind_low{+p2}:
      K.ff({Ob.Part.fn{s1, p1, u1} == Ob.Part.kind_low{p2} : Ob.Part}, h)
    case Ob.Part.fn{+s1, +p1, +u1} Ob.Part.ctor{+p2, +f2, +l2}:
      K.ff({Ob.Part.fn{s1, p1, u1} == Ob.Part.ctor{p2, f2, l2} : Ob.Part}, h)
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.four{+w2}:
      K.ff({Ob.Part.fn_low{s1, p1, u1} == Ob.Part.four{w2} : Ob.Part}, h)
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.byte{+b2}:
      K.ff({Ob.Part.fn_low{s1, p1, u1} == Ob.Part.byte{b2} : Ob.Part}, h)
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.fn{+s2, +p2, +u2}:
      K.ff({Ob.Part.fn_low{s1, p1, u1} == Ob.Part.fn{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.fn_low{+s2, +p2, +u2}:
      %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h)) : {Ob.Part.fn_low{s1, p1, u1} == Ob.Part.fn_low{s2, _, u2} : Ob.Part}
      %F.side.eq(s1, s2, F.first(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {Ob.Part.fn_low{s1, p1, u1} == Ob.Part.fn_low{_, p1, u2} : Ob.Part}
      %K.eq.nat(u1, u2, F.second(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), x => Nat.is_eq(u1, u2)), h))) : {Ob.Part.fn_low{s1, p1, u1} == Ob.Part.fn_low{s1, p1, _} : Ob.Part}
      {==}
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.kind{+p2}:
      K.ff({Ob.Part.fn_low{s1, p1, u1} == Ob.Part.kind{p2} : Ob.Part}, h)
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.kind_low{+p2}:
      K.ff({Ob.Part.fn_low{s1, p1, u1} == Ob.Part.kind_low{p2} : Ob.Part}, h)
    case Ob.Part.fn_low{+s1, +p1, +u1} Ob.Part.ctor{+p2, +f2, +l2}:
      K.ff({Ob.Part.fn_low{s1, p1, u1} == Ob.Part.ctor{p2, f2, l2} : Ob.Part}, h)
    case Ob.Part.kind{+p1} Ob.Part.four{+w2}:
      K.ff({Ob.Part.kind{p1} == Ob.Part.four{w2} : Ob.Part}, h)
    case Ob.Part.kind{+p1} Ob.Part.byte{+b2}:
      K.ff({Ob.Part.kind{p1} == Ob.Part.byte{b2} : Ob.Part}, h)
    case Ob.Part.kind{+p1} Ob.Part.fn{+s2, +p2, +u2}:
      K.ff({Ob.Part.kind{p1} == Ob.Part.fn{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.kind{+p1} Ob.Part.fn_low{+s2, +p2, +u2}:
      K.ff({Ob.Part.kind{p1} == Ob.Part.fn_low{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.kind{+p1} Ob.Part.kind{+p2}:
      %place.eq(p1, p2, h) : {Ob.Part.kind{p1} == Ob.Part.kind{_} : Ob.Part}
      {==}
    case Ob.Part.kind{+p1} Ob.Part.kind_low{+p2}:
      K.ff({Ob.Part.kind{p1} == Ob.Part.kind_low{p2} : Ob.Part}, h)
    case Ob.Part.kind{+p1} Ob.Part.ctor{+p2, +f2, +l2}:
      K.ff({Ob.Part.kind{p1} == Ob.Part.ctor{p2, f2, l2} : Ob.Part}, h)
    case Ob.Part.kind_low{+p1} Ob.Part.four{+w2}:
      K.ff({Ob.Part.kind_low{p1} == Ob.Part.four{w2} : Ob.Part}, h)
    case Ob.Part.kind_low{+p1} Ob.Part.byte{+b2}:
      K.ff({Ob.Part.kind_low{p1} == Ob.Part.byte{b2} : Ob.Part}, h)
    case Ob.Part.kind_low{+p1} Ob.Part.fn{+s2, +p2, +u2}:
      K.ff({Ob.Part.kind_low{p1} == Ob.Part.fn{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.kind_low{+p1} Ob.Part.fn_low{+s2, +p2, +u2}:
      K.ff({Ob.Part.kind_low{p1} == Ob.Part.fn_low{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.kind_low{+p1} Ob.Part.kind{+p2}:
      K.ff({Ob.Part.kind_low{p1} == Ob.Part.kind{p2} : Ob.Part}, h)
    case Ob.Part.kind_low{+p1} Ob.Part.kind_low{+p2}:
      %place.eq(p1, p2, h) : {Ob.Part.kind_low{p1} == Ob.Part.kind_low{_} : Ob.Part}
      {==}
    case Ob.Part.kind_low{+p1} Ob.Part.ctor{+p2, +f2, +l2}:
      K.ff({Ob.Part.kind_low{p1} == Ob.Part.ctor{p2, f2, l2} : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.four{+w2}:
      K.ff({Ob.Part.ctor{p1, f1, l1} == Ob.Part.four{w2} : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.byte{+b2}:
      K.ff({Ob.Part.ctor{p1, f1, l1} == Ob.Part.byte{b2} : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.fn{+s2, +p2, +u2}:
      K.ff({Ob.Part.ctor{p1, f1, l1} == Ob.Part.fn{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.fn_low{+s2, +p2, +u2}:
      K.ff({Ob.Part.ctor{p1, f1, l1} == Ob.Part.fn_low{s2, p2, u2} : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.kind{+p2}:
      K.ff({Ob.Part.ctor{p1, f1, l1} == Ob.Part.kind{p2} : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.kind_low{+p2}:
      K.ff({Ob.Part.ctor{p1, f1, l1} == Ob.Part.kind_low{p2} : Ob.Part}, h)
    case Ob.Part.ctor{+p1, +f1, +l1} Ob.Part.ctor{+p2, +f2, +l2}:
      %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), x => U32.is_eq(l1, l2)), h)) : {Ob.Part.ctor{p1, f1, l1} == Ob.Part.ctor{_, f2, l2} : Ob.Part}
      %Fr.u32.eq(f1, f2, F.first(U32.is_eq(f1, f2), U32.is_eq(l1, l2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), x => U32.is_eq(l1, l2)), h))) : {Ob.Part.ctor{p1, f1, l1} == Ob.Part.ctor{p1, _, l2} : Ob.Part}
      %Fr.u32.eq(l1, l2, F.second(U32.is_eq(f1, f2), U32.is_eq(l1, l2), F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), x => U32.is_eq(l1, l2)), h))) : {Ob.Part.ctor{p1, f1, l1} == Ob.Part.ctor{p1, f1, _} : Ob.Part}
      {==}

def parts.eq(ps: Ps(), qs: Ps(), +h: {Lk.Parts.are_eq(ps, qs) == True{} : Bool}) -> {ps == qs : Ps()}:
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+q, +s}:
      K.ff({Nil{} == Con{q, s} : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.four{+w2}, +s}:
      %Fr.u32.eq(w1, w2, F.first(U32.is_eq(w1, w2), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.four{w1}, r} == Con{Ob.Part.four{_}, s} : Ps()}
      %parts.eq(r, s, F.second(U32.is_eq(w1, w2), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.four{w1}, r} == Con{Ob.Part.four{w1}, _} : Ps()}
      {==}
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.byte{+b2}, +s}:
      K.ff({Con{Ob.Part.four{w1}, r} == Con{Ob.Part.byte{b2}, s} : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.fn{+s2, +p2, +u2}, +s}:
      K.ff({Con{Ob.Part.four{w1}, r} == Con{Ob.Part.fn{s2, p2, u2}, s} : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.fn_low{+s2, +p2, +u2}, +s}:
      K.ff({Con{Ob.Part.four{w1}, r} == Con{Ob.Part.fn_low{s2, p2, u2}, s} : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.kind{+p2}, +s}:
      K.ff({Con{Ob.Part.four{w1}, r} == Con{Ob.Part.kind{p2}, s} : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.kind_low{+p2}, +s}:
      K.ff({Con{Ob.Part.four{w1}, r} == Con{Ob.Part.kind_low{p2}, s} : Ps()}, h)
    case Con{Ob.Part.four{+w1}, +r} Con{Ob.Part.ctor{+p2, +f2, +l2}, +s}:
      K.ff({Con{Ob.Part.four{w1}, r} == Con{Ob.Part.ctor{p2, f2, l2}, s} : Ps()}, h)
    case Con{Ob.Part.byte{+b1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.byte{b1}, q, F.first(Lk.Part.is_eq(Ob.Part.byte{b1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.byte{b1}, r} == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.byte{b1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.byte{b1}, r} == Con{Ob.Part.byte{b1}, _} : Ps()}
      {==}
    case Con{Ob.Part.fn{+s1, +p1, +u1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.fn{s1, p1, u1}, q, F.first(Lk.Part.is_eq(Ob.Part.fn{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.fn{s1, p1, u1}, r} == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.fn{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.fn{s1, p1, u1}, r} == Con{Ob.Part.fn{s1, p1, u1}, _} : Ps()}
      {==}
    case Con{Ob.Part.fn_low{+s1, +p1, +u1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.fn_low{s1, p1, u1}, q, F.first(Lk.Part.is_eq(Ob.Part.fn_low{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.fn_low{s1, p1, u1}, r} == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.fn_low{s1, p1, u1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.fn_low{s1, p1, u1}, r} == Con{Ob.Part.fn_low{s1, p1, u1}, _} : Ps()}
      {==}
    case Con{Ob.Part.kind{+p1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.kind{p1}, q, F.first(Lk.Part.is_eq(Ob.Part.kind{p1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.kind{p1}, r} == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.kind{p1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.kind{p1}, r} == Con{Ob.Part.kind{p1}, _} : Ps()}
      {==}
    case Con{Ob.Part.kind_low{+p1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.kind_low{p1}, q, F.first(Lk.Part.is_eq(Ob.Part.kind_low{p1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.kind_low{p1}, r} == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.kind_low{p1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.kind_low{p1}, r} == Con{Ob.Part.kind_low{p1}, _} : Ps()}
      {==}
    case Con{Ob.Part.ctor{+p1, +f1, +l1}, +r} Con{+q, +s}:
      %part.eq(Ob.Part.ctor{p1, f1, l1}, q, F.first(Lk.Part.is_eq(Ob.Part.ctor{p1, f1, l1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.ctor{p1, f1, l1}, r} == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(Ob.Part.ctor{p1, f1, l1}, q), Lk.Parts.are_eq(r, s), h)) : {Con{Ob.Part.ctor{p1, f1, l1}, r} == Con{Ob.Part.ctor{p1, f1, l1}, _} : Ps()}
      {==}
    case Con{Ob.Part.four{+w1}, +r} Nil{}:
      K.ff({Con{Ob.Part.four{w1}, r} == Nil{} : Ps()}, h)
    case Con{Ob.Part.byte{+b1}, +r} Nil{}:
      K.ff({Con{Ob.Part.byte{b1}, r} == Nil{} : Ps()}, h)
    case Con{Ob.Part.fn{+s1, +p1, +u1}, +r} Nil{}:
      K.ff({Con{Ob.Part.fn{s1, p1, u1}, r} == Nil{} : Ps()}, h)
    case Con{Ob.Part.fn_low{+s1, +p1, +u1}, +r} Nil{}:
      K.ff({Con{Ob.Part.fn_low{s1, p1, u1}, r} == Nil{} : Ps()}, h)
    case Con{Ob.Part.kind{+p1}, +r} Nil{}:
      K.ff({Con{Ob.Part.kind{p1}, r} == Nil{} : Ps()}, h)
    case Con{Ob.Part.kind_low{+p1}, +r} Nil{}:
      K.ff({Con{Ob.Part.kind_low{p1}, r} == Nil{} : Ps()}, h)
    case Con{Ob.Part.ctor{+p1, +f1, +l1}, +r} Nil{}:
      K.ff({Con{Ob.Part.ctor{p1, f1, l1}, r} == Nil{} : Ps()}, h)

# FACT: bodies that the linker finds equal are equal
def body.eq(b: Ob.Body, c: Ob.Body, +h: {Lk.Body.is_eq(b, c) == True{} : Bool}) -> {b == c : Ob.Body}:
  match b c:
    case Ob.Body{+t, +m, +ps} Ob.Body{+s, +n, +qs}:
      +g = {F.second(Nat.is_eq(m, n), Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)), h) : {Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)) == True{} : Bool}}
      %K.eq.nat(m, n, F.first(Nat.is_eq(m, n), Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)), h)) : {Ob.Body{t, m, ps} == Ob.Body{s, _, qs} : Ob.Body}
      %Fr.u32.eq(t, s, F.first(U32.is_eq(t, s), Lk.Parts.are_eq(ps, qs), g)) : {Ob.Body{t, m, ps} == Ob.Body{_, m, qs} : Ob.Body}
      %parts.eq(ps, qs, F.second(U32.is_eq(t, s), Lk.Parts.are_eq(ps, qs), g)) : {Ob.Body{t, m, ps} == Ob.Body{t, m, _} : Ob.Body}
      {==}

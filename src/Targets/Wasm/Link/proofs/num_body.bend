# Link: bodies that are equal
# ===========================
#
# The linker leaves a function in its page when its home has the same body at its number. The
# test for this (Lk.Body.is_eq) is an equality.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/view_pick.bend as Vp
import ../impl.bend as Lk
import ./num_func.bend as F
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Compiler/Native/proofs/same.bend as Same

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

# Tuple equality helpers for Ob.Part payloads
# -------------------------------------------

def pair.eq(+a1: U32, +b1: U32, +a2: U32, +b2: U32, +h: {Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)) == True{} : Bool}) -> {Ob.Part.pair{a1, b1} == Ob.Part.pair{a2, b2} : Ob.Part}:
  %U321.u32.eq(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), h)) : {Ob.Part.pair{a1, b1} == Ob.Part.pair{_, b2} : Ob.Part}
  %U321.u32.eq(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), h)) : {Ob.Part.pair{a1, b1} == Ob.Part.pair{a1, _} : Ob.Part}
  {==}

def half.eq(+a1: U32, +b1: U32, +c1: U32, +d1: U32, +a2: U32, +b2: U32, +c2: U32, +d2: U32, +h: {Lk.Half.is_eq(a1, b1, c1, d1, a2, b2, c2, d2) == True{} : Bool}) -> {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a2, b2, c2, d2} : Ob.Part}:
  +hab = K.and.l(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), h)
  +hcd = K.and.r(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), h)
  %U321.u32.eq(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab)) : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{_, b2, c2, d2} : Ob.Part}
  %U321.u32.eq(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab)) : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a1, _, c2, d2} : Ob.Part}
  %U321.u32.eq(c1, c2, K.and.l(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd)) : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a1, b1, _, d2} : Ob.Part}
  %U321.u32.eq(d1, d2, K.and.r(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd)) : {Ob.Part.half{a1, b1, c1, d1} == Ob.Part.half{a1, b1, c1, _} : Ob.Part}
  {==}

def eight.eq(+a1: U32, +b1: U32, +c1: U32, +d1: U32, +e1: U32, +f1: U32, +g1: U32, +h1: U32, +a2: U32, +b2: U32, +c2: U32, +d2: U32, +e2: U32, +f2: U32, +g2: U32, +h2: U32, +h: {Lk.Eight.is_eq(a1, b1, c1, d1, e1, f1, g1, h1, a2, b2, c2, d2, e2, f2, g2, h2) == True{} : Bool}) -> {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a2, b2, c2, d2, e2, f2, g2, h2} : Ob.Part}:
  +hl = K.and.l(Lk.Half.is_eq(a1, b1, c1, d1, a2, b2, c2, d2), Lk.Half.is_eq(e1, f1, g1, h1, e2, f2, g2, h2), h)
  +hr = K.and.r(Lk.Half.is_eq(a1, b1, c1, d1, a2, b2, c2, d2), Lk.Half.is_eq(e1, f1, g1, h1, e2, f2, g2, h2), h)
  +hab = K.and.l(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), hl)
  +hcd = K.and.r(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)), hl)
  +hef = K.and.l(Bool.and(U32.is_eq(e1, e2), U32.is_eq(f1, f2)), Bool.and(U32.is_eq(g1, g2), U32.is_eq(h1, h2)), hr)
  +hgh = K.and.r(Bool.and(U32.is_eq(e1, e2), U32.is_eq(f1, f2)), Bool.and(U32.is_eq(g1, g2), U32.is_eq(h1, h2)), hr)
  %U321.u32.eq(a1, a2, K.and.l(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{_, b2, c2, d2, e2, f2, g2, h2} : Ob.Part}
  %U321.u32.eq(b1, b2, K.and.r(U32.is_eq(a1, a2), U32.is_eq(b1, b2), hab)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, _, c2, d2, e2, f2, g2, h2} : Ob.Part}
  %U321.u32.eq(c1, c2, K.and.l(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, _, d2, e2, f2, g2, h2} : Ob.Part}
  %U321.u32.eq(d1, d2, K.and.r(U32.is_eq(c1, c2), U32.is_eq(d1, d2), hcd)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, _, e2, f2, g2, h2} : Ob.Part}
  %U321.u32.eq(e1, e2, K.and.l(U32.is_eq(e1, e2), U32.is_eq(f1, f2), hef)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, _, f2, g2, h2} : Ob.Part}
  %U321.u32.eq(f1, f2, K.and.r(U32.is_eq(e1, e2), U32.is_eq(f1, f2), hef)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, e1, _, g2, h2} : Ob.Part}
  %U321.u32.eq(g1, g2, K.and.l(U32.is_eq(g1, g2), U32.is_eq(h1, h2), hgh)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, e1, f1, _, h2} : Ob.Part}
  %U321.u32.eq(h1, h2, K.and.r(U32.is_eq(g1, g2), U32.is_eq(h1, h2), hgh)) : {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, _} : Ob.Part}
  {==}

def fn.fields(-f: Nt.Side -> Ob.Place -> Nat -> Ob.Part, +s1: Nt.Side, +p1: Ob.Place, +u1: Nat, +s2: Nt.Side, +p2: Ob.Place, +u2: Nat,
  +h: {Lk.Same.if(Lk.Place.is_eq(p1, p2), x => Lk.Same.if(Nt.Side.is_eq(s1, s2), y => Nat.is_eq(u1, u2))) == True{} : Bool}) -> {f(s1, p1, u1) == f(s2, p2, u2) : Ob.Part}:
  +h2 = F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), y => Nat.is_eq(u1, u2)), h)
  %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(Nt.Side.is_eq(s1, s2), y => Nat.is_eq(u1, u2)), h)) : {f(s1, p1, u1) == f(s2, _, u2) : Ob.Part}
  %Same.side.eq(s1, s2, F.first(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), h2)) : {f(s1, p1, u1) == f(_, p1, u2) : Ob.Part}
  %K.eq.nat(u1, u2, F.second(Nt.Side.is_eq(s1, s2), Nat.is_eq(u1, u2), h2)) : {f(s1, p1, u1) == f(s1, p1, _) : Ob.Part}
  {==}

def ctor.fields(+p1: Ob.Place, +f1: U32, +l1: U32, +p2: Ob.Place, +f2: U32, +l2: U32,
  +h: {Lk.Same.if(Lk.Place.is_eq(p1, p2), x => Lk.Same.if(U32.is_eq(f1, f2), y => U32.is_eq(l1, l2))) == True{} : Bool}) -> {Ob.Part.ctor{p1, f1, l1} == Ob.Part.ctor{p2, f2, l2} : Ob.Part}:
  +h2 = F.second(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), y => U32.is_eq(l1, l2)), h)
  %place.eq(p1, p2, F.first(Lk.Place.is_eq(p1, p2), Lk.Same.if(U32.is_eq(f1, f2), y => U32.is_eq(l1, l2)), h)) : {Ob.Part.ctor{p1, f1, l1} == Ob.Part.ctor{_, f2, l2} : Ob.Part}
  %U321.u32.eq(f1, f2, F.first(U32.is_eq(f1, f2), U32.is_eq(l1, l2), h2)) : {Ob.Part.ctor{p1, f1, l1} == Ob.Part.ctor{p1, _, l2} : Ob.Part}
  %U321.u32.eq(l1, l2, F.second(U32.is_eq(f1, f2), U32.is_eq(l1, l2), h2)) : {Ob.Part.ctor{p1, f1, l1} == Ob.Part.ctor{p1, f1, _} : Ob.Part}
  {==}

# Single-hit Ob.Part dispatcher (0:four 1:byte 2:two 3:three 4:fn 5:fn_low 6:kind 7:kind_low 8:ctor 9:eight 10:half 11:pair)
# -----------------------------------------------------------------------------------------------------------------------

def Part.sees(-R: Type, -view: Ob.Part -> R) -> Ob.Part -> R -> Type:
  Vp.cases(Ob.Part -> R -> Type,
    \{Ob.Part.four: a => Vp.Mark(R, view(Ob.Part.four{a}));
    \{Ob.Part.byte: a => Vp.Mark(R, view(Ob.Part.byte{a}));
    \{Ob.Part.two: a => Vp.Mark(R, view(Ob.Part.two{a}));
    \{Ob.Part.three: a => Vp.Mark(R, view(Ob.Part.three{a}));
    \{Ob.Part.fn: s => p => u => Vp.Mark(R, view(Ob.Part.fn{s, p, u}));
    \{Ob.Part.fn_low: s => p => u => Vp.Mark(R, view(Ob.Part.fn_low{s, p, u}));
    \{Ob.Part.kind: p => Vp.Mark(R, view(Ob.Part.kind{p}));
    \{Ob.Part.kind_low: p => Vp.Mark(R, view(Ob.Part.kind_low{p}));
    \{Ob.Part.ctor: p => f => l => Vp.Mark(R, view(Ob.Part.ctor{p, f, l}));
    \{Ob.Part.eight: a => b => c => e => f => g => h => i => Vp.Mark(R, view(Ob.Part.eight{a, b, c, e, f, g, h, i}));
    \{Ob.Part.half: a => b => c => e => Vp.Mark(R, view(Ob.Part.half{a, b, c, e}));
    \{Ob.Part.pair: a => b => Vp.Mark(R, view(Ob.Part.pair{a, b})); \{}}}}}}}}}}}}})

def Part.def_f(-R: Type, d: Ob.Part -> R) -> Ob.Part -> R:
  \{Ob.Part.four: a => d(Ob.Part.four{a});
  \{Ob.Part.byte: a => d(Ob.Part.byte{a});
  \{Ob.Part.two: a => d(Ob.Part.two{a});
  \{Ob.Part.three: a => d(Ob.Part.three{a});
  \{Ob.Part.fn: s => p => u => d(Ob.Part.fn{s, p, u});
  \{Ob.Part.fn_low: s => p => u => d(Ob.Part.fn_low{s, p, u});
  \{Ob.Part.kind: p => d(Ob.Part.kind{p});
  \{Ob.Part.kind_low: p => d(Ob.Part.kind_low{p});
  \{Ob.Part.ctor: p => f => l => d(Ob.Part.ctor{p, f, l});
  \{Ob.Part.eight: a => b => c => e => f => g => h => i => d(Ob.Part.eight{a, b, c, e, f, g, h, i});
  \{Ob.Part.half: a => b => c => e => d(Ob.Part.half{a, b, c, e});
  \{Ob.Part.pair: a => b => d(Ob.Part.pair{a, b}); \{}}}}}}}}}}}}}

def Part.mask_f(+idx: Nat, -R: Type, f: Ob.Part -> R, d: Ob.Part -> R) -> Ob.Part -> R:
  \{Ob.Part.four: +a => Vp.mask.f(Nat.is_eq(idx, 0n), R, f(Ob.Part.four{a}), d(Ob.Part.four{a}));
  \{Ob.Part.byte: +a => Vp.mask.f(Nat.is_eq(idx, 1n), R, f(Ob.Part.byte{a}), d(Ob.Part.byte{a}));
  \{Ob.Part.two: +a => Vp.mask.f(Nat.is_eq(idx, 2n), R, f(Ob.Part.two{a}), d(Ob.Part.two{a}));
  \{Ob.Part.three: +a => Vp.mask.f(Nat.is_eq(idx, 3n), R, f(Ob.Part.three{a}), d(Ob.Part.three{a}));
  \{Ob.Part.fn: +s => +p => +u => Vp.mask.f(Nat.is_eq(idx, 4n), R, f(Ob.Part.fn{s, p, u}), d(Ob.Part.fn{s, p, u}));
  \{Ob.Part.fn_low: +s => +p => +u => Vp.mask.f(Nat.is_eq(idx, 5n), R, f(Ob.Part.fn_low{s, p, u}), d(Ob.Part.fn_low{s, p, u}));
  \{Ob.Part.kind: +p => Vp.mask.f(Nat.is_eq(idx, 6n), R, f(Ob.Part.kind{p}), d(Ob.Part.kind{p}));
  \{Ob.Part.kind_low: +p => Vp.mask.f(Nat.is_eq(idx, 7n), R, f(Ob.Part.kind_low{p}), d(Ob.Part.kind_low{p}));
  \{Ob.Part.ctor: +p => +fl => +l => Vp.mask.f(Nat.is_eq(idx, 8n), R, f(Ob.Part.ctor{p, fl, l}), d(Ob.Part.ctor{p, fl, l}));
  \{Ob.Part.eight: +a => +b => +c => +e => +fl => +g => +h => +i => Vp.mask.f(Nat.is_eq(idx, 9n), R, f(Ob.Part.eight{a, b, c, e, fl, g, h, i}), d(Ob.Part.eight{a, b, c, e, fl, g, h, i}));
  \{Ob.Part.half: +a => +b => +c => +e => Vp.mask.f(Nat.is_eq(idx, 10n), R, f(Ob.Part.half{a, b, c, e}), d(Ob.Part.half{a, b, c, e}));
  \{Ob.Part.pair: +a => +b => Vp.mask.f(Nat.is_eq(idx, 11n), R, f(Ob.Part.pair{a, b}), d(Ob.Part.pair{a, b})); \{}}}}}}}}}}}}}

def Part.HitF(idx: Nat, -R: Type, f: Ob.Part -> R, G: Ob.Part -> R -> Type) -> Type:
  match idx:
    case 0n: @+a: U32 -> G(Ob.Part.four{a}, Vp.applied(Ob.Part, R, f, Ob.Part.four{a}))
    case 1n: @+a: U32 -> G(Ob.Part.byte{a}, Vp.applied(Ob.Part, R, f, Ob.Part.byte{a}))
    case 2n: @+a: U32 -> G(Ob.Part.two{a}, Vp.applied(Ob.Part, R, f, Ob.Part.two{a}))
    case 3n: @+a: U32 -> G(Ob.Part.three{a}, Vp.applied(Ob.Part, R, f, Ob.Part.three{a}))
    case 4n: @+s: Nt.Side -> @+p: Ob.Place -> @+u: Nat -> G(Ob.Part.fn{s, p, u}, Vp.applied(Ob.Part, R, f, Ob.Part.fn{s, p, u}))
    case 5n: @+s: Nt.Side -> @+p: Ob.Place -> @+u: Nat -> G(Ob.Part.fn_low{s, p, u}, Vp.applied(Ob.Part, R, f, Ob.Part.fn_low{s, p, u}))
    case 6n: @+p: Ob.Place -> G(Ob.Part.kind{p}, Vp.applied(Ob.Part, R, f, Ob.Part.kind{p}))
    case 7n: @+p: Ob.Place -> G(Ob.Part.kind_low{p}, Vp.applied(Ob.Part, R, f, Ob.Part.kind_low{p}))
    case 8n: @+p: Ob.Place -> @+fl: U32 -> @+l: U32 -> G(Ob.Part.ctor{p, fl, l}, Vp.applied(Ob.Part, R, f, Ob.Part.ctor{p, fl, l}))
    case 9n: @+a: U32 -> @+b: U32 -> @+c: U32 -> @+e: U32 -> @+fl: U32 -> @+g: U32 -> @+h: U32 -> @+i: U32 -> G(Ob.Part.eight{a, b, c, e, fl, g, h, i}, Vp.applied(Ob.Part, R, f, Ob.Part.eight{a, b, c, e, fl, g, h, i}))
    case 10n: @+a: U32 -> @+b: U32 -> @+c: U32 -> @+e: U32 -> G(Ob.Part.half{a, b, c, e}, Vp.applied(Ob.Part, R, f, Ob.Part.half{a, b, c, e}))
    case 11n: @+a: U32 -> @+b: U32 -> G(Ob.Part.pair{a, b}, Vp.applied(Ob.Part, R, f, Ob.Part.pair{a, b}))
    case _: Unit

def Part.at.f(+idx: Nat, -R: Type, t: Ob.Part, -f: Ob.Part -> R, -d: Ob.Part -> R, -G: Ob.Part -> R -> Type,
  hd: @+x: Ob.Part -> G(x, d(x)),
  e: {Part.sees(R, Part.mask_f(idx, R, f, d)) == Part.sees(R, Part.def_f(R, d)) : Ob.Part -> R -> Type},
  hit: Part.HitF(idx, R, f, G)) -> G(t, f(t)):
  match t:
    case Ob.Part.four{+a}: Vp.at.f(idx, 0n, R, f(Ob.Part.four{a}), d(Ob.Part.four{a}), r => G(Ob.Part.four{a}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.four{a}), Vp.point(Ob.Part, R, Ob.Part.four{a}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.four{a}), {==}), hit, h => h(a))
    case Ob.Part.byte{+a}: Vp.at.f(idx, 1n, R, f(Ob.Part.byte{a}), d(Ob.Part.byte{a}), r => G(Ob.Part.byte{a}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.byte{a}), Vp.point(Ob.Part, R, Ob.Part.byte{a}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.byte{a}), {==}), hit, h => h(a))
    case Ob.Part.two{+a}: Vp.at.f(idx, 2n, R, f(Ob.Part.two{a}), d(Ob.Part.two{a}), r => G(Ob.Part.two{a}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.two{a}), Vp.point(Ob.Part, R, Ob.Part.two{a}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.two{a}), {==}), hit, h => h(a))
    case Ob.Part.three{+a}: Vp.at.f(idx, 3n, R, f(Ob.Part.three{a}), d(Ob.Part.three{a}), r => G(Ob.Part.three{a}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.three{a}), Vp.point(Ob.Part, R, Ob.Part.three{a}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.three{a}), {==}), hit, h => h(a))
    case Ob.Part.fn{+s, +p, +u}: Vp.at.f(idx, 4n, R, f(Ob.Part.fn{s, p, u}), d(Ob.Part.fn{s, p, u}), r => G(Ob.Part.fn{s, p, u}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.fn{s, p, u}), Vp.point(Ob.Part, R, Ob.Part.fn{s, p, u}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.fn{s, p, u}), {==}), hit, h => h(s, p, u))
    case Ob.Part.fn_low{+s, +p, +u}: Vp.at.f(idx, 5n, R, f(Ob.Part.fn_low{s, p, u}), d(Ob.Part.fn_low{s, p, u}), r => G(Ob.Part.fn_low{s, p, u}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.fn_low{s, p, u}), Vp.point(Ob.Part, R, Ob.Part.fn_low{s, p, u}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.fn_low{s, p, u}), {==}), hit, h => h(s, p, u))
    case Ob.Part.kind{+p}: Vp.at.f(idx, 6n, R, f(Ob.Part.kind{p}), d(Ob.Part.kind{p}), r => G(Ob.Part.kind{p}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.kind{p}), Vp.point(Ob.Part, R, Ob.Part.kind{p}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.kind{p}), {==}), hit, h => h(p))
    case Ob.Part.kind_low{+p}: Vp.at.f(idx, 7n, R, f(Ob.Part.kind_low{p}), d(Ob.Part.kind_low{p}), r => G(Ob.Part.kind_low{p}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.kind_low{p}), Vp.point(Ob.Part, R, Ob.Part.kind_low{p}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.kind_low{p}), {==}), hit, h => h(p))
    case Ob.Part.ctor{+p, +fl, +l}: Vp.at.f(idx, 8n, R, f(Ob.Part.ctor{p, fl, l}), d(Ob.Part.ctor{p, fl, l}), r => G(Ob.Part.ctor{p, fl, l}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.ctor{p, fl, l}), Vp.point(Ob.Part, R, Ob.Part.ctor{p, fl, l}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.ctor{p, fl, l}), {==}), hit, h => h(p, fl, l))
    case Ob.Part.eight{+a, +b, +c, +e0, +fl, +g, +h0, +i}: Vp.at.f(idx, 9n, R, f(Ob.Part.eight{a, b, c, e0, fl, g, h0, i}), d(Ob.Part.eight{a, b, c, e0, fl, g, h0, i}), r => G(Ob.Part.eight{a, b, c, e0, fl, g, h0, i}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.eight{a, b, c, e0, fl, g, h0, i}), Vp.point(Ob.Part, R, Ob.Part.eight{a, b, c, e0, fl, g, h0, i}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.eight{a, b, c, e0, fl, g, h0, i}), {==}), hit, h => h(a, b, c, e0, fl, g, h0, i))
    case Ob.Part.half{+a, +b, +c, +e0}: Vp.at.f(idx, 10n, R, f(Ob.Part.half{a, b, c, e0}), d(Ob.Part.half{a, b, c, e0}), r => G(Ob.Part.half{a, b, c, e0}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.half{a, b, c, e0}), Vp.point(Ob.Part, R, Ob.Part.half{a, b, c, e0}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.half{a, b, c, e0}), {==}), hit, h => h(a, b, c, e0))
    case Ob.Part.pair{+a, +b}: Vp.at.f(idx, 11n, R, f(Ob.Part.pair{a, b}), d(Ob.Part.pair{a, b}), r => G(Ob.Part.pair{a, b}, r), j => Part.HitF(j, R, f, G), hd(Ob.Part.pair{a, b}), Vp.point(Ob.Part, R, Ob.Part.pair{a, b}, Part.sees(R, Part.mask_f(idx, R, f, d)), Part.sees(R, Part.def_f(R, d)), e, d(Ob.Part.pair{a, b}), {==}), hit, h => h(a, b))

def Part.at(+idx: Nat, t: Ob.Part, -pr: Ob.Part -> Bool, -G: Ob.Part -> Type,
  +h: {pr(t) == True{} : Bool},
  e: {Part.sees(Bool, Part.mask_f(idx, Bool, pr, _ => False{})) == Part.sees(Bool, Part.def_f(Bool, _ => False{})) : Ob.Part -> Bool -> Type},
  hit: Part.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(t):
  Part.at.f(idx, Bool, t, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

def part.eq(p: Ob.Part, q: Ob.Part, +h: {Lk.Part.is_eq(p, q) == True{} : Bool}) -> {p == q : Ob.Part}:
  match p:
    case Ob.Part.four{+w1}:
      Part.at(0n, q, u => Lk.Part.is_eq(Ob.Part.four{w1}, u), u => {Ob.Part.four{w1} == u : Ob.Part}, h, {==}, w2 => e => Equal.cong(U32, Ob.Part, x => Ob.Part.four{x}, w1, w2, U321.u32.eq(w1, w2, e)))
    case Ob.Part.byte{+b1}:
      Part.at(1n, q, u => Lk.Part.is_eq(Ob.Part.byte{b1}, u), u => {Ob.Part.byte{b1} == u : Ob.Part}, h, {==}, b2 => e => Equal.cong(U32, Ob.Part, x => Ob.Part.byte{x}, b1, b2, U321.u32.eq(b1, b2, e)))
    case Ob.Part.two{+x1}:
      Part.at(2n, q, u => Lk.Part.is_eq(Ob.Part.two{x1}, u), u => {Ob.Part.two{x1} == u : Ob.Part}, h, {==}, x2 => e => Equal.cong(U32, Ob.Part, x => Ob.Part.two{x}, x1, x2, U321.u32.eq(x1, x2, e)))
    case Ob.Part.three{+x1}:
      Part.at(3n, q, u => Lk.Part.is_eq(Ob.Part.three{x1}, u), u => {Ob.Part.three{x1} == u : Ob.Part}, h, {==}, x2 => e => Equal.cong(U32, Ob.Part, x => Ob.Part.three{x}, x1, x2, U321.u32.eq(x1, x2, e)))
    case Ob.Part.fn{+s1, +p1, +u1}:
      Part.at(4n, q, u => Lk.Part.is_eq(Ob.Part.fn{s1, p1, u1}, u), u => {Ob.Part.fn{s1, p1, u1} == u : Ob.Part}, h, {==}, s2 => p2 => u2 => e => fn.fields(s => p0 => u0 => Ob.Part.fn{s, p0, u0}, s1, p1, u1, s2, p2, u2, e))
    case Ob.Part.fn_low{+s1, +p1, +u1}:
      Part.at(5n, q, u => Lk.Part.is_eq(Ob.Part.fn_low{s1, p1, u1}, u), u => {Ob.Part.fn_low{s1, p1, u1} == u : Ob.Part}, h, {==}, s2 => p2 => u2 => e => fn.fields(s => p0 => u0 => Ob.Part.fn_low{s, p0, u0}, s1, p1, u1, s2, p2, u2, e))
    case Ob.Part.kind{+p1}:
      Part.at(6n, q, u => Lk.Part.is_eq(Ob.Part.kind{p1}, u), u => {Ob.Part.kind{p1} == u : Ob.Part}, h, {==}, p2 => e => Equal.cong(Ob.Place, Ob.Part, x => Ob.Part.kind{x}, p1, p2, place.eq(p1, p2, e)))
    case Ob.Part.kind_low{+p1}:
      Part.at(7n, q, u => Lk.Part.is_eq(Ob.Part.kind_low{p1}, u), u => {Ob.Part.kind_low{p1} == u : Ob.Part}, h, {==}, p2 => e => Equal.cong(Ob.Place, Ob.Part, x => Ob.Part.kind_low{x}, p1, p2, place.eq(p1, p2, e)))
    case Ob.Part.ctor{+p1, +f1, +l1}:
      Part.at(8n, q, u => Lk.Part.is_eq(Ob.Part.ctor{p1, f1, l1}, u), u => {Ob.Part.ctor{p1, f1, l1} == u : Ob.Part}, h, {==}, p2 => f2 => l2 => e => ctor.fields(p1, f1, l1, p2, f2, l2, e))
    case Ob.Part.eight{+a1, +b1, +c1, +d1, +e1, +f1, +g1, +h1}:
      Part.at(9n, q, u => Lk.Part.is_eq(Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}, u), u => {Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} == u : Ob.Part}, h, {==}, a2 => b2 => c2 => d2 => e2 => f2 => g2 => h2 => e => eight.eq(a1, b1, c1, d1, e1, f1, g1, h1, a2, b2, c2, d2, e2, f2, g2, h2, e))
    case Ob.Part.half{+a1, +b1, +c1, +d1}:
      Part.at(10n, q, u => Lk.Part.is_eq(Ob.Part.half{a1, b1, c1, d1}, u), u => {Ob.Part.half{a1, b1, c1, d1} == u : Ob.Part}, h, {==}, a2 => b2 => c2 => d2 => e => half.eq(a1, b1, c1, d1, a2, b2, c2, d2, e))
    case Ob.Part.pair{+a1, +b1}:
      Part.at(11n, q, u => Lk.Part.is_eq(Ob.Part.pair{a1, b1}, u), u => {Ob.Part.pair{a1, b1} == u : Ob.Part}, h, {==}, a2 => b2 => e => pair.eq(a1, b1, a2, b2, e))

def parts.nil(+p: Ob.Part, +r: Ps(), h: {Lk.Parts.are_eq(Con{p, r}, Nil{}) == True{} : Bool}) -> {Con{p, r} == Nil{} : Ps()}:
  Part.at.f(0n, Bool, p, u => Lk.Parts.are_eq(Con{u, r}, Nil{}), _ => False{}, u => b => {b == True{} : Bool} -> {Con{u, r} == Nil{} : Ps()},
    u => hb => K.ff({Con{u, r} == Nil{} : Ps()}, hb), {==}, a => hb => K.ff({Con{Ob.Part.four{a}, r} == Nil{} : Ps()}, hb))(h)

def parts.step(+p: Ob.Part, +q: Ob.Part, +r: Ps(), +s: Ps()) -> {Lk.Parts.are_eq(Con{p, r}, Con{q, s}) == Lk.Same.if(Lk.Part.is_eq(p, q), x => Lk.Parts.are_eq(r, s)) : Bool}:
  Part.at.f(0n, Bool, p, u => Lk.Parts.are_eq(Con{u, r}, Con{q, s}), u => Lk.Same.if(Lk.Part.is_eq(u, q), x => Lk.Parts.are_eq(r, s)),
    u => b => {b == Lk.Same.if(Lk.Part.is_eq(u, q), x => Lk.Parts.are_eq(r, s)) : Bool},
    _ => {==}, {==},
    a => Part.at.f(0n, Bool, q, v => Lk.Parts.are_eq(Con{Ob.Part.four{a}, r}, Con{v, s}), v => Lk.Same.if(Lk.Part.is_eq(Ob.Part.four{a}, v), x => Lk.Parts.are_eq(r, s)),
      v => b => {b == Lk.Same.if(Lk.Part.is_eq(Ob.Part.four{a}, v), x => Lk.Parts.are_eq(r, s)) : Bool},
      _ => {==}, {==}, _ => {==}))

def parts.eq(ps: Ps(), qs: Ps(), +h: {Lk.Parts.are_eq(ps, qs) == True{} : Bool}) -> {ps == qs : Ps()}:
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+q, +s}:
      K.ff({Nil{} == Con{q, s} : Ps()}, h)
    case Con{+p, +r} Nil{}:
      parts.nil(p, r, h)
    case Con{+p, +r} Con{+q, +s}:
      +h0 = {(%parts.step(p, q, r, s) : {_ == True{} : Bool}; h) : {Lk.Same.if(Lk.Part.is_eq(p, q), x => Lk.Parts.are_eq(r, s)) == True{} : Bool}}
      %part.eq(p, q, F.first(Lk.Part.is_eq(p, q), Lk.Parts.are_eq(r, s), h0)) : {Con{p, r} == Con{_, s} : Ps()}
      %parts.eq(r, s, F.second(Lk.Part.is_eq(p, q), Lk.Parts.are_eq(r, s), h0)) : {Con{p, r} == Con{p, _} : Ps()}
      {==}

# FACT: bodies that the linker finds equal are equal
def body.eq(b: Ob.Body, c: Ob.Body, +h: {Lk.Body.is_eq(b, c) == True{} : Bool}) -> {b == c : Ob.Body}:
  match b c:
    case Ob.Body{+t, +m, +ps} Ob.Body{+s, +n, +qs}:
      +g = {F.second(Nat.is_eq(m, n), Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)), h) : {Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)) == True{} : Bool}}
      %K.eq.nat(m, n, F.first(Nat.is_eq(m, n), Lk.Same.if(U32.is_eq(t, s), y => Lk.Parts.are_eq(ps, qs)), h)) : {Ob.Body{t, m, ps} == Ob.Body{s, _, qs} : Ob.Body}
      %U321.u32.eq(t, s, F.first(U32.is_eq(t, s), Lk.Parts.are_eq(ps, qs), g)) : {Ob.Body{t, m, ps} == Ob.Body{_, m, qs} : Ob.Body}
      %parts.eq(ps, qs, F.second(U32.is_eq(t, s), Lk.Parts.are_eq(ps, qs), g)) : {Ob.Body{t, m, ps} == Ob.Body{t, m, _} : Ob.Body}
      {==}

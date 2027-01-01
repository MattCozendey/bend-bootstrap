# Prims: the functions of bytes
# =============================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./bool.bend as B
import ./word.bend as Wd
import ../../../Shared/proofs/nums.bend as Nu

def low.as(+n: Nat, +m: Nat, w: Word(Nat.add(n, m))) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(n)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(Nat.add(n, m), w)}]

def low(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.word_low{}>, l: Nat, +m: Nat, w: Word(Nat.add(l, m))) -> E.Cl<ds, n, low.as(l, m, w), Sp.T.word(l, Sd.Word.low(l, m, w))>:
  match i l:
    case G.I0.mk{+hb} 0n:
      E.cl(ds, n, low.as(0n, m, w), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_low{}, [n]), Wd.w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p:
      match w:
        case WCon{+x, +s}:
          +r = {Sp.T.word(p, Sd.Word.low(p, m, s)) : Bk.Term}
          E.cl(ds, n, low.as(1n+p, m, WCon{x, s}), Sp.T.word(1n+p, WCon{x, Sd.Word.low(p, m, s)}), G.tm(Pm.Prim.word_low{}, [n]),
            Wd.wcon(Wd.bit(x), E.f3(n, Wd.n1(p), Wd.n1(m), Wd.w(Nat.add(p, m), s), r)), hb, {==},
            (P.bool(x), E.ok3(ds, n, Wd.n1(p), Wd.n1(m), Wd.w(Nat.add(p, m), s), r, P.nat(p), P.nat(m), P.word(Nat.add(p, m), s), low(ds, n, i, p, m, s))), {==})

def pad.as(+n: Nat, +m: Nat, w: Word(n)) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(n)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(n, w)}]

def pad(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_pad{}, Pm.Prim.word_zero{}>, l: Nat, +m: Nat, w: Word(l)) -> E.Cl<ds, n, pad.as(l, m, w), Sp.T.word(Nat.add(l, m), Sd.Word.pad(l, m, w))>:
  match i l w:
    case G.I1.mk{+j, +hb, +g} 0n WNil{}:
      +r = {Sp.T.word(m, Word.zero(m)) : Bk.Term}
      E.cl(ds, n, pad.as(0n, m, WNil{}), r, G.tm(Pm.Prim.word_pad{}, [n, j]), E.f1(j, Wd.n1(m), r), hb, {==},
        E.ok1(ds, j, Wd.n1(m), r, P.nat(m), Wd.zero(ds, j, G.i0(ds, j, Pm.Prim.word_zero{}, g, {==}), m)), {==})
    case G.I1.mk{+j, +hb, _} 1n++p WCon{+x, +s}:
      +r = {Sp.T.word(Nat.add(p, m), Sd.Word.pad(p, m, s)) : Bk.Term}
      E.cl(ds, n, pad.as(1n+p, m, WCon{x, s}), Sp.T.word(1n+Nat.add(p, m), WCon{x, Sd.Word.pad(p, m, s)}), G.tm(Pm.Prim.word_pad{}, [n, j]),
        Wd.wcon(Wd.bit(x), E.f3(n, Wd.n1(p), Wd.n1(m), Wd.w(p, s), r)), hb, {==},
        (P.bool(x), E.ok3(ds, n, Wd.n1(p), Wd.n1(m), Wd.w(p, s), r, P.nat(p), P.nat(m), P.word(p, s), pad(ds, n, i, p, m, s))), {==})

def from_u32(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.byte_from_u32{}, Pm.Prim.word_low{}>, a: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}], Sp.T.byte(Sd.Byte.from_u32(a))>:
  match i a:
    case G.I1.mk{+j, hb, g} U32{+x}:
      +r = {Sp.T.word(8n, Sd.Word.low(8n, Nu.n24(), x)) : Bk.Term}
      E.cl(ds, n, [W.A.l{Sp.T.u32(U32{x})}], r, G.tm(Pm.Prim.byte_from_u32{}, [n, j]), E.f3(j, Wd.n1(8n), Wd.n1(Nu.n24()), Wd.w(Nu.n32(), x), r), hb, {==},
        E.ok3(ds, j, Wd.n1(8n), Wd.n1(Nu.n24()), Wd.w(Nu.n32(), x), r, P.nat(8n), P.nat(Nu.n24()), P.word(Nu.n32(), x), low(ds, j, G.i0(ds, j, Pm.Prim.word_low{}, g, {==}), 8n, Nu.n24(), x)), {==})

def to_u32(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.byte_to_u32{}, Pm.Prim.word_pad{}>, +a: Word(8n)) -> E.Cl<ds, n, [W.A.l{Sp.T.byte(a)}], Sp.T.u32(Sd.Byte.to_u32(a))>:
  match i:
    case G.I1.mk{+j, hb, g}:
      +r = {Sp.T.word(Nu.n32(), Sd.Word.pad(8n, Nu.n24(), a)) : Bk.Term}
      E.cl(ds, n, [W.A.l{Sp.T.byte(a)}], Sp.T.u32(Sd.Byte.to_u32(a)), G.tm(Pm.Prim.byte_to_u32{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f3(j, Wd.n1(8n), Wd.n1(Nu.n24()), Wd.w(8n, a), r)}, hb, {==},
        E.ok3(ds, j, Wd.n1(8n), Wd.n1(Nu.n24()), Wd.w(8n, a), r, P.nat(8n), P.nat(Nu.n24()), P.word(8n, a), pad(ds, j, G.i1(ds, j, Pm.Prim.word_pad{}, Pm.Prim.word_zero{}, g, {==}), 8n, Nu.n24(), a)), {==})

def is_eq(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.byte_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.word_cmp{}>, +a: Word(8n), +b: Word(8n)) ->
  E.Cl<ds, n, [W.A.l{Sp.T.byte(a)}, W.A.l{Sp.T.byte(b)}], Sp.T.bool(Sd.Byte.is_eq(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gw}:
      +c = E.f3(k, Wd.n1(8n), Wd.w(8n, a), Wd.w(8n, b), Sp.T.cmp(Word.cmp(8n, a, b)))
      E.cl(ds, n, [W.A.l{Sp.T.byte(a)}, W.A.l{Sp.T.byte(b)}], Sp.T.bool(Sd.Byte.is_eq(a, b)), G.tm(Pm.Prim.byte_is_eq{}, [n, j, k]), E.f1(j, c, Sp.T.bool(Sd.Byte.is_eq(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(Sd.Byte.is_eq(a, b)),
          E.ok3(ds, k, Wd.n1(8n), Wd.w(8n, a), Wd.w(8n, b), Sp.T.cmp(Word.cmp(8n, a, b)), P.nat(8n), P.word(8n, a), P.word(8n, b),
            Wd.cmp(ds, k, G.i1(ds, k, Pm.Prim.word_cmp{}, Pm.Prim.word_cmp_fin{}, gw, {==}), 8n, a, b)),
          B.is_eq(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_eq{}, gc, {==}), Word.cmp(8n, a, b))), {==})

# Prims: the functions of Word
# ============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./bool.bend as B
import ./nat.bend as N

def n1(m: Nat) -> E.X:
  E.X.v{Sp.T.nat(m)}

def bit(b: Bool) -> E.X:
  E.X.v{Sp.T.bool(b)}

def w(m: Nat, a: Word(m)) -> E.X:
  E.X.v{Sp.T.word(m, a)}

def wcon(b: E.X, a: E.X) -> E.X:
  E.X.c2{Pg.Program.name.wcon(), b, a}

def w1(+m: Nat, a: Word(m)) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}]

def w2(+m: Nat, a: Word(m), b: Word(m)) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(m, b)}]

def zero(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.word_zero{}>, m: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}], Sp.T.word(m, Word.zero(m))>:
  match i m:
    case G.I0.mk{+hb} 0n:
      E.cl(ds, n, [W.A.l{Sp.T.nat(0n)}], Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_zero{}, [n]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p:
      E.cl(ds, n, [W.A.l{Sp.T.nat(1n+p)}], Sp.T.word(1n+p, WCon{False{}, Word.zero(p)}), G.tm(Pm.Prim.word_zero{}, [n]),
        wcon(bit(False{}), E.f1(n, n1(p), Sp.T.word(p, Word.zero(p)))), hb, {==},
        ({==}, E.ok1(ds, n, n1(p), Sp.T.word(p, Word.zero(p)), P.nat(p), zero(ds, n, i, p))), {==})

def not(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_not{}, Pm.Prim.bool_not{}>, m: Nat, a: Word(m)) -> E.Cl<ds, n, w1(m, a), Sp.T.word(m, Word.not(m, a))>:
  match i m a:
    case G.I1.mk{+j, +hb, _} 0n WNil{}:
      E.cl(ds, n, w1(0n, WNil{}), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_not{}, [n, j]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{+x, +s}:
      E.cl(ds, n, w1(1n+p, WCon{x, s}), Sp.T.word(1n+p, WCon{Bool.not(x), Word.not(p, s)}), G.tm(Pm.Prim.word_not{}, [n, j]),
        wcon(E.f1(j, bit(x), Sp.T.bool(Bool.not(x))), E.f2(n, n1(p), w(p, s), Sp.T.word(p, Word.not(p, s)))), hb, {==},
        (E.ok1(ds, j, bit(x), Sp.T.bool(Bool.not(x)), P.bool(x), B.not(ds, j, G.i0(ds, j, Pm.Prim.bool_not{}, g, {==}), x)),
          E.ok2(ds, n, n1(p), w(p, s), Sp.T.word(p, Word.not(p, s)), P.nat(p), P.word(p, s), not(ds, n, i, p, s))), {==})

def and(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_and{}, Pm.Prim.bool_and{}>, m: Nat, a: Word(m), b: Word(m)) -> E.Cl<ds, n, w2(m, a, b), Sp.T.word(m, Word.and(m, a, b))>:
  match i m a b:
    case G.I1.mk{+j, +hb, _} 0n WNil{} WNil{}:
      E.cl(ds, n, w2(0n, WNil{}, WNil{}), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_and{}, [n, j]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{+x, +s} WCon{+y, +t}:
      E.cl(ds, n, w2(1n+p, WCon{x, s}, WCon{y, t}), Sp.T.word(1n+p, WCon{Bool.and(x, y), Word.and(p, s, t)}), G.tm(Pm.Prim.word_and{}, [n, j]),
        wcon(E.f2(j, bit(x), bit(y), Sp.T.bool(Bool.and(x, y))), E.f3(n, n1(p), w(p, s), w(p, t), Sp.T.word(p, Word.and(p, s, t)))), hb, {==},
        (E.ok2(ds, j, bit(x), bit(y), Sp.T.bool(Bool.and(x, y)), P.bool(x), P.bool(y), B.and(ds, j, G.i0(ds, j, Pm.Prim.bool_and{}, g, {==}), x, y)),
          E.ok3(ds, n, n1(p), w(p, s), w(p, t), Sp.T.word(p, Word.and(p, s, t)), P.nat(p), P.word(p, s), P.word(p, t), and(ds, n, i, p, s, t))), {==})

def or(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_or{}, Pm.Prim.bool_or{}>, m: Nat, a: Word(m), b: Word(m)) -> E.Cl<ds, n, w2(m, a, b), Sp.T.word(m, Word.or(m, a, b))>:
  match i m a b:
    case G.I1.mk{+j, +hb, _} 0n WNil{} WNil{}:
      E.cl(ds, n, w2(0n, WNil{}, WNil{}), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_or{}, [n, j]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{+x, +s} WCon{+y, +t}:
      E.cl(ds, n, w2(1n+p, WCon{x, s}, WCon{y, t}), Sp.T.word(1n+p, WCon{Bool.or(x, y), Word.or(p, s, t)}), G.tm(Pm.Prim.word_or{}, [n, j]),
        wcon(E.f2(j, bit(x), bit(y), Sp.T.bool(Bool.or(x, y))), E.f3(n, n1(p), w(p, s), w(p, t), Sp.T.word(p, Word.or(p, s, t)))), hb, {==},
        (E.ok2(ds, j, bit(x), bit(y), Sp.T.bool(Bool.or(x, y)), P.bool(x), P.bool(y), B.or(ds, j, G.i0(ds, j, Pm.Prim.bool_or{}, g, {==}), x, y)),
          E.ok3(ds, n, n1(p), w(p, s), w(p, t), Sp.T.word(p, Word.or(p, s, t)), P.nat(p), P.word(p, s), P.word(p, t), or(ds, n, i, p, s, t))), {==})

def xor(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_xor{}, Pm.Prim.bool_xor{}>, m: Nat, a: Word(m), b: Word(m)) -> E.Cl<ds, n, w2(m, a, b), Sp.T.word(m, Word.xor(m, a, b))>:
  match i m a b:
    case G.I1.mk{+j, +hb, _} 0n WNil{} WNil{}:
      E.cl(ds, n, w2(0n, WNil{}, WNil{}), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_xor{}, [n, j]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{+x, +s} WCon{+y, +t}:
      E.cl(ds, n, w2(1n+p, WCon{x, s}, WCon{y, t}), Sp.T.word(1n+p, WCon{Bool.xor(x, y), Word.xor(p, s, t)}), G.tm(Pm.Prim.word_xor{}, [n, j]),
        wcon(E.f2(j, bit(x), bit(y), Sp.T.bool(Bool.xor(x, y))), E.f3(n, n1(p), w(p, s), w(p, t), Sp.T.word(p, Word.xor(p, s, t)))), hb, {==},
        (E.ok2(ds, j, bit(x), bit(y), Sp.T.bool(Bool.xor(x, y)), P.bool(x), P.bool(y), B.xor(ds, j, G.i1(ds, j, Pm.Prim.bool_xor{}, Pm.Prim.bool_not{}, g, {==}), x, y)),
          E.ok3(ds, n, n1(p), w(p, s), w(p, t), Sp.T.word(p, Word.xor(p, s, t)), P.nat(p), P.word(p, s), P.word(p, t), xor(ds, n, i, p, s, t))), {==})

# Shifts
# ------

def shl_put(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.word_shl_put{}>, m: Nat, +c: Bool, a: Word(m)) ->
  E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(m, a)}], Sp.T.word(m, Word.shl.put(m, c, a))>:
  match i m a:
    case G.I0.mk{+hb} 0n WNil{}:
      E.cl(ds, n, [W.A.l{Sp.T.nat(0n)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(0n, WNil{})}], Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_shl_put{}, [n]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p WCon{+x, +s}:
      E.cl(ds, n, [W.A.l{Sp.T.nat(1n+p)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(1n+p, WCon{x, s})}], Sp.T.word(1n+p, WCon{c, Word.shl.put(p, x, s)}), G.tm(Pm.Prim.word_shl_put{}, [n]),
        wcon(bit(c), E.f3(n, n1(p), bit(x), w(p, s), Sp.T.word(p, Word.shl.put(p, x, s)))), hb, {==},
        (P.bool(c), E.ok3(ds, n, n1(p), bit(x), w(p, s), Sp.T.word(p, Word.shl.put(p, x, s)), P.nat(p), P.bool(x), P.word(p, s), shl_put(ds, n, i, p, x, s))), {==})

def shl(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.word_shl{}, Pm.Prim.word_shl_put{}>, m: Nat, a: Word(m)) -> E.Cl<ds, n, w1(m, a), Sp.T.word(m, Word.shl(m, a))>:
  match i m a:
    case G.I1.mk{+j, hb, _} 0n WNil{}:
      E.cl(ds, n, w1(0n, WNil{}), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_shl{}, [n, j]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I1.mk{+j, hb, g} 1n++p WCon{+x, +s}:
      E.cl(ds, n, w1(1n+p, WCon{x, s}), Sp.T.word(1n+p, WCon{False{}, Word.shl.put(p, x, s)}), G.tm(Pm.Prim.word_shl{}, [n, j]),
        wcon(bit(False{}), E.f3(j, n1(p), bit(x), w(p, s), Sp.T.word(p, Word.shl.put(p, x, s)))), hb, {==},
        ({==}, E.ok3(ds, j, n1(p), bit(x), w(p, s), Sp.T.word(p, Word.shl.put(p, x, s)), P.nat(p), P.bool(x), P.word(p, s), shl_put(ds, j, G.i0(ds, j, Pm.Prim.word_shl_put{}, g, {==}), p, x, s))), {==})

def shr_pad(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.word_shr_pad{}>, m: Nat, a: Word(m)) -> E.Cl<ds, n, w1(m, a), Sp.T.word(1n+m, Word.shr.pad(m, a))>:
  match i m a:
    case G.I0.mk{+hb} 0n WNil{}:
      E.cl(ds, n, w1(0n, WNil{}), Sp.T.word(1n, WCon{False{}, WNil{}}), G.tm(Pm.Prim.word_shr_pad{}, [n]), w(1n, WCon{False{}, WNil{}}), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p WCon{+x, +s}:
      E.cl(ds, n, w1(1n+p, WCon{x, s}), Sp.T.word(2n+p, WCon{x, Word.shr.pad(p, s)}), G.tm(Pm.Prim.word_shr_pad{}, [n]),
        wcon(bit(x), E.f2(n, n1(p), w(p, s), Sp.T.word(1n+p, Word.shr.pad(p, s)))), hb, {==},
        (P.bool(x), E.ok2(ds, n, n1(p), w(p, s), Sp.T.word(1n+p, Word.shr.pad(p, s)), P.nat(p), P.word(p, s), shr_pad(ds, n, i, p, s))), {==})

def shr(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.word_shr{}, Pm.Prim.word_shr_pad{}>, m: Nat, a: Word(m)) -> E.Cl<ds, n, w1(m, a), Sp.T.word(m, Word.shr(m, a))>:
  match i m a:
    case G.I1.mk{+j, hb, _} 0n WNil{}:
      E.cl(ds, n, w1(0n, WNil{}), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_shr{}, [n, j]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I1.mk{+j, hb, g} 1n++p WCon{+x, +s}:
      E.cl(ds, n, w1(1n+p, WCon{x, s}), Sp.T.word(1n+p, Word.shr.pad(p, s)), G.tm(Pm.Prim.word_shr{}, [n, j]),
        E.f2(j, n1(p), w(p, s), Sp.T.word(1n+p, Word.shr.pad(p, s))), hb, {==},
        E.ok2(ds, j, n1(p), w(p, s), Sp.T.word(1n+p, Word.shr.pad(p, s)), P.nat(p), P.word(p, s), shr_pad(ds, j, G.i0(ds, j, Pm.Prim.word_shr_pad{}, g, {==}), p, s)), {==})

# Comparison and counting
# -----------------------

def cmp_fin(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.word_cmp_fin{}, Pm.Prim.bool_cmp{}>, +a: Bool, +b: Bool, c: Cmp) ->
  E.Cl<ds, n, [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.cmp(c)}], Sp.T.cmp(Word.cmp.fin(a, b, c))>:
  match i c:
    case G.I1.mk{+j, hb, _} LT{}:
      E.cl(ds, n, [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.cmp(LT{})}], Sp.T.cmp(LT{}), G.tm(Pm.Prim.word_cmp_fin{}, [n, j]), E.X.v{Sp.T.cmp(LT{})}, hb, {==}, {==}, {==})
    case G.I1.mk{+j, hb, _} GT{}:
      E.cl(ds, n, [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.cmp(GT{})}], Sp.T.cmp(GT{}), G.tm(Pm.Prim.word_cmp_fin{}, [n, j]), E.X.v{Sp.T.cmp(GT{})}, hb, {==}, {==}, {==})
    case G.I1.mk{+j, hb, g} EQ{}:
      E.cl(ds, n, [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.cmp(EQ{})}], Sp.T.cmp(Bool.cmp(a, b)), G.tm(Pm.Prim.word_cmp_fin{}, [n, j]), E.f2(j, bit(a), bit(b), Sp.T.cmp(Bool.cmp(a, b))), hb, {==},
        E.ok2(ds, j, bit(a), bit(b), Sp.T.cmp(Bool.cmp(a, b)), P.bool(a), P.bool(b), B.cmp(ds, j, G.i0(ds, j, Pm.Prim.bool_cmp{}, g, {==}), a, b)), {==})

def cmp(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_cmp{}, Pm.Prim.word_cmp_fin{}>, m: Nat, a: Word(m), b: Word(m)) -> E.Cl<ds, n, w2(m, a, b), Sp.T.cmp(Word.cmp(m, a, b))>:
  match i m a b:
    case G.I1.mk{+j, +hb, _} 0n WNil{} WNil{}:
      E.cl(ds, n, w2(0n, WNil{}, WNil{}), Sp.T.cmp(EQ{}), G.tm(Pm.Prim.word_cmp{}, [n, j]), E.X.v{Sp.T.cmp(EQ{})}, hb, {==}, {==}, {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{+x, +s} WCon{+y, +t}:
      +r = E.f3(n, n1(p), w(p, s), w(p, t), Sp.T.cmp(Word.cmp(p, s, t)))
      E.cl(ds, n, w2(1n+p, WCon{x, s}, WCon{y, t}), Sp.T.cmp(Word.cmp.fin(x, y, Word.cmp(p, s, t))), G.tm(Pm.Prim.word_cmp{}, [n, j]),
        E.f3(j, bit(x), bit(y), r, Sp.T.cmp(Word.cmp.fin(x, y, Word.cmp(p, s, t)))), hb, {==},
        E.ok3(ds, j, bit(x), bit(y), r, Sp.T.cmp(Word.cmp.fin(x, y, Word.cmp(p, s, t))), P.bool(x), P.bool(y),
          E.ok3(ds, n, n1(p), w(p, s), w(p, t), Sp.T.cmp(Word.cmp(p, s, t)), P.nat(p), P.word(p, s), P.word(p, t), cmp(ds, n, i, p, s, t)),
          cmp_fin(ds, j, G.i1(ds, j, Pm.Prim.word_cmp_fin{}, Pm.Prim.bool_cmp{}, g, {==}), x, y, Word.cmp(p, s, t))), {==})

def inc(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.word_inc{}>, m: Nat, a: Word(m)) -> E.Cl<ds, n, w1(m, a), Sp.T.word(m, Word.inc(m, a))>:
  match i m a:
    case G.I0.mk{+hb} 0n WNil{}:
      E.cl(ds, n, w1(0n, WNil{}), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_inc{}, [n]), w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p WCon{False{}, +s}:
      E.cl(ds, n, w1(1n+p, WCon{False{}, s}), Sp.T.word(1n+p, WCon{True{}, s}), G.tm(Pm.Prim.word_inc{}, [n]), w(1n+p, WCon{True{}, s}), hb, {==}, P.word(1n+p, WCon{True{}, s}), {==})
    case G.I0.mk{+hb} 1n++p WCon{True{}, +s}:
      E.cl(ds, n, w1(1n+p, WCon{True{}, s}), Sp.T.word(1n+p, WCon{False{}, Word.inc(p, s)}), G.tm(Pm.Prim.word_inc{}, [n]),
        wcon(bit(False{}), E.f2(n, n1(p), w(p, s), Sp.T.word(p, Word.inc(p, s)))), hb, {==},
        ({==}, E.ok2(ds, n, n1(p), w(p, s), Sp.T.word(p, Word.inc(p, s)), P.nat(p), P.word(p, s), inc(ds, n, i, p, s))), {==})

def to_nat(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_to_nat{}, Pm.Prim.nat_double{}>, m: Nat, a: Word(m)) -> E.Cl<ds, n, w1(m, a), Sp.T.nat(Word.to_nat(m, a))>:
  match i m a:
    case G.I1.mk{+j, +hb, _} 0n WNil{}:
      E.cl(ds, n, w1(0n, WNil{}), Sp.T.nat(0n), G.tm(Pm.Prim.word_to_nat{}, [n, j]), n1(0n), hb, {==}, {==}, {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{False{}, +s}:
      +r = E.f2(n, n1(p), w(p, s), Sp.T.nat(Word.to_nat(p, s)))
      E.cl(ds, n, w1(1n+p, WCon{False{}, s}), Sp.T.nat(Nat.double(Word.to_nat(p, s))), G.tm(Pm.Prim.word_to_nat{}, [n, j]), E.f1(j, r, Sp.T.nat(Nat.double(Word.to_nat(p, s)))), hb, {==},
        E.ok1(ds, j, r, Sp.T.nat(Nat.double(Word.to_nat(p, s))), E.ok2(ds, n, n1(p), w(p, s), Sp.T.nat(Word.to_nat(p, s)), P.nat(p), P.word(p, s), to_nat(ds, n, i, p, s)),
          N.double(ds, j, G.i0(ds, j, Pm.Prim.nat_double{}, g, {==}), Word.to_nat(p, s))), {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{True{}, +s}:
      +r = E.f2(n, n1(p), w(p, s), Sp.T.nat(Word.to_nat(p, s)))
      E.cl(ds, n, w1(1n+p, WCon{True{}, s}), Sp.T.nat(1n+Nat.double(Word.to_nat(p, s))), G.tm(Pm.Prim.word_to_nat{}, [n, j]), E.X.c1{Sp.Name.succ(), E.f1(j, r, Sp.T.nat(Nat.double(Word.to_nat(p, s))))}, hb, {==},
        E.ok1(ds, j, r, Sp.T.nat(Nat.double(Word.to_nat(p, s))), E.ok2(ds, n, n1(p), w(p, s), Sp.T.nat(Word.to_nat(p, s)), P.nat(p), P.word(p, s), to_nat(ds, n, i, p, s)),
          N.double(ds, j, G.i0(ds, j, Pm.Prim.nat_double{}, g, {==}), Word.to_nat(p, s))), {==})

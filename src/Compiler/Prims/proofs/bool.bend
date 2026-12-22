# Prims: the functions of Bool and Cmp
# ====================================

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./ctx.bend as C
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P

def b1(a: Bool) -> List<&2, W.A>:
  [W.A.l{Sp.T.bool(a)}]

def b2(a: Bool, b: Bool) -> List<&2, W.A>:
  [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}]

def not(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.bool_not{}>, a: Bool) -> E.Cl<ds, n, b1(a), Sp.T.bool(Bool.not(a))>:
  match i a:
    case G.I0.mk{+hb} False{}:
      E.cl(ds, n, b1(False{}), Sp.T.bool(True{}), G.tm(Pm.Prim.bool_not{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} True{}:
      E.cl(ds, n, b1(True{}), Sp.T.bool(False{}), G.tm(Pm.Prim.bool_not{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})

def and(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.bool_and{}>, a: Bool, +b: Bool) -> E.Cl<ds, n, b2(a, b), Sp.T.bool(Bool.and(a, b))>:
  match i a:
    case G.I0.mk{+hb} False{}:
      E.cl(ds, n, b2(False{}, b), Sp.T.bool(False{}), G.tm(Pm.Prim.bool_and{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} True{}:
      E.cl(ds, n, b2(True{}, b), Sp.T.bool(b), G.tm(Pm.Prim.bool_and{}, [n]), E.X.v{Sp.T.bool(b)}, hb, {==}, P.bool(b), {==})

def or(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.bool_or{}>, a: Bool, +b: Bool) -> E.Cl<ds, n, b2(a, b), Sp.T.bool(Bool.or(a, b))>:
  match i a:
    case G.I0.mk{+hb} False{}:
      E.cl(ds, n, b2(False{}, b), Sp.T.bool(b), G.tm(Pm.Prim.bool_or{}, [n]), E.X.v{Sp.T.bool(b)}, hb, {==}, P.bool(b), {==})
    case G.I0.mk{+hb} True{}:
      E.cl(ds, n, b2(True{}, b), Sp.T.bool(True{}), G.tm(Pm.Prim.bool_or{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})

def xor(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.bool_xor{}, Pm.Prim.bool_not{}>, a: Bool, +b: Bool) -> E.Cl<ds, n, b2(a, b), Sp.T.bool(Bool.xor(a, b))>:
  match i a:
    case G.I1.mk{+j, +hb, _} False{}:
      E.cl(ds, n, b2(False{}, b), Sp.T.bool(b), G.tm(Pm.Prim.bool_xor{}, [n, j]), E.X.v{Sp.T.bool(b)}, hb, {==}, P.bool(b), {==})
    case G.I1.mk{+j, +hb, +g} True{}:
      E.cl(ds, n, b2(True{}, b), Sp.T.bool(Bool.not(b)), G.tm(Pm.Prim.bool_xor{}, [n, j]), E.f1(j, E.X.v{Sp.T.bool(b)}, Sp.T.bool(Bool.not(b))), hb, {==},
        E.ok1(ds, j, E.X.v{Sp.T.bool(b)}, Sp.T.bool(Bool.not(b)), P.bool(b), not(ds, j, G.i0(ds, j, Pm.Prim.bool_not{}, g, {==}), b)), {==})

def cmp(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.bool_cmp{}>, a: Bool, b: Bool) -> E.Cl<ds, n, b2(a, b), Sp.T.cmp(Bool.cmp(a, b))>:
  match i a b:
    case G.I0.mk{+hb} False{} False{}:
      E.cl(ds, n, b2(False{}, False{}), Sp.T.cmp(EQ{}), G.tm(Pm.Prim.bool_cmp{}, [n]), E.X.v{Sp.T.cmp(EQ{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} False{} True{}:
      E.cl(ds, n, b2(False{}, True{}), Sp.T.cmp(LT{}), G.tm(Pm.Prim.bool_cmp{}, [n]), E.X.v{Sp.T.cmp(LT{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} True{} False{}:
      E.cl(ds, n, b2(True{}, False{}), Sp.T.cmp(GT{}), G.tm(Pm.Prim.bool_cmp{}, [n]), E.X.v{Sp.T.cmp(GT{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} True{} True{}:
      E.cl(ds, n, b2(True{}, True{}), Sp.T.cmp(EQ{}), G.tm(Pm.Prim.bool_cmp{}, [n]), E.X.v{Sp.T.cmp(EQ{})}, hb, {==}, {==}, {==})

# the pair of two Bools
def two(a: Bool, b: Bool) -> Bk.Term:
  E.pair(Bk.Term.Lab{Pm.Name.tuple()}, E.pair(Sp.T.bool(a), E.pair(Sp.T.bool(b), E.unit())))

def b3(a: Bool, b: Bool, c: Bool) -> List<&2, W.A>:
  [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}, W.A.l{Sp.T.bool(c)}]

# the sum and the carry of the bits a, b and c
def sum(a: Bool, +b: Bool, +c: Bool) -> Bool:
  match a:
    case False{}:
      Bool.xor(b, c)
    case True{}:
      Bool.not(Bool.xor(b, c))

def carry(a: Bool, b: Bool, c: Bool) -> Bool:
  match a:
    case False{}:
      Bool.and(b, c)
    case True{}:
      Bool.or(b, c)

def full_add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I4<ds, n, Pm.Prim.bool_full_add{}, Pm.Prim.bool_xor{}, Pm.Prim.bool_and{}, Pm.Prim.bool_not{}, Pm.Prim.bool_or{}>, a: Bool, +b: Bool, +c: Bool) ->
  E.Cl<ds, n, b3(a, b, c), two(sum(a, b, c), carry(a, b, c))>:
  match i a:
    case G.I4.mk{+j, +k, +l, +m, +hb, +gx, +ga, _, _} False{}:
      +x = {E.X.v{Sp.T.bool(b)} : E.X}
      +y = {E.X.v{Sp.T.bool(c)} : E.X}
      +s = E.f2(j, x, y, Sp.T.bool(Bool.xor(b, c)))
      +t = E.f2(k, x, y, Sp.T.bool(Bool.and(b, c)))
      E.cl(ds, n, b3(False{}, b, c), two(Bool.xor(b, c), Bool.and(b, c)), G.tm(Pm.Prim.bool_full_add{}, [n, j, k, l, m]), E.X.c2{Pm.Name.tuple(), s, t}, hb, {==},
        (E.ok2(ds, j, x, y, Sp.T.bool(Bool.xor(b, c)), P.bool(b), P.bool(c), xor(ds, j, G.i1(ds, j, Pm.Prim.bool_xor{}, Pm.Prim.bool_not{}, gx, {==}), b, c)),
          E.ok2(ds, k, x, y, Sp.T.bool(Bool.and(b, c)), P.bool(b), P.bool(c), and(ds, k, G.i0(ds, k, Pm.Prim.bool_and{}, ga, {==}), b, c))), {==})
    case G.I4.mk{+j, +k, +l, +m, +hb, +gx, _, +gn, +go} True{}:
      +x = {E.X.v{Sp.T.bool(b)} : E.X}
      +y = {E.X.v{Sp.T.bool(c)} : E.X}
      +s = E.f2(j, x, y, Sp.T.bool(Bool.xor(b, c)))
      +t = E.f2(m, x, y, Sp.T.bool(Bool.or(b, c)))
      E.cl(ds, n, b3(True{}, b, c), two(Bool.not(Bool.xor(b, c)), Bool.or(b, c)), G.tm(Pm.Prim.bool_full_add{}, [n, j, k, l, m]), E.X.c2{Pm.Name.tuple(), E.f1(l, s, Sp.T.bool(Bool.not(Bool.xor(b, c)))), t}, hb, {==},
        (E.ok1(ds, l, s, Sp.T.bool(Bool.not(Bool.xor(b, c))),
            E.ok2(ds, j, x, y, Sp.T.bool(Bool.xor(b, c)), P.bool(b), P.bool(c), xor(ds, j, G.i1(ds, j, Pm.Prim.bool_xor{}, Pm.Prim.bool_not{}, gx, {==}), b, c)),
            not(ds, l, G.i0(ds, l, Pm.Prim.bool_not{}, gn, {==}), Bool.xor(b, c))),
          E.ok2(ds, m, x, y, Sp.T.bool(Bool.or(b, c)), P.bool(b), P.bool(c), or(ds, m, G.i0(ds, m, Pm.Prim.bool_or{}, go, {==}), b, c))), {==})

# pick at the type T, on two numbers
def pick(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.bool_pick{}>, +T: Bk.Term, c: Bool, +a: U32, +b: U32) ->
  E.Cl<ds, n, [W.A.d{T}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(Bool.pick(U32, c, a, b))>:
  match i c:
    case G.I0.mk{+hb} False{}:
      E.cl(ds, n, [W.A.d{T}, W.A.l{Sp.T.bool(False{})}, W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(b), G.tm(Pm.Prim.bool_pick{}, [n]), E.X.v{Sp.T.u32(b)}, hb, {==}, P.u32(b), {==})
    case G.I0.mk{+hb} True{}:
      E.cl(ds, n, [W.A.d{T}, W.A.l{Sp.T.bool(True{})}, W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(a), G.tm(Pm.Prim.bool_pick{}, [n]), E.X.v{Sp.T.u32(a)}, hb, {==}, P.u32(a), {==})

# Cmp
# ---

def is_eq(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.cmp_is_eq{}>, c: Cmp) -> E.Cl<ds, n, [W.A.l{Sp.T.cmp(c)}], Sp.T.bool(Cmp.is_eq(c))>:
  match i c:
    case G.I0.mk{+hb} LT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(LT{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_eq{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} EQ{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(EQ{})}], Sp.T.bool(True{}), G.tm(Pm.Prim.cmp_is_eq{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} GT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(GT{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_eq{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})

def is_lt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.cmp_is_lt{}>, c: Cmp) -> E.Cl<ds, n, [W.A.l{Sp.T.cmp(c)}], Sp.T.bool(Cmp.is_lt(c))>:
  match i c:
    case G.I0.mk{+hb} LT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(LT{})}], Sp.T.bool(True{}), G.tm(Pm.Prim.cmp_is_lt{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} EQ{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(EQ{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_lt{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} GT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(GT{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_lt{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})

def is_le(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.cmp_is_le{}>, c: Cmp) -> E.Cl<ds, n, [W.A.l{Sp.T.cmp(c)}], Sp.T.bool(Cmp.is_le(c))>:
  match i c:
    case G.I0.mk{+hb} LT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(LT{})}], Sp.T.bool(True{}), G.tm(Pm.Prim.cmp_is_le{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} EQ{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(EQ{})}], Sp.T.bool(True{}), G.tm(Pm.Prim.cmp_is_le{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} GT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(GT{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_le{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})

def is_gt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.cmp_is_gt{}>, c: Cmp) -> E.Cl<ds, n, [W.A.l{Sp.T.cmp(c)}], Sp.T.bool(Cmp.is_gt(c))>:
  match i c:
    case G.I0.mk{+hb} LT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(LT{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_gt{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} EQ{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(EQ{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_gt{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} GT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(GT{})}], Sp.T.bool(True{}), G.tm(Pm.Prim.cmp_is_gt{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})

def is_ge(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.cmp_is_ge{}>, c: Cmp) -> E.Cl<ds, n, [W.A.l{Sp.T.cmp(c)}], Sp.T.bool(Cmp.is_ge(c))>:
  match i c:
    case G.I0.mk{+hb} LT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(LT{})}], Sp.T.bool(False{}), G.tm(Pm.Prim.cmp_is_ge{}, [n]), E.X.v{Sp.T.bool(False{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} EQ{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(EQ{})}], Sp.T.bool(True{}), G.tm(Pm.Prim.cmp_is_ge{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} GT{}:
      E.cl(ds, n, [W.A.l{Sp.T.cmp(GT{})}], Sp.T.bool(True{}), G.tm(Pm.Prim.cmp_is_ge{}, [n]), E.X.v{Sp.T.bool(True{})}, hb, {==}, {==}, {==})

# Prims: the functions of Nat
# ===========================

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./bool.bend as B

def n2(a: Nat, b: Nat) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(a)}, W.A.l{Sp.T.nat(b)}]

def v(n: Nat) -> E.X:
  E.X.v{Sp.T.nat(n)}

def double(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_double{}>, a: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(a)}], Sp.T.nat(Nat.double(a))>:
  match i a:
    case G.I0.mk{+hb} 0n:
      E.cl(ds, n, [W.A.l{Sp.T.nat(0n)}], Sp.T.nat(0n), G.tm(Pm.Prim.nat_double{}, [n]), v(0n), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p:
      E.cl(ds, n, [W.A.l{Sp.T.nat(1n+p)}], Sp.T.nat(2n+Nat.double(p)), G.tm(Pm.Prim.nat_double{}, [n]),
        E.X.c1{Sp.Name.succ(), E.X.c1{Sp.Name.succ(), E.f1(n, v(p), Sp.T.nat(Nat.double(p)))}}, hb, {==},
        E.ok1(ds, n, v(p), Sp.T.nat(Nat.double(p)), P.nat(p), double(ds, n, i, p)), {==})

def add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_add{}>, a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.nat(Nat.add(a, b))>:
  match i a:
    case G.I0.mk{+hb} 0n:
      E.cl(ds, n, n2(0n, b), Sp.T.nat(b), G.tm(Pm.Prim.nat_add{}, [n]), v(b), hb, {==}, P.nat(b), {==})
    case G.I0.mk{+hb} 1n++p:
      E.cl(ds, n, n2(1n+p, b), Sp.T.nat(1n+Nat.add(p, b)), G.tm(Pm.Prim.nat_add{}, [n]), E.X.c1{Sp.Name.succ(), E.f2(n, v(p), v(b), Sp.T.nat(Nat.add(p, b)))}, hb, {==},
        E.ok2(ds, n, v(p), v(b), Sp.T.nat(Nat.add(p, b)), P.nat(p), P.nat(b), add(ds, n, i, p, b)), {==})

def sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_sub{}>, a: Nat, b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.nat(Nat.sub(a, b))>:
  match i a b:
    case G.I0.mk{+hb} 0n +b0:
      E.cl(ds, n, n2(0n, b0), Sp.T.nat(0n), G.tm(Pm.Prim.nat_sub{}, [n]), v(0n), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p 0n:
      E.cl(ds, n, n2(1n+p, 0n), Sp.T.nat(1n+p), G.tm(Pm.Prim.nat_sub{}, [n]), v(1n+p), hb, {==}, P.nat(1n+p), {==})
    case G.I0.mk{+hb} 1n++p 1n++q:
      E.cl(ds, n, n2(1n+p, 1n+q), Sp.T.nat(Nat.sub(p, q)), G.tm(Pm.Prim.nat_sub{}, [n]), E.f2(n, v(p), v(q), Sp.T.nat(Nat.sub(p, q))), hb, {==},
        E.ok2(ds, n, v(p), v(q), Sp.T.nat(Nat.sub(p, q)), P.nat(p), P.nat(q), sub(ds, n, i, p, q)), {==})

def mul(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.nat_mul{}, Pm.Prim.nat_add{}>, a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.nat(Nat.mul(a, b))>:
  match i a:
    case G.I1.mk{+j, +hb, _} 0n:
      E.cl(ds, n, n2(0n, b), Sp.T.nat(0n), G.tm(Pm.Prim.nat_mul{}, [n, j]), v(0n), hb, {==}, {==}, {==})
    case G.I1.mk{+j, +hb, +g} 1n++p:
      +r = {E.X.f{n, E.X.arg{Bk.Quan.Q1{}, v(p), E.X.arg{Bk.Quan.Q2{}, v(b), E.X.nil{}}}, Sp.T.nat(Nat.mul(p, b))} : E.X}
      E.cl(ds, n, n2(1n+p, b), Sp.T.nat(Nat.add(b, Nat.mul(p, b))), G.tm(Pm.Prim.nat_mul{}, [n, j]), E.f2(j, v(b), r, Sp.T.nat(Nat.add(b, Nat.mul(p, b)))), hb, {==},
        E.ok2(ds, j, v(b), r, Sp.T.nat(Nat.add(b, Nat.mul(p, b))), P.nat(b), ((({==}, P.nat(p)), (({==}, P.nat(b)), Unit{})), mul(ds, n, i, p, b)),
          add(ds, j, G.i0(ds, j, Pm.Prim.nat_add{}, g, {==}), b, Nat.mul(p, b))), {==})

def cmp(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_cmp{}>, a: Nat, b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.cmp(Nat.cmp(a, b))>:
  match i a b:
    case G.I0.mk{+hb} 0n 0n:
      E.cl(ds, n, n2(0n, 0n), Sp.T.cmp(EQ{}), G.tm(Pm.Prim.nat_cmp{}, [n]), E.X.v{Sp.T.cmp(EQ{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 0n 1n++q:
      E.cl(ds, n, n2(0n, 1n+q), Sp.T.cmp(LT{}), G.tm(Pm.Prim.nat_cmp{}, [n]), E.X.v{Sp.T.cmp(LT{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p 0n:
      E.cl(ds, n, n2(1n+p, 0n), Sp.T.cmp(GT{}), G.tm(Pm.Prim.nat_cmp{}, [n]), E.X.v{Sp.T.cmp(GT{})}, hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p 1n++q:
      E.cl(ds, n, n2(1n+p, 1n+q), Sp.T.cmp(Nat.cmp(p, q)), G.tm(Pm.Prim.nat_cmp{}, [n]), E.f2(n, v(p), v(q), Sp.T.cmp(Nat.cmp(p, q))), hb, {==},
        E.ok2(ds, n, v(p), v(q), Sp.T.cmp(Nat.cmp(p, q)), P.nat(p), P.nat(q), cmp(ds, n, i, p, q)), {==})

def min(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_min{}>, a: Nat, b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.nat(Nat.min(a, b))>:
  match i a b:
    case G.I0.mk{+hb} 0n +b0:
      E.cl(ds, n, n2(0n, b0), Sp.T.nat(0n), G.tm(Pm.Prim.nat_min{}, [n]), v(0n), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p 0n:
      E.cl(ds, n, n2(1n+p, 0n), Sp.T.nat(0n), G.tm(Pm.Prim.nat_min{}, [n]), v(0n), hb, {==}, {==}, {==})
    case G.I0.mk{+hb} 1n++p 1n++q:
      E.cl(ds, n, n2(1n+p, 1n+q), Sp.T.nat(1n+Nat.min(p, q)), G.tm(Pm.Prim.nat_min{}, [n]),
        E.X.c1{Sp.Name.succ(), E.X.f{n, E.X.arg{Bk.Quan.Q2{}, v(p), E.X.arg{Bk.Quan.Q2{}, v(q), E.X.nil{}}}, Sp.T.nat(Nat.min(p, q))}}, hb, {==},
        ((({==}, P.nat(p)), (({==}, P.nat(q)), Unit{})), min(ds, n, i, p, q)), {==})

def max(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_max{}>, a: Nat, b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.nat(Nat.max(a, b))>:
  match i a b:
    case G.I0.mk{+hb} 0n +b0:
      E.cl(ds, n, n2(0n, b0), Sp.T.nat(b0), G.tm(Pm.Prim.nat_max{}, [n]), v(b0), hb, {==}, P.nat(b0), {==})
    case G.I0.mk{+hb} 1n++p 0n:
      E.cl(ds, n, n2(1n+p, 0n), Sp.T.nat(1n+p), G.tm(Pm.Prim.nat_max{}, [n]), v(1n+p), hb, {==}, P.nat(1n+p), {==})
    case G.I0.mk{+hb} 1n++p 1n++q:
      E.cl(ds, n, n2(1n+p, 1n+q), Sp.T.nat(1n+Nat.max(p, q)), G.tm(Pm.Prim.nat_max{}, [n]),
        E.X.c1{Sp.Name.succ(), E.X.f{n, E.X.arg{Bk.Quan.Q2{}, v(p), E.X.arg{Bk.Quan.Q2{}, v(q), E.X.nil{}}}, Sp.T.nat(Nat.max(p, q))}}, hb, {==},
        ((({==}, P.nat(p)), (({==}, P.nat(q)), Unit{})), max(ds, n, i, p, q)), {==})

# Comparisons
# -----------

def is_eq(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.nat_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.nat_cmp{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.bool(Nat.is_eq(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)))
      E.cl(ds, n, n2(a, b), Sp.T.bool(Nat.is_eq(a, b)), G.tm(Pm.Prim.nat_is_eq{}, [n, j, k]), E.f1(j, c, Sp.T.bool(Nat.is_eq(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(Nat.is_eq(a, b)),
          E.ok2(ds, k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)), P.nat(a), P.nat(b), cmp(ds, k, G.i0(ds, k, Pm.Prim.nat_cmp{}, gn, {==}), a, b)),
          B.is_eq(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_eq{}, gc, {==}), Nat.cmp(a, b))), {==})

def is_lt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.nat_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.nat_cmp{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.bool(Nat.is_lt(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)))
      E.cl(ds, n, n2(a, b), Sp.T.bool(Nat.is_lt(a, b)), G.tm(Pm.Prim.nat_is_lt{}, [n, j, k]), E.f1(j, c, Sp.T.bool(Nat.is_lt(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(Nat.is_lt(a, b)),
          E.ok2(ds, k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)), P.nat(a), P.nat(b), cmp(ds, k, G.i0(ds, k, Pm.Prim.nat_cmp{}, gn, {==}), a, b)),
          B.is_lt(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_lt{}, gc, {==}), Nat.cmp(a, b))), {==})

def is_le(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.nat_is_le{}, Pm.Prim.cmp_is_le{}, Pm.Prim.nat_cmp{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.bool(Nat.is_le(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)))
      E.cl(ds, n, n2(a, b), Sp.T.bool(Nat.is_le(a, b)), G.tm(Pm.Prim.nat_is_le{}, [n, j, k]), E.f1(j, c, Sp.T.bool(Nat.is_le(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(Nat.is_le(a, b)),
          E.ok2(ds, k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)), P.nat(a), P.nat(b), cmp(ds, k, G.i0(ds, k, Pm.Prim.nat_cmp{}, gn, {==}), a, b)),
          B.is_le(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_le{}, gc, {==}), Nat.cmp(a, b))), {==})

def is_gt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.nat_is_gt{}, Pm.Prim.cmp_is_gt{}, Pm.Prim.nat_cmp{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.bool(Nat.is_gt(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)))
      E.cl(ds, n, n2(a, b), Sp.T.bool(Nat.is_gt(a, b)), G.tm(Pm.Prim.nat_is_gt{}, [n, j, k]), E.f1(j, c, Sp.T.bool(Nat.is_gt(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(Nat.is_gt(a, b)),
          E.ok2(ds, k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)), P.nat(a), P.nat(b), cmp(ds, k, G.i0(ds, k, Pm.Prim.nat_cmp{}, gn, {==}), a, b)),
          B.is_gt(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_gt{}, gc, {==}), Nat.cmp(a, b))), {==})

def is_ge(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.nat_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.nat_cmp{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.bool(Nat.is_ge(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)))
      E.cl(ds, n, n2(a, b), Sp.T.bool(Nat.is_ge(a, b)), G.tm(Pm.Prim.nat_is_ge{}, [n, j, k]), E.f1(j, c, Sp.T.bool(Nat.is_ge(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(Nat.is_ge(a, b)),
          E.ok2(ds, k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)), P.nat(a), P.nat(b), cmp(ds, k, G.i0(ds, k, Pm.Prim.nat_cmp{}, gn, {==}), a, b)),
          B.is_ge(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_ge{}, gc, {==}), Nat.cmp(a, b))), {==})

def is_ne(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I3<ds, n, Pm.Prim.nat_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.nat_cmp{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, n2(a, b), Sp.T.bool(Nat.is_ne(a, b))>:
  match i:
    case G.I3.mk{+l, +j, +k, hb, gb, gc, gn}:
      +c = E.f2(k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)))
      +e = E.f1(j, c, Sp.T.bool(Cmp.is_eq(Nat.cmp(a, b))))
      E.cl(ds, n, n2(a, b), Sp.T.bool(Nat.is_ne(a, b)), G.tm(Pm.Prim.nat_is_ne{}, [n, l, j, k]), E.f1(l, e, Sp.T.bool(Nat.is_ne(a, b))), hb, {==},
        E.ok1(ds, l, e, Sp.T.bool(Nat.is_ne(a, b)),
          E.ok1(ds, j, c, Sp.T.bool(Cmp.is_eq(Nat.cmp(a, b))),
            E.ok2(ds, k, v(a), v(b), Sp.T.cmp(Nat.cmp(a, b)), P.nat(a), P.nat(b), cmp(ds, k, G.i0(ds, k, Pm.Prim.nat_cmp{}, gn, {==}), a, b)),
            B.is_eq(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_eq{}, gc, {==}), Nat.cmp(a, b))),
          B.not(ds, l, G.i0(ds, l, Pm.Prim.bool_not{}, gb, {==}), Cmp.is_eq(Nat.cmp(a, b)))), {==})

# Prims: the functions of U32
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
import ./nat.bend as N
import ./word.bend as Wd
import ./sum.bend as S
import ../../../Shared/proofs/nums.bend as Nu

def u1(a: U32) -> List<&2, W.A>:
  [W.A.l{Sp.T.u32(a)}]

def u2(a: U32, b: U32) -> List<&2, W.A>:
  [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}]

def u(a: U32) -> E.X:
  E.X.v{Sp.T.u32(a)}

def n32() -> E.X:
  Wd.n1(Nu.n32())

# the constant 0
def lit0(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_lit0{}>) -> E.Cl<ds, n, [], Sp.T.u32(0)>:
  match i:
    case G.I0.mk{hb}:
      E.cl(ds, n, [], Sp.T.u32(0), G.tm(Pm.Prim.u32_lit0{}, [n]), u(0), hb, {==}, P.u32(0), {==})

# One number
# ----------

def inc(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_inc{}, Pm.Prim.word_inc{}>, a: U32) -> E.Cl<ds, n, u1(a), Sp.T.u32(U32.inc(a))>:
  match i a:
    case G.I1.mk{+j, hb, g} U32{+x}:
      +r = {Sp.T.word(Nu.n32(), Word.inc(Nu.n32(), x)) : Bk.Term}
      E.cl(ds, n, u1(U32{x}), Sp.T.u32(U32{Word.inc(Nu.n32(), x)}), G.tm(Pm.Prim.u32_inc{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f2(j, n32(), Wd.w(Nu.n32(), x), r)}, hb, {==},
        E.ok2(ds, j, n32(), Wd.w(Nu.n32(), x), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), Wd.inc(ds, j, G.i0(ds, j, Pm.Prim.word_inc{}, g, {==}), Nu.n32(), x)), {==})

def shl(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_shl{}, Pm.Prim.word_shl{}>, a: U32) -> E.Cl<ds, n, u1(a), Sp.T.u32(U32.shl(a))>:
  match i a:
    case G.I1.mk{+j, hb, g} U32{+x}:
      +r = {Sp.T.word(Nu.n32(), Word.shl(Nu.n32(), x)) : Bk.Term}
      E.cl(ds, n, u1(U32{x}), Sp.T.u32(U32{Word.shl(Nu.n32(), x)}), G.tm(Pm.Prim.u32_shl{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f2(j, n32(), Wd.w(Nu.n32(), x), r)}, hb, {==},
        E.ok2(ds, j, n32(), Wd.w(Nu.n32(), x), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), Wd.shl(ds, j, G.i1(ds, j, Pm.Prim.word_shl{}, Pm.Prim.word_shl_put{}, g, {==}), Nu.n32(), x)), {==})

def shr(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_shr{}, Pm.Prim.word_shr{}>, a: U32) -> E.Cl<ds, n, u1(a), Sp.T.u32(U32.shr(a))>:
  match i a:
    case G.I1.mk{+j, hb, g} U32{+x}:
      +r = {Sp.T.word(Nu.n32(), Word.shr(Nu.n32(), x)) : Bk.Term}
      E.cl(ds, n, u1(U32{x}), Sp.T.u32(U32{Word.shr(Nu.n32(), x)}), G.tm(Pm.Prim.u32_shr{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f2(j, n32(), Wd.w(Nu.n32(), x), r)}, hb, {==},
        E.ok2(ds, j, n32(), Wd.w(Nu.n32(), x), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), Wd.shr(ds, j, G.i1(ds, j, Pm.Prim.word_shr{}, Pm.Prim.word_shr_pad{}, g, {==}), Nu.n32(), x)), {==})

def not(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_not{}, Pm.Prim.word_not{}>, a: U32) -> E.Cl<ds, n, u1(a), Sp.T.u32(U32.not(a))>:
  match i a:
    case G.I1.mk{+j, hb, g} U32{+x}:
      +r = {Sp.T.word(Nu.n32(), Word.not(Nu.n32(), x)) : Bk.Term}
      E.cl(ds, n, u1(U32{x}), Sp.T.u32(U32{Word.not(Nu.n32(), x)}), G.tm(Pm.Prim.u32_not{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f2(j, n32(), Wd.w(Nu.n32(), x), r)}, hb, {==},
        E.ok2(ds, j, n32(), Wd.w(Nu.n32(), x), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), Wd.not(ds, j, G.i1(ds, j, Pm.Prim.word_not{}, Pm.Prim.bool_not{}, g, {==}), Nu.n32(), x)), {==})

def to_nat(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_to_nat{}, Pm.Prim.word_to_nat{}>, a: U32) -> E.Cl<ds, n, u1(a), Sp.T.nat(U32.to_nat(a))>:
  match i a:
    case G.I1.mk{+j, hb, g} U32{+x}:
      +r = {Sp.T.nat(Word.to_nat(Nu.n32(), x)) : Bk.Term}
      E.cl(ds, n, u1(U32{x}), r, G.tm(Pm.Prim.u32_to_nat{}, [n, j]), E.f2(j, n32(), Wd.w(Nu.n32(), x), r), hb, {==},
        E.ok2(ds, j, n32(), Wd.w(Nu.n32(), x), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), Wd.to_nat(ds, j, G.i1(ds, j, Pm.Prim.word_to_nat{}, Pm.Prim.nat_double{}, g, {==}), Nu.n32(), x)), {==})

def from_nat(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I2<ds, n, Pm.Prim.u32_from_nat{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_inc{}>, m: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}], Sp.T.u32(U32.from_nat(m))>:
  match i m:
    case G.I2.mk{+j, +k, +hb, +gz, _} 0n:
      E.cl(ds, n, [W.A.l{Sp.T.nat(0n)}], Sp.T.u32(0), G.tm(Pm.Prim.u32_from_nat{}, [n, j, k]), E.X.f{j, E.X.nil{}, Sp.T.u32(0)}, hb, {==},
        (Unit{}, lit0(ds, j, G.i0(ds, j, Pm.Prim.u32_lit0{}, gz, {==}))), {==})
    case G.I2.mk{+j, +k, +hb, _, +gi} 1n++p:
      +r = E.f1(n, Wd.n1(p), Sp.T.u32(U32.from_nat(p)))
      E.cl(ds, n, [W.A.l{Sp.T.nat(1n+p)}], Sp.T.u32(U32.inc(U32.from_nat(p))), G.tm(Pm.Prim.u32_from_nat{}, [n, j, k]), E.f1(k, r, Sp.T.u32(U32.inc(U32.from_nat(p)))), hb, {==},
        E.ok1(ds, k, r, Sp.T.u32(U32.inc(U32.from_nat(p))), E.ok1(ds, n, Wd.n1(p), Sp.T.u32(U32.from_nat(p)), P.nat(p), from_nat(ds, n, i, p)),
          inc(ds, k, G.i1(ds, k, Pm.Prim.u32_inc{}, Pm.Prim.word_inc{}, gi, {==}), U32.from_nat(p))), {==})

# Two numbers
# -----------

def add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_add{}, Pm.Prim.word_add{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.add(a, b))>:
  match i a b:
    case G.I1.mk{+j, hb, g} U32{+x} U32{+y}:
      +r = {Sp.T.word(Nu.n32(), Word.add(Nu.n32(), x, y)) : Bk.Term}
      E.cl(ds, n, u2(U32{x}, U32{y}), Sp.T.u32(U32{Word.add(Nu.n32(), x, y)}), G.tm(Pm.Prim.u32_add{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f3(j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r)}, hb, {==},
        E.ok3(ds, j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), P.word(Nu.n32(), y), S.add(ds, j, G.i1(ds, j, Pm.Prim.word_add{}, Pm.Prim.word_adc{}, g, {==}), Nu.n32(), x, y)), {==})

def sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_sub{}, Pm.Prim.word_sub{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.sub(a, b))>:
  match i a b:
    case G.I1.mk{+j, hb, g} U32{+x} U32{+y}:
      +r = {Sp.T.word(Nu.n32(), Word.sub(Nu.n32(), x, y)) : Bk.Term}
      E.cl(ds, n, u2(U32{x}, U32{y}), Sp.T.u32(U32{Word.sub(Nu.n32(), x, y)}), G.tm(Pm.Prim.u32_sub{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f3(j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r)}, hb, {==},
        E.ok3(ds, j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), P.word(Nu.n32(), y), S.sub(ds, j, G.i1(ds, j, Pm.Prim.word_sub{}, Pm.Prim.word_adc{}, g, {==}), Nu.n32(), x, y)), {==})

def and(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_and{}, Pm.Prim.word_and{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.and(a, b))>:
  match i a b:
    case G.I1.mk{+j, hb, g} U32{+x} U32{+y}:
      +r = {Sp.T.word(Nu.n32(), Word.and(Nu.n32(), x, y)) : Bk.Term}
      E.cl(ds, n, u2(U32{x}, U32{y}), Sp.T.u32(U32{Word.and(Nu.n32(), x, y)}), G.tm(Pm.Prim.u32_and{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f3(j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r)}, hb, {==},
        E.ok3(ds, j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Wd.and(ds, j, G.i1(ds, j, Pm.Prim.word_and{}, Pm.Prim.bool_and{}, g, {==}), Nu.n32(), x, y)), {==})

def or(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_or{}, Pm.Prim.word_or{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.or(a, b))>:
  match i a b:
    case G.I1.mk{+j, hb, g} U32{+x} U32{+y}:
      +r = {Sp.T.word(Nu.n32(), Word.or(Nu.n32(), x, y)) : Bk.Term}
      E.cl(ds, n, u2(U32{x}, U32{y}), Sp.T.u32(U32{Word.or(Nu.n32(), x, y)}), G.tm(Pm.Prim.u32_or{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f3(j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r)}, hb, {==},
        E.ok3(ds, j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Wd.or(ds, j, G.i1(ds, j, Pm.Prim.word_or{}, Pm.Prim.bool_or{}, g, {==}), Nu.n32(), x, y)), {==})

def xor(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_xor{}, Pm.Prim.word_xor{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.xor(a, b))>:
  match i a b:
    case G.I1.mk{+j, hb, g} U32{+x} U32{+y}:
      +r = {Sp.T.word(Nu.n32(), Word.xor(Nu.n32(), x, y)) : Bk.Term}
      E.cl(ds, n, u2(U32{x}, U32{y}), Sp.T.u32(U32{Word.xor(Nu.n32(), x, y)}), G.tm(Pm.Prim.u32_xor{}, [n, j]), E.X.c1{Sp.Name.u32(), E.f3(j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r)}, hb, {==},
        E.ok3(ds, j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Wd.xor(ds, j, G.i1(ds, j, Pm.Prim.word_xor{}, Pm.Prim.bool_xor{}, g, {==}), Nu.n32(), x, y)), {==})

def mul(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_mul{}, Pm.Prim.word_mul{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.mul(a, b))>:
  match i a b:
    case G.I1.mk{+j, hb, g} U32{+x} U32{+y}:
      +r = {Sp.T.word(Nu.n32(), Word.mul(Nu.n32(), x, y)) : Bk.Term}
      E.cl(ds, n, u2(U32{x}, U32{y}), Sp.T.u32(U32{Word.mul(Nu.n32(), x, y)}), G.tm(Pm.Prim.u32_mul{}, [n, j]),
        E.X.c1{Sp.Name.u32(), E.X.f{j, E.X.arg{Bk.Quan.Q2{}, n32(), E.X.arg{Bk.Quan.Q1{}, Wd.w(Nu.n32(), x), E.X.arg{Bk.Quan.Q1{}, Wd.w(Nu.n32(), y), E.X.nil{}}}}, r}}, hb, {==},
        ((({==}, P.nat(Nu.n32())), (({==}, P.word(Nu.n32(), x)), (({==}, P.word(Nu.n32(), y)), Unit{}))), S.mul(ds, j, G.i2(ds, j, Pm.Prim.word_mul{}, Pm.Prim.word_mul_go{}, Pm.Prim.word_zero{}, g, {==}), Nu.n32(), x, y)), {==})

def cmp(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.cmp(U32.cmp(a, b))>:
  match i a b:
    case G.I1.mk{+j, hb, g} U32{+x} U32{+y}:
      +r = {Sp.T.cmp(Word.cmp(Nu.n32(), x, y)) : Bk.Term}
      E.cl(ds, n, u2(U32{x}, U32{y}), r, G.tm(Pm.Prim.u32_cmp{}, [n, j]), E.f3(j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r), hb, {==},
        E.ok3(ds, j, n32(), Wd.w(Nu.n32(), x), Wd.w(Nu.n32(), y), r, P.nat(Nu.n32()), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Wd.cmp(ds, j, G.i1(ds, j, Pm.Prim.word_cmp{}, Pm.Prim.word_cmp_fin{}, g, {==}), Nu.n32(), x, y)), {==})

# Shifts by a Nat
# ---------------

def shln(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.u32_shln{}, Pm.Prim.u32_shl{}>, +a: U32, m: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.nat(m)}], Sp.T.u32(U32.shln(a, m))>:
  match i m:
    case G.I1.mk{+j, +hb, _} 0n:
      E.cl(ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.nat(0n)}], Sp.T.u32(a), G.tm(Pm.Prim.u32_shln{}, [n, j]), u(a), hb, {==}, P.u32(a), {==})
    case G.I1.mk{+j, +hb, +g} 1n++p:
      +r = E.f2(n, u(a), Wd.n1(p), Sp.T.u32(U32.shln(a, p)))
      E.cl(ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.nat(1n+p)}], Sp.T.u32(U32.shl(U32.shln(a, p))), G.tm(Pm.Prim.u32_shln{}, [n, j]), E.f1(j, r, Sp.T.u32(U32.shl(U32.shln(a, p)))), hb, {==},
        E.ok1(ds, j, r, Sp.T.u32(U32.shl(U32.shln(a, p))), E.ok2(ds, n, u(a), Wd.n1(p), Sp.T.u32(U32.shln(a, p)), P.u32(a), P.nat(p), shln(ds, n, i, a, p)),
          shl(ds, j, G.i1(ds, j, Pm.Prim.u32_shl{}, Pm.Prim.word_shl{}, g, {==}), U32.shln(a, p))), {==})

def shrn(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}>, +a: U32, m: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.nat(m)}], Sp.T.u32(U32.shrn(a, m))>:
  match i m:
    case G.I1.mk{+j, +hb, _} 0n:
      E.cl(ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.nat(0n)}], Sp.T.u32(a), G.tm(Pm.Prim.u32_shrn{}, [n, j]), u(a), hb, {==}, P.u32(a), {==})
    case G.I1.mk{+j, +hb, +g} 1n++p:
      +r = E.f2(n, u(a), Wd.n1(p), Sp.T.u32(U32.shrn(a, p)))
      E.cl(ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.nat(1n+p)}], Sp.T.u32(U32.shr(U32.shrn(a, p))), G.tm(Pm.Prim.u32_shrn{}, [n, j]), E.f1(j, r, Sp.T.u32(U32.shr(U32.shrn(a, p)))), hb, {==},
        E.ok1(ds, j, r, Sp.T.u32(U32.shr(U32.shrn(a, p))), E.ok2(ds, n, u(a), Wd.n1(p), Sp.T.u32(U32.shrn(a, p)), P.u32(a), P.nat(p), shrn(ds, n, i, a, p)),
          shr(ds, j, G.i1(ds, j, Pm.Prim.u32_shr{}, Pm.Prim.word_shr{}, g, {==}), U32.shrn(a, p))), {==})

# Comparisons
# -----------

def is_eq(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}>, +a: U32, +b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.bool(U32.is_eq(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)))
      E.cl(ds, n, u2(a, b), Sp.T.bool(U32.is_eq(a, b)), G.tm(Pm.Prim.u32_is_eq{}, [n, j, k]), E.f1(j, c, Sp.T.bool(U32.is_eq(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(U32.is_eq(a, b)),
          E.ok2(ds, k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)), P.u32(a), P.u32(b), cmp(ds, k, G.i1(ds, k, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, gn, {==}), a, b)),
          B.is_eq(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_eq{}, gc, {==}), U32.cmp(a, b))), {==})

def is_lt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.u32_cmp{}>, +a: U32, +b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.bool(U32.is_lt(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)))
      E.cl(ds, n, u2(a, b), Sp.T.bool(U32.is_lt(a, b)), G.tm(Pm.Prim.u32_is_lt{}, [n, j, k]), E.f1(j, c, Sp.T.bool(U32.is_lt(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(U32.is_lt(a, b)),
          E.ok2(ds, k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)), P.u32(a), P.u32(b), cmp(ds, k, G.i1(ds, k, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, gn, {==}), a, b)),
          B.is_lt(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_lt{}, gc, {==}), U32.cmp(a, b))), {==})

def is_le(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_is_le{}, Pm.Prim.cmp_is_le{}, Pm.Prim.u32_cmp{}>, +a: U32, +b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.bool(U32.is_le(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)))
      E.cl(ds, n, u2(a, b), Sp.T.bool(U32.is_le(a, b)), G.tm(Pm.Prim.u32_is_le{}, [n, j, k]), E.f1(j, c, Sp.T.bool(U32.is_le(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(U32.is_le(a, b)),
          E.ok2(ds, k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)), P.u32(a), P.u32(b), cmp(ds, k, G.i1(ds, k, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, gn, {==}), a, b)),
          B.is_le(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_le{}, gc, {==}), U32.cmp(a, b))), {==})

def is_gt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_is_gt{}, Pm.Prim.cmp_is_gt{}, Pm.Prim.u32_cmp{}>, +a: U32, +b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.bool(U32.is_gt(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)))
      E.cl(ds, n, u2(a, b), Sp.T.bool(U32.is_gt(a, b)), G.tm(Pm.Prim.u32_is_gt{}, [n, j, k]), E.f1(j, c, Sp.T.bool(U32.is_gt(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(U32.is_gt(a, b)),
          E.ok2(ds, k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)), P.u32(a), P.u32(b), cmp(ds, k, G.i1(ds, k, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, gn, {==}), a, b)),
          B.is_gt(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_gt{}, gc, {==}), U32.cmp(a, b))), {==})

def is_ge(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.u32_cmp{}>, +a: U32, +b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.bool(U32.is_ge(a, b))>:
  match i:
    case G.I2.mk{+j, +k, hb, gc, gn}:
      +c = E.f2(k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)))
      E.cl(ds, n, u2(a, b), Sp.T.bool(U32.is_ge(a, b)), G.tm(Pm.Prim.u32_is_ge{}, [n, j, k]), E.f1(j, c, Sp.T.bool(U32.is_ge(a, b))), hb, {==},
        E.ok1(ds, j, c, Sp.T.bool(U32.is_ge(a, b)),
          E.ok2(ds, k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)), P.u32(a), P.u32(b), cmp(ds, k, G.i1(ds, k, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, gn, {==}), a, b)),
          B.is_ge(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_ge{}, gc, {==}), U32.cmp(a, b))), {==})

def is_ne(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I3<ds, n, Pm.Prim.u32_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}>, +a: U32, +b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.bool(U32.is_ne(a, b))>:
  match i:
    case G.I3.mk{+l, +j, +k, hb, gb, gc, gn}:
      +c = E.f2(k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)))
      +e = E.f1(j, c, Sp.T.bool(Cmp.is_eq(U32.cmp(a, b))))
      E.cl(ds, n, u2(a, b), Sp.T.bool(U32.is_ne(a, b)), G.tm(Pm.Prim.u32_is_ne{}, [n, l, j, k]), E.f1(l, e, Sp.T.bool(U32.is_ne(a, b))), hb, {==},
        E.ok1(ds, l, e, Sp.T.bool(U32.is_ne(a, b)),
          E.ok1(ds, j, c, Sp.T.bool(Cmp.is_eq(U32.cmp(a, b))),
            E.ok2(ds, k, u(a), u(b), Sp.T.cmp(U32.cmp(a, b)), P.u32(a), P.u32(b), cmp(ds, k, G.i1(ds, k, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, gn, {==}), a, b)),
            B.is_eq(ds, j, G.i0(ds, j, Pm.Prim.cmp_is_eq{}, gc, {==}), U32.cmp(a, b))),
          B.not(ds, l, G.i0(ds, l, Pm.Prim.bool_not{}, gb, {==}), Cmp.is_eq(U32.cmp(a, b)))), {==})

def is_zero(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_is_zero{}, Pm.Prim.u32_is_eq{}, Pm.Prim.u32_lit0{}>, +a: U32) -> E.Cl<ds, n, u1(a), Sp.T.bool(U32.is_zero(a))>:
  match i:
    case G.I2.mk{+j, +k, hb, ge, gz}:
      +z = {E.X.f{k, E.X.nil{}, Sp.T.u32(0)} : E.X}
      E.cl(ds, n, u1(a), Sp.T.bool(U32.is_zero(a)), G.tm(Pm.Prim.u32_is_zero{}, [n, j, k]), E.f2(j, u(a), z, Sp.T.bool(U32.is_zero(a))), hb, {==},
        E.ok2(ds, j, u(a), z, Sp.T.bool(U32.is_zero(a)), P.u32(a), (Unit{}, lit0(ds, k, G.i0(ds, k, Pm.Prim.u32_lit0{}, gz, {==}))),
          is_eq(ds, j, G.i2(ds, j, Pm.Prim.u32_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, ge, {==}), a, 0)), {==})

# The less and the greater one
# ----------------------------

def min(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_min{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.min(a, b))>:
  match i a b:
    case G.I2.mk{+j, +k, hb, gp, gl} U32{+x} U32{+y}:
      +p = {U32{x} : U32}
      +q = {U32{y} : U32}
      +T = {Bk.Term.Ref{Pm.Name.u32()} : Bk.Term}
      +lt = U32.is_lt(p, q)
      +c = E.f2(k, u(p), u(q), Sp.T.bool(lt))
      +r = Sp.T.u32(Bool.pick(U32, lt, p, q))
      E.cl(ds, n, u2(p, q), r, G.tm(Pm.Prim.u32_min{}, [n, j, k]),
        E.X.f{j, E.X.dead{T, E.X.arg{Bk.Quan.Q1{}, c, E.X.arg{Bk.Quan.Q1{}, u(p), E.X.arg{Bk.Quan.Q1{}, u(q), E.X.nil{}}}}}, r}, hb, {==},
        ((({==}, E.ok2(ds, k, u(p), u(q), Sp.T.bool(lt), P.u32(p), P.u32(q), is_lt(ds, k, G.i2(ds, k, Pm.Prim.u32_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.u32_cmp{}, gl, {==}), p, q))),
            (({==}, P.u32(p)), (({==}, P.u32(q)), Unit{}))),
          B.pick(ds, j, G.i0(ds, j, Pm.Prim.bool_pick{}, gp, {==}), T, lt, p, q)), {==})

def max(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_max{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}>, a: U32, b: U32) -> E.Cl<ds, n, u2(a, b), Sp.T.u32(U32.max(a, b))>:
  match i a b:
    case G.I2.mk{+j, +k, hb, gp, gl} U32{+x} U32{+y}:
      +p = {U32{x} : U32}
      +q = {U32{y} : U32}
      +T = {Bk.Term.Ref{Pm.Name.u32()} : Bk.Term}
      +lt = U32.is_lt(p, q)
      +c = E.f2(k, u(p), u(q), Sp.T.bool(lt))
      +r = Sp.T.u32(Bool.pick(U32, lt, q, p))
      E.cl(ds, n, u2(p, q), r, G.tm(Pm.Prim.u32_max{}, [n, j, k]),
        E.X.f{j, E.X.dead{T, E.X.arg{Bk.Quan.Q1{}, c, E.X.arg{Bk.Quan.Q1{}, u(q), E.X.arg{Bk.Quan.Q1{}, u(p), E.X.nil{}}}}}, r}, hb, {==},
        ((({==}, E.ok2(ds, k, u(p), u(q), Sp.T.bool(lt), P.u32(p), P.u32(q), is_lt(ds, k, G.i2(ds, k, Pm.Prim.u32_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.u32_cmp{}, gl, {==}), p, q))),
            (({==}, P.u32(q)), (({==}, P.u32(p)), Unit{}))),
          B.pick(ds, j, G.i0(ds, j, Pm.Prim.bool_pick{}, gp, {==}), T, lt, q, p)), {==})

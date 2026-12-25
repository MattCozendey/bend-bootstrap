# Prims: the laws
# ===============

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./nat.bend as N
import ./word.bend as Wd
import ./sum.bend as Sm
import ./u32.bend as U
import ./divide.bend as Dv
import ./byte.bend as By
import ./count.bend as Cn
import ./sound.bend as So
# the fill of the law at_same
import ./change.bend as Ch

# From the def to its calls
# -------------------------

def arg(q: Bk.Quan, t: Bk.Term, rest: E.X) -> E.X:
  E.X.arg{q, E.X.v{t}, rest}

def fst(-A: Data, -B: Data, p: K.P2(A, B)) -> A:
  K.both(A, B, A, p, a => b => a)

def give1(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +h: Sp.Live(q), +a: Bk.Term, +r: Bk.Term, pa: C.Pl(a), c: E.Cl<ds, k, [W.A.l{a}], r>) -> Sp.Gives(ds, k, [El.Arg{q, a}], r):
  fst(K.Rn(ds, El.Term.spine([El.Arg{q, a}], Bk.Term.Ref{k}), r), C.Pl(r), E.f.run(ds, k, arg(q, a, E.X.nil{}), r, ((h, (K.rn.refl(ds, a), pa)), Unit{}), c))

def give2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +h1: Sp.Live(q1), +q2: Bk.Quan, +h2: Sp.Live(q2), +a: Bk.Term, +b: Bk.Term, +r: Bk.Term, pa: C.Pl(a), pb: C.Pl(b),
  c: E.Cl<ds, k, [W.A.l{a}, W.A.l{b}], r>) -> Sp.Gives(ds, k, [El.Arg{q1, a}, El.Arg{q2, b}], r):
  fst(K.Rn(ds, El.Term.spine([El.Arg{q1, a}, El.Arg{q2, b}], Bk.Term.Ref{k}), r), C.Pl(r),
    E.f.run(ds, k, arg(q1, a, arg(q2, b, E.X.nil{})), r, ((h1, (K.rn.refl(ds, a), pa)), ((h2, (K.rn.refl(ds, b), pb)), Unit{})), c))

def give3(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +h1: Sp.Live(q1), +q2: Bk.Quan, +h2: Sp.Live(q2), +q3: Bk.Quan, +h3: Sp.Live(q3), +a: Bk.Term, +b: Bk.Term, +d: Bk.Term, +r: Bk.Term, pa: C.Pl(a), pb: C.Pl(b), pd: C.Pl(d),
  c: E.Cl<ds, k, [W.A.l{a}, W.A.l{b}, W.A.l{d}], r>) -> Sp.Gives(ds, k, [El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, d}], r):
  fst(K.Rn(ds, El.Term.spine([El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, d}], Bk.Term.Ref{k}), r), C.Pl(r),
    E.f.run(ds, k, arg(q1, a, arg(q2, b, arg(q3, d, E.X.nil{}))), r, ((h1, (K.rn.refl(ds, a), pa)), ((h2, (K.rn.refl(ds, b), pb)), ((h3, (K.rn.refl(ds, d), pd)), Unit{}))), c))

# Nat
# ---

def Sp.nat_add(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.add(x, y)), P.nat(x), P.nat(y),
    N.add(ds, k, G.i0(ds, k, Pm.Prim.nat_add{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_add{}, hp), {==}), x, y))

def Sp.nat_sub(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.sub(x, y)), P.nat(x), P.nat(y),
    N.sub(ds, k, G.i0(ds, k, Pm.Prim.nat_sub{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_sub{}, hp), {==}), x, y))

def Sp.nat_mul(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.mul(x, y)), P.nat(x), P.nat(y),
    N.mul(ds, k, G.i1(ds, k, Pm.Prim.nat_mul{}, Pm.Prim.nat_add{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_mul{}, hp), {==}), x, y))

def Sp.nat_double(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.nat(x), Sp.T.nat(Nat.double(x)), P.nat(x), N.double(ds, k, G.i0(ds, k, Pm.Prim.nat_double{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_double{}, hp), {==}), x))

def Sp.nat_cmp(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.cmp(Nat.cmp(x, y)), P.nat(x), P.nat(y),
    N.cmp(ds, k, G.i0(ds, k, Pm.Prim.nat_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_cmp{}, hp), {==}), x, y))

def Sp.nat_is_eq(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_eq(x, y)), P.nat(x), P.nat(y),
    N.is_eq(ds, k, G.i2(ds, k, Pm.Prim.nat_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.nat_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_is_eq{}, hp), {==}), x, y))

def Sp.nat_is_ne(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_ne(x, y)), P.nat(x), P.nat(y),
    N.is_ne(ds, k, G.i3(ds, k, Pm.Prim.nat_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.nat_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_is_ne{}, hp), {==}), x, y))

def Sp.nat_is_lt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_lt(x, y)), P.nat(x), P.nat(y),
    N.is_lt(ds, k, G.i2(ds, k, Pm.Prim.nat_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.nat_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_is_lt{}, hp), {==}), x, y))

def Sp.nat_is_le(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_le(x, y)), P.nat(x), P.nat(y),
    N.is_le(ds, k, G.i2(ds, k, Pm.Prim.nat_is_le{}, Pm.Prim.cmp_is_le{}, Pm.Prim.nat_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_is_le{}, hp), {==}), x, y))

def Sp.nat_is_gt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_gt(x, y)), P.nat(x), P.nat(y),
    N.is_gt(ds, k, G.i2(ds, k, Pm.Prim.nat_is_gt{}, Pm.Prim.cmp_is_gt{}, Pm.Prim.nat_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_is_gt{}, hp), {==}), x, y))

def Sp.nat_is_ge(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_ge(x, y)), P.nat(x), P.nat(y),
    N.is_ge(ds, k, G.i2(ds, k, Pm.Prim.nat_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.nat_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_is_ge{}, hp), {==}), x, y))

def Sp.nat_min(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.min(x, y)), P.nat(x), P.nat(y),
    N.min(ds, k, G.i0(ds, k, Pm.Prim.nat_min{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_min{}, hp), {==}), x, y))

def Sp.nat_max(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.max(x, y)), P.nat(x), P.nat(y),
    N.max(ds, k, G.i0(ds, k, Pm.Prim.nat_max{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_max{}, hp), {==}), x, y))

def Sp.nat_divmod(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.both(Sp.T.nat(Nat.div(x, y)), Sp.T.nat(Nat.mod(x, y))), P.nat(x), P.nat(y),
    Dv.nat(ds, k, G.i1(ds, k, Pm.Prim.nat_divmod{}, Pm.Prim.nat_divmod_go{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_divmod{}, hp), {==}), x, y))

# Word
# ----

def Sp.word_cmp(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  give3(ds, k, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.cmp(Word.cmp(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w),
    Wd.cmp(ds, k, G.i1(ds, k, Pm.Prim.word_cmp{}, Pm.Prim.word_cmp_fin{}, So.at.ok(t, ds, h, k, Pm.Prim.word_cmp{}, hp), {==}), n, v, w))

def Sp.word_to_nat(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.nat(Word.to_nat(n, w)), P.nat(n), P.word(n, w),
    Wd.to_nat(ds, k, G.i1(ds, k, Pm.Prim.word_to_nat{}, Pm.Prim.nat_double{}, So.at.ok(t, ds, h, k, Pm.Prim.word_to_nat{}, hp), {==}), n, w))

def Sp.word_and(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  give3(ds, k, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.and(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Wd.and(ds, k, G.i1(ds, k, Pm.Prim.word_and{}, Pm.Prim.bool_and{}, So.at.ok(t, ds, h, k, Pm.Prim.word_and{}, hp), {==}), n, v, w))

def Sp.word_or(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  give3(ds, k, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.or(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Wd.or(ds, k, G.i1(ds, k, Pm.Prim.word_or{}, Pm.Prim.bool_or{}, So.at.ok(t, ds, h, k, Pm.Prim.word_or{}, hp), {==}), n, v, w))

def Sp.word_xor(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  give3(ds, k, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.xor(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Wd.xor(ds, k, G.i1(ds, k, Pm.Prim.word_xor{}, Pm.Prim.bool_xor{}, So.at.ok(t, ds, h, k, Pm.Prim.word_xor{}, hp), {==}), n, v, w))

def Sp.word_add(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  give3(ds, k, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.add(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Sm.add(ds, k, G.i1(ds, k, Pm.Prim.word_add{}, Pm.Prim.word_adc{}, So.at.ok(t, ds, h, k, Pm.Prim.word_add{}, hp), {==}), n, v, w))

def Sp.word_sub(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  give3(ds, k, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.sub(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Sm.sub(ds, k, G.i1(ds, k, Pm.Prim.word_sub{}, Pm.Prim.word_adc{}, So.at.ok(t, ds, h, k, Pm.Prim.word_sub{}, hp), {==}), n, v, w))

def Sp.word_mul(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  give3(ds, k, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.mul(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Sm.mul(ds, k, G.i2(ds, k, Pm.Prim.word_mul{}, Pm.Prim.word_mul_go{}, Pm.Prim.word_zero{}, So.at.ok(t, ds, h, k, Pm.Prim.word_mul{}, hp), {==}), n, v, w))

def Sp.word_not(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.not(n, w)), P.nat(n), P.word(n, w), Wd.not(ds, k, G.i1(ds, k, Pm.Prim.word_not{}, Pm.Prim.bool_not{}, So.at.ok(t, ds, h, k, Pm.Prim.word_not{}, hp), {==}), n, w))

def Sp.word_inc(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.inc(n, w)), P.nat(n), P.word(n, w), Wd.inc(ds, k, G.i0(ds, k, Pm.Prim.word_inc{}, So.at.ok(t, ds, h, k, Pm.Prim.word_inc{}, hp), {==}), n, w))

def Sp.word_shl(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.shl(n, w)), P.nat(n), P.word(n, w), Wd.shl(ds, k, G.i1(ds, k, Pm.Prim.word_shl{}, Pm.Prim.word_shl_put{}, So.at.ok(t, ds, h, k, Pm.Prim.word_shl{}, hp), {==}), n, w))

def Sp.word_shr(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  give2(ds, k, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.shr(n, w)), P.nat(n), P.word(n, w), Wd.shr(ds, k, G.i1(ds, k, Pm.Prim.word_shr{}, Pm.Prim.word_shr_pad{}, So.at.ok(t, ds, h, k, Pm.Prim.word_shr{}, hp), {==}), n, w))

# Loops
# -----

def on3(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +r: Bk.Term, p0: C.Pl(a0), p1: C.Pl(a1), p2: C.Pl(a2),
  c: E.Cl<ds, k, [W.A.l{a0}, W.A.l{a1}, W.A.l{a2}], r>) -> Sp.Gives(ds, k, [Sp.On(a0), Sp.On(a1), Sp.On(a2)], r):
  fst(K.Rn(ds, El.Term.spine([Sp.On(a0), Sp.On(a1), Sp.On(a2)], Bk.Term.Ref{k}), r), C.Pl(r), E.f.run(ds, k, arg(Bk.Quan.Q1{}, a0, arg(Bk.Quan.Q1{}, a1, arg(Bk.Quan.Q1{}, a2, E.X.nil{}))), r, (({==}, (K.rn.refl(ds, a0), p0)), (({==}, (K.rn.refl(ds, a1), p1)), (({==}, (K.rn.refl(ds, a2), p2)), Unit{}))), c))

def on4(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +r: Bk.Term, p0: C.Pl(a0), p1: C.Pl(a1), p2: C.Pl(a2), p3: C.Pl(a3),
  c: E.Cl<ds, k, [W.A.l{a0}, W.A.l{a1}, W.A.l{a2}, W.A.l{a3}], r>) -> Sp.Gives(ds, k, [Sp.On(a0), Sp.On(a1), Sp.On(a2), Sp.On(a3)], r):
  fst(K.Rn(ds, El.Term.spine([Sp.On(a0), Sp.On(a1), Sp.On(a2), Sp.On(a3)], Bk.Term.Ref{k}), r), C.Pl(r), E.f.run(ds, k, arg(Bk.Quan.Q1{}, a0, arg(Bk.Quan.Q1{}, a1, arg(Bk.Quan.Q1{}, a2, arg(Bk.Quan.Q1{}, a3, E.X.nil{})))), r, (({==}, (K.rn.refl(ds, a0), p0)), (({==}, (K.rn.refl(ds, a1), p1)), (({==}, (K.rn.refl(ds, a2), p2)), (({==}, (K.rn.refl(ds, a3), p3)), Unit{})))), c))

def on5(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +a4: Bk.Term, +r: Bk.Term, p0: C.Pl(a0), p1: C.Pl(a1), p2: C.Pl(a2), p3: C.Pl(a3), p4: C.Pl(a4),
  c: E.Cl<ds, k, [W.A.l{a0}, W.A.l{a1}, W.A.l{a2}, W.A.l{a3}, W.A.l{a4}], r>) -> Sp.Gives(ds, k, [Sp.On(a0), Sp.On(a1), Sp.On(a2), Sp.On(a3), Sp.On(a4)], r):
  fst(K.Rn(ds, El.Term.spine([Sp.On(a0), Sp.On(a1), Sp.On(a2), Sp.On(a3), Sp.On(a4)], Bk.Term.Ref{k}), r), C.Pl(r), E.f.run(ds, k, arg(Bk.Quan.Q1{}, a0, arg(Bk.Quan.Q1{}, a1, arg(Bk.Quan.Q1{}, a2, arg(Bk.Quan.Q1{}, a3, arg(Bk.Quan.Q1{}, a4, E.X.nil{}))))), r, (({==}, (K.rn.refl(ds, a0), p0)), (({==}, (K.rn.refl(ds, a1), p1)), (({==}, (K.rn.refl(ds, a2), p2)), (({==}, (K.rn.refl(ds, a3), p3)), (({==}, (K.rn.refl(ds, a4), p4)), Unit{}))))), c))

def on6(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +a4: Bk.Term, +a5: Bk.Term, +r: Bk.Term, p0: C.Pl(a0), p1: C.Pl(a1), p2: C.Pl(a2), p3: C.Pl(a3), p4: C.Pl(a4), p5: C.Pl(a5),
  c: E.Cl<ds, k, [W.A.l{a0}, W.A.l{a1}, W.A.l{a2}, W.A.l{a3}, W.A.l{a4}, W.A.l{a5}], r>) -> Sp.Gives(ds, k, [Sp.On(a0), Sp.On(a1), Sp.On(a2), Sp.On(a3), Sp.On(a4), Sp.On(a5)], r):
  fst(K.Rn(ds, El.Term.spine([Sp.On(a0), Sp.On(a1), Sp.On(a2), Sp.On(a3), Sp.On(a4), Sp.On(a5)], Bk.Term.Ref{k}), r), C.Pl(r), E.f.run(ds, k, arg(Bk.Quan.Q1{}, a0, arg(Bk.Quan.Q1{}, a1, arg(Bk.Quan.Q1{}, a2, arg(Bk.Quan.Q1{}, a3, arg(Bk.Quan.Q1{}, a4, arg(Bk.Quan.Q1{}, a5, E.X.nil{})))))), r, (({==}, (K.rn.refl(ds, a0), p0)), (({==}, (K.rn.refl(ds, a1), p1)), (({==}, (K.rn.refl(ds, a2), p2)), (({==}, (K.rn.refl(ds, a3), p3)), (({==}, (K.rn.refl(ds, a4), p4)), (({==}, (K.rn.refl(ds, a5), p5)), Unit{})))))), c))

def Sp.word_adc(ds, t, h, k, hp, n, v, w, f, c):
  on6(ds, k, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.bool(f), Sp.T.adc(), Sp.T.bool(c), Sp.T.word(n, Word.adc(n, v, w, f, c)), P.nat(n), P.word(n, v), P.word(n, w), P.bool(f), {==}, P.bool(c),
    Sm.adc(ds, k, G.i2(ds, k, Pm.Prim.word_adc{}, Pm.Prim.bool_full_add{}, Pm.Prim.bool_not{}, So.at.ok(t, ds, h, k, Pm.Prim.word_adc{}, hp), {==}), n, v, w, f, c))

def Sp.word_mul_go(ds, t, h, k, hp, n, m, v, w, c):
  on5(ds, k, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(m, v), Sp.T.word(n, w), Sp.T.word(n, c), Sp.T.word(n, Word.mul.go(n, m, v, w, c)), P.nat(n), P.nat(m), P.word(m, v), P.word(n, w), P.word(n, c),
    Sm.mul_go(ds, k, G.i2(ds, k, Pm.Prim.word_mul_go{}, Pm.Prim.word_shl{}, Pm.Prim.word_add{}, So.at.ok(t, ds, h, k, Pm.Prim.word_mul_go{}, hp), {==}), n, m, v, w, c))

def Sp.word_pad(ds, t, h, k, hp, n, m, w):
  on3(ds, k, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(n, w), Sp.T.word(Nat.add(n, m), Sd.Word.pad(n, m, w)), P.nat(n), P.nat(m), P.word(n, w), By.pad(ds, k, G.i1(ds, k, Pm.Prim.word_pad{}, Pm.Prim.word_zero{}, So.at.ok(t, ds, h, k, Pm.Prim.word_pad{}, hp), {==}), n, m, w))

def Sp.word_low(ds, t, h, k, hp, n, m, w):
  on3(ds, k, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(Nat.add(n, m), w), Sp.T.word(n, Sd.Word.low(n, m, w)), P.nat(n), P.nat(m), P.word(Nat.add(n, m), w), By.low(ds, k, G.i0(ds, k, Pm.Prim.word_low{}, So.at.ok(t, ds, h, k, Pm.Prim.word_low{}, hp), {==}), n, m, w))

def Sp.nat_divmod_go(ds, t, h, k, hp, a, b):
  on4(ds, k, Sp.T.nat(a), Sp.T.nat(b), Sp.T.nat(0n), Sp.T.nat(0n), Sp.T.both(Sp.T.nat(Nat.div(a, 1n+b)), Sp.T.nat(Nat.mod(a, 1n+b))), P.nat(a), P.nat(b), P.nat(0n), P.nat(0n), Dv.nat_go2(ds, k, G.i0(ds, k, Pm.Prim.nat_divmod_go{}, So.at.ok(t, ds, h, k, Pm.Prim.nat_divmod_go{}, hp), {==}), a, b))

def Sp.u32_divmod_go(ds, t, h, k, hp, v, b, h0):
  on3(ds, k, Sp.T.nat(32n), Sp.T.word(32n, v), Sp.T.u32(b), Sp.T.both(Sp.T.word(32n, Sp.Bits(U32.div(U32{v}, b))), Sp.T.u32(U32.mod(U32{v}, b))), P.nat(32n), P.word(32n, v), P.u32(b), Dv.go2(ds, k, G.i2(ds, k, Pm.Prim.u32_divmod_go{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_divmod_go_rec{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_divmod_go{}, hp), {==}), v, b, h0))

# U32
# ---

def Sp.u32_add(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.add(x, y)), P.u32(x), P.u32(y),
    U.add(ds, k, G.i1(ds, k, Pm.Prim.u32_add{}, Pm.Prim.word_add{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_add{}, hp), {==}), x, y))

def Sp.u32_sub(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.sub(x, y)), P.u32(x), P.u32(y),
    U.sub(ds, k, G.i1(ds, k, Pm.Prim.u32_sub{}, Pm.Prim.word_sub{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_sub{}, hp), {==}), x, y))

def Sp.u32_mul(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.mul(x, y)), P.u32(x), P.u32(y),
    U.mul(ds, k, G.i1(ds, k, Pm.Prim.u32_mul{}, Pm.Prim.word_mul{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_mul{}, hp), {==}), x, y))

def Sp.u32_div(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.div(x, y)), P.u32(x), P.u32(y),
    Dv.div(ds, k, G.i2(ds, k, Pm.Prim.u32_div{}, Pm.Prim.u32_div_if{}, Pm.Prim.u32_is_zero{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_div{}, hp), {==}), x, y))

def Sp.u32_mod(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.mod(x, y)), P.u32(x), P.u32(y),
    Dv.mod(ds, k, G.i2(ds, k, Pm.Prim.u32_mod{}, Pm.Prim.u32_mod_if{}, Pm.Prim.u32_is_zero{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_mod{}, hp), {==}), x, y))

def Sp.u32_and(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.and(x, y)), P.u32(x), P.u32(y),
    U.and(ds, k, G.i1(ds, k, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_and{}, hp), {==}), x, y))

def Sp.u32_or(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.or(x, y)), P.u32(x), P.u32(y),
    U.or(ds, k, G.i1(ds, k, Pm.Prim.u32_or{}, Pm.Prim.word_or{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_or{}, hp), {==}), x, y))

def Sp.u32_xor(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.xor(x, y)), P.u32(x), P.u32(y),
    U.xor(ds, k, G.i1(ds, k, Pm.Prim.u32_xor{}, Pm.Prim.word_xor{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_xor{}, hp), {==}), x, y))

def Sp.u32_not(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.u32(U32.not(x)), P.u32(x), U.not(ds, k, G.i1(ds, k, Pm.Prim.u32_not{}, Pm.Prim.word_not{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_not{}, hp), {==}), x))

def Sp.u32_inc(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.u32(U32.inc(x)), P.u32(x), U.inc(ds, k, G.i1(ds, k, Pm.Prim.u32_inc{}, Pm.Prim.word_inc{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_inc{}, hp), {==}), x))

def Sp.u32_shl(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.u32(U32.shl(x)), P.u32(x), U.shl(ds, k, G.i1(ds, k, Pm.Prim.u32_shl{}, Pm.Prim.word_shl{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_shl{}, hp), {==}), x))

def Sp.u32_shr(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.u32(U32.shr(x)), P.u32(x), U.shr(ds, k, G.i1(ds, k, Pm.Prim.u32_shr{}, Pm.Prim.word_shr{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_shr{}, hp), {==}), x))

def Sp.u32_shln(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.nat(y), Sp.T.u32(U32.shln(x, y)), P.u32(x), P.nat(y),
    U.shln(ds, k, G.i1(ds, k, Pm.Prim.u32_shln{}, Pm.Prim.u32_shl{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_shln{}, hp), {==}), x, y))

def Sp.u32_shrn(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.nat(y), Sp.T.u32(U32.shrn(x, y)), P.u32(x), P.nat(y),
    U.shrn(ds, k, G.i1(ds, k, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_shrn{}, hp), {==}), x, y))

def Sp.u32_cmp(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.cmp(U32.cmp(x, y)), P.u32(x), P.u32(y),
    U.cmp(ds, k, G.i1(ds, k, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_cmp{}, hp), {==}), x, y))

def Sp.u32_is_eq(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_eq(x, y)), P.u32(x), P.u32(y),
    U.is_eq(ds, k, G.i2(ds, k, Pm.Prim.u32_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_is_eq{}, hp), {==}), x, y))

def Sp.u32_is_ne(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_ne(x, y)), P.u32(x), P.u32(y),
    U.is_ne(ds, k, G.i3(ds, k, Pm.Prim.u32_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_is_ne{}, hp), {==}), x, y))

def Sp.u32_is_lt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_lt(x, y)), P.u32(x), P.u32(y),
    U.is_lt(ds, k, G.i2(ds, k, Pm.Prim.u32_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.u32_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_is_lt{}, hp), {==}), x, y))

def Sp.u32_is_le(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_le(x, y)), P.u32(x), P.u32(y),
    U.is_le(ds, k, G.i2(ds, k, Pm.Prim.u32_is_le{}, Pm.Prim.cmp_is_le{}, Pm.Prim.u32_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_is_le{}, hp), {==}), x, y))

def Sp.u32_is_gt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_gt(x, y)), P.u32(x), P.u32(y),
    U.is_gt(ds, k, G.i2(ds, k, Pm.Prim.u32_is_gt{}, Pm.Prim.cmp_is_gt{}, Pm.Prim.u32_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_is_gt{}, hp), {==}), x, y))

def Sp.u32_is_ge(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_ge(x, y)), P.u32(x), P.u32(y),
    U.is_ge(ds, k, G.i2(ds, k, Pm.Prim.u32_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.u32_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_is_ge{}, hp), {==}), x, y))

def Sp.u32_is_zero(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.bool(U32.is_zero(x)), P.u32(x), U.is_zero(ds, k, G.i2(ds, k, Pm.Prim.u32_is_zero{}, Pm.Prim.u32_is_eq{}, Pm.Prim.u32_lit0{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_is_zero{}, hp), {==}), x))

def Sp.u32_min(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.min(x, y)), P.u32(x), P.u32(y),
    U.min(ds, k, G.i2(ds, k, Pm.Prim.u32_min{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_min{}, hp), {==}), x, y))

def Sp.u32_max(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.max(x, y)), P.u32(x), P.u32(y),
    U.max(ds, k, G.i2(ds, k, Pm.Prim.u32_max{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_max{}, hp), {==}), x, y))

def Sp.u32_to_nat(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.nat(U32.to_nat(x)), P.u32(x), U.to_nat(ds, k, G.i1(ds, k, Pm.Prim.u32_to_nat{}, Pm.Prim.word_to_nat{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_to_nat{}, hp), {==}), x))

def Sp.u32_from_nat(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.nat(x), Sp.T.u32(U32.from_nat(x)), P.nat(x), U.from_nat(ds, k, G.i2(ds, k, Pm.Prim.u32_from_nat{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_inc{}, So.at.ok(t, ds, h, k, Pm.Prim.u32_from_nat{}, hp), {==}), x))

def Sp.u32_popcount(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.nat(U32.popcount(x)), P.u32(x), Cn.popcount(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.u32_popcount{}, hp), x))

def Sp.u32_ctz(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.nat(U32.ctz(x)), P.u32(x), Cn.ctz(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.u32_ctz{}, hp), x))

def Sp.u32_log2(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.nat(U32.log2(x)), P.u32(x), Cn.log2(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.u32_log2{}, hp), x))

# Bytes
# -----

def Sp.byte_is_eq(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  give2(ds, k, q1, h1, q2, h2, Sp.T.byte(x), Sp.T.byte(y), Sp.T.bool(Sd.Byte.is_eq(x, y)), P.word(8n, x), P.word(8n, y),
    By.is_eq(ds, k, G.i2(ds, k, Pm.Prim.byte_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.word_cmp{}, So.at.ok(t, ds, h, k, Pm.Prim.byte_is_eq{}, hp), {==}), x, y))

def Sp.byte_from_u32(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.u32(x), Sp.T.byte(Sd.Byte.from_u32(x)), P.u32(x), By.from_u32(ds, k, G.i1(ds, k, Pm.Prim.byte_from_u32{}, Pm.Prim.word_low{}, So.at.ok(t, ds, h, k, Pm.Prim.byte_from_u32{}, hp), {==}), x))

def Sp.byte_to_u32(ds, t, h, k, hp, q, hq, x):
  give1(ds, k, q, hq, Sp.T.byte(x), Sp.T.u32(Sd.Byte.to_u32(x)), P.word(8n, x), By.to_u32(ds, k, G.i1(ds, k, Pm.Prim.byte_to_u32{}, Pm.Prim.word_pad{}, So.at.ok(t, ds, h, k, Pm.Prim.byte_to_u32{}, hp), {==}), x))

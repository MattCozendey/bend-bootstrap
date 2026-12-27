# Prims: the operations of floats
# ===============================
#
# A def that is recognized as an operation of Float32 (src/Shared/f32.bend) takes words of 32
# bits to the word that the operation gives, at every live quantity of each argument.

import Base
import ../../../Shared/f32.bend as F32
import ../../../Book/impl.bend as Bk
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./plain.bend as P
import ./sound.bend as So
import ./laws.bend as L
import ./fl_lib.bend as Li

def T.f32(w: Word(32n)) -> Bk.Term:
  Sp.T.word(32n, w)

def f32_add() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_add{}}, Word(32n), Word(32n), T.f32, T.f32, a => b => T.f32(F32.Float32.add(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.give2(ds, k, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.add(x, y)), P.word(32n, x), P.word(32n, y), Li.f32_add(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_add{}}, hp), x, y))

def f32_sub() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_sub{}}, Word(32n), Word(32n), T.f32, T.f32, a => b => T.f32(F32.Float32.sub(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.give2(ds, k, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.sub(x, y)), P.word(32n, x), P.word(32n, y), Li.f32_sub(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_sub{}}, hp), x, y))

def f32_mul() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_mul{}}, Word(32n), Word(32n), T.f32, T.f32, a => b => T.f32(F32.Float32.mul(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.give2(ds, k, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.mul(x, y)), P.word(32n, x), P.word(32n, y), Li.f32_mul(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_mul{}}, hp), x, y))

def f32_div() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_div{}}, Word(32n), Word(32n), T.f32, T.f32, a => b => T.f32(F32.Float32.div(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.give2(ds, k, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.div(x, y)), P.word(32n, x), P.word(32n, y), Li.f32_div(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_div{}}, hp), x, y))

def f32_sqrt() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_sqrt{}}, Word(32n), T.f32, a => T.f32(F32.Float32.sqrt(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.give1(ds, k, q, hq, T.f32(x), T.f32(F32.Float32.sqrt(x)), P.word(32n, x), Li.f32_sqrt(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_sqrt{}}, hp), x))

def f32_floor() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_floor{}}, Word(32n), T.f32, a => T.f32(F32.Float32.floor(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.give1(ds, k, q, hq, T.f32(x), T.f32(F32.Float32.floor(x)), P.word(32n, x), Li.f32_floor(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_floor{}}, hp), x))

def f32_ceil() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_ceil{}}, Word(32n), T.f32, a => T.f32(F32.Float32.ceil(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.give1(ds, k, q, hq, T.f32(x), T.f32(F32.Float32.ceil(x)), P.word(32n, x), Li.f32_ceil(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_ceil{}}, hp), x))

def f32_trunc() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_trunc{}}, Word(32n), T.f32, a => T.f32(F32.Float32.trunc(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.give1(ds, k, q, hq, T.f32(x), T.f32(F32.Float32.trunc(x)), P.word(32n, x), Li.f32_trunc(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_trunc{}}, hp), x))

def f32_convert() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_convert{}}, Word(32n), T.f32, a => T.f32(F32.Float32.convert(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.give1(ds, k, q, hq, T.f32(x), T.f32(F32.Float32.convert(x)), P.word(32n, x), Li.f32_convert(ds, k, So.at.ok(t, ds, h, k, Pm.Prim.flt{Pm.Flt.f32_convert{}}, hp), x))

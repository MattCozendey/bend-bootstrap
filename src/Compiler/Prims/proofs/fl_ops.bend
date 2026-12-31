# Prims: the operations of floats
# ===============================
#
# A def that is recognized as an operation of Float32 (src/Shared/f32.bend) takes words of 32
# bits to the word that the operation gives, at every live quantity of each argument.

import Base
import ../../../Shared/f32.bend as F32
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./plain.bend as P
import ./sound.bend as So
import ./laws.bend as L
import ./rn_back.bend as Rb
import ./fl_lib.bend as Li
import ../../../Shared/proofs/nums.bend as Nu

def T.f32(w: Word(Nu.n32())) -> Bk.Term:
  Sp.T.word(Nu.n32(), w)

def f32_add() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_add{}}, Word(Nu.n32()), Word(Nu.n32()), T.f32, T.f32, a => b => T.f32(F32.Float32.add(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_add{}}, hp, [El.Arg{q1, T.f32(x)}, El.Arg{q2, T.f32(y)}], T.f32(F32.Float32.add(x, y)), L.kx2(q1, q2, T.f32(x), T.f32(y), Rb.word(Nu.n32(), x), Rb.word(Nu.n32(), y)), Rb.word(Nu.n32(), F32.Float32.add(x, y)), vds => vk => vg =>
    L.give2(vds, vk, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.add(x, y)), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Li.f32_add(vds, vk, vg, x, y)))

def f32_sub() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_sub{}}, Word(Nu.n32()), Word(Nu.n32()), T.f32, T.f32, a => b => T.f32(F32.Float32.sub(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_sub{}}, hp, [El.Arg{q1, T.f32(x)}, El.Arg{q2, T.f32(y)}], T.f32(F32.Float32.sub(x, y)), L.kx2(q1, q2, T.f32(x), T.f32(y), Rb.word(Nu.n32(), x), Rb.word(Nu.n32(), y)), Rb.word(Nu.n32(), F32.Float32.sub(x, y)), vds => vk => vg =>
    L.give2(vds, vk, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.sub(x, y)), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Li.f32_sub(vds, vk, vg, x, y)))

def f32_mul() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_mul{}}, Word(Nu.n32()), Word(Nu.n32()), T.f32, T.f32, a => b => T.f32(F32.Float32.mul(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_mul{}}, hp, [El.Arg{q1, T.f32(x)}, El.Arg{q2, T.f32(y)}], T.f32(F32.Float32.mul(x, y)), L.kx2(q1, q2, T.f32(x), T.f32(y), Rb.word(Nu.n32(), x), Rb.word(Nu.n32(), y)), Rb.word(Nu.n32(), F32.Float32.mul(x, y)), vds => vk => vg =>
    L.give2(vds, vk, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.mul(x, y)), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Li.f32_mul(vds, vk, vg, x, y)))

def f32_div() -> Sp.Two(Pm.Prim.flt{Pm.Flt.f32_div{}}, Word(Nu.n32()), Word(Nu.n32()), T.f32, T.f32, a => b => T.f32(F32.Float32.div(a, b))):
  ds => t => h => k => hp => q1 => h1 => q2 => h2 => x => y =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_div{}}, hp, [El.Arg{q1, T.f32(x)}, El.Arg{q2, T.f32(y)}], T.f32(F32.Float32.div(x, y)), L.kx2(q1, q2, T.f32(x), T.f32(y), Rb.word(Nu.n32(), x), Rb.word(Nu.n32(), y)), Rb.word(Nu.n32(), F32.Float32.div(x, y)), vds => vk => vg =>
    L.give2(vds, vk, q1, h1, q2, h2, T.f32(x), T.f32(y), T.f32(F32.Float32.div(x, y)), P.word(Nu.n32(), x), P.word(Nu.n32(), y), Li.f32_div(vds, vk, vg, x, y)))

def f32_sqrt() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_sqrt{}}, Word(Nu.n32()), T.f32, a => T.f32(F32.Float32.sqrt(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_sqrt{}}, hp, [El.Arg{q, T.f32(x)}], T.f32(F32.Float32.sqrt(x)), L.kx1(q, T.f32(x), Rb.word(Nu.n32(), x)), Rb.word(Nu.n32(), F32.Float32.sqrt(x)), vds => vk => vg =>
    L.give1(vds, vk, q, hq, T.f32(x), T.f32(F32.Float32.sqrt(x)), P.word(Nu.n32(), x), Li.f32_sqrt(vds, vk, vg, x)))

def f32_floor() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_floor{}}, Word(Nu.n32()), T.f32, a => T.f32(F32.Float32.floor(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_floor{}}, hp, [El.Arg{q, T.f32(x)}], T.f32(F32.Float32.floor(x)), L.kx1(q, T.f32(x), Rb.word(Nu.n32(), x)), Rb.word(Nu.n32(), F32.Float32.floor(x)), vds => vk => vg =>
    L.give1(vds, vk, q, hq, T.f32(x), T.f32(F32.Float32.floor(x)), P.word(Nu.n32(), x), Li.f32_floor(vds, vk, vg, x)))

def f32_ceil() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_ceil{}}, Word(Nu.n32()), T.f32, a => T.f32(F32.Float32.ceil(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_ceil{}}, hp, [El.Arg{q, T.f32(x)}], T.f32(F32.Float32.ceil(x)), L.kx1(q, T.f32(x), Rb.word(Nu.n32(), x)), Rb.word(Nu.n32(), F32.Float32.ceil(x)), vds => vk => vg =>
    L.give1(vds, vk, q, hq, T.f32(x), T.f32(F32.Float32.ceil(x)), P.word(Nu.n32(), x), Li.f32_ceil(vds, vk, vg, x)))

def f32_trunc() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_trunc{}}, Word(Nu.n32()), T.f32, a => T.f32(F32.Float32.trunc(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_trunc{}}, hp, [El.Arg{q, T.f32(x)}], T.f32(F32.Float32.trunc(x)), L.kx1(q, T.f32(x), Rb.word(Nu.n32(), x)), Rb.word(Nu.n32(), F32.Float32.trunc(x)), vds => vk => vg =>
    L.give1(vds, vk, q, hq, T.f32(x), T.f32(F32.Float32.trunc(x)), P.word(Nu.n32(), x), Li.f32_trunc(vds, vk, vg, x)))

def f32_convert() -> Sp.One(Pm.Prim.flt{Pm.Flt.f32_convert{}}, Word(Nu.n32()), T.f32, a => T.f32(F32.Float32.convert(a))):
  ds => t => h => k => hp => q => hq => x =>
    L.view(ds, t, h, k, Pm.Prim.flt{Pm.Flt.f32_convert{}}, hp, [El.Arg{q, T.f32(x)}], T.f32(F32.Float32.convert(x)), L.kx1(q, T.f32(x), Rb.word(Nu.n32(), x)), Rb.word(Nu.n32(), F32.Float32.convert(x)), vds => vk => vg =>
    L.give1(vds, vk, q, hq, T.f32(x), T.f32(F32.Float32.convert(x)), P.word(Nu.n32(), x), Li.f32_convert(vds, vk, vg, x)))

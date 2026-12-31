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
import ./rn_name.bend as Rn
import ./rn_back.bend as Rb
# the fill of the law at_same
import ./change.bend as Ch
import ../../../Shared/proofs/nums.bend as Nu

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

# From the book that Prims reads
# ------------------------------
#
# A law holds in the book that Prims reads through the swap of the def's prefix
# (So.at.both), and so in the book (Rb.back).

def view(+ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, h: Sp.Holds(t, ds), +k: List<&2, Word(8n)>, +p: Pm.Prim, hp: Sp.Is(t, k, p), +xs: List<&2, El.Arg>, +r: Bk.Term,
  hx: {Rb.Args.kept(xs) == True{} : Bool}, hr: Rb.Kp(r), c: @+v: List<&2, Bk.Def> -> @+n: List<&2, Word(8n)> -> G.Good<v, p, n> -> Sp.Gives(v, n, xs, r)) -> Sp.Gives(ds, k, xs, r):
  K.both(Rn.Ok(So.R(k)), G.Good<So.V(k, ds), p, So.Vk(k)>, Sp.Gives(ds, k, xs, r), So.at.both(t, ds, h, k, p, hp), +ok => g =>
    Rb.back(So.R(k), ok, ds, k, xs, r, hx, hr, c(So.V(k, ds), So.Vk(k), g)))

def kx1(-q0: Bk.Quan, +a0: Bk.Term, k0: Rb.Kp(a0)) -> {Rb.Args.kept([El.Arg{q0, a0}]) == True{} : Bool}:
  K.and.i(Rb.kept(a0), Rb.Args.kept([]), k0, {==})

def kx2(-q0: Bk.Quan, -q1: Bk.Quan, +a0: Bk.Term, +a1: Bk.Term, k0: Rb.Kp(a0), k1: Rb.Kp(a1)) -> {Rb.Args.kept([El.Arg{q0, a0}, El.Arg{q1, a1}]) == True{} : Bool}:
  K.and.i(Rb.kept(a0), Rb.Args.kept([El.Arg{q1, a1}]), k0, K.and.i(Rb.kept(a1), Rb.Args.kept([]), k1, {==}))

def kx3(-q0: Bk.Quan, -q1: Bk.Quan, -q2: Bk.Quan, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, k0: Rb.Kp(a0), k1: Rb.Kp(a1), k2: Rb.Kp(a2)) -> {Rb.Args.kept([El.Arg{q0, a0}, El.Arg{q1, a1}, El.Arg{q2, a2}]) == True{} : Bool}:
  K.and.i(Rb.kept(a0), Rb.Args.kept([El.Arg{q1, a1}, El.Arg{q2, a2}]), k0, K.and.i(Rb.kept(a1), Rb.Args.kept([El.Arg{q2, a2}]), k1, K.and.i(Rb.kept(a2), Rb.Args.kept([]), k2, {==})))

def kx4(-q0: Bk.Quan, -q1: Bk.Quan, -q2: Bk.Quan, -q3: Bk.Quan, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, k0: Rb.Kp(a0), k1: Rb.Kp(a1), k2: Rb.Kp(a2), k3: Rb.Kp(a3)) -> {Rb.Args.kept([El.Arg{q0, a0}, El.Arg{q1, a1}, El.Arg{q2, a2}, El.Arg{q3, a3}]) == True{} : Bool}:
  K.and.i(Rb.kept(a0), Rb.Args.kept([El.Arg{q1, a1}, El.Arg{q2, a2}, El.Arg{q3, a3}]), k0, K.and.i(Rb.kept(a1), Rb.Args.kept([El.Arg{q2, a2}, El.Arg{q3, a3}]), k1, K.and.i(Rb.kept(a2), Rb.Args.kept([El.Arg{q3, a3}]), k2, K.and.i(Rb.kept(a3), Rb.Args.kept([]), k3, {==}))))

def kx5(-q0: Bk.Quan, -q1: Bk.Quan, -q2: Bk.Quan, -q3: Bk.Quan, -q4: Bk.Quan, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +a4: Bk.Term, k0: Rb.Kp(a0), k1: Rb.Kp(a1), k2: Rb.Kp(a2), k3: Rb.Kp(a3), k4: Rb.Kp(a4)) -> {Rb.Args.kept([El.Arg{q0, a0}, El.Arg{q1, a1}, El.Arg{q2, a2}, El.Arg{q3, a3}, El.Arg{q4, a4}]) == True{} : Bool}:
  K.and.i(Rb.kept(a0), Rb.Args.kept([El.Arg{q1, a1}, El.Arg{q2, a2}, El.Arg{q3, a3}, El.Arg{q4, a4}]), k0, K.and.i(Rb.kept(a1), Rb.Args.kept([El.Arg{q2, a2}, El.Arg{q3, a3}, El.Arg{q4, a4}]), k1, K.and.i(Rb.kept(a2), Rb.Args.kept([El.Arg{q3, a3}, El.Arg{q4, a4}]), k2, K.and.i(Rb.kept(a3), Rb.Args.kept([El.Arg{q4, a4}]), k3, K.and.i(Rb.kept(a4), Rb.Args.kept([]), k4, {==})))))

def kx6(-q0: Bk.Quan, -q1: Bk.Quan, -q2: Bk.Quan, -q3: Bk.Quan, -q4: Bk.Quan, -q5: Bk.Quan, +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +a4: Bk.Term, +a5: Bk.Term, k0: Rb.Kp(a0), k1: Rb.Kp(a1), k2: Rb.Kp(a2), k3: Rb.Kp(a3), k4: Rb.Kp(a4), k5: Rb.Kp(a5)) -> {Rb.Args.kept([El.Arg{q0, a0}, El.Arg{q1, a1}, El.Arg{q2, a2}, El.Arg{q3, a3}, El.Arg{q4, a4}, El.Arg{q5, a5}]) == True{} : Bool}:
  K.and.i(Rb.kept(a0), Rb.Args.kept([El.Arg{q1, a1}, El.Arg{q2, a2}, El.Arg{q3, a3}, El.Arg{q4, a4}, El.Arg{q5, a5}]), k0, K.and.i(Rb.kept(a1), Rb.Args.kept([El.Arg{q2, a2}, El.Arg{q3, a3}, El.Arg{q4, a4}, El.Arg{q5, a5}]), k1, K.and.i(Rb.kept(a2), Rb.Args.kept([El.Arg{q3, a3}, El.Arg{q4, a4}, El.Arg{q5, a5}]), k2, K.and.i(Rb.kept(a3), Rb.Args.kept([El.Arg{q4, a4}, El.Arg{q5, a5}]), k3, K.and.i(Rb.kept(a4), Rb.Args.kept([El.Arg{q5, a5}]), k4, K.and.i(Rb.kept(a5), Rb.Args.kept([]), k5, {==}))))))

# Nat
# ---

def Sp.nat_add(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_add{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.nat(Nat.add(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.nat(Nat.add(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.add(x, y)), P.nat(x), P.nat(y), N.add(vds, vk, G.i0(vds, vk, Pm.Prim.nat_add{}, vg, {==}), x, y)))

def Sp.nat_sub(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_sub{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.nat(Nat.sub(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.nat(Nat.sub(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.sub(x, y)), P.nat(x), P.nat(y), N.sub(vds, vk, G.i0(vds, vk, Pm.Prim.nat_sub{}, vg, {==}), x, y)))

def Sp.nat_mul(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_mul{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.nat(Nat.mul(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.nat(Nat.mul(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.mul(x, y)), P.nat(x), P.nat(y), N.mul(vds, vk, G.i1(vds, vk, Pm.Prim.nat_mul{}, Pm.Prim.nat_add{}, vg, {==}), x, y)))

def Sp.nat_double(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.nat_double{}, hp, [El.Arg{q, Sp.T.nat(x)}], Sp.T.nat(Nat.double(x)), kx1(q, Sp.T.nat(x), Rb.nat(x)), Rb.nat(Nat.double(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.nat(x), Sp.T.nat(Nat.double(x)), P.nat(x), N.double(vds, vk, G.i0(vds, vk, Pm.Prim.nat_double{}, vg, {==}), x)))

def Sp.nat_cmp(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_cmp{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.cmp(Nat.cmp(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.cmp(Nat.cmp(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.cmp(Nat.cmp(x, y)), P.nat(x), P.nat(y), N.cmp(vds, vk, G.i0(vds, vk, Pm.Prim.nat_cmp{}, vg, {==}), x, y)))

def Sp.nat_is_eq(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_is_eq{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.bool(Nat.is_eq(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.bool(Nat.is_eq(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_eq(x, y)), P.nat(x), P.nat(y), N.is_eq(vds, vk, G.i2(vds, vk, Pm.Prim.nat_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.nat_cmp{}, vg, {==}), x, y)))

def Sp.nat_is_ne(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_is_ne{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.bool(Nat.is_ne(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.bool(Nat.is_ne(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_ne(x, y)), P.nat(x), P.nat(y), N.is_ne(vds, vk, G.i3(vds, vk, Pm.Prim.nat_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.nat_cmp{}, vg, {==}), x, y)))

def Sp.nat_is_lt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_is_lt{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.bool(Nat.is_lt(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.bool(Nat.is_lt(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_lt(x, y)), P.nat(x), P.nat(y), N.is_lt(vds, vk, G.i2(vds, vk, Pm.Prim.nat_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.nat_cmp{}, vg, {==}), x, y)))

def Sp.nat_is_le(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_is_le{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.bool(Nat.is_le(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.bool(Nat.is_le(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_le(x, y)), P.nat(x), P.nat(y), N.is_le(vds, vk, G.i2(vds, vk, Pm.Prim.nat_is_le{}, Pm.Prim.cmp_is_le{}, Pm.Prim.nat_cmp{}, vg, {==}), x, y)))

def Sp.nat_is_gt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_is_gt{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.bool(Nat.is_gt(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.bool(Nat.is_gt(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_gt(x, y)), P.nat(x), P.nat(y), N.is_gt(vds, vk, G.i2(vds, vk, Pm.Prim.nat_is_gt{}, Pm.Prim.cmp_is_gt{}, Pm.Prim.nat_cmp{}, vg, {==}), x, y)))

def Sp.nat_is_ge(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_is_ge{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.bool(Nat.is_ge(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.bool(Nat.is_ge(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.bool(Nat.is_ge(x, y)), P.nat(x), P.nat(y), N.is_ge(vds, vk, G.i2(vds, vk, Pm.Prim.nat_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.nat_cmp{}, vg, {==}), x, y)))

def Sp.nat_min(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_min{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.nat(Nat.min(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.nat(Nat.min(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.min(x, y)), P.nat(x), P.nat(y), N.min(vds, vk, G.i0(vds, vk, Pm.Prim.nat_min{}, vg, {==}), x, y)))

def Sp.nat_max(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_max{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.nat(Nat.max(x, y)), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.nat(Nat.max(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.nat(Nat.max(x, y)), P.nat(x), P.nat(y), N.max(vds, vk, G.i0(vds, vk, Pm.Prim.nat_max{}, vg, {==}), x, y)))

def Sp.nat_divmod(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.nat_divmod{}, hp, [El.Arg{q1, Sp.T.nat(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.both(Sp.T.nat(Nat.div(x, y)), Sp.T.nat(Nat.mod(x, y))), kx2(q1, q2, Sp.T.nat(x), Sp.T.nat(y), Rb.nat(x), Rb.nat(y)), Rb.both(Sp.T.nat(Nat.div(x, y)), Sp.T.nat(Nat.mod(x, y)), Rb.nat(Nat.div(x, y)), Rb.nat(Nat.mod(x, y))), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(x), Sp.T.nat(y), Sp.T.both(Sp.T.nat(Nat.div(x, y)), Sp.T.nat(Nat.mod(x, y))), P.nat(x), P.nat(y), Dv.nat(vds, vk, G.i1(vds, vk, Pm.Prim.nat_divmod{}, Pm.Prim.nat_divmod_go{}, vg, {==}), x, y)))

# Word
# ----

def Sp.word_cmp(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  view(ds, t, h, k, Pm.Prim.word_cmp{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, v)}, El.Arg{q3, Sp.T.word(n, w)}], Sp.T.cmp(Word.cmp(n, v, w)), kx3(q1, q2, q3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, v), Rb.word(n, w)), Rb.cmp(Word.cmp(n, v, w)), vds => vk => vg =>
    give3(vds, vk, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.cmp(Word.cmp(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Wd.cmp(vds, vk, G.i1(vds, vk, Pm.Prim.word_cmp{}, Pm.Prim.word_cmp_fin{}, vg, {==}), n, v, w)))

def Sp.word_to_nat(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  view(ds, t, h, k, Pm.Prim.word_to_nat{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, w)}], Sp.T.nat(Word.to_nat(n, w)), kx2(q1, q2, Sp.T.nat(n), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, w)), Rb.nat(Word.to_nat(n, w)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.nat(Word.to_nat(n, w)), P.nat(n), P.word(n, w), Wd.to_nat(vds, vk, G.i1(vds, vk, Pm.Prim.word_to_nat{}, Pm.Prim.nat_double{}, vg, {==}), n, w)))

def Sp.word_and(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  view(ds, t, h, k, Pm.Prim.word_and{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, v)}, El.Arg{q3, Sp.T.word(n, w)}], Sp.T.word(n, Word.and(n, v, w)), kx3(q1, q2, q3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, v), Rb.word(n, w)), Rb.word(n, Word.and(n, v, w)), vds => vk => vg =>
    give3(vds, vk, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.and(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Wd.and(vds, vk, G.i1(vds, vk, Pm.Prim.word_and{}, Pm.Prim.bool_and{}, vg, {==}), n, v, w)))

def Sp.word_or(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  view(ds, t, h, k, Pm.Prim.word_or{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, v)}, El.Arg{q3, Sp.T.word(n, w)}], Sp.T.word(n, Word.or(n, v, w)), kx3(q1, q2, q3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, v), Rb.word(n, w)), Rb.word(n, Word.or(n, v, w)), vds => vk => vg =>
    give3(vds, vk, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.or(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Wd.or(vds, vk, G.i1(vds, vk, Pm.Prim.word_or{}, Pm.Prim.bool_or{}, vg, {==}), n, v, w)))

def Sp.word_xor(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  view(ds, t, h, k, Pm.Prim.word_xor{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, v)}, El.Arg{q3, Sp.T.word(n, w)}], Sp.T.word(n, Word.xor(n, v, w)), kx3(q1, q2, q3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, v), Rb.word(n, w)), Rb.word(n, Word.xor(n, v, w)), vds => vk => vg =>
    give3(vds, vk, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.xor(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Wd.xor(vds, vk, G.i1(vds, vk, Pm.Prim.word_xor{}, Pm.Prim.bool_xor{}, vg, {==}), n, v, w)))

def Sp.word_add(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  view(ds, t, h, k, Pm.Prim.word_add{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, v)}, El.Arg{q3, Sp.T.word(n, w)}], Sp.T.word(n, Word.add(n, v, w)), kx3(q1, q2, q3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, v), Rb.word(n, w)), Rb.word(n, Word.add(n, v, w)), vds => vk => vg =>
    give3(vds, vk, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.add(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Sm.add(vds, vk, G.i1(vds, vk, Pm.Prim.word_add{}, Pm.Prim.word_adc{}, vg, {==}), n, v, w)))

def Sp.word_sub(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  view(ds, t, h, k, Pm.Prim.word_sub{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, v)}, El.Arg{q3, Sp.T.word(n, w)}], Sp.T.word(n, Word.sub(n, v, w)), kx3(q1, q2, q3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, v), Rb.word(n, w)), Rb.word(n, Word.sub(n, v, w)), vds => vk => vg =>
    give3(vds, vk, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.sub(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Sm.sub(vds, vk, G.i1(vds, vk, Pm.Prim.word_sub{}, Pm.Prim.word_adc{}, vg, {==}), n, v, w)))

def Sp.word_mul(ds, t, h, k, hp, q1, h1, q2, h2, q3, h3, n, v, w):
  view(ds, t, h, k, Pm.Prim.word_mul{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, v)}, El.Arg{q3, Sp.T.word(n, w)}], Sp.T.word(n, Word.mul(n, v, w)), kx3(q1, q2, q3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, v), Rb.word(n, w)), Rb.word(n, Word.mul(n, v, w)), vds => vk => vg =>
    give3(vds, vk, q1, h1, q2, h2, q3, h3, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.word(n, Word.mul(n, v, w)), P.nat(n), P.word(n, v), P.word(n, w), Sm.mul(vds, vk, G.i2(vds, vk, Pm.Prim.word_mul{}, Pm.Prim.word_mul_go{}, Pm.Prim.word_zero{}, vg, {==}), n, v, w)))

def Sp.word_not(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  view(ds, t, h, k, Pm.Prim.word_not{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, w)}], Sp.T.word(n, Word.not(n, w)), kx2(q1, q2, Sp.T.nat(n), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, w)), Rb.word(n, Word.not(n, w)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.not(n, w)), P.nat(n), P.word(n, w), Wd.not(vds, vk, G.i1(vds, vk, Pm.Prim.word_not{}, Pm.Prim.bool_not{}, vg, {==}), n, w)))

def Sp.word_inc(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  view(ds, t, h, k, Pm.Prim.word_inc{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, w)}], Sp.T.word(n, Word.inc(n, w)), kx2(q1, q2, Sp.T.nat(n), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, w)), Rb.word(n, Word.inc(n, w)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.inc(n, w)), P.nat(n), P.word(n, w), Wd.inc(vds, vk, G.i0(vds, vk, Pm.Prim.word_inc{}, vg, {==}), n, w)))

def Sp.word_shl(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  view(ds, t, h, k, Pm.Prim.word_shl{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, w)}], Sp.T.word(n, Word.shl(n, w)), kx2(q1, q2, Sp.T.nat(n), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, w)), Rb.word(n, Word.shl(n, w)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.shl(n, w)), P.nat(n), P.word(n, w), Wd.shl(vds, vk, G.i1(vds, vk, Pm.Prim.word_shl{}, Pm.Prim.word_shl_put{}, vg, {==}), n, w)))

def Sp.word_shr(ds, t, h, k, hp, q1, h1, q2, h2, n, w):
  view(ds, t, h, k, Pm.Prim.word_shr{}, hp, [El.Arg{q1, Sp.T.nat(n)}, El.Arg{q2, Sp.T.word(n, w)}], Sp.T.word(n, Word.shr(n, w)), kx2(q1, q2, Sp.T.nat(n), Sp.T.word(n, w), Rb.nat(n), Rb.word(n, w)), Rb.word(n, Word.shr(n, w)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.nat(n), Sp.T.word(n, w), Sp.T.word(n, Word.shr(n, w)), P.nat(n), P.word(n, w), Wd.shr(vds, vk, G.i1(vds, vk, Pm.Prim.word_shr{}, Pm.Prim.word_shr_pad{}, vg, {==}), n, w)))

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
  view(ds, t, h, k, Pm.Prim.word_adc{}, hp, [Sp.On(Sp.T.nat(n)), Sp.On(Sp.T.word(n, v)), Sp.On(Sp.T.word(n, w)), Sp.On(Sp.T.bool(f)), Sp.On(Sp.T.adc()), Sp.On(Sp.T.bool(c))], Sp.T.word(n, Word.adc(n, v, w, f, c)), kx6(Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.bool(f), Sp.T.adc(), Sp.T.bool(c), Rb.nat(n), Rb.word(n, v), Rb.word(n, w), Rb.bool(f), Rb.adc(), Rb.bool(c)), Rb.word(n, Word.adc(n, v, w, f, c)), vds => vk => vg =>
    on6(vds, vk, Sp.T.nat(n), Sp.T.word(n, v), Sp.T.word(n, w), Sp.T.bool(f), Sp.T.adc(), Sp.T.bool(c), Sp.T.word(n, Word.adc(n, v, w, f, c)), P.nat(n), P.word(n, v), P.word(n, w), P.bool(f), {==}, P.bool(c), Sm.adc(vds, vk, G.i2(vds, vk, Pm.Prim.word_adc{}, Pm.Prim.bool_full_add{}, Pm.Prim.bool_not{}, vg, {==}), n, v, w, f, c)))

def Sp.word_mul_go(ds, t, h, k, hp, n, m, v, w, c):
  view(ds, t, h, k, Pm.Prim.word_mul_go{}, hp, [Sp.On(Sp.T.nat(n)), Sp.On(Sp.T.nat(m)), Sp.On(Sp.T.word(m, v)), Sp.On(Sp.T.word(n, w)), Sp.On(Sp.T.word(n, c))], Sp.T.word(n, Word.mul.go(n, m, v, w, c)), kx5(Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(m, v), Sp.T.word(n, w), Sp.T.word(n, c), Rb.nat(n), Rb.nat(m), Rb.word(m, v), Rb.word(n, w), Rb.word(n, c)), Rb.word(n, Word.mul.go(n, m, v, w, c)), vds => vk => vg =>
    on5(vds, vk, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(m, v), Sp.T.word(n, w), Sp.T.word(n, c), Sp.T.word(n, Word.mul.go(n, m, v, w, c)), P.nat(n), P.nat(m), P.word(m, v), P.word(n, w), P.word(n, c), Sm.mul_go(vds, vk, G.i2(vds, vk, Pm.Prim.word_mul_go{}, Pm.Prim.word_shl{}, Pm.Prim.word_add{}, vg, {==}), n, m, v, w, c)))

def Sp.word_pad(ds, t, h, k, hp, n, m, w):
  view(ds, t, h, k, Pm.Prim.word_pad{}, hp, [Sp.On(Sp.T.nat(n)), Sp.On(Sp.T.nat(m)), Sp.On(Sp.T.word(n, w))], Sp.T.word(Nat.add(n, m), Sd.Word.pad(n, m, w)), kx3(Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(n, w), Rb.nat(n), Rb.nat(m), Rb.word(n, w)), Rb.word(Nat.add(n, m), Sd.Word.pad(n, m, w)), vds => vk => vg =>
    on3(vds, vk, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(n, w), Sp.T.word(Nat.add(n, m), Sd.Word.pad(n, m, w)), P.nat(n), P.nat(m), P.word(n, w), By.pad(vds, vk, G.i1(vds, vk, Pm.Prim.word_pad{}, Pm.Prim.word_zero{}, vg, {==}), n, m, w)))

def Sp.word_low(ds, t, h, k, hp, n, m, w):
  view(ds, t, h, k, Pm.Prim.word_low{}, hp, [Sp.On(Sp.T.nat(n)), Sp.On(Sp.T.nat(m)), Sp.On(Sp.T.word(Nat.add(n, m), w))], Sp.T.word(n, Sd.Word.low(n, m, w)), kx3(Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(Nat.add(n, m), w), Rb.nat(n), Rb.nat(m), Rb.word(Nat.add(n, m), w)), Rb.word(n, Sd.Word.low(n, m, w)), vds => vk => vg =>
    on3(vds, vk, Sp.T.nat(n), Sp.T.nat(m), Sp.T.word(Nat.add(n, m), w), Sp.T.word(n, Sd.Word.low(n, m, w)), P.nat(n), P.nat(m), P.word(Nat.add(n, m), w), By.low(vds, vk, G.i0(vds, vk, Pm.Prim.word_low{}, vg, {==}), n, m, w)))

def Sp.nat_divmod_go(ds, t, h, k, hp, a, b):
  view(ds, t, h, k, Pm.Prim.nat_divmod_go{}, hp, [Sp.On(Sp.T.nat(a)), Sp.On(Sp.T.nat(b)), Sp.On(Sp.T.nat(0n)), Sp.On(Sp.T.nat(0n))], Sp.T.both(Sp.T.nat(Nat.div(a, 1n+b)), Sp.T.nat(Nat.mod(a, 1n+b))), kx4(Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Sp.T.nat(a), Sp.T.nat(b), Sp.T.nat(0n), Sp.T.nat(0n), Rb.nat(a), Rb.nat(b), Rb.nat(0n), Rb.nat(0n)), Rb.both(Sp.T.nat(Nat.div(a, 1n+b)), Sp.T.nat(Nat.mod(a, 1n+b)), Rb.nat(Nat.div(a, 1n+b)), Rb.nat(Nat.mod(a, 1n+b))), vds => vk => vg =>
    on4(vds, vk, Sp.T.nat(a), Sp.T.nat(b), Sp.T.nat(0n), Sp.T.nat(0n), Sp.T.both(Sp.T.nat(Nat.div(a, 1n+b)), Sp.T.nat(Nat.mod(a, 1n+b))), P.nat(a), P.nat(b), P.nat(0n), P.nat(0n), Dv.nat_go2(vds, vk, G.i0(vds, vk, Pm.Prim.nat_divmod_go{}, vg, {==}), a, b)))

def Sp.u32_divmod_go(ds, t, h, k, hp, v, b, h0):
  view(ds, t, h, k, Pm.Prim.u32_divmod_go{}, hp, [Sp.On(Sp.T.nat(Nu.n32())), Sp.On(Sp.T.word(Nu.n32(), v)), Sp.On(Sp.T.u32(b))], Sp.T.both(Sp.T.word(Nu.n32(), Sp.Bits(U32.div(U32{v}, b))), Sp.T.u32(U32.mod(U32{v}, b))), kx3(Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Sp.T.nat(Nu.n32()), Sp.T.word(Nu.n32(), v), Sp.T.u32(b), Rb.nat(Nu.n32()), Rb.word(Nu.n32(), v), Rb.u32(b)), Rb.both(Sp.T.word(Nu.n32(), Sp.Bits(U32.div(U32{v}, b))), Sp.T.u32(U32.mod(U32{v}, b)), Rb.word(Nu.n32(), Sp.Bits(U32.div(U32{v}, b))), Rb.u32(U32.mod(U32{v}, b))), vds => vk => vg =>
    on3(vds, vk, Sp.T.nat(Nu.n32()), Sp.T.word(Nu.n32(), v), Sp.T.u32(b), Sp.T.both(Sp.T.word(Nu.n32(), Sp.Bits(U32.div(U32{v}, b))), Sp.T.u32(U32.mod(U32{v}, b))), P.nat(Nu.n32()), P.word(Nu.n32(), v), P.u32(b), Dv.go2(vds, vk, G.i2(vds, vk, Pm.Prim.u32_divmod_go{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_divmod_go_rec{}, vg, {==}), v, b, h0)))

# U32
# ---

def Sp.u32_add(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_add{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.add(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.add(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.add(x, y)), P.u32(x), P.u32(y), U.add(vds, vk, G.i1(vds, vk, Pm.Prim.u32_add{}, Pm.Prim.word_add{}, vg, {==}), x, y)))

def Sp.u32_sub(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_sub{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.sub(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.sub(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.sub(x, y)), P.u32(x), P.u32(y), U.sub(vds, vk, G.i1(vds, vk, Pm.Prim.u32_sub{}, Pm.Prim.word_sub{}, vg, {==}), x, y)))

def Sp.u32_mul(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_mul{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.mul(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.mul(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.mul(x, y)), P.u32(x), P.u32(y), U.mul(vds, vk, G.i1(vds, vk, Pm.Prim.u32_mul{}, Pm.Prim.word_mul{}, vg, {==}), x, y)))

def Sp.u32_div(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_div{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.div(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.div(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.div(x, y)), P.u32(x), P.u32(y), Dv.div(vds, vk, G.i2(vds, vk, Pm.Prim.u32_div{}, Pm.Prim.u32_div_if{}, Pm.Prim.u32_is_zero{}, vg, {==}), x, y)))

def Sp.u32_mod(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_mod{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.mod(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.mod(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.mod(x, y)), P.u32(x), P.u32(y), Dv.mod(vds, vk, G.i2(vds, vk, Pm.Prim.u32_mod{}, Pm.Prim.u32_mod_if{}, Pm.Prim.u32_is_zero{}, vg, {==}), x, y)))

def Sp.u32_and(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_and{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.and(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.and(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.and(x, y)), P.u32(x), P.u32(y), U.and(vds, vk, G.i1(vds, vk, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, vg, {==}), x, y)))

def Sp.u32_or(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_or{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.or(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.or(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.or(x, y)), P.u32(x), P.u32(y), U.or(vds, vk, G.i1(vds, vk, Pm.Prim.u32_or{}, Pm.Prim.word_or{}, vg, {==}), x, y)))

def Sp.u32_xor(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_xor{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.xor(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.xor(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.xor(x, y)), P.u32(x), P.u32(y), U.xor(vds, vk, G.i1(vds, vk, Pm.Prim.u32_xor{}, Pm.Prim.word_xor{}, vg, {==}), x, y)))

def Sp.u32_not(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_not{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.u32(U32.not(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.u32(U32.not(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.u32(U32.not(x)), P.u32(x), U.not(vds, vk, G.i1(vds, vk, Pm.Prim.u32_not{}, Pm.Prim.word_not{}, vg, {==}), x)))

def Sp.u32_inc(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_inc{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.u32(U32.inc(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.u32(U32.inc(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.u32(U32.inc(x)), P.u32(x), U.inc(vds, vk, G.i1(vds, vk, Pm.Prim.u32_inc{}, Pm.Prim.word_inc{}, vg, {==}), x)))

def Sp.u32_shl(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_shl{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.u32(U32.shl(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.u32(U32.shl(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.u32(U32.shl(x)), P.u32(x), U.shl(vds, vk, G.i1(vds, vk, Pm.Prim.u32_shl{}, Pm.Prim.word_shl{}, vg, {==}), x)))

def Sp.u32_shr(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_shr{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.u32(U32.shr(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.u32(U32.shr(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.u32(U32.shr(x)), P.u32(x), U.shr(vds, vk, G.i1(vds, vk, Pm.Prim.u32_shr{}, Pm.Prim.word_shr{}, vg, {==}), x)))

def Sp.u32_shln(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_shln{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.u32(U32.shln(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.nat(y), Rb.u32(x), Rb.nat(y)), Rb.u32(U32.shln(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.nat(y), Sp.T.u32(U32.shln(x, y)), P.u32(x), P.nat(y), U.shln(vds, vk, G.i1(vds, vk, Pm.Prim.u32_shln{}, Pm.Prim.u32_shl{}, vg, {==}), x, y)))

def Sp.u32_shrn(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_shrn{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.nat(y)}], Sp.T.u32(U32.shrn(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.nat(y), Rb.u32(x), Rb.nat(y)), Rb.u32(U32.shrn(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.nat(y), Sp.T.u32(U32.shrn(x, y)), P.u32(x), P.nat(y), U.shrn(vds, vk, G.i1(vds, vk, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, vg, {==}), x, y)))

def Sp.u32_cmp(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_cmp{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.cmp(U32.cmp(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.cmp(U32.cmp(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.cmp(U32.cmp(x, y)), P.u32(x), P.u32(y), U.cmp(vds, vk, G.i1(vds, vk, Pm.Prim.u32_cmp{}, Pm.Prim.word_cmp{}, vg, {==}), x, y)))

def Sp.u32_is_eq(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_is_eq{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.bool(U32.is_eq(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.bool(U32.is_eq(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_eq(x, y)), P.u32(x), P.u32(y), U.is_eq(vds, vk, G.i2(vds, vk, Pm.Prim.u32_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, vg, {==}), x, y)))

def Sp.u32_is_ne(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_is_ne{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.bool(U32.is_ne(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.bool(U32.is_ne(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_ne(x, y)), P.u32(x), P.u32(y), U.is_ne(vds, vk, G.i3(vds, vk, Pm.Prim.u32_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, vg, {==}), x, y)))

def Sp.u32_is_lt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_is_lt{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.bool(U32.is_lt(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.bool(U32.is_lt(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_lt(x, y)), P.u32(x), P.u32(y), U.is_lt(vds, vk, G.i2(vds, vk, Pm.Prim.u32_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.u32_cmp{}, vg, {==}), x, y)))

def Sp.u32_is_le(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_is_le{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.bool(U32.is_le(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.bool(U32.is_le(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_le(x, y)), P.u32(x), P.u32(y), U.is_le(vds, vk, G.i2(vds, vk, Pm.Prim.u32_is_le{}, Pm.Prim.cmp_is_le{}, Pm.Prim.u32_cmp{}, vg, {==}), x, y)))

def Sp.u32_is_gt(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_is_gt{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.bool(U32.is_gt(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.bool(U32.is_gt(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_gt(x, y)), P.u32(x), P.u32(y), U.is_gt(vds, vk, G.i2(vds, vk, Pm.Prim.u32_is_gt{}, Pm.Prim.cmp_is_gt{}, Pm.Prim.u32_cmp{}, vg, {==}), x, y)))

def Sp.u32_is_ge(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_is_ge{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.bool(U32.is_ge(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.bool(U32.is_ge(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.bool(U32.is_ge(x, y)), P.u32(x), P.u32(y), U.is_ge(vds, vk, G.i2(vds, vk, Pm.Prim.u32_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.u32_cmp{}, vg, {==}), x, y)))

def Sp.u32_is_zero(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_is_zero{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.bool(U32.is_zero(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.bool(U32.is_zero(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.bool(U32.is_zero(x)), P.u32(x), U.is_zero(vds, vk, G.i2(vds, vk, Pm.Prim.u32_is_zero{}, Pm.Prim.u32_is_eq{}, Pm.Prim.u32_lit0{}, vg, {==}), x)))

def Sp.u32_min(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_min{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.min(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.min(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.min(x, y)), P.u32(x), P.u32(y), U.min(vds, vk, G.i2(vds, vk, Pm.Prim.u32_min{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}, vg, {==}), x, y)))

def Sp.u32_max(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.u32_max{}, hp, [El.Arg{q1, Sp.T.u32(x)}, El.Arg{q2, Sp.T.u32(y)}], Sp.T.u32(U32.max(x, y)), kx2(q1, q2, Sp.T.u32(x), Sp.T.u32(y), Rb.u32(x), Rb.u32(y)), Rb.u32(U32.max(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.u32(x), Sp.T.u32(y), Sp.T.u32(U32.max(x, y)), P.u32(x), P.u32(y), U.max(vds, vk, G.i2(vds, vk, Pm.Prim.u32_max{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}, vg, {==}), x, y)))

def Sp.u32_to_nat(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_to_nat{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.nat(U32.to_nat(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.nat(U32.to_nat(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.nat(U32.to_nat(x)), P.u32(x), U.to_nat(vds, vk, G.i1(vds, vk, Pm.Prim.u32_to_nat{}, Pm.Prim.word_to_nat{}, vg, {==}), x)))

def Sp.u32_from_nat(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_from_nat{}, hp, [El.Arg{q, Sp.T.nat(x)}], Sp.T.u32(U32.from_nat(x)), kx1(q, Sp.T.nat(x), Rb.nat(x)), Rb.u32(U32.from_nat(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.nat(x), Sp.T.u32(U32.from_nat(x)), P.nat(x), U.from_nat(vds, vk, G.i2(vds, vk, Pm.Prim.u32_from_nat{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_inc{}, vg, {==}), x)))

def Sp.u32_popcount(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_popcount{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.nat(U32.popcount(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.nat(U32.popcount(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.nat(U32.popcount(x)), P.u32(x), Cn.popcount(vds, vk, vg, x)))

def Sp.u32_ctz(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_ctz{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.nat(U32.ctz(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.nat(U32.ctz(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.nat(U32.ctz(x)), P.u32(x), Cn.ctz(vds, vk, vg, x)))

def Sp.u32_log2(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.u32_log2{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.nat(U32.log2(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.nat(U32.log2(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.nat(U32.log2(x)), P.u32(x), Cn.log2(vds, vk, vg, x)))

# Bytes
# -----

def Sp.byte_is_eq(ds, t, h, k, hp, q1, h1, q2, h2, x, y):
  view(ds, t, h, k, Pm.Prim.byte_is_eq{}, hp, [El.Arg{q1, Sp.T.byte(x)}, El.Arg{q2, Sp.T.byte(y)}], Sp.T.bool(Sd.Byte.is_eq(x, y)), kx2(q1, q2, Sp.T.byte(x), Sp.T.byte(y), Rb.word(8n, x), Rb.word(8n, y)), Rb.bool(Sd.Byte.is_eq(x, y)), vds => vk => vg =>
    give2(vds, vk, q1, h1, q2, h2, Sp.T.byte(x), Sp.T.byte(y), Sp.T.bool(Sd.Byte.is_eq(x, y)), P.word(8n, x), P.word(8n, y), By.is_eq(vds, vk, G.i2(vds, vk, Pm.Prim.byte_is_eq{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.word_cmp{}, vg, {==}), x, y)))

def Sp.byte_from_u32(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.byte_from_u32{}, hp, [El.Arg{q, Sp.T.u32(x)}], Sp.T.byte(Sd.Byte.from_u32(x)), kx1(q, Sp.T.u32(x), Rb.u32(x)), Rb.word(8n, Sd.Byte.from_u32(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.u32(x), Sp.T.byte(Sd.Byte.from_u32(x)), P.u32(x), By.from_u32(vds, vk, G.i1(vds, vk, Pm.Prim.byte_from_u32{}, Pm.Prim.word_low{}, vg, {==}), x)))

def Sp.byte_to_u32(ds, t, h, k, hp, q, hq, x):
  view(ds, t, h, k, Pm.Prim.byte_to_u32{}, hp, [El.Arg{q, Sp.T.byte(x)}], Sp.T.u32(Sd.Byte.to_u32(x)), kx1(q, Sp.T.byte(x), Rb.word(8n, x)), Rb.u32(Sd.Byte.to_u32(x)), vds => vk => vg =>
    give1(vds, vk, q, hq, Sp.T.byte(x), Sp.T.u32(Sd.Byte.to_u32(x)), P.word(8n, x), By.to_u32(vds, vk, G.i1(vds, vk, Pm.Prim.byte_to_u32{}, Pm.Prim.word_pad{}, vg, {==}), x)))

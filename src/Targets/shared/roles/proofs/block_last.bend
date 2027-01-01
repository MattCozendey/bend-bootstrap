# roles: the runs of the writer of a block at the own words of a value
# ===================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_items.bend as I
import ./block_put.bend as Pu
import ./block_step.bend as St
import ./block_leaf.bend as Lf
import ./block_state.bend as T
import ./block_run.bend as R

# the step to the function of the word
def go(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +w: Nt.Wd, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == w : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.last(T.C.b(c))}, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c)) : Nt.Res}:
  Lf.entry(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), q, l, t, n, m, lt, zt, te, w, Nt.Wd.num{1n}, ew, ef, Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.last(T.C.b(c))}, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c)), Inl{({==}, ([Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w], ({==}, {==})))})

def twice(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +w: Nt.Wd, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == w : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}, +res: Nt.Res, h: Do.Does(Do.Fun.body(Bl.Fun.last(T.C.b(c))), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c), res)) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == res : Nt.Res}:
  Equal.trans(Nt.Res, Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m), Gc.Fn.run(1n+q, Nt.Fn.rt{Bl.Code.last(T.C.b(c))}, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c)), res, go(c, 1n+q, l, t, n, m, w, lt, zt, te, ew, ef),
    Do.fun.run(Bl.Fun.last(T.C.b(c)), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c), res, R.last.here(c), {==}, h))

def pair.q0(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(3)))) : Nt.Res}:
  twice(c, q, l, t, n, m, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, p, o}, lt, zt, te, ew, ef, Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(3)))),
    Inr{({==}, Inl{({==}, Inl{({==}, St.leaf(T.C.b(c), Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.pair(Bk.Quan.Q0{})), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, p, o}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(3)))), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), m, T.C.a(c), l, t, T.C.z(c), n, Lf.Bits(0), Lf.Bits(3), T.two(c), lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(3))), St.Mems(m, Nat.add(l, T.C.a(c)), Lf.Bits(0), Lf.Bits(3))}, 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, p, o}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})

def pair.q1(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(4)))) : Nt.Res}:
  twice(c, q, l, t, n, m, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, p, o}, lt, zt, te, ew, ef, Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(4)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, St.leaf(T.C.b(c), Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.pair(Bk.Quan.Q1{})), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, p, o}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(4)))), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), m, T.C.a(c), l, t, T.C.z(c), n, Lf.Bits(0), Lf.Bits(4), T.two(c), lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(4))), St.Mems(m, Nat.add(l, T.C.a(c)), Lf.Bits(0), Lf.Bits(4))}, 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, p, o}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})})

def pair.q2(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(5)))) : Nt.Res}:
  twice(c, q, l, t, n, m, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, p, o}, lt, zt, te, ew, ef, Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(5)))),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, St.leaf(T.C.b(c), Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.pair(Bk.Quan.Q2{})), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, p, o}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(5)))), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), m, T.C.a(c), l, t, T.C.z(c), n, Lf.Bits(0), Lf.Bits(5), T.two(c), lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(5))), St.Mems(m, Nat.add(l, T.C.a(c)), Lf.Bits(0), Lf.Bits(5))}, 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, p, o}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})})})

def con.cell(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +tl: {Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 1n), Some{Nt.Wd.none{}}) == Some{True{}} : Maybe<&2, Bool>}, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.con{}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(13)))) : Nt.Res}:
  twice(c, q, l, t, n, m, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, lt, zt, te, ew, ef, Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(13)))),
    Inl{({==}, Inl{(tl, St.leaf(T.C.b(c), Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(13)))), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), m, T.C.a(c), l, t, T.C.z(c), n, Lf.Bits(0), Lf.Bits(13), T.two(c), lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(13))), St.Mems(m, Nat.add(l, T.C.a(c)), Lf.Bits(0), Lf.Bits(13))}, 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))})})

def Mid(+c: T.Ctx, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem()) -> I.Mem():
  Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(12)))

def Mid2(+c: T.Ctx, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem()) -> I.Mem():
  Nt.Wds.set(Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(12))), Nat.add(1n+l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(13)))

def Mid3(+c: T.Ctx, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem()) -> I.Mem():
  Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(12))), Nat.add(1n+l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(13))), Nat.add(2n+l, T.C.a(c)), St.Raw(Lf.Bits(0), Lf.Bits(13)))

def con.end(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +tl: {Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 1n), Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, +lt2: Gc.Le(2n+Nat.add(l, T.C.a(c)), T.C.end(c)), +lt3: Gc.Le(3n+Nat.add(l, T.C.a(c)), T.C.end(c)), +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.con{}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 3n+l, t, n, Mid3(c, l, t, n, m)) : Nt.Res}:
  twice(c, q, l, t, n, m, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, lt, zt, te, ew, ef, Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 3n+l, t, n, Mid3(c, l, t, n, m)),
    Inl{({==}, Inr{(tl, St.word(Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.nil()), Cd.Word.put(Rt.L(0n), Cd.Exp.skip(Rt.L(1n), 8n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), Bl.Leaf.at(T.C.b(c), Cd.Exp.skip(Rt.L(1n), 16n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()))), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 3n+l, t, n, Mid3(c, l, t, n, m)), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), m, T.C.a(c), l, Lf.Bits(0), Lf.Bits(12), T.two(c), lt, {==}, St.loc(St.Mems(m, Nat.add(l, T.C.a(c)), Lf.Bits(0), Lf.Bits(12)), 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))),
    St.word(Cd.Exp.skip(Rt.L(1n), 8n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), Bl.Leaf.at(T.C.b(c), Cd.Exp.skip(Rt.L(1n), 16n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con())), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 3n+l, t, n, Mid3(c, l, t, n, m)), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), Mid(c, l, t, n, m), T.C.a(c), 1n+l, Lf.Bits(0), Lf.Bits(13), T.two(c), lt2, {==}, St.skip(St.Mems(Mid(c, l, t, n, m), Nat.add(1n+l, T.C.a(c)), Lf.Bits(0), Lf.Bits(13)), Rt.L(1n), 8n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.r(c), T.C.g(c), Pu.At(l, 0n), St.loc(St.Mems(Mid(c, l, t, n, m), Nat.add(1n+l, T.C.a(c)), Lf.Bits(0), Lf.Bits(13)), 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), Pu.fits(l, 7n, T.C.a(c), T.C.end(c), T.cap.is(c), T.two(c), lt, {==})), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))),
    St.leaf(T.C.b(c), Cd.Exp.skip(Rt.L(1n), 16n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 3n+l, t, n, Mid3(c, l, t, n, m)), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), Mid2(c, l, t, n, m), T.C.a(c), 2n+l, t, T.C.z(c), n, Lf.Bits(0), Lf.Bits(13), T.two(c), lt3, {==}, {==}, {==}, {==},
    St.skip(Con{Mid3(c, l, t, n, m), St.Mems(Mid2(c, l, t, n, m), Nat.add(2n+l, T.C.a(c)), Lf.Bits(0), Lf.Bits(13))}, Rt.L(1n), 16n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.r(c), T.C.g(c), Pu.At(l, 0n), St.loc(Con{Mid3(c, l, t, n, m), St.Mems(Mid2(c, l, t, n, m), Nat.add(2n+l, T.C.a(c)), Lf.Bits(0), Lf.Bits(13))}, 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), Pu.fits(1n+l, 7n, T.C.a(c), T.C.end(c), T.cap.is(c), T.two(c), lt2, {==})), ({==}, ({==}, ({==}, ({==}, Unit{})))), ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))))})})

# the high half of the word of a constructor with f fields
def Hi(+f: Nat) -> Word(32n):
  Lf.Bits(U32.add(6, U32.mul(256, U32.from_nat(f))))

def hi.op(f: Nat, few: Gc.Le(f, 15n)) -> {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_add{}}, Some{Nt.Wd.u32{Lf.Bits(6)}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{Nt.Wd.u32{Lf.Bits(256)}}, Nt.Exp.op.run(Nt.Op.u32_of_num{}, Some{Nt.Wd.num{f}}, Some{Nt.Wd.none{}}))) == Some{Nt.Wd.u32{Hi(f)}} : Maybe<&2, Nt.Wd>}:
  match f few:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n+(+i) no: K.ff({Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_add{}}, Some{Nt.Wd.u32{Lf.Bits(6)}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{Nt.Wd.u32{Lf.Bits(256)}}, Nt.Exp.op.run(Nt.Op.u32_of_num{}, Some{Nt.Wd.num{16n+i}}, Some{Nt.Wd.none{}}))) == Some{Nt.Wd.u32{Hi(16n+i)}} : Maybe<&2, Nt.Wd>}, no)

def few.fits(f: Nat, few: Gc.Le(f, 15n)) -> {Nt.Nat.fits(f) == True{} : Bool}:
  match f few:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n+(+i) no: K.ff({Nt.Nat.fits(16n+i) == True{} : Bool}, no)

def load.has(-b: Bool, +m: I.Mem(), +a: Nat, h: {b == True{} : Bool}) -> {Nt.Mem.load.if(b, m, a) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, b, True{}, h) : {Nt.Mem.load.if(_, m, a) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}
  {==}

def hi.each(ms: List<&2, I.Mem()>, +c: T.Ctx, +l: Nat, +t: Nat, +n: Nat, +d: Bool, +p: Nat, +o: Bool, +j: Nm.Name(), +f: Nat, +v: Word(32n), +few: Gc.Le(f, 15n), +has: {Nt.Mem.has(p, Hp.Eng.pages(T.C.g(c))) == True{} : Bool}) ->
  Pu.Each(Cd.Exp.add(Cd.Exp.u32(Bl.Tag.ctor()), Cd.Exp.mul(Cd.Exp.u32(256), Rt.Op1(Nt.Op.u32_of_num{}, Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(6n), 0n}, Rt.L(6n)}))), [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, Nt.Wd.u32{v}], ms, T.C.r(c), T.C.g(c), Nt.Wd.u32{Hi(f)}):
  match ms:
    case Nil{}: Unit{}
    case Con{+m, +rest}:
      ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, T.C.r(c), T.C.g(c)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(6n), 0n}, Rt.L(6n)}, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, Nt.Wd.u32{v}]), Some{Nt.Wd.num{f}}, R.size.is(Nt.Cell.ctor{j, f}, d, p, o, Nt.Mem.get(m, p), f, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, 0n), load.has(Nt.Mem.has(p, Hp.Eng.pages(T.C.g(c))), m, p, has), R.size.ctor(j, f, Nt.Mem.get(m, p)), few.fits(f, few))) :
        {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_add{}}, Some{Nt.Wd.u32{Lf.Bits(6)}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{Nt.Wd.u32{Lf.Bits(256)}}, Nt.Exp.op.run(Nt.Op.u32_of_num{}, _, Some{Nt.Wd.none{}}))) == Some{Nt.Wd.u32{Hi(f)}} : Maybe<&2, Nt.Wd>}; hi.op(f, few)), hi.each(rest, c, l, t, n, d, p, o, j, f, v, few, has))

def ctor(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +j: Nm.Name(), +f: Nat, +few: Gc.Le(f, 15n), +v: Word(32n), +has: {Nt.Mem.has(p, Hp.Eng.pages(T.C.g(c))) == True{} : Bool}, +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.label(T.C.b(c))}, [Nt.Wd.lab{j}], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c)) == Nt.Res.ret{Nt.Wd.u32{v}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(v, Hi(f)))) : Nt.Res}:
  twice(c, q, l, t, n, m, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, lt, zt, te, ew, ef, Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(v, Hi(f)))),
    Inr{({==}, Inr{({==}, ([Nt.Wd.lab{j}], (Nt.Wd.u32{v}, (Hp.State.of(m, T.C.r(c), T.C.g(c)), ({==}, (found, Inr{({==}, St.leaf(T.C.b(c), Rt.L(1n), Rt.L(7n), Cd.Exp.add(Cd.Exp.u32(Bl.Tag.ctor()), Cd.Exp.mul(Cd.Exp.u32(256), Rt.Op1(Nt.Op.u32_of_num{}, Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(6n), 0n}, Rt.L(6n)}))), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, Nt.Wd.u32{v}], T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, 1n+l, t, n, Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(v, Hi(f)))), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), m, T.C.a(c), l, t, T.C.z(c), n, v, Hi(f), T.two(c), lt, {==}, {==}, {==}, {==},
    St.loc(Con{Nt.Wds.set(m, Nat.add(l, T.C.a(c)), St.Raw(v, Hi(f))), St.Mems(m, Nat.add(l, T.C.a(c)), v, Hi(f))}, 1n, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, Nt.Wd.u32{v}], T.C.r(c), T.C.g(c), Nt.Wd.num{Pu.At(l, 0n)}, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))), hi.each(Pu.High.mems(m, Nat.add(l, T.C.a(c)), v, Hi(f)), c, l, t, n, d, p, o, j, f, v, few, has), {==}))}))))))})})

def ctor.no(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +j: Nm.Name(), +f: Nat, +few: Gc.Le(f, 15n), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.label(T.C.b(c))}, [Nt.Wd.lab{j}], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c)) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{1n} : Nt.Wd}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 2n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}:
  twice(c, q, l, t, n, m, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, lt, zt, te, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))},
    Inr{({==}, Inr{({==}, ([Nt.Wd.lab{j}], (Nt.Wd.none{}, (Hp.State.of(m, T.C.r(c), T.C.g(c)), ({==}, (found, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))})})

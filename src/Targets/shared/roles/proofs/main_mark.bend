# roles: a main sets its mark
# ===========================
#
# Mark.set and Dist.set of ../main.bend, in the middle of any code. The sum of Reg.hp and the distance must have 32 bits, or the
# run is wrong: so the distance is at most Ask.most(), and doubling keeps that.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../main.bend as Ma
import ../pays.bend as Py
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as H
import ./mark.bend as Mk
import ./main_kept.bend as Ke

# a distance
def Small(+n: Nat) -> Data:
  Gc.Le(n, U32.to_nat(Gc.Ask.most()))

def Fits(+n: Nat) -> Data:
  {Nt.Nat.fits(n) == True{} : Bool}

# the most words of an offer
def Few(+n: Nat) -> Data:
  Gc.Le(n, Ma.Offer.words())

def small.fits(+n: Nat, +h: Small(n)) -> Fits(n):
  Ft.fits.le(n, Gc.Ask.most(), h)

# Where the mark is
# -----------------

def Pick(b: Bool, a: Nat, c: Nat) -> Nat:
  match b:
    case True{}: a
    case False{}: c

def Far(+hp: Nat, +lim: Nat, +n: Nat) -> Nat:
  Pick(Nat.is_lt(Nat.add(n, hp), lim), Nat.add(n, hp), lim)

# the words of the distance n that are past the limit
def Left(+hp: Nat, +lim: Nat, +n: Nat) -> Nat:
  Pick(Nat.is_lt(Nat.add(n, hp), lim), 0n, Nat.sub(Nat.add(n, hp), lim))

def far.le(b: Bool, +x: Nat, +lim: Nat, +e: {Nat.is_lt(x, lim) == b : Bool}) -> Gc.Le(Pick(b, x, lim), lim):
  match b:
    case True{}: K.le.trans(x, 1n+x, lim, L.le.up(1n, x), K.lt.le(x, lim, e))
    case False{}: K.le.refl(lim)

def sub.back(l: Nat, x: Nat, h: Gc.Le(l, x)) -> {Nat.add(l, Nat.sub(x, l)) == x : Nat}:
  match l x h:
    case 0n +x _: K.sub.zero(x)
    case 1n+(+p) 0n h: K.ff({Nat.add(1n+p, 0n) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q) h: Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, Nat.sub(q, p)), q, sub.back(p, q, h))

def sub.sum(+x: Nat, +l: Nat, +n: Nat, +h: Nat, hl: Gc.Le(h, l), +hx: Gc.Le(x, Nat.add(n, h)), +lx: Gc.Le(l, x)) -> Gc.Le(Nat.sub(x, l), n):
  +e = {sub.back(l, x, lx) : {Nat.add(l, Nat.sub(x, l)) == x : Nat}}
  +d = Nat.sub(x, l)
  L.lin([d, l, n, h], L.V{0n}, L.V{2n}, [L.F{L.V{3n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{3n}}}], (hl, ((%Equal.sym(Nat, Nat.add(l, d), x, e) : Gc.Le(_, Nat.add(n, h)); hx), Unit{})), {==})

def left.le(b: Bool, +hp: Nat, +lim: Nat, +n: Nat, +hl: Gc.Le(hp, lim), +e: {Nat.is_lt(Nat.add(n, hp), lim) == b : Bool}) -> Gc.Le(Pick(b, 0n, Nat.sub(Nat.add(n, hp), lim)), n):
  match b:
    case True{}: K.le.of_zero(n)
    case False{}: sub.sum(Nat.add(n, hp), lim, n, hp, hl, K.le.refl(Nat.add(n, hp)), K.lt.not(Nat.add(n, hp), lim, e))

# The code
# --------

def far.exp(+m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +d: Nt.Exp, +n: Nat, +hd: R.Num(m, r, g, ls, d, n), +f: Fits(Nat.add(n, Gc.Regs.hp(r)))) -> {Nt.State.exp(R.St(m, r, g), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), ls) == Some{Nt.Wd.adr{Nat.add(n, Gc.Regs.hp(r))}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{+hp, +lim, +w1, +w2, +tp, +fu, +en, +nx}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, Gc.Regs{hp, lim, w1, w2, tp, fu, en, nx}, g), d, ls), Some{Nt.Wd.num{n}}, hd) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _) == Some{Nt.Wd.adr{Nat.add(n, hp)}} : Maybe<&2, Nt.Wd>}
      O.plus(hp, n, f)

def lim.exp(+m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem()) -> {Nt.State.exp(R.St(m, r, g), Rt.Reg(Nt.Reg.lim()), ls) == Some{Nt.Wd.adr{Hp.Regs.lim(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def adr.lt(b: Bool, +x: Nat, +y: Nat, +e: {Nat.is_lt(x, y) == b : Bool}) -> {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{x}, Nt.Wd.adr{y}) == Some{b} : Maybe<&2, Bool>}:
  match b:
    case True{}: O.lt.yes(x, y, K.lt.le(x, y, e))
    case False{}: O.lt.no(x, y, K.lt.not(x, y, e))

def pick.mark(b: Bool, +x: Nat, +y: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.adr{x}}, Some{Nt.Wd.adr{y}}) == Some{Nt.Wd.adr{Pick(b, x, y)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def pick.left(b: Bool, +x: Nat, +y: Nat, +z: Maybe<&2, Nt.Wd>, h: @u: {b == False{} : Bool} -> {z == Some{Nt.Wd.num{Nat.sub(x, y)}} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{0n}}, z) == Some{Nt.Wd.num{Pick(b, 0n, Nat.sub(x, y))}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}: {==}
    case False{}: h({==})

# the mark after the distance d, which gives n
def mark.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +d: Nt.Exp, +n: Nat, +hd: R.Num(m, r, g, ls, d, n), +f: Fits(Nat.add(n, Gc.Regs.hp(r)))) ->
  {Nt.State.exp(R.St(m, r, g), Nt.Exp.if{Nt.Test.lt{}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim())}, ls) == Some{Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}} : Maybe<&2, Nt.Wd>}:
  +x = Nat.add(n, Gc.Regs.hp(r))
  +y = Hp.Regs.lim(r)
  +z = {Some{Nt.Wd.adr{Pick(Nat.is_lt(x, y), x, y)}} : Maybe<&2, Nt.Wd>}
  +le = {Nt.State.exp(R.St(m, r, g), Rt.Reg(Nt.Reg.lim()), ls) : Maybe<&2, Nt.Wd>}
  +fe = {Nt.State.exp(R.St(m, r, g), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), ls) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, fe, Some{Nt.Wd.adr{x}}, far.exp(m, r, g, ls, d, n, hd, f)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, le), _, le) == z : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, le, Some{Nt.Wd.adr{y}}, lim.exp(m, r, g, ls)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{x}}, _), Some{Nt.Wd.adr{x}}, _) == z : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{x}, Nt.Wd.adr{y}), Some{Nat.is_lt(x, y)}, adr.lt(Nat.is_lt(x, y), x, y, {==})) : {Nt.Exp.if.run(_, Some{Nt.Wd.adr{x}}, Some{Nt.Wd.adr{y}}) == z : Maybe<&2, Nt.Wd>}
  pick.mark(Nat.is_lt(x, y), x, y)

# what is left of the distance
def left.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +d: Nt.Exp, +n: Nat, +hd: R.Num(m, r, g, ls, d, n), +f: Fits(Nat.add(n, Gc.Regs.hp(r)))) ->
  R.Num(m, r, g, ls, Nt.Exp.if{Nt.Test.lt{}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim()), Rt.N(0n), Rt.Span(Rt.Reg(Nt.Reg.lim()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d))}, Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)):
  +x = Nat.add(n, Gc.Regs.hp(r))
  +y = Hp.Regs.lim(r)
  +z = {Some{Nt.Wd.num{Pick(Nat.is_lt(x, y), 0n, Nat.sub(x, y))}} : Maybe<&2, Nt.Wd>}
  +le = {Nt.State.exp(R.St(m, r, g), Rt.Reg(Nt.Reg.lim()), ls) : Maybe<&2, Nt.Wd>}
  +fe = {Nt.State.exp(R.St(m, r, g), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), ls) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, fe, Some{Nt.Wd.adr{x}}, far.exp(m, r, g, ls, d, n, hd, f)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, le), Some{Nt.Wd.num{0n}}, Nt.Exp.op.run(Nt.Op.span{}, _, le)) == z : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, le, Some{Nt.Wd.adr{y}}, lim.exp(m, r, g, ls)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{x}}, _), Some{Nt.Wd.num{0n}}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{x}}, _)) == z : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{x}, Nt.Wd.adr{y}), Some{Nat.is_lt(x, y)}, adr.lt(Nat.is_lt(x, y), x, y, {==})) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{0n}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{y})) == z : Maybe<&2, Nt.Wd>}
  pick.left(Nat.is_lt(x, y), x, y, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{y}), u => O.span(x, y, K.lt.not(x, y, u), Sg.fits.less(Nat.sub(x, y), x, K.sub.le(x, y), f)))

# The memory and the registers after it
def Mark.mem(+m: T.Mem(), +r: Gc.Regs, +n: Nat) -> T.Mem():
  Nt.Wds.set(m, 28n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)})

def Mark.regs(+r: Gc.Regs, +n: Nat) -> Gc.Regs:
  Hp.Regs.keep(r, Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)})

# what the heap must be
def Is.heap(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots()) -> Data:
  Gc.And(Ke.Slots.in(y, a, c), Hp.Live(y, q, max, r, g, new, old))

def keep.hp(r: Gc.Regs, +w: Nt.Wd) -> {Gc.Regs.hp(Hp.Regs.keep(r, w)) == Gc.Regs.hp(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def keep.lim(r: Gc.Regs, +w: Nt.Wd) -> {Hp.Regs.lim(Hp.Regs.keep(r, w)) == Hp.Regs.lim(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

# the sum has 32 bits
def sum.fits(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat, +h: Small(n)) -> Fits(Nat.add(n, Gc.Regs.hp(r))):
  +hp = Gc.Regs.hp(r)
  +end = Gc.Regs.end(r)
  +ask = U32.to_nat(Gc.Ask.most())
  Ft.near(Nat.add(n, hp), end, Ke.cap.of(y, q, max, r, g, new, old, live), L.lin([n, hp, end, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{2n}}], (h, (Ke.hp.end(y, q, max, r, g, new, old, live), Unit{})), {==}))

def left.keep(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +d: Nt.Exp, +n: Nat, +w: Nt.Wd, +hd: R.Num(m, Hp.Regs.keep(r, w), g, ls, d, n), +f: Fits(Nat.add(n, Gc.Regs.hp(r)))) ->
  R.Num(m, Hp.Regs.keep(r, w), g, ls, Nt.Exp.if{Nt.Test.lt{}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim()), Rt.N(0n), Rt.Span(Rt.Reg(Nt.Reg.lim()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d))}, Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)):
  +e = {Nt.Exp.if{Nt.Test.lt{}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim()), Rt.N(0n), Rt.Span(Rt.Reg(Nt.Reg.lim()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d))} : Nt.Exp}
  +s = Hp.Regs.keep(r, w)
  %keep.hp(r, w) : R.Num(m, s, g, ls, e, Left(_, Hp.Regs.lim(r), n))
  %keep.lim(r, w) : R.Num(m, s, g, ls, e, Left(Gc.Regs.hp(s), _, n))
  left.exp(m, s, g, ls, d, n, hd, (%Equal.sym(Nat, Gc.Regs.hp(s), Gc.Regs.hp(r), keep.hp(r, w)) : Fits(Nat.add(n, _)); f))

# FACT: Mark.set. d gives n before and after Reg.next is set
def mark.does(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +d: Nt.Exp, +n: Nat, +hn: Small(n), +k: Nt.Ins, +u: Nat, +ls: T.Mem(), +fs: R.Funs(), +z: Nt.Res,
  +h1: R.Num(m, r, g, ls, d, n), +h2: R.Num(m, Mark.regs(r, n), g, ls, d, n), go: Do.Does(k, u, ls, R.St(Mark.mem(m, r, n), Mark.regs(r, n), g), fs, z)) -> Do.Does(Ma.Mark.set(d, k), u, ls, R.St(m, r, g), fs, z):
  +w = {Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
  +f = {sum.fits(y, q, max, r, g, new, old, live, n, hn) : Fits(Nat.add(n, Gc.Regs.hp(r)))}
  +v = {Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
  (w, (mark.exp(m, r, g, ls, d, n, h1, f), (%Equal.sym(Nt.State, Nt.State.set(R.St(m, r, g), Nt.Reg.next(), w), R.St(m, Hp.Regs.keep(r, w), g), Hp.set.next(m, r, g, w)) :
    Do.Does(Ma.Low.put(Ma.Carry.at(), Nt.Exp.if{Nt.Test.lt{}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim()), Rt.N(0n), Rt.Span(Rt.Reg(Nt.Reg.lim()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d))}, k), u, ls, _, fs, z);
    (28n, (v, (R.St(Mark.mem(m, r, n), Mark.regs(r, n), g), ({==}, (left.keep(m, r, g, ls, d, n, w, h2, f), (Ke.low.store(y, q, max, a, c, m, Hp.Regs.keep(r, w), g, new, old, in, Hp.next(y, q, max, r, g, new, old, live, w), 28n, v, ({==}, ({==}, {==}))), go)))))))))

# The numbers of main
# -------------------

def Aim.dist(+m: T.Mem(), +n: Nat, +k: Nat) -> T.Mem():
  Nt.Wds.set(Nt.Wds.set(m, 25n, Nt.Wd.num{n}), 38n, Nt.Wd.num{k})

# the memory after Dist.set with the distance n and the most words k
def Aim.mem(+m: T.Mem(), +r: Gc.Regs, +n: Nat, +k: Nat) -> T.Mem():
  Mark.mem(Aim.dist(m, n, k), r, n)

# the numbers of main are fine
def Loose(+m: T.Mem()) -> Data:
  Hp.Ex(Nat, d => Hp.Ex(Nat, c => Hp.Ex(Nat, k => Gc.And(Gc.And({Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, Small(d)), Gc.And(Gc.And({Nt.Mem.get(m, 28n) == Nt.Wd.num{c} : Nt.Wd}, Small(c)), Gc.And({Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}, Few(k)))))))

def dist.get(+m: T.Mem(), +n: Nat, +k: Nat) -> {Nt.Mem.get(Aim.dist(m, n, k), 25n) == Nt.Wd.num{n} : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, 25n, Nt.Wd.num{n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Aim.dist(m, n, k), 25n), Nt.Mem.get(m1, 25n), Nt.Wd.num{n}, Me.get.other(m1, 38n, 25n, Nt.Wd.num{k}, {==}), Me.get.same(m, 25n, Nt.Wd.num{n}))

def left.small(+r: Gc.Regs, +n: Nat, +hl: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +hn: Small(n)) -> Small(Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)):
  +hp = Gc.Regs.hp(r)
  +lim = Hp.Regs.lim(r)
  K.le.trans(Left(hp, lim, n), n, U32.to_nat(Gc.Ask.most()), left.le(Nat.is_lt(Nat.add(n, hp), lim), hp, lim, n, hl, {==}), hn)

def loose.mark(+m: T.Mem(), +r: Gc.Regs, +n: Nat, +k: Nat, +hl: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +hn: Small(n), +e25: {Nt.Mem.get(m, 25n) == Nt.Wd.num{n} : Nt.Wd}, +e38: {Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}, +hk: Few(k)) -> Loose(Mark.mem(m, r, n)):
  +v = {Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
  (n, (Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n), (k, ((Equal.trans(Nt.Wd, Nt.Mem.get(Mark.mem(m, r, n), 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{n}, Me.get.other(m, 28n, 25n, v, {==}), e25), hn),
    ((Me.get.same(m, 28n, v), left.small(r, n, hl, hn)), (Equal.trans(Nt.Wd, Nt.Mem.get(Mark.mem(m, r, n), 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, Me.get.other(m, 28n, 38n, v, {==}), e38), hk))))))

# FACT: they are fine after Dist.set too
def loose.aim(+m: T.Mem(), +r: Gc.Regs, +n: Nat, +k: Nat, +hl: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +hn: Small(n), +hk: Few(k)) -> Loose(Aim.mem(m, r, n, k)):
  loose.mark(Aim.dist(m, n, k), r, n, k, hl, hn, dist.get(m, n, k), Me.get.same(Nt.Wds.set(m, 25n, Nt.Wd.num{n}), 38n, Nt.Wd.num{k}), hk)

# FACT: Dist.set
def dist.does(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +d: Nt.Exp, +e: Nt.Exp, +n: Nat, +k: Nat, +hn: Small(n), +i: Nt.Ins, +u: Nat, +ls: T.Mem(), +fs: R.Funs(), +z: Nt.Res,
  +h1: R.Num(m, r, g, ls, d, n), +h2: R.Num(Nt.Wds.set(m, 25n, Nt.Wd.num{n}), r, g, ls, e, k), go: Do.Does(i, u, ls, R.St(Aim.mem(m, r, n, k), Mark.regs(r, n), g), fs, z)) -> Do.Does(Ma.Dist.set(d, e, i), u, ls, R.St(m, r, g), fs, z):
  +m1 = {Nt.Wds.set(m, 25n, Nt.Wd.num{n}) : T.Mem()}
  +m2 = {Aim.dist(m, n, k) : T.Mem()}
  +w = {Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
  (25n, (Nt.Wd.num{n}, (R.St(m1, r, g), ({==}, (h1, (Ke.low.store(y, q, max, a, c, m, r, g, new, old, in, live, 25n, Nt.Wd.num{n}, ({==}, ({==}, {==}))),
    (38n, (Nt.Wd.num{k}, (R.St(m2, r, g), ({==}, (h2, (Ke.low.store(y, q, max, a, c, m1, r, g, new, old, in, live, 38n, Nt.Wd.num{k}, ({==}, ({==}, {==}))),
      mark.does(y, q, max, a, c, m2, r, g, new, old, in, live, Ma.Low.get(Ma.Dist.at()), n, hn, i, u, ls, fs, z,
        Ke.low.load(y, q, max, a, c, m2, r, g, new, old, in, live, 25n, Nt.Wd.num{n}, ({==}, ({==}, {==})), dist.get(m, n, k), ls),
        Ke.low.load(y, q, max, a, c, m2, Hp.Regs.keep(r, w), g, new, old, in, Hp.next(y, q, max, r, g, new, old, live, w), 25n, Nt.Wd.num{n}, ({==}, ({==}, {==})), dist.get(m, n, k), ls), go)))))))))))))

# After an answer
# ---------------

# the numbers with which a main is built
def Pays.fine(+p: Py.Pays) -> Data:
  Gc.And(Small(Py.Pays.first(p)), Gc.And(Small(Py.Pays.work(p)), Gc.And(Small(Nat.add(Py.Pays.most(p), Py.Pays.most(p))), Few(Py.Pays.least(p)))))

def pays.work(-p: Py.Pays, h: Pays.fine(p)) -> Small(Py.Pays.work(p)):
  (_, (h, _)) = h
  h

def pays.most(-p: Py.Pays, h: Pays.fine(p)) -> Small(Nat.add(Py.Pays.most(p), Py.Pays.most(p))):
  (_, (_, (h, _))) = h
  h

def pays.least(-p: Py.Pays, h: Pays.fine(p)) -> Few(Py.Pays.least(p)):
  (_, (_, (_, h))) = h
  h

def Halves(n: Nat, x: Nat) -> Nat:
  match n:
    case 0n: x
    case 1n+p: Nt.Nat.half(Halves(p, x))

def halves.le(n: Nat, +x: Nat) -> Gc.Le(Halves(n, x), x):
  match n:
    case 0n: K.le.refl(x)
    case 1n+(+p): K.le.trans(Nt.Nat.half(Halves(p, x)), Halves(p, x), x, Mj.half.less(Halves(p, x)), halves.le(p, x))

def halves.exp(n: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +x: Nat, +h: R.Num(m, r, g, ls, e, x), +f: Fits(x)) -> R.Num(m, r, g, ls, Ma.Exp.halves(n, e), Halves(n, x)):
  match n:
    case 0n: h
    case 1n+(+p):
      +j = Halves(p, x)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ma.Exp.halves(p, e), ls), Some{Nt.Wd.num{j}}, halves.exp(p, m, r, g, ls, e, x, h, f)) : {Nt.Exp.op.run(Nt.Op.half{}, _, Some{Nt.Wd.none{}}) == Some{Nt.Wd.num{Nt.Nat.half(j)}} : Maybe<&2, Nt.Wd>}
      O.half(j, Nt.Wd.none{}, Sg.fits.less(Nt.Nat.half(j), x, halves.le(1n+p, x), f))

# the distance d after an offer that did not help, and the most words then
def Bad.dist(+p: Py.Pays, +d: Nat) -> Nat:
  Pick(Nat.is_lt(d, Py.Pays.most(p)), Nat.add(d, d), d)

def Least(+x: Nat, +n: Nat) -> Nat:
  Pick(Nat.is_lt(x, n), x, n)

def Bad.words(+p: Py.Pays, +d: Nat) -> Nat:
  Pick(Nat.is_lt(Halves(Py.Pays.small(p), Bad.dist(p, d)), Py.Pays.least(p)), Py.Pays.least(p), Least(Halves(Py.Pays.small(p), Bad.dist(p, d)), Ma.Offer.words()))

def bad.small(b: Bool, +d: Nat, +k: Nat, +hk: Small(Nat.add(k, k)), +hd: Small(d), +e: {Nat.is_lt(d, k) == b : Bool}) -> Small(Pick(b, Nat.add(d, d), d)):
  match b:
    case True{}:
      +lt = {K.lt.le(d, k, e) : Gc.Le(1n+d, k)}
      L.lin([d, k, U32.to_nat(Gc.Ask.most())], L.P{L.V{0n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}], (lt, (lt, (hk, Unit{}))), {==})
    case False{}: hd

def pick.fits(b: Bool, +x: Nat, +z: Nat, +hx: Fits(x), +hz: Fits(z)) -> Fits(Pick(b, x, z)):
  match b:
    case True{}: hx
    case False{}: hz

def pick.few(b: Bool, +x: Nat, +z: Nat, +e: {Nat.is_lt(x, z) == b : Bool}) -> Gc.Le(Pick(b, x, z), z):
  match b:
    case True{}: K.le.trans(x, 1n+x, z, L.le.up(1n, x), K.lt.le(x, z, e))
    case False{}: K.le.refl(z)

def pick.both(b: Bool, +x: Nat, +z: Nat, +hx: Few(x), +hz: Few(z)) -> Few(Pick(b, x, z)):
  match b:
    case True{}: hx
    case False{}: hz

def bad.fits(+p: Py.Pays, +d: Nat, +hp: Pays.fine(p), +hd: Small(d)) -> Few(Bad.words(p, d)):
  +h = Halves(Py.Pays.small(p), Bad.dist(p, d))
  pick.both(Nat.is_lt(h, Py.Pays.least(p)), Py.Pays.least(p), Least(h, Ma.Offer.words()), pays.least(p, hp), pick.few(Nat.is_lt(h, Ma.Offer.words()), h, Ma.Offer.words(), {==}))

def num.lt(b: Bool, +x: Nat, +y: Nat, +e: {Nat.is_lt(x, y) == b : Bool}) -> {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{x}, Nt.Wd.num{y}) == Some{b} : Maybe<&2, Bool>}:
  match b:
    case True{}: O.less.yes(x, y, K.lt.le(x, y, e))
    case False{}: O.less.no(x, y, K.lt.not(x, y, e))

def pick.num(b: Bool, -a: Maybe<&2, Nt.Wd>, -c: Maybe<&2, Nt.Wd>, +x: Nat, +z: Nat, ha: {b == True{} : Bool} -> {a == Some{Nt.Wd.num{x}} : Maybe<&2, Nt.Wd>}, hc: {c == Some{Nt.Wd.num{z}} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.if.run(Some{b}, a, c) == Some{Nt.Wd.num{Pick(b, x, z)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}: ha({==})
    case False{}: hc

# a choice by a comparison
def if.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +i: Nt.Exp, +j: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +x: Nat, +n: Nat, +v: Nat, +w: Nat, +hi: R.Num(m, r, g, ls, i, x), +hj: R.Num(m, r, g, ls, j, n), ha: {Nat.is_lt(x, n) == True{} : Bool} -> R.Num(m, r, g, ls, a, v), hc: R.Num(m, r, g, ls, c, w)) ->
  R.Num(m, r, g, ls, Nt.Exp.if{Nt.Test.lt{}, i, j, a, c}, Pick(Nat.is_lt(x, n), v, w)):
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(R.St(m, r, g), Nt.Test.lt{}, i, j, ls), Some{Nat.is_lt(x, n)}, R.test.of(m, r, g, ls, Nt.Test.lt{}, i, j, x, n, Nat.is_lt(x, n), hi, hj, num.lt(Nat.is_lt(x, n), x, n, {==}))) :
    {Nt.Exp.if.run(_, Nt.State.exp(R.St(m, r, g), a, ls), Nt.State.exp(R.St(m, r, g), c, ls)) == Some{Nt.Wd.num{Pick(Nat.is_lt(x, n), v, w)}} : Maybe<&2, Nt.Wd>}
  pick.num(Nat.is_lt(x, n), Nt.State.exp(R.St(m, r, g), a, ls), Nt.State.exp(R.St(m, r, g), c, ls), v, w, ha, hc)

def twice.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +d: Nat, +h: R.Num(m, r, g, ls, e, d), +f: Fits(Nat.add(d, d))) -> R.Num(m, r, g, ls, Nt.Exp.op{Nt.Op.add{}, e, e}, Nat.add(d, d)):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{d}}, h) : {Nt.Exp.op.run(Nt.Op.add{}, _, _) == Some{Nt.Wd.num{Nat.add(d, d)}} : Maybe<&2, Nt.Wd>}
  O.add(d, d, f)

def twice.fits(+d: Nat, +k: Nat, +hk: Small(Nat.add(k, k)), e: {Nat.is_lt(d, k) == True{} : Bool}) -> Fits(Nat.add(d, d)):
  +lt = {K.lt.le(d, k, e) : Gc.Le(1n+d, k)}
  small.fits(Nat.add(d, d), L.lin([d, k, U32.to_nat(Gc.Ask.most())], L.P{L.V{0n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}], (lt, (lt, (hk, Unit{}))), {==}))

# FACT: Dist.good
def good.does(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +p: Py.Pays, +hp: Pays.fine(p), +i: Nt.Ins, +u: Nat, +ls: T.Mem(), +fs: R.Funs(), +z: Nt.Res,
  go: Do.Does(i, u, ls, R.St(Aim.mem(m, r, Py.Pays.work(p), Ma.Offer.words()), Mark.regs(r, Py.Pays.work(p)), g), fs, z)) -> Do.Does(Ma.Dist.good(p, i), u, ls, R.St(m, r, g), fs, z):
  dist.does(y, q, max, a, c, m, r, g, new, old, in, live, Rt.N(Py.Pays.work(p)), Rt.N(Ma.Offer.words()), Py.Pays.work(p), Ma.Offer.words(), pays.work(p, hp), i, u, ls, fs, z, {==}, {==}, go)

# FACT: Dist.bad. d: the distance before
def bad.does(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +p: Py.Pays, +hp: Pays.fine(p), +d: Nat, +hd: Small(d), +e: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +i: Nt.Ins, +u: Nat, +ls: T.Mem(), +fs: R.Funs(), +z: Nt.Res,
  go: Do.Does(i, u, ls, R.St(Aim.mem(m, r, Bad.dist(p, d), Bad.words(p, d)), Mark.regs(r, Bad.dist(p, d)), g), fs, z)) -> Do.Does(Ma.Dist.bad(p, i), u, ls, R.St(m, r, g), fs, z):
  +x = Ma.Low.get(Ma.Dist.at())
  +n = Bad.dist(p, d)
  +m1 = {Nt.Wds.set(m, 25n, Nt.Wd.num{n}) : T.Mem()}
  +hn = {bad.small(Nat.is_lt(d, Py.Pays.most(p)), d, Py.Pays.most(p), pays.most(p, hp), hd, {==}) : Small(n)}
  +hx = {Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 25n, Nt.Wd.num{d}, ({==}, ({==}, {==})), e, ls) : R.Num(m, r, g, ls, x, d)}
  +hh = {halves.exp(Py.Pays.small(p), m1, r, g, ls, x, n, Ke.low.load(y, q, max, a, c, m1, r, g, new, old, in, live, 25n, Nt.Wd.num{n}, ({==}, ({==}, {==})), Me.get.same(m, 25n, Nt.Wd.num{n}), ls), small.fits(n, hn)) : R.Num(m1, r, g, ls, Ma.Exp.halves(Py.Pays.small(p), x), Halves(Py.Pays.small(p), n))}
  +j = Halves(Py.Pays.small(p), n)
  dist.does(y, q, max, a, c, m, r, g, new, old, in, live, Nt.Exp.if{Nt.Test.lt{}, x, Rt.N(Py.Pays.most(p)), Nt.Exp.op{Nt.Op.add{}, x, x}, x},
    Nt.Exp.if{Nt.Test.lt{}, Ma.Exp.halves(Py.Pays.small(p), x), Rt.N(Py.Pays.least(p)), Rt.N(Py.Pays.least(p)), Ma.Exp.least(Ma.Exp.halves(Py.Pays.small(p), x), Ma.Offer.words())}, n, Bad.words(p, d), hn, i, u, ls, fs, z,
    if.exp(m, r, g, ls, x, Rt.N(Py.Pays.most(p)), Nt.Exp.op{Nt.Op.add{}, x, x}, x, d, Py.Pays.most(p), Nat.add(d, d), d, hx, {==}, t => twice.exp(m, r, g, ls, x, d, hx, twice.fits(d, Py.Pays.most(p), pays.most(p, hp), t)), hx),
    if.exp(m1, r, g, ls, Ma.Exp.halves(Py.Pays.small(p), x), Rt.N(Py.Pays.least(p)), Rt.N(Py.Pays.least(p)), Ma.Exp.least(Ma.Exp.halves(Py.Pays.small(p), x), Ma.Offer.words()), j, Py.Pays.least(p), Py.Pays.least(p), Least(j, Ma.Offer.words()), hh, {==}, t => {==},
      if.exp(m1, r, g, ls, Ma.Exp.halves(Py.Pays.small(p), x), Rt.N(Ma.Offer.words()), Ma.Exp.halves(Py.Pays.small(p), x), Rt.N(Ma.Offer.words()), j, Ma.Offer.words(), j, Ma.Offer.words(), hh, {==}, t => hh, {==})), go)

# What stays
# ----------

def Not(+b: Nat, +i: Nat) -> Data:
  {Nat.is_eq(i, b) == False{} : Bool}

def mark.same(+m: T.Mem(), +r: Gc.Regs, +n: Nat, +b: Nat, +e: Not(b, 28n)) -> {Nt.Mem.get(Mark.mem(m, r, n), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Me.get.other(m, 28n, b, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}, e)

def aim.same(+m: T.Mem(), +r: Gc.Regs, +n: Nat, +k: Nat, +b: Nat, +e1: Not(b, 25n), +e2: Not(b, 38n), +e3: Not(b, 28n)) -> {Nt.Mem.get(Aim.mem(m, r, n, k), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, 25n, Nt.Wd.num{n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Aim.mem(m, r, n, k), b), Nt.Mem.get(Aim.dist(m, n, k), b), Nt.Mem.get(m, b), mark.same(Aim.dist(m, n, k), r, n, b, e3),
    Equal.trans(Nt.Wd, Nt.Mem.get(Aim.dist(m, n, k), b), Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Me.get.other(m1, 38n, b, Nt.Wd.num{k}, e2), Me.get.other(m, 25n, b, Nt.Wd.num{n}, e1)))

def mark.stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +n: Nat) ->
  Ke.Stand(y, q, max, a, c, ss, xs, Mark.mem(m, r, n), Mark.regs(r, n), g, new, old):
  +w = {Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
  Ke.low.stand(y, q, max, a, c, ss, xs, m, Hp.Regs.keep(r, w), g, new, old, in, Ke.next.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, h, w), 28n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}, ({==}, ({==}, {==})))

def mark.keeps(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat) -> Ah.Keeps(m, new, old, Mark.mem(m, r, n), new, old):
  Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, live, 28n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}, ({==}, ({==}, {==})))

# FACT: Dist.set keeps the heap and the slots
def aim.stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +n: Nat, +k: Nat) ->
  Ke.Stand(y, q, max, a, c, ss, xs, Aim.mem(m, r, n, k), Mark.regs(r, n), g, new, old):
  mark.stand(y, q, max, a, c, ss, xs, Aim.dist(m, n, k), r, g, new, old, in, Ke.low.stand(y, q, max, a, c, ss, xs, Nt.Wds.set(m, 25n, Nt.Wd.num{n}), r, g, new, old, in,
    Ke.low.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, 25n, Nt.Wd.num{n}, ({==}, ({==}, {==}))), 38n, Nt.Wd.num{k}, ({==}, ({==}, {==}))), n)

def aim.keeps(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat, +k: Nat) -> Ah.Keeps(m, new, old, Aim.mem(m, r, n, k), new, old):
  +m1 = {Nt.Wds.set(m, 25n, Nt.Wd.num{n}) : T.Mem()}
  +m2 = {Aim.dist(m, n, k) : T.Mem()}
  Ah.keeps.trans(m, new, old, m1, new, old, Aim.mem(m, r, n, k), new, old, Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, live, 25n, Nt.Wd.num{n}, ({==}, ({==}, {==}))),
    Ah.keeps.trans(m1, new, old, m2, new, old, Aim.mem(m, r, n, k), new, old, Ke.low.keeps(y, q, max, a, c, m1, r, g, new, old, in, live, 38n, Nt.Wd.num{k}, ({==}, ({==}, {==}))), mark.keeps(y, q, max, a, c, m2, r, g, new, old, in, live, n)))

# FACT: the mark is not past the limit
def mark.marked(r: Gc.Regs, +n: Nat) -> Mk.Marked(Mark.regs(r, n)):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}: (Far(hp, lim, n), ({==}, far.le(Nat.is_lt(Nat.add(n, hp), lim), Nat.add(n, hp), lim, {==})))

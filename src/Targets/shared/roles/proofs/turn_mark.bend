# The mark that a turn starts with
# ================================
#
# Mark.set of ../main.bend with a number of words. The first part has the same lemmas as main_mark.bend of the track of the steps.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tp
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/done_ends.bend as De
import ../../../Pair/role.bend as Ro
import ../main.bend as Ma
import ../slots.bend as Sl2
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./state.bend as Sa
import ./mark.bend as Mk
import ./main_end_spec.bend as Es
import ./end_loop.bend as El
import ./end_keeps.bend as Ek
import ./low_here.bend as Lh

# The code
# --------

def Fits(+n: Nat) -> Data:
  {Nt.Nat.fits(n) == True{} : Bool}

def Pick(b: Bool, a: Nat, c: Nat) -> Nat:
  match b:
    case True{}: a
    case False{}: c

def Far(+hp: Nat, +lim: Nat, +n: Nat) -> Nat:
  Pick(Nat.is_lt(Nat.add(n, hp), lim), Nat.add(n, hp), lim)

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

def Mark.mem(+m: T.Mem(), +r: Gc.Regs, +n: Nat) -> T.Mem():
  Nt.Wds.set(m, 28n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)})

def Mark.regs(+r: Gc.Regs, +n: Nat) -> Gc.Regs:
  Hp.Regs.keep(r, Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)})

def keep.hp(r: Gc.Regs, +w: Nt.Wd) -> {Gc.Regs.hp(Hp.Regs.keep(r, w)) == Gc.Regs.hp(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def keep.lim(r: Gc.Regs, +w: Nt.Wd) -> {Hp.Regs.lim(Hp.Regs.keep(r, w)) == Hp.Regs.lim(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def left.keep(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +d: Nt.Exp, +n: Nat, +w: Nt.Wd, +hd: R.Num(m, Hp.Regs.keep(r, w), g, ls, d, n), +f: Fits(Nat.add(n, Gc.Regs.hp(r)))) ->
  R.Num(m, Hp.Regs.keep(r, w), g, ls, Nt.Exp.if{Nt.Test.lt{}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim()), Rt.N(0n), Rt.Span(Rt.Reg(Nt.Reg.lim()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d))}, Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)):
  +e = {Nt.Exp.if{Nt.Test.lt{}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), d), Rt.Reg(Nt.Reg.lim()), Rt.N(0n), Rt.Span(Rt.Reg(Nt.Reg.lim()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), d))} : Nt.Exp}
  +s = Hp.Regs.keep(r, w)
  %keep.hp(r, w) : R.Num(m, s, g, ls, e, Left(_, Hp.Regs.lim(r), n))
  %keep.lim(r, w) : R.Num(m, s, g, ls, e, Left(Gc.Regs.hp(s), _, n))
  left.exp(m, s, g, ls, d, n, hd, (%Equal.sym(Nat, Gc.Regs.hp(s), Gc.Regs.hp(r), keep.hp(r, w)) : Fits(Nat.add(n, _)); f))

def mark.marked(r: Gc.Regs, +n: Nat) -> Mk.Marked(Mark.regs(r, n)):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}: (Far(hp, lim, n), ({==}, far.le(Nat.is_lt(Nat.add(n, hp), lim), Nat.add(n, hp), lim, {==})))

# The heap then
# -------------

def Mark.here(h: Ss.Here, +n: Nat) -> Ss.Here:
  match h:
    case Ss.Here{+m, +r, g, new, old}:
      Ss.Here{Mark.mem(m, r, n), Mark.regs(r, n), g, new, old}

def hp.lim(r: Gc.Regs, room: Gc.Regs.room(r, 0n)) -> Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      room

def keep.end(r: Gc.Regs, +w: Nt.Wd) -> {Gc.Regs.end(Hp.Regs.keep(r, w)) == Gc.Regs.end(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def keep.room(r: Gc.Regs, +w: Nt.Wd, room: Gc.Regs.room(r, 0n)) -> Gc.Regs.room(Hp.Regs.keep(r, w), 0n):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      room

# the first cell is before the end
def hp.end(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 0n)) -> Gc.Le(Gc.Regs.hp(r), Gc.Regs.end(r)):
  +hp = Gc.Regs.hp(r)
  +most = Hp.Regs.most(y, r)
  K.le.trans(hp, most, Gc.Regs.end(r), K.le.trans(hp, Nat.add(Fl.Split.room(), hp), most, L.le.up(Fl.Split.room(), hp), De.spare.here(y, fine, r, room)),
    L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(most, Gc.Regs.end(r)), Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))))

def sum.fits(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 0n), +n: Nat, +h: Sa.Small(n)) -> Fits(Nat.add(n, Gc.Regs.hp(r))):
  +hp = Gc.Regs.hp(r)
  +end = Gc.Regs.end(r)
  +cap = Nat.mul(Hp.Eng.max(g), Nt.Page.words())
  Fr.near.live(y, q, max, r, g, new, old, live, Nat.add(n, hp), L.lin([n, hp, end, cap, U32.to_nat(Gc.Ask.most())], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}],
    (h, (hp.end(y, fine, q, max, r, g, new, old, live, room), (Fr.end.cap(y, q, max, r, g, new, old, live), Unit{}))), {==}))

# FACT: the run of Mark.set
def mark.run(+p: Nat, +gs: List<&2, Nt.Fun>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 0n), +far: Gc.Le(39n, Rt.Layout.start(y)), +n: Nat, +hn: Sa.Small(n), +c: Nt.Ins, +ls: T.Mem()) ->
  {Nt.Ins.run(p, Ma.Mark.set(Rt.N(n), c), ls, Hp.State.of(m, r, g), gs) == Nt.Ins.run(p, c, ls, Hp.State.of(Mark.mem(m, r, n), Mark.regs(r, n), g), gs) : Nt.Res}:
  +d = Rt.N(n)
  +w = {Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
  +v = {Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
  +f = {sum.fits(y, fine, q, max, r, g, new, old, live, room, n, hn) : Fits(Nat.add(n, Gc.Regs.hp(r)))}
  +fr = Rt.Plus(Rt.Reg(Nt.Reg.hp()), d)
  +lm = Rt.Reg(Nt.Reg.lim())
  +e2 = {Nt.Exp.if{Nt.Test.lt{}, fr, lm, Rt.N(0n), Rt.Span(lm, fr)} : Nt.Exp}
  +c2 = Ma.Low.put(Ma.Carry.at(), e2, c)
  +r2 = Mark.regs(r, n)
  +end = Gc.Regs.end(r2)
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +he = {K.le.trans(29n, 39n, Gc.Regs.end(r), {==}, K.le.trans(39n, Rt.Layout.start(y), Gc.Regs.end(r), far, K.le.trans(Rt.Layout.start(y), Gc.Regs.hp(r), Gc.Regs.end(r), Lh.hp.start(y, r, new, old, fit), hp.end(y, fine, q, max, r, g, new, old, live, room)))) : Gc.Le(29n, Gc.Regs.end(r))}
  Equal.trans(Nt.Res, Nt.Ins.run(p, Ma.Mark.set(d, c), ls, Hp.State.of(m, r, g), gs), Nt.Ins.run(p, c2, ls, Hp.State.of(m, r2, g), gs), Nt.Ins.run(p, c, ls, Hp.State.of(Mark.mem(m, r, n), r2, g), gs),
    (%Hp.set.next(m, r, g, w) : {Nt.Ins.run(p, Ma.Mark.set(d, c), ls, Hp.State.of(m, r, g), gs) == Nt.Ins.run(p, c2, ls, _, gs) : Nt.Res}; Rk.run.set(p, Nt.Reg.next(), Nt.Exp.if{Nt.Test.lt{}, fr, lm, fr, lm}, c2, ls, Hp.State.of(m, r, g), gs, w, mark.exp(m, r, g, ls, d, n, {==}, f))),
    Rk.run.store(p, Rt.A(28n), 0n, e2, c, ls, Hp.State.of(m, r2, g), gs, 28n, v, Hp.State.of(Mark.mem(m, r, n), r2, g), {==}, left.keep(m, r, g, ls, d, n, w, {==}, f),
      Hp.store(y, q, max, m, r2, g, new, old, Hp.next(y, q, max, r, g, new, old, live, w), 28n, v, Me.lt.of(28n, end, (%Equal.sym(Nat, end, Gc.Regs.end(r), keep.end(r, w)) : Gc.Le(29n, _); he)), {==})))

# What stays
# ----------

def mark.still(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +far: Gc.Le(39n, Rt.Layout.start(y)), +n: Nat) -> Ah.Keeps(m, new, old, Mark.mem(m, r, n), new, old):
  Ts.quiet(m, new, old, 39n, 28n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}, {==}, {==}, Ts.low.live(y, q, max, r, g, new, old, 39n, far, K.le.trans(39n, Rt.Layout.start(y), Rt.Layout.old(y), far, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))), live))

def here.still(x: Ss.Fix, h: Ss.Here, tight: Ss.Here.tight(x, h), +far: Gc.Le(39n, Rt.Layout.start(De.Layout.of(x))), +n: Nat) -> El.Still(h, Mark.here(h, n)):
  match x h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, _}:
      (mark.still(y, q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), far, n), El.old.keep(r, Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}))

def here.tight(x: Ss.Fix, h: Ss.Here, tight: Ss.Here.tight(x, h), +n: Nat) -> Ss.Here.tight(x, Mark.here(h, n)):
  match x h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, room}:
      +w = {Nt.Wd.adr{Far(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
      +v = {Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)} : Nt.Wd}
      (Sh.live.in(y, q, max, st, ps, Mark.mem(m, r, n), Mark.regs(r, n), g, new, old, Hp.next(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), w), Ah.flats.put([v], m, 28n, max, {==}, Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live))), keep.room(r, w, room))

def here.all(h: Ss.Here, k: Ss.Here, +zs: Gc.Tree, +ws: T.Mem(), still: El.Still(h, k), all: Ss.Here.all(h, zs, ws)) -> Ss.Here.all(k, zs, ws):
  match h k still:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+m2, _, _, +new2, +old2} Tuple{still, _}:
      Ah.keep.all(zs, m, new, old, m2, new2, old2, still, ws, all)

def here.holds(h: Ss.Here, k: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, still: El.Still(h, k), one: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(k, z, w):
  match h k still:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+m2, _, _, +new2, +old2} Tuple{still, _}:
      Ah.keep(z, m, new, old, m2, new2, old2, still, w, one)

def here.marked(h: Ss.Here, +n: Nat) -> Mk.Here.marked(Mark.here(h, n)):
  match h:
    case Ss.Here{_, +r, _, _, _}:
      mark.marked(r, n)

# a low word that Mark.set does not write
def low.other(h: Ss.Here, +n: Nat, +b: Nat, +d: Nat, +ne: {Nat.is_eq(28n, b) == False{} : Bool}, e: Sa.Low.at(h, b, d)) -> Sa.Low.at(Mark.here(h, n), b, d):
  match h:
    case Ss.Here{+m, +r, _, _, _}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Mark.mem(m, r, n), b), Nt.Mem.get(m, b), Nt.Wd.num{d}, Me.get.other(m, 28n, b, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}, ne), e)

def Here.left(h: Ss.Here, +n: Nat) -> Nat:
  match h:
    case Ss.Here{_, +r, _, _, _}:
      Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)

def left.at(h: Ss.Here, +n: Nat) -> Sa.Low.at(Mark.here(h, n), 28n, Here.left(h, n)):
  match h:
    case Ss.Here{+m, +r, _, _, _}:
      Me.get.same(m, 28n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)})

def left.small(h: Ss.Here, room: Ss.Here.room(h, 0n), +n: Nat, +hn: Sa.Small(n)) -> Sa.Small(Here.left(h, n)):
  match h room:
    case Ss.Here{_, +r, _, _, _} +room:
      +hp = Gc.Regs.hp(r)
      +lim = Hp.Regs.lim(r)
      K.le.trans(Left(hp, lim, n), n, U32.to_nat(1073741824), left.le(Nat.is_lt(Nat.add(n, hp), lim), hp, lim, n, hp.lim(r, room), {==}), hn)

def table.mark(s: Sl2.Slots, +ss: Th.Seens(), h: Ss.Here, +y: Rt.Layout, below: Es.Slots.below(s, y), +n: Nat, still: El.Still(h, Mark.here(h, n)), t: Sa.Table.at(s, ss, h)) -> Sa.Table.at(s, ss, Mark.here(h, n)):
  match s h below still t:
    case Sl2.Slots{+a, +c} Ss.Here{+m, +r, _, +new, +old} Tuple{+la, _} Tuple{still, _} Tuple{+xs, t}:
      +ha = {K.le.trans(29n, 32n, a, {==}, la) : Gc.Le(29n, a)}
      (xs, Ts.table.set(ss, xs, m, new, old, a, c, 28n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}, ({==}, (Inl{ha}, Inl{K.le.trans(29n, a, Nat.add(a, c), ha, K.le.add(a, c))})), still, t))

def has.mark(t: Ro.Talk, +m: T.Mem(), +r: Gc.Regs, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +n: Nat, g: Th.Main.has(t, ms, ss, m)) -> Th.Main.has(t, ms, ss, Mark.mem(m, r, n)):
  match t g:
    case Ro.Talk{+got, +s1, +l1, +w1, +open, +work, +r1, +a1} Tuple{a, Tuple{b, Tuple{c, d}}}:
      +i = {1n+List.length(&2, Th.Mine, ms) : Nat}
      (a, (b, (Equal.trans(Nt.Wd, Nt.Mem.get(Mark.mem(m, r, n), 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{i}, Me.get.other(m, 28n, 26n, Nt.Wd.num{Left(Gc.Regs.hp(r), Hp.Regs.lim(r), n)}, {==}), c), d)))

def spans.mark(h: Ss.Here, +n: Nat, s: Sa.Spans.at(h)) -> Sa.Spans.at(Mark.here(h, n)):
  match h:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _}:
      s

# FACT: the state of a main while its program runs, from that before the turn
def keeps.mark(r: Sa.Role, +y: Rt.Layout, +t: Ro.Talk, h: Ss.Here, +room: Ss.Here.room(h, 0n), +below: Es.Slots.below(Ek.Role.slots(r), y), +n: Nat, +hn: Sa.Small(n), +still: El.Still(h, Mark.here(h, n)), bottom: Sa.Bottom.at(h), spans: Sa.Spans.at(h), g: Es.Main.steers(r, t, h)) -> Sa.Main.keeps(r, Nil{}, t, Mark.here(h, n)):
  match r h g:
    case Sa.Role{_, _, _, +s, _, _} Ss.Here{+m, +r1, +e, +new, +old} Tuple{Tuple{+d, Tuple{+o, Tuple{Tuple{e1, e2}, Tuple{sd, fo}}}}, Tuple{+ss, Tuple{table, has}}}:
      +h1 = {Ss.Here{m, r1, e, new, old} : Ss.Here}
      ((d, (Here.left(h1, n), (o, ((low.other(h1, n, 25n, d, {==}, e1), (left.at(h1, n), low.other(h1, n, 38n, o, {==}, e2))), (sd, (left.small(h1, room, n, hn), fo)))))),
        (ss, (table.mark(s, ss, h1, y, below, n, still, table), (has.mark(t, m, r1, Nil{}, ss, n, has), (here.holds(h1, Mark.here(h1, n), Re.Frames.tree(Nil{}), Tp.Turn.frame(), still, bottom), spans.mark(h1, n, spans))))))

# roles: a main settles its last offer
# ====================================
#
# Fun.settle of ../main.bend: the last offer that waits has its answer, so there is one offer less. With a value the cut of the
# frame goes on, and the slot keeps the value until the hook takes it. Without one the frame goes on, and the slot is free.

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
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../pays.bend as Py
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg

# The slot of the last offer
# --------------------------

# its number, when n offers wait
def Last(+n: Nat) -> Nat:
  Nat.mul(2n, n)

def last.fits(+n: Nat, +few: Gc.Le(n, Ma.Open.most())) -> Mm.Fits(Last(n)):
  Ft.fits.le(Last(n), 128, L.lin([n], L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.C{128n}, [L.F{L.V{0n}, L.C{64n}}, L.F{L.V{0n}, L.C{64n}}], (few, (few, Unit{})), {==}))

def twice.run(+n: Nat, +few: Gc.Le(n, Ma.Open.most())) -> {Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{2n}) == Some{Nt.Wd.num{Last(n)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits(Last(n)), True{}, last.fits(n, few)) : {Nt.Op.fit(_, Nt.Wd.num{Last(n)}) == Some{Nt.Wd.num{Last(n)}} : Maybe<&2, Nt.Wd>}
  {==}

def few.fits(+n: Nat, +few: Gc.Le(n, Ma.Open.most())) -> Mm.Fits(1n+n):
  Ft.fits.le(1n+n, 65, few)

def less.exp(+h: Ss.Here, +ls: T.Mem(), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e: {Nt.State.exp(Ss.Here.state(h), Ma.Low.get(Ma.Ticket.at()), ls) == Some{Nt.Wd.num{1n+n}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Rt.Sub(Ma.Low.get(Ma.Ticket.at()), Rt.N(1n)), ls) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  Mc.op.two(h, Nt.Op.sub{}, Ma.Low.get(Ma.Ticket.at()), Rt.N(1n), ls, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}, Some{Nt.Wd.num{n}}, e, Se.exp.imm(h, Nt.Wd.num{1n}, ls), Mc.one.less(n, few.fits(n, few)))

# Exp.last and Exp.next_slot
def last.exp(+h: Ss.Here, +ls: T.Mem(), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e: {Nt.State.exp(Ss.Here.state(h), Ma.Low.get(Ma.Ticket.at()), ls) == Some{Nt.Wd.num{1n+n}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Ma.Exp.last(), ls) == Some{Nt.Wd.num{Last(n)}} : Maybe<&2, Nt.Wd>}:
  Mc.op.two(h, Nt.Op.mul{}, Rt.Sub(Ma.Low.get(Ma.Ticket.at()), Rt.N(1n)), Rt.N(2n), ls, Nt.Wd.num{n}, Nt.Wd.num{2n}, Some{Nt.Wd.num{Last(n)}}, less.exp(h, ls, n, few, e), Se.exp.imm(h, Nt.Wd.num{2n}, ls), twice.run(n, few))

def next.exp(+h: Ss.Here, +ls: T.Mem(), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e: {Nt.State.exp(Ss.Here.state(h), Ma.Low.get(Ma.Ticket.at()), ls) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Ma.Exp.next_slot(), ls) == Some{Nt.Wd.num{Last(n)}} : Maybe<&2, Nt.Wd>}:
  Mc.op.two(h, Nt.Op.mul{}, Ma.Low.get(Ma.Ticket.at()), Rt.N(2n), ls, Nt.Wd.num{n}, Nt.Wd.num{2n}, Some{Nt.Wd.num{Last(n)}}, e, Se.exp.imm(h, Nt.Wd.num{2n}, ls), twice.run(n, few))

# what a slot has: its state t and a word that holds v
def Full(+x: T.Slot(), +t: Nat, +v: Fl.Val, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots()) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({x == Some{T.Full{t, w}} : T.Slot()}, Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Ah.Holds(Re.Tree.of(v), m, new, old, w))))

def full.of(x: T.Slot(), +t: Nat, +v: Fl.Val, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), h: Th.Seen.held(Some{Th.Seen{t, v}}, x, m, new, old)) -> Full(x, t, v, m, new, old):
  match x h:
    case None{} h: Empty.absurd(Full(None{}, t, v, m, new, old), h)
    case Some{T.Full{+u, +w}} Tuple{e, Tuple{g, k}}: (w, ((%Equal.sym(Nat, u, t, e) : {Some{T.Full{_, w}} == Some{T.Full{t, w}} : T.Slot()}; {==}), (g, k)))

# FACT: the slot i of the table
def slot.full(+ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), +a: Nat, +c: Nat, +tb: Th.Table(ss, xs, m, new, old, a, c), +i: Nat, +t: Nat, +v: Fl.Val, +e: {Th.Seens.at(ss, i) == Some{Th.Seen{t, v}} : Maybe<&2, Th.Seen>}) -> Full(T.At(xs, i), t, v, m, new, old):
  full.of(T.At(xs, i), t, v, m, new, old, (%e : Th.Seen.held(_, T.At(xs, i), m, new, old); Ts.held.at(ss, xs, i, m, new, old, Ke.tb.held(ss, xs, m, new, old, a, c, tb))))

# The frame of the join
# ---------------------

# the tree of the frame of a join whose cut is g, over the frames of the tree k
def Join.tree(+b: Nat, +g: Nt.Fn, +k: Gc.Tree) -> Gc.Tree:
  St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(k, Re.Tree.of(St.Fun.val(g))))

# the frame below
def join.frame(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +b: Nat, +g: Nt.Fn, +fs: List<&2, Fl.Frame>, +j: Nt.Wd, +hj: Ss.Here.holds(h, Join.tree(b, g, Re.Frames.tree(fs)), j), +ls: T.Mem(), +e: {Nt.State.exp(Ss.Here.state(h), Rt.L(1n), ls) == Some{j} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(1n), 1n}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Frames.tree(fs), v))):
  Sh.load(x, fine, h, live, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}}, Re.Pair.trees(Re.Frames.tree(fs), Re.Tree.of(St.Fun.val(g)))}, j, hj, 1n, Re.Frames.tree(fs), {==}, Sp.frames.value(fs), Rt.L(1n), ls, e)

# and the word of the cut
def join.cut(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +b: Nat, +g: Nt.Fn, +fs: List<&2, Fl.Frame>, +j: Nt.Wd, +hj: Ss.Here.holds(h, Join.tree(b, g, Re.Frames.tree(fs)), j), +ls: T.Mem(), +e: {Nt.State.exp(Ss.Here.state(h), Rt.L(1n), ls) == Some{j} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(1n), 2n}, ls) == Some{Nt.Wd.fun{g}} : Maybe<&2, Nt.Wd>}:
  Mc.head.of(h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(1n), 2n}, ls), Nt.Wd.fun{g}, Sh.load(x, fine, h, live, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}}, Re.Pair.trees(Re.Frames.tree(fs), Re.Tree.of(St.Fun.val(g)))}, j, hj, 2n, Re.Tree.of(St.Fun.val(g)), {==}, {==}, Rt.L(1n), ls, e))

# Fun.settle
# ----------

# the memory with the ticket n
def Less.mem(+m: T.Mem(), +n: Nat) -> T.Mem():
  Nt.Wds.set(m, 26n, Nt.Wd.num{n})

def less.stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +n: Nat) -> Ke.Stand(y, q, max, a, c, ss, xs, Less.mem(m, n), r, g, new, old):
  Ke.low.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, 26n, Nt.Wd.num{n}, Mg.low.ticket())

def less.keeps(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat) -> Ah.Keeps(m, new, old, Less.mem(m, n), new, old):
  Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{n}, Mg.low.ticket())

# the locals after the first words
def Locs(+v: Nt.Wd, +j: Nt.Wd, +i: Nat, +t: Nat) -> T.Mem():
  [v, j, Nt.Wd.num{i}, Nt.Wd.num{1n+t}]

# the code after them
def Settle.rest(+b: Nat, +pays: Py.Pays) -> Nt.Ins:
  +f = {Nt.Exp.load{Rt.L(1n), 1n} : Nt.Exp}
  Rt.Eq(Rt.L(3n), Rt.N(3n), Ma.Dist.good(pays, Nt.Ins.goto{Nt.Exp.load{Rt.L(1n), 2n}, [Rt.L(0n), f]}),
    Rt.Eq(Rt.L(3n), Rt.N(2n), Sl2.Slot.free(Ma.Code.slots(b), Rt.L(2n), Ma.Dist.bad(pays, Nt.Ins.goto{Nt.Exp.load{f, 0n}, [Rt.L(0n), f]})), Ma.Ret.none()))

# FACT: the first words, for a last offer with the state t
def settle.enter(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +pays: Py.Pays, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.settle(b, pays, Sl2.Slots{a, c})),
  +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +t: Nat, +w: Nt.Wd, +at: {T.At(xs, Last(n)) == Some{T.Full{t, w}} : T.Slot()}, +v: Nt.Wd, +j: Nt.Wd, +u: Nat, +z: Nt.Res,
  go: Do.Does(Settle.rest(b, pays), u, Locs(v, j, Last(n), t), R.St(Less.mem(m, n), r, g), gs, z)) -> {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [v, j], R.St(m, r, g), gs) == z : Nt.Res}:
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +tb = {Ke.tb.raw(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h)) : T.Table(xs, m, a, c)}
  +i = {Last(n) : Nat}
  +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
  +ls3 = {[v, j, Nt.Wd.num{i}] : T.Mem()}
  +ls4 = {Locs(v, j, i, t) : T.Mem()}
  Do.fun.run(Ma.Fun.settle(b, pays, Sl2.Slots{a, c}), u, [v, j], R.St(m, r, g), gs, z, found, {==}, (Nt.Wd.num{i}, (last.exp(hh, [v, j], n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{1n+n}, Mg.low.ticket(), e26, [v, j])),
    (Nt.Wd.num{1n+t}, ((%at : R.Num(m, r, g, ls3, Sl2.Slot.state(Sl2.Slots{a, c}, Rt.L(2n)), T.Slot.state(_)); R.state.exp(xs, m, r, g, a, c, Gc.Regs.end(r), Ke.place(y, q, max, a, c, r, g, new, old, in, live), ls3, Rt.L(2n), i, tb, {==})),
      (26n, (Nt.Wd.num{n}, (R.St(Less.mem(m, n), r, g), ({==}, (less.exp(hh, ls4, n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{1n+n}, Mg.low.ticket(), e26, ls4)),
        (Ke.low.store(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{n}, Mg.low.ticket()), go)))))))))))

# the heap after Dist.set
def Aim.here(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +n: Nat, +k: Nat) -> Ss.Here:
  Ss.Here{Mm.Aim.mem(m, r, n, k), Mm.Mark.regs(r, n), g, new, old}

def aim.stays(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +hl: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +n: Nat, +hn: Mm.Small(n), +k: Nat, +hk: Mm.Fits(k)) -> Mg.Stays(y, q, max, a, c, ss, xs, m, Aim.here(m, r, g, new, old, n, k)):
  (Mm.aim.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, n, k), (Mm.loose.aim(m, r, n, k, hl, hn, hk), (Mm.aim.same(m, r, n, k, 26n, {==}, {==}, {==}), (Mm.mark.marked(r, n), Mg.mark.hp(r, n, hl)))))

# the run z is at the function that the word o names, with the word v and a word of the tree kt
def Settled(+u: Nat, +o: Nt.Wd, +v: Nt.Wd, +vt: Gc.Tree, +kt: Gc.Tree, +hh: Ss.Here, +gs: R.Funs(), +z: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, kw => Gc.And({z == Gc.Wd.run(u, o, [v, kw], Ss.Here.state(hh), gs) : Nt.Res}, Ss.Here.all(hh, Re.Pair.trees(vt, kt), [v, kw])))

def pair.all(h: Ss.Here, +x: Gc.Tree, +z: Gc.Tree, +v: Nt.Wd, +w: Nt.Wd, a: Ss.Here.holds(h, x, v), b: Ss.Here.holds(h, z, w)) -> Ss.Here.all(h, Re.Pair.trees(x, z), [v, w]):
  match h:
    case Ss.Here{_, _, _, _, _}: (a, (b, Unit{}))

def two.exps(+h: Ss.Here, +e1: Nt.Exp, +e2: Nt.Exp, +ls: T.Mem(), +v: Nt.Wd, +w: Nt.Wd, a: {Nt.State.exp(Ss.Here.state(h), e1, ls) == Some{v} : Maybe<&2, Nt.Wd>}, b: {Nt.State.exp(Ss.Here.state(h), e2, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), [e1, e2], ls) == Some{[v, w]} : Maybe<&2, T.Mem()>}:
  Sc.exps.con(h, e1, [e2], ls, v, [w], a, Sc.exps.one(h, e2, ls, w, b))

def value.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.settle(b, pays, Sl2.Slots{a, c})),
  +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +w: Nt.Wd, +at: {T.At(xs, Last(n)) == Some{T.Full{2n, w}} : T.Slot()}, +v: Nt.Wd, +j: Nt.Wd, +u: Nat, +vt: Gc.Tree, +kt: Gc.Tree, +f: Nt.Fn,
  +hv: Ss.Here.holds(Aim.here(Less.mem(m, n), r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), vt, v), +ec: {Nt.State.exp(Ss.Here.state(Aim.here(Less.mem(m, n), r, g, new, old, Py.Pays.work(pays), Ma.Offer.words())), Nt.Exp.load{Rt.L(1n), 2n}, Locs(v, j, Last(n), 2n)) == Some{Nt.Wd.fun{f}} : Maybe<&2, Nt.Wd>},
  k: Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(Ss.Here.state(Aim.here(Less.mem(m, n), r, g, new, old, Py.Pays.work(pays), Ma.Offer.words())), Nt.Exp.load{Rt.L(1n), 1n}, Locs(v, j, Last(n), 2n)) == Some{w} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Aim.here(Less.mem(m, n), r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), kt, w)))) ->
  Settled(u, Nt.Wd.fun{f}, v, vt, kt, Aim.here(Less.mem(m, n), r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), gs, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [v, j], R.St(m, r, g), gs)):
  match k:
    case Tuple{+kw, Tuple{+ek, +hk}}:
      +m1 = {Less.mem(m, n) : T.Mem()}
      +hh = {Aim.here(m1, r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()) : Ss.Here}
      +ls = {Locs(v, j, Last(n), 2n) : T.Mem()}
      +z = {Gc.Wd.run(u, Nt.Wd.fun{f}, [v, kw], Ss.Here.state(hh), gs) : Nt.Res}
      (kw, (settle.enter(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, pays, gs, found, n, few, e26, 2n, w, at, v, j, u, z,
        Inl{(R.test.of(m1, r, g, ls, Nt.Test.eq{}, Rt.L(3n), Rt.N(3n), 3n, 3n, True{}, {==}, {==}, {==}),
          Mm.good.does(y, q, max, a, c, m1, r, g, new, old, in, Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h), pays, hp, Nt.Ins.goto{Nt.Exp.load{Rt.L(1n), 2n}, [Rt.L(0n), Nt.Exp.load{Rt.L(1n), 1n}]}, u, ls, gs, z,
            ([v, kw], (Nt.Wd.fun{f}, (two.exps(hh, Rt.L(0n), Nt.Exp.load{Rt.L(1n), 1n}, ls, v, kw, Mg.loc.zero(hh, v, [j, Nt.Wd.num{Last(n)}, Nt.Wd.num{3n}]), ek), (ec, {==}))))))}), pair.all(hh, vt, kt, v, kw, hv, hk)))

# what holds in a memory holds after these words
def aim.holds(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat, +k: Nat, +z: Gc.Tree, +w: Nt.Wd, +h: Ah.Holds(z, m, new, old, w)) -> Ss.Here.holds(Aim.here(m, r, g, new, old, n, k), z, w):
  Ah.keep(z, m, new, old, Mm.Aim.mem(m, r, n, k), new, old, Mm.aim.keeps(y, q, max, a, c, m, r, g, new, old, in, live, n, k), w, h)

# FACT: Fun.settle with a value: the cut f of the frame goes on
def settle.value(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.settle(b, pays, Sl2.Slots{a, c})), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +w: Nt.Wd, +at: {T.At(xs, Last(n)) == Some{T.Full{2n, w}} : T.Slot()},
  +v: Nt.Wd, +j: Nt.Wd, +u: Nat, +vt: Gc.Tree, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +hv: Ah.Holds(vt, m, new, old, v), +hj: Ah.Holds(Join.tree(b, f, Re.Frames.tree(fs)), m, new, old, j)) ->
  Settled(u, Nt.Wd.fun{f}, v, vt, Re.Frames.tree(fs), Aim.here(Less.mem(m, n), r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), gs, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [v, j], R.St(m, r, g), gs)):
  +m1 = {Less.mem(m, n) : T.Mem()}
  +k1 = Py.Pays.work(pays)
  +k2 = Ma.Offer.words()
  +hh = {Aim.here(m1, r, g, new, old, k1, k2) : Ss.Here}
  +x = {Ss.Fix{y, q, max, ds, ps} : Ss.Fix}
  +jt = {Join.tree(b, f, Re.Frames.tree(fs)) : Gc.Tree}
  +ls = {Locs(v, j, Last(n), 2n) : T.Mem()}
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +k = {less.keeps(y, q, max, a, c, m, r, g, new, old, in, live, n) : Ah.Keeps(m, new, old, m1, new, old)}
  +hj2 = {aim.holds(y, q, max, a, c, in, m1, r, g, new, old, live, k1, k2, jt, j, Ah.keep(jt, m, new, old, m1, new, old, k, j, hj)) : Ss.Here.holds(hh, jt, j)}
  +l2 = {Mg.here.live(y, q, max, ds, ps, a, c, ss, xs, Mm.Aim.mem(m1, r, k1, k2), Mm.Mark.regs(r, k1), g, new, old, Mm.aim.stand(y, q, max, a, c, ss, xs, m1, r, g, new, old, in, less.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, n), k1, k2)) : Ss.Here.live(x, hh)}
  value.goes(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, pays, hp, gs, found, n, few, e26, w, at, v, j, u, vt, Re.Frames.tree(fs), f, aim.holds(y, q, max, a, c, in, m1, r, g, new, old, live, k1, k2, vt, v, Ah.keep(vt, m, new, old, m1, new, old, k, v, hv)),
    join.cut(x, fine, hh, l2, b, f, fs, j, hj2, ls, Se.exp.loc(hh, 1n, ls, j, {==})), join.frame(x, fine, hh, l2, b, f, fs, j, hj2, ls, Se.exp.loc(hh, 1n, ls, j, {==})))

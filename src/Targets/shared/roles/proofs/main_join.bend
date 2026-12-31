# roles: Fun.join, when the offer has no answer
# =============================================
#
# The value of the program came to a frame of a join. With an answer, or without a value of the helper, Fun.join settles the offer
# (main_settled.bend). When the offer is still open, it keeps the value and the frame in a cell at Reg.next, and tells the host
# that it waits for this ticket. Here it has the room for the cell: without the room it collects first.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl
import ../../../../Compiler/Runtime/proofs/gc_reach.bend as Rc
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as Eu
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../slots.bend as Sl2
import ../main.bend as Ma
import ./field_spec.bend as S
import ./message_fields.bend as Mf
import ../../../../Compiler/Runtime/proofs/gc_zero.bend as Dz
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ./main_settle.bend as Se
import ./main_told.bend as To
import ./main_wait.bend as Wa

# The memory for the message
# --------------------------

# why there may be no memory for it: the heap has no limits, or fewer than 8 words more than its cells
def Want(q: Gc.Lim) -> Data:
  match q:
    case Gc.Lim.none{}: Unit
    case Gc.Lim.most{l, _}: Gc.Le(1n+l, 8n)

def want.none(q: Gc.Lim, h: {Hp.Lim.is_none(q) == True{} : Bool}) -> Want(q):
  match q h:
    case Gc.Lim.none{} _: Unit{}
    case Gc.Lim.most{+l, +k} h: K.ff(Want(Gc.Lim.most{l, k}), h)

def roomy.most(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Nat, +k: Nat, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, Gc.Lim.most{l, k}, max, r, g, new, old), o: Gc.Alt(Gc.Le(8n, l), Gc.Le(1n+l, 8n))) ->
  Gc.Alt(Want(Gc.Lim.most{l, k}), Rc.Roomy(y, Gc.Lim.most{l, k}, g, 8n+Hp.Regs.free(y, r))):
  match o:
    case Inr{few}: Inl{few}
    case Inl{+le}:
      +q = {Gc.Lim.most{l, k} : Gc.Lim}
      +p = Hp.Regs.free(y, r)
      +w = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
      +top = Nat.mul(max, Nt.Page.words())
      Inr{Gr.roomy.of(y, q, g, max, 8n+p, Cl.grants.of(y, q, Nil{}, r, g, Gr.live.fits(y, q, max, r, g, new, old, live)), Gr.live.max(y, q, max, r, g, new, old, live),
        Inr{L.lin([w, l, p, top], L.P{L.V{0n}, L.P{L.C{8n}, L.V{2n}}}, L.V{3n}, [L.F{L.C{8n}, L.V{1n}}, L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (le, (Hp.free.le(y, fine, l, k, max, r, g, new, old, live), Unit{})), {==})})}

def roomy(q: Gc.Lim, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Alt(Want(q), Rc.Roomy(y, q, g, 8n+Hp.Regs.free(y, r))):
  match q live:
    case Gc.Lim.none{} _: Inl{Unit{}}
    case Gc.Lim.most{+l, +k} +live: roomy.most(y, fine, l, k, max, r, g, new, old, live, Me.le.or(8n, l))

def Reach(+q: Gc.Lim, +e: Nat, +end: Nat, +ok: Bool) -> Data:
  Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(e, end)), Gc.And({ok == False{} : Bool}, Want(q)))

def reach.none(+q: Gc.Lim, +e: Nat, +end: Nat, +ok: Bool, h: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(e, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))) -> Reach(q, e, end, ok):
  match h:
    case Inl{b}: Inl{b}
    case Inr{Tuple{b, n}}: Inr{(b, want.none(q, n))}

def reach(+y: Rt.Layout, +q: Gc.Lim, +g: Hp.Eng, +h: Hp.Eng, +e: Nat, +end: Nat, +ok: Bool, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: Eu.Grown(g, h), a: Eu.Reached(y, e, end, ok, g, h), w: Gc.Alt(Want(q), Rc.Roomy(y, q, g, e))) -> Reach(q, e, end, ok):
  match a w:
    case Inl{b} _: Inl{b}
    case Inr{Tuple{b, _}} Inl{w}: Inr{(b, w)}
    case Inr{b} Inr{room}: reach.none(q, e, end, ok, Gr.reached(y, q, g, h, e, end, ok, pg, gr, room, Inr{b}))

# how Rt.ensure ends for the 8 words of the message
def Ends(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fs: R.Funs(), +u: Nat) -> Data:
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Hp.Ex(Bool, ok => Gc.And({Gc.Fn.run(u, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{8n+Hp.Regs.free(y, r)}], R.St(m, r, g), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
    Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), h, new, old), Gc.And(Gc.Le(Gc.Regs.end(r), end), Reach(q, 8n+Hp.Regs.free(y, r), end, ok)))))))

def ends.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fs: R.Funs(), +u: Nat, +live: Hp.Live(y, q, max, r, g, new, old), h: Eu.Ensured(y, u, 8n+Hp.Regs.free(y, r), m, r, g, fs)) -> Ends(y, q, max, m, r, g, new, old, fs, u):
  match h:
    case Tuple{+h, Tuple{+end, Tuple{+ok, Tuple{run, Tuple{+pg, Tuple{+gr, Tuple{+up, alt}}}}}}}:
      (h, (end, (ok, (run, (Gr.live.ended(y, q, max, r, g, new, old, live, h, end, pg, gr, up), (up, reach(y, q, g, h, 8n+Hp.Regs.free(y, r), end, ok, pg, gr, alt, roomy(q, y, fine, max, r, g, new, old, live))))))))

# The code
# --------

def free.ended(+y: Rt.Layout, r: Gc.Regs, +end: Nat) -> {Hp.Regs.free(y, Hp.Regs.ended(r, end)) == Hp.Regs.free(y, r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def next.ended(r: Gc.Regs, +w: Nt.Wd, +end: Nat) -> {Mk.Regs.next(Hp.Regs.ended(Hp.Regs.keep(r, w), end)) == w : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

# the cell that waits, and the memory after it
def Cell.at(+r: Gc.Regs) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}

def Made.mem(+m: T.Mem(), +r: Gc.Regs, +b: Nat, +jw: Nt.Wd, +vw: Nt.Wd) -> T.Mem():
  Nt.Wds.set(Nt.Mem.put(Mg.Join.words(b, jw, vw), m, Gc.Regs.hp(r)), 30n, Nt.Wd.num{2n})

def Made.regs(+r: Gc.Regs, +b: Nat, +jw: Nt.Wd, +vw: Nt.Wd) -> Gc.Regs:
  Hp.Regs.keep(Ke.Up(r, Mg.Join.words(b, jw, vw)), Cell.at(r))

# after the call of Rt.ensure
def Rest.code(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(4n), Ma.Ret.memory(), Wa.Wait.put(Ma.Code.codec(b)))

def Call.code(+b: Nat, +y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Exp.free(y), Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(3n), Rt.N(8n))], Rest.code(b)}}

def Store.code(+b: Nat, +y: Rt.Layout) -> Nt.Ins:
  Ma.Low.put(30n, Rt.N(2n), Call.code(b, y))

def Open.code(+b: Nat, +y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}), Rt.L(1n), Rt.L(0n)], Nt.Ins.set{Nt.Reg.next(), Rt.L(2n), Store.code(b, y)}}

def Join.code(+b: Nat, +y: Rt.Layout, +a: Nat, +c: Nat) -> Nt.Ins:
  Rt.Eq(Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), Rt.N(1n), Open.code(b, y), Rt.Go(Ma.Code.settle(b), [Rt.L(0n), Rt.L(1n)]))

# FACT: with room for 3 words, Fun.join runs this code
def join.enter(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +a: Nat, +c: Nat, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +vw: Nt.Wd, +jw: Nt.Wd, +u: Nat, +z: Nt.Res, go: Do.Does(Join.code(b, y, a, c), u, [vw, jw], R.St(m, r, g), gs, z)) -> {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) == z : Nt.Res}:
  Equal.trans(Nt.Res, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), Nt.Ins.run(1n+u, Join.code(b, y, a, c), [vw, jw], R.St(m, r, g), gs), z,
    En.fun.room(1n+u, 2n, Nt.Fn.rt{Ma.Code.join(b)}, 2n, Join.code(b, y, a, c), [vw, jw], {==}, m, r, g, gs, found, Mm.sum.fits(y, q, max, r, g, new, old, live, 3n, Wa.small.of(3n, 3, {==}, {==})), room), Do.does.ok(Join.code(b, y, a, c), u, [vw, jw], R.St(m, r, g), gs, z, go))

# FACT: the offer is settled
def join.settle(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})),
  +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +t: Nat, +w: Nt.Wd, +at: {T.At(xs, Se.Last(n)) == Some{T.Full{1n+t, w}} : T.Slot()}, +vw: Nt.Wd, +jw: Nt.Wd, +u: Nat) ->
  {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) == Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) : Nt.Res}:
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +tb = {Ke.tb.raw(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h)) : T.Table(xs, m, a, c)}
  +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
  +ls = {[vw, jw] : T.Mem()}
  +el = {Se.last.exp(hh, ls, n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{1n+n}, Mg.low.ticket(), e26, ls)) : R.Num(m, r, g, ls, Ma.Exp.last(), Se.Last(n))}
  +es = {(%at : R.Num(m, r, g, ls, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), T.Slot.state(_)); R.state.exp(xs, m, r, g, a, c, Gc.Regs.end(r), Ke.place(y, q, max, a, c, r, g, new, old, in, live), ls, Ma.Exp.last(), Se.Last(n), tb, el)) : R.Num(m, r, g, ls, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), 2n+t)}
  join.enter(y, q, max, m, r, g, new, old, live, b, a, c, gs, found, room, vw, jw, u, Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs),
    Inr{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), Rt.N(1n), 2n+t, 1n, False{}, es, {==}, {==}), ([vw, jw], (Se.two.exps(hh, Rt.L(0n), Rt.L(1n), ls, vw, jw, Sv.exp.loc(hh, 0n, ls, vw, {==}), Sv.exp.loc(hh, 1n, ls, jw, {==})), {==})))})

# with no steps
def join.none(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})),
  +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +t: Nat, +w: Nt.Wd, +at: {T.At(xs, Se.Last(n)) == Some{T.Full{1n+t, w}} : T.Slot()}, +vw: Nt.Wd, +jw: Nt.Wd) ->
  {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}:
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +tb = {Ke.tb.raw(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h)) : T.Table(xs, m, a, c)}
  +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
  +ls = {[vw, jw] : T.Mem()}
  +el = {Se.last.exp(hh, ls, n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{1n+n}, Mg.low.ticket(), e26, ls)) : R.Num(m, r, g, ls, Ma.Exp.last(), Se.Last(n))}
  +es = {(%at : R.Num(m, r, g, ls, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), T.Slot.state(_)); R.state.exp(xs, m, r, g, a, c, Gc.Regs.end(r), Ke.place(y, q, max, a, c, r, g, new, old, in, live), ls, Ma.Exp.last(), Se.Last(n), tb, el)) : R.Num(m, r, g, ls, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), 2n+t)}
  Equal.trans(Nt.Res, Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), Nt.Ins.run(0n, Join.code(b, y, a, c), [vw, jw], R.St(m, r, g), gs), Nt.Res.more{},
    En.fun.room(0n, 2n, Nt.Fn.rt{Ma.Code.join(b)}, 2n, Join.code(b, y, a, c), [vw, jw], {==}, m, r, g, gs, found, Mm.sum.fits(y, q, max, r, g, new, old, live, 3n, Wa.small.of(3n, 3, {==}, {==})), room), Dz.dies(Join.code(b, y, a, c), 0n, [vw, jw], R.St(m, r, g), gs,
      Inr{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), Rt.N(1n), 2n+t, 1n, False{}, es, {==}, {==}), {==})}))

# the last part: Rt.ensure ended with ok
def Outcome(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +w: Nt.Wd, +n: Nat, +new: Ke.Spots(), +old: Ke.Spots(), +z: Nt.Res) -> Data:
  Hp.Ex(Gc.Regs, r => Hp.Ex(Hp.Eng, g => Gc.And(Gc.And(Hp.Live(y, q, max, r, g, new, old), St.Floor.at(Ss.Here{m, r, g, new, old})), Gc.And({Mk.Regs.next(r) == w : Nt.Wd}, Gc.Alt(Gc.And({z == Nt.Res.ret{Nt.Status.memory(), R.St(m, r, g)} : Nt.Res}, Want(q)),
    Hp.Ex(Nat, p => Gc.And(Gc.Le(Hp.Regs.free(y, r), p), Gc.And({z == Nt.Res.ret{Nt.Status.more(), R.St(Wa.Mem.end(m, p, U32.from_nat(n)), r, g)} : Nt.Res}, {Nt.State.read(R.St(Wa.Mem.end(m, p, U32.from_nat(n)), r, g)) == Some{Wa.Wait.bytes(U32.from_nat(n))} : Maybe<&2, S.Bytes()>}))))))))

def Then.is(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +w: Nt.Wd, +n: Nat, +new: Ke.Spots(), +old: Ke.Spots(), +cc: Nt.Ins, +u: Nat, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs()) -> Data:
  Hp.Ex(Nt.Res, z => Gc.And(Do.Does(cc, u, ls, s, fs, z), Outcome(y, q, max, a, c, ss, xs, m, w, n, new, old, z)))

def rest.does(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +nx: {Mk.Regs.next(r) == w2 : Nt.Wd}, +b: Nat, +fs: R.Funs(), +fw: Mf.Writes(Ma.Code.codec(b), fs), +u: Nat, +steps: Gc.Le(5n, u), ok: Bool, +p: Nat, +ep: {Hp.Regs.free(y, r) == p : Nat}, re: Reach(q, 8n+p, Gc.Regs.end(r), ok)) ->
  Then.is(y, q, max, a, c, ss, xs, m, w2, n, new, old, Rest.code(b), u, [w0, w1, w2, Nt.Wd.adr{p}, Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{})], R.St(m, r, g), fs):
  match ok re:
    case True{} Inl{Tuple{_, +le}}:
      +k = {U32.from_nat(n) : U32}
      +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +ls = {Wa.Locs(w0, w1, w2, p) : T.Mem()}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +past = {(%Equal.sym(Nat, Hp.Regs.free(y, r), p, ep) : Gc.Le(_, p); K.le.refl(p)) : Gc.Le(Hp.Regs.free(y, r), p)}
      +z = {Nt.Res.ret{Nt.Status.more(), R.St(Wa.Mem.end(m, p, k), r, g)} : Nt.Res}
      +d = {Wa.put.does(y, fine, q, max, a, c, ss, xs, m, r, g, new, old, in, h, p, past, le, n, few, e26, w0, w1, w2, Ma.Code.codec(b), fs, fw, u, steps) : Gc.And(Do.Does(Wa.Wait.put(Ma.Code.codec(b)), u, ls, R.St(m, r, g), fs, z), {Nt.State.read(R.St(Wa.Mem.end(m, p, k), r, g)) == Some{Wa.Wait.bytes(k)} : Maybe<&2, S.Bytes()>})}
      (z, (Inr{(Rk.test.one(hh, Nt.Test.none{}, Rt.L(4n), ls, Nt.Wd.num{0n}, False{}, Sv.exp.loc(hh, 4n, ls, Nt.Wd.num{0n}, {==}), {==}), L.fst(Do.Does(Wa.Wait.put(Ma.Code.codec(b)), u, ls, R.St(m, r, g), fs, z), {Nt.State.read(R.St(Wa.Mem.end(m, p, k), r, g)) == Some{Wa.Wait.bytes(k)} : Maybe<&2, S.Bytes()>}, d))},
        (r, (g, ((live, Ke.st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h)), (nx, Inr{(p, (past, ({==}, L.snd(Do.Does(Wa.Wait.put(Ma.Code.codec(b)), u, ls, R.St(m, r, g), fs, z), {Nt.State.read(R.St(Wa.Mem.end(m, p, k), r, g)) == Some{Wa.Wait.bytes(k)} : Maybe<&2, S.Bytes()>}, d))))}))))))
    case False{} Inr{Tuple{_, want}}:
      +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +ls = {[w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.none{}] : T.Mem()}
      +z = {Nt.Res.ret{Nt.Status.memory(), R.St(m, r, g)} : Nt.Res}
      (z, (Inl{(Rk.test.one(hh, Nt.Test.none{}, Rt.L(4n), ls, Nt.Wd.none{}, True{}, Sv.exp.loc(hh, 4n, ls, Nt.Wd.none{}, {==}), {==}), (Nt.Status.memory(), (Sv.exp.imm(hh, Nt.Status.memory(), ls), {==})))},
        (r, (g, ((Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h), Ke.st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h)), (nx, Inl{({==}, want)}))))))
    case True{} Inr{Tuple{no, _}}: K.ft(Then.is(y, q, max, a, c, ss, xs, m, w2, n, new, old, Rest.code(b), u, [w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.num{0n}], R.St(m, r, g), fs), no)
    case False{} Inl{Tuple{no, _}}: K.ff(Then.is(y, q, max, a, c, ss, xs, m, w2, n, new, old, Rest.code(b), u, [w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.none{}], R.St(m, r, g), fs), no)

# the code c1 comes to what c2 comes to
def then.after(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), -m: T.Mem(), -w: Nt.Wd, -n: Nat, -new: Ke.Spots(), -old: Ke.Spots(), -c1: Nt.Ins, -c2: Nt.Ins, -u: Nat, -l1: T.Mem(), -l2: T.Mem(), -s1: Nt.State, -s2: Nt.State, -fs: R.Funs(),
  f: @+z: Nt.Res -> Do.Does(c2, u, l2, s2, fs, z) -> Do.Does(c1, u, l1, s1, fs, z), h: Then.is(y, q, max, a, c, ss, xs, m, w, n, new, old, c2, u, l2, s2, fs)) -> Then.is(y, q, max, a, c, ss, xs, m, w, n, new, old, c1, u, l1, s1, fs):
  (+z, (d, o)) = h
  (z, (f(z, d), o))

# FACT: from the call of Rt.ensure on. r1: the registers without the word w2 of Reg.next
def call.does(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r1: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +h: Ke.Stand(y, q, max, a, c, ss, xs, m, Hp.Regs.keep(r1, w2), g, new, old),
  +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +b: Nat, +fs: R.Funs(), +fw: Mf.Writes(Ma.Code.codec(b), fs), +u: Nat, +steps: Gc.Le(5n, u), en: Ends(y, q, max, m, Hp.Regs.keep(r1, w2), g, new, old, fs, u)) ->
  Then.is(y, q, max, a, c, ss, xs, m, w2, n, new, old, Call.code(b, y), u, [w0, w1, w2], R.St(m, Hp.Regs.keep(r1, w2), g), fs):
  match en:
    case Tuple{+e, Tuple{+end, Tuple{+ok, Tuple{+run, Tuple{+live2, Tuple{+up, +re}}}}}}:
      +r = {Hp.Regs.keep(r1, w2) : Gc.Regs}
      +r2 = {Hp.Regs.ended(r, end) : Gc.Regs}
      +p = Hp.Regs.free(y, r)
      +wr = {Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}) : Nt.Wd}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +l3 = {[w0, w1, w2] : T.Mem()}
      +l4 = {[w0, w1, w2, Nt.Wd.adr{p}] : T.Mem()}
      +h4 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +s2 = {(live2, (Ke.st.flats(y, q, max, a, c, ss, xs, m, r, g, new, old, h), (Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h), Ke.floor.ended(r, g, e, m, new, old, end, up, Ke.st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h))))) : Ke.Stand(y, q, max, a, c, ss, xs, m, r2, e, new, old)}
      then.after(y, q, max, a, c, ss, xs, m, w2, n, new, old, Call.code(b, y), Rest.code(b), u, l3, [w0, w1, w2, Nt.Wd.adr{p}, wr], R.St(m, r, g), R.St(m, r2, e), fs,
        +z => d => (Nt.Wd.adr{p}, (Hp.free(y, fine, q, max, m, r, g, new, old, live, l3), ([Nt.Wd.adr{8n+p}], (wr, (R.St(m, r2, e), (Sc.exps.one(h4, Rt.Plus(Rt.L(3n), Rt.N(8n)), l4, Nt.Wd.adr{8n+p}, Mc.op.two(h4, Nt.Op.plus{}, Rt.L(3n), Rt.N(8n), l4, Nt.Wd.adr{p}, Nt.Wd.num{8n}, Some{Nt.Wd.adr{8n+p}},
          Sv.exp.loc(h4, 3n, l4, Nt.Wd.adr{p}, {==}), Sv.exp.imm(h4, Nt.Wd.num{8n}, l4), O.plus(p, 8n, To.place.fits(y, fine, q, max, r, g, new, old, live)))), (run, d))))))),
        rest.does(y, fine, q, max, a, c, ss, xs, m, r2, e, new, old, in, s2, n, few, e26, w0, w1, w2, next.ended(r1, w2, end), b, fs, fw, u, steps, ok, p, free.ended(y, r, end), (%Equal.sym(Nat, Gc.Regs.end(r2), end, Eu.ended.end(r, end)) : Reach(q, 8n+p, _, ok); re)))

# The cell that waits
# -------------------

def Next.new(+y: Rt.Layout, +r: Gc.Regs, +new: Ke.Spots(), +b: Nat, +jw: Nt.Wd, +vw: Nt.Wd) -> Ke.Spots():
  Ke.New(y, r, new, Mg.Join.words(b, jw, vw))

def Next.old(+y: Rt.Layout, +r: Gc.Regs, +old: Ke.Spots(), +b: Nat, +jw: Nt.Wd, +vw: Nt.Wd) -> Ke.Spots():
  Ke.Old(y, r, old, Mg.Join.words(b, jw, vw))

# Reg.next has the value v and the frame j of the join
def Cell.tree(+b: Nat, +jt: Gc.Tree, +vt: Gc.Tree) -> Gc.Tree:
  Gc.Tree.cell{Nt.Cell.frame{}, False{}, Mg.Join.trees(b, jt, vt)}

def Made(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +b: Nat, +jw: Nt.Wd, +vw: Nt.Wd, +zs: Gc.Tree) -> Data:
  Gc.And(Ah.Cell.made(y, q, max, m, r, g, new, old, Nt.Cell.frame{}, Mg.Join.words(b, jw, vw), zs), Ke.Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(Mg.Join.words(b, jw, vw), m, Gc.Regs.hp(r)), Ke.Up(r, Mg.Join.words(b, jw, vw)), g, Next.new(y, r, new, b, jw, vw), Next.old(y, r, old, b, jw, vw)))

def made.eq(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), +b: Nat, +jw: Nt.Wd, +vw: Nt.Wd, -zs: Gc.Tree, h: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, zs)) ->
  {Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, Mg.Join.words(b, jw, vw)) == Nt.Made{Cell.at(r), R.St(Nt.Mem.put(Mg.Join.words(b, jw, vw), m, Gc.Regs.hp(r)), Ke.Up(r, Mg.Join.words(b, jw, vw)), g)} : Nt.Made}:
  ((e, _), _) = h
  e

def made.holds(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), -b: Nat, -jw: Nt.Wd, -vw: Nt.Wd, -zs: Gc.Tree, h: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, zs)) ->
  Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, Nt.Mem.put(Mg.Join.words(b, jw, vw), m, Gc.Regs.hp(r)), Next.new(y, r, new, b, jw, vw), Next.old(y, r, old, b, jw, vw), Cell.at(r)):
  ((_, (_, (_, k))), _) = h
  k

def made.stand(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: Th.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), -b: Nat, -jw: Nt.Wd, -vw: Nt.Wd, -zs: Gc.Tree, h: Made(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, zs)) ->
  Ke.Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(Mg.Join.words(b, jw, vw), m, Gc.Regs.hp(r)), Ke.Up(r, Mg.Join.words(b, jw, vw)), g, Next.new(y, r, new, b, jw, vw), Next.old(y, r, old, b, jw, vw)):
  (_, h) = h
  h

def made(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +jw: Nt.Wd, +vw: Nt.Wd, +jt: Gc.Tree, +vt: Gc.Tree, +hj: Ah.Holds(jt, m, new, old, jw), +hv: Ah.Holds(vt, m, new, old, vw)) -> Made(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, Mg.Join.trees(b, jt, vt)):
  Ke.cell.stand(y, fine, q, max, a, c, ss, xs, m, r, g, new, old, in, h, Nt.Cell.frame{}, Mg.Join.words(b, jw, vw), Mg.Join.trees(b, jt, vt), (Inl{({==}, {==})}, (hj, (hv, Unit{}))), Mg.join.shape(b, jw, vw), room)

# what is known of the memory with the cell. The registers and the engine may still change
def Waits(+max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m2: T.Mem(), +new2: Ke.Spots(), +old2: Ke.Spots(), +w: Nt.Wd, +z: Gc.Tree) -> Data:
  Gc.And(Ah.Flats(m2, max), Gc.And(Th.Table(ss, xs, m2, new2, old2, a, c), Ah.Holds(z, m2, new2, old2, w)))

def made.low(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +jw: Nt.Wd, +vw: Nt.Wd, +i: Nat, +li: Ke.Is.low(i), +ne: {Nat.is_eq(30n, i) == False{} : Bool}) ->
  {Nt.Mem.get(Made.mem(m, r, b, jw, vw), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  +m1 = {Nt.Mem.put(Mg.Join.words(b, jw, vw), m, Gc.Regs.hp(r)) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Made.mem(m, r, b, jw, vw), i), Nt.Mem.get(m1, i), Nt.Mem.get(m, i), Me.get.other(m1, 30n, i, Nt.Wd.num{2n}, ne), Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, Mg.Join.words(b, jw, vw), i, li))

def open.run(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +vw: Nt.Wd, +jw: Nt.Wd, +u: Nat, +m2: T.Mem(), +w: Nt.Wd, +n: Nat, +new2: Ke.Spots(), +old2: Ke.Spots(), th: Then.is(y, q, max, a, c, ss, xs, m2, w, n, new2, old2, Join.code(b, y, a, c), u, [vw, jw], R.St(m, r, g), gs)) ->
  Outcome(y, q, max, a, c, ss, xs, m2, w, n, new2, old2, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs)):
  match th:
    case Tuple{+z, Tuple{d, o}}:
      %Equal.sym(Nt.Res, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), z, join.enter(y, q, max, m, r, g, new, old, live, b, a, c, gs, found, room, vw, jw, u, z, d)) : Outcome(y, q, max, a, c, ss, xs, m2, w, n, new2, old2, _)
      o

# FACT: the run of Fun.join, when the offer is open
def join.open(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +b: Nat, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +fe: {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Ma.Code.codec(b), gs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +w0: Nt.Wd, +at: {T.At(xs, Se.Last(n)) == Some{T.Full{0n, w0}} : T.Slot()}, +vw: Nt.Wd, +jw: Nt.Wd, +vt: Gc.Tree, +jt: Gc.Tree, +hv: Ah.Holds(vt, m, new, old, vw), +hj: Ah.Holds(jt, m, new, old, jw),
  +u: Nat, +five: Gc.Le(5n, u), +steps: Gc.Le(2n+max, u)) ->
  Gc.And(Outcome(y, q, max, a, c, ss, xs, Made.mem(m, r, b, jw, vw), Cell.at(r), n, Next.new(y, r, new, b, jw, vw), Next.old(y, r, old, b, jw, vw), Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs)),
    Waits(max, a, c, ss, xs, Made.mem(m, r, b, jw, vw), Next.new(y, r, new, b, jw, vw), Next.old(y, r, old, b, jw, vw), Cell.at(r), Cell.tree(b, jt, vt))):
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +tb = {Ke.tb.raw(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h)) : T.Table(xs, m, a, c)}
  +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
  +ls = {[vw, jw] : T.Mem()}
  +ws1 = {Mg.Join.words(b, jw, vw) : T.Mem()}
  +w = {Cell.at(r) : Nt.Wd}
  +new2 = {Next.new(y, r, new, b, jw, vw) : Ke.Spots()}
  +old2 = {Next.old(y, r, old, b, jw, vw) : Ke.Spots()}
  +m1 = {Nt.Mem.put(ws1, m, Gc.Regs.hp(r)) : T.Mem()}
  +m2 = {Made.mem(m, r, b, jw, vw) : T.Mem()}
  +r1 = {Ke.Up(r, ws1) : Gc.Regs}
  +r2 = {Made.regs(r, b, jw, vw) : Gc.Regs}
  +zs = {Mg.Join.trees(b, jt, vt) : Gc.Tree}
  +l3 = {[vw, jw, w] : T.Mem()}
  +cell = {made(y, fine, q, max, a, c, ss, xs, m, r, g, new, old, in, h, b, room, jw, vw, jt, vt, hj, hv) : Made(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, zs)}
  +sn = {Ke.next.stand(y, q, max, a, c, ss, xs, m1, r1, g, new2, old2, made.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, zs, cell), w) : Ke.Stand(y, q, max, a, c, ss, xs, m1, r2, g, new2, old2)}
  +ln = {Ke.st.live(y, q, max, a, c, ss, xs, m1, r2, g, new2, old2, sn) : Hp.Live(y, q, max, r2, g, new2, old2)}
  +s2 = {Ke.low.stand(y, q, max, a, c, ss, xs, m1, r2, g, new2, old2, in, sn, 30n, Nt.Wd.num{2n}, Mg.low.rest()) : Ke.Stand(y, q, max, a, c, ss, xs, m2, r2, g, new2, old2)}
  +l2 = {Ke.st.live(y, q, max, a, c, ss, xs, m2, r2, g, new2, old2, s2) : Hp.Live(y, q, max, r2, g, new2, old2)}
  +e2 = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{1n+n}, made.low(y, q, max, a, c, m, r, g, new, old, in, live, b, jw, vw, 26n, Mg.low.ticket(), {==}), e26) : {Nt.Mem.get(m2, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}}
  +el = {Se.last.exp(hh, ls, n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{1n+n}, Mg.low.ticket(), e26, ls)) : R.Num(m, r, g, ls, Ma.Exp.last(), Se.Last(n))}
  +es = {(%at : R.Num(m, r, g, ls, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), T.Slot.state(_)); R.state.exp(xs, m, r, g, a, c, Gc.Regs.end(r), Ke.place(y, q, max, a, c, r, g, new, old, in, live), ls, Ma.Exp.last(), Se.Last(n), tb, el)) : R.Num(m, r, g, ls, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), 1n)}
  +hdr = {Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}} : Nt.Wd}
  +ew = {Sc.exps.con(hh, Rt.W(hdr), [Rt.L(1n), Rt.L(0n)], ls, hdr, [jw, vw], Sv.exp.imm(hh, hdr, ls), Se.two.exps(hh, Rt.L(1n), Rt.L(0n), ls, jw, vw, Sv.exp.loc(hh, 1n, ls, jw, {==}), Sv.exp.loc(hh, 0n, ls, vw, {==}))) : {Nt.State.exps(R.St(m, r, g), [Rt.W(hdr), Rt.L(1n), Rt.L(0n)], ls) == Some{ws1} : Maybe<&2, T.Mem()>}}
  +ec = {made.eq(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, zs, cell) : {Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, ws1) == Nt.Made{w, R.St(m1, r1, g)} : Nt.Made}}
  +en = {ends.of(y, fine, q, max, m2, r2, g, new2, old2, gs, u, l2, To.ensured(y, fine, q, max, m2, r2, g, new2, old2, gs, fe, 8n+Hp.Regs.free(y, r2), u, steps, l2)) : Ends(y, q, max, m2, r2, g, new2, old2, gs, u)}
  +h1 = {Ss.Here{m1, r1, g, new2, old2} : Ss.Here}
  +th = {then.after(y, q, max, a, c, ss, xs, m2, w, n, new2, old2, Join.code(b, y, a, c), Call.code(b, y), u, ls, l3, R.St(m, r, g), R.St(m2, r2, g), gs,
    +z => d => Inl{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Sl2.Slot.state(Sl2.Slots{a, c}, Ma.Exp.last()), Rt.N(1n), 1n, 1n, True{}, es, {==}, {==}), (ws1, (w, (R.St(m1, r1, g), (ew, (ec, (w, (Sv.exp.loc(h1, 2n, l3, w, {==}),
      (%Equal.sym(Nt.State, Nt.State.set(R.St(m1, r1, g), Nt.Reg.next(), w), R.St(m1, r2, g), Hp.set.next(m1, r1, g, w)) : Do.Does(Store.code(b, y), u, l3, _, gs, z);
        (30n, (Nt.Wd.num{2n}, (R.St(m2, r2, g), ({==}, ({==}, (Ke.low.store(y, q, max, a, c, m1, r2, g, new2, old2, in, ln, 30n, Nt.Wd.num{2n}, Mg.low.rest()), d)))))))))))))))},
    call.does(y, fine, q, max, a, c, ss, xs, m2, r1, g, new2, old2, in, vw, jw, w, s2, n, few, e2, b, gs, fw, u, five, en)) : Then.is(y, q, max, a, c, ss, xs, m2, w, n, new2, old2, Join.code(b, y, a, c), u, ls, R.St(m, r, g), gs)}
  (open.run(y, q, max, a, c, ss, xs, m, r, g, new, old, live, b, gs, found, room, vw, jw, u, m2, w, n, new2, old2, th),
    (Ke.st.flats(y, q, max, a, c, ss, xs, m2, r2, g, new2, old2, s2), (Ke.st.table(y, q, max, a, c, ss, xs, m2, r2, g, new2, old2, s2),
      Ah.keep(Cell.tree(b, jt, vt), m1, new2, old2, m2, new2, old2, Ke.low.keeps(y, q, max, a, c, m1, r2, g, new2, old2, in, ln, 30n, Nt.Wd.num{2n}, Mg.low.rest()), w, made.holds(y, q, max, a, c, ss, xs, m, r, g, new, old, b, jw, vw, zs, cell)))))

# roles: a call of a helper is done
# =================================
#
# Fun.reply of ../worker.bend stands at the hook of a helper: the value of the call goes into a cell in front of those that are done in
# this step. Then the next call starts, or the step ends when it has the most calls that one message can answer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../../Compiler/Select/proofs/sim_val.bend as Va
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tu
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./call_spec.bend as C
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./work_calls.bend as Wc
import ./work_counts.bend as Wk
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_half.bend as Hf
import ../../../../Compiler/Runtime/proofs/arr_take.bend as Sg
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../pays.bend as Py
import ./field_spec.bend as S
import ./main_wait.bend as Wa
import ./work_start.bend as Ws

# How many words the call made
# ----------------------------

def Made.words(+k: Nat, +e: Nat, +hp: Nat) -> Nat:
  Nat.add(Nat.sub(hp, e), k)

def made.fits(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +k: Nat, +e: Nat, +sm: Mm.Small(k)) -> Mm.Fits(Made.words(k, e, Gc.Regs.hp(r))):
  +hp = Gc.Regs.hp(r)
  +s = Nat.sub(hp, e)
  Sg.fits.less(Nat.add(s, k), Nat.add(k, hp), L.lin([s, k, hp], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (K.sub.le(hp, e), Unit{}), {==}), Mm.sum.fits(y, q, max, r, g, new, old, live, k, sm))

def made.exp(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +k: Nat, +e: Nat, +sm: Mm.Small(k), +ek: {Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}, +ee: {Nt.Mem.get(m, 39n) == Nt.Wd.adr{e} : Nt.Wd}, +le: Gc.Le(e, Gc.Regs.hp(r)), +ls: T.Mem()) ->
  R.Num(m, r, g, ls, Wo.Exp.made(), Made.words(k, e, Gc.Regs.hp(r))):
  +hp = Gc.Regs.hp(r)
  +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
  +s = Nat.sub(hp, e)
  +ft = {made.fits(y, q, max, r, g, new, old, live, k, e, sm) : Mm.Fits(Nat.add(s, k))}
  Mc.op.two(h, Nt.Op.add{}, Ma.Low.get(38n), Rt.Span(Ma.Low.get(39n), Rt.Reg(Nt.Reg.hp())), ls, Nt.Wd.num{k}, Nt.Wd.num{s}, Some{Nt.Wd.num{Nat.add(s, k)}}, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 38n, Nt.Wd.num{k}, Ws.low.made(), ek, ls),
    Mc.op.two(h, Nt.Op.span{}, Rt.Reg(Nt.Reg.hp()), Ma.Low.get(39n), ls, Nt.Wd.adr{hp}, Nt.Wd.adr{e}, Some{Nt.Wd.num{s}}, Ws.hp.exp(m, r, g, ls), Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 39n, Nt.Wd.adr{e}, Ws.low.base(), ee, ls),
      O.span(hp, e, le, Sg.fits.less(s, Nat.add(s, k), K.le.add(s, k), ft))), O.add(k, s, ft))

# the most words that the value may have
def Exp.most(+pays: Py.Pays) -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, Ma.Exp.least(Ma.Exp.halves(Py.Pays.gain(pays), Wo.Exp.made()), Wo.Value.words()))

def num.run(+n: Nat, +f: Mm.Fits(n)) -> {Nt.Op.run(Nt.Op.u32_of_num{}, Nt.Wd.num{n}, Nt.Wd.none{}) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  Wa.u32.of(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), U32.from_nat(n), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, Hf.nat.back(n, f)) : {Nat.is_eq(_, n) == True{} : Bool}; K.eq.refl(n)))

def value.fits() -> Mm.Fits(Wo.Value.words()):
  Mm.small.fits(Wo.Value.words(), Wa.small.of(Wo.Value.words(), 8192, {==}, {==}))

def most.exp(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +pays: Py.Pays, +ls: T.Mem(), h: Wk.Makes(m, r)) ->
  Hp.Ex(U32, n => {Nt.State.exp(R.St(m, r, g), Exp.most(pays), ls) == Some{S.Wd.u32(n)} : Maybe<&2, Nt.Wd>}):
  match h:
    case Tuple{+k, Tuple{+e, Tuple{Tuple{+ek, +sm}, Tuple{+ee, +le}}}}:
      +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +n = Py.Pays.gain(pays)
      +w = Made.words(k, e, Gc.Regs.hp(r))
      +fw = {made.fits(y, q, max, r, g, new, old, live, k, e, sm) : Mm.Fits(w)}
      +x = Mm.Halves(n, w)
      +top = Wo.Value.words()
      +ex = {Mm.halves.exp(n, m, r, g, ls, Wo.Exp.made(), w, made.exp(y, q, max, a, c, m, r, g, new, old, in, live, k, e, sm, ek, ee, le, ls), fw) : R.Num(m, r, g, ls, Ma.Exp.halves(n, Wo.Exp.made()), x)}
      +et = {Sv.exp.imm(hh, Nt.Wd.num{top}, ls) : R.Num(m, r, g, ls, Rt.N(top), top)}
      +p = Mm.Pick(Nat.is_lt(x, top), x, top)
      +ep = {Mm.if.exp(m, r, g, ls, Ma.Exp.halves(n, Wo.Exp.made()), Rt.N(top), Ma.Exp.halves(n, Wo.Exp.made()), Rt.N(top), x, top, x, top, ex, et, _ => ex, et) : R.Num(m, r, g, ls, Ma.Exp.least(Ma.Exp.halves(n, Wo.Exp.made()), top), p)}
      (U32.from_nat(p), Mc.op.two(hh, Nt.Op.u32_of_num{}, Ma.Exp.least(Ma.Exp.halves(n, Wo.Exp.made()), top), Rt.W(Nt.Wd.none{}), ls, Nt.Wd.num{p}, Nt.Wd.none{}, Some{S.Wd.u32(U32.from_nat(p))}, ep, Sv.exp.imm(hh, Nt.Wd.none{}, ls),
        num.run(p, Mm.pick.fits(Nat.is_lt(x, top), x, top, Sg.fits.less(x, w, Mm.halves.le(n, w), fw), value.fits()))))

# The cell of a call that is done
# -------------------------------

def Reply.words(+nx: Nt.Wd, +k: U32, +vw: Nt.Wd, +n: U32) -> T.Mem():
  [Nt.Wd.hdr{5n, Cu.Hook.fn()}, nx, S.Wd.u32(k), vw, S.Wd.u32(n)]

def Reply.trees(+y: Gc.Tree, +k: U32, +vt: Gc.Tree, +n: U32) -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{5n, Cu.Hook.fn()}}, Gc.Tree.con{y, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(k)}, Re.Pair.trees(vt, Gc.Tree.leaf{S.Wd.u32(n)})}}}

def u32.leaf(k: U32, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots()) -> Ah.Holds(Gc.Tree.leaf{S.Wd.u32(k)}, m, new, old, S.Wd.u32(k)):
  match k:
    case U32{_}: Inl{({==}, {==})}

def ticket.of(k: U32, +o: Pa.Offer, +m: T.Mem(), h: Th.Busy.has([Th.Call{k, o}], m)) -> {Nt.Mem.get(m, 32n) == S.Wd.u32(k) : Nt.Wd}:
  match k h:
    case U32{_} Tuple{_, e}: e

def Reply.mem(+m: T.Mem(), +r: Gc.Regs, +ws: T.Mem(), +d: Nat) -> T.Mem():
  Nt.Wds.set(Nt.Wds.set(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n}), 34n, Nt.Wd.num{1n+d})

def Reply.regs(+r: Gc.Regs, +ws: T.Mem()) -> Gc.Regs:
  Hp.Regs.keep(Ke.Up(r, ws), Ws.Hook.wd(r))

def low.done() -> Ke.Is.low(34n):
  ({==}, ({==}, {==}))

# the heap after it
def After(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem(), +zs: Gc.Tree, +d: Nat) -> Data:
  Gc.And(Ke.Stand(y, q, max, a, c, ss, xs, Reply.mem(m, r, ws, d), Reply.regs(r, ws), g, Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)), Gc.And(Ah.Keeps(m, new, old, Reply.mem(m, r, ws, d), Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)),
    Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, Reply.mem(m, r, ws, d), Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws), Ws.Hook.wd(r))))

def Cells(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem(), +zs: Gc.Tree) -> Data:
  Gc.And(Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)), Gc.And(Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws), Ws.Hook.wd(r)),
    Ke.Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.Up(r, ws), g, Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws))))

def after.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem(), +zs: Gc.Tree, +d: Nat, h: Cells(y, q, max, a, c, ss, xs, m, r, g, new, old, ws, zs)) -> After(y, q, max, a, c, ss, xs, m, r, g, new, old, ws, zs, d):
  match h:
    case Tuple{+k1, Tuple{+hw, +s1}}:
      +m1 = {Nt.Mem.put(ws, m, Gc.Regs.hp(r)) : T.Mem()}
      +m2 = {Nt.Wds.set(m1, 33n, Nt.Wd.num{0n}) : T.Mem()}
      +m3 = {Reply.mem(m, r, ws, d) : T.Mem()}
      +r2 = {Reply.regs(r, ws) : Gc.Regs}
      +w = {Ws.Hook.wd(r) : Nt.Wd}
      +new2 = {Ke.New(y, r, new, ws) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, ws) : Ke.Spots()}
      +sn = {Ke.next.stand(y, q, max, a, c, ss, xs, m1, Ke.Up(r, ws), g, new2, old2, s1, w) : Ke.Stand(y, q, max, a, c, ss, xs, m1, r2, g, new2, old2)}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m1, r2, g, new2, old2, sn) : Hp.Live(y, q, max, r2, g, new2, old2)}
      +s2 = {Ke.low.stand(y, q, max, a, c, ss, xs, m1, r2, g, new2, old2, in, sn, 33n, Nt.Wd.num{0n}, Ws.low.busy()) : Ke.Stand(y, q, max, a, c, ss, xs, m2, r2, g, new2, old2)}
      +k2 = {Ah.keeps.trans(m1, new2, old2, m2, new2, old2, m3, new2, old2, Ke.low.keeps(y, q, max, a, c, m1, r2, g, new2, old2, in, live, 33n, Nt.Wd.num{0n}, Ws.low.busy()), Ke.low.keeps(y, q, max, a, c, m2, r2, g, new2, old2, in, live, 34n, Nt.Wd.num{1n+d}, low.done())) : Ah.Keeps(m1, new2, old2, m3, new2, old2)}
      (Ke.low.stand(y, q, max, a, c, ss, xs, m2, r2, g, new2, old2, in, s2, 34n, Nt.Wd.num{1n+d}, low.done()), (Ah.keeps.trans(m, new, old, m1, new2, old2, m3, new2, old2, k1, k2), Ah.keep(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, m1, new2, old2, m3, new2, old2, k2, w, hw)))

# the low words but Busy.at and Done.at
def reply.low(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem(), +d: Nat, +i: Nat, +li: Ke.Is.low(i), +n3: {Nat.is_eq(33n, i) == False{} : Bool}, +n4: {Nat.is_eq(34n, i) == False{} : Bool}) -> Wk.Same(m, Reply.mem(m, r, ws, d), i):
  +m1 = {Nt.Mem.put(ws, m, Gc.Regs.hp(r)) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 33n, Nt.Wd.num{0n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Reply.mem(m, r, ws, d), i), Nt.Mem.get(m2, i), Nt.Mem.get(m, i), Me.get.other(m2, 34n, i, Nt.Wd.num{1n+d}, n4), Equal.trans(Nt.Wd, Nt.Mem.get(m2, i), Nt.Mem.get(m1, i), Nt.Mem.get(m, i), Me.get.other(m1, 33n, i, Nt.Wd.num{0n}, n3), Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, i, li)))

# What the helper has then
# ------------------------

# FACT: the call that ran is the last one that is done
def has.done(t: Ro.Talk, +cs: List<&2, Cu.Cut>, +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: T.Mem(), +n: T.Mem(), +e33: {Nt.Mem.get(n, 33n) == Nt.Wd.num{0n} : Nt.Wd}, +e36: Wk.Same(m, n, 36n), +e37: Wk.Same(m, n, 37n), h: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m)) -> Th.Worker.has(t, cs, Nil{}, Con{Th.Call{k, o}, ds}, qs, ss, n):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{Tuple{_, Tuple{d, e}}, Tuple{Tuple{Tuple{f, _}, f2}, rest}}}}:
      (a, (b, ((e33, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 36n), Nt.Mem.get(m, 36n), Nt.Wd.num{Th.Nexts.first(qs)}, e36, d), Wk.last.keep(qs, m, n, e37, e))), ((Unit{}, (f, f2)), rest))))

def has.ticket(t: Ro.Talk, +cs: List<&2, Cu.Cut>, +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: T.Mem(), h: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m)) -> {Nt.Mem.get(m, 32n) == S.Wd.u32(k) : Nt.Wd}:
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{busy, _}, _}}}: ticket.of(k, o, m, busy)

# so many calls are done; the bottom frame is there
def Ended(+ds: List<&2, Th.Call>, +m: T.Mem()) -> Data:
  Hp.Ex(Nat, j => Gc.And({Nt.Mem.get(m, 34n) == Nt.Wd.num{Wk.Len(ds)} : Nt.Wd}, Gc.And(Gc.Le(Wk.Len(ds), Wo.Done.most()), Gc.And({Nt.Mem.get(m, 35n) == Nt.Wd.num{j} : Nt.Wd}, Gc.And(Mm.Small(j), Wk.Bottom(m))))))

def ended.of(+ds: List<&2, Th.Call>, +k: U32, +o: Pa.Offer, +m: T.Mem(), +n: T.Mem(), +e34: {Nt.Mem.get(n, 34n) == Nt.Wd.num{1n+Wk.Len(ds)} : Nt.Wd}, +e35: Wk.Same(m, n, 35n), +b2: Wk.Bottom(n), h: Wk.Steps(ds, m)) -> Ended(Con{Th.Call{k, o}, ds}, n):
  match h:
    case Tuple{+j, Tuple{_, Tuple{few, Tuple{t, Tuple{sm, _}}}}}: (j, (e34, (few, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 35n), Nt.Mem.get(m, 35n), Nt.Wd.num{j}, e35, t), (sm, b2)))))

# NO CALL RUNS, between two calls of a step. ds: those that are done, with the values vs
def Work.between(r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), h: Ss.Here) -> Data:
  match r h:
    case St.Role{+x, +gs, +b, +s, +cs, +q} Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(St.Work.keeps(St.Role{x, gs, b, s, cs, q}, t, Nil{}, ds, qs, Ss.Here{m, g, e, new, old}), Gc.And(St.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us),
        Gc.And(Ws.Dones(ds, vs, m, new, old, Mk.Regs.next(g)), Gc.And(Ss.Here.tight(x, Ss.Here{m, g, e, new, old}), Ended(ds, m)))))

# WHAT COMES OUT: the next call starts, or the step ends as it has the most calls
def Replied(r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +u: Nat, +z: Nt.Res) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      Hp.Ex(Ss.Here, h => Gc.And(Work.between(St.Role{x, gs, b, s, cs, q}, t, us, ds, vs, qs, h), Gc.Alt(Gc.And({Wk.Len(ds) == Wo.Done.most() : Nat}, {z == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.finish(b)}, [Nt.Wd.nil{}], Ss.Here.state(h), gs) : Nt.Res}),
        Gc.And(Gc.Le(1n+Wk.Len(ds), Wo.Done.most()), {z == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(h), gs) : Nt.Res}))))

# The code
# --------

def End.code(+b: Nat) -> Nt.Ins:
  Rt.Eq(Ma.Low.get(34n), Rt.N(Wo.Done.most()), Rt.Go(Wo.Code.finish(b), [Rt.W(Nt.Wd.nil{})]), Rt.Go(Wo.Code.next(b), []))

def Reply.code(+b: Nat, +pays: Py.Pays) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{5n, Cu.Hook.fn()}), Rt.Reg(Nt.Reg.next()), Ma.Low.get(32n), Rt.L(0n), Exp.most(pays)], Nt.Ins.set{Nt.Reg.next(), Rt.L(2n), Ma.Low.put(33n, Rt.N(0n), Ma.Low.put(34n, Wo.Exp.inc(Ma.Low.get(34n)), End.code(b)))}}

# with so many calls the step ends
def End.run(full: Bool, +b: Nat, +u: Nat, +s: Nt.State, +gs: R.Funs()) -> Nt.Res:
  match full:
    case True{}: Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.finish(b)}, [Nt.Wd.nil{}], s, gs)
    case False{}: Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, s, gs)

def end.does(full: Bool, +b: Nat, +u: Nat, +h: Ss.Here, +gs: R.Funs(), +ls: T.Mem(), +d: Nat, +e: {Nt.State.exp(Ss.Here.state(h), Ma.Low.get(34n), ls) == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>}, +t: {Nt.State.test(Ss.Here.state(h), Nt.Test.eq{}, Ma.Low.get(34n), Rt.N(Wo.Done.most()), ls) == Some{full} : Maybe<&2, Bool>}) ->
  Do.Does(End.code(b), u, ls, Ss.Here.state(h), gs, End.run(full, b, u, Ss.Here.state(h), gs)):
  match full:
    case True{}: Inl{(t, ([Nt.Wd.nil{}], (Sc.exps.one(h, Rt.W(Nt.Wd.nil{}), ls, Nt.Wd.nil{}, Sv.exp.imm(h, Nt.Wd.nil{}, ls)), {==})))}
    case False{}: Inr{(t, (Nil{}, (Sc.exps.nil(h, ls), {==})))}

def low.ticket() -> Ke.Is.low(32n):
  ({==}, ({==}, {==}))

# the words of the cell
def words.exp(+h: Ss.Here, +ls: T.Mem(), +nx: Nt.Wd, +k: U32, +vw: Nt.Wd, +n: U32, +pays: Py.Pays, +e1: {Nt.State.exp(Ss.Here.state(h), Rt.Reg(Nt.Reg.next()), ls) == Some{nx} : Maybe<&2, Nt.Wd>}, +e2: {Nt.State.exp(Ss.Here.state(h), Ma.Low.get(32n), ls) == Some{S.Wd.u32(k)} : Maybe<&2, Nt.Wd>}, +e3: {Nt.State.exp(Ss.Here.state(h), Rt.L(0n), ls) == Some{vw} : Maybe<&2, Nt.Wd>},
  +e4: {Nt.State.exp(Ss.Here.state(h), Exp.most(pays), ls) == Some{S.Wd.u32(n)} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), [Rt.W(Nt.Wd.hdr{5n, Cu.Hook.fn()}), Rt.Reg(Nt.Reg.next()), Ma.Low.get(32n), Rt.L(0n), Exp.most(pays)], ls) == Some{Reply.words(nx, k, vw, n)} : Maybe<&2, T.Mem()>}:
  Sc.exps.con(h, Rt.W(Nt.Wd.hdr{5n, Cu.Hook.fn()}), [Rt.Reg(Nt.Reg.next()), Ma.Low.get(32n), Rt.L(0n), Exp.most(pays)], ls, Nt.Wd.hdr{5n, Cu.Hook.fn()}, [nx, S.Wd.u32(k), vw, S.Wd.u32(n)], Sv.exp.imm(h, Nt.Wd.hdr{5n, Cu.Hook.fn()}, ls),
    Sc.exps.con(h, Rt.Reg(Nt.Reg.next()), [Ma.Low.get(32n), Rt.L(0n), Exp.most(pays)], ls, nx, [S.Wd.u32(k), vw, S.Wd.u32(n)], e1, Sc.exps.con(h, Ma.Low.get(32n), [Rt.L(0n), Exp.most(pays)], ls, S.Wd.u32(k), [vw, S.Wd.u32(n)], e2, Se.two.exps(h, Rt.L(0n), Exp.most(pays), ls, vw, S.Wd.u32(n), e3, e4))))

# from the hook to the test. d: how many calls were done
def reply.does(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +pays: Py.Pays, +gs: R.Funs(), +k: U32, +vw: Nt.Wd, +kw: Nt.Wd, +n: U32, +u: Nat, +zs: Gc.Tree, +d: Nat, +few: Gc.Le(1n+d, Wo.Done.most()),
  +e32: {Nt.Mem.get(m, 32n) == S.Wd.u32(k) : Nt.Wd}, +e34: {Nt.Mem.get(m, 34n) == Nt.Wd.num{d} : Nt.Wd}, +e4: {Nt.State.exp(R.St(m, r, g), Exp.most(pays), [vw, kw]) == Some{S.Wd.u32(n)} : Maybe<&2, Nt.Wd>},
  +ec: {Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, Reply.words(Mk.Regs.next(r), k, vw, n)) == Nt.Made{Ws.Hook.wd(r), R.St(Nt.Mem.put(Reply.words(Mk.Regs.next(r), k, vw, n), m, Gc.Regs.hp(r)), Ke.Up(r, Reply.words(Mk.Regs.next(r), k, vw, n)), g)} : Nt.Made},
  +cl: Cells(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(Mk.Regs.next(r), k, vw, n), zs)) ->
  Do.Does(Reply.code(b, pays), u, [vw, kw], R.St(m, r, g), gs, End.run(Nat.is_eq(1n+d, Wo.Done.most()), b, u, R.St(Reply.mem(m, r, Reply.words(Mk.Regs.next(r), k, vw, n), d), Reply.regs(r, Reply.words(Mk.Regs.next(r), k, vw, n)), g), gs)):
  match cl:
    case Tuple{+k1, Tuple{+hw, +s1}}:
      +ws = {Reply.words(Mk.Regs.next(r), k, vw, n) : T.Mem()}
      +ls = {[vw, kw] : T.Mem()}
      +w = {Ws.Hook.wd(r) : Nt.Wd}
      +l3 = {[vw, kw, w] : T.Mem()}
      +m1 = {Nt.Mem.put(ws, m, Gc.Regs.hp(r)) : T.Mem()}
      +m2 = {Nt.Wds.set(m1, 33n, Nt.Wd.num{0n}) : T.Mem()}
      +m3 = {Reply.mem(m, r, ws, d) : T.Mem()}
      +r1 = {Ke.Up(r, ws) : Gc.Regs}
      +r2 = {Reply.regs(r, ws) : Gc.Regs}
      +new2 = {Ke.New(y, r, new, ws) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, ws) : Ke.Spots()}
      +full = Nat.is_eq(1n+d, Wo.Done.most())
      +h0 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +h1 = {Ss.Here{m1, r1, g, new2, old2} : Ss.Here}
      +h2 = {Ss.Here{m2, r2, g, new2, old2} : Ss.Here}
      +h3 = {Ss.Here{m3, r2, g, new2, old2} : Ss.Here}
      +z = {End.run(full, b, u, R.St(m3, r2, g), gs) : Nt.Res}
      +l0 = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +live = {Hp.next(y, q, max, r1, g, new2, old2, Ke.st.live(y, q, max, a, c, ss, xs, m1, r1, g, new2, old2, s1), w) : Hp.Live(y, q, max, r2, g, new2, old2)}
      +f1 = {Mm.small.fits(1n+d, Wa.small.of(1n+d, 64, few, {==})) : Mm.Fits(1n+d)}
      +ed = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, 34n), Nt.Mem.get(m1, 34n), Nt.Wd.num{d}, Me.get.other(m1, 33n, 34n, Nt.Wd.num{0n}, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m1, 34n), Nt.Mem.get(m, 34n), Nt.Wd.num{d}, Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, l0, ws, 34n, low.done()), e34)) : {Nt.Mem.get(m2, 34n) == Nt.Wd.num{d} : Nt.Wd}}
      +en = {Ke.low.load(y, q, max, a, c, m3, r2, g, new2, old2, in, live, 34n, Nt.Wd.num{1n+d}, low.done(), Me.get.same(m2, 34n, Nt.Wd.num{1n+d}), l3) : R.Num(m3, r2, g, l3, Ma.Low.get(34n), 1n+d)}
      (ws, (w, (R.St(m1, r1, g), (words.exp(h0, ls, Mk.Regs.next(r), k, vw, n, pays, Mg.next.exp(m, r, g, ls), Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, l0, 32n, S.Wd.u32(k), low.ticket(), e32, ls), Mg.loc.zero(h0, vw, [kw]), e4), (ec,
        (w, (Sv.exp.loc(h1, 2n, l3, w, {==}), (%Equal.sym(Nt.State, Nt.State.set(R.St(m1, r1, g), Nt.Reg.next(), w), R.St(m1, r2, g), Hp.set.next(m1, r1, g, w)) : Do.Does(Ma.Low.put(33n, Rt.N(0n), Ma.Low.put(34n, Wo.Exp.inc(Ma.Low.get(34n)), End.code(b))), u, l3, _, gs, z);
          (33n, (Nt.Wd.num{0n}, (R.St(m2, r2, g), ({==}, ({==}, (Ke.low.store(y, q, max, a, c, m1, r2, g, new2, old2, in, live, 33n, Nt.Wd.num{0n}, Ws.low.busy()),
            (34n, (Nt.Wd.num{1n+d}, (R.St(m3, r2, g), ({==}, (Mc.op.two(h2, Nt.Op.add{}, Ma.Low.get(34n), Rt.N(1n), l3, Nt.Wd.num{d}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+d}}, Ke.low.load(y, q, max, a, c, m2, r2, g, new2, old2, in, live, 34n, Nt.Wd.num{d}, low.done(), ed, l3), Sv.exp.imm(h2, Nt.Wd.num{1n}, l3), O.add(d, 1n, f1)),
              (Ke.low.store(y, q, max, a, c, m2, r2, g, new2, old2, in, live, 34n, Nt.Wd.num{1n+d}, low.done()), end.does(full, b, u, h3, gs, l3, 1n+d, en, R.test.of(m3, r2, g, l3, Nt.Test.eq{}, Ma.Low.get(34n), Rt.N(Wo.Done.most()), 1n+d, Wo.Done.most(), full, en, Sv.exp.imm(h3, Nt.Wd.num{Wo.Done.most()}, l3), {==}))))))))))))))))))))))

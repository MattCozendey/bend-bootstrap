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
import ./block_spec.bend as Bs
import ./main_wait.bend as Wa
import ./main_joined.bend as Jd
import ./work_start.bend as Ws
import ../../../../Compiler/Runtime/proofs/gc_zero.bend as Dz

# How many words the call made
# ----------------------------

def Made.words(+k: Nat, +e: Nat, +hp: Nat) -> Nat:
  Nat.add(Nat.sub(hp, e), k)

def made.fits(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +k: Nat, +e: Nat, +sm: St.Small(k)) -> Mm.Fits(Made.words(k, e, Gc.Regs.hp(r))):
  +hp = Gc.Regs.hp(r)
  +s = Nat.sub(hp, e)
  Sg.fits.less(Nat.add(s, k), Nat.add(k, hp), L.lin([s, k, hp], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (K.sub.le(hp, e), Unit{}), {==}), Mm.sum.fits(y, q, max, r, g, new, old, live, k, sm))

def made.exp(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +k: Nat, +e: Nat, +sm: St.Small(k), +ek: {Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}, +ee: {Nt.Mem.get(m, 39n) == Nt.Wd.adr{e} : Nt.Wd}, +le: Gc.Le(e, Gc.Regs.hp(r)), +ls: T.Mem()) ->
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
  Hp.Ex(U32, n => Gc.And({Nt.State.exp(R.St(m, r, g), Exp.most(pays), ls) == Some{S.Wd.u32(n)} : Maybe<&2, Nt.Wd>}, Gc.Le(U32.to_nat(n), Wo.Value.words()))):
  match h:
    case Tuple{Tuple{+k, Tuple{+ek, +sm}}, Tuple{+e, Tuple{+ee, +le}}}:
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
      +fp = {Mm.pick.fits(Nat.is_lt(x, top), x, top, Sg.fits.less(x, w, Mm.halves.le(n, w), fw), value.fits()) : Mm.Fits(p)}
      (U32.from_nat(p), (Mc.op.two(hh, Nt.Op.u32_of_num{}, Ma.Exp.least(Ma.Exp.halves(n, Wo.Exp.made()), top), Rt.W(Nt.Wd.none{}), ls, Nt.Wd.num{p}, Nt.Wd.none{}, Some{S.Wd.u32(U32.from_nat(p))}, ep, Sv.exp.imm(hh, Nt.Wd.none{}, ls),
        num.run(p, fp)),
        (%Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, Hf.nat.back(p, fp)) : Gc.Le(_, top); Mm.pick.few(Nat.is_lt(x, top), x, top, {==}))))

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

# so many calls are done, and so many collections there were
def Ended(+ds: List<&2, Th.Call>, +m: T.Mem()) -> Data:
  Gc.And(Gc.And({Nt.Mem.get(m, 34n) == Nt.Wd.num{Wk.Len(ds)} : Nt.Wd}, Gc.Le(Wk.Len(ds), Wo.Done.most())), Hp.Ex(Nat, j => Gc.And({Nt.Mem.get(m, 35n) == Nt.Wd.num{j} : Nt.Wd}, Gc.Lt(j, Wo.Turns.most()))))

def ended.of(+ds: List<&2, Th.Call>, +k: U32, +o: Pa.Offer, +m: T.Mem(), +n: T.Mem(), +e34: {Nt.Mem.get(n, 34n) == Nt.Wd.num{1n+Wk.Len(ds)} : Nt.Wd}, +e35: Wk.Same(m, n, 35n), h: Wk.Steps(ds, m)) -> Ended(Con{Th.Call{k, o}, ds}, n):
  match h:
    case Tuple{Tuple{_, few}, Tuple{+j, Tuple{t, sm}}}: ((e34, K.lt.le(Wk.Len(ds), Wo.Done.most(), few)), (j, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 35n), Nt.Mem.get(m, 35n), Nt.Wd.num{j}, e35, t), sm)))

# NO CALL RUNS, between two calls of a step. ds: those that are done, with the values vs
def Work.between(r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), h: Ss.Here) -> Data:
  match r h:
    case St.Role{+x, +gs, +b, +s, +cs, +q} Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(St.Work.keeps(St.Role{x, gs, b, s, cs, q}, t, Nil{}, ds, qs, Ss.Here{m, g, e, new, old}), Gc.And(St.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us),
        Gc.And(Ws.Dones(ds, vs, m, new, old, Mk.Regs.next(g)), Gc.And(Ss.Here.tight(x, Ss.Here{m, g, e, new, old}), Gc.And(Ended(ds, m), St.Work.talk(t))))))

# WHAT COMES OUT: the next call starts, or the step ends as it has the most calls
def Replied(r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +u: Nat, +z: Nt.Res) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      Hp.Ex(Ss.Here, h => Gc.And(Work.between(St.Role{x, gs, b, s, cs, q}, t, us, ds, vs, qs, h), Gc.Alt(Gc.And({Wk.Len(ds) == Wo.Done.most() : Nat}, {z == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.finish(b)}, [Nt.Wd.nil{}], Ss.Here.state(h), gs) : Nt.Res}),
        Gc.And(Gc.Le(1n+Wk.Len(ds), Wo.Done.most()), {z == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(h), gs) : Nt.Res}))))

# with p steps: none is too few, and the first one comes to it
def Stepped(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), p: Nat, +z: Nt.Res) -> Data:
  match p:
    case 0n: {z == Nt.Res.more{} : Nt.Res}
    case 1n+u: Replied(r, t, us, ds, vs, qs, u, z)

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

# For the relation
# ----------------

# v is what the call of us at the ticket k comes to; none: there is no value
def Answer.fine(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, v: Maybe<&2, Fl.Val>) -> Data:
  match v:
    case None{}: Unit
    case Some{+u}: Gc.And(Ss.T(Fl.Val.is_term(u)), Hp.Ex(Nat, n => St.Jobs.at(cs, bs, us, k, n, Ss.Give.call(u, [St.Hook.frame()]))))

def dones.con(v: Maybe<&2, Fl.Val>, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, a: Answer.fine(cs, bs, us, k, v), h: St.Dones.fine(ds, vs, cs, bs, us)) -> St.Dones.fine(Con{Th.Call{k, o}, ds}, Con{v, vs}, cs, bs, us):
  match v a:
    case None{} _: h
    case Some{_} a: (a, h)

def replied.of(full: Bool, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +u: Nat, +h: Ss.Here, +few: Gc.Le(1n+Wk.Len(ds), Wo.Done.most()), +e: {Nat.is_eq(1n+Wk.Len(ds), Wo.Done.most()) == full : Bool},
  +w: Work.between(St.Role{x, gs, b, s, cs, q}, t, us, Con{Th.Call{k, o}, ds}, vs, qs, h)) -> Replied(St.Role{x, gs, b, s, cs, q}, t, us, Con{Th.Call{k, o}, ds}, vs, qs, u, End.run(full, b, u, Ss.Here.state(h), gs)):
  match full:
    case True{}: (h, (w, Inl{(K.eq.nat(1n+Wk.Len(ds), Wo.Done.most(), e), {==})}))
    case False{}: (h, (w, Inr{(Mg.less.next(1n+Wk.Len(ds), Wo.Done.most(), few, e), {==})}))

def Got(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem(), +zs: Gc.Tree) -> Data:
  Gc.And({Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, ws) == Nt.Made{Ws.Hook.wd(r), R.St(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.Up(r, ws), g)} : Nt.Made}, Cells(y, q, max, a, c, ss, xs, m, r, g, new, old, ws, zs))

def got.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +nx: Nt.Wd, +k: U32, +vw: Nt.Wd, +n: U32, +zs: Gc.Tree,
  h: Gc.And(Ah.Cell.made(y, q, max, m, r, g, new, old, Nt.Cell.frame{}, Reply.words(nx, k, vw, n), zs), Ke.Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(Reply.words(nx, k, vw, n), m, Gc.Regs.hp(r)), Ke.Up(r, Reply.words(nx, k, vw, n)), g, Ke.New(y, r, new, Reply.words(nx, k, vw, n)), Ke.Old(y, r, old, Reply.words(nx, k, vw, n))))) ->
  Got(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(nx, k, vw, n), zs):
  ((e, (_, (k1, w))), s) = h
  (e, (k1, (w, s)))

def regs.hp(r: Gc.Regs, +ws: T.Mem(), h: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.lim(r))) -> Gc.Le(Gc.Regs.hp(Reply.regs(r, ws)), Hp.Regs.lim(Reply.regs(r, ws))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def regs.next(r: Gc.Regs, +ws: T.Mem()) -> {Mk.Regs.next(Reply.regs(r, ws)) == Ws.Hook.wd(r) : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

# what the helper has after the cell
def between.keeps(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +sp: Wk.Steps(ds, m), mk: Wk.Makes(m, r), +room: Gc.Le(5n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +tk: St.Work.talk(t),
  +v: Maybe<&2, Fl.Val>, +av: Answer.fine(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), +vw: Nt.Wd, +tr: Gc.Tree, +dt: St.Dones.tree(ds, vs, tr), +n: U32, +nl: Gc.Le(U32.to_nat(n), Wo.Value.words()), af: After(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(Mk.Regs.next(r), k, vw, n), Reply.trees(tr, k, St.Done.tree(v), n), Wk.Len(ds))) ->
  St.Work.keeps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, Nil{}, Con{Th.Call{k, o}, ds}, qs, Ss.Here{Reply.mem(m, r, Reply.words(Mk.Regs.next(r), k, vw, n), Wk.Len(ds)), Reply.regs(r, Reply.words(Mk.Regs.next(r), k, vw, n)), g, Ke.New(y, r, new, Reply.words(Mk.Regs.next(r), k, vw, n)), Ke.Old(y, r, old, Reply.words(Mk.Regs.next(r), k, vw, n))}):
  match mk af:
    case Tuple{Tuple{+mk0, Tuple{+e38, +sm}}, _} Tuple{+s3, Tuple{+kp, +hw}}:
      +ws = {Reply.words(Mk.Regs.next(r), k, vw, n) : T.Mem()}
      +d = Wk.Len(ds)
      +m3 = {Reply.mem(m, r, ws, d) : T.Mem()}
      +r2 = {Reply.regs(r, ws) : Gc.Regs}
      +new2 = {Ke.New(y, r, new, ws) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, ws) : Ke.Spots()}
      +m2 = {Nt.Wds.set(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n}) : T.Mem()}
      +ct = {St.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{tr, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(k)}, Re.Pair.trees(St.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}) : Gc.Tree}
      +e33 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, 33n), Nt.Mem.get(m2, 33n), Nt.Wd.num{0n}, Me.get.other(m2, 34n, 33n, Nt.Wd.num{1n+d}, {==}), Me.get.same(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n})) : {Nt.Mem.get(m3, 33n) == Nt.Wd.num{0n} : Nt.Wd}}
      (Unit{}, (ss, ((xs, Ke.st.table(y, q, max, a, c, ss, xs, m3, r2, g, new2, old2, s3)), (has.done(t, cs, k, o, ds, qs, ss, m, m3, e33, reply.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, d, 36n, ({==}, ({==}, {==})), {==}, {==}), reply.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, d, 37n, ({==}, ({==}, {==})), {==}, {==}), has),
        Ke.st.floor(y, q, max, a, c, ss, xs, m3, r2, g, new2, old2, s3)))))

# state.bend names the word of a number in block_spec.bend
def wd.same(k: U32) -> {S.Wd.u32(k) == Bs.Wd.u32(k) : Nt.Wd}:
  match k:
    case U32{_}: {==}

def Kept.with(+tr: Gc.Tree, +vt: Gc.Tree, +a: Nt.Wd, +b: Nt.Wd) -> Gc.Tree:
  St.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{tr, Gc.Tree.con{Gc.Tree.leaf{a}, Re.Pair.trees(vt, Gc.Tree.leaf{b})}})

def kept.same(+k: U32, +n: U32, +tr: Gc.Tree, +vt: Gc.Tree) -> {Kept.with(tr, vt, S.Wd.u32(k), S.Wd.u32(n)) == Kept.with(tr, vt, Bs.Wd.u32(k), Bs.Wd.u32(n)) : Gc.Tree}:
  %wd.same(k) : {Kept.with(tr, vt, S.Wd.u32(k), S.Wd.u32(n)) == Kept.with(tr, vt, _, Bs.Wd.u32(n)) : Gc.Tree}
  %wd.same(n) : {Kept.with(tr, vt, S.Wd.u32(k), S.Wd.u32(n)) == Kept.with(tr, vt, S.Wd.u32(k), _) : Gc.Tree}
  {==}

def dones.tree(+k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +v: Maybe<&2, Fl.Val>, +vs: List<&2, Maybe<&2, Fl.Val>>, +tr: Gc.Tree, +n: U32, +nl: Gc.Le(U32.to_nat(n), Wo.Value.words()), +dt: St.Dones.tree(ds, vs, tr)) ->
  St.Dones.tree(Con{Th.Call{k, o}, ds}, Con{v, vs}, St.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{tr, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(k)}, Re.Pair.trees(St.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}})):
  (tr, (n, (kept.same(k, n, tr, St.Done.tree(v)), (nl, dt))))

def between.dones(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +sp: Wk.Steps(ds, m), mk: Wk.Makes(m, r), +room: Gc.Le(5n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +tk: St.Work.talk(t),
  +v: Maybe<&2, Fl.Val>, +av: Answer.fine(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), +vw: Nt.Wd, +tr: Gc.Tree, +dt: St.Dones.tree(ds, vs, tr), +n: U32, +nl: Gc.Le(U32.to_nat(n), Wo.Value.words()), af: After(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(Mk.Regs.next(r), k, vw, n), Reply.trees(tr, k, St.Done.tree(v), n), Wk.Len(ds))) ->
  Ws.Dones(Con{Th.Call{k, o}, ds}, Con{v, vs}, Reply.mem(m, r, Reply.words(Mk.Regs.next(r), k, vw, n), Wk.Len(ds)), Ke.New(y, r, new, Reply.words(Mk.Regs.next(r), k, vw, n)), Ke.Old(y, r, old, Reply.words(Mk.Regs.next(r), k, vw, n)), Mk.Regs.next(Reply.regs(r, Reply.words(Mk.Regs.next(r), k, vw, n)))):
  match mk af:
    case Tuple{Tuple{+mk0, Tuple{+e38, +sm}}, _} Tuple{+s3, Tuple{+kp, +hw}}:
      +ws = {Reply.words(Mk.Regs.next(r), k, vw, n) : T.Mem()}
      +d = Wk.Len(ds)
      +m3 = {Reply.mem(m, r, ws, d) : T.Mem()}
      +r2 = {Reply.regs(r, ws) : Gc.Regs}
      +new2 = {Ke.New(y, r, new, ws) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, ws) : Ke.Spots()}
      +m2 = {Nt.Wds.set(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n}) : T.Mem()}
      +ct = {St.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{tr, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(k)}, Re.Pair.trees(St.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}) : Gc.Tree}
      +e33 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, 33n), Nt.Mem.get(m2, 33n), Nt.Wd.num{0n}, Me.get.other(m2, 34n, 33n, Nt.Wd.num{1n+d}, {==}), Me.get.same(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n})) : {Nt.Mem.get(m3, 33n) == Nt.Wd.num{0n} : Nt.Wd}}
      +one = {dones.tree(k, o, ds, v, vs, tr, n, nl, dt) : St.Dones.tree(Con{Th.Call{k, o}, ds}, Con{v, vs}, ct)}
      +two = {(%Equal.sym(Nt.Wd, Mk.Regs.next(r2), Ws.Hook.wd(r), regs.next(r, ws)) : Ah.Holds(ct, m3, new2, old2, _); hw) : Ah.Holds(ct, m3, new2, old2, Mk.Regs.next(r2))}
      (ct, (one, two))

def between.tight(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +sp: Wk.Steps(ds, m), mk: Wk.Makes(m, r), +room: Gc.Le(5n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +tk: St.Work.talk(t),
  +v: Maybe<&2, Fl.Val>, +av: Answer.fine(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), +vw: Nt.Wd, +tr: Gc.Tree, +dt: St.Dones.tree(ds, vs, tr), +n: U32, +nl: Gc.Le(U32.to_nat(n), Wo.Value.words()), af: After(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(Mk.Regs.next(r), k, vw, n), Reply.trees(tr, k, St.Done.tree(v), n), Wk.Len(ds))) ->
  Ss.Here.tight(Ss.Fix{y, q, max, bl, ps}, Ss.Here{Reply.mem(m, r, Reply.words(Mk.Regs.next(r), k, vw, n), Wk.Len(ds)), Reply.regs(r, Reply.words(Mk.Regs.next(r), k, vw, n)), g, Ke.New(y, r, new, Reply.words(Mk.Regs.next(r), k, vw, n)), Ke.Old(y, r, old, Reply.words(Mk.Regs.next(r), k, vw, n))}):
  match mk af:
    case Tuple{Tuple{+mk0, Tuple{+e38, +sm}}, _} Tuple{+s3, Tuple{+kp, +hw}}:
      +ws = {Reply.words(Mk.Regs.next(r), k, vw, n) : T.Mem()}
      +d = Wk.Len(ds)
      +m3 = {Reply.mem(m, r, ws, d) : T.Mem()}
      +r2 = {Reply.regs(r, ws) : Gc.Regs}
      +new2 = {Ke.New(y, r, new, ws) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, ws) : Ke.Spots()}
      +m2 = {Nt.Wds.set(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n}) : T.Mem()}
      +ct = {St.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{tr, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(k)}, Re.Pair.trees(St.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}) : Gc.Tree}
      +e33 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, 33n), Nt.Mem.get(m2, 33n), Nt.Wd.num{0n}, Me.get.other(m2, 34n, 33n, Nt.Wd.num{1n+d}, {==}), Me.get.same(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n})) : {Nt.Mem.get(m3, 33n) == Nt.Wd.num{0n} : Nt.Wd}}
      (Mg.here.live(y, q, max, bl, ps, a, c, ss, xs, m3, r2, g, new2, old2, s3), En.room.of(r2, 0n, regs.hp(r, ws, room)))

def between.ended(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +sp: Wk.Steps(ds, m), mk: Wk.Makes(m, r), +room: Gc.Le(5n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +tk: St.Work.talk(t),
  +v: Maybe<&2, Fl.Val>, +av: Answer.fine(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), +vw: Nt.Wd, +tr: Gc.Tree, +dt: St.Dones.tree(ds, vs, tr), +n: U32, +nl: Gc.Le(U32.to_nat(n), Wo.Value.words()), af: After(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(Mk.Regs.next(r), k, vw, n), Reply.trees(tr, k, St.Done.tree(v), n), Wk.Len(ds))) ->
  Ended(Con{Th.Call{k, o}, ds}, Reply.mem(m, r, Reply.words(Mk.Regs.next(r), k, vw, n), Wk.Len(ds))):
  match mk af:
    case Tuple{Tuple{+mk0, Tuple{+e38, +sm}}, _} Tuple{+s3, Tuple{+kp, +hw}}:
      +ws = {Reply.words(Mk.Regs.next(r), k, vw, n) : T.Mem()}
      +d = Wk.Len(ds)
      +m3 = {Reply.mem(m, r, ws, d) : T.Mem()}
      +r2 = {Reply.regs(r, ws) : Gc.Regs}
      +new2 = {Ke.New(y, r, new, ws) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, ws) : Ke.Spots()}
      +m2 = {Nt.Wds.set(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n}) : T.Mem()}
      +ct = {St.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{tr, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(k)}, Re.Pair.trees(St.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}) : Gc.Tree}
      +e33 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, 33n), Nt.Mem.get(m2, 33n), Nt.Wd.num{0n}, Me.get.other(m2, 34n, 33n, Nt.Wd.num{1n+d}, {==}), Me.get.same(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), 33n, Nt.Wd.num{0n})) : {Nt.Mem.get(m3, 33n) == Nt.Wd.num{0n} : Nt.Wd}}
      ended.of(ds, k, o, m, m3, Me.get.same(m2, 34n, Nt.Wd.num{1n+d}), reply.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, d, 35n, ({==}, ({==}, {==})), {==}, {==}), sp)

def between.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +sp: Wk.Steps(ds, m), +mk: Wk.Makes(m, r), +room: Gc.Le(5n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +tk: St.Work.talk(t),
  +v: Maybe<&2, Fl.Val>, +av: Answer.fine(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), +vw: Nt.Wd, +tr: Gc.Tree, +dt: St.Dones.tree(ds, vs, tr), +n: U32, +nl: Gc.Le(U32.to_nat(n), Wo.Value.words()), +af: After(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(Mk.Regs.next(r), k, vw, n), Reply.trees(tr, k, St.Done.tree(v), n), Wk.Len(ds))) ->
  Work.between(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, Ss.Here{Reply.mem(m, r, Reply.words(Mk.Regs.next(r), k, vw, n), Wk.Len(ds)), Reply.regs(r, Reply.words(Mk.Regs.next(r), k, vw, n)), g, Ke.New(y, r, new, Reply.words(Mk.Regs.next(r), k, vw, n)), Ke.Old(y, r, old, Reply.words(Mk.Regs.next(r), k, vw, n))}):
  (between.keeps(y, q, max, bl, ps, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, live, has, fd, sp, mk, room, tk, v, av, vw, tr, dt, n, nl, af), (dones.con(v, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, o, ds, vs, av, fd), (between.dones(y, q, max, bl, ps, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, live, has, fd, sp, mk, room, tk, v, av, vw, tr, dt, n, nl, af), (between.tight(y, q, max, bl, ps, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, live, has, fd, sp, mk, room, tk, v, av, vw, tr, dt, n, nl, af), (between.ended(y, q, max, bl, ps, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, live, has, fd, sp, mk, room, tk, v, av, vw, tr, dt, n, nl, af), tk)))))

# with the cell. tr: the tree of the calls that were done
def reply.end(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +sp: Wk.Steps(ds, m), +mk: Wk.Makes(m, r), +room: Gc.Le(5n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +tk: St.Work.talk(t),
  +v: Maybe<&2, Fl.Val>, +av: Answer.fine(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), +vw: Nt.Wd, +kw: Nt.Wd, +p: Nat, +tr: Gc.Tree, +dt: St.Dones.tree(ds, vs, tr), +n: U32, +nl: Gc.Le(U32.to_nat(n), Wo.Value.words()), +en: {Nt.State.exp(R.St(m, r, g), Exp.most(pays), [vw, kw]) == Some{S.Wd.u32(n)} : Maybe<&2, Nt.Wd>}, +e34: {Nt.Mem.get(m, 34n) == Nt.Wd.num{Wk.Len(ds)} : Nt.Wd}, +few: Gc.Le(1n+Wk.Len(ds), Wo.Done.most()), +live: Hp.Live(y, q, max, r, g, new, old),
  got: Got(y, q, max, a, c, ss, xs, m, r, g, new, old, Reply.words(Mk.Regs.next(r), k, vw, n), Reply.trees(tr, k, St.Done.tree(v), n))) ->
  Stepped(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, p, Gc.Fn.run(p, Cu.Hook.fn(), [vw, kw], R.St(m, r, g), gs)):
  match p got:
    case 0n Tuple{+ec, +cl}:
      +zs = {Reply.trees(tr, k, St.Done.tree(v), n) : Gc.Tree}
      +d = Wk.Len(ds)
      +full = Nat.is_eq(1n+d, Wo.Done.most())
      +ws = {Reply.words(Mk.Regs.next(r), k, vw, n) : T.Mem()}
      +z = {End.run(full, b, 0n, R.St(Reply.mem(m, r, ws, d), Reply.regs(r, ws), g), gs) : Nt.Res}
      Equal.trans(Nt.Res, Gc.Fn.run(0n, Cu.Hook.fn(), [vw, kw], R.St(m, r, g), gs), Nt.Ins.run(0n, Reply.code(b, pays), [vw, kw], R.St(m, r, g), gs), Nt.Res.more{},
        En.fun.room(0n, 4n, Cu.Hook.fn(), 2n, Reply.code(b, pays), [vw, kw], {==}, m, r, g, gs, found, Mm.sum.fits(y, q, max, r, g, new, old, live, 5n, Wa.small.of(5n, 5, {==}, {==})), room),
        Dz.zero(Reply.code(b, pays), 0n, [vw, kw], R.St(m, r, g), gs, z, {==}, reply.does(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, pays, gs, k, vw, kw, n, 0n, zs, d, few, has.ticket(t, cs, k, o, ds, qs, ss, m, has), e34, en, ec, cl)))
    case 1n+(+u) Tuple{+ec, +cl}:
      +ws = {Reply.words(Mk.Regs.next(r), k, vw, n) : T.Mem()}
      +zs = {Reply.trees(tr, k, St.Done.tree(v), n) : Gc.Tree}
      +d = Wk.Len(ds)
      +full = Nat.is_eq(1n+d, Wo.Done.most())
      +h3 = {Ss.Here{Reply.mem(m, r, ws, d), Reply.regs(r, ws), g, Ke.New(y, r, new, ws), Ke.Old(y, r, old, ws)} : Ss.Here}
      +z = {End.run(full, b, u, Ss.Here.state(h3), gs) : Nt.Res}
      +does = {reply.does(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, pays, gs, k, vw, kw, n, u, zs, d, few, has.ticket(t, cs, k, o, ds, qs, ss, m, has), e34, en, ec, cl) : Do.Does(Reply.code(b, pays), u, [vw, kw], R.St(m, r, g), gs, z)}
      +run = {Equal.trans(Nt.Res, Gc.Fn.run(1n+u, Cu.Hook.fn(), [vw, kw], R.St(m, r, g), gs), Nt.Ins.run(1n+u, Reply.code(b, pays), [vw, kw], R.St(m, r, g), gs), z,
        En.fun.room(1n+u, 4n, Cu.Hook.fn(), 2n, Reply.code(b, pays), [vw, kw], {==}, m, r, g, gs, found, Mm.sum.fits(y, q, max, r, g, new, old, live, 5n, Wa.small.of(5n, 5, {==}, {==})), room), Do.does.ok(Reply.code(b, pays), u, [vw, kw], R.St(m, r, g), gs, z, does)) : {Gc.Fn.run(1n+u, Cu.Hook.fn(), [vw, kw], R.St(m, r, g), gs) == z : Nt.Res}}
      %Equal.sym(Nt.Res, Gc.Fn.run(1n+u, Cu.Hook.fn(), [vw, kw], R.St(m, r, g), gs), z, run) : Replied(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, u, _)
      replied.of(full, Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg, t, us, k, o, ds, Con{v, vs}, qs, u, h3, few, {==},
        between.of(y, q, max, bl, ps, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, live, has, fd, sp, mk, room, tk, v, av, vw, tr, dt, n, nl, after.of(y, q, max, a, c, in, ss, xs, m, r, g, new, old, ws, zs, d, cl)))

# FACT b: the hook of a helper gets the word vw of the value v, in one step. p: the steps
def reply.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +sp: Wk.Steps(ds, m), +mk: Wk.Makes(m, r), +room: Gc.Le(5n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +tk: St.Work.talk(t),
  +v: Maybe<&2, Fl.Val>, +av: Answer.fine(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), +vw: Nt.Wd, +kw: Nt.Wd, +hv: Ah.Holds(St.Done.tree(v), m, new, old, vw), +p: Nat, dn: Ws.Dones(ds, vs, m, new, old, Mk.Regs.next(r)), mo: Hp.Ex(U32, n => Gc.And({Nt.State.exp(R.St(m, r, g), Exp.most(pays), [vw, kw]) == Some{S.Wd.u32(n)} : Maybe<&2, Nt.Wd>}, Gc.Le(U32.to_nat(n), Wo.Value.words()))), steps: Wk.Steps(ds, m)) ->
  Stepped(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, p, Gc.Fn.run(p, Cu.Hook.fn(), [vw, kw], R.St(m, r, g), gs)):
  match dn mo steps:
    case Tuple{+tr, Tuple{+dt, +hn}} Tuple{+n, Tuple{+en, +nl}} Tuple{Tuple{+e34, +few}, _}:
      +x = {Ss.Fix{y, q, max, bl, ps} : Ss.Fix}
      +d = Wk.Len(ds)
      +nx = Mk.Regs.next(r)
      +ws = {Reply.words(nx, k, vw, n) : T.Mem()}
      +zs = {Reply.trees(tr, k, St.Done.tree(v), n) : Gc.Tree}
      +full = Nat.is_eq(1n+d, Wo.Done.most())
      +m3 = {Reply.mem(m, r, ws, d) : T.Mem()}
      +r2 = {Reply.regs(r, ws) : Gc.Regs}
      +new2 = {Ke.New(y, r, new, ws) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, ws) : Ke.Spots()}
      +h3 = {Ss.Here{m3, r2, g, new2, old2} : Ss.Here}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +cm = {Ke.cell.stand(y, Mg.fix.layout(y, q, max, bl, ps, fine), q, max, a, c, ss, xs, m, r, g, new, old, in, h, Nt.Cell.frame{}, ws, zs, (Inl{({==}, {==})}, (hn, (u32.leaf(k, m, new, old), (hv, (u32.leaf(n, m, new, old), Unit{}))))), ({==}, ({==}, {==})), room) :
        Gc.And(Ah.Cell.made(y, q, max, m, r, g, new, old, Nt.Cell.frame{}, ws, zs), Ke.Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.Up(r, ws), g, new2, old2))}
      reply.end(y, q, max, bl, ps, gs, b, pays, found, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, h, has, fd, sp, mk, room, tk, v, av, vw, kw, p, tr, dt, n, nl, en, e34, K.lt.le(Wk.Len(ds), Wo.Done.most(), few), live, got.of(y, q, max, a, c, ss, xs, m, r, g, new, old, nx, k, vw, n, zs, cm))

# the two words of the hook
def reply.holds(x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), h: Ss.Here, fine: Ss.Fix.fine(x), in: Mr.Slots.fine(x, sl), w: Ws.Work.holds(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, h), room: Ss.Here.room(h, 5n),
  +v: Maybe<&2, Fl.Val>, av: Answer.fine(cs, Ss.Fix.bs(x), us, k, v), +vw: Nt.Wd, +kw: Nt.Wd, hv: Ss.Here.holds(h, St.Done.tree(v), vw), +p: Nat) -> Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, p, Gc.Fn.run(p, Cu.Hook.fn(), [vw, kw], Ss.Here.state(h), gs)):
  match x sl h fine in w room av hv:
    case Ss.Fix{+y, +q, +max, +bl, +ps} Sl2.Slots{+a, +c} Ss.Here{+m, +r, +g, +new, +old} +fine +in Tuple{Tuple{+md, Tuple{+ss, Tuple{Tuple{+xs, +tb}, Tuple{+has, +fo}}}}, Tuple{+fd, Tuple{+dn, Tuple{Tuple{+live, _}, Tuple{Tuple{+s1, Tuple{+s2, +ba}}, +tk}}}}} +room +av +hv:
      +st = {Mr.stand.of(y, q, max, bl, ps, a, c, ss, xs, m, r, g, new, old, live, tb, fo) : Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old)}
      reply.at(y, q, max, bl, ps, fine, gs, b, pays, found, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, st, has, fd, (s1, s2), (md, ba), En.room.to(r, 5n, room), tk, v, av, vw, kw, hv, p, dn, most.exp(y, q, max, a, c, m, r, g, new, old, in, Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, st), pays, [vw, kw], (md, ba)), (s1, s2))

# FACT b, after a call that could not be read (the first way of Started)
def reply.none(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +w: Ws.Work.holds(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, h), +room: Ss.Here.room(h, 5n), +p: Nat) ->
  Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{None{}, vs}, qs, p, Ws.Runs.res(St.Role{x, gs, b, sl, cs, pg}, p, Ss.Go.jump{Cu.Hook.fn()}, [Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.nil{}], h)):
  reply.holds(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, h, fine, in, w, room, None{}, Unit{}, Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.nil{}, Sp.leaf.here(h, Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, {==}), p)

# what Work.runs has beside the place of the call
def holds.runs(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, w: St.Work.runs(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, c, ds, vs, qs, go, ws, h)) -> Ws.Work.holds(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, h):
  match w:
    case Tuple{a, Tuple{Tuple{_, f}, Tuple{n, Tuple{Tuple{_, Tuple{tight, _}}, Tuple{cn, tk}}}}}: (a, (f, (n, (tight, (cn, tk)))))

def reply.two(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +go: Ss.Go, +ws: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl),
  +w: Ws.Work.holds(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, Ss.Here{m, r, g, new, old}), +room: Ss.Here.room(Ss.Here{m, r, g, new, old}, 5n), +v: Maybe<&2, Fl.Val>, +kt: Gc.Tree, +av: Answer.fine(cs, Ss.Fix.bs(x), us, k, v), +names: {Ss.Go.fn(go) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, +p: Nat,
  at: Hp.Ex(Nt.Wd, a => Hp.Ex(Nt.Wd, b1 => Gc.And({ws == [a, b1] : T.Mem()}, Gc.And(Ah.Holds(St.Done.tree(v), m, new, old, a), Ah.Holds(kt, m, new, old, b1)))))) -> Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, p, Ss.Go.run(p, go, ws, R.St(m, r, g), gs)):
  match at:
    case Tuple{+vw, Tuple{+kw, Tuple{e, Tuple{+hv, _}}}}:
      %Equal.sym(T.Mem(), ws, [vw, kw], e) : Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, p, Ss.Go.run(p, go, _, R.St(m, r, g), gs))
      %Equal.sym(Nt.Res, Ss.Go.run(p, go, [vw, kw], R.St(m, r, g), gs), Gc.Fn.run(p, Cu.Hook.fn(), [vw, kw], R.St(m, r, g), gs), Sb.go.run.of(go, p, Cu.Hook.fn(), names, 2n, Do.Fun.body(Wo.Fun.reply(b, pays)), [vw, kw], R.St(m, r, g), gs, found, {==})) :
        Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, p, _)
      reply.holds(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, Ss.Here{m, r, g, new, old}, fine, in, w, room, v, av, vw, kw, hv, p)

def reply.words(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +go: Ss.Go, +ws: T.Mem(), h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), w: Ws.Work.holds(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, h), room: Ss.Here.room(h, 5n),
  +v: Maybe<&2, Fl.Val>, +kt: Gc.Tree, +av: Answer.fine(cs, Ss.Fix.bs(x), us, k, v), +names: {Ss.Go.fn(go) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, all: Ss.Here.all(h, Re.Pair.trees(St.Done.tree(v), kt), ws), +p: Nat) -> Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{v, vs}, qs, p, Ss.Go.run(p, go, ws, Ss.Here.state(h), gs)):
  match h w room all:
    case Ss.Here{+m, +r, +g, +new, +old} +w +room +all: reply.two(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, go, ws, m, r, g, new, old, fine, in, w, room, v, kt, av, names, p, Jd.two.of(ws, St.Done.tree(v), kt, m, new, old, all))

def reply.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl),
  +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +room: Ss.Here.room(h, 5n), +p: Nat, +i: Nat, +wh: Ws.Work.holds(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, h), w: St.Work.runs(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, go, ws, h)) ->
  Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{Some{v}, vs}, qs, p, Ws.Runs.res(St.Role{x, gs, b, sl, cs, pg}, p, go, ws, h)):
  match w:
    case Tuple{_, Tuple{Tuple{+job, _}, Tuple{_, Tuple{Tuple{Tuple{+names, _}, Tuple{_, Tuple{+all, _}}}, _}}}}:
      reply.words(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, go, ws, h, fine, in, wh, room, Some{v}, Re.Frames.tree([St.Hook.frame()]), (term, (i, job)), names, all, p)

# FACT b, after a call that gave the value v: that it is a term is a premise here
def reply(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl),
  +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +i: Nat, +w: St.Work.runs(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, go, ws, h), +room: Ss.Here.room(h, 5n), +p: Nat) ->
  Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{Some{v}, vs}, qs, p, Ws.Runs.res(St.Role{x, gs, b, sl, cs, pg}, p, go, ws, h)):
  reply.of(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, go, ws, h, fine, in, v, term, room, p, i, holds.runs(x, gs, b, sl, cs, pg, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, go, ws, h, w), w)

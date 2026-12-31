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

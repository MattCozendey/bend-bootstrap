# A turn of the kinds plain and arrays
# ====================================
#
# Run.law of ./lanes_inside_step.bend for the kinds that change no mark (Mute of ./lanes_inside_mute.bend), from the three laws of ./lanes_inside_ahead.bend: the lane is on one of the three ways, and one turn of the machine takes it one step on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_went.bend as We
import ./lanes_steps.bend as Ts
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_quits_saves.bend as Qs
import ./lanes_lane_vars.bend as Lv
import ./lanes_turn_last.bend as Lg
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_on.bend as On
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_busy.bend as Bu
import ./lanes_bulk.bend as Bk
import ./lanes_stay_kind.bend as Sk
import ./lanes_inside_step.bend as St
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_moves.bend as Mv
import ./lanes_inside_after.bend as Af
import ./lanes_inside_run.bend as Ru

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# What the state before the pass gives
# ------------------------------------

def pre(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +hl: Gc.Le(1n+l, 64n), +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +la: Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(us)), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}), +dq: {L.Deed.of(Gr.U(l), Me.St{vs, bs}) == q0 : L.Deed}, +mu: Mu.Mute(q0), +tk: Gc.And(Gc.And(S.Records.at(es, cs), Ah.Space.is(l, cs, s)), Cl.Told(g, e, S.Said.ids(N.All.said(a)), l, own, es, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)))),
  +fw: Gc.Le(U32.to_nat(Ts.D(vs, G.Fc())), 8n)) -> Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s):
  (_, (_, (+kn, _))) = wk
  (+kw, _) = kn
  +ln = {Lv.Known.len(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, kw) : {List.length(&2, U32, vs) == 88n : Nat}}
  (((hl, Qs.room(d, N.Prog.two(g), wd, C.St.bs(us), ft)), (Bf.cut(vs, ln), ((la, Rn.ready(l, N.Prog.two(g), vs, bs, C.St.bs(us), la)), ((Ru.has(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, N.Prog.two(g), bs, C.St.bs(us), wk, la), ln), (dq, mu))))), ((fw, bo), (ft, tk)))

# The way to a call
# -----------------

def by.comes.hyps(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +j: Nat, +k: Nt.Wd, +y: S.Cpu, +t: Mm.Buffers, +e1: {l == 0n : Nat}, +e2: {own == None{} : Maybe<&2, S.Own>}, +e3: {es == Nil{} : Es()}, +e4: {i == N.Far.to{j} : N.Far}, h: Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), Gc.And(Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(l, N.Prog.two(g), bs)), Gc.And(Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs))), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g), cs, s))))))) -> Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}, s), Gc.And(Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs)), Gc.And(Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs))), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), cs, s)))))):
  %e1 : Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, _, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}, s), Gc.And(Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(_, N.Prog.two(g), bs)), Gc.And(Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(_, N.Prog.two(g), bs))), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(_, N.Prog.two(g), bs)), N.Prog.two(g), cs, s))))))
  %e2 : Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, xs, ys, _, c, Nil{}), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{j}, cs, xs, ys, _, c, Nil{}, s), Gc.And(Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(l, N.Prog.two(g), bs)), Gc.And(Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs))), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g), cs, s))))))
  %e3 : Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, xs, ys, own, c, _), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{j}, cs, xs, ys, own, c, _, s), Gc.And(Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(l, N.Prog.two(g), bs)), Gc.And(Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs))), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g), cs, s))))))
  %e4 : Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, _, cs, xs, ys, own, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, _, cs, xs, ys, own, c, es, s), Gc.And(Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(l, N.Prog.two(g), bs)), Gc.And(Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs))), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g), cs, s))))))
  h

def by.comes.end(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +s: S.Space, +j: Nat, +k: Nt.Wd, +y: S.Cpu, +t: Mm.Buffers, rule: Ah.Comes.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), h: Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}, s), Gc.And(Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs)), Gc.And(Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs))), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), cs, s))))))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, None{}, c, Nil{}), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match h:
    case Tuple{+bf, Tuple{+pr, Tuple{+on, Tuple{+mn, Tuple{+ro, +hw}}}}}:
      Ru.by.comes(j, g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, s, rule, k, y, t, right, me, bd, mn, ro, hw, bf, pr, on)

def by.comes(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, rule: Ah.Comes.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), h: Bf.Comes(i, g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match h:
    case Tuple{Tuple{Tuple{+e1, +e2}, +e3}, Tuple{+j, Tuple{+y, Tuple{+t, Tuple{+k, Tuple{Tuple{+e4, +on}, Tuple{+mn, Tuple{+ro, +hw}}}}}}}}:
      %Equal.sym(Nat, l, 0n, e1) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e2) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, _, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))
      %Equal.sym(Es(), es, Nil{}, e3) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, None{}, c, _), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))
      %Equal.sym(N.Far, i, N.Far.to{j}, e4) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, _, cs, None{}, c, Nil{}), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))
      by.comes.end(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, s, j, k, y, t, rule, right, me, bd, by.comes.hyps(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, j, k, y, t, e1, e2, e3, e4, (bf, (pr, (on, (mn, (ro, hw)))))))

# Before a call
# -------------

def by.gathers.hyps(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +last: Bool, +xn: Ah.Notes(), +z: S.Cpu, +w: Mm.Buffers, +e1: {l == 0n : Nat}, +e2: {own == None{} : Maybe<&2, S.Own>}, +e4: {i == N.Far.gathers{j, last} : N.Far}, h: Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), Gc.And(Gc.And(N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g)), Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks)), Gc.And(Ah.Gathers.on(g, cs, s, x1, u1, m, ks, j, z, w, last, Bk.Of.machine(vs), Qs.At(l, N.Prog.two(g), bs)), Gc.And(N.Noted.fine(xn, c, N.Entries.deep(es, 0n)), N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s))))))) -> Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s), Gc.And(Gc.And(N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g)), Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks)), Gc.And(Ah.Gathers.on(g, cs, s, x1, u1, m, ks, j, z, w, last, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs)), Gc.And(N.Noted.fine(xn, c, N.Entries.deep(es, 0n)), N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s)))))):
  %e1 : Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, _, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s), Gc.And(Gc.And(N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(_, N.Prog.two(g), bs)), N.Prog.two(g)), Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks)), Gc.And(Ah.Gathers.on(g, cs, s, x1, u1, m, ks, j, z, w, last, Bk.Of.machine(vs), Qs.At(_, N.Prog.two(g), bs)), Gc.And(N.Noted.fine(xn, c, N.Entries.deep(es, 0n)), N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(_, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s))))))
  %e2 : Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, xs, ys, _, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, _, c, es, s), Gc.And(Gc.And(N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g)), Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks)), Gc.And(Ah.Gathers.on(g, cs, s, x1, u1, m, ks, j, z, w, last, Bk.Of.machine(vs), Qs.At(l, N.Prog.two(g), bs)), Gc.And(N.Noted.fine(xn, c, N.Entries.deep(es, 0n)), N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s))))))
  %e4 : Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, _, cs, xs, ys, own, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, _, cs, xs, ys, own, c, es, s), Gc.And(Gc.And(N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g)), Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks)), Gc.And(Ah.Gathers.on(g, cs, s, x1, u1, m, ks, j, z, w, last, Bk.Of.machine(vs), Qs.At(l, N.Prog.two(g), bs)), Gc.And(N.Noted.fine(xn, c, N.Entries.deep(es, 0n)), N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s))))))
  h

def by.gathers.end(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +last: Bool, +xn: Ah.Notes(), +z: S.Cpu, +w: Mm.Buffers, rule: Ah.Gathers.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), h: Gc.And(Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es), Gc.And(Ru.Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s), Gc.And(Gc.And(N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g)), Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks)), Gc.And(Ah.Gathers.on(g, cs, s, x1, u1, m, ks, j, z, w, last, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs)), Gc.And(N.Noted.fine(xn, c, N.Entries.deep(es, 0n)), N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s))))))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, None{}, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match h:
    case Tuple{+bf, Tuple{+pr, Tuple{Tuple{+mo, +bc}, Tuple{+on, Tuple{+nf, +hw}}}}}:
      Ru.by.gathers(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, es, s, rule, k, x0, x1, u1, m, ks, j, last, xn, z, w, right, me, bf, pr, bd, bc, mo, nf, hw, on)

def by.gathers(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, rule: Ah.Gathers.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), h: Bf.Gathers(i, g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match h:
    case Tuple{Tuple{Tuple{+e1, +e2}, +mo}, Tuple{+x0, Tuple{+x1, Tuple{+z, Tuple{+u1, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{+xn, Tuple{Tuple{+e4, +bc}, Tuple{+on, Tuple{+nf, +hw}}}}}}}}}}}}}}}:
      %Equal.sym(Nat, l, 0n, e1) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e2) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, _, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))
      %Equal.sym(N.Far, i, N.Far.gathers{j, last}, e4) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, _, cs, None{}, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))
      by.gathers.end(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, es, s, k, x0, x1, u1, m, ks, j, last, xn, z, w, rule, right, me, bd, by.gathers.hyps(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, k, x0, x1, u1, m, ks, j, last, xn, z, w, e1, e2, e4, (bf, (pr, ((mo, bc), (on, (nf, hw)))))))

# The law
# -------

def on(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, goes: Ah.Goes.law(q0), comes: Ah.Comes.law(q0), gathers: Ah.Gathers.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Ru.Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), h: Bf.On(i, g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match h:
    case Inl{h}:
      Ru.by.goes(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, goes, right, me, bf, pr, bd, h)
    case Inr{Inl{h}}:
      by.comes(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, comes, right, me, bd, bf, pr, h)
    case Inr{Inr{h}}:
      by.gathers(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, gathers, right, me, bd, bf, pr, h)

def told(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), goes: Ah.Goes.law(q0), comes: Ah.Comes.law(q0), gathers: Ah.Gathers.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +hl: Gc.Le(1n+l, 64n), +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +la: Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(us)), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}),
  +dq: {L.Deed.of(Gr.U(l), Me.St{vs, bs}) == q0 : L.Deed}, +mu: Mu.Mute(q0), +sz: So.Sized(N.Prog.two(g), Qs.At(l, N.Prog.two(g), bs)), +rm: Le.Room(vs), +ln: {List.length(&2, U32, vs) == 88n : Nat}, tk: Bf.Task(i, g, e, S.Said.ids(N.All.said(a)), l, own, c, es, cs, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match tk:
    case Tuple{+rc, Tuple{+to, Tuple{+s, Tuple{+sa, +wy}}}}:
      on(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, goes, comes, gathers, right, me, bd, bf, pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, hl, bo, ft, la, wk, dq, mu, ((rc, sa), to), Bf.few(i, g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs), sz, wy)), Bf.on(i, g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs), sz, rm, ln, wy))

def size.of(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Mm.Buffers, h: Iv.Lane(l, two, vs, bs, Qs.At(l, two, bs), us)) -> Gc.And(Gc.And(Le.Room(vs), So.Sized(two, Qs.At(l, two, bs))), S.View.of(us, l, two, So.Out(two, vs, Qs.At(l, two, bs)))):
  ((_, v), (r, _)) = h
  (r, v)

def found(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), goes: Ah.Goes.law(q0), comes: Ah.Comes.law(q0), gathers: Ah.Gathers.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +hl: Gc.Le(1n+l, 64n), +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +la: Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(us)), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}),
  +dq: {L.Deed.of(Gr.U(l), Me.St{vs, bs}) == q0 : L.Deed}, +mu: Mu.Mute(q0), +tk: N.Task.goes.far(Some{i}, g, e, S.Said.ids(N.All.said(a)), cs, C.St.bs(us), Nc.Runs(l, own, c, es)), z: Gc.And(Gc.And(Le.Room(vs), So.Sized(N.Prog.two(g), Qs.At(l, N.Prog.two(g), bs))), S.View.of(C.St.bs(us), l, N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)))), k: L.Known(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs})) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  ((+rm, +sz), +vu) = z
  told(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, goes, comes, gathers, right, me, bd, bf, hl, bo, ft, la, wk, dq, mu, sz, rm, Lv.Known.len(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, k), Bf.task(i, g, e, S.Said.ids(N.All.said(a)), l, own, c, es, cs, C.St.bs(us), So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs)), vu, tk))

def known(+h: L.Here, +x: Me.St, w: I.Works(h, x)) -> L.Known(h, x):
  (_, (_, ((k, _), _))) = w
  k

def among(q: L.Deed, h: Mu.Mute(q)) -> {I.Among(q) == True{} : Bool}:
  match q h:
    case L.Deed.fails{} h:
      K.ff({I.Among(L.Deed.fails{}) == True{} : Bool}, h)
    case L.Deed.plain{} _:
      {==}
    case L.Deed.arrays{} _:
      {==}
    case L.Deed.bulk{} h:
      K.ff({I.Among(L.Deed.bulk{}) == True{} : Bool}, h)
    case L.Deed.pushes{} h:
      K.ff({I.Among(L.Deed.pushes{}) == True{} : Bool}, h)
    case L.Deed.asks{} h:
      K.ff({I.Among(L.Deed.asks{}) == True{} : Bool}, h)
    case L.Deed.again{} h:
      K.ff({I.Among(L.Deed.again{}) == True{} : Bool}, h)
    case L.Deed.returns{} h:
      K.ff({I.Among(L.Deed.returns{}) == True{} : Bool}, h)
    case L.Deed.inner{} h:
      K.ff({I.Among(L.Deed.inner{}) == True{} : Bool}, h)
    case L.Deed.collected{} h:
      K.ff({I.Among(L.Deed.collected{}) == True{} : Bool}, h)
    case L.Deed.last{} h:
      K.ff({I.Among(L.Deed.last{}) == True{} : Bool}, h)
    case L.Deed.calls{} h:
      K.ff({I.Among(L.Deed.calls{}) == True{} : Bool}, h)
    case L.Deed.notes{} h:
      K.ff({I.Among(L.Deed.notes{}) == True{} : Bool}, h)
    case L.Deed.skips{} h:
      K.ff({I.Among(L.Deed.skips{}) == True{} : Bool}, h)
    case L.Deed.joins{} h:
      K.ff({I.Among(L.Deed.joins{}) == True{} : Bool}, h)
    case L.Deed.says{} h:
      K.ff({I.Among(L.Deed.says{}) == True{} : Bool}, h)
    case L.Deed.adopts{} h:
      K.ff({I.Among(L.Deed.adopts{}) == True{} : Bool}, h)
    case L.Deed.pops{} h:
      K.ff({I.Among(L.Deed.pops{}) == True{} : Bool}, h)
    case L.Deed.gets{} h:
      K.ff({I.Among(L.Deed.gets{}) == True{} : Bool}, h)
    case L.Deed.leaves{} h:
      K.ff({I.Among(L.Deed.leaves{}) == True{} : Bool}, h)
    case L.Deed.parks{} h:
      K.ff({I.Among(L.Deed.parks{}) == True{} : Bool}, h)
    case L.Deed.beside{} h:
      K.ff({I.Among(L.Deed.beside{}) == True{} : Bool}, h)
    case L.Deed.learns{} h:
      K.ff({I.Among(L.Deed.learns{}) == True{} : Bool}, h)
    case L.Deed.lates{} h:
      K.ff({I.Among(L.Deed.lates{}) == True{} : Bool}, h)
    case L.Deed.halts{} h:
      K.ff({I.Among(L.Deed.halts{}) == True{} : Bool}, h)
    case L.Deed.wants{} h:
      K.ff({I.Among(L.Deed.wants{}) == True{} : Bool}, h)
    case L.Deed.shows{} h:
      K.ff({I.Among(L.Deed.shows{}) == True{} : Bool}, h)

def at(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), goes: Ah.Goes.law(q0), comes: Ah.Comes.law(q0), gathers: Ah.Gathers.law(q0), +mu: Mu.Mute(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +wi: I.Wide(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0)), +bd: L.Bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0)), +dq: {L.Deed.of(L.Here.n(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0)), Me.St{vs, bs}) == q0 : L.Deed}, +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}), +sv: I.Saves(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us), +old: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(us)), +tl: Bu.Told(l, N.Prog.two(g), C.St.bs(us)),
  +op: St.Open(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, cs, C.St.bs(us)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, +tk: N.Task.goes.far(Some{i}, g, e, S.Said.ids(N.All.said(a)), cs, C.St.bs(us), Nc.Runs(l, own, c, es))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  +bo = {St.bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(us), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
  +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
  +hl = {Rn.few(l, wd, wi, K.p2.snd({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo)) : Gc.Le(1n+l, 64n)}
  +ft = {St.fits(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(us), old) : M.Fits(d, N.Prog.two(g), wd, C.St.bs(us))}
  +la = {Iv.lane(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, hl, hr, ft, sv, wk) : Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(us))}
  +bf = {((((among(q0, mu), wi), (bd, dq)), (((wk, sv), ((old, tl), ((op, eq), tk)))))) : Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es)}
  found(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, goes, comes, gathers, right, me, bd, bf, hl, bo, ft, la, wk, dq, mu, tk, size.of(l, N.Prog.two(g), vs, bs, C.St.bs(us), la), known(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, wk))

def open(h: L.Here, x: Me.St, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +q0: L.Deed, goes: Ah.Goes.law(q0), comes: Ah.Comes.law(q0), gathers: Ah.Gathers.law(q0), +mu: Mu.Mute(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed}, +wk: I.Works(h, x), +sv: I.Saves(h, x, us), +old: I.Old(h, a, i, C.St.bs(us)), +tl: Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(us)), +op: St.Open(h, a, i, cs, C.St.bs(us)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +tk: N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(us), Nc.Runs(L.Here.l(h), own, c, es))) -> L.OneOf(N.Means(I.Tn(h), a) & St.Ran(h, x, us, a, i, cs, own, c, es), Sk.Goes(h, x, us, a, Some{cs})):
  match h x right me wi bd dq wk sv old tl op eq tk:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} right me +wi +bd +dq +wk +sv +old +tl +op +eq +tk:
      at(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, goes, comes, gathers, mu, right, me, wi, bd, dq, wk, sv, old, tl, op, eq, tk)

# LEMMA. Run.law for the kinds plain and arrays
def run(+q0: L.Deed, goes: Ah.Goes.law(q0), comes: Ah.Comes.law(q0), gathers: Ah.Gathers.law(q0), +mu: Mu.Mute(q0)) -> St.Run.law(q0):
  +h => +x => +us => +a => +i => +cs => +xs => +ys => +own => +c => +es => right => me => +wi => +bd => +dq => +wk => +sv => +old => +tl => +op => +eq => +tk => open(h, x, us, a, i, cs, xs, ys, own, c, es, q0, goes, comes, gathers, mu, right, me, wi, bd, dq, wk, sv, old, tl, op, eq, tk)

# One pass of a lane in its call, for the plain turns
# ===================================================
#
# LEMMA run: the law Run.law of ./lanes_inside_step.bend for the kinds plain and arrays, from the three premises on one turn of the machine (Goes.law, Comes.law, Gathers.law of ./lanes_inside_ahead.bend). The state before the pass says in which of the three ways the lane is in its call (on of ./lanes_inside_before.bend);
# the premise of this way gives the turn and the same way behind it (./lanes_inside_after.bend); the turn is the pass of the loop (LEMMA moved of ./lanes_inside_moves.bend); and ran of ./lanes_inside_ran.bend says what the state says of the pass.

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
import ./lanes_most_turns.bend as Tn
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

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# What the lane has before the pass
# ---------------------------------

def Has(+l: Nat, +two: Nat, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(S.Vars.has(vs, G.Goes(), 0), S.Vars.has(vs, G.Again(), 0)), Gc.And(S.Vars.has(vs, G.Stage(), 0), S.Vars.has(vs, G.Vars(), Gr.U(wd)))), Gc.And(Gc.And(S.Vars.has(vs, G.Me(), Gr.U(l)), S.Vars.has(vs, Ma.Run(), 1)), L.Wants(l, two, Me.St{vs, bs})))

def has(+h: L.Here, +x: Me.St, +two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, k: I.Works(h, x), f: Iv.Lane(L.Here.l(h), two, C.St.vs(x), bs, Qs.At(L.Here.l(h), two, bs), us)) -> Gc.And(Gc.And(Gc.And(L.Var(x, G.Goes(), 0), L.Var(x, G.Again(), 0)), Gc.And(L.Var(x, G.Stage(), 0), L.Var(x, G.Vars(), Gr.U(M.Turn.w(L.Here.t(h)))))),
  Gc.And(Gc.And(S.Vars.has(C.St.vs(x), G.Me(), Gr.U(L.Here.l(h))), L.Var(x, Ma.Run(), 1)), L.Wants(L.Here.l(h), L.Here.two(h), x))):
  (s0, (r1, (((_, (_, (_, (vr, _)))), (_, (wa, (_, (g0, (a0, _)))))), _))) = k
  (_, (_, (_, (_, (_, (_, (me, _))))))) = f
  (((g0, a0), (s0, vr)), ((me, r1), wa))

def sees(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, f: Iv.Lane(l, two, vs, bs, v, us)) -> V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)):
  ((a, _), _) = f
  a

def mine(+vm: Vs(), +more: Vs(), +f: Gt.Full(vm), +l: Nat, +two: Nat, +wd: Nat, +bs: Mm.Buffers, h: Has(l, two, wd, Gt.Lane.vars(vm, more), bs)) -> Td.Mine(more, Gr.U(wd), Gr.U(l)):
  (((g0, a0), (s0, vr)), ((me, _), _)) = h
  (((Mv.own(vm, more, G.Goes(), 0, f, {==}, g0), Mv.own(vm, more, G.Again(), 0, f, {==}, a0)), (Mv.own(vm, more, G.Stage(), 0, f, {==}, s0), Mv.own(vm, more, G.Vars(), Gr.U(wd), f, {==}, vr))), Mv.own(vm, more, G.Me(), Gr.U(l), f, {==}, me))

def run.one(+l: Nat, +two: Nat, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, h: Has(l, two, wd, vs, bs)) -> S.Vars.has(vs, Ma.Run(), 1):
  (_, ((_, a), _)) = h
  a

def wants(+l: Nat, +two: Nat, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, h: Has(l, two, wd, vs, bs)) -> L.Wants(l, two, Me.St{vs, bs}):
  (_, (_, a)) = h
  a

# The pass
# --------

# what is told of the lane before it, with its variables cut
def Told(+l: Nat, +two: Nat, +wd: Nat, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Iv.Lane(l, two, vs, bs, v, us), Rn.Ready(l, two, vs, bs, us)), Gc.And(Gc.And(Has(l, two, wd, vs, bs), Lg.Long(Me.St{vs, bs})), Gc.And({L.Deed.of(Gr.U(l), Me.St{vs, bs}) == q0 : L.Deed}, Mu.Mute(q0))))

def moved.cut(+q0: L.Deed, +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +us: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +f: Gt.Full(vm), +ed: {Bk.Of.machine(Gt.Lane.vars(vm, more)) == vm : Vs()},
  +to: Told(l, N.Prog.two(g), wd, q0, Gt.Lane.vars(vm, more), bs, Qs.At(l, N.Prog.two(g), bs), us), +pg: Ky.Pages.word(l, Qs.At(l, N.Prog.two(g), bs), w), +di: Ah.Did(g, l, own, cs, s, vm, more, Qs.At(l, N.Prog.two(g), bs), ws, w)) -> Mv.Moved(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, own, cs, s, Me.St{Gt.Lane.vars(vm, more), bs}, Qs.At(l, N.Prog.two(g), bs), ws, w):
  match to di:
    case Tuple{Tuple{+la, Tuple{Tuple{+sz, _}, Tuple{Tuple{+rv, _}, Tuple{+f0, Tuple{+hr, _}}}}}, Tuple{Tuple{+hs, +ln}, Tuple{+dq, +mu}}} Tuple{Tuple{+tu, +ct}, Tuple{Tuple{+wr, +li}, Tuple{+ca, +ai}}}:
      +two = N.Prog.two(g)
      +v = Qs.At(l, two, bs)
      +se = {sees(l, two, Gt.Lane.vars(vm, more), bs, v, us, la) : V.Sees(Gt.Lane.vars(vm, more), v, bs, Ko.Start(l, two), Ko.Size(two))}
      +mn = {mine(vm, more, f, l, two, wd, bs, hs) : Td.Mine(more, Gr.U(wd), Gr.U(l))}
      +h1 = {run.one(l, two, wd, Gt.Lane.vars(vm, more), bs, hs) : S.Vars.has(Gt.Lane.vars(vm, more), Ma.Run(), 1)}
      Mv.moved.by(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, own, cs, s, vm, more, bs, v, ws, w, hl, ro, f, sz, rv, f0, hr, mn, h1, wants(l, two, wd, Gt.Lane.vars(vm, more), bs, hs), pg, ct, wr, li, ca, ai, se,
        Td.turned(Gr.U(l), vm, more, v, bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l), ws, w, se, ln, f, mn, (%ed : S.Vars.has(_, Ma.Run(), 1); Bk.front.at(Gt.Lane.vars(vm, more), Ma.Run(), 1, (%Equal.sym(Vs(), Bk.Of.machine(Gt.Lane.vars(vm, more)), vm, ed) : Gt.Full(_); f), {==}, h1)),
          (%Equal.sym(L.Deed, L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}), q0, dq) : Mu.Mute(_); mu), tu))

# the pass of the loop is the turn of the machine on the slice
def moved(+q0: L.Deed, +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +us: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  +cu: Ah.Cut(vs, Bk.Of.machine(vs), Bk.Of.lane(vs)), +to: Told(l, N.Prog.two(g), wd, q0, vs, bs, Qs.At(l, N.Prog.two(g), bs), us), +pg: Ky.Pages.word(l, Qs.At(l, N.Prog.two(g), bs), w), +di: Ah.Did(g, l, own, cs, s, Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(l, N.Prog.two(g), bs), ws, w)) -> Mv.Moved(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, own, cs, s, Me.St{vs, bs}, Qs.At(l, N.Prog.two(g), bs), ws, w):
  match cu:
    case Tuple{+ev, +f}:
      +two = N.Prog.two(g)
      +v = Qs.At(l, two, bs)
      +z = {Gt.Lane.vars(Bk.Of.machine(vs), Bk.Of.lane(vs)) : Vs()}
      %Equal.sym(Vs(), vs, z, ev) : Mv.Moved(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, own, cs, s, Me.St{_, bs}, v, ws, w)
      moved.cut(q0, g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, own, cs, s, Bk.Of.machine(vs), Bk.Of.lane(vs), bs, us, ws, w, hl, ro, f, (%ev : {Bk.Of.machine(_) == Bk.Of.machine(vs) : Vs()}; {==}), (%ev : Told(l, two, wd, q0, _, bs, v, us); to), pg, di)

# The state behind the turn
# -------------------------

# what the state before the pass gives, in short words
def Pre(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space) -> Data:
  +two = N.Prog.two(g)
  +v = Qs.At(l, two, bs)
  Gc.And(Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(two)), Gc.And(Ah.Cut(vs, Bk.Of.machine(vs), Bk.Of.lane(vs)), Told(l, two, wd, q0, vs, bs, v, C.St.bs(us)))), Gc.And(Gc.And(Gc.Le(U32.to_nat(Ts.D(vs, G.Fc())), 8n), Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))), Gc.And(M.Fits(d, two, wd, C.St.bs(us)),
    Gc.And(Gc.And(S.Records.at(es, cs), Ah.Space.is(l, cs, s)), Cl.Told(g, e, S.Said.ids(N.All.said(a)), l, own, es, So.Out(two, vs, v))))))

def rises(l: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Ah.Rises(l, v, w)) -> Ky.Pages.word(l, v, w) & On.Up(l, v, w):
  match l h:
    case 0n h:
      h
    case 1n+_ _:
      (Unit{}, Unit{})

def finish.at(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +ws: Vs(), +w: Mm.Buffers, +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s),
  way: Af.After(I.Next(l, i), g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs), ws, w), +tn: Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))), up: On.Up(l, Qs.At(l, N.Prog.two(g), bs), w), mo: Mv.Moved(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, own, cs, s, Me.St{vs, bs}, Qs.At(l, N.Prog.two(g), bs), ws, w)) -> St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es):
  match bf pr mo:
    case Tuple{Tuple{Tuple{_, +wl}, _}, Tuple{Tuple{+wk, +rn}, Tuple{Tuple{+old, _}, Tuple{Tuple{+op, _}, _}}}} Tuple{_, Tuple{Tuple{+le, +bo}, Tuple{+ft, Tuple{+rs, +to}}}} Tuple{+own2, Tuple{+ds, Tuple{+st, Tuple{+lv, Tuple{+sw, +ls}}}}}:
      +two = N.Prog.two(g)
      +v = Qs.At(l, two, bs)
      +zs = Gt.Lane.vars(ws, own2)
      Rn.ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, Me.St{zs, ds}, a, i, cs, own, c, es, s, w, Mv.Js(), wl, rn, wk, old, op, bo, ft, le, st, lv, (rs, (Cl.told(g, e, S.Said.ids(N.All.said(a)), l, own, es, So.Out(two, vs, v), So.Out(two, zs, w), ls, to), way(own2, sw, ls))), tn, up)

def finish.up(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +ws: Vs(), +w: Mm.Buffers, +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), +di: Ah.Did(g, l, own, cs, s, Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(l, N.Prog.two(g), bs), ws, w),
  way: Af.After(I.Next(l, i), g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs), ws, w), +tn: Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))), up: Ky.Pages.word(l, Qs.At(l, N.Prog.two(g), bs), w) & On.Up(l, Qs.At(l, N.Prog.two(g), bs), w)) -> St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es):
  match pr up:
    case Tuple{Tuple{Tuple{+hl, +ro}, Tuple{+cu, +to}}, +rest} Tuple{+pg, up}:
      finish.at(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, ws, w, bf, (((hl, ro), (cu, to)), rest), way, tn, up, moved(q0, g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, own, cs, s, vs, bs, C.St.bs(us), ws, w, hl, ro, cu, to, pg, di))

# LEMMA
def finish(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +ws: Vs(), +w: Mm.Buffers, +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), +di: Ah.Did(g, l, own, cs, s, Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(l, N.Prog.two(g), bs), ws, w),
  way: Af.After(I.Next(l, i), g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs), ws, w), +tn: Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))), up: Ah.Rises(l, Qs.At(l, N.Prog.two(g), bs), w)) -> St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es):
  finish.up(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, ws, w, bf, pr, di, way, tn, rises(l, Qs.At(l, N.Prog.two(g), bs), w, up))

def finish.both(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +ws: Vs(), +w: Mm.Buffers, +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), +di: Ah.Did(g, l, own, cs, s, Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(l, N.Prog.two(g), bs), ws, w),
  way: Af.After(I.Next(l, i), g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs), ws, w), up: Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))) & Ah.Rises(l, Qs.At(l, N.Prog.two(g), bs), w)) -> St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es):
  match up:
    case Tuple{+tn, up}:
      finish(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, ws, w, bf, pr, di, way, tn, up)

def pre.cut(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s)) -> Ah.Cut(vs, Bk.Of.machine(vs), Bk.Of.lane(vs)):
  ((_, (a, _)), _) = pr
  a

def pre.space(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s)) -> Ah.Space.is(l, cs, s):
  (_, (_, (_, ((_, a), _)))) = pr
  a

# The three ways
# --------------

def goes.out(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), +bd: Af.Bound(most), +st: Ah.Start.is(g, l, own, c, es, k, cs, s, at), +ei: Ah.Count.is(g, l, c, s, i, Ah.Number(now)),
  +hw: Cl.Words(g, own, c, es, k, cs, s, at, So.Out(N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs))), o: L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & Ah.Went(g, l, own, es, cs, s, at, Ah.Turns(now), Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(l, N.Prog.two(g), bs)), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match o:
    case Inl{Tuple{me, Tuple{+ws, Tuple{+w, Tuple{+next, Tuple{Tuple{+di, Tuple{+la, +on}}, Tuple{f, up}}}}}}}:
      +gs = {N.Turn.half(ws, w) : N.Halfs()}
      Inl{(me, finish.both(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, ws, w, bf, pr, di, Af.goes(g, l, I.Next(l, i), own, c, es, k, cs, s, at, next, gs, vs, Qs.At(l, N.Prog.two(g), bs), ws, w, Af.count.next(g, l, c, s, i, now, next, ei, la), st, on, hw),
        (Af.less.goes(g, l, c, s, most, i, now, ei, Af.later(1n+Ah.Turns(now), next, most, la, Af.since.goes(g, l, own, es, cs, s, at, gs, next, ws, w, most, on, bd, f))), up)))}
    case Inr{z}:
      Inr{z}

def by.goes(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, rule: Ah.Goes.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es), +pr: Pre(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s), +bd: Af.Bound(most), h: Bf.Goes(i, g, l, own, c, es, cs, s, vs, Qs.At(l, N.Prog.two(g), bs))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match h:
    case Tuple{+at, Tuple{+now, Tuple{+k, Tuple{Tuple{+st, +ei}, Tuple{+on, +hw}}}}}:
      goes.out(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, k, at, now, bf, pr, bd, st, ei, hw, rule(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, xs, ys, own, c, es, Bk.Of.machine(vs), Bk.Of.lane(vs), s, k, at, now, right, me, bf, pre.cut(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, pr), pre.space(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, cs, xs, ys, own, c, es, s, pr), st, ei, on, hw))

def comes.now(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +s: S.Space, +k: Nt.Wd, +y: S.Cpu, +t: Mm.Buffers, +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{0n}, cs, xs, ys, None{}, c, Nil{}), +pr: Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{0n}, cs, xs, ys, None{}, c, Nil{}, s), +bd: Af.Bound(most), +on: Ah.Comes.on(g, c, k, cs, s, 0n, y, t, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs)),
  +hw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), cs, s), o: L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & Ah.Came(0n, g, c, k, cs, s, y, t, Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(0n, N.Prog.two(g), bs)), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{0n}, cs, None{}, c, Nil{}), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match o:
    case Inl{Tuple{me, Tuple{+ws, Tuple{+w, Tuple{+next, Tuple{Tuple{+di, Tuple{+la, +go}}, Tuple{f, up}}}}}}}:
      +gs = {N.Turn.half(ws, w) : N.Halfs()}
      +at = {Af.At.of(y, t, cs) : Ah.At}
      Inl{(me, finish.both(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{0n}, cs, xs, ys, None{}, c, Nil{}, s, ws, w, bf, pr, di, Af.goes(g, 0n, N.Far.on{False{}, 1n, False{}}, None{}, c, Nil{}, k, cs, s, at, next, gs, vs, Qs.At(0n, N.Prog.two(g), bs), ws, w, Af.count.now(g, c, s, next, la), Af.start.now(g, c, k, cs, s, y, t, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs), on), go, Af.words.now(g, c, k, cs, s, y, t, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), hw)),
        (Af.less.now(most, Af.later(1n, next, most, la, Af.since.goes(g, 0n, None{}, Nil{}, cs, s, at, gs, next, ws, w, most, go, bd, f))), up)))}
    case Inr{z}:
      Inr{z}

def comes.on(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +s: S.Space, +p: Nat, +k: Nt.Wd, +y: S.Cpu, +t: Mm.Buffers, +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{1n+p}, cs, xs, ys, None{}, c, Nil{}), +pr: Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{1n+p}, cs, xs, ys, None{}, c, Nil{}, s), +mn: Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs))), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n),
  +hw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), cs, s), o: L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & Ah.Came(1n+p, g, c, k, cs, s, y, t, Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(0n, N.Prog.two(g), bs)), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{1n+p}, cs, None{}, c, Nil{}), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match o:
    case Inl{Tuple{me, Tuple{+ws, Tuple{+w, Tuple{+y2, Tuple{Tuple{+di, Tuple{+t2, +on}}, up}}}}}}:
      Inl{(me, finish(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{1n+p}, cs, xs, ys, None{}, c, Nil{}, s, ws, w, bf, pr, di, Af.comes(g, p, c, k, cs, s, y2, t2, vs, Qs.At(0n, N.Prog.two(g), bs), ws, w, on, mn, ro, hw), We.to.falls(most, p), up))}
    case Inr{z}:
      Inr{z}

def by.comes(j: Nat, +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +s: S.Space, rule: Ah.Comes.law(q0), +k: Nt.Wd, +y: S.Cpu, +t: Mm.Buffers, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bd: Af.Bound(most), +mn: Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs))), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n), +hw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), cs, s),
  +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}), +pr: Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}, s), +on: Ah.Comes.on(g, c, k, cs, s, j, y, t, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.to{j}, cs, None{}, c, Nil{}), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match j bf pr on:
    case 0n +bf +pr +on:
      comes.now(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, s, k, y, t, bf, pr, bd, on, hw, rule(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, cs, xs, ys, c, Bk.Of.machine(vs), Bk.Of.lane(vs), s, k, 0n, y, t, {==}, right, me, bf, pre.cut(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{0n}, cs, xs, ys, None{}, c, Nil{}, s, pr), pre.space(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{0n}, cs, xs, ys, None{}, c, Nil{}, s, pr), on))
    case 1n+(+p) +bf +pr +on:
      comes.on(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, s, p, k, y, t, bf, pr, mn, ro, hw, rule(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, cs, xs, ys, c, Bk.Of.machine(vs), Bk.Of.lane(vs), s, k, 1n+p, y, t, {==}, right, me, bf, pre.cut(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{1n+p}, cs, xs, ys, None{}, c, Nil{}, s, pr), pre.space(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.to{1n+p}, cs, xs, ys, None{}, c, Nil{}, s, pr), on))

def gathers.stop(g: N.Prog, +j: Nat, +most: Nat, +cs: S.Cells, +s: S.Space, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +z: S.Cpu, +t: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, on: Ah.Gathers.on(g, cs, s, x1, u1, m, ks, 1n+j, z, t, False{}, ws, w), b: Af.Bound(most), f: Ah.Stops(N.Prog.two(g), x1, u1)) -> Gc.Le(1n+j, most):
  match g on b f:
    case N.Prog{_, _, _, _, +two, _} Tuple{+y, _} b f:
      Af.steps(1n+j, most, two, x1, u1, z, t, (False{}, Tn.collects(1n+j, two, x1, u1, z, t, False{}, y)), b, f)

def gathers.out(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +last: Bool, +xn: Ah.Notes(), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es), +pr: Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s), +bd: Af.Bound(most), +bc: Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks), +mo: N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g)), +nf: N.Noted.fine(xn, c, N.Entries.deep(es, 0n)),
  +hw: N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), o: L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & Ah.Gathered(g, cs, s, x1, u1, m, ks, j, Bk.Of.machine(vs), Bk.Of.lane(vs), Qs.At(0n, N.Prog.two(g), bs)), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs}))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, None{}, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  match o:
    case Inl{Tuple{me, Tuple{+ws, Tuple{+w, Tuple{Tuple{+di, Tuple{+r0, Tuple{+z, Tuple{+t, +on}}}}, Tuple{f, up}}}}}}:
      Inl{(me, finish.both(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s, ws, w, bf, pr, di, Af.gathers(g, 1n+j, c, es, k, cs, s, x0, x1, u1, m, ks, xn, z, t, vs, Qs.At(0n, N.Prog.two(g), bs), ws, w, bc, on, r0, mo, nf, hw),
        (We.gathers.falls(most, j, False{}, last, gathers.stop(g, j, most, cs, s, x1, u1, m, ks, z, t, ws, w, on, bd, f)), up)))}
    case Inr{z}:
      Inr{z}

def by.gathers(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +es: Es(), +s: S.Space, rule: Ah.Gathers.law(q0), +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +last: Bool, +xn: Ah.Notes(), +z: S.Cpu, +w: Mm.Buffers, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es), +pr: Pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s), +bd: Af.Bound(most), +bc: Ah.Before.call(g, c, es, k, cs, s, x0, x1, u1, m, ks), +mo: N.Gathers.mode(So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g)), +nf: N.Noted.fine(xn, c, N.Entries.deep(es, 0n)),
  +hw: N.Task.words(None{}, c, k, es, xn, Nil{}, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), +on: Ah.Gathers.on(g, cs, s, x1, u1, m, ks, j, z, w, last, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, N.Far.gathers{j, last}, cs, None{}, c, es), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, Some{cs})):
  gathers.out(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, es, s, k, x0, x1, u1, m, ks, j, last, xn, bf, pr, bd, bc, mo, nf, hw, rule(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, cs, xs, ys, c, es, Bk.Of.machine(vs), Bk.Of.lane(vs), s, k, x0, x1, u1, m, ks, j, z, w, last, {==}, right, me, bf, pre.cut(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s, pr), pre.space(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es, s, pr), bc, on))

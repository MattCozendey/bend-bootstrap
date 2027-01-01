# The first lane comes to the call to which the program went back
# ===============================================================
#
# With no turn left before the call the lane is at its start, so the state is also one in which the lane made no turn from it: ./lanes_walks_renum.bend. Then the turn is one of Goes.law. LEMMA first: First.law of ./lanes_walks_comes.bend, and LEMMA comes: Comes.law of ./lanes_inside_ahead.bend, both for the kinds plain and arrays, from Goes.law there and from Exact.law here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../tuning.bend as Tune
import ./lanes_all.bend as Tl
import ./lanes_behind_facts.bend as Fa
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_busy.bend as Bu
import ./lanes_inside_law.bend as I
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_open.bend as Op
import ./lanes_inside_plain.bend as Pl
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_run.bend as Ru
import ./lanes_inside_step.bend as St
import ./lanes_inside_view.bend as Iv
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_vars.bend as Lv
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_rest_all.bend as Al
import ./lanes_room_rest.bend as Rm
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_walks_comes.bend as Wc
import ./lanes_walks_renum.bend as Wr
import ./lanes_went.bend as We

def I0() -> N.Far:
  N.Far.to{0n}

def I1() -> N.Far:
  N.Far.on{False{}, 0n, False{}}

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The state with the other number
# -------------------------------

def epoch.with(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, h: Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, u, cs)) -> Gc.And(S.Link.is(u, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{ep, _}, Tuple{_, Tuple{lt, _}}}}}}}}}:
      (ep, lt)

def stop.no(-G: Type, t: N.Turn, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: L.Open.stop.far(Some{I0()}, t, 0n, w0, a, u)) -> G:
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{Tuple{+c, Tuple{+ck, Tuple{_, Tuple{+v, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+j, Tuple{+last, Tuple{_, Tuple{ei, _}}}}}}}}}}}}}, _}:
      Wr.no(G, Wr.num(N.Far.on{False{}, j, last}, ei))

def on(t: N.Turn, +w0: Nat, +a: S.All, +u: Mm.Buffers, +rd: Wr.Ready(Wr.G0(t), u), h: L.Open.on.far(Some{I0()}, t, 0n, w0, a, u)) -> L.Open.on.far(Some{I1()}, t, 0n, w0, a, u):
  match t rd h:
    case N.Turn{+g, +q, +s, +r, +e, +w} +rd Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, y}}}}}}:
      (cs, (m, (p, (k, (c, (Wr.body(N.Turn{g, q, s, r, e, w}, a, cs, u, m, p, k, c, rd, x), y))))))

def alt(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +x: Me.St, +u: Me.St, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +su: I.Saves(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x, u), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x), +rd: Wr.Ready(g, C.St.bs(u)),
  h: Gc.Alt(L.Open.on.far(Some{I0()}, N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, C.St.bs(u)), Gc.Alt(L.Open.off.far(Some{I0()}, N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, C.St.bs(u)), L.Open.stop.far(Some{I0()}, N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, C.St.bs(u))))) -> L.Open.on.far(Some{I1()}, N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, C.St.bs(u)):
  match h:
    case Inl{o}:
      on(N.Turn{g, q, sp, r, e, wd}, w0, a, C.St.bs(u), rd, o)
    case Inr{Inl{o}}:
      Empty.absurd(L.Open.on.far(Some{I1()}, N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, C.St.bs(u)), St.no.off(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, x, u, hr, ft, su, St.off.epoch(Some{I0()}, g, q, sp, r, e, wd, 0n, w0, a, C.St.bs(u), o), wk))
    case Inr{Inr{o}}:
      stop.no(L.Open.on.far(Some{I1()}, N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, C.St.bs(u)), N.Turn{g, q, sp, r, e, wd}, w0, a, C.St.bs(u), o)

def left(+most: Nat) -> {We.Left(most, I0()) == We.Left(most, I1()) : Nat}:
  Equal.cong(Nat, Nat, z => 2n+Nat.add(most, Nat.add(most, z)), Nat.add(most, 0n), Nat.sub(most, 0n), Equal.trans(Nat, Nat.add(most, 0n), most, Nat.sub(most, 0n), K.add.zero(most), Equal.sym(Nat, Nat.sub(most, 0n), most, K.sub.zero(most))))

def near(+most: Nat, h: We.Near(most, I0())) -> We.Near(most, I1()):
  %left(most) : Gc.Le(_, We.Top(most))
  h

def went(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +u: Mm.Buffers, h: I.Went(False{}, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I0(), u)) -> I.Went(False{}, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I1(), u):
  %left(most) : L.Went.now(False{}, N.Turn{g, q, sp, r, e, wd}, 0n, I.Seen(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), L.Here.a(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)), L.Here.now(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0))), I.Left(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), L.Here.j(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0))), L.Here.now(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)), I.Seen(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, u), _, u)
  h

def old(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +x: Me.St, +u: Me.St, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +su: I.Saves(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x, u), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x), +rd: Wr.Ready(g, C.St.bs(u)), h: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I0(), C.St.bs(u))) -> I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I1(), C.St.bs(u)):
  (((o, qu), re), (f, (bo, (ne, we)))) = h
  (((Inl{alt(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, x, u, hr, ft, su, wk, rd, o)}, qu), re), (f, (bo, (near(most, ne), went(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, C.St.bs(u), we)))))

def Body(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(L.Body.far(Some{I1()}, N.Turn{g, q, sp, r, e, wd}, 0n, a, cs, u, m, p, k, c), Al.Reads(N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, cs, u, m, p, k, c))))))

def open(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +x: Me.St, +u: Me.St, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +su: I.Saves(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x, u), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x), +cs: S.Cells, +rd: Wr.Ready(g, C.St.bs(u)), h: St.Open(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I0(), cs, C.St.bs(u))) -> Body(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, cs, C.St.bs(u)):
  match h:
    case Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{y, z}}}}}}:
      (m, (p, (k, (c, (Wr.body(N.Turn{g, q, sp, r, e, wd}, a, cs, C.St.bs(u), m, p, k, c, rd, y), z)))))
    case Inr{o}:
      Empty.absurd(Body(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, cs, C.St.bs(u)), St.no.off(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, x, u, hr, ft, su, epoch.with(Some{I0()}, g, q, sp, r, e, wd, 0n, w0, a, C.St.bs(u), cs, o), wk))

# what makes it ready
def layout(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +u: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> {N.Prog.layout(g) == Tune.layout() : Rt.Layout}:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}:
      y

def ready(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +u: Mm.Buffers, +to: Bu.Told(0n, N.Prog.two(g), u), +ex: N.Pages.exact(u), h: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I0(), u)) -> Wr.Ready(g, u):
  (+qu, _) = to
  ((_, (_, (_, +lo))), _) = h
  ((qu, ex), layout(g, q, sp, r, e, wd, u, lo))

# The turn
# --------

def Kd(f: N.Far) -> Nat:
  match f:
    case N.Far.on{_, _, _}:
      0n
    case N.Far.to{_}:
      1n
    case N.Far.gathers{_, _}:
      1n

def kind(-G: Type, +f: N.Far, e: {I1() == f : N.Far}, h: {Kd(f) == 1n : Nat}) -> G:
  K.zero.succ(G, 0n, Equal.trans(Nat, 0n, Kd(f), 1n, Equal.cong(N.Far, Nat, z => Kd(z), I1(), f, e), h))

def goes.of(+g: N.Prog, +c: Ss.Call, +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, h: Bf.On(I1(), g, 0n, None{}, c, Nil{}, cs, s, vs, v)) -> Bf.Goes(I1(), g, 0n, None{}, c, Nil{}, cs, s, vs, v):
  match h:
    case Inl{o}:
      o
    case Inr{Inl{Tuple{_, Tuple{+j, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{e, _}, _}}}}}}}}:
      kind(Bf.Goes(I1(), g, 0n, None{}, c, Nil{}, cs, s, vs, v), N.Far.to{j}, e, {==})
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+j, Tuple{_, Tuple{+last, Tuple{_, Tuple{Tuple{e, _}, _}}}}}}}}}}}}}}}:
      kind(Bf.Goes(I1(), g, 0n, None{}, c, Nil{}, cs, s, vs, v), N.Far.gathers{j, last}, e, {==})

def Out(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +c: Ss.Call) -> Type:
  L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x, u, a, I1(), cs, None{}, c, Nil{}), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x, u, a, Some{cs}))

def told(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, goes: Ah.Goes.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, I1(), cs, xs, ys, None{}, c, Nil{}), +bd: L.Bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)),
  +hl: Gc.Le(1n, 64n), +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +la: Iv.Lane(0n, N.Prog.two(g), vs, bs, Qs.At(0n, N.Prog.two(g), bs), C.St.bs(us)), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}), +dq: {L.Deed.of(Gr.U(0n), Me.St{vs, bs}) == q0 : L.Deed}, +mu: Mu.Mute(q0),
  +sz: So.Sized(N.Prog.two(g), Qs.At(0n, N.Prog.two(g), bs)), +rm: Le.Room(vs), +ln: {List.length(&2, U32, vs) == 88n : Nat}, tk: Bf.Task(I1(), g, e, S.Said.ids(N.All.said(a)), 0n, None{}, c, Nil{}, cs, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)))) -> Out(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, Me.St{vs, bs}, us, a, cs, c):
  match tk:
    case Tuple{+rc, Tuple{+to, Tuple{+s, Tuple{+sa, +wy}}}}:
      Ru.by.goes(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, I1(), cs, xs, ys, None{}, c, Nil{}, s, goes, right, me, bf,
        Pl.pre(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, q0, vs, bs, us, a, I1(), cs, xs, ys, None{}, c, Nil{}, s, hl, bo, ft, la, wk, dq, mu, ((rc, sa), to), Bf.few(I1(), g, 0n, None{}, c, Nil{}, cs, s, vs, Qs.At(0n, N.Prog.two(g), bs), sz, wy)), bd,
        goes.of(g, c, cs, s, vs, Qs.At(0n, N.Prog.two(g), bs), Bf.on(I1(), g, 0n, None{}, c, Nil{}, cs, s, vs, Qs.At(0n, N.Prog.two(g), bs), sz, rm, ln, wy)))

def ran(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, goes: Ah.Goes.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, I1(), cs, xs, ys, None{}, c, Nil{}), +bd: L.Bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)),
  +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +la: Iv.Lane(0n, N.Prog.two(g), vs, bs, Qs.At(0n, N.Prog.two(g), bs), C.St.bs(us)), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}), +dq: {L.Deed.of(Gr.U(0n), Me.St{vs, bs}) == q0 : L.Deed}, +mu: Mu.Mute(q0),
  +tk: N.Task.goes.far(Some{I1()}, g, e, S.Said.ids(N.All.said(a)), cs, C.St.bs(us), Nc.Runs(0n, None{}, c, Nil{})), z: Gc.And(Gc.And(Le.Room(vs), So.Sized(N.Prog.two(g), Qs.At(0n, N.Prog.two(g), bs))), S.View.of(C.St.bs(us), 0n, N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs))))) -> Out(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, Me.St{vs, bs}, us, a, cs, c):
  ((+rm, +sz), +vu) = z
  told(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, c, goes, right, me, bf, bd, {==}, bo, ft, la, wk, dq, mu, sz, rm, Lv.Known.len(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, Pl.known(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, wk)), Bf.task(I1(), g, e, S.Said.ids(N.All.said(a)), 0n, None{}, c, Nil{}, cs, C.St.bs(us), So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), vu, tk))

# The law
# -------

def fact(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +u: Mm.Buffers, +to: Bu.Told(0n, N.Prog.two(g), u), +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), h: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I1(), u)) -> St.Fact(N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, u):
  (+hr, hw) = bo
  (((_, qu), (ep, (+h0, lo))), _) = h
  ((hw, (h0, hr)), (St.quiet(0n, N.Prog.two(g), u, to), (qu, (ep, (h0, lo)))))

def has(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +y: L.Body.far(Some{I1()}, N.Turn{g, q, sp, r, e, wd}, 0n, a, cs, u, m, p, k, c)) -> Gc.And(S.All.once(a), St.Fine(Some{cs}, N.Prog.layout(g))):
  +f = Rm.has(Some{I1()}, g, q, sp, r, e, wd, 0n, a, cs, u, m, p, k, c, y)
  (St.once.on(g, q, a, cs, u, m, f), St.fine.on(g, q, a, cs, u, m, f))

def cells(+g: N.Prog, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +rd: Wr.Ready(g, bs), h: Gc.And(S.All.once(a), St.Fine(Some{cs}, N.Prog.layout(g)))) -> S.Cells.fine(Tune.layout(), cs):
  (_, (f, _)) = h
  Wr.fine(N.Prog.layout(g), cs, Wr.layout(g, bs, rd), f)

# the turn of the renumbered state, and the state behind it
def turn(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ts: St.Ts(), +sd: Op.Said(), +ck: Op.Check(), +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +cl: Ss.Call, goes: Ah.Goes.law(q0), +mu: Mu.Mute(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, S.All{ts, sd, ck}), +am: {I.Among(q0) == True{} : Bool}, +wi: I.Wide(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)), +bd: L.Bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)), +dq: {L.Deed.of(Gr.U(0n), Me.St{vs, bs}) == q0 : L.Deed},
  +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}), +sv: I.Saves(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us), +ol: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), S.All{ts, sd, ck}, I1(), C.St.bs(us)), +to: Bu.Told(0n, N.Prog.two(g), C.St.bs(us)), +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +la: Iv.Lane(0n, N.Prog.two(g), vs, bs, Qs.At(0n, N.Prog.two(g), bs), C.St.bs(us)),
  +m: U32, +p: U32, +k: U32, +c: U32, +y: L.Body.far(Some{I1()}, N.Turn{g, q, sp, r, e, wd}, 0n, S.All{ts, sd, ck}, cs, C.St.bs(us), m, p, k, c), +z: Al.Reads(N.Turn{g, q, sp, r, e, wd}, 0n, w0, S.All{ts, sd, ck}, cs, C.St.bs(us), m, p, k, c), +fi: Gc.And(S.All.once(S.All{ts, sd, ck}), St.Fine(Some{cs}, N.Prog.layout(g))),
  +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(0n, None{}, cl, Nil{}), ys) : St.Ts()}, +tk: N.Task.goes.far(Some{I1()}, g, e, S.Said.ids(sd), cs, C.St.bs(us), Nc.Runs(0n, None{}, cl, Nil{}))) -> Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, S.All{ts, sd, ck}, Some{cs}):
  (+on, +fn) = fi
  +a = {S.All{ts, sd, ck} : S.All}
  +bf = {((((am, wi), (bd, dq)), (((wk, sv), ((ol, to), ((Inl{(m, (p, (k, (c, (y, z)))))}, eq), tk)))))) : Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, I1(), cs, xs, ys, None{}, cl, Nil{})}
  St.step(Some{cs}, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, I1(), wi, wk, sv, ol, St.pick(Some{cs}, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, I1(), St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, I1(), cs, None{}, cl, Nil{}),
    ra => St.on.of(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, Me.St{vs, bs}, us, ts, sd, ck, I1(), cs, xs, ys, None{}, cl, Nil{}, m, p, k, c, on, fn, eq, fact(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, C.St.bs(us), to, bo, ol), y, z, ra),
    ran(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, cs, xs, ys, cl, goes, right, me, bf, bd, bo, ft, la, wk, dq, mu, tk, Pl.size.of(0n, N.Prog.two(g), vs, bs, C.St.bs(us), la))))

def back.of(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ts: St.Ts(), +sd: Op.Said(), +ck: Op.Check(), +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +cl: Ss.Call, goes: Ah.Goes.law(q0), +mu: Mu.Mute(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, S.All{ts, sd, ck}), +am: {I.Among(q0) == True{} : Bool}, +wi: I.Wide(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)), +bd: L.Bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)), +dq: {L.Deed.of(Gr.U(0n), Me.St{vs, bs}) == q0 : L.Deed},
  +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}), +sv: I.Saves(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us), +ol: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), S.All{ts, sd, ck}, I0(), C.St.bs(us)), +to: Bu.Told(0n, N.Prog.two(g), C.St.bs(us)), +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +la: Iv.Lane(0n, N.Prog.two(g), vs, bs, Qs.At(0n, N.Prog.two(g), bs), C.St.bs(us)), +rd: Wr.Ready(g, C.St.bs(us)), +hr: {U32.is_lt(r, 2) == True{} : Bool},
  +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(0n, None{}, cl, Nil{}), ys) : St.Ts()}, +tk: N.Task.goes.far(Some{I0()}, g, e, S.Said.ids(sd), cs, C.St.bs(us), Nc.Runs(0n, None{}, cl, Nil{})), op: Body(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, S.All{ts, sd, ck}, cs, C.St.bs(us))) -> Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, S.All{ts, sd, ck}, Some{cs}):
  match op:
    case Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+y, +z}}}}}:
      +a = {S.All{ts, sd, ck} : S.All}
      +fi = {has(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, cs, C.St.bs(us), m, p, k, c, y) : Gc.And(S.All.once(a), St.Fine(Some{cs}, N.Prog.layout(g)))}
      turn(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, ts, sd, ck, cs, xs, ys, cl, goes, mu, right, me, am, wi, bd, dq, wk, sv, old(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, Me.St{vs, bs}, us, hr, ft, sv, wk, rd, ol), to, bo, ft, la, m, p, k, c, y, z, fi, eq,
        Wr.task(g, e, S.Said.ids(sd), cs, C.St.bs(us), Nc.Runs(0n, None{}, cl, Nil{}), rd, cells(g, a, cs, C.St.bs(us), rd, fi), tk))

def at(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ts: St.Ts(), +sd: Op.Said(), +ck: Op.Check(), +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +cl: Ss.Call, goes: Ah.Goes.law(q0), +mu: Mu.Mute(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, S.All{ts, sd, ck}), +ex: N.Pages.exact(C.St.bs(us)), +bf: Ah.Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, S.All{ts, sd, ck}, I0(), cs, xs, ys, None{}, cl, Nil{})) -> Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), Me.St{vs, bs}, us, S.All{ts, sd, ck}, Some{cs}):
  (((+am, +wi), (+bd, +dq)), ((+wk, +sv), ((+ol, +to), ((+op, +eq), +tk)))) = bf
  +a = {S.All{ts, sd, ck} : S.All}
  +x = {Me.St{vs, bs} : Me.St}
  +bo = {St.bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I0(), C.St.bs(us), ol) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
  +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
  +ft = {St.fits(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), a, I0(), C.St.bs(us), ol) : M.Fits(d, N.Prog.two(g), wd, C.St.bs(us))}
  +la = {Iv.lane(St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0), x, us, {==}, hr, ft, sv, wk) : Iv.Lane(0n, N.Prog.two(g), vs, bs, Qs.At(0n, N.Prog.two(g), bs), C.St.bs(us))}
  +rd = {ready(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, C.St.bs(us), to, ex, ol) : Wr.Ready(g, C.St.bs(us))}
  back.of(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, ts, sd, ck, cs, xs, ys, cl, goes, mu, right, me, am, wi, bd, dq, wk, sv, ol, to, bo, ft, la, rd, hr, eq, tk, open(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, a, x, us, hr, ft, sv, wk, cs, rd, op))

def here(h: L.Here, x: Me.St, a: S.All, +q0: L.Deed, +us: Me.St, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +cl: Ss.Call, goes: Ah.Goes.law(q0), +mu: Mu.Mute(q0), l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +ex: N.Pages.exact(C.St.bs(us)), +bf: Ah.Before(q0, h, x, us, a, I0(), cs, xs, ys, None{}, cl, Nil{})) -> Sk.Goes(h, x, us, a, Some{cs}):
  match h x a l0 right me bf:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, 0n, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} S.All{+ts, +sd, +ck} _ right me +bf:
      at(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, ts, sd, ck, cs, xs, ys, cl, goes, mu, right, me, ex, bf)
    case L.Here{+t, +d, 1n+(+l), +w0, +most, +b, +j0, +b0} +x +a e _ _ _:
      K.zero.succ(Sk.Goes(L.Here{t, d, 1n+l, w0, most, b, j0, b0}, x, us, a, Some{cs}), l, Equal.sym(Nat, 1n+l, 0n, e))

# PREMISE, STATE. The first lane came back, and it is at the call: the word 34 is the number of the pages (handover/gaps/COUNTED.txt)
def Exact.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+c: Ss.Call -> {L.Here.l(h) == 0n : Nat} -> Ah.Before(q, h, x, u, a, I0(), cs, xs, ys, None{}, c, Nil{}) -> N.Pages.exact(C.St.bs(u))

# LEMMA
def first(+q0: L.Deed, exact: Exact.law(q0), goes: Ah.Goes.law(q0), +mu: Mu.Mute(q0)) -> Wc.First.law(q0):
  +h => +x => +u => +a => +cs => +xs => +ys => +c => +vm => +more => +s => +k => +y => +t => +l0 => right => me => +bf => _ => _ => _ =>
    Inr{here(h, x, a, q0, u, cs, xs, ys, c, goes, mu, l0, right, me, exact(h)(x)(u)(a)(cs)(xs)(ys)(c)(l0)(bf), bf)}

# LEMMA. Comes.law of ./lanes_inside_ahead.bend for the kinds plain and arrays
def comes(+q0: L.Deed, exact: Exact.law(q0), goes: Ah.Goes.law(q0), +mu: Mu.Mute(q0)) -> Ah.Comes.law(q0):
  Wc.comes(q0, first(q0, exact, goes, mu))

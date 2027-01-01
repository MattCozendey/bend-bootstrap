# What a lane has before a turn that ends its call
# ================================================
#
# For the kinds of F2 in handover/join/families.txt. Ground is all that the state before the pass says of the lane, but for its meaning: u is the lane saved, a its tasks, the own one at the call c, and the lane is on one of the three ways of
# ./lanes_inside_before.bend from there. LEMMA turn: a kind holds (L.Turn.law), when each lane on a Ground goes on (Open.law), and when the program does not stop at the turn (Halt.law of ./lanes_inside_step.bend).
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
import ./lanes_inside_plain.bend as Pl
import ./lanes_inside_still.bend as Sl
import ./lanes_stay_kind.bend as Sk

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Two(+h: L.Here) -> Nat:
  N.Prog.two(St.Prog(I.Tn(h)))

# the slice of the lane, and as the lane saves it
def V0(+h: L.Here, +x: Me.St) -> Mm.Buffers:
  Qs.At(L.Here.l(h), Two(h), C.St.bs(x))

def Out(+h: L.Here, +x: Me.St) -> Mm.Buffers:
  So.Out(Two(h), C.St.vs(x), V0(h, x))

# the numbers of the turn
def Sized(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And(Gc.And(Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Two(h))), Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n))), Gc.And(M.Fits(L.Here.d(h), Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)), Gc.Le(U32.to_nat(Ts.D(C.St.vs(x), G.Fc())), 8n)))

# what the lane has
def Lane(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And(Gc.And(Ah.Cut(C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x))), {List.length(&2, U32, C.St.vs(x)) == 88n : Nat}), Gc.And(Iv.Lane(L.Here.l(h), Two(h), C.St.vs(x), C.St.bs(x), V0(h, x), C.St.bs(u)), Gc.And(I.Works(h, x), I.Saves(h, x, u))))

# what the state has
def State(+h: L.Here, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Data:
  Gc.And(Gc.And(I.Old(h, a, i, C.St.bs(u)), Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u))), Gc.And(St.Open(h, a, i, cs, C.St.bs(u)), {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}))

def Task(+h: L.Here, +x: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space) -> Data:
  Gc.And(Gc.And(Gc.And(S.Records.at(es, cs), Ah.Space.is(L.Here.l(h), cs, s)), Cl.Told(St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, es, Out(h, x))), Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), V0(h, x)))

def Ground(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space) -> Data:
  Gc.And(Gc.And(Sized(h, x, u), Lane(h, x, u)), Gc.And(State(h, u, a, i, cs, xs, ys, own, c, es), Task(h, x, a, i, cs, own, c, es, s)))

# LAW, open, of each kind
def Open.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Sk.Goes(h, x, u, a, Some{cs})

def told(+q0: L.Deed, rule: Open.law(q0), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), Me.St{vs, bs}) == q0 : L.Deed}, +hl: Gc.Le(1n+L.Here.l(h), 64n), +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)),
  +la: Iv.Lane(L.Here.l(h), Two(h), vs, bs, Qs.At(L.Here.l(h), Two(h), bs), C.St.bs(u)), +wk: I.Works(h, Me.St{vs, bs}), +sv: I.Saves(h, Me.St{vs, bs}, u), +st: State(h, u, a, i, cs, xs, ys, own, c, es), +sz: So.Sized(Two(h), Qs.At(L.Here.l(h), Two(h), bs)), +rm: Le.Room(vs), +ln: {List.length(&2, U32, vs) == 88n : Nat},
  tk: Bf.Task(i, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, c, es, cs, So.Out(Two(h), vs, Qs.At(L.Here.l(h), Two(h), bs)))) -> Sk.Goes(h, Me.St{vs, bs}, u, a, Some{cs}):
  match tk:
    case Tuple{+rc, Tuple{+to, Tuple{+s, Tuple{+sa, +wy}}}}:
      rule(h)(Me.St{vs, bs})(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(right)(me)(wi)(bd)(dq)((((((hl, Qs.room(L.Here.d(h), Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u), ft)), bo), (ft, Bf.few(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, vs, Qs.At(L.Here.l(h), Two(h), bs), sz, wy))), ((Bf.cut(vs, ln), ln), (la, (wk, sv)))),
        (st, (((rc, sa), to), Bf.on(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, vs, Qs.At(L.Here.l(h), Two(h), bs), sz, rm, ln, wy)))))

def found(+q0: L.Deed, rule: Open.law(q0), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), Me.St{vs, bs}) == q0 : L.Deed}, +hl: Gc.Le(1n+L.Here.l(h), 64n), +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)),
  +la: Iv.Lane(L.Here.l(h), Two(h), vs, bs, Qs.At(L.Here.l(h), Two(h), bs), C.St.bs(u)), +wk: I.Works(h, Me.St{vs, bs}), +sv: I.Saves(h, Me.St{vs, bs}, u), +st: State(h, u, a, i, cs, xs, ys, own, c, es), +tk: N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es)),
  z: Gc.And(Gc.And(Le.Room(vs), So.Sized(Two(h), Qs.At(L.Here.l(h), Two(h), bs))), S.View.of(C.St.bs(u), L.Here.l(h), Two(h), So.Out(Two(h), vs, Qs.At(L.Here.l(h), Two(h), bs))))) -> Sk.Goes(h, Me.St{vs, bs}, u, a, Some{cs}):
  ((+rm, +sz), +vu) = z
  told(q0, rule, h, vs, bs, u, a, i, cs, xs, ys, own, c, es, right, me, wi, bd, dq, hl, bo, ft, la, wk, sv, st, sz, rm, Lv.Known.len(h, Me.St{vs, bs}, Pl.known(h, Me.St{vs, bs}, wk)), Bf.task(i, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, c, es, cs, C.St.bs(u), So.Out(Two(h), vs, Qs.At(L.Here.l(h), Two(h), bs)), vu, tk))

def open(+q0: L.Deed, rule: Open.law(q0), h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed}, +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), +tl: Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), +op: St.Open(h, a, i, cs, C.St.bs(u)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()},
  +tk: N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es))) -> Sk.Goes(h, x, u, a, Some{cs}):
  match h x right me wi bd dq wk sv old tl op eq tk:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} right me +wi +bd +dq +wk +sv +old +tl +op +eq +tk:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +bo = {St.bounds(h, a, i, C.St.bs(u), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      +hl = {Rn.few(l, wd, wi, K.p2.snd({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo)) : Gc.Le(1n+l, 64n)}
      +ft = {St.fits(h, a, i, C.St.bs(u), old) : M.Fits(d, N.Prog.two(g), wd, C.St.bs(u))}
      +la = {Iv.lane(h, Me.St{vs, bs}, u, hl, hr, ft, sv, wk) : Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(u))}
      found(q0, rule, h, vs, bs, u, a, i, cs, xs, ys, own, c, es, right, me, wi, bd, dq, hl, bo, ft, la, wk, sv, ((old, tl), (op, eq)), tk, Pl.size.of(l, N.Prog.two(g), vs, bs, C.St.bs(u), la))

def run(+q0: L.Deed, rule: Open.law(q0)) -> St.Run.law(q0):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => right => me => +wi => +bd => +dq => +wk => +sv => +old => +tl => +op => +eq => +tk =>
    Inr{open(q0, rule, h, x, u, a, i, cs, xs, ys, own, c, es, right, me, wi, bd, dq, wk, sv, old, tl, op, eq, tk)}

# LEMMA
def turn(+q0: L.Deed, rule: Open.law(q0), halt: St.Halt.law(q0)) -> L.Turn.law(q0):
  Sk.turn(q0, St.steps(q0, run(q0, rule), halt, Sl.still()))

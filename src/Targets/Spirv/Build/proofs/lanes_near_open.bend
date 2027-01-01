# The state of the first lane before a turn
# =========================================
#
# Next.may.law of ./lanes_near_law.bend from two parts. In a state that the first lane may save it has a task and is on one of the three ways of ./lanes_inside_ahead.bend, or the program is in a stop. It is never in the state off, for that one has another epoch.
# On its way the entries are as ./lanes_near_ents.bend counts them.
#
# PREMISES:
#   Turn.law   the turn that the lane takes on its way
#   Stop.law   all that is asked, for the lane in a stop
# LEMMA may: then Next.may.law holds.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lane_cells.bend as Cz
import ./lanes_all.bend as Tl
import ./lanes_behind_empty.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_boots.bend as Bo
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_busy.bend as Bu
import ./lanes_inside_find.bend as Fi
import ./lanes_inside_law.bend as I
import ./lanes_inside_plain.bend as Pl
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_step.bend as St
import ./lanes_inside_view.bend as Iv
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_proof.bend as Lp
import ./lanes_lane_vars.bend as Lv
import ./lanes_main.bend as M
import ./lanes_near_ents.bend as Ne
import ./lanes_near_law.bend as Nl
import ./lanes_near_pass.bend as Np
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_rest_all.bend as Al
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_went.bend as We

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The two premises
# ----------------

# LAW, open
def Turn.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> {L.Here.l(h) == 0n : Nat} ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> N.Means(I.Tn(h), a) & Np.Turning(L.Here.two(h), C.St.vs(x), C.St.bs(x))

# LAW, open
def Stop.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> {L.Here.l(h) == 0n : Nat} -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> I.Works(h, x) -> I.Saves(h, x, u) -> I.Old(h, a, i, C.St.bs(u)) ->
    Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)) -> L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)) -> N.Means(I.Tn(h), a) & Nl.May(L.Here.two(h), C.St.vs(x), C.St.bs(x))

# The lane on its way
# -------------------

def Stands(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Data:
  Hp.Ex(S.Space, s => Gc.And(Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), K.P2(Nl.Ents(C.St.vs(x)), Nl.Low(C.St.vs(x), G.Fc()))))

def told(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +hl: Gc.Le(1n+L.Here.l(h), 64n), +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), Bg.Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)),
  +la: Iv.Lane(L.Here.l(h), Bg.Two(h), vs, bs, Qs.At(L.Here.l(h), Bg.Two(h), bs), C.St.bs(u)), +wk: I.Works(h, Me.St{vs, bs}), +sv: I.Saves(h, Me.St{vs, bs}, u), +st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +sz: So.Sized(Bg.Two(h), Qs.At(L.Here.l(h), Bg.Two(h), bs)), +rm: Le.Room(vs), +ln: {List.length(&2, U32, vs) == 88n : Nat},
  tk: Bf.Task(i, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, c, es, cs, So.Out(Bg.Two(h), vs, Qs.At(L.Here.l(h), Bg.Two(h), bs)))) -> Stands(h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es):
  match tk:
    case Tuple{+rc, Tuple{+to, Tuple{+s, Tuple{+sa, +wy}}}}:
      +v = Qs.At(L.Here.l(h), Bg.Two(h), bs)
      +g = St.Prog(I.Tn(h))
      (s, ((((((hl, Qs.room(L.Here.d(h), Bg.Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u), ft)), bo), (ft, Bf.few(i, g, L.Here.l(h), own, c, es, cs, s, vs, v, sz, wy))), ((Bf.cut(vs, ln), ln), (la, (wk, sv)))),
        (st, (((rc, sa), to), Bf.on(i, g, L.Here.l(h), own, c, es, cs, s, vs, v, sz, rm, ln, wy)))), Ne.on.way(i, g, L.Here.l(h), own, c, es, cs, s, L.Here.n(h), vs, bs, v, rm, sz, Be.knows(h, Me.St{vs, bs}, wk), wy)))

def found(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +hl: Gc.Le(1n+L.Here.l(h), 64n), +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), Bg.Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)),
  +la: Iv.Lane(L.Here.l(h), Bg.Two(h), vs, bs, Qs.At(L.Here.l(h), Bg.Two(h), bs), C.St.bs(u)), +wk: I.Works(h, Me.St{vs, bs}), +sv: I.Saves(h, Me.St{vs, bs}, u), +st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +tk: N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es)),
  z: Gc.And(Gc.And(Le.Room(vs), So.Sized(Bg.Two(h), Qs.At(L.Here.l(h), Bg.Two(h), bs))), S.View.of(C.St.bs(u), L.Here.l(h), Bg.Two(h), So.Out(Bg.Two(h), vs, Qs.At(L.Here.l(h), Bg.Two(h), bs))))) -> Stands(h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es):
  ((+rm, +sz), +vu) = z
  told(h, vs, bs, u, a, i, cs, xs, ys, own, c, es, hl, bo, ft, la, wk, sv, st, sz, rm, Lv.Known.len(h, Me.St{vs, bs}, Pl.known(h, Me.St{vs, bs}, wk)), Bf.task(i, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, c, es, cs, C.St.bs(u), So.Out(Bg.Two(h), vs, Qs.At(L.Here.l(h), Bg.Two(h), bs)), vu, tk))

# LEMMA
def stands(h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +wi: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), +tl: Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), +op: St.Open(h, a, i, cs, C.St.bs(u)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()},
  +tk: N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es))) -> Stands(h, x, u, a, i, cs, xs, ys, own, c, es):
  match h x wi wk sv old tl op eq tk:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} +wi +wk +sv +old +tl +op +eq +tk:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +bo = {St.bounds(h, a, i, C.St.bs(u), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      +hl = {Rn.few(l, wd, wi, K.p2.snd({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo)) : Gc.Le(1n+l, 64n)}
      +ft = {St.fits(h, a, i, C.St.bs(u), old) : M.Fits(d, N.Prog.two(g), wd, C.St.bs(u))}
      +la = {Iv.lane(h, Me.St{vs, bs}, u, hl, hr, ft, sv, wk) : Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(u))}
      found(h, vs, bs, u, a, i, cs, xs, ys, own, c, es, hl, bo, ft, la, wk, sv, ((old, tl), (op, eq)), tk, Pl.size.of(l, N.Prog.two(g), vs, bs, C.St.bs(u), la))

# What is known with the meaning, for some cells
# ----------------------------------------------

def Out(+h: L.Here, +x: Me.St, +a: S.All) -> Type:
  N.Means(I.Tn(h), a) & Nl.May(L.Here.two(h), C.St.vs(x), C.St.bs(x))

def both(+h: L.Here, +x: Me.St, +a: S.All, +en: K.P2(Nl.Ents(C.St.vs(x)), Nl.Low(C.St.vs(x), G.Fc())), o: N.Means(I.Tn(h), a) & Np.Turning(L.Here.two(h), C.St.vs(x), C.St.bs(x))) -> Out(h, x, a):
  match o:
    case Tuple{me, +t}:
      (me, (t, en))

def on.way(turn: Turn.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), s: Stands(h, x, u, a, i, cs, xs, ys, own, c, es)) -> Out(h, x, a):
  match s:
    case Tuple{+s, Tuple{+gr, +en}}:
      both(h, x, a, en, turn(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(l0)(right)(me)(wi)(bd)(gr))

def Hz(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers) -> L.Here:
  St.H(N.Turn{g, q, sp, r, e, wd}, d, 0n, w0, most, b, j0, b0)

def on(turn: Turn.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +wi: I.Wide(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0)), +bd: L.Bounds(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0)), +wk: I.Works(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x), +sv: I.Saves(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, u), +old: I.Old(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), a, i, C.St.bs(u)), +tl: Bu.Told(0n, N.Prog.two(g), C.St.bs(u)), +body: L.Body.far(Some{i}, N.Turn{g, q, sp, r, e, wd}, 0n, a, cs, C.St.bs(u), m, p, k, c), +rd: Al.Reads(N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, cs, C.St.bs(u), m, p, k, c), f: Fi.Found(Some{i}, N.All.tasks(a), 0n, g, e, S.Said.ids(N.All.said(a)), cs, C.St.bs(u))) -> Out(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, a):
  match f:
    case Tuple{+xs, Tuple{+ys, Tuple{+own, Tuple{+cl, Tuple{+es, Tuple{+eq, +go}}}}}}:
      on.way(turn, Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, u, a, i, cs, xs, ys, own, cl, es, {==}, right, me, wi, bd, stands(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, u, a, i, cs, xs, ys, own, cl, es, wi, wk, sv, old, tl, Inl{(m, (p, (k, (c, (body, rd)))))}, eq, go))

def kinds(turn: Turn.law(), stop: Stop.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +wi: I.Wide(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0)), +bd: L.Bounds(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0)), +wk: I.Works(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x), +sv: I.Saves(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, u), +old: I.Old(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), a, i, C.St.bs(u)), +tl: Bu.Told(0n, N.Prog.two(g), C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), w: Sk.Cells(), o: Sk.With(w, Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), i, a, C.St.bs(u))) -> Out(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, a):
  match w o:
    case Some{+cs} Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+body, +rd}}}}}}:
      on(turn, g, q, sp, r, e, wd, d, w0, most, b, j0, b0, x, u, a, i, cs, m, p, k, c, right, me, wi, bd, wk, sv, old, tl, body, rd, St.found.on(0n, g, q, sp, r, e, wd, d, a, i, C.St.bs(u), cs, m, p, k, c, {==}, ft, tl, Unit{}, body))
    case Some{+cs} Inr{+o}:
      Empty.absurd(Out(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, a), St.no.off(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, x, u, hr, ft, sv, St.off.epoch(Some{i}, g, q, sp, r, e, wd, 0n, w0, a, C.St.bs(u), (cs, o)), wk))
    case None{} +o:
      stop(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0))(x)(u)(a)(i)({==})(right)(me)(wi)(bd)(wk)(sv)(old)(tl)(o)

def first(l: Nat, turn: Turn.law(), stop: Stop.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +l0: {l == 0n : Nat}, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +wi: I.Wide(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0)), +bd: L.Bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0)), +wk: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), x), +sv: I.Saves(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), x, u), +old: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(u)),
  +bo: Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +w: Sk.Cells(), +o: Sk.With(w, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), i, a, C.St.bs(u))) -> Out(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), x, a):
  match l l0 wi bd wk sv old o:
    case 0n _ +wi +bd +wk +sv +old +o:
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      kinds(turn, stop, g, q, sp, r, e, wd, d, w0, most, b, j0, b0, x, u, a, i, right, me, wi, bd, wk, sv, old, Bu.told(Hz(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, x, u, {==}, hr, ft, sv, wk), hr, ft, w, o)
    case 1n++n +l0 _ _ _ _ _ _:
      K.ff(Out(St.H(N.Turn{g, q, sp, r, e, wd}, d, 1n+n, w0, most, b, j0, b0), x, a), Equal.cong(Nat, Bool, z => Cz.is_zero(z), 1n+n, 0n, l0))

def open(h: L.Here, turn: Turn.law(), stop: Stop.law(), +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), o: Sk.With.any(h, i, a, C.St.bs(u))) -> Out(h, x, a):
  match h l0 right me wi bd wk sv old o:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} +l0 right me +wi +bd +wk +sv +old Tuple{+w, +o}:
      first(l, turn, stop, g, q, sp, r, e, wd, d, w0, most, b, j0, b0, x, u, a, i, l0, right, me, wi, bd, wk, sv, old, St.bounds(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(u), old), St.fits(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(u), old), w, o)

# Together
# --------

def back(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +wk: I.Works(h, x), +kn: Gc.And(L.Known(h, x), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), x)), +sv: I.Saves(h, x, u), +op: I.Opened(h, i, a, C.St.bs(u)), +ft: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)), +sz: Bo.Sizes(L.Here.bs(h), C.St.bs(u)), +nr: Gc.And(We.Near(L.Here.most(h), i), L.Walked(False{}, L.Here.l(h), i)), +we: I.Went(False{}, h, a, i, C.St.bs(u)), o: Out(h, x, a)) -> L.Works(h, x) & Nl.May(L.Here.two(h), C.St.vs(x), C.St.bs(x)):
  match o:
    case Tuple{me, +m}:
      ((wk, (kn, (u, (sv, (a, (i, (me, (op, (ft, (sz, (nr, we))))))))))), m)

def state(turn: Turn.law(), stop: Stop.law(), +h: L.Here, +x: Me.St, +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), +wi: I.Wide(h), +bd: L.Bounds(h), w: L.Works(h, x)) -> L.Works(h, x) & Nl.May(L.Here.two(h), C.St.vs(x), C.St.bs(x)):
  match w:
    case Tuple{+wk, Tuple{+kn, Tuple{+u, Tuple{+sv, Tuple{+a, Tuple{+i, Tuple{me, Tuple{+op, Tuple{+ft, Tuple{+sz, Tuple{Tuple{+ne, +wd}, +we}}}}}}}}}}}:
      back(h, x, u, a, i, wk, kn, sv, op, ft, sz, (ne, wd), we, open(h, turn, stop, x, u, a, i, l0, right, me, wi, bd, wk, sv, (op, (ft, (sz, (ne, we)))), Sk.cells.of(h, i, a, C.St.bs(u), op)))

# LEMMA
def may(turn: Turn.law(), stop: Stop.law()) -> Nl.Next.may.law():
  +h => +x => +l0 => right => +wi => +bd => w => state(turn, stop, h, x, l0, right, wi, bd, w)

# The ground of a lane, from its state by parts
# =============================================
#
# lanes_inside_step.bend and lanes_behind_ground.bend open the state for the law of a kind. Here the result is plain data, for who proves another thing of the turn. LEMMA stands: a lane that works has a task and its Ground, or the program stops and the lane is the first one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_saves_on.bend as So
import ./lanes_quits_saves.bend as Qs
import ./lanes_lane_vars.bend as Lv
import ./lanes_inside_law.bend as I
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_busy.bend as Bu
import ./lanes_inside_step.bend as St
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_plain.bend as Pl
import ./lanes_stay_kind.bend as Sk
import ./lanes_rest_all.bend as Al
import ./lanes_lane_call.bend as Lc
import ./lanes_inside_find.bend as Fi
import ./lanes_inside_open.bend as Op
import ./lanes_behind_ground.bend as Bg

# What the state says for some cells
# ----------------------------------

# the lane has the task of the call c
def Task(+h: L.Here, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bg.Es()) -> Data:
  Gc.And(St.Open(h, a, i, cs, C.St.bs(u)), Gc.And({N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()},
    N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es))))

def Tasks(+h: L.Here, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells) -> Data:
  Hp.Ex(St.Ts(), xs => Hp.Ex(St.Ts(), ys => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(Bg.Es(), es => Task(h, u, a, i, cs, xs, ys, own, c, es))))))

# or the program stops, and the lane is the first one
def Has(w: Sk.Cells(), +h: L.Here, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  match w:
    case Some{+cs}:
      Tasks(h, u, a, i, cs)
    case None{}:
      Gc.And({L.Here.l(h) == 0n : Nat}, L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)))

# The cases, as in ./lanes_inside_step.bend
# -----------------------------------------

def on.run(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: St.Ts(), +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +body: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, sd, ck}, cs, C.St.bs(u), m, p, k, c), +rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, cs, C.St.bs(u), m, p, k, c), fo: Fi.Found(Some{i}, ts, l, g, e, S.Said.ids(sd), cs, C.St.bs(u))) -> Tasks(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i, cs):
  (+xs, (+ys, (+own, (+cl, (+es, (+eq, +go)))))) = fo
  (xs, (ys, (own, (cl, (es, (Inl{(m, (p, (k, (c, (body, rd)))))}, (eq, go)))))))

def off.run(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +n: Nat, +t0: S.Task, +ts: St.Ts(), +cs: S.Cells, +of: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{Con{t0, ts}, sd, ck}, C.St.bs(u), cs), fo: Fi.Found(None{}, ts, 1n+n, g, e, S.Said.ids(sd), cs, C.St.bs(u))) -> Tasks(St.H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), u, S.All{Con{t0, ts}, sd, ck}, i, cs):
  (+xs, (+ys, (+own, (+cl, (+es, (+eq, +go)))))) = fo
  +at = {Tl.Tasks.at(xs, Nc.Runs(1n+n, own, cl, es), ys) : St.Ts()}
  (Con{t0, xs}, (ys, (own, (cl, (es, (Inr{of}, (Equal.cong(St.Ts(), St.Ts(), +z => Con{t0, z}, ts, at, eq), St.numbered(i, n, g, own, cl, es, e, S.Said.ids(sd), cs, C.St.bs(u), go))))))))

def off.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +n: Nat, +ts: St.Ts(), +cs: S.Cells, +of: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{ts, sd, ck}, C.St.bs(u), cs), fo: Fi.Found(None{}, S.Tasks.rest(ts), 1n+n, g, e, S.Said.ids(sd), cs, C.St.bs(u))) -> Tasks(St.H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i, cs):
  match ts of fo:
    case Nil{} _ fo:
      St.off.none(g, e, n, S.Said.ids(sd), cs, C.St.bs(u), Tasks(St.H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), u, S.All{Nil{}, sd, ck}, i, cs), fo)
    case Con{+t0, +rest} +of fo:
      off.run(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, n, t0, rest, cs, of, fo)

def off.any(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +ts: St.Ts(), +wk: I.Works(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)), +cs: S.Cells, +h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u), cs)) -> Tasks(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i, cs):
  match l wk su to hl ep h:
    case 0n +wk +su _ _ _ +h:
      Empty.absurd(Tasks(St.H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i, cs), St.no.off(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, hr, ft, su, St.off.epoch(Some{i}, g, q, s, r, e, wd, 0n, w0, S.All{ts, sd, ck}, C.St.bs(u), (cs, h)), wk))
    case 1n++n +wk +su +to +hl +ep +h:
      off.at(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, n, ts, cs, h, St.found.off(g, q, s, r, e, wd, d, n, w0, S.All{ts, sd, ck}, i, C.St.bs(u), cs, hl, ft, to, ep, h))

def stop.any(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +ts: St.Ts(), +wk: I.Works(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)), +h: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u))) -> Has(None{}, St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i):
  match l wk su to hl ep h:
    case 0n _ _ _ _ _ +h:
      ({==}, h)
    case 1n++n _ _ +to +hl +ep +h:
      St.no.stop(g, q, s, r, e, wd, d, n, w0, S.All{ts, sd, ck}, i, C.St.bs(u), Has(None{}, St.H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i), hl, ft, to, ep, h)

def on.any(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: St.Ts(), +wk: I.Works(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)), +cs: S.Cells, h: Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u), cs)) -> Tasks(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i, cs):
  match h:
    case Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+body, +rd}}}}}:
      on.run(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, cs, m, p, k, c, body, rd, St.found.on(l, g, q, s, r, e, wd, d, S.All{ts, sd, ck}, i, C.St.bs(u), cs, m, p, k, c, hl, ft, to, ep, body))

def kinds(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: St.Ts(), +wk: I.Works(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)), w: Sk.Cells(), h: Sk.With(w, St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), i, S.All{ts, sd, ck}, C.St.bs(u))) -> Has(w, St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i):
  match w h:
    case Some{+cs} Inl{o}:
      on.any(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, wk, su, to, hl, ft, hr, ep, cs, o)
    case Some{+cs} Inr{o}:
      off.any(l, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, ts, wk, su, to, hl, ft, hr, ep, cs, o)
    case None{} o:
      stop.any(l, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, ts, wk, su, to, hl, ft, hr, ep, o)

def of.told(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: St.Ts(), +wk: I.Works(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +old: I.Old(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Sk.Cells(), o: Sk.With(w, St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), i, S.All{ts, sd, ck}, C.St.bs(u))) -> Has(w, St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), u, S.All{ts, sd, ck}, i):
  match old:
    case Tuple{Tuple{Tuple{_, _}, Tuple{+ep, _}}, _}:
      kinds(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, wk, su, to, hl, ft, hr, ep, w, o)

# LEMMA
def has(h: L.Here, +x: Me.St, +u: Me.St, a: S.All, +i: N.Far, +le: I.Wide(h), +wk: I.Works(h, x), +su: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), +w: Sk.Cells(), o: Sk.With(w, h, i, a, C.St.bs(u)), +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(I.Tn(h)), C.St.bs(u))) -> Gc.And(Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), Has(w, h, u, a, i)):
  match h a le wk su old o bo ft:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j, +b0} S.All{+ts, +sd, +ck} +le +wk +su +old o Tuple{+hr, +hw} +ft:
      +hl = {K.le.trans(1n+l, wd, 64n, le, hw) : Gc.Le(1n+l, 64n)}
      +to = {Bu.told(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, x, u, hl, hr, ft, su, wk) : Bu.Told(l, N.Prog.two(g), C.St.bs(u))}
      (to, of.told(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, wk, su, old, to, ft, hl, hr, w, o))

# What the lane has
# -----------------

def Grounds(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bg.Es()) -> Data:
  Hp.Ex(S.Space, s => Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s))

def told(+h: L.Here, +vs: Bg.Vs(), +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bg.Es(), +hl: Gc.Le(1n+L.Here.l(h), 64n), +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), Bg.Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)),
  +la: Iv.Lane(L.Here.l(h), Bg.Two(h), vs, bs, Qs.At(L.Here.l(h), Bg.Two(h), bs), C.St.bs(u)), +wk: I.Works(h, Me.St{vs, bs}), +sv: I.Saves(h, Me.St{vs, bs}, u), +st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +sz: So.Sized(Bg.Two(h), Qs.At(L.Here.l(h), Bg.Two(h), bs)), +rm: Le.Room(vs), +ln: {List.length(&2, U32, vs) == 88n : Nat},
  tk: Bf.Task(i, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, c, es, cs, So.Out(Bg.Two(h), vs, Qs.At(L.Here.l(h), Bg.Two(h), bs)))) -> Grounds(h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es):
  match tk:
    case Tuple{+rc, Tuple{+to, Tuple{+s, Tuple{+sa, +wy}}}}:
      (s, ((((((hl, Qs.room(L.Here.d(h), Bg.Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u), ft)), bo), (ft, Bf.few(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, vs, Qs.At(L.Here.l(h), Bg.Two(h), bs), sz, wy))), ((Bf.cut(vs, ln), ln), (la, (wk, sv)))),
        (st, (((rc, sa), to), Bf.on(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, vs, Qs.At(L.Here.l(h), Bg.Two(h), bs), sz, rm, ln, wy))))))

def sized(+h: L.Here, +vs: Bg.Vs(), +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bg.Es(), +hl: Gc.Le(1n+L.Here.l(h), 64n), +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), Bg.Two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)),
  +la: Iv.Lane(L.Here.l(h), Bg.Two(h), vs, bs, Qs.At(L.Here.l(h), Bg.Two(h), bs), C.St.bs(u)), +wk: I.Works(h, Me.St{vs, bs}), +sv: I.Saves(h, Me.St{vs, bs}, u), +st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +tk: N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es)),
  z: Gc.And(Gc.And(Le.Room(vs), So.Sized(Bg.Two(h), Qs.At(L.Here.l(h), Bg.Two(h), bs))), S.View.of(C.St.bs(u), L.Here.l(h), Bg.Two(h), So.Out(Bg.Two(h), vs, Qs.At(L.Here.l(h), Bg.Two(h), bs))))) -> Grounds(h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es):
  ((+rm, +sz), +vu) = z
  told(h, vs, bs, u, a, i, cs, xs, ys, own, c, es, hl, bo, ft, la, wk, sv, st, sz, rm, Lv.Known.len(h, Me.St{vs, bs}, Pl.known(h, Me.St{vs, bs}, wk)), Bf.task(i, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, c, es, cs, C.St.bs(u), So.Out(Bg.Two(h), vs, Qs.At(L.Here.l(h), Bg.Two(h), bs)), vu, tk))

def ground.at(h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bg.Es(), +wi: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), +tl: Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), tk: Task(h, u, a, i, cs, xs, ys, own, c, es)) -> Grounds(h, x, u, a, i, cs, xs, ys, own, c, es):
  match h x wi wk sv old tl tk:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} +wi +wk +sv +old +tl Tuple{+op, Tuple{+eq, +go}}:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +bo = {St.bounds(h, a, i, C.St.bs(u), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      +hl = {Rn.few(l, wd, wi, K.p2.snd({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo)) : Gc.Le(1n+l, 64n)}
      +ft = {St.fits(h, a, i, C.St.bs(u), old) : M.Fits(d, N.Prog.two(g), wd, C.St.bs(u))}
      +la = {Iv.lane(h, Me.St{vs, bs}, u, hl, hr, ft, sv, wk) : Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(u))}
      sized(h, vs, bs, u, a, i, cs, xs, ys, own, c, es, hl, bo, ft, la, wk, sv, ((old, tl), (op, eq)), go, Pl.size.of(l, N.Prog.two(g), vs, bs, C.St.bs(u), la))

# LEMMA. The state of a lane that works, by its parts, or the program stops
def Stands(w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  match w:
    case Some{+cs}:
      Hp.Ex(St.Ts(), xs => Hp.Ex(St.Ts(), ys => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(Bg.Es(), es => Grounds(h, x, u, a, i, cs, xs, ys, own, c, es))))))
    case None{}:
      Gc.And({L.Here.l(h) == 0n : Nat}, L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)))

def stands.of(w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +wi: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), k: Gc.And(Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), Has(w, h, u, a, i))) -> Stands(w, h, x, u, a, i):
  match w k:
    case Some{+cs} Tuple{+tl, Tuple{+xs, Tuple{+ys, Tuple{+own, Tuple{+c, Tuple{+es, +tk}}}}}}:
      (xs, (ys, (own, (c, (es, ground.at(h, x, u, a, i, cs, xs, ys, own, c, es, wi, wk, sv, old, tl, tk))))))
    case None{} Tuple{_, k}:
      k

def stands(+w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +wi: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), o: Sk.With(w, h, i, a, C.St.bs(u))) -> Stands(w, h, x, u, a, i):
  stands.of(w, h, x, u, a, i, wi, wk, sv, old, has(h, x, u, a, i, wi, wk, sv, old, w, o, St.bounds(h, a, i, C.St.bs(u), old), St.fits(h, a, i, C.St.bs(u), old)))

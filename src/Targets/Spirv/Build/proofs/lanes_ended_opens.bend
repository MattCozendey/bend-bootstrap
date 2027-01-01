# The way of a lane whose work nobody needs any more, from the laws that are left
# ===============================================================================
#
# LEMMA ended: Way.at of ./lanes_stay_ways.bend for the way ended, whole, from the premises of ./lanes_ended_case.bend: Reads.law, Took.law, Ends.law and Facts.law. The state is opened as in ./lanes_left_after.bend.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_bridge.bend as Br
import ./lanes_ended_after.bend as Af
import ./lanes_ended_case.bend as Ec
import ./lanes_ended_law.bend as Lw2
import ./lanes_ended_start.bend as Dx
import ./lanes_ended_way.bend as Wy2
import ./lanes_inside_find.bend as If
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_after.bend as Lf
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_left_given.bend as Gv
import ./lanes_left_law.bend as Ll
import ./lanes_left_read_law.bend as Rl
import ./lanes_left_shared.bend as Sh
import ./lanes_left_starts.bend as Ls
import ./lanes_left_ways_join.bend as Lj
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nx
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_reads.bend as Lr
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_room_task.bend as Rt
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_waits_on.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_went.bend as We
import ./lanes_works_task.bend as Fi
import ./lanes_works_marks.bend as Wm

def Xs() -> Data:
  List<&2, U32>


def Ran(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  Sigma<&2, &1, Me.St, y => Gc.And({La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>}, Bt.Vars.has(C.St.vs(y), Ma.Run(), 0)) & Aa.Saved(True{}, h, wc, u0, y)>

# The task of the lane
# --------------------

def not.none(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +k: Nat, +cx: Ss.Call, +es: List<&2, S.Entry>, +said: List<&2, Nat>, +cl: S.Cells, +cs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+k, N.Prog.two(g), cs), h: N.Task.goes.far(ix, g, e, said, cl, cs, Nx.Runs(1n+k, None{}, cx, es))) -> Empty:
  match h:
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+a, _}, _}}}}}:
      If.one(0, 1n+k, N.Prog.two(g), cs, v, Empty, sm, vw, wk, a, {==})

def is.nil(xs: Re.Tasks()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def first(-G: Type, +w: S.Task, +ts: Re.Tasks(), +xs: Re.Tasks(), e: {Nil{} == List.append(&2, S.Task, xs, Con{w, ts}) : Re.Tasks()}) -> G:
  match xs e:
    case Nil{} e:
      Empty.absurd(G, K.ft(Empty, Equal.cong(Re.Tasks(), Bool, z => is.nil(z), Nil{}, Con{w, ts}, e)))
    case Con{+x, +r} e:
      Empty.absurd(G, K.ft(Empty, Equal.cong(Re.Tasks(), Bool, z => is.nil(z), Nil{}, Con{x, List.append(&2, S.Task, r, Con{w, ts})}, e)))

def many.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ld: S.Tasks.lead(N.All.tasks(a)), +ea: {N.All.tasks(a) == List.append(&2, S.Task, xs, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys}) : Re.Tasks()}, +go: N.Task.goes.far(Some{j}, g, e, S.Said.ids(N.All.said(a)), cl, cs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es))) -> Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl):
  match xs ea:
    case Nil{} +ea:
      Empty.absurd(Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl), (%ea : S.Tasks.lead(_); ld))
    case Con{+t, +xs2} +ea:
      (t, (xs2, (ys, (id, (o, (fs, (cx, (es, (ea, go)))))))))

def many(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +ld: S.Tasks.lead(N.All.tasks(a)), +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+k, N.Prog.two(g), cs), h: If.Found(Some{j}, N.All.tasks(a), 1n+k, g, e, S.Said.ids(N.All.said(a)), cl, cs)) -> Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl):
  match h:
    case Tuple{+xs, Tuple{+ys, Tuple{None{}, Tuple{+cx, Tuple{+es, Tuple{_, +go}}}}}}:
      Empty.absurd(Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl), not.none(Some{j}, g, e, k, cx, es, S.Said.ids(N.All.said(a)), cl, cs, sm, wk, go))
    case Tuple{+xs, Tuple{+ys, Tuple{Some{S.Own{+id, +o, +fs}}, Tuple{+cx, Tuple{+es, Tuple{+ea, +go}}}}}}:
      many.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, xs, ys, id, o, fs, cx, es, ld, ea, go)

def few.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, ea: {S.Tasks.rest(N.All.tasks(a)) == List.append(&2, S.Task, xs, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys}) : Re.Tasks()}, go: N.Task.goes.far(None{}, g, e, S.Said.ids(N.All.said(a)), cl, cs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es))) -> Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, False{}, cl):
  match a ea go:
    case S.All{Nil{}, +ss, +ck} +ea _:
      first(Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, S.All{Nil{}, ss, ck}, j, us, vs, bs, cs, False{}, cl), Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys, xs, ea)
    case S.All{Con{+t, +ts}, +ss, +ck} +ea +go:
      (t, (xs, (ys, (id, (o, (fs, (cx, (es, (Equal.cong(Re.Tasks(), Re.Tasks(), z => Con{t, z}, ts, List.append(&2, S.Task, xs, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys}), ea), go)))))))))

def few(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+k, N.Prog.two(g), cs), h: If.Found(None{}, S.Tasks.rest(N.All.tasks(a)), 1n+k, g, e, S.Said.ids(N.All.said(a)), cl, cs)) -> Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, False{}, cl):
  match h:
    case Tuple{+xs, Tuple{+ys, Tuple{None{}, Tuple{+cx, Tuple{+es, Tuple{_, +go}}}}}}:
      Empty.absurd(Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, False{}, cl), not.none(None{}, g, e, k, cx, es, S.Said.ids(N.All.said(a)), cl, cs, sm, wk, go))
    case Tuple{+xs, Tuple{+ys, Tuple{Some{S.Own{+id, +o, +fs}}, Tuple{+cx, Tuple{+es, Tuple{+ea, +go}}}}}}:
      few.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, xs, ys, id, o, fs, cx, es, ea, go)

# The pass and the save
# ---------------------

def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, h: Ec.Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1)) -> Gc.And({La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{Me.St{yv, c1}} : Maybe<&2, Me.St>}, Bt.Vars.has(yv, Ma.Run(), 0)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+r, _}, Tuple{_, Tuple{_, Tuple{+r0, _}}}}}}}}:
      (r, r0)

def closes(facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), +mi: Ec.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es), +re: Ec.Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1), +tk: Ec.Took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1, v2, zv, y, w), h: Hp.Ex(S.Cells, ds => Ec.Ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, w, ds)), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+ds, Tuple{+st, Tuple{+lf, +ce}}}:
      +sv = {Af.saves(g, k, cl, id, es, As.Gives(xv, 1n+k), c, cs, yv, c1, v2, zv, y, w, tk) : {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{yv, c1}) == Some{Me.St{zv, w}} : Maybe<&2, Me.St>}}
      (Me.St{yv, c1}, (went(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1, re), facts(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(tn)(t)(xs)(ys)(id)(o)(fs)(cx)(es)(xv)(p)(fc)(yv)(c1)(zv)(w)(ca)(mi)(re)(sv)(Af.closes(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, v2, zv, y, w, ds, ca, mi, st, lf, ce, tk, m))))

def saved(ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), +mi: Ec.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es), +re: Ec.Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1), h: Ec.Some.took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+v2, Tuple{+zv, Tuple{+y, Tuple{+w, +tk}}}}:
      closes(facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, v2, zv, y, w, ca, mi, re, tk, ends(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(tn)(t)(xs)(ys)(id)(o)(fs)(cx)(es)(xv)(p)(fc)(yv)(c1)(v2)(zv)(y)(w)(ca)(mi)(re)(tk), m)

def read(took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), +mi: Ec.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es), h: Ec.Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+xv, Tuple{+p, Tuple{+fc, Tuple{+yv, Tuple{+c1, +re}}}}}:
      saved(ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, ca, mi, re, took(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(tn)(t)(xs)(ys)(id)(o)(fs)(cx)(es)(xv)(p)(fc)(yv)(c1)(ca)(mi)(re), m)

def split(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), h: Ec.Some.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+t, Tuple{+xs, Tuple{+ys, Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{+cx, Tuple{+es, +mi}}}}}}}}:
      read(took, ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, ca, mi, reads(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(tn)(t)(xs)(ys)(id)(o)(fs)(cx)(es)(ca)(mi), m)

# The state opened
# ----------------

# what the lane read on the boards, and how many lanes it read
def seen.exact(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, h: La.Boarded(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs})) -> Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs):
  match h:
    case Inl{+x}:
      Inl{x}
    case Inr{Tuple{+xs, Tuple{+sh, Tuple{+ln, Tuple{+br, _}}}}}:
      Inr{(xs, ((%Sh.is.one(c) : Bt.Shown(xs, 0n, bs, N.Prog.two(g), _, e); sh), (ln, br)))}

def says(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Wy2.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: If.Works(1n+k, N.Prog.two(g), bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v))) -> If.Works(1n+k, N.Prog.two(g), cs):
  Sh.link(N.Prog.two(g), 1n+k, bs, cs, 17n, 17, 1, Rl.small(N.Prog.two(g), wd, bs, gv), K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), {==}, {==}, vx, sa)

def pre(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Wy2.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: If.Works(1n+k, N.Prog.two(g), bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +b: Bool, +cl: S.Cells, +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +re: Rd.State(a, g, cl, cs), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl):
  +two = N.Prog.two(g)
  ((Qs.room(d, two, wd, bs, fi), (l64, (tw, (ep, kn)))), (ho, ((Rl.small(two, wd, bs, gv), ((Lj.whole(two, wd, bs, cs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv), K.p2.snd(M.Whole(bs, 1), Gc.Le(wd, 64n), Wn.whole.of(d, two, wd, bs, fi))), (says(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, vx), re))), mo)))

def on(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +cl: S.Cells, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Wy2.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: If.Works(1n+k, N.Prog.two(g), bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: Wz.Mid.on(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs, cl), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, Tuple{Tuple{+ot, +mr}, Tuple{Tuple{+rn, +dl}, +fb}}}}}}:
      +two = N.Prog.two(g)
      +ri = {Lf.seen(two, 1n+k, cs, Ca.one(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, N.All.tasks(a), cl, cs, p, n, z, l64, ot)) : Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v))}
      +wk = {says(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, ri) : If.Works(1n+k, two, cs)}
      split(reads, took, ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl, tn, (pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, fi, ho, True{}, cl, ri, Ca.state(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, Lj.whole(two, wd, bs, cs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv), ot), (m0, (p, (n, (z, ((ot, mr), ((rn, dl), fb))))))), (dc, (sy, rd))),
        many(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, Rl.once(Some{j}, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, N.All.tasks(a), cl, cs, p, n, z, ot), Rl.small(two, wd, bs, gv), wk, Fi.on(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, cl, cs, p, n, z, l64, Rl.small(two, wd, bs, gv), Sh.link(two, 1n+k, bs, cs, 47n, G.At.epoch(), e, Rl.small(two, wd, bs, gv), K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), {==}, {==}, ri, ep), wk, ot)), m)

def off(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +cl: S.Cells, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Wy2.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: If.Works(1n+k, N.Prog.two(g), bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: Wz.Mid.off(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs, cl), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+p, Tuple{+n, Tuple{+z, Tuple{_, Tuple{+ot, Tuple{Tuple{+bk, +bq}, Tuple{Tuple{+rn, Tuple{+dl, +op}}, Tuple{+st, Tuple{+er, Tuple{+ft, Tuple{+ba, Tuple{+lt, +ls}}}}}}}}}}}}:
      +two = N.Prog.two(g)
      +ri = {Lf.seen(two, 1n+k, cs, Ca.one(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, l64, ot)) : Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v))}
      +wk = {says(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, ri) : If.Works(1n+k, two, cs)}
      split(reads, took, ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, False{}, cl, tn, (pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, fi, ho, False{}, cl, ri, Ca.state(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, Lj.whole(two, wd, bs, cs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv), ot),
          (p, (n, (z, (ot, ((rn, dl), (((bk, bq), ft), (op, (st, (er, (ba, (lt, ls)))))))))))), (dc, (sy, rd))),
        few(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, Rl.small(two, wd, bs, gv), wk, Fi.off(g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, cl, cs, p, n, z, l64, Rl.small(two, wd, bs, gv), Sh.link(two, 1n+k, bs, cs, 47n, G.At.epoch(), e, Rl.small(two, wd, bs, gv), K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), {==}, {==}, ri, ep), wk, ot)), m)

def halted(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +ds: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +ks: Ks.Same(ds, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Wy2.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: If.Works(1n+k, N.Prog.two(g), bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), h: N.Mid.stop.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, ds)) -> Empty:
  match h:
    case Tuple{Tuple{_, Tuple{+ln, _}}, _}:
      +sm = Rl.small(N.Prog.two(g), w, bs, gv)
      +vx = Sh.view(k, g, q, s, c, e, w, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, ds, 0, 0, 0, Lr.lane.at(63n, k, N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, 1n+k, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, ds, 0, 0, 0, ln, l64))
      If.stop(N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, 1n+k, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, ds, 0, 0, 0, k, Empty, l64, sm, Sh.link(N.Prog.two(g), 1n+k, bs, ds, 47n, G.At.epoch(), e, sm, ks, {==}, {==}, vx, ep), Sh.link(N.Prog.two(g), 1n+k, bs, ds, 17n, 17, 1, sm, ks, {==}, {==}, vx, sa), ln)

def like(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, d: Fa.Decided(k, two, tn, b, vs, bs), sa: If.Works(1n+k, two, bs), +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Ks.Same(C.St.bs(y), bs):
  match d sa:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{_, Tuple{Tuple{+c2, +c4}, Tuple{+hf, Tuple{_, +hl}}}}}} Tuple{+v, Tuple{+vw, _}}:
      Ks.flip(bs, C.St.bs(y), Ls.same(k, two, tn, vs, bs, v, y, sl, Le.room(vs, en), sm, vw, c2, c4, hf, hl, run))

def nobody(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +w: Nat, +e0: {La.Here.l(h) == 0n : Nat}, +r: L.Room(vs), +way: {La.Way.of(h, Me.St{vs, bs}) == La.Way.ended{} : La.Way}, +hf: Ag.Still(La.Fixed.code(), Gr.U(0n), vs, bs), g: Gv.Given(two, w, bs)) -> Empty:
  match g:
    case Tuple{_, Tuple{_, Tuple{+c4, Tuple{Tuple{+tn, +c2}, _}}}}:
      Dx.first(h, vs, bs, two, tn, e0, r, c2, c4, way, hf)

def modes(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, wc: Wz.Cells(), +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Wy2.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: If.Works(1n+k, N.Prog.two(g), bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: Wz.Mid.cells(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, wc, cs):
  match wc h:
    case Some{+cl} Inl{+x}:
      on(reads, took, ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, cl, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, fi, ho, x, m)
    case Some{+cl} Inr{+x}:
      off(reads, took, ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, cl, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, fi, ho, x, m)
    case None{} +x:
      Empty.absurd(Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, None{}, cs), halted(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv, dc, sy, sa, ep, x))

def given(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +gv: Gv.Given(N.Prog.two(g), wd, bs), +bd: La.Boarded(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +ec: La.Echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +y: Me.St, +wc: Wz.Cells(), +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>},
  +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +fi: M.Fits(d, N.Prog.two(g), wd, bs), h: Dx.Start(k, N.Prog.two(g), Bool.not(c), vs, bs), wi: Wz.Mid(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, C.St.bs(y)), +nr: We.Near(most, j), +si: La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), C.St.bs(y)), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, wc, C.St.bs(y)):
  match h wi:
    case Tuple{+tn, Tuple{+dc, Tuple{+sy, +sa}}} Tuple{Tuple{+md, Inr{Tuple{+qs, +ak}}}, Tuple{+n64, +ld}}:
      +cs = {C.St.bs(y) : Mm.Buffers}
      +tw = {(like(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, y, dc, sa, run), Sv.shared(Gr.U(1n+k), vs, bs, y, run)) : Sv.Twin(cs, bs)}
      modes(reads, took, ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, wc, hw, l64, n64, tw, gv, dc, sy, sa, ep, seen.exact(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, bd), kn, fi, ((hw, n64), (fi, (tw, (ec, (ep, (nr, (si, (ld, (qs, ak))))))))), md, m)
    case _ Tuple{Tuple{_, Inl{+no}}, _}:
      K.ft(Ran(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, wc, C.St.bs(y)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, no)))

def Hh(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a, j, us}

def Given(+wc: Wz.Cells(), +h: La.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And({La.Way.of(h, x) == La.Way.ended{} : La.Way}, Wz.Decides(wc, h, x, u))

def lane(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd), h: Given(wc, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs}, u), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ran(Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), vs, bs, wc, C.St.bs(u)):
  match l le h:
    case 0n _ Tuple{+way, Tuple{Tuple{_, Tuple{+kn, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ft, _}}}}}}}, _}}:
      +hh = {Hh(g, q, s, Me.Bit(c), e, wd, d, 0n, w0, most, a, j, us) : La.Here}
      Empty.absurd(Ran(hh, vs, bs, wc, C.St.bs(u)), nobody(hh, vs, bs, N.Prog.two(g), wd, {==}, Lv.room(hh, Me.St{vs, bs}, kn), way, Rl.fixed(hh, Me.St{vs, bs}, kn), Gv.given(d, N.Prog.two(g), wd, bs, ft)))
    case 1n+(+k) +le Tuple{+way, Tuple{Tuple{Tuple{+st, Tuple{+ru, +fr}}, Tuple{+kn, Tuple{+lo, Tuple{+bd, Tuple{+ec, Tuple{+ep, Tuple{+ft, _}}}}}}}, Tuple{+run, Tuple{+wi, Tuple{+nr, +si}}}}}:
      +gv = Gv.given(d, N.Prog.two(g), wd, bs, ft)
      +l64 = {K.le.trans(2n+k, wd, 64n, le, Rl.width(N.Prog.two(g), wd, bs, gv)) : Gc.Le(2n+k, 64n)}
      given(reads, took, ends, facts, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, le, l64, gv, bd, ec, ep, u, wc, run, kn, ft, Dx.start(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, l64, gv, way, st, ru, fr, kn, lo, ep), wi, nr, si, m)

def Both(+wc: Wz.Cells(), +h: La.Here, +x: Me.St, +u: Me.St) -> Type:
  Given(wc, h, x, u) & N.Means(La.Here.t(h), La.Here.a(h))

def both(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd), h: Both(wc, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs}, u)) -> Ran(Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), vs, bs, wc, C.St.bs(u)):
  match h:
    case Tuple{x, m}:
      lane(reads, took, ends, facts, g, q, s, c, e, wd, d, l, w0, most, a, j, us, vs, bs, u, wc, le, x, m)

def go(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law(), h: La.Here, x: Me.St, +u: Me.St, +wc: Wz.Cells(), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +k: Given(wc, h, x, u), m: N.Means(La.Here.t(h), La.Here.a(h))) -> Ran(h, C.St.vs(x), C.St.bs(x), wc, C.St.bs(u)):
  match h x le k m:
    case La.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +us} Me.St{+vs, +bs} +le Tuple{+way, +sn} m:
      +c = U32.is_eq(r, 1)
      +hh = {Hh(g, q, s, r, e, w, d, l, w0, most, a, j, us) : La.Here}
      +er = {Br.bit.of(r, Rl.banks(hh, Me.St{vs, bs}, g, q, s, r, e, w, {==}, Ll.seen(hh, Me.St{vs, bs}, u, wc, sn))) : {Me.Bit(c) == r : U32}}
      %er : Ran(Hh(g, q, s, _, e, w, d, l, w0, most, a, j, us), vs, bs, wc, C.St.bs(u))
      both(reads, took, ends, facts, g, q, s, c, e, w, d, l, w0, most, a, j, us, vs, bs, u, wc, le, (%Equal.sym(U32, Me.Bit(c), r, er) : Both(wc, Hh(g, q, s, _, e, w, d, l, w0, most, a, j, us), Me.St{vs, bs}, u); ((way, sn), m)))

def decides(x: Me.St, +h: La.Here, +u: Me.St, +wc: Wz.Cells(), s: Ll.Seen(h, x), r: Ran(h, C.St.vs(x), C.St.bs(x), wc, C.St.bs(u))) -> Wz.Decided(h, x, u, wc):
  match x s r:
    case Me.St{+vs, +bs} s Tuple{+y, Tuple{Tuple{+go, +r0}, sv}}:
      Aa.stopped(h, Me.St{vs, bs}, u, wc, y, ((1, (Lw2.runs(h, vs, bs, s), {==})), go), r0, sv)

# LEMMA
def ended(reads: Ec.Reads.law(), took: Ec.Took.law(), ends: Ec.Ends.law(), facts: Ec.Facts.law()) -> Wz.Way.at(La.Way.ended{}):
  +h => +x => +u => +wc => right => +le => +way => m => +d => decides(x, h, u, wc, Ll.seen(h, x, u, wc, d), go(reads, took, ends, facts, h, x, u, wc, le, (way, d), m))


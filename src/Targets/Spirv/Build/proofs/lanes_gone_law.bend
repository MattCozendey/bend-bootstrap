# A lane gives its work up when the result that it waits for is there and nobody wants its own
# ============================================================================================
#
# Back.law of ./lanes_left_case.bend, closed: the lane works again (./lanes_again_law.bend), or its own work is unneeded and it gives it up: the pass (./lanes_gone_found.bend), the turn that stores it (./lanes_gone_turn.bend), and the state behind it in both modes (./lanes_gone_many.bend, ./lanes_gone_off.bend). LEMMA back.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_law.bend as Al2
import ./lanes_again_runs.bend as Ru
import ./lanes_decide_rests.bend as Dr
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_home.bend as Gho
import ./lanes_ghost_lane.bend as Gx
import ./lanes_give.bend as Gv
import ./lanes_gives_host.bend as Gwh
import ./lanes_gives_now.bend as Gnw
import ./lanes_gone_closes.bend as Gk
import ./lanes_gone_done.bend as Gn2
import ./lanes_gone_found.bend as Gf
import ./lanes_gone_given.bend as Gi
import ./lanes_gone_lists.bend as Gl
import ./lanes_gone_many.bend as Gm1
import ./lanes_gone_none.bend as Gw3
import ./lanes_gone_now.bend as Gno
import ./lanes_gone_off.bend as Gm2
import ./lanes_gone_pass.bend as Gp
import ./lanes_gone_start.bend as Gst
import ./lanes_gone_turn.bend as Gu2
import ./lanes_gone_turn_off.bend as Gu3
import ./lanes_gone_words.bend as Gw
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_left_law.bend as Ll
import ./lanes_left_owned.bend as Lo
import ./lanes_left_reads.bend as Ld
import ./lanes_left_state.bend as Ls7
import ./lanes_left_ways.bend as Wy
import ./lanes_left_ways_join.bend as Lj
import ./lanes_left_which.bend as Lw
import ./lanes_main.bend as M
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_goes.bend as Qg
import ./lanes_quits_turn.bend as Qu
import ./lanes_rest.bend as Re
import ./lanes_rest_tasks.bend as Tk
import ./lanes_run_lens.bend as Rl2
import ./lanes_state.bend as S
import ./lanes_waits_done.bend as Wd
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd

def Xs() -> Data:
  List<&2, U32>

def heard(hd: Lt.Heard, h: Lg.Now(hd)) -> {U32.is_eq(Lt.Heard.word(hd), 0) == False{} : Bool}:
  match hd h:
    case Lt.Heard.none{} x:
      Empty.absurd({U32.is_eq(0, 0) == False{} : Bool}, x)
    case Lt.Heard.value{} _:
      {==}
    case Lt.Heard.never{} _:
      {==}

def told(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +n1: Nat, +o2: S.Offer, +f2: S.Frames(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +re: N.Cells.real(N.Prog.layout(g), Ru.U(cs, dd), cl), +st: Rd.State(a, g, cl, cs), pl: Gi.Placed(Gv.All.give(1n+k, 0n, a), n1, o2, f2, k, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es)) -> Qd.Told(N.Prog.layout(g), cl, n1, Con{Gl.Last(id, o, fr), es}, Ru.U(cs, dd)):
  match pl:
    case Tuple{+t, Tuple{+xt, Tuple{+yt, +ea}}}:
      Gi.told(g, a, 0n, t, xt, n1, o2, f2, k, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es, yt, N.All.said(Gv.All.give(1n+k, 0n, a)), N.All.check(Gv.All.give(1n+k, 0n, a)), cl, cs, Ru.U(cs, dd), ea, re, st)

def less(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> Gc.Le(w0, 64n):
  match h:
    case Tuple{Tuple{_, +x}, _}:
      x

def pages(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, h: On.On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m, p, n, z)) -> N.Spaces.pages(N.Cells.lanes(cl), N.Prog.layout(g)):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+me, _}}}}, _}:
      Qg.spaces(g, q, cl, cs, m, N.All.check(a), me)

def small(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Fa.Decided(k, two, tn, b, vs, bs)) -> Se.Small(1n+k):
  match h:
    case Tuple{Tuple{_, Tuple{+sl, _}}, _}:
      sl

def spot(+k: Nat, +two: Nat, +j: Nat, +id: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, h: Ld.Stands(k, two, j, id, cs, v, ly, cl)) -> Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}, _}}:
      x

def first(+cs: Mm.Buffers, +id: Nat, +b: Bool, +z: U32, +y: U32, +lf: Bool, +t: U32, h: Lo.Record(cs, id, b, z, y, lf, t)) -> S.Note.is(cs, id, U32.add(2, Me.Bit(b)), z):
  match h:
    case Tuple{+x, _}:
      x

def closes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +ys: Xs(), +c1: Mm.Buffers, +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Maybe<&2, Me.St>}, +r0: Bt.Vars.has(ys, Ma.Run(), 0), now: Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{ys, c1}, Some{cl}, cs)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  +y => +run => +q1 => +va => Gnw.ended(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, Gr.U(1n+k), vs, bs, ys, c1, y, q1, go, r0, run, va, now)

def whole(+cs: Mm.Buffers, +u: Mm.Buffers, +o: Gh.Only(cs, u), +wh: M.Whole(cs, 1)) -> M.Whole(u, 1):
  Gwh.whole(cs, u, 1, Gh.size.cells(cs, u, o), wh)

# The state behind the save
# -------------------------

def inside(b: Bool, a: S.All, +u: S.Task, h: N.Task.in(Ca.Ts(b, a), u)) -> N.Task.in(N.All.tasks(a), u):
  match b a h:
    case True{} _ h:
      h
    case False{} S.All{Nil{}, _, _} h:
      h
    case False{} S.All{Con{_, _}, _, _} h:
      Inr{h}

def done(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +n1: Nat, +o2: S.Offer, +f2: S.Frames(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +rv: U32, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +x: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, U32.add(9, Me.Bit(Bool.not(c))), x), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +wh: M.Whole(cs, 1), +sl: Se.Small(1n+k), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +n8: Gc.Le(2n+List.length(&2, S.Entry, es), 8n), +pa: Gw.Went(5, N.Prog.two(g), 1n+k, Ru.U(cs, dd), c1), +ha: L.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, Bool.not(c), p, 2n+List.length(&2, S.Entry, es), rv, vs), ys), +hf: Bt.Vars.has(ys, G.Fail(), 1), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == False{} : Bool}, +to: Qd.Told(N.Prog.layout(g), cl, n1, Con{Gl.Last(id, o, fr), es}, Ru.U(cs, dd)), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd)), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +de: Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs), +ti: N.Task.in(Ca.Ts(b, a), Gl.Waits(n1, o2, f2, 1n+k, id, o, r, fr, es)), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), hh: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, n1, o2, f2, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es, cl, Ru.U(cs, dd), ys, c1):
  match b ti mo hh:
    case True{} +ti +mo Tuple{+m0, Tuple{+p0, Tuple{+n0, Tuple{+z0, +h}}}}:
      Gm1.many(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n1, o2, f2, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es, vs, bs, cs, cl, m0, p0, n0, z0, dd, sp, hs, own, U32.add(9, Me.Bit(Bool.not(c))), x, gh, ys, c1, ro, sm, l64, w64, oo, wh, (v, vw), nw, ti, ev,
        (%Lw.turn(c) : Gu2.Turn(g, 1n+k, cl, n1, Con{Gl.Last(id, o, fr), es}, _, Ru.U(cs, dd), ys, c1, e); Gu2.turn(g, k, cl, cs, dd, c1, ys, v, vs, tn, Bool.not(c), p, rv, e, n1, o2, f2, es, id, o, fr, sl, l64, ro, sm, whole(cs, Ru.U(cs, dd), oo, wh), ha, hf, pa, oo, vw, s0, n8, to,
          Gst.many(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n1, o2, f2, id, o, r, fr, es, vs, bs, cs, cl, dd, own, U32.add(9, Me.Bit(Bool.not(c))), x, gh, w64, de, ti, mo, pages(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cs, cl, m0, p0, n0, z0, h)))), ho, h)
    case False{} +ti +mo Tuple{+p0, Tuple{+m0, Tuple{+z0, +h}}}:
      Gm2.off(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n1, o2, f2, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es, vs, bs, cs, cl, p0, m0, z0, dd, sp, hs, own, U32.add(9, Me.Bit(Bool.not(c))), x, gh, ys, c1, ro, sm, l64, w64, oo, wh, (v, vw), nw, ti, ev,
        (%Lw.turn(c) : Gu3.Turn(g, k, cl, n1, Con{Gl.Last(id, o, fr), es}, _, Ru.U(cs, dd), ys, c1, e); Gu3.turn(g, k, cl, cs, dd, c1, ys, v, vs, tn, Bool.not(c), p, rv, e, n1, o2, f2, es, id, o, fr, sl, l64, ro, sm, whole(cs, Ru.U(cs, dd), oo, wh), ha, hf, pa, oo, vw, s0, n8, to,
          Gst.off(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n1, o2, f2, id, o, r, fr, es, vs, bs, cs, cl, dd, own, U32.add(9, Me.Bit(Bool.not(c))), x, gh, w64, de, ti, mo))), ho, h)

# The pass
# --------

def ran(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +n1: Nat, +o2: S.Offer, +f2: S.Frames(), +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +rv: U32, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, +own: Nat, +x: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, U32.add(9, Me.Bit(Bool.not(c))), x), +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +ei: {i == 1n+List.length(&2, S.Entry, es) : Nat}, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +ti: N.Task.in(Ca.Ts(b, a), Gl.Waits(n1, o2, f2, 1n+k, id, o, r, fr, es)), +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Maybe<&2, Me.St>}, +pa: Gw.Went(5, N.Prog.two(g), 1n+k, Ru.U(cs, dd), c1), +oo: Gh.Only(cs, Ru.U(cs, dd)), +ha: L.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, Bool.not(c), p, 1n+i, rv, vs), ys), +r0: Bt.Vars.has(ys, Ma.Run(), 0), +hf: Bt.Vars.has(ys, G.Fail(), 1), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == False{} : Bool}, m1: N.Means(O.T(g, q, s, c, e, wd), a), x9: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), oc: Gc.And(S.All.once(a), Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs))) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match x9 oc:
    case Tuple{Tuple{Tuple{+ro, Tuple{+l64, Tuple{_, Tuple{+ep, Tuple{+kn, _}}}}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{Tuple{+wh, +w64}, Tuple{_, +st}}}, +mo}}}, Tuple{+s0, Tuple{+ks, Tuple{+dc, Tuple{Tuple{+hp, _}, Tuple{_, Tuple{+vw, Tuple{Tuple{Tuple{+h8, _}, _}, Tuple{+re, _}}}}}}}}} Tuple{+on, +de}:
      +ha2 = {(%ei : L.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, Bool.not(c), p, 1n+_, rv, vs), ys); ha) : L.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, Bool.not(c), p, 2n+List.length(&2, S.Entry, es), rv, vs), ys)}
      +n8 = {(%ei : Gc.Le(1n+_, 8n); h8) : Gc.Le(2n+List.length(&2, S.Entry, es), 8n)}
      +wu = {whole(cs, Ru.U(cs, dd), oo, wh) : M.Whole(Ru.U(cs, dd), 1)}
      +hu = {Gho.home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, vs, Ru.U(cs, dd), dd, cl, sp, W.with.same(cs, 1, dd), sm, ro, hs, (v, vw), on, oo, ho) : O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, Ru.U(cs, dd), Ru.U(cs, dd))}
      +ev = {Gk.env(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, Ru.U(cs, dd), w64, less(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ho), l64, ro, sm, wu, hu) : Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd))}
      +to = {told(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n1, o2, f2, id, o, r, fr, es, cl, cs, dd, Gst.real(g, cl, cs, Ru.U(cs, dd), own, U32.add(9, Me.Bit(Bool.not(c))), x, gh), st, Gi.placed(a, 0n, n1, o2, f2, k, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es, on, inside(b, a, Gl.Waits(n1, o2, f2, 1n+k, id, o, r, fr, es), ti))) : Qd.Told(N.Prog.layout(g), cl, n1, Con{Gl.Last(id, o, fr), es}, Ru.U(cs, dd))}
      +dn = {done(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n1, o2, f2, id, o, r, fr, es, vs, bs, cs, b, cl, tn, v, p, rv, ys, c1, dd, sp, hs, own, x, gh, ro, sm, l64, w64, oo, wh, small(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, dc), vw, s0, n8, pa, ha2, hf, nw, to, ev, ho, de, ti, mo, mo) : Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, n1, o2, f2, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es, cl, Ru.U(cs, dd), ys, c1)}
      closes(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, ys, c1, go, r0,
        Gn2.after(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n1, o2, f2, id, o, r, fr, Ss.Call.done{Fl.Val.rfl{}}, es, cl, cs, Ru.U(cs, dd), vs, ys, c1, Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{ys, c1}, Some{cl}, cs), l64, ro, on, dn, m1, hu,
          +zs => +w9 => +sv => af => Gno.facts(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, tn, p, v, ys, c1, dd, zs, w9, Rl2.lens(Pa.Pass(), Gr.U(1n+k), 0, vs, bs, ys, c1, go), ro, l64, ks, oo, pa, vw, s0, hp, ep, dc, kn, Gno.places(1n+k, N.Prog.two(g), tn, Bool.not(c), p, 1n+i, rv, vs, ys, ha), sv, af)))

def started(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +n1: Nat, +o2: S.Offer, +f2: S.Frames(), +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +own: Nat, +x: U32, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +ei: {i == 1n+List.length(&2, S.Entry, es) : Nat}, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +ti: N.Task.in(Ca.Ts(b, a), Gl.Waits(n1, o2, f2, 1n+k, id, o, r, fr, es)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(Bool.not(c))), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == False{} : Bool}, +wh: M.Whole(cs, 1), +ro: Re.Room(N.Prog.two(g)), +sx: Gc.And(Gc.And(Dr.Cells(g, cl, cs), S.All.once(a)), Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs)), m1: N.Means(O.T(g, q, s, c, e, wd), a), h: Gf.Some.passes(k, N.Prog.two(g), tn, Bool.not(c), p, i, vs, bs, cs)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+rv, Tuple{+ys, Tuple{+c1, Tuple{+dd, Tuple{Tuple{+go, _}, Tuple{Tuple{+pa, +oo}, Tuple{+ha, Tuple{+r0, +hf}}}}}}}}:
      ran(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, n1, o2, f2, o, r, fr, es, rv, ys, c1, dd, own, x, Al2.ghost(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, own, x, dd, ro, wh, oo, so, hx, sx), ca, ei, sp, hs, ti, go, pa, oo, ha, r0, hf, nw, m1, ca, Al2.once(g, N.Other(Me.Bit(c)), a, cl, cs, sx))

def reads(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +n1: Nat, +o2: S.Offer, +f2: S.Frames(), +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +own: Nat, +x: U32, +sa: U32, +lf: Bool, +t: U32, +y: U32, +hd: Lt.Heard, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +ei: {i == 1n+List.length(&2, S.Entry, es) : Nat}, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +ti: N.Task.in(Ca.Ts(b, a), Gl.Waits(n1, o2, f2, 1n+k, id, o, r, fr, es)), +h0: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lo.Record(cs, id, Bool.not(c), Lt.Heard.word(hd), y, lf, t), +hl: S.Link.is(v, N.Prog.two(g), 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(Bool.not(c))), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nh: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}, m1: N.Means(O.T(g, q, s, c, e, wd), a), x9: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match x9:
    case Tuple{Tuple{Tuple{+ro, Tuple{+l64, Tuple{+tw, Tuple{+ep, Tuple{+kn, _}}}}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{Tuple{+wh, +w64}, Tuple{_, +st}}}, +mo}}}, Tuple{+s0, Tuple{+ks, Tuple{+dc, Tuple{+fs, Tuple{+bo, +sd}}}}}}:
      +two = N.Prog.two(g)
      started(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, n1, o2, f2, o, r, fr, es, own, x, ca, ei, sp, hs, ti, hx, so, Gw3.owned(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, Lt.Heard.word(hd), sm, wh, spot(k, two, i, id, cs, v, N.Prog.layout(g), cl, sd), first(cs, id, Bool.not(c), Lt.Heard.word(hd), y, lf, t, rc), heard(hd, nh), mo), wh, ro, Al2.state(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo), m1,
        Gf.passes(k, two, tn, Bool.not(c), p, i, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, vs, bs, cs, tw, ks, Ru.pages(cs, Nd.pages(cs, wh)), Wd.vars(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, kn), nh, nx,
          Gf.reads(k, two, tn, Bool.not(c), p, f, w, i, id, bw, e, xs, sa, lf, t, y, vs, bs, cs, v, N.Prog.layout(g), cl, ks, dc, fs, bo, h0, sd, hd, x, own, rc, hl, hx, so, ne, nh, nx)))

# The law
# -------

def mine(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +ow: Maybe<&2, S.Own>, +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +own: Nat, +x: U32, +sa: U32, +lf: Bool, +t: U32, +y: U32, +hd: Lt.Heard, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +ti: N.Task.in(Ca.Ts(b, a), Lj.Task(ow, k, id, o, r, fr, es)), +ei: {i == 1n+List.length(&2, S.Entry, es) : Nat}, +h0: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lo.Record(cs, id, Bool.not(c), Lt.Heard.word(hd), y, lf, t), +hl: S.Link.is(v, N.Prog.two(g), 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(Bool.not(c))), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nh: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}, m1: N.Means(O.T(g, q, s, c, e, wd), a), h: Ls7.Mine(g, ow, 1n+k, id, cl, v)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+n1, Tuple{+o2, Tuple{+f2, Tuple{+sp, Tuple{+eo, Tuple{_, Tuple{_, Tuple{+hs, _}}}}}}}}:
      reads(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, n1, o2, f2, o, r, fr, es, own, x, sa, lf, t, y, hd, ca, ei, sp, hs, (%eo : N.Task.in(Ca.Ts(b, a), Lj.Task(_, k, id, o, r, fr, es)); ti), h0, rc, hl, hx, so, ne, nh, nx, m1, ca)

def given(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +own: Nat, +x: U32, +sa: U32, +lf: Bool, +t: U32, +y: U32, +hd: Lt.Heard, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +h0: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lo.Record(cs, id, Bool.not(c), Lt.Heard.word(hd), y, lf, t), +hl: S.Link.is(v, N.Prog.two(g), 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(Bool.not(c))), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nh: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}, m1: N.Means(O.T(g, q, s, c, e, wd), a), h: Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+ow, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{+ti, Tuple{+ei, Tuple{+mm, _}}}}}}}}:
      mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ow, o, r, fr, es, own, x, sa, lf, t, y, hd, ca, ti, ei, h0, rc, hl, hx, so, ne, nh, nx, m1, mm)

def either(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +mi: Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), h: Wy.Some.found(k, N.Prog.two(g), i, id, Bool.not(c), cs, v, cl), m1: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+sa, Tuple{+lf, Tuple{+t, Tuple{+y, Tuple{+hd, Tuple{+x, Tuple{+own, Tuple{Tuple{+h0, +rc}, Tuple{Tuple{+hl, Tuple{+hx, Tuple{+so, +ne}}}, Inl{Tuple{+nh, +nx}}}}}}}}}}}:
      given(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, own, x, sa, lf, t, y, hd, ca, h0, rc, hl, hx, so, ne, nh, nx, m1, mi)
    case Tuple{+sa, Tuple{+lf, Tuple{+t, Tuple{+y, Tuple{+hd, Tuple{+x, Tuple{+own, Tuple{Tuple{_, +rc}, Tuple{+x2, Inr{Tuple{+nh, Tuple{+nx, _}}}}}}}}}}}}:
      Al2.again(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ca, mi, (lf, (t, (y, (hd, (x, (own, (rc, (x2, (nh, nx))))))))), m1)

# LEMMA
def back() -> Ca.Back.law():
  +g => +q => +s => +c => +e => +wd => +d => +k => +w0 => +most => +a => +j => +us => +vs => +bs => +cs => +b => +cl => +tn => +v => +p => +f => +w => +bw => +xs => +i => +id => +ca => +mi => h => m1 =>
    either(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ca, mi, h, m1)

# A lane that works again
# =======================
#
# The first half of Back.law of ./lanes_left_case.bend: the record of its offer has a result, or there will never be one, and its own work still counts. LEMMA again.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_again_now.bend as An
import ./lanes_again_off.bend as Af
import ./lanes_again_on.bend as Ao
import ./lanes_again_rds.bend as Ar
import ./lanes_again_runs.bend as Ru
import ./lanes_again_step.bend as Sp
import ./lanes_decide_rests.bend as Dr
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_home.bend as Gho
import ./lanes_ghost_lane.bend as Gl
import ./lanes_give.bend as Gv
import ./lanes_left_case.bend as Ca
import ./lanes_left_state.bend as Lt
import ./lanes_left_ways_join.bend as Lj
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_noted_left.bend as Nl
import ./lanes_now.bend as N
import ./lanes_quits_on.bend as Qo
import ./lanes_ready_moved.bend as Mv
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_waits_ready.bend as Wr
import ./lanes_waits_top.bend as Wt

def Xs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

# What the state says in both modes
# ---------------------------------

def others(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: Re.Tasks(), +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +n: U32, +z: U32, h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, wd}, o, a, us, cl, cs, p, n, z)) -> Gc.And(Dr.Cells(g, cl, cs), S.All.once(a)):
  match h:
    case Tuple{Tuple{Tuple{+f, Tuple{+re, _}}, Tuple{Tuple{+o1, +w1}, +on}}, _}:
      ((f, (re, (o1, w1))), on)

def state(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Gc.And(Gc.And(Dr.Cells(g, cl, cs), S.All.once(a)), Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs)):
  match b h:
    case True{} Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, Tuple{Tuple{+ot, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+pa, _}}}}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, +rp}}}, _}}}}}}:
      (others(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, ot), (m0, (p, (n, (z, (rp, pa))))))
    case False{} Tuple{+p, Tuple{+n, Tuple{+z, Tuple{+ot, Tuple{_, Tuple{_, Tuple{Tuple{+rp, Tuple{+m0, +pa}}, _}}}}}}}:
      (others(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, ot), (m0, (p, (n, (z, (rp, pa))))))

# The state behind the save
# -------------------------

def after(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +dd: Mm.Buffer, +w9: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w9), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w9),
  +wh: M.Whole(cs, 1), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), ow: @+n: Nat -> Al.Tasks.own(Ca.Ix(b, j), Gv.Tasks.give(1n+k, n, Ca.Ts(b, a)), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(N.All.said(a)), cl, w9), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, Ru.U(cs, dd), Ru.U(cs, dd)), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w9):
  match b ow h:
    case True{} ow Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, +x}}}}:
      Ao.saves(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, m0, p, n, z, vs, dd, w9, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, wh, vx, ow, m1, hu, ho, x)
    case False{} ow Tuple{+p, Tuple{+n, Tuple{+z, +x}}}:
      Af.saves(g, q, s, c, e, wd, d, k, w0, most, j, us, vs, bs, cs, cl, p, n, z, vs, dd, w9, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, wh, vx, a, ow, m1, hu, ho, x)


# What of it is there
# -------------------

def unread(b: Bool) -> Re.Half.unread(U32.add(9, Me.Bit(b))):
  match b:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

def found(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +sm: Sw.Small(N.Prog.two(g)), sx: Rd.State(a, g, cl, cs), +to: Wr.Tolds(v, N.Prog.two(g), cs, Bool.not(c), Gr.U(1n+i), v0, v1, v2, v3, v4, v5, v6, v7), ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> Ar.Found(N.Prog.two(g), 1n+k, i, id, Bool.not(c), cs, v, v0, v1, v2, v3, v4, v5, v6, v7):
  match sx ba:
    case Tuple{+nt, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+vw, Tuple{Tuple{Tuple{+h8, _}, Tuple{Tuple{+a20, _}, Tuple{+hi, Tuple{+sp, _}}}}, _}}}}}}:
      ((sm, vw), ((Mk.link.of(cs, 1n+k, N.Prog.two(g), v, 20n, 20, Gr.U(1n+i), sm, vw, {==}, a20), (Mk.link.of(cs, 1n+k, N.Prog.two(g), v, Mk.Rec(i), Gr.U(Mk.Rec(i)), S.Bytes(id), sm, vw, {==}, hi), h8)), (Rd.near(cl, N.Prog.layout(g), a, cs, id, nt, sp), to)))

def ghost(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +own: Nat, +x1: U32, +dd: Mm.Buffer, +ro: Re.Room(N.Prog.two(g)), +wh: M.Whole(cs, 1), +o: Gh.Only(cs, Ru.U(cs, dd)), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(Bool.not(c))), x1), st: Gc.And(Gc.And(Dr.Cells(g, cl, cs), S.All.once(a)), Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs))) -> Gl.Ghost(g, cl, cs, Ru.U(cs, dd), own, U32.add(9, Me.Bit(Bool.not(c))), x1):
  match st:
    case Tuple{Tuple{+ce, _}, _}:
      ((o, ro), (ce, (Qo.fits(cs, Nl.pages(cs, wh)), (so, (unread(Bool.not(c)), hx)))))

def once(+g: N.Prog, +r: U32, +a: S.All, +cl: S.Cells, +cs: Mm.Buffers, st: Gc.And(Gc.And(Dr.Cells(g, cl, cs), S.All.once(a)), Tk.Dealt(g, r, cl, cs))) -> Gc.And(S.All.once(a), Tk.Dealt(g, r, cl, cs)):
  match st:
    case Tuple{Tuple{_, +on}, +de}:
      (on, de)

def rooms(+g: N.Prog, +own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +cl: S.Cells, +v: Mm.Buffers, h: Lt.Mine(g, own, l, id, cl, v)) -> Hp.Ex(S.Space, sp => {S.Spaces.of(N.Cells.lanes(cl), l) == Some{sp} : Maybe<&2, S.Space>}):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+sp, Tuple{_, Tuple{_, Tuple{_, Tuple{+hs, _}}}}}}}}:
      (sp, hs)

def room(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, h: Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id)) -> Hp.Ex(S.Space, sp => {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}):
  match h:
    case Tuple{+own, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{_, Tuple{_, Tuple{+mm, _}}}}}}}}:
      rooms(g, own, 1n+k, id, cl, v, mm)

# The end
# -------

def closes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +dd: Mm.Buffer, +w9: Mm.Buffers, +sp: S.Space, +own: Nat, +x1: U32, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +o: Gh.Only(cs, Ru.U(cs, dd)), +to: Wr.Tolds(v, N.Prog.two(g), cs, Bool.not(c), Gr.U(1n+i), v0, v1, v2, v3, v4, v5, v6, v7), +mv: Mv.Moved(N.Prog.two(g), 1n+k, Ar.Cut(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), Ru.U(cs, dd), w9), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w9), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), +w64: Gc.Le(wd, 64n),
  +sy: Lh.Says(cs, N.Prog.two(g), 1n+k), +rs: Rd.State(a, g, cl, cs), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), own, U32.add(9, Me.Bit(Bool.not(c))), x1), m1: N.Means(O.T(g, q, s, c, e, wd), a), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), oc: Gc.And(S.All.once(a), Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs))) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w9):
  match oc:
    case Tuple{+on, +de}:
      +tf = {Wt.tasks(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo) : N.Tasks.now.far(Ca.Ix(b, j), Ca.Ts(b, a), O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(N.All.said(a)), cl, cs)}
      after(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, dd, w9, sp, own, U32.add(9, Me.Bit(Bool.not(c))), x1, ro, sm, l64, w64, o, gh, hs, Mw.wide(N.Prog.two(g), 1n+k, Ar.Cut(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), Ru.U(cs, dd), w9, mv), kp, wh, (v, vw),
        +n => Sp.tasks(Ca.Ix(b, j), g, q, s, c, e, wd, k, Ca.Ts(b, a), S.Said.ids(N.All.said(a)), cl, cs, dd, w9, own, U32.add(9, Me.Bit(Bool.not(c))), x1, Ar.Cut(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), sm, w64, o, gh, de, sy, mv,
          Ar.rds(Ca.Ts(b, a), Ca.Ix(b, j), g, q, s, c, e, wd, 1n+k, a, cl, cs, k, i, id, Bool.not(c), v, v0, v1, v2, v3, v4, v5, v6, v7, sy, rs, found(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, v0, v1, v2, v3, v4, v5, v6, v7, sm, rs, to, ba), Wt.inside(b, a), tf), tf, n),
        m1, Gho.home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, vs, Ru.U(cs, dd), dd, cl, sp, W.with.same(cs, 1, dd), sm, ro, hs, (v, vw), on, o, ho), ho, mo)

def opened(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, +w9: Mm.Buffers, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), h: Ru.Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl), en: Ru.Ended(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd), +mv: Mv.Moved(N.Prog.two(g), 1n+k, Ar.Cut(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), Ru.U(cs, dd), w9), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w9), m1: N.Means(O.T(g, q, s, c, e, wd), a)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w9):
  match ca h en:
    case Tuple{Tuple{Tuple{+ro, Tuple{+l64, _}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{Tuple{+wh, +w64}, Tuple{+sy, +rs}}}, +mo}}}, Tuple{_, +ba}} Tuple{+lf, Tuple{+t, Tuple{+y, Tuple{+hd, Tuple{+x1, Tuple{+own, Tuple{_, Tuple{Tuple{_, Tuple{+hx, Tuple{+so, _}}}, _}}}}}}}} Tuple{Tuple{_, Tuple{_, Tuple{_, +o}}}, Tuple{_, +to}}:
      closes(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, v0, v1, v2, v3, v4, v5, v6, v7, dd, w9, sp, own, x1, hs, o, to, mv, kp, ro, l64, ho, sm, wh, w64, sy, rs, ba, Ca.view(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ba), ghost(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, own, x1, dd, ro, wh, o, so, hx, state(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo)), m1, mo, once(g, N.Other(Me.Bit(c)), a, cl, cs, state(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo)))

def ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +h: Ru.Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl), m1: N.Means(O.T(g, q, s, c, e, wd), a), r: Hp.Ex(S.Space, sp => {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}), x: Ru.Saved(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match r x:
    case Tuple{+sp, +hs} Tuple{+v0, Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+v7, Tuple{+ys, Tuple{+c1, Tuple{+dd, Tuple{+w9, Tuple{+en, Tuple{+sv, Tuple{+mv, +kp}}}}}}}}}}}}}}}:
      An.now(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd, w9, ca, h, en, sv, opened(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd, w9, sp, hs, ca, h, en, mv, kp, m1))

# LEMMA
def again(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +mi: Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), +h: Ru.Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl), m1: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ca, h, m1, room(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, mi), Ru.saved(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ca, mi, h))

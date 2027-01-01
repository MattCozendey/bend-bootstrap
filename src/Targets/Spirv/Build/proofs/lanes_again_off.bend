# A lane that works again, when the first lane began a new epoch
# ==============================================================
#
# As ./lanes_again_on.bend, for the state "off" (./lanes_waits_off.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_again_on.bend as Ao
import ./lanes_again_runs.bend as Ru
import ./lanes_again_step.bend as Sp
import ./lanes_counted.bend as Cn
import ./lanes_decide_rests.bend as Dr
import ./lanes_fewer_state.bend as Fs
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_lane.bend as Gl
import ./lanes_give.bend as Gv
import ./lanes_inside_off.bend as Io
import ./lanes_kept_same.bend as Ks
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_old.bend as Od
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

def Saids() -> Data:
  List<&2, S.Said>


# The turn
# --------

# what Off says of the cells
def has(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +l: Nat, +b: S.All, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +p: U32, +m: U32, +z: U32, x: Io.Has(g, b, cl, cs), h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, l, w0, b, cl, u, p, m, z)) -> Io.Has(g, b, cl, u):
  match x h:
    case Tuple{_, r1} Tuple{Tuple{Tuple{f, Tuple{re, _}}, y}, _}:
      ((f, (re, y)), r1)

def one(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +b: S.All, +i: Maybe<&2, N.Far>, +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +id: Nat, +hf: U32, +y: U32, +p: U32, +m: U32, +z: U32, +w64: Gc.Le(wd, 64n), +l64: Gc.Le(2n+k, 64n), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +h: Tu.One(g, q, s, Me.Bit(c), e, wd, k, b, cl, cs, p, m, z), ro: Wo.Root(i, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p, m, z)) -> Tu.One(g, q, s, Me.Bit(c), e, wd, k, b, cl, Ru.U(cs, dd), p, m, z):
  match ro:
    case Tuple{_, Tuple{Tuple{_, Tuple{+m0, +pa}}, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{+cn, _}}}, _}}}}:
      Gl.lane(g, q, s, Me.Bit(c), e, wd, 2n+k, N.All.tasks(b), S.Said.ids(N.All.said(b)), cl, cs, Ru.U(cs, dd), id, hf, y, m0, p, m, z, k, l64, {==}, w64, Sp.bit(c), gh, (pa, cn), h)

def root(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +z: U32, h: Wo.Mid(i, g, q, s, r, e, wd, w0, k, a, cl, cs, p, m, z)) -> Wo.Root(i, g, q, s, r, e, wd, w0, k, a, cl, cs, p, m, z):
  match h:
    case Tuple{_, Tuple{_, x}}:
      x

# the turn, carried to U
def begun(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +n: Nat, +h0: Gc.Le(w0, 64n), +md: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z), h: Wo.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, cs, p, m, z)) -> Wo.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, Ru.U(cs, dd), p, m, z):
  match h:
    case Tuple{+bo, Tuple{+la, Tuple{+on, +ha}}}:
      +b = {Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}) : S.All}
      +wr = {Tu.wrote(g, k, cl, cs, Ru.U(cs, dd), l64, ro, Ao.keep(g, k, cl, cs, dd, sp, o, hs), K.p2.fst(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)), Ao.fits(g, cl, cs, Ru.U(cs, dd), id, hf, y, gh))) : Dr.Wrote(g, 1n+k, Nil{}, cl, cs, Ru.U(cs, dd))}
      +bb = {Wo.off(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, b, cl, cs, Ru.U(cs, dd), p, m, z, w64, h0, Sp.bit(c), wr, on, ha, bo) : Fs.But.off(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, b, cl, Ru.U(cs, dd), p, m, z)}
      (bb, (one(g, q, s, c, e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, b, Some{j}, cl, cs, dd, id, hf, y, p, m, z, w64, l64, gh, la, root(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z, md)), (on, has(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, b, cl, cs, Ru.U(cs, dd), p, m, z, ha, bb))))

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +n: Nat, +h0: Gc.Le(w0, 64n), ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(ss), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, ys, Ru.U(cs, dd), Ru.U(cs, dd)), +md: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z), +h: Wo.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, cs, p, m, z), +on: S.All.once(S.All{Con{t0, ts}, ss, ck})) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  Sp.opens(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, ys, cs, Ru.U(cs, dd), n, w, cl, Aa.same(O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), cs, cl, Wo.cells(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, cs, p, m, z, h)), on, mv, F.rest(g, k, cl, Ru.U(cs, dd), w, ro, kp, mv),
    Inr{Wo.closes(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, Ru.U(cs, dd), w, p, m, z, l64, w64, h0, Sp.bit(c), ro, kp, K.p2.snd(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)), Ao.fits(g, cl, cs, Ru.U(cs, dd), id, hf, y, gh)), mv, ow(n), begun(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, cs, cl, p, m, z, ys, dd, w, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, n, h0, md, h))}, m1, hu)

# the boards of the last dispatch
def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +h0: Gc.Le(w0, 64n), +hw: Gc.Le(2n+k, wd), +wh: M.Whole(cs, 1), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(ss), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, ys, Ru.U(cs, dd), Ru.U(cs, dd)), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z), +on: S.All.once(S.All{Con{t0, ts}, ss, ck}), x: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  match x:
    case Tuple{+xs, +xb}:
      join(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, cs, cl, p, m, z, ys, dd, w, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, As.Gives(xs, 1n+k), h0, ow, m1, hu, h, Wo.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, t0, ts, ss, ck, cl, cs, p, m, z, xs, ((hw, w64), (Sp.bit(c), (wh, sm))), qu, xb, h), on)

def parts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +vs: Xs(), +bs: Mm.Buffers, +wh: M.Whole(cs, 1), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(ss), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, ys, Ru.U(cs, dd), Ru.U(cs, dd)), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z), hh: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  match ha hh:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{Tuple{Tuple{_, Tuple{_, +on}}, _}, Tuple{Tuple{+rd, _}, _}}:
      boards(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, cs, cl, p, m, z, ys, dd, w, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, h0, hw, wh, On.quits(N.Prog.two(g), k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), vx, ec), ow, m1, hu, h, on, Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Con{t0, ts}, cs, sm, Sp.bit(c), rd))

# LEMMA. w: the memory after the save
def saves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +wh: M.Whole(cs, 1), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), a: S.All, ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, S.Tasks.rest(N.All.tasks(a))), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(N.All.said(a)), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, ys, Ru.U(cs, dd), Ru.U(cs, dd)), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p, m, z)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match a ow m1 hu ho h:
    case S.All{Nil{}, +ss, +ck} ow m1 +hu +ho +h:
      Empty.absurd(Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Nil{}, ss, ck}, j, us), Some{cl}, cs, w), Od.none(g, q, s, c, e, wd, d, k, w0, most, ss, ck, j, us, vs, bs, cs, cl, p, m, z, w, h))
    case S.All{Con{+t0, +ts}, +ss, +ck} ow m1 +hu +ho +h:
      parts(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, cs, cl, p, m, z, ys, dd, w, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, vs, bs, wh, vx, ow, m1, hu, ho, h, h)

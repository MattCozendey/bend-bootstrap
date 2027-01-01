# A lane that gives its work up while all lanes work
# ==================================================
#
# As ./lanes_again_on.bend for the way to the memory U of the pass: the turn begins in the memory of the state, and then all that is known is carried to U. There the task that waits is put in place as one that runs (./lanes_gone_swap.bend), and ./lanes_gone_on.bend has the state behind the save. LEMMA many.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_on.bend as Ao
import ./lanes_again_runs.bend as Ru
import ./lanes_again_step.bend as Sp
import ./lanes_counted.bend as Cn
import ./lanes_decide_counts.bend as Dc
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_lane.bend as Gx
import ./lanes_give.bend as Gv
import ./lanes_gone_done.bend as Gn2
import ./lanes_gone_given.bend as Gi
import ./lanes_gone_lists.bend as Gl
import ./lanes_gone_none.bend as Gw3
import ./lanes_gone_on.bend as Go3
import ./lanes_gone_swap.bend as Gs
import ./lanes_gone_turn.bend as Gu2
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_state.bend as Q
import ./lanes_quits_turn.bend as Qu
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_rests_first.bend as F
import ./lanes_room.bend as Ro2
import ./lanes_state.bend as S
import ./lanes_used.bend as Us
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

def drop(+t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +k: Nat, +h: S.All.once(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck})) -> S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}):
  Qa.gone(t, xs, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es), ys, ss, ck, h)

def ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +xv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, v2, xv, y, w), h: Go3.Gives.with(j, N.Turn{g, q, s, Me.Bit(c), e, wd}, g, 1n+k, w0, t, xs, ys, id, ss, ck, u, w, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), cl, ds)) -> Gn2.Ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{_, +d}}}:
      (v2, (xv, (y, (w, (ds, (tk, (Inl{a}, (b, d))))))))

def opens(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +em: {m == G.Mode.many() : U32}, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u), tu: Gu2.Turn(g, 1n+k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, e), bo: Al.Body.but(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, m, p, n, z), rs: Al.Reads(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, m, p, n, z), la: Re.Own.lane(N.Turn{g, q, s, Me.Bit(c), e, wd}, g, e, 2n+k, Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), S.Said.ids(ss), cl, u, p, n, z, k)) -> Gn2.Ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  match cl tu bo rs la:
    case S.Cells{+m0, +shown, +notes, +sl} Tuple{+s2, Tuple{+en, Tuple{+nx, Tuple{+vu, Tuple{+v2, Tuple{+xv, Tuple{+y, Tuple{+w, Tuple{+gg, +tk}}}}}}}}} +bo +rs +la:
      +ds = {Ro2.Now(Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), S.Cells{m0, shown, notes, sl}, 1n+k, s2, en, nx) : S.Cells}
      ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, S.Cells{m0, shown, notes, sl}, u, yv, c1, v2, xv, y, w, ds, tk,
        Go3.open(Rj.rest.but(), Nil{}, j, g, q, s, Me.Bit(c), e, wd, k, w0, t, xs, ys, id, o, fs, S.Point.call{cx}, Con{Gl.Last(i1, o1, f1), es}, ss, ck, m0, shown, notes, sl, s2, en, nx, vu, u, yv, c1, v2, xv, y, w, p, n, z, ob, Inl{{==}}, ev, gg, tk,
          (%em : Al.Body.but(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, S.Cells{m0, shown, notes, sl}, u, _, p, n, z); bo), (%em : Al.Reads(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, S.Cells{m0, shown, notes, sl}, u, _, p, n, z); rs), la))

def mode(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, h: Al.Body.but(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, m, p, n, z)) -> {m == G.Mode.many() : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{+x, _}, _}}}:
      Gs.many(1n+k, u, N.Prog.two(g), Me.Bit(c), e, 1n+k, m, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, x)

def swapped(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +ob: S.All.once(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}), +no: {S.Nats.has(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys))), i1) == False{} : Bool}, +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u), tu: Gu2.Turn(g, 1n+k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, e), +la: Tu.One(g, q, s, Me.Bit(c), e, wd, k, S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, p, n, z), h: Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, m, p, n, z)) -> Gn2.Ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  match h:
    case Tuple{+bo, +rs}:
      opens(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1, m, p, n, z, mode(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, m, p, n, z, bo), drop(t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, k, ob), ev, tu,
        Gs.on(Some{j}, g, q, s, Me.Bit(c), e, wd, cl, u, m, p, n, z, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, ss, ck, no, bo),
        Gs.reads(g, q, s, Me.Bit(c), e, wd, w0, cl, u, m, p, n, z, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, ss, ck, rs),
        Gs.lane(g, q, s, Me.Bit(c), e, wd, 2n+k, cl, u, p, n, z, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, S.Said.ids(ss), la))

def put(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +a: S.All, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +m: U32, +p: U32, +n9: U32, +z: U32, +n: Nat, +on: S.All.once(a), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}, +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u), +tu: Gu2.Turn(g, 1n+k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, e), +la: Tu.One(g, q, s, Me.Bit(c), e, wd, k, Gv.All.give(1n+k, n, a), cl, u, p, n9, z), +ou: Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Gv.All.give(1n+k, n, a), cl, u, m, p, n9, z), pl: Gi.Placed(Gv.All.give(1n+k, n, a), id, o, fs, k, i1, o1, r1, f1, cx, es)) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  match pl:
    case Tuple{+t, Tuple{+xs, Tuple{+ys, +ea}}}:
      +ss = {N.All.said(Gv.All.give(1n+k, n, a)) : List<&2, S.Said>}
      +ck = {N.All.check(Gv.All.give(1n+k, n, a)) : Maybe<&2, Ss.Call>}
      +ob = {(%ea : S.All.once(_); Gi.once.give(a, n, 1n+k, on)) : S.All.once(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck})}
      (n, (t, (xs, (ys, (ss, (ck, (ea, swapped(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1, m, p, n9, z, ob, Gw3.none(a, n, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, ss, ck, ea, ob, nw), ev, tu,
        (%ea : Tu.One(g, q, s, Me.Bit(c), e, wd, k, _, cl, u, p, n9, z); la), (%ea : Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, _, cl, u, m, p, n9, z); ou)))))))))

# The way to U
# ------------

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +a: S.All, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +xv: Xs(), +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +yv: Xs(), +c1: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +h0: Gc.Le(w0, 64n), +cn: N.Class.now(cs, N.Prog.two(g)), +on: S.All.once(a), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}, +ti: N.Task.in(N.All.tasks(a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd)), +tu: Gu2.Turn(g, 1n+k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), Ru.U(cs, dd), yv, c1, e), h: Tu.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xv)) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1):
  match h:
    case Tuple{+ou, +la}:
      +b = {Tu.Given(xv, k, a) : S.All}
      +kk = {Ao.keep(g, k, cl, cs, dd, sp, oo, hs) : F.Keep(g, k, cl, cs, Ru.U(cs, dd))}
      +mm = {Ao.fits(g, cl, cs, Ru.U(cs, dd), own, hf, y1, gh) : Gc.And(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)))}
      +md = {Tu.modes(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, b, cl, cs, m, p, n, z, ou) : Tu.Modes(g, b, cl, cs, m, p, n, z)}
      put(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1, m, p, n, z, As.Gives(xv, 1n+k), on, nw, ev, tu,
        Ao.one(g, q, s, c, e, wd, k, b, cl, cs, dd, own, hf, y1, m, p, n, z, w64, l64, gh, cn, la, Ao.pieces(g, b, cl, cs, m, p, n, z, md)),
        Ao.out(g, q, s, c, e, wd, w0, k, b, j, cl, cs, dd, m, p, n, z, w64, h0, l64, ro, kk, K.p2.fst(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)), mm), la, ou, md),
        Gi.placed(a, As.Gives(xv, 1n+k), id, o, fs, k, i1, o1, r1, f1, cx, es, on, ti))

def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +a: S.All, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +yv: Xs(), +c1: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +h0: Gc.Le(w0, 64n), +hw: Gc.Le(2n+k, wd), +wh: M.Whole(cs, 1), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +cn: N.Class.now(cs, N.Prog.two(g)), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}, +ti: N.Task.in(N.All.tasks(a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd)), +tu: Gu2.Turn(g, 1n+k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), Ru.U(cs, dd), yv, c1, e),
  +ot: N.Others.now.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, a, N.All.tasks(a), cl, cs, p, n, z), +hb: N.Body.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, a, cl, cs, m, p, n, z), +rd: N.Read.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cs), +dl: N.Deal.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cl, cs), +rp: Gc.And(La.Heard.now(1n+k, cs, N.Prog.two(g), wd, cl, m, p, n, z), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(c)), p, n, z, cl)),
  +fi: N.Said.first(1n+k, N.Firsts(cs, N.Prog.two(g), Me.Bit(c), e, wd, m, p, n, z)), +ba: N.Banks.now(cs, N.Prog.two(g), Me.Bit(c), 1n+k, wd), h: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1):
  match h:
    case Tuple{+xv, +xb}:
      join(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cs, cl, m, p, n, z, xv, dd, sp, hs, own, hf, y1, gh, yv, c1, ro, l64, w64, oo, h0, cn, On.once.of(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, ot), nw, ti, ev, tu,
        Tu.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xv, ((hw, w64), (Sp.bit(c), (wh, sm))), qu, xb, ot, hb, rd, dl, rp, fi, ba))

# LEMMA. yv, c1: what the pass left
def many(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +yv: Xs(), +c1: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +wh: M.Whole(cs, 1), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}, +ti: N.Task.in(N.All.tasks(a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd)), +tu: Gu2.Turn(g, 1n+k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), Ru.U(cs, dd), yv, c1, e), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: On.On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m, p, n, z)) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1):
  match ha h:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{+hb, Tuple{Tuple{+rd, Tuple{+dl, Tuple{+aw, +rp}}}, Tuple{+fi, Tuple{+lt, +bn}}}}:
      +two = {N.Prog.two(g) : Nat}
      boards(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cs, cl, m, p, n, z, dd, sp, hs, own, hf, y1, gh, yv, c1, ro, sm, l64, w64, oo, h0, hw, wh, On.quits(N.Prog.two(g), k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), vx, ec), Ao.class(g, q, s, Me.Bit(c), e, wd, 1n+k, a, Some{j}, cl, cs, m, p, n, z, hb), nw, ti, ev, tu,
        On.others(g, q, s, Me.Bit(c), e, wd, 1n+k, a, Some{j}, cl, cs, m, p, n, z, hb), hb, rd, dl, ((Unit{}, Us.away.less(two, wd, cs, N.Cells.lanes(cl), 1n+k, aw)), rp), fi, (lt, bn), Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, N.All.tasks(a), cs, sm, lt, rd))

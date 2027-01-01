# The state behind a pass whose work fails, and the save
# =======================================================
#
# From what the state says before the pass (the state "on"), to all that the state behind it says of the tasks, the cells and the host: LEMMA on.
#
#   Ends   what the kinds "on" and "off" both give

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_end_facts.bend as Ef
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_fails_law.bend as Fa
import ./lanes_given_up.bend as Gu
import ./lanes_lost.bend as Lo
import ./lanes_all.bend as Ol2
import ./lanes_all_more.bend as Am
import ./lanes_all_proof.bend as Ap2
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_told.bend as Td
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_task.bend as Rt
import ./lanes_run_sizes.bend as Ra
import ./lanes_saves_writes.bend as Sw2
import ./lanes_went.bend as We
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_busy.bend as Qy
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_goes.bend as Qg
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_state.bend as Q
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_went.bend as Qw
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_thin.bend as Qth
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_pair.bend as Qpr
import ./lanes_rest_held.bend as Hd
import ./lanes_saved.bend as Sa
import ./lanes_turn_keeps.bend as Tk

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Saids() -> Data:
  List<&2, S.Said>

def Vs() -> Data:
  List<&2, U32>

def State(+i: N.Far, +t0: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers) -> Data:
  Gc.Alt(L.Open.on.far(Some{i}, t0, l, w0, a, w), L.Open.off.far(Some{i}, t0, l, w0, a, w))

def Ends(+i: N.Far, +t0: N.Turn, +two: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(State(Qb.Nxt(l, i), t0, l, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w), Qh.Rest(t0, l, w0, w)), Gc.And(Ra.Kept(True{}, u, w), Gc.And(Qw.Left(two, id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), Qw.First.has(l, {We.At.is(two, u, G.At.ground(), 0) == False{} : Bool}))))

def Saves(+l: Nat, +ys: Vs(), +ds: Mm.Buffers, +us: Vs(), +w: Mm.Buffers) -> Data:
  {L.Does(L.Save.code(), Gr.U(l), Me.St{ys, ds}) == Some{Me.St{us, w}} : Maybe<&2, Me.St>}

# the state before has the task that is given back, and no number twice; then Ends
def Out(+i: N.Far, +t0: N.Turn, +two: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, w => Gc.And(Saves(l, ys, ds, us, w),
    Hp.Ex(S.Task, t => Hp.Ex(Tasks(), xs => Hp.Ex(Tasks(), zs => Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(Ss.Call, c => Hp.Ex(Es(), es => Gc.And({ts == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}, Gc.And(S.All.once(S.All{ts, ss, ck}), Ends(i, t0, two, l, w0, t, xs, zs, id, ss, ck, u, w))))))))))))))

# What is known before, without the state
# ---------------------------------------

def Env(+ps: Wi.Ps(), +d: M.Disp, +two: Nat, +l: Nat, +r: U32, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Gc.And(M.Fits(d, two, wd, u), {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, u}} : Maybe<&2, Me.St>})), Gc.And(Qd.Known(l, two, r, wd, d, vs, bs), Gc.And(Fa.Lent(vs),
    Gc.And(Gc.And(Le.Room(ys), Qd.Turned(ps, vs, bs, ys, ds)), Gc.And(L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1)), Qpr.Pr(l, ps, two, u))))))

def works(+ps: Wi.Ps(), +d: M.Disp, +two: Nat, +l: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, ev: Env(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds)) -> Rt.Works.word(l, two, u):
  match ev:
    case Tuple{Tuple{+hl, Tuple{+ft, +rn}}, Tuple{Tuple{+kn, Tuple{+hf, +so}}, Tuple{+le, Tuple{_, Tuple{bu, _}}}}}:
      Qy.busy(d, l, two, r, hr, wd, vs, bs, yv, u, hl, ft, rn, hf, so, le, bu, kn)

def sizes(+ps: Wi.Ps(), +d: M.Disp, +two: Nat, +l: Nat, +r: U32, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, ev: Env(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds)) -> Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1)))):
  match ev:
    case Tuple{Tuple{+hl, Tuple{+ft, _}}, _}:
      (hl, (Qs.room(d, two, wd, u, ft), (Et.longs(d, two, wd, u, ft), Qd.whole(d, two, wd, u, ft))))

def Sized(+l: Nat, +two: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))))

def pair.of(+ps: Wi.Ps(), +d: M.Disp, +two: Nat, +l: Nat, +r: U32, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, ev: Env(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds)) -> Qpr.Pr(l, ps, two, u):
  match ev:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}:
      x

def whole.of(+l: Nat, +two: Nat, +u: Mm.Buffers, h: Sized(l, two, u)) -> M.Whole(u, 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, x}}}:
      x

def small.of(+l: Nat, +two: Nat, +u: Mm.Buffers, h: Sized(l, two, u)) -> Sw.Small(two):
  match h:
    case Tuple{_, Tuple{x, _}}:
      Td.small(two, x)

def view.of(+l: Nat, +two: Nat, +u: Mm.Buffers, h: Sized(l, two, u)) -> S.View.of(u, l, two, Qs.At(l, two, u)):
  match h:
    case Tuple{+hl, Tuple{+ro, Tuple{+g, _}}}:
      Qs.view(l, two, u, hl, g, Td.small(two, ro))

def Done(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Qu.Took(g, l, cs, ps, id, es, b, u, ys, ds, v, us, y, w)))))

def took(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, h: Qd.Done(g, l, cs, ps, id, es, b, u, ys, ds)) -> Done(g, l, cs, ps, id, es, b, u, ys, ds):
  match h:
    case Tuple{Tuple{+us, Tuple{+y, Tuple{+w, Tuple{Tuple{a, Tuple{Tuple{fz, Tuple{ba, +vw}}, c}}, e}}}}, Tuple{f, k}}:
      (Qs.At(l, N.Prog.two(g), ds), (us, (y, (w, (((a, ((fz, (ba, vw)), c)), e), (f, (k, vw)))))))

def done(+ps: Wi.Ps(), +ix: Rt.Far(), +d: M.Disp, +g: N.Prog, +l: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +cs: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), ev: Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds),
  +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +to: Qd.Told(N.Prog.layout(g), cs, id, es, u), mi: Qt.Mine(ix, g, l, S.Own{id, o, fs}, c, es, cs, u)) -> Done(g, l, cs, ps, id, es, N.Other(r), u, ys, ds):
  match ev:
    case Tuple{Tuple{+hl, Tuple{+ft, +rn}}, Tuple{+kn, Tuple{+le, Tuple{Tuple{+rmy, +wr}, _}}}}:
      took(g, l, cs, ps, id, es, N.Other(r), u, ys, ds, Qd.done(ix, g, l, cs, ps, ip, id, o, fs, c, es, r, hr, wd, d, N.Prog.layout(g), vs, bs, yv, u, ys, ds, hl, rmy, ft, rn, wr, to, kn, le, mi))

def told(+g: N.Prog, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +ss: Saids(), +cs: S.Cells, +u: Mm.Buffers, h: Qon.Has(g, l, zs, id, o, fs, p, es, ys, ss, cs, u)) -> Gc.And(Qd.Told(N.Prog.layout(g), cs, id, es, u), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many())):
  match h:
    case Tuple{Tuple{re, _}, Tuple{Tuple{a, b}, Tuple{_, Tuple{_, m}}}}:
      ((re, (a, b)), m)

def many(l: Nat, +two: Nat, +u: Mm.Buffers, h: S.Link.is(u, two, G.At.mode(), G.Mode.many())) -> Qh.Many(l, two, u):
  match l:
    case 0n:
      h
    case 1n+_:
      Unit{}

def ground(l: Nat, +two: Nat, +u: Mm.Buffers, +ck: Maybe<&2, Ss.Call>, h: Qb.Base(two, u, ck)) -> Qw.First.has(l, {We.At.is(two, u, G.At.ground(), 0) == False{} : Bool}):
  match l h:
    case 0n Tuple{_, x}:
      x
    case 1n+_ _:
      Unit{}

def wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), h: Qu.Took(g, l, cs, ps, id, es, b, u, ys, ds, v, us, y, w)) ->
  Gc.And(Saves(l, ys, ds, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, b, w), Qth.Ls(ps, Sw2.Notes(es, b, id)), u, w)):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, run}}}, Tuple{_, Tuple{Tuple{kp, _}, th}}}, _}:
      (run, ((hl, ro), (kp, th)))

# the task that goes takes no number twice away
def gone(+t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{Q.Bef(t, xs, w, ys), ss, ck})) -> S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      (Ap2.lead.task(t, Ol2.Tasks.at(xs, w, ys), List.append(&2, S.Task, xs, ys), a), (Ap2.help.less(xs, w, ys, b), (Am.lanes.gone(Con{t, xs}, w, ys, c), (Am.owns.gone(Con{t, xs}, w, ys, S.Said.ids(ss), d), Am.wants.gone(Con{t, xs}, w, ys, e)))))

# The state "on"
# --------------

def Loads(+g: N.Prog) -> Data:
  Gc.And(Gc.Layout.fine(N.Prog.layout(g)), Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))))

def put.in(+ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  +md: S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many()), +tk: Qu.Took(g, l, cs, ps, id, es, N.Other(r), u, ys, ds, v, us, y, w), ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, l, w0, u), gi: Qu.Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, zs, id, ss, ck, u, w)) ->
  Gc.And(Saves(l, ys, ds, us, w), Ends(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), l, w0, t, xs, zs, id, ss, ck, u, w)):
  match gi:
    case Tuple{op, Tuple{lf, ba}}:
      +wr = {wrote(g, l, cs, ps, id, es, N.Other(r), u, ys, ds, v, us, y, w, hl, ro, tk) : Gc.And(Saves(l, ys, ds, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w))}
      +rw = {Lo.snd(Saves(l, ys, ds, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w), wr) : Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w)}
      (Lo.fst(Saves(l, ys, ds, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w), wr),
        ((Inl{op}, Qh.rest(g, q, s0, r, e0, wd, l, w0, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w, rw, many(l, N.Prog.two(g), u, md), ho)), (Qh.sized(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w, rw), (lf, ground(l, N.Prog.two(g), u, ck, ba)))))

def first.bank(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c0: U32, h: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, cs, u, mo, p, k, c0)) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def Won(+i: N.Far, +t0: N.Turn, +two: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, w => Gc.And(Saves(l, ys, ds, us, w), Ends(i, t0, two, l, w0, t, xs, zs, id, ss, ck, u, w))))

def won(rest: Al.Rest.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>,
  +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), ld: Loads(g), sz: Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Et.Longs(N.Prog.two(g), u), M.Whole(u, 1)))), +ob: S.All.once(S.All{Q.Aft(t, xs, zs), ss, ck}),
  +ri: Qc.Right(l, ps, sl), tk: Done(g, l, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, ys, ds), go: Qg.Got(g, l, S.Cells{m, shown, notes, sl}, u, e0), +md: S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many()), +ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, l, w0, u),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0)) ->
    Won(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), l, w0, t, xs, zs, id, ss, ck, u, ys, ds):
  match ld sz tk go:
    case Tuple{+ly, +wst} Tuple{+hl, Tuple{+ro, Tuple{_, +wh}}} Tuple{+v, Tuple{+us, Tuple{+y, Tuple{+w, +tk1}}}} Tuple{+vu, Tuple{+s, Tuple{+e, Tuple{+nx, +go1}}}}:
      +two = N.Prog.two(g)
      (us, (w, put.in(ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, c, es, ss, ck, S.Cells{m, shown, notes, sl}, u, ys, ds, v, us, y, w, hl, ro, md, tk1, ho,
        Qu.open(rest, ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, S.Point.call{c}, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, ys, ds, v, us, y, w, mo, p, k, c0, ob, ri, ((hw, (h0, (hr, hl))), ((ro, Td.small(two, ro)), (ly, (wst, wh)))), go1, tk1, body, reads))))

# the words that the turn writes are those of the lane's own frames
def pair.got(+ps: Wi.Ps(), +g: N.Prog, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>, +u: Mm.Buffers, +e0: U32, +ly: Loads(g), +wh: M.Whole(u, 1), +fr: Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, sl}), N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, sl})), go: Qg.Got(g, l, S.Cells{m, shown, notes, sl}, u, e0), pr: Qpr.Pr(l, ps, N.Prog.two(g), u)) -> Qc.Right(l, ps, sl):
  match go:
    case Tuple{+vu, Tuple{+s, Tuple{+e, Tuple{+nx, Tuple{Tuple{+of, _}, Tuple{+had, Tuple{+vw, _}}}}}}}:
      Qpr.right(g, l, ps, m, shown, notes, sl, s, e, nx, vu, u, Lo.snd(Gc.Layout.fine(N.Prog.layout(g)), Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))), ly), of,
        Lo.fst(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, sl}), N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, sl}), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, sl}), N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, sl}), fr), wh, had, vw, pr)

def state.of(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Loads(g), +ev: Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, l, w0, u),
  +go: N.Task.goes.far(Some{i}, g, e0, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, Rt.Work(S.Own{id, o, fs}, l, c, es)),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0)) ->
    Won(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), l, w0, t, xs, zs, id, ss, ck, u, ys, ds):
  +two = N.Prog.two(g)
  +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
  +ts = {Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}
  +hr = {first.bank(g, q, s0, r, e0, wd, l, w0, S.All{ts, ss, ck}, cs, u, mo, p, k, c0, reads) : S.Yes(U32.is_lt(r, 2))}
  +sz = {sizes(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev) : Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))))}
  +j = {Qb.mode.of(Some{i}, g, q, s0, r, e0, wd, l, t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, cs, u, mo, p, k, c0, body) : {mo == G.Mode.many() : U32}}
  +bm = {(%j : L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, cs, u, _, p, k, c0); body) : L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, cs, u, G.Mode.many(), p, k, c0)}
  +fa = {Qb.facts(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, G.Mode.many(), p, k, c0, bm) : Qb.Facts(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, G.Mode.many(), p, k, c0)}
  +st = {Qb.state(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, G.Mode.many(), p, k, c0, fa) : Rr2.Has(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many())}
  +wh = {whole.of(l, two, u, sz) : M.Whole(u, 1)}
  +tm = {told(g, l, Con{t, xs}, id, o, fs, S.Point.call{c}, es, zs, ss, cs, u, Qb.has(Some{i}, g, q, s0, r, e0, wd, l, Con{t, xs}, id, o, fs, S.Point.call{c}, es, zs, ss, ck, cs, u, p, k, c0, wh, fa)) : Gc.And(Qd.Told(N.Prog.layout(g), cs, id, es, u), S.Link.is(u, two, G.At.mode(), G.Mode.many()))}
  +go2 = {Qg.got(room, Some{i}, g, q, e0, l, S.Own{id, o, fs}, c, es, S.Said.ids(ss), S.All{ts, ss, ck}, cs, u, G.Mode.many(), st, go) : Qg.Got(g, l, cs, u, e0)}
  +fr = {Qb.cells(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many(), st) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
  +ri = {pair.got(ps, g, l, m, shown, notes, sl, u, e0, ld, wh, fr, go2, pair.of(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev)) : Qc.Right(l, ps, sl)}
  +ip = {Qc.own(g, l, ps, cs, Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri) : Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))}
  won(rest, ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, u, ys, ds, mo, p, k, c0, hw, h0, hr, ld, sz, gone(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, Qb.once(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many(), st)), ri,
    done(ps, Some{i}, d, g, l, r, hr, wd, vs, bs, yv, u, ys, ds, cs, id, o, fs, c, es, ev, ip, Lo.fst(Qd.Told(N.Prog.layout(g), cs, id, es, u), S.Link.is(u, two, G.At.mode(), G.Mode.many()), tm), Qt.mine(Some{i}, g, e0, l, S.Said.ids(ss), cs, u, S.Own{id, o, fs}, c, es, go)),
    go2, Lo.snd(Qd.Told(N.Prog.layout(g), cs, id, es, u), S.Link.is(u, two, G.At.mode(), G.Mode.many()), tm), ho, body, reads)

def out(+i: N.Far, +t0: N.Turn, +two: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +e: {ts == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}, oa: S.All.once(S.All{ts, ss, ck}), h: Won(i, t0, two, l, w0, t, xs, zs, id, ss, ck, u, ys, ds)) -> Out(i, t0, two, l, w0, ts, ss, ck, u, ys, ds):
  match h:
    case Tuple{+us, Tuple{+w, Tuple{a, b}}}:
      (us, (w, (a, (t, (xs, (zs, (id, (o, (fs, (c, (es, (e, (oa, b)))))))))))))

def on.cut(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Loads(g), +ev: Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0),
  +oa: S.All.once(S.All{ts, ss, ck}), cu: Qg.Cut(Some{i}, g, e0, l, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, ts)) -> Out(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), l, w0, ts, ss, ck, u, ys, ds):
  match cu:
    case Tuple{+t, Tuple{+xs, Tuple{+zs, Tuple{S.Own{+id, +o, +fs}, Tuple{+c, Tuple{+es, Tuple{+e, +go}}}}}}}:
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      out(i, t0, N.Prog.two(g), l, w0, ts, t, xs, zs, id, o, fs, c, es, ss, ck, u, ys, ds, e, oa, state.of(rest, room, ps, i, d, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, vs, bs, yv, u, ys, ds, mo, p, k, c0, hw, h0, ld, ev,
        Qh.asked(g, q, s0, r, e0, wd, l, w0, t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, u, (%e : Qh.Asked(t0, l, w0, S.All{_, ss, ck}, u); ho)), go, (%e : L.Body.far(Some{i}, t0, l, S.All{_, ss, ck}, cs, u, mo, p, k, c0); body), (%e : Al.Reads(t0, l, w0, S.All{_, ss, ck}, cs, u, mo, p, k, c0); reads)))

def on.cells(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Loads(g), +ev: Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u),
  +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e0)), +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, cs, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, cs, u, mo, p, k, c0)) -> Out(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), l, w0, ts, ss, ck, u, ys, ds):
  match cs body reads:
    case S.Cells{+m, +shown, +notes, +sl} +body +reads:
      +two = N.Prog.two(g)
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +sz = {sizes(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev) : Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))))}
      +hl = {Lo.fst(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))), sz) : Gc.Le(1n+l, 64n)}
      +hr = {first.bank(g, q, s0, r, e0, wd, l, w0, S.All{ts, ss, ck}, cs, u, mo, p, k, c0, reads) : S.Yes(U32.is_lt(r, 2))}
      +sm = {small.of(l, two, u, sz) : Sw.Small(two)}
      +on = {Qb.once(g, q, S.All{ts, ss, ck}, cs, u, mo, Qb.state(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, mo, p, k, c0, Qb.facts(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, mo, p, k, c0, body))) : S.All.once(S.All{ts, ss, ck})}
      on.cut(rest, room, ps, i, d, g, q, s0, r, e0, wd, l, w0, ts, ss, ck, m, shown, notes, sl, vs, bs, yv, u, ys, ds, mo, p, k, c0, hw, h0, ld, ev, ho, body, reads, on,
        Qg.cut.on(l, Some{i}, g, q, s0, r, e0, wd, ts, ss, ck, cs, u, mo, p, k, c0, hl, sm, Qs.At(l, two, u), view.of(l, two, u, sz), works(ps, d, two, l, r, hr, wd, vs, bs, yv, u, ys, ds, ev), ep, on, body))

# LEMMA
def on(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Loads(g), +ev: Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u),
  +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e0)), h: L.Open.on.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u)) -> Out(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), l, w0, ts, ss, ck, u, ys, ds):
  match h:
    case Tuple{+cs, Tuple{+mo, Tuple{+p, Tuple{+k, Tuple{+c0, Tuple{+body, +reads}}}}}}:
      on.cells(rest, room, ps, i, d, g, q, s0, r, e0, wd, l, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, mo, p, k, c0, hw, h0, ld, ev, ho, ep, body, reads)

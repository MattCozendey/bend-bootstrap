# Quits.law: the lane that fails gives its offer back
# ===================================================
#
# The join for Quits.law of ./lanes_fails_law.bend. Before the pass: the state "on" (./lanes_quits_after.bend) or, for a helper, "off" (./lanes_quits_off.bend); no state that halts (./lanes_quits_none.bend). Behind it: what the lane knows (./lanes_quits_known.bend) and the state without its offer.
# Room.law of ./lanes_room.bend is the one open premise.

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
import ./lanes_boots.bend as Bo
import ./lanes_bridge.bend as Br
import ./lanes_hop_shown.bend as Hs
import ./lanes_known_on.bend as Ko
import ./lanes_fail_writes.bend as Fw
import ./lanes_links.bend as Ln
import ./lanes_end_law.bend as El
import ./lanes_next_call.bend as Nc
import ./lanes_sizes_on.bend as Sz
import ./lanes_steps.bend as St
import ./lanes_turn_fails.bend as Tf
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_off.bend as Ro
import ./lanes_quits_known.bend as Qk
import ./lanes_quits_none.bend as Qn
import ./lanes_quits_off.bend as Qo
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_sets.bend as Qe
import ./lanes_quits_vars.bend as Qv
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/passes.bend as Pa
import ../../tuning.bend as Tn
import ../../Machine/proofs/lens.bend as Ln2
import ./lanes_failed.bend as Fd
import ../../Machine/proofs/slice.bend as Sc
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/group.bend as Sl
import ./lanes_joins_keeps.bend as Jk
import ./lanes_joins_slice.bend as Js
import ./lanes_own_zones.bend as Oz
import ./lanes_rest_view.bend as V
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_wide.bend as Wi

def Tasks() -> Data:
  List<&2, S.Task>

def Saids() -> Data:
  List<&2, S.Said>

def Vs() -> Data:
  List<&2, U32>

# The layout of the program
# -------------------------

def fine(+y: Rl.Layout, +e: {y == Tn.layout() : Rl.Layout}) -> Gc.And(Gc.Layout.fine(y), Gc.Le(S.Watch.words(), Rl.Layout.start(y))):
  %Equal.sym(Rl.Layout, y, Tn.layout(), e) : Gc.And(Gc.Layout.fine(_), Gc.Le(S.Watch.words(), Rl.Layout.start(_)))
  (Hs.layout(), {==})

def loads(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +u: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> Gc.And(Gc.Le(wd, 64n), Qa.Loads(g)):
  match g h:
    case N.Prog{_, _, +y, _, _, _} Tuple{a, Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}}:
      (a, fine(y, x))

# The two banks
# -------------

def low(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: Gc.Alt(L.Open.on.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, u), Gc.Alt(L.Open.off.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, u), L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, u)))) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}}:
      x
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{x, _}, _}}}}}}}}}}}:
      x
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}}:
      x

def banked.bit(q: Bool, +vs: Vs(), h: S.Vars.has(vs, G.Bank(), N.Other(Me.Bit(q)))) -> Ko.Banked(vs):
  match q h:
    case True{} h:
      (0n, ({==}, h))
    case False{} h:
      (1n, ({==}, h))

def banked(+r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +vs: Vs(), h: S.Vars.has(vs, G.Bank(), N.Other(r))) -> Ko.Banked(vs):
  banked.bit(U32.is_eq(r, 1), vs, (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : S.Vars.has(vs, G.Bank(), N.Other(_)); h))

# What the lane knows behind the pass
# -----------------------------------

def long(+c: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, e: {Me.Code.run(c, n, 0, 0, vs, m) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, l: {List.length(&2, U32, vs) == Qe.Long() : Nat}) -> {List.length(&2, U32, ws) == Qe.Long() : Nat}:
  Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), Qe.Long(), (%e : St.Same(vs, _); St.same(c, n, 0, 0, vs, m)), l)

def bases(+l: Nat, +two: Nat, +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, h: Gc.And(Ln2.Enough(vs), El.Vars(l, two, b, wd, vs, bs))) -> Gc.And(S.Vars.has(vs, G.Base(), Ln.Start(l, two)), S.Vars.has(vs, G.Rel(), Fd.Rl(two))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+fx, _}}}}:
      (Qv.based(l, two, b, wd, vs, fx), Qv.reled(l, two, b, wd, vs, fx))

def bases.of(+ps: Wi.Ps(), +d: M.Disp, +l: Nat, +two: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, ev: Qa.Env(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds)) -> Gc.And(S.Vars.has(vs, G.Base(), Ln.Start(l, two)), S.Vars.has(vs, G.Rel(), Fd.Rl(two))):
  match ev:
    case Tuple{Tuple{+hl, Tuple{+ft, +rn}}, Tuple{Tuple{+kn, _}, _}}:
      +q = U32.is_eq(r, 1)
      bases(l, two, Bool.not(q), wd, vs, bs, El.vars.of(d, l, two, q, wd, vs, bs, yv, u, hl, rn, ft, (%Equal.sym(U32, Me.Bit(q), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, wd, d, vs, bs); kn)))

def bank.of(+h: L.Here, +x: Me.St, k: L.Known(h, x)) -> S.Vars.has(C.St.vs(x), G.Bank(), N.Other(L.Turn.r(L.Here.t(h)))):
  match k:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def known(+h: L.Here, +ps: Wi.Ps(), +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+L.Here.l(h), 64n), +ro: Re.Room(L.Here.two(h)), +rn: {L.Run(Pa.Pass(), L.Here.n(h), Me.St{vs, bs}) == Some{Me.St{ys, ds}} : Maybe<&2, Me.St>}, +bk: Ko.Banked(vs), ba: Gc.And(S.Vars.has(vs, G.Base(), Ln.Start(L.Here.l(h), L.Here.two(h))), S.Vars.has(vs, G.Rel(), Fd.Rl(L.Here.two(h)))), cl: Qd.Turned(ps, vs, bs, ys, ds),
  +k: L.Known(h, Me.St{vs, bs}), kl: L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs})) -> Gc.And(L.Known(h, Me.St{ys, ds}), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{ys, ds})):
  match ba cl:
    case Tuple{+hb, +hd} Tuple{_, Tuple{+sy, Tuple{_, Tuple{fr, _}}}}:
      +l = L.Here.l(h)
      +two = L.Here.two(h)
      +lv = {Tf.room.known(h, Me.St{vs, bs}, k) : {List.length(&2, U32, vs) == Qe.Long() : Nat}}
      +lw = {long(Pa.Pass(), L.Here.n(h), vs, bs, ys, ds, rn, lv) : {List.length(&2, U32, ys) == Qe.Long() : Nat}}
      +rv = {St.room(vs, lv) : Le.Room(vs)}
      +rw = {St.room(ys, lw) : Le.Room(ys)}
      Qk.known(h, ps, vs, bs, ys, ds, rv, rw, Qe.sets(vs, ys, rv, rw, lv, lw, sy), hl, ro, hb, hd, bk, Qd.from.of(l, two, ps, vs, bs, ds, hb, hd, fr), k, kl)

# The state without the offer
# ---------------------------

def helper(l: Nat, +ps: Wi.Ps(), rest: Al.Rest.law(), off: Ro.Off.law(), room: Ro2.Room.law(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)), h: L.Open.off.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u)) ->
    Qa.Out(i, N.Turn{g, q, s, r, e, wd}, N.Prog.two(g), l, w0, ts, ss, ck, u, ys, ds):
  match l ev ho ep h:
    case 0n +ev _ _ h:
      Empty.absurd(Qa.Out(i, N.Turn{g, q, s, r, e, wd}, N.Prog.two(g), 0n, w0, ts, ss, ck, u, ys, ds), Qn.off(ps, i, d, g, q, s, r, e, wd, w0, S.All{ts, ss, ck}, vs, bs, yv, u, ys, ds, ev, h))
    case 1n+(+j) +ev +ho +ep h:
      Qo.off(off, room, ps, i, d, g, q, s, r, e, wd, j, w0, ts, ss, ck, vs, bs, yv, u, ys, ds, hw, h0, ld, ev, ho, ep, h)

def out(+l: Nat, +ps: Wi.Ps(), rest: Al.Rest.law(), off: Ro.Off.law(), room: Ro2.Room.law(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)),
  h: Gc.Alt(L.Open.on.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), Gc.Alt(L.Open.off.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u)))) ->
    Qa.Out(i, N.Turn{g, q, s, r, e, wd}, N.Prog.two(g), l, w0, ts, ss, ck, u, ys, ds):
  match h:
    case Inl{x}:
      Qa.on(rest, room, ps, i, d, g, q, s, r, e, wd, l, w0, ts, ss, ck, vs, bs, yv, u, ys, ds, hw, h0, ld, ev, ho, ep, x)
    case Inr{Inl{x}}:
      helper(l, ps, rest, off, room, i, d, g, q, s, r, e, wd, w0, ts, ss, ck, vs, bs, yv, u, ys, ds, hw, h0, ld, ev, ho, ep, x)
    case Inr{Inr{x}}:
      Empty.absurd(Qa.Out(i, N.Turn{g, q, s, r, e, wd}, N.Prog.two(g), l, w0, ts, ss, ck, u, ys, ds), Qn.stop(ps, l, i, d, g, q, s, r, e, wd, w0, S.All{ts, ss, ck}, vs, bs, yv, u, ys, ds, ev, ep, x))

# The state of the lane again
# ---------------------------

def left(l: Nat, +most: Nat, i: N.Far) -> {We.Left(most, Qb.Nxt(l, i)) == We.Left(most, i) : Nat}:
  match l i:
    case 0n N.Far.on{True{}, _, _}:
      {==}
    case 0n N.Far.on{False{}, _, _}:
      {==}
    case 0n N.Far.gathers{_, _}:
      {==}
    case 0n N.Far.to{_}:
      {==}
    case 1n+_ i:
      {==}

def near(+l: Nat, +most: Nat, +i: N.Far, h: We.Near(most, i)) -> We.Near(most, Qb.Nxt(l, i)):
  %Equal.sym(Nat, We.Left(most, Qb.Nxt(l, i)), We.Left(most, i), left(l, most, i)) : Gc.Le(_, We.Top(most))
  h

def opened(+i: N.Far, +t0: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, st: Qa.State(i, t0, l, w0, a, w)) -> Gc.Alt(L.Open.on.far(Some{i}, t0, l, w0, a, w), Gc.Alt(L.Open.off.far(Some{i}, t0, l, w0, a, w), L.Open.stop.far(Some{i}, t0, l, w0, a, w))):
  match st:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{Inl{x}}

def open(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, st: Qa.State(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, w), h: Qh.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, w)) -> L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w):
  match h:
    case Tuple{Tuple{x, y}, z}:
      ((opened(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, st), (x, Inl{y})), z)

def went(+l: Nat, +most: Nat, +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a0: S.All, +j: Nat, +b0: Mm.Buffers, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: List<&2, S.Entry>, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +oa: S.All.once(S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}),
  gr: Qw.First.has(l, {We.At.is(N.Prog.two(g), u, G.At.ground(), 0) == False{} : Bool}), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, zs)), u, w), h: L.Went.now(False{}, N.Turn{g, q, s, r, e, wd}, l, a0, j, b0, We.Seen(N.Prog.two(g), S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, u), We.Left(most, i), u)) ->
    We.Went(N.Turn{g, q, s, r, e, wd}, l, a0, j, b0, We.Seen(N.Prog.two(g), S.All{Q.Aft(t, xs, zs), ss, ck}, w), We.Left(most, Qb.Nxt(l, i)), w):
  +t0 = {N.Turn{g, q, s, r, e, wd} : N.Turn}
  +two = N.Prog.two(g)
  +n = We.Left(most, i)
  %Equal.sym(Nat, We.Left(most, Qb.Nxt(l, i)), n, left(l, most, i)) : We.Went(t0, l, a0, j, b0, We.Seen(two, S.All{Q.Aft(t, xs, zs), ss, ck}, w), _, w)
  Qw.then(l, t0, a0, j, b0, We.Seen(two, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, u), n, u, We.Seen(two, S.All{Q.Aft(t, xs, zs), ss, ck}, w), n, w, h,
    Qw.went(l, g, q, s, r, e, wd, t, xs, zs, id, o, fs, S.Point.call{c}, es, ss, ck, n, u, w, oa, Qa.gone(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, oa), gr, lf))

def finish(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +i: N.Far, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, ot: Qa.Out(i, N.Turn{g, q, s, r, e, wd}, N.Prog.two(g), l, w0, ts, ss, ck, u, ys, ds),
  kn: Gc.And(L.Known(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{ys, ds}), L.Stays(L.Lo.code(l), Gr.U(l), Me.St{ys, ds})), m: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, ss, ck}), +ft: M.Fits(d, N.Prog.two(g), wd, u), +sz: Bo.Sizes(b0, u), +nr: We.Near(most, i),
  +wt: L.Went.now(False{}, N.Turn{g, q, s, r, e, wd}, l, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j), N.Now(l, N.Prog.two(g), b0), We.Seen(N.Prog.two(g), S.All{ts, ss, ck}, u), We.Left(most, i), u)) -> L.Saved(True{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{ys, ds}):
  match ot:
    case Tuple{+us, Tuple{+w, Tuple{+sv, Tuple{+t, Tuple{+xs, Tuple{+zs, Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{+c, Tuple{+es, Tuple{+eq, Tuple{+oa, Tuple{Tuple{+st, +re}, Tuple{+kp, Tuple{+lf, +gr}}}}}}}}}}}}}}}}:
      +t0 = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +two = N.Prog.two(g)
      +wk = {Rt.Work(S.Own{id, o, fs}, l, c, es) : S.Task}
      (kn, (Me.St{us, w}, (sv, (S.All{Q.Aft(t, xs, zs), ss, ck}, (Qb.Nxt(l, i), (Gu.means()(t0)(t)(xs)(wk)(zs)(ss)(ck)(%eq : N.Means(t0, S.All{_, ss, ck}); m),
        (open(Qb.Nxt(l, i), g, q, s, r, e, wd, l, w0, S.All{Q.Aft(t, xs, zs), ss, ck}, w, st, re), (Sz.fits.on(d, two, wd, u, w, kp, ft), (Nc.sizes(b0, u, w, sz, K.p2.fst(Bo.Sizes(u, w), Gc.And(Sc.Buffer.same(w, u, 3), Ra.Two.same(True{}, u, w)), kp)),
          ((near(l, most, i, nr), Qb.walked(l, i)),
            went(l, most, i, g, q, s, r, e, wd, We.Seen(two, a0, N.Now(l, two, b0)), We.Left(most, j), N.Now(l, two, b0), t, xs, zs, id, o, fs, c, es, ss, ck, u, w, (%eq : S.All.once(S.All{_, ss, ck}); oa), gr, lf, (%eq : L.Went.now(False{}, t0, l, We.Seen(two, a0, N.Now(l, two, b0)), We.Left(most, j), N.Now(l, two, b0), We.Seen(two, S.All{_, ss, ck}, u), We.Left(most, i), u); wt))))))))))))

# The register of the base behind the first save
# ----------------------------------------------

def reg.at(+l: Nat, +two: Nat, +bs: Mm.Buffers, +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), h: Sa.From(Jk.Thin(Jk.Start(l, two), two), bs, yb)) -> {Me.Read(yb, 0, U32.add(Ln.Start(l, two), G.Reg.base())) == Me.Read(bs, 0, U32.add(Ln.Start(l, two), G.Reg.base())) : Maybe<&2, U32>}:
  match h:
    case Tuple{+ps, Tuple{e, i}}:
      +a = Jk.Start(l, two)
      +j = U32.add(Ln.Start(l, two), G.Reg.base())
      V.same.read(bs, yb, 0, j, Pl.puts(ps, Jk.Thin(a, two), bs, yb, 0, j, Js.low.no(a, two, 54n, j, Oz.place(l, two, 54n, hl, {==}, ro), (Inr{{==}}, {==})), e, i))

def pair.put(+l: Nat, +ps: Wi.Ps(), +two: Nat, +bs: Mm.Buffers, +u: Mm.Buffers, +e: {Me.Read(u, 0, U32.add(Ln.Start(l, two), G.Reg.base())) == Me.Read(bs, 0, U32.add(Ln.Start(l, two), G.Reg.base())) : Maybe<&2, U32>}, h: Qpr.Pr(l, ps, two, bs)) -> Qpr.Pr(l, ps, two, u):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{z, Tuple{+x, Tuple{a, b}}}}:
      Inr{(z, (x, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, U32.add(Ln.Start(l, two), G.Reg.base())), Me.Read(bs, 0, U32.add(Ln.Start(l, two), G.Reg.base())), Some{x}, e, a), b)))}

def pair.vars(+l: Nat, +ps: Wi.Ps(), +two: Nat, +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hf: S.Vars.has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +sv: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, u}} : Maybe<&2, Me.St>}, va: Gc.And(Ln2.Enough(vs), El.Vars(l, two, b, wd, vs, bs)), h: Qpr.Pr(l, ps, two, bs)) -> Qpr.Pr(l, ps, two, u):
  match va:
    case Tuple{_, Tuple{+rm, Tuple{+g0, Tuple{+fx, _}}}}:
      pair.put(l, ps, two, bs, u, reg.at(l, two, bs, u, hl, ro, Qd.saved(l, two, b, wd, vs, bs, yv, u, hl, ro, g0, rm, hf, so, fx, sv)), h)

# The law
# -------

# what the lane knows, for the state behind the pass
def Kn(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(L.Known(h, Me.St{vs, bs}), Gc.And(L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs}), Gc.And(S.Vars.has(vs, G.Fail(), 0), L.Sound(L.Here.n(h), Me.St{vs, bs}))))

def knows(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, k: L.Knows(h, Me.St{vs, bs})) -> Kn(h, vs, bs):
  match k:
    case Tuple{a, Tuple{b, Tuple{_, Tuple{f, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{so, _}}}}}}}}}}}:
      (a, (b, (f, so)))

def turned(+ps: Wi.Ps(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, room: Ro2.Room.law(), +i: N.Far, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>,
  +le: Gc.Le(1n+l, wd), +rn: {L.Run(Pa.Pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ys, ds}} : Maybe<&2, Me.St>}, +wr: Qd.Turned(ps, vs, bs, ys, ds), +pr: Qpr.Pr(l, ps, N.Prog.two(g), bs), +lt: Fa.Lent(vs), +bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, N.Prog.two(g), G.At.park(), 0), S.Link.is(bs, N.Prog.two(g), 17, 1)), N.Lane.link(bs, N.Prog.two(g), l, 17, 1)),
  kn: Kn(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, vs, bs), +sv: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, u}} : Maybe<&2, Me.St>}, m: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, ss, ck}), op: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ft: M.Fits(d, N.Prog.two(g), wd, u), +sz: Bo.Sizes(b0, u), +nr: We.Near(most, i),
  +wt: L.Went.now(False{}, N.Turn{g, q, s, r, e, wd}, l, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j), N.Now(l, N.Prog.two(g), b0), We.Seen(N.Prog.two(g), S.All{ts, ss, ck}, u), We.Left(most, i), u)) -> L.Saved(True{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{ys, ds}):
  match kn op:
    case Tuple{+k, Tuple{+kl, Tuple{+hf, +so}}} Tuple{Tuple{+st, Tuple{+qu, +fi}}, Tuple{+ep, Tuple{+h0, +lo}}}:
      +two = N.Prog.two(g)
      +t0 = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +h = {L.Here{t0, d, l, w0, most, a0, j, b0} : L.Here}
      +a = {S.All{ts, ss, ck} : S.All}
      +hr = {low(i, g, q, s, r, e, wd, l, w0, a, u, st) : S.Yes(U32.is_lt(r, 2))}
      +hl = {Sz.lane.most(d, two, wd, l, u, le, ft) : Gc.Le(1n+l, 64n)}
      +ld = {loads(g, q, s, r, e, wd, u, lo) : Gc.And(Gc.Le(wd, 64n), Qa.Loads(g))}
      +ly = {long(Pa.Pass(), Gr.U(l), vs, bs, ys, ds, rn, Tf.room.known(h, Me.St{vs, bs}, k)) : {List.length(&2, U32, ys) == Qe.Long() : Nat}}
      +q1 = U32.is_eq(r, 1)
      +va = {El.vars.of(d, l, two, q1, wd, vs, bs, yv, u, hl, sv, ft, (%Equal.sym(U32, Me.Bit(q1), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, wd, d, vs, bs); (k, kl))) : Gc.And(Ln2.Enough(vs), El.Vars(l, two, Bool.not(q1), wd, vs, bs))}
      +pu = {pair.vars(l, ps, two, Bool.not(q1), wd, vs, bs, yv, u, hl, Qs.room(d, two, wd, u, ft), hf, so, sv, va, pr) : Qpr.Pr(l, ps, two, u)}
      +ev = {((hl, (ft, sv)), (((k, kl), (hf, so)), (lt, ((St.room(ys, ly), wr), (bu, pu))))) : Qa.Env(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds)}
      finish(g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, i, ts, ss, ck, u, ys, ds,
        out(l, ps, Rj.rest(), Ro.off(), room, i, d, g, q, s, r, e, wd, w0, ts, ss, ck, vs, bs, yv, u, ys, ds, Lo.fst(Gc.Le(wd, 64n), Qa.Loads(g), ld), h0, Lo.snd(Gc.Le(wd, 64n), Qa.Loads(g), ld), ev, ((qu, fi), (ep, (h0, lo))), ep, st),
        known(h, ps, vs, bs, ys, ds, hl, Qs.room(d, two, wd, u, ft), rn, banked(r, hr, vs, bank.of(h, Me.St{vs, bs}, k)), bases.of(ps, d, l, two, r, hr, wd, vs, bs, yv, u, ys, ds, ev), wr, k, kl), m, ft, sz, nr, wt)

def saved(+ps: Wi.Ps(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, room: Ro2.Room.law(),
  +le: Gc.Le(1n+l, wd), +rn: {L.Run(Pa.Pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ys, ds}} : Maybe<&2, Me.St>}, +wr: Qd.Turned(ps, vs, bs, ys, ds), +pr: Qpr.Pr(l, ps, N.Prog.two(g), bs), +lt: Fa.Lent(vs), +bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, N.Prog.two(g), G.At.park(), 0), S.Link.is(bs, N.Prog.two(g), 17, 1)), N.Lane.link(bs, N.Prog.two(g), l, 17, 1)),
  kn: Kn(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, vs, bs), h: L.Saved(False{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs})) -> L.Saved(True{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{ys, ds}):
  match h:
    case Tuple{_, Tuple{Me.St{+yv, +u}, Tuple{+sv, Tuple{S.All{+ts, +ss, +ck}, Tuple{+i, Tuple{m, Tuple{op, Tuple{+ft, Tuple{+sz, Tuple{Tuple{+nr, _}, +wt}}}}}}}}}}:
      turned(ps, g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, vs, bs, ys, ds, yv, u, room, i, ts, ss, ck, le, rn, wr, pr, lt, bu, kn, sv, m, op, ft, sz, nr, wt)

# LEMMA: for the words ps of the memory
def gives(room: Ro2.Room.law(), +ps: Wi.Ps(), h: L.Here, x: Me.St, le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, x), y: Me.St, f: Fa.Fails(h, x, y), w: Qd.Turned(ps, C.St.vs(x), C.St.bs(x), C.St.vs(y), C.St.bs(y)), pr: Qpr.Pr(L.Here.l(h), ps, L.Here.two(h), C.St.bs(x)), lt: Fa.Lent(C.St.vs(x))) -> L.Saved(True{}, h, y):
  match h x le wk y f w pr lt:
    case L.Here{N.Turn{+g, +q, +s, +b, +e, +wd}, +d, +l, +w0, +most, +a0, +j, +b0} Me.St{+vs, +bs} +le Tuple{Tuple{_, Tuple{_, Tuple{kn, Tuple{_, bu}}}}, sv} Me.St{+ys, +ds} Tuple{+rn, _} +wr +pr +lt:
      saved(ps, g, q, s, b, e, wd, d, l, w0, most, a0, j, b0, vs, bs, ys, ds, room, le, rn, wr, pr, lt, bu, knows(L.Here{N.Turn{g, q, s, b, e, wd}, d, l, w0, most, a0, j, b0}, vs, bs, kn), sv)

# Fc is as before, so it is no greater
def less.same(+vs: Vs(), +ys: Vs(), +rv: Le.Room(vs), e: {Me.At(U32, ys, G.Fc(), 0) == Me.At(U32, vs, G.Fc(), 0) : Maybe<&2, U32>}) -> Wi.Less(vs, ys):
  +f = St.D(vs, G.Fc())
  +h = {St.held(vs, G.Fc(), rv, {==}) : S.Vars.has(vs, G.Fc(), f)}
  (f, (f, (h, (Equal.trans(Maybe<&2, U32>, Me.At(U32, ys, G.Fc(), 0), Me.At(U32, vs, G.Fc(), 0), Some{f}, e, h), K.le.refl(U32.to_nat(f))))))

def turned.of(+vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +rv: Le.Room(vs), w: Fa.Wrote(Me.St{vs, bs}, Me.St{ys, ds})) -> Qd.Turned(Nil{}, vs, bs, ys, ds):
  match w:
    case Tuple{hf, Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{_, rest}}}}, Tuple{fr, bi}}}:
      (hf, ((a, (b, rest)), (less.same(vs, ys, rv, c), (Wi.few(St.D(vs, G.Base()), St.D(vs, G.Rel()), Nil{}, bs, ds, fr), bi))))

def quits(room: Ro2.Room.law(), h: L.Here, x: Me.St, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, x), y: Me.St, f: Fa.Fails(h, x, y), w: Fa.Wrote(x, y), lt: Fa.Lent(C.St.vs(x))) -> L.Saved(True{}, h, y):
  match h x wk y f w lt:
    case +h Me.St{+vs, +bs} Tuple{Tuple{+a, Tuple{+b, Tuple{+kn, +c}}}, sv} Me.St{+ys, +ds} +f +w +lt:
      gives(room, Nil{}, h, Me.St{vs, bs}, le, ((a, (b, (kn, c))), sv), Me.St{ys, ds}, f, turned.of(vs, bs, ys, ds, St.room(vs, Tf.room.known(h, Me.St{vs, bs}, K.p2.fst(L.Known(h, Me.St{vs, bs}), Gc.And(L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs}), Gc.And(S.Vars.has(vs, G.Fail(), 0), L.Sound(L.Here.n(h), Me.St{vs, bs}))), knows(h, vs, bs, kn)))), w), Inl{{==}}, lt)

# LAW, from Room.law
def quits.law(room: Ro2.Room.law()) -> Fa.Quits.law():
  +h => +x => r => +le => wk => +y => f => w => lt => quits(room, h, x, le, wk, y, f, w, lt)

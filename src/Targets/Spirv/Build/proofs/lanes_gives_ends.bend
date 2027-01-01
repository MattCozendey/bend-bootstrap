# The state after a lane gave its work up, from the turn
# ======================================================
#
# The turn as in ./lanes_waits_on.bend and ./lanes_waits_old.bend, then the turn of the lane by ./lanes_gives_on.bend and ./lanes_gives_off.bend, and the rest by ./lanes_gives_open.bend. Com: what is known of the writes.
# Who: what the state knows of the lane (./lanes_gives_facts.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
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
import ./lanes_after_at.bend as At
import ./lanes_counted.bend as Cn
import ./lanes_decide_counts.bend as Dc
import ./lanes_flag_join.bend as Fj
import ./lanes_give.bend as Gv
import ./lanes_gives_facts.bend as Gf
import ./lanes_gives_host.bend as Ho
import ./lanes_gives_many.bend as Gm
import ./lanes_gives_off.bend as Ow
import ./lanes_gives_on.bend as On
import ./lanes_gives_opened.bend as Go
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_save.bend as Gv2
import ./lanes_gives_slice.bend as Gs
import ./lanes_gives_slot.bend as Gl
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_gives_went.bend as Gw
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_records.bend as Rr
import ./lanes_room_rest.bend as Rm
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Ki
import ./lanes_stay_ways.bend as Wy
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_old.bend as Od
import ./lanes_used.bend as Us
import ./lanes_waits_on.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

def Com(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(On.Wrote(g, k, id, Bool.not(c), t, cl, cs, bs, ds, w), Gc.And(On.Saw(g, k, id, Bool.not(c), cs, ds, v, w), Gc.And(N.Cells.real(N.Prog.layout(g), cs, cl), Gc.And(N.Noted(N.Numbers(a), N.Cells.notes(cl)), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Gc.And(Gc.And(Gc.Le(wd, 64n), Gc.Le(w0, 64n)), S.Yes(U32.is_lt(Me.Bit(c), 2))))))))

# what the state knows of the lane, however many offers are given. ys: the tasks that it speaks of
def Who(+ix: Maybe<&2, N.Far>, +ys: Re.Tasks(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+n: Nat -> Gc.And(On.Knows(ix, g, q, s, Me.Bit(c), e, wd, k, Gv.Tasks.give(1n+k, n, ys), S.Said.ids(N.All.said(a)), id, Bool.not(c), cl, v, w), Fj.Right(id, Gp.Later(Bool.not(c)), 1n+k, Gv.All.give(1n+k, n, a)))

# Offers are given
# ----------------

def noted(a: S.All, +l: Nat, +n: Nat, +cl: S.Cells, +h: N.Noted(N.Numbers(a), N.Cells.notes(cl))) -> Al.Ids.noted(Gv.All.give(l, n, a), cl):
  match a h:
    case S.All{+ts, +ss, +ck} +h:
      Rm.ids(Gv.All.give(l, n, S.All{ts, ss, ck}), cl,
        (%Equal.sym(Re.Nats(), S.Tasks.owns(Gv.Tasks.give(l, n, ts)), S.Tasks.owns(ts), Gv.owns(ts, l, n)) : N.Noted(List.append(&2, Nat, _, List.append(&2, Nat, S.Tasks.wants(Gv.Tasks.give(l, n, ts)), S.Said.ids(ss))), N.Cells.notes(cl));
          %Equal.sym(Re.Nats(), S.Tasks.wants(Gv.Tasks.give(l, n, ts)), S.Tasks.wants(ts), Gv.wants(ts, l, n)) : N.Noted(List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, _, S.Said.ids(ss))), N.Cells.notes(cl));
          h))

def wants.of(a: S.All, +cl: S.Cells, h: Al.Ids.noted(a, cl)) -> Rr.Noted(S.Tasks.wants(N.All.tasks(a)), cl):
  match h:
    case Tuple{_, Tuple{x, _}}:
      x

# The writes
# ----------

def losts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +n: Nat, h: Com(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w)) -> Gw.Losts(S.Tasks.wants(N.All.tasks(Gv.All.give(1n+k, n, a))), cs, w):
  match h:
    case Tuple{+wr, Tuple{_, Tuple{+rl, Tuple{+no, _}}}}:
      +b = {Gv.All.give(1n+k, n, a) : S.All}
      +i = {noted(a, 1n+k, n, cl, no) : Al.Ids.noted(b, cl)}
      Gf.losts(S.Tasks.wants(N.All.tasks(b)), g, k, id, Bool.not(c), t, cl, cs, bs, ds, w, wr, rl, wants.of(b, cl, i), wants.of(b, St.Told(id, Bool.not(c), cl), On.ids(b, id, Bool.not(c), cl, i)))

def keeps(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Com(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w)) -> Ho.Kp(g, k, Gt.Rc(id, Bool.not(c)), [17], cl, cs, w):
  match h:
    case Tuple{Tuple{_, Tuple{+ro, Tuple{_, Tuple{_, Tuple{+kp, _}}}}}, _}:
      (ro, (On.fine(), kp))

def epoch.of(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +w: Mm.Buffers, +e: U32, +wr: Gl.Wrote(two, l, id, b, u, ds, v, v1), +vw: S.View.of(u, l, two, v), +ep: S.Link.is(v, two, G.At.epoch(), e), h: Gv2.Freed(two, l, v1, w)) -> N.Lane.link(w, two, l, G.At.epoch(), e):
  match h:
    case Tuple{+x, Tuple{+vx, Tuple{Tuple{+m, _}, _}}}:
      (x, (vx, Gs.link(two, v, x, 47n, e, Gl.sim(two, l, id, b, u, ds, v, v, v1, x, vw, wr, m), {==}, {==}, ep)))

def epoch(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Com(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w)) -> N.Lane.link(w, N.Prog.two(g), 1n+k, G.At.epoch(), e):
  match h:
    case Tuple{_, Tuple{Tuple{+vw, Tuple{+v1, Tuple{+wr, +fr}}}, Tuple{_, Tuple{_, Tuple{+ep, _}}}}}:
      epoch.of(N.Prog.two(g), 1n+k, id, Bool.not(c), cs, ds, v, v1, w, e, wr, vw, ep, fr)

def sees(c: S.Cells, +id: Nat, +b: Bool) -> {Se.Cells.shown(St.Told(id, b, c)) == Se.Cells.shown(c) : List<&2, Gc.Spot>}:
  match c:
    case S.Cells{_, _, _, _}:
      {==}

def told.of(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +cl: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: La.Here, +e: {Ki.Prog(h) == g : N.Prog}, +l: {La.Here.l(h) == 1n+k : Nat}, st: Re.Step(g, 1n+k, Gt.Rc(id, b), [17], Nil{}, cl, St.Told(id, b, cl), u, w)) -> Wy.Moved(Some{cl}, Some{St.Told(id, b, cl)}, h, u):
  match st:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      At.moved(h, u, cl, St.Told(id, b, cl), Gt.Rc(id, b), (%Equal.sym(N.Prog, Ki.Prog(h), g, e) : Re.Cells.step(N.Prog.layout(_), La.Here.l(h), Gt.Rc(id, b), Nil{}, cl, St.Told(id, b, cl)); %Equal.sym(Nat, La.Here.l(h), 1n+k, l) : Re.Cells.step(N.Prog.layout(g), _, Gt.Rc(id, b), Nil{}, cl, St.Told(id, b, cl)); x), sees(cl, id, b), Inl{(%Equal.sym(Nat, La.Here.l(h), 1n+k, l) : {Nat.is_eq(_, 0n) == False{} : Bool}; {==})})

def told(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Com(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w)) -> Wy.Moved(Some{cl}, Some{St.Told(id, Bool.not(c), cl)}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs):
  match h:
    case Tuple{+wr, _}:
      told.of(g, k, id, Bool.not(c), cl, cs, w, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), {==}, {==}, On.step(g, k, id, Bool.not(c), t, cl, cs, bs, ds, w, wr))

def opens(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +co: Com(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w), +on: S.All.once(a), +st: O.Kinds(g, q, s, c, e, wd, k, w0, Go.B(k, n, a), j, w, St.Told(id, Bool.not(c), cl)), m1: N.Means(O.T(g, q, s, c, e, wd), a), ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  Go.opens(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, Gt.Rc(id, Bool.not(c)), [17], cl, n, w, keeps(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w, co), on, losts(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w, n, co), epoch(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w, co), St.Told(id, Bool.not(c), cl), st, told(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, t, ds, v, w, co), m1, ho)

# All lanes work
# --------------

def on.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +i: Nat, +em: {m == G.Mode.many() : U32}, +on: S.All.once(S.All{ts, ss, ck}), co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), kr: Gc.And(On.Knows(Some{j}, g, q, s, Me.Bit(c), e, wd, k, Gv.Tasks.give(1n+k, i, ts), S.Said.ids(ss), id, Bool.not(c), cl, v, w), Fj.Right(id, Gp.Later(Bool.not(c)), 1n+k, Gv.All.give(1n+k, i, S.All{ts, ss, ck}))),
  +one: Tu.One(g, q, s, Me.Bit(c), e, wd, k, Gv.All.give(1n+k, i, S.All{ts, ss, ck}), cl, cs, p, n, z), +ou: Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Gv.All.give(1n+k, i, S.All{ts, ss, ck}), cl, cs, m, p, n, z)) -> Lc.On.with(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, Go.B(k, i, S.All{ts, ss, ck}), w, St.Told(id, Bool.not(c), cl)):
  match co kr:
    case Tuple{+wr, Tuple{+sw, Tuple{_, Tuple{+no, Tuple{_, Tuple{Tuple{+hw, +h0}, +hr}}}}}} Tuple{+kn, +rr}:
      On.on(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, Gv.Tasks.give(1n+k, i, ts), ss, ck, id, Bool.not(c), t, cl, cs, bs, ds, v, w, m, p, n, z, hw, h0, hr, em, wr, rr, noted(S.All{ts, ss, ck}, 1n+k, i, cl, no), Gv.once(ts, ss, ck, 1n+k, i, on), sw, kn, one, ou)

def on.join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +xs: Xs(), +em: {m == G.Mode.many() : U32}, +on: S.All.once(S.All{ts, ss, ck}), +co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), who: Who(Some{j}, ts, g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{ts, ss, ck}), ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs),
  h: Tu.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{ts, ss, ck}, cl, cs, m, p, n, z, xs)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{+ou, +one}:
      +i = As.Gives(xs, 1n+k)
      opens(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w, i, co, on, Inl{on.at(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, m, p, n, z, i, em, on, co, who(i), one, ou)}, m1, ho)

def on.boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +em: {m == G.Mode.many() : U32}, +sz: Tu.Sizes(g, Me.Bit(c), wd, k, cs), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), who: Who(Some{j}, ts, g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{ts, ss, ck}), ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs),
  +ot: N.Others.now.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, S.All{ts, ss, ck}, ts, cl, cs, p, n, z), +hb: N.Body.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, S.All{ts, ss, ck}, cl, cs, m, p, n, z), +rd: N.Read.now(O.T(g, q, s, c, e, wd), 1n+k, w0, ts, cs), +dl: N.Deal.now(O.T(g, q, s, c, e, wd), 1n+k, w0, ts, cl, cs), +rp: Gc.And(La.Heard.now(1n+k, cs, N.Prog.two(g), wd, cl, m, p, n, z), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(c)), p, n, z, cl)),
  +fi: N.Said.first(1n+k, N.Firsts(cs, N.Prog.two(g), Me.Bit(c), e, wd, m, p, n, z)), +ba: N.Banks.now(cs, N.Prog.two(g), Me.Bit(c), 1n+k, wd), h: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{+xs, +xb}:
      on.join(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, m, p, n, z, xs, em, Wn.once.of(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, S.All{ts, ss, ck}, ts, cl, cs, p, n, z, ot), co, who, m1, ho, Tu.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{ts, ss, ck}, cl, cs, m, p, n, z, xs, sz, qu, xb, ot, hb, rd, dl, rp, fi, ba))

def mode.of(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +a: S.All, +cl: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, h: N.Body.far(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, a, cl, cs, m, p, n, z)) -> N.Mode.now(cs, N.Prog.two(g), r, e, N.All.tasks(a), 1n+k, m):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{x, _}, _}}}:
      x

# LEMMA. w4: the lane is the one that left
def on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +l64: Gc.Le(2n+k, 64n), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), +w4: S.Link.is(v, N.Prog.two(g), 17, 4), +co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), who: Who(Some{j}, ts, g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{ts, ss, ck}),
  +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs), +hc: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), h: Wn.On(g, q, s, c, e, wd, k, w0, S.All{ts, ss, ck}, j, cs, cl, m, p, n, z)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us), Some{cl}, cs, w):
  match ha hc h:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+w64, _}, _}}}}}} Tuple{+hb, Tuple{Tuple{+rd, Tuple{+dl, Tuple{+aw, +rp}}}, Tuple{+fi, Tuple{+lt, +bn}}}}:
      +two = N.Prog.two(g)
      on.boards(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, m, p, n, z, Gm.many(cs, two, k, Me.Bit(c), e, ts, 1n+k, m, v, sm, l64, vw, ep, mode.of(Some{j}, g, q, s, Me.Bit(c), e, wd, k, S.All{ts, ss, ck}, cl, cs, m, p, n, z, hb), Inr{w4}), ((hw, w64), (lt, (wh, sm))), Wn.quits(two, k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), (v, vw), ec), co, who, m1, ho,
        Wn.others(g, q, s, Me.Bit(c), e, wd, 1n+k, S.All{ts, ss, ck}, Some{j}, cl, cs, m, p, n, z, hb), hb, rd, dl, ((Unit{}, Us.away.less(two, wd, cs, N.Cells.lanes(cl), 1n+k, aw)), rp), fi, (lt, bn), Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, ts, cs, sm, lt, rd))

# The first lane has begun a new epoch
# ------------------------------------

def off.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +z: U32, +i: Nat, co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), kr: Gc.And(On.Knows(None{}, g, q, s, Me.Bit(c), e, wd, k, Gv.Tasks.give(1n+k, i, ts), S.Said.ids(ss), id, Bool.not(c), cl, v, w), Fj.Right(id, Gp.Later(Bool.not(c)), 1n+k, Gv.All.give(1n+k, i, S.All{Con{t0, ts}, ss, ck}))),
  h: Wo.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, i, t0, ts, ss, ck, cl, cs, p, n, z)) -> Lc.Off.with(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, Go.B(k, i, S.All{Con{t0, ts}, ss, ck}), w, St.Told(id, Bool.not(c), cl)):
  match co kr h:
    case Tuple{+wr, Tuple{+sw, Tuple{_, Tuple{+no, Tuple{_, Tuple{Tuple{+hw, +h0}, +hr}}}}}} Tuple{+kn, +rr} Tuple{+bo, Tuple{+one, Tuple{+on, _}}}:
      Ow.off(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, Gv.Task.give(1n+k, i, t0), Gv.Tasks.give(1n+k, i, ts), ss, ck, id, Bool.not(c), t, cl, cs, bs, ds, v, w, p, n, z, hw, h0, hr, wr, rr, noted(S.All{Con{t0, ts}, ss, ck}, 1n+k, i, cl, no), on, sw, kn, one, bo)

def off.boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +z: U32, +sz: Tu.Sizes(g, Me.Bit(c), wd, k, cs), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +on: S.All.once(S.All{Con{t0, ts}, ss, ck}), +co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), who: Who(None{}, ts, g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}), ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), +md: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, n, z),
  h: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{+xs, +xb}:
      +i = As.Gives(xs, 1n+k)
      opens(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w, i, co, on, Inr{off.at(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, p, n, z, i, co, who(i), Wo.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, t0, ts, ss, ck, cl, cs, p, n, z, xs, sz, qu, xb, md))}, m1, ho)

def off.some(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +z: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), who: Who(None{}, ts, g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}),
  +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), +hc: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, n, z), hh: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, n, z)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  match ha hc hh:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+w64, _}, _}}}}}} Tuple{Tuple{Tuple{_, Tuple{_, +on}}, _}, Tuple{Tuple{+rd, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+lt, _}, _}}}}}}}:
      +two = N.Prog.two(g)
      off.boards(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, p, n, z, ((hw, w64), (lt, (wh, sm))), Wn.quits(two, k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), (v, vw), ec), on, co, who, m1, ho, h, Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Con{t0, ts}, cs, sm, lt, rd))

# LEMMA
def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +us0: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +z: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +co: Com(g, q, s, c, e, wd, d, k, w0, most, S.All{us0, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), who: Who(None{}, S.Tasks.rest(us0), g, q, s, c, e, wd, d, k, w0, most, S.All{us0, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{us0, ss, ck}),
  +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{us0, ss, ck}, j, us, vs, bs, cs), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{us0, ss, ck}, cl, cs, p, n, z)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{us0, ss, ck}, j, us), Some{cl}, cs, w):
  match us0 co who m1 ho h:
    case Nil{} +co who m1 +ho +h:
      Empty.absurd(At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Nil{}, ss, ck}, j, us), Some{cl}, cs, w), Od.none(g, q, s, c, e, wd, d, k, w0, most, ss, ck, j, us, vs, bs, cs, cl, p, n, z, w, h))
    case Con{+t0, +ts} +co who m1 +ho +h:
      off.some(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, p, n, z, sm, wh, vw, co, who, m1, ho, ho, co, h, h)

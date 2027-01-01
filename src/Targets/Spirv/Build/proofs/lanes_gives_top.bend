# A lane that left gives its work up
# ==================================
#
# LAW gives: Gives.law of ./lanes_left_case.bend. There is no result, and the lane said already in the last dispatch that it goes: it says so in the other bank too, and it is free. Its task is in no hand then.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as At
import ./lanes_counted_proof.bend as Cp
import ./lanes_flag_join.bend as Fj
import ./lanes_give.bend as Gv
import ./lanes_gives_ends.bend as En
import ./lanes_gives_facts.bend as Gf
import ./lanes_gives_left.bend as Gl2
import ./lanes_gives_many.bend as Gm
import ./lanes_gives_on.bend as On
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_ran.bend as Ga
import ./lanes_gives_right.bend as Gr2
import ./lanes_gives_save.bend as Gv2
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_left_case.bend as Ca
import ./lanes_left_found.bend as Lx
import ./lanes_left_shared.bend as Sh
import ./lanes_lists.bend as Li
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_noted_left.bend as Nl
import ./lanes_now.bend as N
import ./lanes_quits_on.bend as Qo
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S
import ./lanes_turned.bend as T
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_waits_top.bend as Wt

def Xs() -> Data:
  List<&2, U32>

def bit(c: Bool) -> S.Yes(U32.is_lt(Me.Bit(c), 2)):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# What the mode says
# ------------------

def Sound(+g: N.Prog, +a: S.All, +cl: S.Cells) -> Data:
  Gc.And(Gc.And(N.Spaces.order(N.Cells.lanes(cl), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cl))), S.All.once(a))

def sound.of(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: Re.Tasks(), +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +n: U32, +z: U32, h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, wd}, o, a, us, cl, cs, p, n, z)) -> Sound(g, a, cl):
  match h:
    case Tuple{Tuple{_, x}, _}:
      x

def sound(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Sound(g, a, cl):
  match b h:
    case True{} Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, Tuple{Tuple{+ot, _}, _}}}}}:
      sound.of(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, ot)
    case False{} Tuple{+p, Tuple{+n, Tuple{+z, Tuple{+ot, _}}}}:
      sound.of(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, ot)

# The state, from what is known of the lane
# -----------------------------------------

def shut(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +l64: Gc.Le(2n+k, 64n), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), +w4: S.Link.is(v, N.Prog.two(g), 17, 4), +co: En.Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), who: En.Who(Ca.Ix(b, j), Ca.Ts(b, S.All{ts, ss, ck}), g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{ts, ss, ck}),
  +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs), h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us), Some{cl}, cs, w):
  match b who h:
    case True{} who Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, +x}}}}:
      En.on(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, m0, p, n, z, l64, sm, wh, vw, ep, w4, co, who, m1, ho, ho, co, x)
    case False{} who Tuple{+p, Tuple{+n, Tuple{+z, +x}}}:
      En.off(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, p, n, z, sm, wh, vw, co, who, m1, ho, x)

# The lists of the tasks
# ----------------------

def Onces(+us: Re.Tasks()) -> Data:
  Gc.And(S.Yes(S.Nats.once(S.Tasks.lanes(us))), S.Yes(S.Nats.once(S.Tasks.wants(us))))

def onces.rest(ts: Re.Tasks(), h: Onces(ts)) -> Onces(S.Tasks.rest(ts)):
  match ts h:
    case Nil{} h:
      h
    case Con{S.Task{_, +x, +p, +es}, +r} Tuple{+a, +d}:
      (Gr2.once.right(S.Hand.lane(x), S.Tasks.lanes(r), a), Gr2.once.right(S.Entries.ids(es), S.Tasks.wants(r), Gr2.once.right(S.Point.ids(p), Gr2.On(S.Entries.ids(es), S.Tasks.wants(r)), d)))

def onces(b: Bool, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{ts, ss, ck})) -> Onces(Ca.Ts(b, S.All{ts, ss, ck})):
  match b h:
    case True{} Tuple{_, Tuple{_, Tuple{x, Tuple{_, y}}}}:
      (x, y)
    case False{} Tuple{_, Tuple{_, Tuple{x, Tuple{_, y}}}}:
      onces.rest(ts, (x, y))

def onces.give(+us: Re.Tasks(), +l: Nat, +n: Nat, h: Onces(us)) -> Onces(Gv.Tasks.give(l, n, us)):
  match h:
    case Tuple{+x, +y}:
      ((%Equal.sym(Re.Nats(), S.Tasks.lanes(Gv.Tasks.give(l, n, us)), S.Tasks.lanes(us), Gv.lanes(us, l, n)) : S.Yes(S.Nats.once(_)); x), (%Equal.sym(Re.Nats(), S.Tasks.wants(Gv.Tasks.give(l, n, us)), S.Tasks.wants(us), Gv.wants(us, l, n)) : S.Yes(S.Nats.once(_)); y))

def whole(b: Bool, +u: S.Task, ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: N.Task.in(Ca.Ts(b, S.All{ts, ss, ck}), u)) -> N.Task.in(ts, u):
  match b ts h:
    case True{} ts h:
      h
    case False{} Nil{} h:
      h
    case False{} Con{_, _} h:
      Inr{h}

# The lane has its task
# ---------------------

def mine.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +own: Maybe<&2, S.Own>, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +n: Nat, +wr: On.Wrote(g, k, id, Bool.not(c), t, cl, cs, bs, ds, w), +rl: N.Cells.real(N.Prog.layout(g), cs, cl), +wo: Gl2.Words(id, N.Other(Me.Bit(c)), Me.Bit(c), cs, w), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +lv: Gf.Lv(g, N.Other(Me.Bit(c)), e, S.Said.ids(ss), cl, cs, own, k, id, o, r, fs, es), +on: S.All.once(S.All{ts, ss, ck}), +i: N.Task.in(Ca.Ts(b, S.All{ts, ss, ck}), Gr2.Waits(own, 1n+k, id, o, r, fs, es)), oo: Onces(Gv.Tasks.give(1n+k, n, Ca.Ts(b, S.All{ts, ss, ck})))) ->
  Gc.And(On.Knows(Ca.Ix(b, j), g, q, s, Me.Bit(c), e, wd, k, Gv.Tasks.give(1n+k, n, Ca.Ts(b, S.All{ts, ss, ck})), S.Said.ids(ss), id, Bool.not(c), cl, v, w), Fj.Right(id, Gp.Later(Bool.not(c)), 1n+k, Gv.All.give(1n+k, n, S.All{ts, ss, ck}))):
  match oo:
    case Tuple{+ol, +ow}:
      +p = {S.Point.waits{id, o, r, fs} : S.Point}
      (Gf.mine(Ca.Ix(b, j), g, q, s, c, e, wd, Gv.Tasks.give(1n+k, n, Ca.Ts(b, S.All{ts, ss, ck})), S.Said.ids(ss), cl, t, cs, bs, ds, v, w, own, k, id, o, r, fs, es, wr, rl, wo, vw, lv, ol, ow, Gr2.given(Ca.Ts(b, S.All{ts, ss, ck}), 1n+k, n, own, 1n+k, p, es, i)),
        Gr2.mine(Bool.not(c), Gv.All.give(1n+k, n, S.All{ts, ss, ck}), own, 1n+k, id, o, r, fs, es, Gv.once(ts, ss, ck, 1n+k, n, on), Gr2.given(ts, 1n+k, n, own, 1n+k, p, es, whole(b, Gr2.Waits(own, 1n+k, id, o, r, fs, es), ts, ss, ck, i))))

def words.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: On.Wrote(g, k, id, Bool.not(c), t, cl, cs, bs, ds, w)) -> Gl2.Words(id, N.Other(Me.Bit(c)), Me.Bit(c), cs, w):
  match h:
    case Tuple{_, Tuple{_, Tuple{+tw, Tuple{Tuple{+a, +r}, _}}}}:
      Gf.words(c, id, cs, bs, ds, w, a, r, tw)

def mine.who(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +own: Maybe<&2, S.Own>, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +one: S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(c))), 1), +on: S.All.once(S.All{ts, ss, ck}), +i: N.Task.in(Ca.Ts(b, S.All{ts, ss, ck}), Gr2.Waits(own, 1n+k, id, o, r, fs, es)), tk: N.Tasks.now.far(Ca.Ix(b, j), Ca.Ts(b, S.All{ts, ss, ck}), O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(ss), cl, cs),
  co: En.Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w)) -> En.Who(Ca.Ix(b, j), Ca.Ts(b, S.All{ts, ss, ck}), g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w):
  match co:
    case Tuple{+wr, Tuple{_, Tuple{+rl, _}}}:
      +lv = {Gf.said(own, Ca.Ix(b, j), g, q, s, c, e, wd, 1n+k, S.Said.ids(ss), cl, cs, k, id, o, r, fs, es, one, Gf.at(Ca.Ts(b, S.All{ts, ss, ck}), Gr2.Waits(own, 1n+k, id, o, r, fs, es), Ca.Ix(b, j), O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(ss), cl, cs, tk, i)) : Gf.Lv(g, N.Other(Me.Bit(c)), e, S.Said.ids(ss), cl, cs, own, k, id, o, r, fs, es)}
      +oo = {onces(b, ts, ss, ck, on) : Onces(Ca.Ts(b, S.All{ts, ss, ck}))}
      +wo = {words.of(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, w, wr) : Gl2.Words(id, N.Other(Me.Bit(c)), Me.Bit(c), cs, w)}
      +n => mine.at(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, id, t, ds, v, w, own, o, r, fs, es, n, wr, rl, wo, vw, lv, on, i, onces.give(Ca.Ts(b, S.All{ts, ss, ck}), 1n+k, n, oo))

# The lane has none
# -----------------

# the offer that the state speaks of is the one that the lane waits for
def same(+g: N.Prog, +k: Nat, +a: S.All, +cl: S.Cells, +cs: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +id: Nat, +m: Nat, +z: Nat, +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +nt: Cp.Notes(a, cl, N.Prog.layout(g), cs), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +sq: Gc.Spots.has(N.Cells.notes(cl), z, S.Record.words()), +x: Rd.Place(cs, N.Prog.two(g), 1n+k, i, id), +y: Rd.Place(cs, N.Prog.two(g), 1n+k, m, z)) -> {z == id : Nat}:
  Li.bytes.one(z, id, Rd.near(cl, N.Prog.layout(g), a, cs, z, nt, sq), Rd.near(cl, N.Prog.layout(g), a, cs, id, nt, sp), Equal.sym(U32, S.Bytes(id), S.Bytes(z), K.p2.snd({i == m : Nat}, {S.Bytes(id) == S.Bytes(z) : U32}, Rd.same(cs, N.Prog.two(g), 1n+k, i, id, m, z, x, y))))

def left.spots(+bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +notes: List<&2, Gc.Spot>, +i: Nat, +id: Nat, h: Lx.Left(bs, v, two, notes, i, id)) -> Gc.Spots.has(notes, id, S.Record.words()):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}:
      x

def No2(+a: S.All, +id: Nat) -> Data:
  Gc.And({S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == False{} : Bool}, {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == False{} : Bool})

def none(+g: N.Prog, +k: Nat, +a: S.All, +cl: S.Cells, +cs: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +id: Nat, +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +nt: Cp.Notes(a, cl, N.Prog.layout(g), cs), +le: Lx.Left(cs, v, N.Prog.two(g), N.Cells.notes(cl), i, id), h: N.Lane.gone(N.Prog.two(g), v, cs, N.Cells.notes(cl), S.Tasks.owns(N.All.tasks(a)), S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)))) -> No2(a, id):
  match h:
    case Tuple{_, Tuple{_, Tuple{+z, Tuple{+m, Tuple{+h8, Tuple{+a20, Tuple{+ai, Tuple{+sq, Tuple{+nw, Tuple{_, Tuple{_, Tuple{+no, _}}}}}}}}}}}}:
      +two = N.Prog.two(g)
      +e = {same(g, k, a, cl, cs, v, i, id, m, z, sm, vw, nt, left.spots(cs, v, two, N.Cells.notes(cl), i, id, le), sq, Rd.place(cs, two, 1n+k, v, N.Cells.notes(cl), i, id, sm, vw, le),
        (Mk.link.of(cs, 1n+k, two, v, 20n, 20, Gr.U(1n+m), sm, vw, {==}, a20), (Mk.link.of(cs, 1n+k, two, v, Mk.Rec(m), Gr.U(Mk.Rec(m)), S.Bytes(z), sm, vw, {==}, ai), h8))) : {z == id : Nat}}
      %e : No2(a, _)
      (T.no.not(S.Nats.has(S.Tasks.wants(N.All.tasks(a)), z), nw), T.no.not(S.Nats.has(S.Tasks.owns(N.All.tasks(a)), z), no))

def gone.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +bu: {S.Nats.has(S.Tasks.lanes(Ca.Ts(b, S.All{ts, ss, ck})), 1n+k) == False{} : Bool}, nn: No2(S.All{ts, ss, ck}, id)) ->
  Gc.And(On.Knows(Ca.Ix(b, j), g, q, s, Me.Bit(c), e, wd, k, Gv.Tasks.give(1n+k, n, Ca.Ts(b, S.All{ts, ss, ck})), S.Said.ids(ss), id, Bool.not(c), cl, v, w), Fj.Right(id, Gp.Later(Bool.not(c)), 1n+k, Gv.All.give(1n+k, n, S.All{ts, ss, ck}))):
  match nn:
    case Tuple{+nw, +no}:
      +us = {Ca.Ts(b, S.All{ts, ss, ck}) : Re.Tasks()}
      +l = {1n+k : Nat}
      (Gf.gone(Ca.Ix(b, j), g, q, s, Me.Bit(c), e, wd, k, Gv.Tasks.give(l, n, us), S.Said.ids(ss), id, Bool.not(c), cl, v, w, (%Equal.sym(Re.Nats(), S.Tasks.lanes(Gv.Tasks.give(l, n, us)), S.Tasks.lanes(us), Gv.lanes(us, l, n)) : {S.Nats.has(_, l) == False{} : Bool}; bu)),
        Gr2.gone(Bool.not(c), Gv.All.give(l, n, S.All{ts, ss, ck}), l, id, (%Equal.sym(Re.Nats(), S.Tasks.wants(Gv.Tasks.give(l, n, ts)), S.Tasks.wants(ts), Gv.wants(ts, l, n)) : {S.Nats.has(_, id) == False{} : Bool}; nw), (%Equal.sym(Re.Nats(), S.Tasks.owns(Gv.Tasks.give(l, n, ts)), S.Tasks.owns(ts), Gv.owns(ts, l, n)) : {S.Nats.has(_, id) == False{} : Bool}; no)))

def gone.who(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +bu: {S.Nats.has(S.Tasks.lanes(Ca.Ts(b, S.All{ts, ss, ck})), 1n+k) == False{} : Bool}, +nn: No2(S.All{ts, ss, ck}, id)) -> En.Who(Ca.Ix(b, j), Ca.Ts(b, S.All{ts, ss, ck}), g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w):
  +n => gone.at(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, id, t, ds, v, w, n, bu, nn)

# Each memory after the save
# --------------------------

def who(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +t: U32, +ds: Mm.Buffers, +x: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +nt: Cp.Notes(S.All{ts, ss, ck}, cl, N.Prog.layout(g), cs), +le: Lx.Left(cs, v, N.Prog.two(g), N.Cells.notes(cl), i, id), +one: S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(c))), 1), +on: S.All.once(S.All{ts, ss, ck}), tk: N.Tasks.now.far(Ca.Ix(b, j), Ca.Ts(b, S.All{ts, ss, ck}), O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(ss), cl, cs),
  co: En.Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, x), h: Gc.Alt(Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, v, i, id), Ca.Gone(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, v, id))) -> En.Who(Ca.Ix(b, j), Ca.Ts(b, S.All{ts, ss, ck}), g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, x):
  match h:
    case Inl{Tuple{+own, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{+ti, _}}}}}}}:
      mine.who(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, id, t, ds, v, x, own, o, r, fr, es, vw, one, on, ti, tk, co)
    case Inr{Tuple{+lg, Tuple{_, +bu}}}:
      gone.who(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, id, t, ds, v, x, bu, none(g, k, S.All{ts, ss, ck}, cl, cs, v, i, id, sm, vw, nt, le, lg))

def com(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +t: U32, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +l64: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(cs, bs), +w64: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +wh: M.Whole(cs, 1), +rl: N.Cells.real(N.Prog.layout(g), cs, cl), +fi: S.Cells.fine(N.Prog.layout(g), cl), +no: N.Noted(N.Numbers(S.All{ts, ss, ck}), N.Cells.notes(cl)), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +la: S.Note.is(cs, id, Gp.Later(Bool.not(c)), t), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), so: Sound(g, S.All{ts, ss, ck}, cl),
  h: Hp.Ex(Mm.Buffers, v1 => Gc.And(Gc.And(Gt.First(id, Bool.not(c), bs, ds), St.Rest(ds, w)), Gc.And(Gc.And(S.View.of(ds, 1n+k, N.Prog.two(g), v1), {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(Bool.not(c))), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}),
    Gc.And(Gv2.Freed(N.Prog.two(g), 1n+k, v1, w), Sa.Keeps(Re.Zones(g, 1n+k, cl, Gt.Rc(id, Bool.not(c)), [17], Nil{}), cs, w)))))) -> En.Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, w):
  match so h:
    case Tuple{+sl, _} Tuple{+v1, Tuple{+fr, Tuple{Tuple{+vd, +wt}, Tuple{+fe, +kp}}}}:
      ((l64, (ro, (tw, (fr, (kp, ((fi, rl), (sl, (Qo.fits(cs, Nl.pages(cs, wh)), (sp, la))))))))), ((vw, (v1, ((vw, (vd, wt)), fe))), (rl, (no, (ep, ((w64, h0), bit(c)))))))

def once.of(+g: N.Prog, +a: S.All, +cl: S.Cells, h: Sound(g, a, cl)) -> S.All.once(a):
  match h:
    case Tuple{_, x}:
      x

def two.links(+cs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +notes: List<&2, Gc.Spot>, +i: Nat, +id: Nat, h: Lx.Left(cs, v, two, notes, i, id)) -> S.Link.is(v, two, 17, 4):
  match h:
    case Tuple{Tuple{_, x}, _}:
      x

def one.of(lf: Bool, +cs: Mm.Buffers, +id: Nat, +b: Bool, +y: U32, +t: U32, +e: S.Yes(lf), h: Lx.Record(cs, id, b, y, lf, t)) -> S.Note.is(cs, id, U32.add(6, Me.Bit(b)), 1):
  match lf e h:
    case False{} e _:
      K.ff(S.Note.is(cs, id, U32.add(6, Me.Bit(b)), 1), e)
    case True{} _ Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def width(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> Gc.Le(w0, 64n):
  match h:
    case Tuple{Tuple{_, x}, _}:
      x

def after(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +x: Mm.Buffers, ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), wh: Gc.Alt(Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, v, i, id), Ca.Gone(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, v, id)), +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == True{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), S.All{ts, ss, ck}), h: Ga.Given(g, k, cl, cs, bs, id, Bool.not(c), v, x)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us), Some{cl}, cs, x):
  match ca h:
    case Tuple{Tuple{Tuple{+ro, Tuple{+l64, Tuple{+tw, Tuple{+ep, _}}}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{Tuple{+w1, +w64}, Tuple{_, Tuple{+nt, _}}}}, +mo}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+vw, Tuple{+le, Tuple{+rl, Tuple{_, +fi}}}}}}}}}} Tuple{+ds, +gi}:
      +two = N.Prog.two(g)
      +so = {sound(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, mo) : Sound(g, S.All{ts, ss, ck}, cl)}
      +ev = {Gm.seen(cs, two, 1n+k, v, 47n, e, {==}, sm, vw, Sh.link(two, 1n+k, bs, cs, 47n, G.At.epoch(), e, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), {==}, {==}, (v, vw), ep)) : S.Link.is(v, two, G.At.epoch(), e)}
      +co = {com(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, cl, id, t, ds, v, x, l64, ro, tw, w64, width(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, ho), w1, rl, fi, K.p2.fst(N.Noted(N.Numbers(S.All{ts, ss, ck}), N.Cells.notes(cl)), Gc.And(N.Cells.real(N.Prog.layout(g), cs, cl), M.Whole(cs, 1)), nt), left.spots(cs, v, two, N.Cells.notes(cl), i, id, le), Ga.later(Bool.not(c), cs, id, y, lf, t, rc), vw, ev, so, gi) : En.Com(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, id, t, ds, v, x)}
      shut(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, id, t, ds, v, x, l64, sm, w1, vw, ev, two.links(cs, v, two, N.Cells.notes(cl), i, id, le), co,
        who(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, t, ds, x, sm, vw, nt, le, one.of(lf, cs, id, Bool.not(c), y, t, T.and.right(Et.Here(Gr.U(1n+k), w), lf, hq), rc), once.of(g, S.All{ts, ss, ck}, cl, so), Wt.tasks(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, mo), co, wh), m, ho, mo)

# The law
# -------

def done.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), cb: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +wh: Gc.Alt(Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, v, i, id), Ca.Gone(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, b, cl, v, id)), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == True{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), S.All{ts, ss, ck})) -> Ga.Done(O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us), vs, bs, Some{cl}, cs):
  match cb:
    case Tuple{Tuple{Tuple{+ro, Tuple{+l64, Tuple{+tw, Tuple{+ep, Tuple{+kn, +rs}}}}}, Tuple{_, Tuple{Tuple{+sm, _}, _}}}, Tuple{+s0, +ba}}:
      Ga.done(g, q, s, c, e, wd, d, k, w0, most, S.All{ts, ss, ck}, j, us, vs, bs, cs, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ro, sm, l64, tw, ep, kn, rs, s0, ba, hs, rc, hq, +x => gi => after(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, x, ca, wh, rc, hq, m, gi))

def done(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +wh: Gc.Alt(Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), Ca.Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, id)), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == True{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ga.Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match a ca wh m:
    case S.All{+ts, +ss, +ck} +ca +wh m:
      done.of(g, q, s, c, e, wd, d, k, w0, most, ts, ss, ck, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ca, ca, wh, hs, rc, hq, m)

# LAW
def gives() -> Ca.Gives.law():
  +g => +q => +s => +c => +e => +wd => +d => +k => +w0 => +most => +a => +j => +us => +vs => +bs => +cs => +b => +cl => +tn => +v => +p => +f => +w => +bw => +xs => +i => +id => +sa => +lf => +t => +y => +ca => +wh => hs => rc => hq => m => +yy => ex => +qq => va =>
    Ga.run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, vs, bs, done(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ca, wh, hs, rc, hq, m), yy, ex, qq, va)

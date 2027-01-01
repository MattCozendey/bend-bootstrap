# A lane that works for an offer comes to a jump with a wrong number of words
# ===========================================================================
#
# LAW falls: Falls.law of ./lanes_trap_law.bend, for any kind of turn. The lane saves from the state where Wrong has put the 0 back (./lanes_trap_back.bend), and that is the state of a lane whose work failed (./lanes_trap_gives.bend)

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_steps.bend as Lsp
import ./lanes_inside_law.bend as I
import ./lanes_stay_kind.bend as Sk
import ./lanes_saved.bend as Sa
import ./lanes_fails_law.bend as Fa
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_wide.bend as Wi
import ./lanes_fail_writes.bend as Fw
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_main.bend as M
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/lets.bend as Le
import ./lanes_own_law.bend as Ol
import ./lanes_lost.bend as Lo
import ./lanes_rest.bend as Re
import ./lanes_room.bend as Ro2
import ./lanes_went.bend as We
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_saves.bend as Qs
import ./lanes_boots.bend as Bo
import ./lanes_bridge.bend as Br
import ./lanes_links.bend as Ln
import ./lanes_end_law.bend as El
import ./lanes_sizes_on.bend as Sz
import ./lanes_turn_fails.bend as Tf
import ./lanes_quits_sets.bend as Qe
import ./lanes_failed.bend as Fd
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ./lanes_atop.bend as At
import ./lanes_quits_law.bend as Ql
import ./lanes_trap_save.bend as Tv
import ./lanes_next_opens.bend as Nx
import ./lanes_trap_law.bend as Law
import ./lanes_trap_back.bend as Tb
import ./lanes_trap_gives.bend as Gv
import ./lanes_trap_known.bend as Kw
import ../../Machine/impl.bend as Ma

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The variables behind the turn
# -----------------------------

def has.stay(+vs: Vs(), +ys: Vs(), +i: U32, +x: U32, e: {Me.At(U32, ys, i, 0) == Me.At(U32, vs, i, 0) : Mu()}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(ys, i, x):
  Equal.trans(Mu(), Me.At(U32, ys, i, 0), Me.At(U32, vs, i, 0), Some{x}, e, h)

# Fail is another one
def has.with(+ys: Vs(), +i: U32, +x: U32, +n: {U32.is_eq(G.Fail(), i) == False{} : Bool}, h: S.Vars.has(ys, i, x)) -> S.Vars.has(Tb.Vars(ys), i, x):
  has.stay(ys, Tb.Vars(ys), i, x, Sc.with.other(ys, G.Fail(), 0, 1, i, n), h)

def Free(js: Vs()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({U32.is_eq(G.Fail(), i) == False{} : Bool}, Free(rest))

def stay.with(+js: Vs(), +vs: Vs(), +ys: Vs(), +n: Free(js), h: Fw.Stay(js, vs, ys)) -> Fw.Stay(js, vs, Tb.Vars(ys)):
  match js n h:
    case Nil{} _ _:
      Unit{}
    case Con{+i, +rest} Tuple{+a, +b} Tuple{x, t}:
      (Equal.trans(Mu(), Me.At(U32, Tb.Vars(ys), i, 0), Me.At(U32, ys, i, 0), Me.At(U32, vs, i, 0), Sc.with.other(ys, G.Fail(), 0, 1, i, a), x), stay.with(rest, vs, ys, b, t))

def less.with(+vs: Vs(), +ys: Vs(), h: Wi.Less(vs, ys)) -> Wi.Less(vs, Tb.Vars(ys)):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{a, Tuple{+b, c}}}}:
      (x, (y, (a, (has.with(ys, G.Fc(), y, {==}, b), c))))

# The turn
# --------

def Ends(+h: L.Here, +ps: Wi.Ps(), +y: Me.St, +ds: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +ys: Vs()) -> Data:
  Hp.Ex(Mm.Buffers, d2 => Gc.And(Tv.Zero(Ln.Start(L.Here.l(h), L.Here.two(h)), ds, d2), {L.Does(L.Save.code(), L.Here.n(h), y) == L.Does(L.Save.code(), L.Here.n(h), Me.St{ys, d2}) : Maybe<&2, Me.St>}))

def ends(+h: L.Here, +ps: Wi.Ps(), +vs: Vs(), +bs: Mm.Buffers, +y1: Vs(), +d6: Mm.Buffers, +ds: Mm.Buffers, +hb: S.Vars.has(vs, G.Base(), Ln.Start(L.Here.l(h), L.Here.two(h))), +sx: Law.Six(Ln.Start(L.Here.l(h), L.Here.two(h)), ds, d6), +lt: Fa.Lent(vs), +sy: Fw.Stay(Wi.Kept(), vs, y1), ag: Tb.Again(Ln.Start(L.Here.l(h), L.Here.two(h)), ds, d6)) -> Ends(h, ps, Me.St{y1, d6}, ds, vs, bs, Tb.Vars(y1)):
  match sx lt sy ag:
    case Tuple{_, +w6} Tuple{+me, Tuple{+as, Tuple{+hm, Tuple{+ha, +nz}}}} Tuple{_, Tuple{+e1, Tuple{_, Tuple{+e3, Tuple{+e4, _}}}}} Tuple{+d2, Tuple{+zr, +wz}}:
      +i = Ln.Start(L.Here.l(h), L.Here.two(h))
      +b = {has.stay(vs, y1, G.Base(), i, e1, hb) : S.Vars.has(y1, G.Base(), i)}
      +m = {has.stay(vs, y1, G.Me(), me, e3, hm) : S.Vars.has(y1, G.Me(), me)}
      +a = {has.stay(vs, y1, G.Aside(), as, e4, ha) : S.Vars.has(y1, G.Aside(), as)}
      (d2, (zr, Tb.same(L.Here.n(h), y1, d6, d2, i, me, as, b, m, a, has.with(y1, G.Base(), i, {==}, b), has.with(y1, G.Me(), me, {==}, m), has.with(y1, G.Aside(), as, {==}, a), nz, W.there(ds, 0, i, 6, d6, w6), wz)))

def wrote(+ps: Wi.Ps(), +vs: Vs(), +bs: Mm.Buffers, +y1: Vs(), +ds: Mm.Buffers, +r1: Le.Room(y1), sy: Fw.Stay(Wi.Kept(), vs, y1), ls: Wi.Less(vs, y1), fr: Sa.From(Wi.Words(Lsp.D(vs, G.Base()), Lsp.D(vs, G.Rel()), ps), bs, ds), bi: Fw.Bits(Fw.Spot(Lsp.D(vs, G.Base()), Lsp.D(vs, G.Rel())), bs, ds)) -> Qd.Turned(ps, vs, bs, Tb.Vars(y1), ds):
  (Le.with.same(y1, G.Fail(), 0, 1, Le.there(y1, G.Fail(), r1, {==})), (stay.with(Wi.Kept(), vs, y1, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))), sy), (less.with(vs, y1, ls), (fr, bi))))

def bases(+d: M.Disp, +l: Nat, +two: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, two, wd, u), +sv: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, u}} : Maybe<&2, Me.St>}, +kn: Ol.Kept(l, two, r, wd, d, vs, bs)) -> Gc.And(S.Vars.has(vs, G.Base(), Ln.Start(l, two)), S.Vars.has(vs, G.Rel(), Fd.Rl(two))):
  +q = U32.is_eq(r, 1)
  Ql.bases(l, two, Bool.not(q), wd, vs, bs, El.vars.of(d, l, two, q, wd, vs, bs, yv, u, hl, sv, ft, (%Equal.sym(U32, Me.Bit(q), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, wd, d, vs, bs); kn)))

def got(room: Ro2.Room.law(), +ps: Wi.Ps(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +y1: Vs(), +d6: Mm.Buffers, +ds: Mm.Buffers, +i: N.Far, +ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, wi: Nx.Open.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u, cs), +le: Gc.Le(1n+l, wd),
  +ly: {List.length(&2, U32, Tb.Vars(y1)) == Qe.Long() : Nat}, +ky: Gc.And(L.Known(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{y1, d6}), L.Stays(L.Lo.code(l), Gr.U(l), Me.St{y1, d6})), +wr: Qd.Turned(ps, vs, bs, Tb.Vars(y1), ds), +pr: Qpr.Pr(l, ps, N.Prog.two(g), bs), +lt: Fa.Lent(vs), +bu: L.Busy(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}), kn: Ql.Kn(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, vs, bs),
  +sv: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, u}} : Maybe<&2, Me.St>}, m: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, ss, ck}), +op: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ft: M.Fits(d, N.Prog.two(g), wd, u), +sz: Bo.Sizes(b0, u), +nr: We.Near(most, i), +wt: I.Went(False{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, S.All{ts, ss, ck}, i, u), en: Ends(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, ps, Me.St{y1, d6}, ds, vs, bs, Tb.Vars(y1))) -> Gv.Back(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, u, cs, Me.St{y1, d6}):
  match en:
    case Tuple{+d2, Tuple{+zr, +es}}:
      Gv.turned(ps, g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, vs, bs, Tb.Vars(y1), ds, d2, Ln.Start(l, N.Prog.two(g)), zr, Me.St{y1, d6}, es, yv, u, room, i, ts, ss, ck, cs, wi, le, ly, ky, wr, pr, lt, bu, kn, sv, m, op, ft, sz, nr, wt)

def state(+i: N.Far, +h: L.Here, +a: S.All, +u: Mm.Buffers, op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u)) -> Gc.Alt(L.Open.on.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u), Gc.Alt(L.Open.off.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u), L.Open.stop.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u))):
  match op:
    case Tuple{Tuple{st, _}, _}:
      st

def back(room: Ro2.Room.law(), +ps: Wi.Ps(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +y1: Vs(), +d6: Mm.Buffers, +ds: Mm.Buffers, +i: N.Far, +ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, wi: Nx.Open.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u, cs), +le: Gc.Le(1n+l, wd),
  +rn: {L.Run(Pa.Pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{y1, d6}} : Maybe<&2, Me.St>}, +sx: Law.Six(Law.Spot(vs), ds, d6), +sy: Fw.Stay(Wi.Kept(), vs, y1), +ls: Wi.Less(vs, y1), +fr: Sa.From(Wi.Words(Law.Spot(vs), Lsp.D(vs, G.Rel()), ps), bs, ds), +bi: Fw.Bits(Fw.Spot(Law.Spot(vs), Lsp.D(vs, G.Rel())), bs, ds), +pr: Qpr.Pr(l, ps, N.Prog.two(g), bs), +lt: Fa.Lent(vs), +bu: L.Busy(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}), kn: Ql.Kn(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, vs, bs),
  +sv: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, u}} : Maybe<&2, Me.St>}, m: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, ss, ck}), +op: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ft: M.Fits(d, N.Prog.two(g), wd, u), +sz: Bo.Sizes(b0, u), +nr: We.Near(most, i), +wt: I.Went(False{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, S.All{ts, ss, ck}, i, u)) -> Gv.Back(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, u, cs, Me.St{y1, d6}):
  match kn:
    case Tuple{+k, Tuple{+kl, +hs}}:
      +two = N.Prog.two(g)
      +h = {L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0} : L.Here}
      +x = {Me.St{vs, bs} : Me.St}
      +hl = {Sz.lane.most(d, two, wd, l, u, le, ft) : Gc.Le(1n+l, 64n)}
      +ro = {Qs.room(d, two, wd, u, ft) : Re.Room(two)}
      +hr = {Ql.low(i, g, q, s, r, e, wd, l, w0, S.All{ts, ss, ck}, u, state(i, h, S.All{ts, ss, ck}, u, op)) : S.Yes(U32.is_lt(r, 2))}
      +ba = {bases(d, l, two, r, hr, wd, vs, bs, yv, u, hl, ft, sv, (k, kl)) : Gc.And(S.Vars.has(vs, G.Base(), Ln.Start(l, two)), S.Vars.has(vs, G.Rel(), Fd.Rl(two)))}
      +hb = {Lo.fst(S.Vars.has(vs, G.Base(), Ln.Start(l, two)), S.Vars.has(vs, G.Rel(), Fd.Rl(two)), ba) : S.Vars.has(vs, G.Base(), Ln.Start(l, two))}
      +hd = {Lo.snd(S.Vars.has(vs, G.Base(), Ln.Start(l, two)), S.Vars.has(vs, G.Rel(), Fd.Rl(two)), ba) : S.Vars.has(vs, G.Rel(), Fd.Rl(two))}
      +lv = {Tf.room.known(h, x, k) : {List.length(&2, U32, vs) == Qe.Long() : Nat}}
      +l1 = {Ql.long(Pa.Pass(), Gr.U(l), vs, bs, y1, d6, rn, lv) : {List.length(&2, U32, y1) == Qe.Long() : Nat}}
      +rv = {Lsp.room(vs, lv) : Le.Room(vs)}
      +r1 = {Lsp.room(y1, l1) : Le.Room(y1)}
      +s1 = {(%At.held.is(vs, G.Base(), Ln.Start(l, two), hb) : Law.Six(_, ds, d6); sx) : Law.Six(Ln.Start(l, two), ds, d6)}
      +ky = {Kw.known(h, ps, vs, bs, y1, d6, rv, r1, Qe.sets(vs, y1, rv, r1, lv, l1, sy), hl, ro, hb, hd, Ql.banked(r, hr, vs, Ql.bank.of(h, x, k)), (ds, (Qd.from.of(l, two, ps, vs, bs, ds, hb, hd, fr), s1)), k, kl) : Gc.And(L.Known(h, Me.St{y1, d6}), L.Stays(L.Lo.code(l), Gr.U(l), Me.St{y1, d6}))}
      got(room, ps, g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, vs, bs, yv, u, y1, d6, ds, i, ts, ss, ck, cs, wi, le, Equal.trans(Nat, List.length(&2, U32, Tb.Vars(y1)), List.length(&2, U32, y1), Qe.Long(), Lsp.with.len(y1, G.Fail(), 0, 1), l1), ky, wrote(ps, vs, bs, y1, ds, r1, sy, ls, fr, bi), pr, lt, bu, (k, (kl, hs)), sv, m, op, ft, sz, nr, wt,
        ends(h, ps, vs, bs, y1, d6, ds, hb, s1, lt, sy, Tb.again(Ln.Start(l, two), ds, d6, s1)))

# The law
# -------

def goes(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +y: Me.St, +run: L.Var(x, Ma.Run(), 1), +rn: {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, +sp: L.Stopped(L.Here.n(h), y), k: Gv.Back(h, C.St.bs(u), cs, y)) -> Sk.Goes(h, x, u, a, Some{cs}):
  (+ds, k1) = k
  (+z, k2) = k1
  (+b, k3) = k2
  (+i, k4) = k3
  (m, (+wm, +n)) = k4
  (+w, +mv) = wm
  (0n, (y, (z, (b, (i, (m, ((y, (((1, (run, {==})), rn), {==})), (Some{ds}, ((w, Sk.moved(h, C.St.bs(u), cs, ds, mv)), Inr{(sp, n)})))))))))

def falls.at(room: Ro2.Room.law(), +ps: Wi.Ps(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +ub: Mm.Buffers, +ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +i: N.Far, +cs: S.Cells, +y1: Vs(), +d6: Mm.Buffers, m: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, ss, ck}), +le: Gc.Le(1n+l, wd), +wk: I.Works(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}), +sv: I.Saves(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}, Me.St{yv, ub}), +old: I.Old(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, S.All{ts, ss, ck}, i, ub), wi: Nx.Open.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, ub, cs),
  +rn: {L.Run(Pa.Pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{y1, d6}} : Maybe<&2, Me.St>}, +sp: L.Stopped(Gr.U(l), Me.St{y1, d6}), fe: Law.Fell(ps, Me.St{vs, bs}, Me.St{y1, d6}), +pr: Qpr.Pr(l, ps, N.Prog.two(g), bs), +lt: Fa.Lent(vs)) -> Sk.Goes(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}, Me.St{yv, ub}, S.All{ts, ss, ck}, Some{cs}):
  match wk old fe:
    case Tuple{_, Tuple{+run, Tuple{+kn, Tuple{_, +bu}}}} Tuple{+op, Tuple{+ft, Tuple{+sz, Tuple{+nr, +wt}}}} Tuple{+ds, Tuple{+sx, Tuple{Tuple{+sy, +ls}, Tuple{+fr, +bi}}}}:
      goes(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}, Me.St{yv, ub}, S.All{ts, ss, ck}, cs, Me.St{y1, d6}, run, rn, sp,
        back(room, ps, g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, vs, bs, yv, ub, y1, d6, ds, i, ts, ss, ck, cs, wi, le, rn, sx, sy, ls, fr, bi, pr, lt, bu, Ql.knows(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, vs, bs, kn), sv, m, op, ft, sz, nr, wt))

def falls.of(room: Ro2.Room.law(), +ps: Wi.Ps(), h: L.Here, x: Me.St, u: Me.St, a: S.All, +i: N.Far, +cs: S.Cells, y: Me.St, m: N.Means(L.Here.t(h), a), +le: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), wi: Sk.With(Some{cs}, h, i, a, C.St.bs(u)), +rn: {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, +sp: L.Stopped(L.Here.n(h), y), fe: Law.Fell(ps, x, y), +pr: Qpr.Pr(L.Here.l(h), ps, L.Here.two(h), C.St.bs(x)), +lt: Fa.Lent(C.St.vs(x))) -> Sk.Goes(h, x, u, a, Some{cs}):
  match h x u a y m le wk sv old wi rn sp fe pr lt:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +wd}, +d, +l, +w0, +most, +a0, +j, +b0} Me.St{+vs, +bs} Me.St{+yv, +ub} S.All{+ts, +ss, +ck} Me.St{+y1, +d6} m +le +wk +sv +old wi +rn +sp fe +pr +lt:
      falls.at(room, ps, g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, vs, bs, yv, ub, ts, ss, ck, i, cs, y1, d6, m, le, wk, sv, old, wi, rn, sp, fe, pr, lt)

# LAW, from Room.law
def falls(room: Ro2.Room.law()) -> Law.Falls.law():
  +ps => +h => +x => +u => +a => +i => +cs => +y => _ => m => +le => _ => +wk => +sv => +old => wi => +rn => +sp => fe => +pr => +lt => falls.of(room, ps, h, x, u, a, i, cs, y, m, le, wk, sv, old, wi, rn, sp, fe, pr, lt)

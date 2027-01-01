# A lane gives its offer back in a turn: the state behind it, with the cells
# ==========================================================================
#
# As ./lanes_quits_law.bend, but the cells behind are named, and the turn can end in another state y than that from which the lane saves: with the status 6, which the save takes away first (./lanes_trap_back.bend)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_trap_grows.bend as Tg
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_own_law.bend as Ol
import ./lanes_fails_law.bend as Fa
import ./lanes_given_up.bend as Gu
import ./lanes_lost.bend as Lo
import ./lanes_rest.bend as Re
import ./lanes_room.bend as Ro2
import ./lanes_room_task.bend as Rt
import ./lanes_run_sizes.bend as Ra
import ./lanes_went.bend as We
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_state.bend as Q
import ./lanes_boots.bend as Bo
import ./lanes_bridge.bend as Br
import ./lanes_end_law.bend as El
import ./lanes_next_call.bend as Nc
import ./lanes_sizes_on.bend as Sz
import ./lanes_steps.bend as St
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_off.bend as Ro
import ./lanes_quits_none.bend as Qn
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_sets.bend as Qe
import ../../Machine/proofs/lens.bend as Ln2
import ../../Machine/proofs/slice.bend as Sc
import ../../Shader/proofs/code.bend as C
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_law.bend as Ql
import ./lanes_trap_after.bend as Ta
import ./lanes_trap_off.bend as To
import ./lanes_trap_save.bend as Tv
import ./lanes_trap_named.bend as Tm
import ./lanes_lane_call.bend as Lc
import ./lanes_next_opens.bend as Nx
import ./lanes_stay_kind.bend as Sk
import ./lanes_inside_law.bend as I

def Tasks() -> Data:
  List<&2, S.Task>

def Saids() -> Data:
  List<&2, S.Said>

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# WHAT IS LEFT of the turn: the lanes have b, the lane is done with its offer, and the cells are one step further. u: the memory that the lane saved before. y: where the turn ended
def Back(+h: L.Here, +u: Mm.Buffers, +cs: S.Cells, +y: Me.St) -> Type:
  Sigma<&2, &1, S.Cells, ds => Sigma<&2, &1, Me.St, z => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Gc.And(Gc.And(Sk.With(Some{ds}, h, i, b, C.St.bs(z)), Sk.Moved(h, u, cs, ds)), I.New(True{}, h, y, z, b, i))>>>>

# The state without the offer
# ---------------------------

def far.on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells, +k: Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs)) -> L.Open.on.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w):
  (cs, k)

def far.off(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells, +k: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs)) -> L.Open.off.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w):
  (cs, k)

# the cells behind
def Cut(+h: L.Here, +g: N.Prog, +i: N.Far, +a: S.All, +w: Mm.Buffers, +cs: S.Cells) -> Data:
  Hp.Ex(S.Cells, ds => Gc.And(Nx.Open.with(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, w, ds), Tm.Stepped(g, L.Here.l(h), cs, ds)))

def cut(+i: N.Far, +t0: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +g: N.Prog, +a: S.All, +w: Mm.Buffers, +cs: S.Cells, st: Ta.State(i, t0, g, l, w0, a, w, cs)) -> Cut(L.Here{t0, d, l, w0, most, a0, j, b0}, g, i, a, w, cs):
  match st:
    case Inl{Tuple{+ds, Tuple{x, y}}}:
      (ds, (Inl{x}, y))
    case Inr{Tuple{+ds, Tuple{x, y}}}:
      (ds, (Inr{x}, y))

def opened(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells, k: Nx.Open.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs)) -> Qa.State(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, w):
  match k:
    case Inl{+x}:
      Inl{far.on(i, g, q, s, r, e, wd, l, w0, a, w, cs, x)}
    case Inr{+x}:
      Inr{far.off(i, g, q, s, r, e, wd, l, w0, a, w, cs, x)}

def moved(+h: L.Here, +u: Mm.Buffers, +g: N.Prog, +eg: {g == Nc.Prog.of(L.Here.t(h)) : N.Prog}, +cs: S.Cells, +ds: S.Cells, k: Tm.Stepped(g, L.Here.l(h), cs, ds)) -> Sk.Moved(h, u, cs, ds):
  match k:
    case Tuple{+rs, Tuple{+x, +gr}}:
      (rs, (Nil{}, ((%eg : Re.Cells.step(N.Prog.layout(_), L.Here.l(h), rs, Nil{}, cs, ds); x), (Inl{{==}}, (%eg : Tg.Grow(N.Prog.layout(_), L.Here.l(h), cs, ds); gr)))))

def last(+h: L.Here, +g: N.Prog, +eg: {g == Nc.Prog.of(L.Here.t(h)) : N.Prog}, +u: Mm.Buffers, +cs: S.Cells, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, m: N.Means(L.Here.t(h), b), k: Cut(h, g, i, b, C.St.bs(z), cs), n: I.New(True{}, h, y, z, b, i)) -> Back(h, u, cs, y):
  match k:
    case Tuple{+ds, Tuple{w, s}}:
      (ds, (z, (b, (i, (m, ((w, moved(h, u, g, eg, cs, ds, s)), n))))))

def open(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells, st: Ta.State(i, N.Turn{g, q, s, r, e, wd}, g, l, w0, a, w, cs), h: Qh.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, w)) -> L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w):
  match st:
    case Inl{Tuple{+ds, Tuple{+x, _}}}:
      Ql.open(i, g, q, s, r, e, wd, l, w0, a, w, Inl{far.on(i, g, q, s, r, e, wd, l, w0, a, w, ds, x)}, h)
    case Inr{Tuple{+ds, Tuple{+x, _}}}:
      Ql.open(i, g, q, s, r, e, wd, l, w0, a, w, Inr{far.off(i, g, q, s, r, e, wd, l, w0, a, w, ds, x)}, h)

def helper(l: Nat, +ps: Wi.Ps(), off: Ro.Off.law(), room: Ro2.Room.law(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2),
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)), +h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u, cs)) ->
    Ta.Out(i, N.Turn{g, q, s, r, e, wd}, g, l, w0, ts, ss, ck, u, ys, d2, cs):
  match l ev ho ep h:
    case 0n +ev _ _ +h:
      Empty.absurd(Ta.Out(i, N.Turn{g, q, s, r, e, wd}, g, 0n, w0, ts, ss, ck, u, ys, d2, cs), Qn.off(ps, i, d, g, q, s, r, e, wd, w0, S.All{ts, ss, ck}, vs, bs, yv, u, ys, ds, ev, far.off(i, g, q, s, r, e, wd, 0n, w0, S.All{ts, ss, ck}, u, cs, h)))
    case 1n+(+j) +ev +ho +ep +h:
      To.off(off, room, ps, i, d, g, q, s, r, e, wd, j, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, d2, jz, zr, hw, h0, ld, ev, ho, ep, h)

def out(+l: Nat, +ps: Wi.Ps(), room: Ro2.Room.law(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2),
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)),
  h: Nx.Open.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u, cs)) -> Ta.Out(i, N.Turn{g, q, s, r, e, wd}, g, l, w0, ts, ss, ck, u, ys, d2, cs):
  match h:
    case Inl{+x}:
      Ta.on(Rj.rest(), room, ps, i, d, g, q, s, r, e, wd, l, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, d2, jz, zr, hw, h0, ld, ev, ho, ep, x)
    case Inr{+x}:
      helper(l, ps, Ro.off(), room, i, d, g, q, s, r, e, wd, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, d2, jz, zr, hw, h0, ld, ev, ho, ep, x)

def finish(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +i: N.Far, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +cs: S.Cells, +ys: Vs(), +ds: Mm.Buffers, +y: Me.St, +es: {L.Does(L.Save.code(), Gr.U(l), y) == L.Does(L.Save.code(), Gr.U(l), Me.St{ys, ds}) : Mst()}, ot: Ta.Out(i, N.Turn{g, q, s, r, e, wd}, g, l, w0, ts, ss, ck, u, ys, ds, cs),
  kn: Gc.And(L.Known(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, y), L.Stays(L.Lo.code(l), Gr.U(l), y)), m: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, ss, ck}), +ft: M.Fits(d, N.Prog.two(g), wd, u), +sz: Bo.Sizes(b0, u), +nr: We.Near(most, i),
  +wt: L.Went.now(False{}, N.Turn{g, q, s, r, e, wd}, l, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j), N.Now(l, N.Prog.two(g), b0), We.Seen(N.Prog.two(g), S.All{ts, ss, ck}, u), We.Left(most, i), u)) -> Back(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, u, cs, y):
  match ot:
    case Tuple{+us, Tuple{+w, Tuple{+sv, Tuple{+t, Tuple{+xs, Tuple{+zs, Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{+c, Tuple{+fe, Tuple{+eq, Tuple{+oa, Tuple{Tuple{+st, +re}, Tuple{+kp, Tuple{+lf, +gr}}}}}}}}}}}}}}}}:
      +t0 = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +two = N.Prog.two(g)
      +wk = {Rt.Work(S.Own{id, o, fs}, l, c, fe) : S.Task}
      +k = {cut(Qb.Nxt(l, i), t0, d, l, w0, most, a0, j, b0, g, S.All{Q.Aft(t, xs, zs), ss, ck}, w, cs, st) : Cut(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, g, Qb.Nxt(l, i), S.All{Q.Aft(t, xs, zs), ss, ck}, w, cs)}
      last(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, g, {==}, u, cs, y, Me.St{us, w}, S.All{Q.Aft(t, xs, zs), ss, ck}, Qb.Nxt(l, i), Gu.means()(t0)(t)(xs)(wk)(zs)(ss)(ck)(%eq : N.Means(t0, S.All{_, ss, ck}); m), k,
        (kn, (Equal.trans(Mst(), L.Does(L.Save.code(), Gr.U(l), y), L.Does(L.Save.code(), Gr.U(l), Me.St{ys, ds}), Some{Me.St{us, w}}, es, sv), (open(Qb.Nxt(l, i), g, q, s, r, e, wd, l, w0, S.All{Q.Aft(t, xs, zs), ss, ck}, w, cs, st, re), (Sz.fits.on(d, two, wd, u, w, kp, ft), (Nc.sizes(b0, u, w, sz, K.p2.fst(Bo.Sizes(u, w), Gc.And(Sc.Buffer.same(w, u, 3), Ra.Two.same(True{}, u, w)), kp)),
          ((Ql.near(l, most, i, nr), Qb.walked(l, i)),
            Ql.went(l, most, i, g, q, s, r, e, wd, We.Seen(two, a0, N.Now(l, two, b0)), We.Left(most, j), N.Now(l, two, b0), t, xs, zs, id, o, fs, c, fe, ss, ck, u, w, (%eq : S.All.once(S.All{_, ss, ck}); oa), gr, lf, (%eq : L.Went.now(False{}, t0, l, We.Seen(two, a0, N.Now(l, two, b0)), We.Left(most, j), N.Now(l, two, b0), We.Seen(two, S.All{_, ss, ck}, u), We.Left(most, i), u); wt)))))))))

# LEMMA. x: {vs, bs}. What the turn did is said of ys and ds; the lane saves at y as from ys and d2, where d2 has the words of ds
def turned(+ps: Wi.Ps(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +y: Me.St, +es: {L.Does(L.Save.code(), Gr.U(l), y) == L.Does(L.Save.code(), Gr.U(l), Me.St{ys, d2}) : Mst()}, +yv: Vs(), +u: Mm.Buffers, room: Ro2.Room.law(), +i: N.Far, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, wi: Nx.Open.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u, cs),
  +le: Gc.Le(1n+l, wd), +ly: {List.length(&2, U32, ys) == Qe.Long() : Nat}, +ky: Gc.And(L.Known(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, y), L.Stays(L.Lo.code(l), Gr.U(l), y)), +wr: Qd.Turned(ps, vs, bs, ys, ds), +pr: Qpr.Pr(l, ps, N.Prog.two(g), bs), +lt: Fa.Lent(vs), +bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, N.Prog.two(g), G.At.park(), 0), S.Link.is(bs, N.Prog.two(g), 17, 1)), N.Lane.link(bs, N.Prog.two(g), l, 17, 1)),
  kn: Ql.Kn(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, vs, bs), +sv: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, u}} : Maybe<&2, Me.St>}, m: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, ss, ck}), op: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, u), +ft: M.Fits(d, N.Prog.two(g), wd, u), +sz: Bo.Sizes(b0, u), +nr: We.Near(most, i),
  +wt: L.Went.now(False{}, N.Turn{g, q, s, r, e, wd}, l, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j), N.Now(l, N.Prog.two(g), b0), We.Seen(N.Prog.two(g), S.All{ts, ss, ck}, u), We.Left(most, i), u)) -> Back(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, u, cs, y):
  match kn op:
    case Tuple{+k, Tuple{+kl, Tuple{+hf, +so}}} Tuple{Tuple{+st, Tuple{+qu, +fi}}, Tuple{+ep, Tuple{+h0, +lo}}}:
      +two = N.Prog.two(g)
      +t0 = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +h = {L.Here{t0, d, l, w0, most, a0, j, b0} : L.Here}
      +a = {S.All{ts, ss, ck} : S.All}
      +hr = {Ql.low(i, g, q, s, r, e, wd, l, w0, a, u, st) : S.Yes(U32.is_lt(r, 2))}
      +hl = {Sz.lane.most(d, two, wd, l, u, le, ft) : Gc.Le(1n+l, 64n)}
      +ld = {Ql.loads(g, q, s, r, e, wd, u, lo) : Gc.And(Gc.Le(wd, 64n), Qa.Loads(g))}
      +q1 = U32.is_eq(r, 1)
      +va = {El.vars.of(d, l, two, q1, wd, vs, bs, yv, u, hl, sv, ft, (%Equal.sym(U32, Me.Bit(q1), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, wd, d, vs, bs); (k, kl))) : Gc.And(Ln2.Enough(vs), El.Vars(l, two, Bool.not(q1), wd, vs, bs))}
      +pu = {Ql.pair.vars(l, ps, two, Bool.not(q1), wd, vs, bs, yv, u, hl, Qs.room(d, two, wd, u, ft), hf, so, sv, va, pr) : Qpr.Pr(l, ps, two, u)}
      +ev = {((hl, (ft, sv)), (((k, kl), (hf, so)), (lt, ((St.room(ys, ly), wr), (bu, pu))))) : Qa.Env(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds)}
      finish(g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, i, ts, ss, ck, u, cs, ys, d2, y, es,
        out(l, ps, room, i, d, g, q, s, r, e, wd, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, d2, jz, zr, Lo.fst(Gc.Le(wd, 64n), Qa.Loads(g), ld), h0, Lo.snd(Gc.Le(wd, 64n), Qa.Loads(g), ld), ev, ((qu, fi), (ep, (h0, lo))), ep, wi),
        ky, m, ft, sz, nr, wt)

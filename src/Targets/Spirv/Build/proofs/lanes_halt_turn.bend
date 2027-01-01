# A stop from its turns
# =====================
#
# LEMMA halt: Halt.law of ./lanes_inside_step.bend for a kind, from one premise, Turn.law: the pass of the first lane in a stop is one step of the collection, and the collection goes on, or it is at its end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_rest.bend as Re
import ./lanes_went.bend as We
import ./lanes_saves_on.bend as So
import ./lanes_inside_same.bend as Sm
import ./lanes_quits_saves.bend as Qs
import ./lanes_still.bend as Q
import ./lanes_still_task.bend as Tk
import ./lanes_still_first.bend as Sf
import ./lanes_shows_views.bend as Vw
import ./lanes_bulk.bend as Bk
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_links.bend as Il
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_step.bend as St
import ./lanes_inside_ran.bend as Rn
import ./lanes_halt_settle.bend as Hs
import ./lanes_most_turns.bend as Tn
import ./lanes_lane_vars.bend as Lv
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_busy.bend as Bu
import ./lanes_stay_kind.bend as Sk
import ./lanes_inside_after.bend as Af
import ./lanes_inside_moves.bend as Mv
import ./lanes_halt_ahead.bend as Ha

def Vs() -> Data:
  List<&2, U32>

# What is asked of a kind
# -----------------------

# what Halt.law of ./lanes_inside_step.bend is told, but for the meaning
def Before(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  Gc.And(Gc.And(I.Wide(h), Gc.And(L.Bounds(h), {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed})), Gc.And(Gc.And(I.Works(h, x), I.Saves(h, x, u)), Gc.And(Gc.And(I.Old(h, a, i, C.St.bs(u)), Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u))), L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)))))

# what the pass did, as Moved of ./lanes_inside_moves.bend. js: the variables of the lane that it may have changed
def Passed(+h: L.Here, +g: N.Prog, +cs: S.Cells, +s: S.Space, +x: Me.St, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), js => Hp.Ex(Vs(), own2 => Hp.Ex(Mm.Buffers, ds => Gc.And(Rn.Steps(h, g, x, Me.St{Gt.Lane.vars(ws, own2), ds}, v, w, js), Gc.And(Rn.Leaves(L.Here.l(h), g, None{}, cs, s, x, Me.St{Gt.Lane.vars(ws, own2), ds}, v, w),
    Gc.And(So.Sized(N.Prog.two(g), w), Sm.Ls(N.Prog.two(g), So.Out(N.Prog.two(g), C.St.vs(x), v), So.Out(N.Prog.two(g), Gt.Lane.vars(ws, own2), w))))))))

# LEMMA
def passed(+h: L.Here, +g: N.Prog, +cs: S.Cells, +s: S.Space, +x: Me.St, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, m: Mv.Moved(h, g, None{}, cs, s, x, v, ws, w)) -> Passed(h, g, cs, s, x, v, ws, w):
  (Mv.Js(), m)

# the pass is one step of the collection, and the stop goes on from there. The walks from the start of the collection come to an end
def Went(+h: L.Here, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +u: Mm.Buffers, +ps: Re.Spots(), +j: Nat, +y: Me.St) -> Type:
  +g = St.Prog(I.Tn(h))
  Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, w => Gc.And(Hp.Ex(S.Cells, cs => Hp.Ex(S.Space, s => Passed(h, g, cs, s, y, Ah.V(h, y), ws, w))), Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, t => Ha.On(g, q, c, ck, x, z, u, t, 1n+j, False{}, ps, ws, w)))) & (Ah.Stops(N.Prog.two(g), x, u) & Ah.Rises(0n, Ah.V(h, y), w))>>

# PREMISE. One turn of a stop
def Turn.law(+q0: L.Deed) -> Type:
  @+h: L.Here -> @+y: Me.St -> @+us: Me.St -> @+c: Ss.Call -> @+ck: Maybe<&2, Ss.Call> -> @+x: S.Cpu -> @+z: S.Cpu -> @+u: Mm.Buffers -> @+t: Mm.Buffers -> @+j: Nat -> @+last: Bool -> @+ps: Re.Spots() ->
    {L.Here.l(h) == 0n : Nat} -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), N.Alone(c, ck)) -> Before(q0, h, y, us, N.Alone(c, ck), N.Far.on{False{}, j, last}) -> Ah.Cut(C.St.vs(y), Bk.Of.machine(C.St.vs(y)), Bk.Of.lane(C.St.vs(y))) ->
      Ha.Links(L.Here.two(h), So.Out(L.Here.two(h), C.St.vs(y), Ah.V(h, y))) -> Ha.On(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), c, ck, x, z, u, t, j, last, ps, Bk.Of.machine(C.St.vs(y)), Ah.V(h, y)) ->
        L.OneOf(N.Means(I.Tn(h), N.Alone(c, ck)) & Went(h, St.Fix(I.Tn(h)), c, ck, x, u, ps, j, y), Sk.Goes(h, y, us, N.Alone(c, ck), None{}))

# The state behind the pass
# -------------------------

# what the state before the pass gives, in short words
def Pre(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far) -> Data:
  +two = N.Prog.two(g)
  Gc.And(Gc.And(Gc.And(Gc.Le(1n, 64n), Gc.Le(1n, wd)), Gc.And(M.Fits(d, two, wd, C.St.bs(us)), Rn.Ready(0n, two, vs, bs, C.St.bs(us)))), Gc.And(Gc.And(I.Works(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}), I.Saves(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us)), Gc.And(I.Old(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), a, i, C.St.bs(us)), Ha.Links(two, So.Out(two, vs, Qs.At(0n, N.Prog.two(g), bs))))))

def size.before(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Mm.Buffers, h: Rn.Ready(0n, two, vs, bs, us)) -> So.Sized(two, Qs.At(0n, two, bs)):
  ((a, _), _) = h
  a

def halted.saved(+js: Vs(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, +cs: S.Cells, +s: S.Space, +w: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +pr: Pre(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, N.Alone(c, ck), i),
  +st: Rn.Steps(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), g, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(0n, N.Prog.two(g), bs), w, js), +lv: Rn.Leaves(0n, g, None{}, cs, s, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(0n, N.Prog.two(g), bs), w), +tn: Co.Turns(0n, We.Left(most, i), We.Left(most, I.Next(0n, i))),
  hb: N.Halts.at.far(Some{I.Next(0n, i)}, g, q, c, ck, So.Out(N.Prog.two(g), ws, w)), +pg: Ky.Pages.word(0n, Qs.At(0n, N.Prog.two(g), bs), w), z: Hp.Ex(Me.St, z => Sv.Saved(g, 0n, cs, C.St.bs(us), ws, ds, w, z))) -> St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i):
  (((_, +wl), (+ft, +rd)), ((+wk, _), (+old, +li))) = pr
  (+z, +sv) = z
  Ha.joined(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, ws, ds, c, ck, i, cs, w, z, old,
    Rn.works(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, vs, bs, us, ws, ds, cs, None{}, s, w, js, wl, ft, Ha.few(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs), size.before(N.Prog.two(g), vs, bs, C.St.bs(us), rd), li), rd, st, lv, wk),
    Rn.two.of(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, vs, bs, us, ws, ds, cs, w, js, z, ft, rd, st, sv), sv, Rn.pass.of(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(0n, N.Prog.two(g), bs), w, js, st), pg, tn, hb)

def links.of(+js: Vs(), +g: N.Prog, +h: L.Here, +x: Me.St, +y: Me.St, +v: Mm.Buffers, +w: Mm.Buffers, k: Rn.Steps(h, g, x, y, v, w, js)) -> Il.Links(N.Prog.two(g), v, w):
  (_, (_, (_, a))) = k
  a

# LEMMA
def halted(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +u: Mm.Buffers, +ps: Re.Spots(), +j: Nat, +last: Bool, +cs: S.Cells, +s: S.Space, +ws: Vs(), +w: Mm.Buffers, +z: S.Cpu, +t: Mm.Buffers, +pr: Pre(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, N.Alone(c, ck), N.Far.on{False{}, j, last}),
  mo: Passed(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), g, cs, s, Me.St{vs, bs}, Qs.At(0n, N.Prog.two(g), bs), ws, w), +on: Ha.On(g, q, c, ck, x, z, u, t, 1n+j, False{}, ps, ws, w), +tn: Co.Turns(0n, We.Left(most, N.Far.on{False{}, j, last}), We.Left(most, N.Far.on{False{}, 1n+j, False{}})), +pg: Ky.Pages.word(0n, Qs.At(0n, N.Prog.two(g), bs), w)) -> St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), N.Far.on{False{}, j, last}):
  match pr mo:
    case Tuple{Tuple{Tuple{+hl, +wl}, Tuple{+ft, +rd}}, Tuple{Tuple{+wk, +rn}, Tuple{+old, +li}}} Tuple{+js, Tuple{+own2, Tuple{+ds, Tuple{+st, Tuple{+lv, Tuple{+sw, +ls}}}}}}:
      +two = N.Prog.two(g)
      +zs = {Gt.Lane.vars(ws, own2) : Vs()}
      +v = {Qs.At(0n, N.Prog.two(g), bs) : Mm.Buffers}
      halted.saved(js, g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, N.Far.on{False{}, j, last}, cs, s, w, zs, ds, (((hl, wl), (ft, rd)), ((wk, rn), (old, li))), st, lv, tn,
        (x, (z, (u, (t, (1n+j, (False{}, (ps, ({==}, Ha.body(g, q, c, ck, x, z, u, t, 1n+j, False{}, ps, ws, own2, w, sw, on, Ha.links(two, vs, v, zs, w, size.before(two, vs, bs, C.St.bs(us), rd), sw, ls, links.of(js, g, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, Me.St{zs, ds}, v, w, st), li)))))))))), pg,
        Rn.saved(g, q, sp, r, e, wd, d, 0n, w0, most, b, j0, b0, vs, bs, us, zs, ds, cs, None{}, s, w, js, hl, ft, rn, rd, st, lv))

# The walk has as many turns as a call may have, or fewer
def most.of(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +ps: Re.Spots(), +ws: Vs(), +w: Mm.Buffers, +most: Nat, h: Ha.On(g, q, c, ck, x, z, u, t, 1n+j, False{}, ps, ws, w), b: Af.Bound(most), f: Ah.Stops(N.Prog.two(g), x, u)) -> Gc.Le(1n+j, most):
  (_, (+co, _)) = h
  +two = N.Prog.two(g)
  Af.steps(1n+j, most, two, x, u, z, t, (False{}, Tn.collects(1n+j, two, x, u, z, t, False{}, co)), b, f)

def page(+v: Mm.Buffers, +w: Mm.Buffers, h: Ah.Rises(0n, v, w)) -> Ky.Pages.word(0n, v, w):
  (a, _) = h
  a

def out(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +u: Mm.Buffers, +ps: Re.Spots(), +j: Nat, +last: Bool, +bd: Af.Bound(most), +pr: Pre(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, N.Alone(c, ck), N.Far.on{False{}, j, last}),
  o: L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & Went(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), q, c, ck, x, u, ps, j, Me.St{vs, bs}), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), None{}))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), N.Far.on{False{}, j, last}), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), None{})):
  match o:
    case Inl{Tuple{me, Tuple{+ws, Tuple{+w, Tuple{Tuple{Tuple{+cs, Tuple{+s, +mo}}, Tuple{+z, Tuple{+t, +on}}}, Tuple{f, up}}}}}}:
      Inl{(me, halted(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, x, u, ps, j, last, cs, s, ws, w, z, t, pr, mo, on, We.on.falls(False{}, most, j, False{}, last, most.of(g, q, c, ck, x, z, u, t, j, ps, ws, w, most, on, bd, f)), page(Qs.At(0n, N.Prog.two(g), bs), w, up)))}
    case Inr{z}:
      Inr{z}

# The state before the pass
# -------------------------

def good(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, me: N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck))) -> N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & Ss.T(Ss.Call.is_good(c)):
  ((((co, ((+gd, th), en)), un), more), re) = me
  (((((co, ((gd, th), en)), un), more), re), gd)

# what the lane knows, and the walk
def Found(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far) -> Data:
  Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, t => Hp.Ex(Nat, j => Hp.Ex(Bool, last => Hp.Ex(Re.Spots(), ps => Gc.And({i == N.Far.on{False{}, j, last} : N.Far}, Gc.And(Ha.On(g, q, c, ck, x, z, u, t, j, last, ps, Bk.Of.machine(vs), Qs.At(0n, N.Prog.two(g), bs)), Ha.Links(N.Prog.two(g), So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs))))))))))))

def found.settled(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, +x: S.Cpu, +z: S.Cpu, +j: Nat, +last: Bool, +ps: Re.Spots(), +ei: {i == N.Far.on{False{}, j, last} : N.Far}, +sz: So.Sized(N.Prog.two(g), Qs.At(0n, N.Prog.two(g), bs)), +rm: Lt.Room(vs), +n: {List.length(&2, U32, vs) == 88n : Nat}, h: Hs.Settled(g, q, c, ck, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), x, z, j, last, ps)) -> Found(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, i):
  (+u, (+t, (bo, vw))) = h
  (x, (z, (u, (t, (j, (last, (ps, (ei, Ha.on.of(g, q, c, ck, x, z, u, t, j, last, ps, vs, Qs.At(0n, N.Prog.two(g), bs), sz, rm, n, bo, vw)))))))))

def found.at(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, +gd: Ss.T(Ss.Call.is_good(c)), +sz: So.Sized(N.Prog.two(g), Qs.At(0n, N.Prog.two(g), bs)), +rm: Lt.Room(vs), +n: {List.length(&2, U32, vs) == 88n : Nat}, h: N.Halts.at.far(Some{i}, g, q, c, ck, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)))) -> Found(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, i):
  (+x, (+z, (+u, (+t, (+j, (+last, (+ps, (+ei, bo)))))))) = h
  found.settled(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, i, x, z, j, last, ps, ei, sz, rm, n, Hs.settled(g, q, c, gd, ck, So.Out(N.Prog.two(g), vs, Qs.At(0n, N.Prog.two(g), bs)), x, z, u, t, j, last, ps, bo))

def found(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, +gd: Ss.T(Ss.Call.is_good(c)), +rd: Rn.Ready(0n, N.Prog.two(g), vs, bs, C.St.bs(us)), +n: {List.length(&2, U32, vs) == 88n : Nat}, +v: Mm.Buffers, +va: S.View.of(C.St.bs(us), 0n, N.Prog.two(g), v), h: N.Halts.at.far(Some{i}, g, q, c, ck, v)) -> Found(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, i):
  ((+sz, +vu), ((+rm, _), _)) = rd
  +two = N.Prog.two(g)
  +o = {So.Out(two, vs, Qs.At(0n, N.Prog.two(g), bs)) : Mm.Buffers}
  +m = {Vw.sim(C.St.bs(us), 0n, two, v, o, va, vu) : Q.Sim(False{}, False{}, two, v, o)}
  found.at(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, i, gd, sz, rm, n, Sf.halts(Some{i}, g, q, c, ck, False{}, False{}, v, o, m, (Inl{Bf.reads(C.St.bs(us), 0n, two, v, o, va, vu)}, Tk.own.same(0n, two, v, o, Q.same(False{}, False{}, two, v, o, 0n, Q.first.lt(two, 0n, {==}), {==}, m))), h))

# The law
# -------

def known(+h: L.Here, +x: Me.St, w: I.Works(h, x)) -> {List.length(&2, U32, C.St.vs(x)) == 88n : Nat}:
  (_, (_, ((k, _), _))) = w
  Lv.Known.len(h, x, k)

def run(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, rule: Turn.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)), +bf: Before(q0, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i), +rd: Rn.Ready(0n, N.Prog.two(g), vs, bs, C.St.bs(us)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)),
  h: Found(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, i)) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), None{})):
  match bf h:
    case Tuple{Tuple{+wl, Tuple{+bd, +dq}}, Tuple{Tuple{+wk, +rn}, Tuple{Tuple{+old, +tl}, +op}}} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+t, Tuple{+j, Tuple{+last, Tuple{+ps, Tuple{+ei, Tuple{+on, +li}}}}}}}}}:
      +cu = {Bf.cut(vs, known(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, wk)) : Ah.Cut(vs, Bk.Of.machine(vs), Bk.Of.lane(vs))}
      +b2 = {(%ei : Before(q0, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), _); ((wl, (bd, dq)), ((wk, rn), ((old, tl), op)))) : Before(q0, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), N.Far.on{False{}, j, last})}
      +o2 = {(%ei : I.Old(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), N.Alone(c, ck), _, C.St.bs(us)); old) : I.Old(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), N.Alone(c, ck), N.Far.on{False{}, j, last}, C.St.bs(us))}
      %Equal.sym(N.Far, i, N.Far.on{False{}, j, last}, ei) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), _), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), None{}))
      out(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, x, u, ps, j, last, bd, ((({==}, wl), (ft, rd)), ((wk, rn), (o2, li))), rule(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, c, ck, x, z, u, t, j, last, ps, {==}, right, me, b2, cu, li, on))

def run.good(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, rule: Turn.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), +bf: Before(q0, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i), +rd: Rn.Ready(0n, N.Prog.two(g), vs, bs, C.St.bs(us)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +n: {List.length(&2, U32, vs) == 88n : Nat},
  +v: Mm.Buffers, +va: S.View.of(C.St.bs(us), 0n, N.Prog.two(g), v), +h: N.Halts.at.far(Some{i}, g, q, c, ck, v), me: N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & Ss.T(Ss.Call.is_good(c))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), None{})):
  (me, +gd) = me
  run(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, c, ck, i, rule, right, me, bf, rd, ft, found(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, vs, bs, us, c, ck, i, gd, rd, n, v, va, h))

def at(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +i: N.Far, rule: Turn.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)), +bf: Before(q0, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i), +v: Mm.Buffers, +va: S.View.of(C.St.bs(us), 0n, N.Prog.two(g), v), +h: N.Halts.at.far(Some{i}, g, q, c, ck, v)) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, N.Alone(c, ck)) & St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), i), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, N.Alone(c, ck), None{})):
  match bf:
    case Tuple{Tuple{+wl, Tuple{+bd, +dq}}, Tuple{Tuple{+wk, +rn}, Tuple{Tuple{+old, +tl}, +op}}}:
      +x = {Me.St{vs, bs} : Me.St}
      +bo = {St.bounds(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), N.Alone(c, ck), i, C.St.bs(us), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      +ft = {St.fits(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), N.Alone(c, ck), i, C.St.bs(us), old) : M.Fits(d, N.Prog.two(g), wd, C.St.bs(us))}
      +la = {Iv.lane(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, us, {==}, hr, ft, rn, wk) : Iv.Lane(0n, N.Prog.two(g), vs, bs, Qs.At(0n, N.Prog.two(g), bs), C.St.bs(us))}
      run.good(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, c, ck, i, rule, right, ((wl, (bd, dq)), ((wk, rn), ((old, tl), op))), Rn.ready(0n, N.Prog.two(g), vs, bs, C.St.bs(us), la), ft, known(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), x, wk), v, va, h, good(g, q, sp, r, e, wd, c, ck, me))

def alone(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, rule: Turn.law(q0), right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bf: Before(q0, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i), h: L.Open.stop.far(Some{i}, N.Turn{g, q, sp, r, e, wd}, 0n, w0, a, C.St.bs(us))) -> L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, None{})):
  ((+c, (+ck, (+ea, (+v, (+va, +ha))))), _) = h
  %Equal.sym(S.All, a, N.Alone(c, ck), ea) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, _) & St.Halted(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, _, i), Sk.Goes(Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, _, None{}))
  at(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, c, ck, i, rule, right, (%ea : N.Means(N.Turn{g, q, sp, r, e, wd}, _); me), (%ea : Before(q0, Ha.H(g, q, sp, r, e, wd, d, w0, most, b, j0, b0), Me.St{vs, bs}, us, _, i); bf), v, va, ha)

def zero(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +q0: L.Deed, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +a: S.All, +i: N.Far, rule: Turn.law(q0), +el: {l == 0n : Nat}, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +bf: Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i), +op: L.Open.stop.far(Some{i}, N.Turn{g, q, sp, r, e, wd}, l, w0, a, C.St.bs(us))) ->
  L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Halted(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, None{})):
  %Equal.sym(Nat, l, 0n, el) : L.OneOf(N.Means(N.Turn{g, q, sp, r, e, wd}, a) & St.Halted(St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i), Sk.Goes(St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, None{}))
  alone(g, q, sp, r, e, wd, d, w0, most, b, j0, b0, q0, vs, bs, us, a, i, rule, right, me, (%el : Before(q0, St.H(N.Turn{g, q, sp, r, e, wd}, d, _, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i); bf), (%el : L.Open.stop.far(Some{i}, N.Turn{g, q, sp, r, e, wd}, _, w0, a, C.St.bs(us)); op))

def open(h: L.Here, x: Me.St, +us: Me.St, +a: S.All, +i: N.Far, +q0: L.Deed, rule: Turn.law(q0), +el: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bf: Before(q0, h, x, us, a, i), +op: L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(us))) -> L.OneOf(N.Means(I.Tn(h), a) & St.Halted(h, x, us, a, i), Sk.Goes(h, x, us, a, None{})):
  match h x el right me bf op:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} +el right me +bf +op:
      zero(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, q0, vs, bs, us, a, i, rule, el, right, me, bf, op)

# LEMMA. Halt.law of ./lanes_inside_step.bend from Turn.law, for each kind
def halt(+q0: L.Deed, rule: Turn.law(q0)) -> St.Halt.law(q0):
  +h => +x => +u => +a => +i => +el => right => me => +wi => +bd => +dq => +wk => +sv => +old => +tl => +op => open(h, x, u, a, i, q0, rule, el, right, me, ((wi, (bd, dq)), ((wk, sv), ((old, tl), op))), op)

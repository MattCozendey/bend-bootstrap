# The states that do not stand when a lane fails
# ==============================================
#
# What the lane that fails had lent is given back, so it worked. LEMMA stop: no lane works when the machine halts. LEMMA off: the first lane has neither halted nor put its program aside.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/lens.bend as Ln2
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spared.bend as Sp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_bridge.bend as Br
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_end_facts.bend as Ef
import ./lanes_end_from.bend as En
import ./lanes_end_rests.bend as Er
import ../../Machine/proofs/writes.bend as W
import ./lanes_end_law.bend as El
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails_law.bend as Fa
import ./lanes_first_back.bend as Fb
import ./lanes_marks_shown.bend as Mr
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Wo
import ./lanes_room_task.bend as Rt
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_words.bend as Qw
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zero.bend as Q0
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_busy.bend as Qy
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_lost.bend as Lo

def Vs() -> Data:
  List<&2, U32>

def Busy(+l: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1))

# The first lane has no parked program behind the save either
# -----------------------------------------------------------

def back(+two: Nat, +bs: Mm.Buffers, +yb: Mm.Buffers, +i: U32, +x: U32, +hl: Gc.Le(1n, 64n), +ro: Re.Room(two), +sm: Sw.Small(two), +hi: Gc.Le(1n+U32.to_nat(i), 128n), +t: Qw.Yes(Re.Told.has(Qw.Stay(), i)), +f: Sa.From(Qw.Few(Jk.Start(0n, two), two, Nil{}), bs, yb), h: N.Lane.link(yb, two, 0n, i, x)) -> N.Lane.link(bs, two, 0n, i, x):
  Wo.lane.view(0n, two, i, x, yb, bs, sm, hi, Qw.same(0n, two, Nil{}, yb, bs, i, hl, ro, t, Qw.keeps(0n, two, Nil{}, bs, yb, bs, hl, ro, f, Pl.from.none(Wi.Words(Ko.Start(0n, two), Ko.Rel(two), Nil{}), bs))), h)

def root(+two: Nat, +bs: Mm.Buffers, +sm: Sw.Small(two), h: N.Lane.link(bs, two, 0n, 119, 0)) -> S.Link.is(bs, two, G.At.park(), 0):
  match h:
    case Tuple{+v, Tuple{+vw, a}}:
      Fb.from.slot(bs, two, 119n, 119, 0, {==}, Mr.link.of(bs, 0n, two, v, 119n, 119, 0, sm, vw, {==}, a))

def parked(+two: Nat, +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n, 64n), +ro: Re.Room(two), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(0n), Me.St{vs, bs}), +rn: Qy.Run(0n, vs, bs, yv, yb), +le: Fa.Lent(vs), va: Gc.And(Ln2.Enough(vs), El.Vars(0n, two, b, wd, vs, bs)), +pk: N.Lane.link(yb, two, 0n, 119, 0)) -> Empty:
  match va:
    case Tuple{_, Tuple{+rm, Tuple{+g0, Tuple{Tuple{+hm, +fr}, Tuple{+wo, _}}}}}:
      +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
      Qy.none(two, vs, bs, hm, root(two, bs, sm, back(two, bs, yb, 119, 0, hl, ro, sm, {==}, {==}, Qy.few(0n, two, b, wd, vs, bs, yv, yb, hl, ro, g0, rm, hf, so, (hm, fr), rn), pk)),
        K.p2.snd(Er.Mode(two, vs, bs), En.Aside(two, vs, bs), En.two.words(two, b, wd, vs, bs, rm, g0, (hm, fr), wo)), le)

def bit(+d: M.Disp, +two: Nat, +q: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n, 64n), +ft: M.Fits(d, two, wd, yb), +rn: Qy.Run(0n, vs, bs, yv, yb), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(0n), Me.St{vs, bs}), +le: Fa.Lent(vs), +kn: Ol.Kept(0n, two, Me.Bit(q), wd, d, vs, bs), +pk: N.Lane.link(yb, two, 0n, 119, 0)) -> Empty:
  parked(two, Bool.not(q), wd, vs, bs, yv, yb, hl, Qs.room(d, two, wd, yb, ft), hf, so, rn, le, El.vars.of(d, 0n, two, q, wd, vs, bs, yv, yb, hl, rn, ft, kn), pk)

# a first lane that fails has a parked program
def lent(+ps: Wi.Ps(), +d: M.Disp, +two: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, ev: Qa.Env(ps, d, two, 0n, r, wd, vs, bs, yv, u, ys, ds), +pk: N.Lane.link(u, two, 0n, 119, 0)) -> Empty:
  match ev:
    case Tuple{Tuple{+hl, Tuple{+ft, +rn}}, Tuple{Tuple{+kn, Tuple{+hf, +so}}, Tuple{+le, _}}}:
      bit(d, two, U32.is_eq(r, 1), wd, vs, bs, yv, u, hl, ft, rn, hf, so, le, (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : Ol.Kept(0n, two, _, wd, d, vs, bs); kn), pk)

# What the two states say of the first lane
# -----------------------------------------

def body(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +last: Bool, +ps: List<&2, Gc.Spot>, h: N.Halts.body(g, q, c, ck, v, x, z, u, w, j, last, ps)) -> S.Link.is(v, N.Prog.two(g), G.At.park(), 0):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{p, _}}}, _}}}:
      p

def halts(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at.far(Some{i}, g, q, c, ck, v)) -> S.Link.is(v, N.Prog.two(g), G.At.park(), 0):
  match h:
    case Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+last, Tuple{+ps, Tuple{_, b}}}}}}}}:
      body(Some{i}, g, q, c, ck, v, x, z, u, w, j, last, ps, b)

def halts.first(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +cs: S.Cells, +v: Mm.Buffers, h: N.Halts.first.far(Some{i}, g, q, c, ck, b, cs, v)) -> S.Link.is(v, N.Prog.two(g), G.At.park(), 0):
  match h:
    case Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+last, Tuple{+ps, Tuple{_, Tuple{_, b}}}}}}}}:
      body(Some{i}, g, q, c, ck, v, x, z, u, w, 0n, last, ps, b)

def one.is(m: Maybe<&2, U32>) -> Bool:
  match m:
    case Some{x}:
      U32.is_eq(x, 1)
    case None{}:
      False{}

def idle(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(u, 0n, two, v), +a: S.Link.is(v, two, 17, 0), +wk: Rt.Works.word(0n, two, u)) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, U32>, Bool, one.is, Some{0}, Some{1}, Equal.trans(Maybe<&2, U32>, Some{0}, Bt.Slot(u, two, 0n, 17n), Some{1}, Equal.sym(Maybe<&2, U32>, Bt.Slot(u, two, 0n, 17n), Some{0}, Mr.link.of(u, 0n, two, v, 17n, 17, 0, sm, vw, {==}, a)), wk)))

def aside(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +b: Nat, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Rt.Works.word(0n, N.Prog.two(g), u), h: N.Root.aside.far(Some{i}, g, q, e, c, b, u)) -> Empty:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+a, _}, _}}}}}}, _}}}}:
      idle(N.Prog.two(g), u, v, sm, vw, a, wk)

def stood(+ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +e: U32, +wd: Nat, +a: S.All, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +ev: Qa.Env(ps, d, N.Prog.two(g), 0n, r, wd, vs, bs, yv, u, ys, ds), h: L.Root.stood.far(Some{i}, g, q, e, a, cs, u)) -> Empty:
  match h:
    case Tuple{+b, Tuple{_, Inl{Tuple{+c, Tuple{_, Tuple{Tuple{+v, Tuple{+vw, +x}}, _}}}}}}:
      lent(ps, d, N.Prog.two(g), r, hr, wd, vs, bs, yv, u, ys, ds, ev, (v, (vw, halts.first(i, g, q, c, N.All.check(a), b, cs, v, x))))
    case Tuple{+b, Tuple{_, Inr{Tuple{+c, Tuple{_, Tuple{_, Tuple{+x, _}}}}}}}:
      aside(i, g, q, U32.inc(e), c, b, u, Qa.small.of(0n, N.Prog.two(g), u, Qa.sizes(ps, d, N.Prog.two(g), 0n, r, wd, vs, bs, yv, u, ys, ds, ev)), Qa.works(ps, d, N.Prog.two(g), 0n, r, hr, wd, vs, bs, yv, u, ys, ds, ev), x)

# LEMMA
def off(+ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +ev: Qa.Env(ps, d, N.Prog.two(g), 0n, r, wd, vs, bs, yv, u, ys, ds), h: L.Open.off.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, u)) -> Empty:
  match h:
    case Tuple{+cs, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+x, Tuple{_, Tuple{Tuple{+hr, _}, _}}}}}}}}}:
      stood(ps, i, d, g, q, r, hr, e, wd, a, cs, vs, bs, yv, u, ys, ds, ev, x)

def stop.at(l: Nat, +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +e: U32, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)),
  +x: N.Lane.link(u, N.Prog.two(g), 0n, 119, 0), +la: N.Lanes.now(63n, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, u, 0, 0, 0)) -> Empty:
  match l ev ep la:
    case 0n +ev _ _:
      lent(ps, d, N.Prog.two(g), r, hr, wd, vs, bs, yv, u, ys, ds, ev, x)
    case 1n+(+j) +ev +ep +la:
      +two = N.Prog.two(g)
      +sz = {Qa.sizes(ps, d, two, 1n+j, r, wd, vs, bs, yv, u, ys, ds, ev) : Qa.Sized(1n+j, two, u)}
      Rt.stop(Empty, g, q, s, r, e, wd, j, u, Lo.fst(Gc.Le(2n+j, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))), sz), Qa.small.of(1n+j, two, u, sz), Qa.works(ps, d, two, 1n+j, r, hr, wd, vs, bs, yv, u, ys, ds, ev), ep, la)

# LEMMA
def stop(+ps: Wi.Ps(), +l: Nat, +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)), h: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, u)) -> Empty:
  match h:
    case Tuple{Tuple{+c, Tuple{+ck, Tuple{_, Tuple{+v, Tuple{+vw, +x}}}}}, Tuple{+la, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+hr, _}}}}}}}}:
      stop.at(l, ps, i, d, g, q, s, r, hr, e, wd, vs, bs, yv, u, ys, ds, ev, ep, (v, (vw, halts(i, g, q, c, ck, v, x))), la)

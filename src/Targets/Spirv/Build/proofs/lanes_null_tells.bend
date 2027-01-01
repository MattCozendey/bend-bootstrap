# A working lane ends without a turn
# ==================================
#
# A lane that saved its words may end where it is, in a run that nobody makes: LEMMA null gives the state after it. It is that of lanes_end_law.bend, without the condition that no answer waits. For the first lane it is the patched one of ./lanes_null_end.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/assign.bend as A
import ./lanes_owner.bend as Ob
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_end_vars.bend as Va
import ./lanes_end_lanes.bend as La
import ./lanes_end_shown.bend as Shn
import ./lanes_end_first.bend as Fw
import ./lanes_end_near.bend as Ne
import ./lanes_end_count.bend as Co
import ./lanes_end_code.bend as Cc
import ./lanes_end_banks.bend as Ba
import ./lanes_end_one.bend as On
import ./lanes_end_says.bend as Sa
import ./lanes_still_state.bend as As
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_end_ran.bend as Ra
import ./lanes_end_host.bend as Ho
import ./lanes_end_ids.bend as Id
import ./lanes_end_stay.bend as Stay
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_end_rests.bend as Re
import ./lanes_end_pages.bend as Pg
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/banks.bend as Bk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_end_from.bend as Fm
import ./lanes_end_few.bend as Few
import ./lanes_end_helper.bend as He
import ./lanes_end_root.bend as Root
import ./lanes_still_end.bend as E
import ./lanes_end_other.bend as Ot
import ./lanes_boots.bend as Boots
import ./lanes_end_join.bend as J
import ./lanes_end_joins.bend as J1
import ./lanes_went_still.bend as Ws
import ./lanes_open.bend as Lo
import ./lanes_rests_went.bend as Rw
import ./lanes_still_task.bend as Ta
import ./lanes_went.bend as We
import ./lanes_end_law.bend as El
import ./lanes_patch.bend as Pt
import ./lanes_null_counts.bend as Nc
import ./lanes_null_end.bend as Nz
import ./lanes_far_plain.bend as Pl
import ./lanes_stood.bend as Sd
import ./lanes_null_cells.bend as Cn
import ./lanes_stay_ways.bend as Wy

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# What the first lane tells
# -------------------------

def on.join(+g: N.Prog, +r: Bool, +e: U32, +w: Nat, +ts: List<&2, S.Task>, +ks: S.Cells, +yb: Mm.Buffers, +z: Mm.Buffers, +m: U32, +p: U32, +k: U32, +cl: U32, +sm: Nz.Fit(N.Prog.two(g)), +f: N.Firsts(z, N.Prog.two(g), Me.Bit(r), e, w, m, p, k, cl), +b: Root.Tells.board(g, r, e, ts, Nz.Z(N.Prog.two(g), yb, z), m)) -> E.Tells.on(g, r, e, w, 0n, ts, ks, Nz.Z(N.Prog.two(g), yb, z), m, p, k, cl):
  J1.on.join(g, r, e, w, ts, ks, Nz.Z(N.Prog.two(g), yb, z), m, p, k, cl, Nz.firsts(r, N.Prog.two(g), yb, z, e, w, m, p, k, cl, sm, f), b)

def on(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +sm: Nz.Fit(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, Nz.Z(N.Prog.two(g), yb, z)), +ho: J1.Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z), +an: As.Ended(0n, r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z)), +ks: S.Cells, +m: U32, +p: U32, +k: U32, +cl: U32,
  h: Lane.Body(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, a, ks, yb, m, p, k, cl)) -> E.Tells.on(g, r, e, Bn.Pow(c), 0n, N.All.tasks(a), ks, Nz.Z(N.Prog.two(g), yb, z), m, p, k, cl):
  match h:
    case (+x1, (+x2, (+x3, (+x4, (((+ep, +x5), +x6), (+em, (+pi, +x7))))))):
      on.join(g, r, e, Bn.Pow(c), N.All.tasks(a), ks, yb, z, m, p, k, cl, sm, J1.firsts.on(N.Prog.two(g), r, c, yb, cs, w, v, z, e, m, p, k, cl, ep, em, ks, pi, ho),
        Root.on.epoch(g, q0, s, r, e, Bn.Pow(c), q, en, jo, rd, a, yb, cs, Nz.Z(N.Prog.two(g), yb, z), ks, m, p, k, cl, kn, vw, an, (x1, (x2, (x3, (x4, (((ep, x5), x6), (em, (pi, x7)))))))))

def off(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +sm: Nz.Fit(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, Nz.Z(N.Prog.two(g), yb, z)), +ho: J1.Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z),
  h: Lane.Open.off(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb)) -> E.Tells.off(g, r, e, Bn.Pow(c), 0n, Nz.Z(N.Prog.two(g), yb, z)):
  match h:
    case (+ks, (+p, (+k, (+cl, (+x1, (+x2, (+ne, ((+ep, +x3), +x4)))))))):
      (Unit{}, Inr{(Root.off.epoch(g, q0, s, r, e, Bn.Pow(c), w0, q, en, jo, rd, a, yb, cs, Nz.Z(N.Prog.two(g), yb, z), kn, vw, (ks, (p, (k, (cl, (x1, (x2, (ne, ((ep, x3), x4))))))))),
        Nz.firsts(r, N.Prog.two(g), yb, z, U32.inc(e), Bn.Pow(c), 0, 0, 0, 0, sm, J1.off.join(N.Prog.two(g), r, c, yb, cs, w, v, z, U32.inc(e), ep, ho, J1.new.mode(g, q0, e, a, yb, Sd.lane(None{}, g, q0, e, a, ks, yb, ne)))))})

def stops(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +sm: Nz.Fit(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, Nz.Z(N.Prog.two(g), yb, z)), +ho: J1.Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z),
  h: Lane.Open.stop(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb)) -> E.Tells.stop(g, r, e, Bn.Pow(c), 0n, Nz.Z(N.Prog.two(g), yb, z)):
  match h:
    case (+x1, (+x2, (+x3, ((+ep, +x4), ((+em, +x5), +x6))))):
      (Root.in.stop(g, q0, s, r, e, Bn.Pow(c), w0, q, en, jo, rd, a, yb, cs, Nz.Z(N.Prog.two(g), yb, z), kn, vw, (x1, (x2, (x3, ((ep, x4), ((em, x5), x6)))))),
        Inr{Nz.firsts(r, N.Prog.two(g), yb, z, e, Bn.Pow(c), G.Mode.stop(), 0, 0, 0, sm, J1.firsts.none(N.Prog.two(g), r, c, yb, cs, w, v, z, e, G.Mode.stop(), G.Mode.stop(), {==}, {==}, ep, em, ho))})

def asks(+g: N.Prog, +s: Fl.Step, +r: Bool, +c: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, +an: As.Ended(0n, r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z)), +hz: S.Control.is(yb, 0, 0), +hi: Pt.Hits(Nz.Js(N.Prog.two(g)), yb, Nz.Z(N.Prog.two(g), yb, z)), +o: Lane.Question.open(yb, N.Prog.two(g)), +ft: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, yb), h: J1.Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z)) -> Gc.And(N.Question.now(Nz.Z(N.Prog.two(g), yb, z), N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, Nz.Z(N.Prog.two(g), yb, z))):
  match h:
    case (_, (+k1, (+k2, _))):
      +sm = {As.first(0n, r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z), an) : Q.Sim(True{}, r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z))}
      (Nz.question.of(N.Prog.two(g), yb, z, hz, Nz.short(N.Prog.two(g), yb, z, hi), o, q => b => J1.word(r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z), sm, q, b), J1.size.one(r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z), sm), k1, k2, hi), Nz.fit(N.Stuck(g, s), N.Prog.two(g), a, yb, z, k2, hi, ft))

def tells(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +sm: Nz.Fit(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +bk: N.Banks.now(Nz.Z(N.Prog.two(g), yb, z), N.Prog.two(g), Me.Bit(r), 1n, Bn.Pow(c)), +hz: S.Control.is(yb, 0, 0), +hi: Pt.Hits(Nz.Js(N.Prog.two(g)), yb, Nz.Z(N.Prog.two(g), yb, z)), +o: Lane.Question.open(yb, N.Prog.two(g)), +ft: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, yb),
  +an: As.Ended(0n, r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z)), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, Nz.Z(N.Prog.two(g), yb, z)), +ho: J1.Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z)) -> E.Tells(ix, g, q0, s, r, e, Bn.Pow(c), 0n, w0, a, yb, Nz.Z(N.Prog.two(g), yb, z)):
  (+ks => +m => +p => +k => +cl => h => _ => on(g, q0, s, r, e, c, a, yb, z, q, en, jo, rd, cs, w, v, sm, vw, kn, ho, an, ks, m, p, k, cl, J.plain.body(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, a, ks, yb, m, p, k, cl, h)),
    (h => off(g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, w, v, sm, vw, kn, ho, J.plain.off(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb, h)),
      (+d => h => _ => _ => J1.backed(g, q0, r, U32.inc(e), d, q, en, jo, rd, yb, cs, Nz.Z(N.Prog.two(g), yb, z), Nz.small(N.Prog.two(g), sm), kn, vw, an, Pl.back(ix, g, q0, U32.inc(e), d, yb, h)),
        (h => stops(g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, w, v, sm, vw, kn, ho, J.plain.stop(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb, h)), (bk, Inr{asks(g, s, r, c, a, yb, cs, w, v, z, an, hz, hi, o, ft, ho)})))))

# The state after it
# ------------------

def Done(+cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +r: Bool, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.And(As.Ended(l, r, N.Turn.two(t), yb, z), Gc.And(X.Took(yb, z, N.Turn.two(t), l, M.Turn.w(t)), Pt.Hits(Nc.Counts(N.Turn.two(t)), yb, z))), Gc.And(El.Short(l, N.Turn.two(t), yb, z), Wy.Mid(cl, ix, t, 1n+l, w0, a, z)))

def threes(+two: Nat, +yb: Mm.Buffers, +y: Mm.Buffers, h: Pt.Hits(Nz.Js(two), yb, y)) -> As.Threes(0n, two, yb, y):
  match h:
    case (+h0, (+h3, (+h4, (+h5, _)))):
      ((h5, (h4, h3)), h0)

def short.of(+two: Nat, +yb: Mm.Buffers, +y: Mm.Buffers, +e: {S.Link(y, two, G.At.short()) == S.Link(yb, two, G.At.short()) : Mu()}, h: Et.There(0n, two, yb, Nat.add(Sl.Slice.links(two), 89n))) -> El.Short(0n, two, yb, y):
  match h:
    case (+x, a):
      +l = {Fm.link.to(two, yb, 89n, x, a) : S.Link.is(yb, two, G.At.short(), x)}
      (x, (x, ((l, Equal.trans(Mu(), S.Link(y, two, G.At.short()), S.Link(yb, two, G.At.short()), Some{x}, e, l)), Inl{{==}})))

def longs(+r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +g0: Et.Longs(two, yb), h: As.Ended(0n, r, two, yb, z)) -> Et.Longs(two, z):
  match h:
    case (_, (e, _)):
      Et.longs.move(two, yb, z, e, g0)

def first.at(+cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +wo: Fw.Words, +v: Fw.Vals, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +sm: Nz.Fit(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +hz: S.Control.is(yb, 0, 0), +op: Lane.Open.far(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb), +wi: Cn.With(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb), +hi: Pt.Hits(Nz.Js(N.Prog.two(g)), yb, Nz.Z(N.Prog.two(g), yb, z)),
  +an: As.Ended(0n, r, N.Prog.two(g), yb, Nz.Z(N.Prog.two(g), yb, z)), +tk: X.Took(yb, Nz.Z(N.Prog.two(g), yb, z), N.Prog.two(g), 0n, Bn.Pow(c)), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, Nz.Z(N.Prog.two(g), yb, z)), +ho: J1.Hosts(N.Prog.two(g), r, c, yb, cs, wo, v, z)) -> Done(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, r, yb, Nz.Z(N.Prog.two(g), yb, z)):
  +w = {Bn.Pow(c) : Nat}
  +two = {N.Prog.two(g) : Nat}
  +y = {Nz.Z(two, yb, z) : Mm.Buffers}
  +o = {El.question(ix, E.Turn(g, q0, s, r, e, w), w0, a, yb, op) : Lane.Question.open(yb, two)}
  +bk = {Ba.banks(0n, r, Me.Bit(r), two, w, yb, y, hl, (c, (hc, {==})), an, J.banks.open(ix, g, q0, s, Me.Bit(r), e, w, 0n, w0, a, yb, op), tk) : N.Banks.now(y, two, Me.Bit(r), 1n, w)}
  ((an, (tk, Nz.counts(two, yb, y, hi))), (short.of(two, yb, y, Nz.short(two, yb, z, hi), Et.there(0n, two, yb, Nat.add(Sl.Slice.links(two), 89n), {==}, Sl.link.word(two, 89n, {==}), g0)),
    Cn.within(cl, ix, g, q0, s, r, e, w, 0n, w0, a, yb, y, an, (Inl{threes(two, yb, y, hi)}, El.asked.own(two, yb, y, o)), hl, El.pow.low(c, hc), tells(ix, g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, wo, v, sm, vw, bk, hz, hi, o, El.fits.host(ix, E.Turn(g, q0, s, r, e, w), w0, a, yb, op), an, kn, ho), op, wi)))

def first.of(+cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +vw: Root.View(N.Prog.two(g), yb), +hz: S.Control.is(yb, 0, 0), +op: Lane.Open.far(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb), +wi: Cn.With(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => J1.Led(N.Prog.two(g), r, c, vs, bs, yb, z))) -> Hp.Ex(Mm.Buffers, y => Done(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, r, yb, y)):
  match h:
    case (+z, ((_, (+an, (+tk, _))), (+q, (+en, (+jo, (+rd, (+cs, (+wo, (+v, (+kn, +ho)))))))))):
      +two = {N.Prog.two(g) : Nat}
      +sm = {Nz.fitting(two, yb, g0) : Nz.Fit(two)}
      +hi = {Nz.hits(two, yb, z, g0, longs(r, two, yb, z, g0, an)) : Pt.Hits(Nz.Js(two), yb, Nz.Z(two, yb, z))}
      (Nz.Z(two, yb, z), first.at(cl, ix, g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, wo, v, hc, hl, g0, sm, vw, hz, op, wi, hi, Nz.ended(r, two, yb, z, hi, an), Nz.took(two, Bn.Pow(c), yb, z, sm, tk), Nz.knows(q, en, jo, rd, two, r, yb, cs, z, sm, kn), ho))

def Ended(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.And(As.Ended(1n+i, r, two, yb, z), Gc.And(X.Took(yb, z, two, 1n+i, w), As.Threes(1n+i, two, yb, z))), Hp.Ex(Er.Rep, q => Hp.Ex(U32, en => Hp.Ex(U32, jo => Hp.Ex(U32, rd => Hp.Ex(Mm.Buffers, cs => He.Knows(q, en, jo, rd, i, two, r, yb, cs, z)))))))

def sizes(+l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, h: As.Ended(l, r, two, yb, z)) -> {W.Size(z, 0) == W.Size(yb, 0) : Mu()}:
  match h:
    case (_, (e, _)):
      e

def goes(+cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +i: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+i, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +op: Lane.Open.far(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, yb), +wi: Cn.With(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => Ended(i, N.Prog.two(g), r, Bn.Pow(c), yb, z))) -> Hp.Ex(Mm.Buffers, z => Done(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, r, yb, z)):
  match h:
    case (+u, ((+an0, (+tk0, +th0)), (+q, (+en, (+jo, (+rd, (+cs, +kn0))))))):
      +w = {Bn.Pow(c) : Nat}
      +two = {N.Prog.two(g) : Nat}
      +f = {Nc.wide(two, yb, g0) : Nc.Wide(two)}
      +z = {Nc.Y(two, yb, u) : Mm.Buffers}
      +hi = {Nc.hits(two, yb, u, g0, Et.longs.move(two, yb, u, sizes(1n+i, r, two, yb, u, an0), g0)) : Pt.Hits(Nc.Counts(two), yb, z)}
      +an = {Nc.ended(1n+i, r, two, yb, u, f, an0) : As.Ended(1n+i, r, two, yb, z)}
      +tk = {Nc.took(two, 1n+i, w, yb, u, f, tk0) : X.Took(yb, z, two, 1n+i, w)}
      +th = {Nc.threes(1n+i, two, yb, u, th0) : As.Threes(1n+i, two, yb, z)}
      +kn = {Nc.knows(q, en, jo, rd, i, two, r, yb, cs, u, f, kn0) : He.Knows(q, en, jo, rd, i, two, r, yb, cs, z)}
      +bk = {Ba.banks(1n+i, r, Me.Bit(r), two, w, yb, z, hl, (c, (hc, {==})), an, J.banks.open(ix, g, q0, s, Me.Bit(r), e, w, 1n+i, w0, a, yb, op), tk) : N.Banks.now(z, two, Me.Bit(r), 2n+i, w)}
      (z, ((an, (tk, hi)), (El.short.other(i, r, two, yb, z, g0, an), Cn.within(cl, ix, g, q0, s, r, e, w, 1n+i, w0, a, yb, z, an, (Inl{th}, Unit{}), hl, El.pow.low(c, hc), J.helper.tells(ix, g, q0, s, r, e, w, i, w0, a, yb, z, q, en, jo, rd, cs, bk, an, J.epoch.open(ix, E.Turn(g, q0, s, r, e, w), i, w0, a, yb, op), kn), op, wi))))

def helper(+cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +i: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+i, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +op: Lane.Open.far(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, yb), +wi: Cn.With(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => J.Helped(i, N.Prog.two(g), r, Bn.Pow(c), vs, bs, yb, z))) -> Hp.Ex(Mm.Buffers, z => Done(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, r, yb, z)):
  match h:
    case (+u, ((_, (+an, (+tk, th))), (+q, (+en, (+jo, (+rd, (+cs, +kn))))))):
      goes(cl, ix, g, q0, s, r, e, c, i, w0, a, yb, hc, hl, g0, op, wi, (u, ((an, (tk, El.threes(i, N.Prog.two(g), yb, u, th))), (q, (en, (jo, (rd, (cs, kn))))))))

def Zero(l: Nat, +yb: Mm.Buffers) -> Data:
  match l:
    case 0n:
      S.Control.is(yb, 0, 0)
    case 1n+_:
      Unit

# LEMMA
def null(l: Nat, +cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +wh: M.Whole(yb, 1), +rn: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +en: Le.Enough(vs), +va: El.Vars(l, N.Prog.two(g), Bool.not(r), Bn.Pow(c), vs, bs),
  hz: Zero(l, yb), +op: Lane.Open.far(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, a, yb), +wi: Cn.With(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, a, yb)) -> Hp.Ex(Mm.Buffers, z => Done(cl, ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, a, r, yb, z)):
  match l hz:
    case 0n +hz:
      +two = {N.Prog.two(g) : Nat}
      +sm = {Et.small(two, yb, g0) : Sw.Small(two)}
      +vw = {Re.view(0n, two, yb, {==}, g0) : Root.View(two, yb)}
      +fx = {El.fix.vars(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, va) : Ef.Fix(0n, two, Bool.not(r), Bn.Pow(c), vs)}
      first.of(cl, ix, g, q0, s, r, e, c, w0, a, vs, bs, yb, hc, hl, g0, vw, hz, op, wi, J1.led(two, r, c, vs, bs, yb, hc, g0, wh, El.first.vars(two, Bool.not(r), c, vs, bs, va),
        Ra.half(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, yv, yb, {==}, El.lane.lt(0n, c, hc, hl), El.width.has(0n, two, Bool.not(r), Bn.Pow(c), vs, fx), Few.first(g, q0, s, Me.Bit(r), e, Bn.Pow(c), w0, a, yb, sm, vw, El.plain.open(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb, op)), en, fx, g0, rn)))
    case 1n++i _:
      +two = {N.Prog.two(g) : Nat}
      +w = {Bn.Pow(c) : Nat}
      +hi = {K.le.trans(2n+i, w, 64n, hl, El.pow.low(c, hc)) : Gc.Le(2n+i, 64n)}
      +sm = {Et.small(two, yb, g0) : Sw.Small(two)}
      +fx = {El.fix.vars(1n+i, two, Bool.not(r), w, vs, bs, va) : Ef.Fix(1n+i, two, Bool.not(r), w, vs)}
      helper(cl, ix, g, q0, s, r, e, c, i, w0, a, vs, bs, yb, hc, hl, g0, op, wi, J.helped(i, two, r, w, vs, bs, yb, hi, g0, wh, va,
        Ra.half(1n+i, two, Bool.not(r), w, vs, bs, yv, yb, hi, El.lane.lt(1n+i, c, hc, hl), El.width.has(1n+i, two, Bool.not(r), w, vs, fx), Few.other(g, q0, s, Me.Bit(r), e, w, i, w0, a, yb, hi, sm, El.plain.open(ix, E.Turn(g, q0, s, r, e, w), 1n+i, w0, a, yb, op)), en, fx, g0, rn)))

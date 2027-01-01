# The end of the first lane gives the state
# =========================================
#
# As ./lanes_end_join.bend. The first lane also says the words that all others read, and what the host is asked.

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
import ./lanes_far_plain.bend as Pl
import ./lanes_stood.bend as Sd

def Vs() -> Data:
  List<&2, U32>

def Vars.first(+two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(L.Room(vs), Gc.And(Et.Longs(two, bs), Gc.And(Ef.Fix(0n, two, b, Bn.Pow(c), vs), Fm.Stays(Lane.Words.code(0n), Gr.U(0n), vs, bs))))

# The place is a word of the slice
# --------------------------------

def place.of(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, +y: U32, +g: Et.Longs(two, bs), +fx: Ef.Fix(0n, two, b, w, vs), +e: {T.Code(Ef.Front(), Gr.U(0n), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +b6: Ew.But(0n, St.Six.xs(), two, ds, yb), +hy: Ef.Has(us, G.Aside(), y), x: Fm.Aside(two, vs, bs)) -> S.Link.is(yb, two, G.At.park(), y):
  match x:
    case (+a, (+ha, +l)):
      +hu = {Ru.keep(G.Aside(), a, Gr.U(0n), vs, bs, us, ds, {==}, e, ha) : Ef.Has(us, G.Aside(), a)}
      +s1 = {Stay.own(two, b, w, vs, bs, us, ds, 119n, {==}, {==}, Et.all.fits(two, bs, g), fx, e) : Ho.Stays(two, bs, ds, 119n)}
      +s2 = {Em.same(0n, St.Six.xs(), two, ds, yb, Nat.add(Sl.Slice.links(two), 119n), {==}, Sl.link.word(two, 119n, {==}), Em.sub.link(two, 119n, St.Six.xs(), {==}), b6) : Ho.Stays(two, ds, yb, 119n)}
      %K.some.inj(U32, a, y, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, us, G.Aside(), 0), Some{y}, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, G.Aside(), 0), Some{a}, hu), hy)) : S.Link.is(yb, two, G.At.park(), _)
      Ho.stay(two, ds, yb, 119n, a, s2, Ho.stay(two, bs, ds, 119n, a, s1, l))

# What the end leaves
# -------------------

def Hosts(+two: Nat, +r: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers) -> Data:
  Gc.And(Ho.Tells(w, v, two, Bool.not(r), c, yb, cs, z), Gc.And(Ho.Stays(two, yb, z, 123n), Gc.And(Ho.Stays(two, yb, z, 49n), Ho.Stays(two, yb, z, 20n))))

def Led(+two: Nat, +r: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(J.Leaves(0n, two, r, Bn.Pow(c), vs, bs, yb, z), Hp.Ex(Er.Rep, q => Hp.Ex(U32, en => Hp.Ex(U32, jo => Hp.Ex(U32, rd => Hp.Ex(Mm.Buffers, cs => Hp.Ex(Fw.Words, w => Hp.Ex(Fw.Vals, v => Gc.And(Root.Knows(q, en, jo, rd, two, r, yb, cs, z), Hosts(two, r, c, yb, cs, w, v, z))))))))))

def knows.of(+two: Nat, +r: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +wh: M.Whole(yb, 1), +e: {T.Code(Ef.Front(), Gr.U(0n), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +b6: Ew.But(0n, St.Six.xs(), two, ds, yb), +sv: La.Saved(q, en, jo, rd, 0n, two, yb), +af: Sa.After(q, 0n, two, cs), +mv: On.Moves(0n, two, Bool.not(Bool.not(r)), cs, z), nu: Ra.Numbers(q, 0n, two, Bool.not(r), us, ds), va: Vars.first(two, Bool.not(r), c, vs, bs)) -> Root.Knows(q, en, jo, rd, two, r, yb, cs, z):
  match nu va:
    case Tuple{Tuple{+eb, +me}, Tuple{Tuple{+ha, _}, _}} Tuple{+rm, Tuple{+g, Tuple{+fx, +wo}}}:
      ((sm, (wh, eb)), ((sv, (me, place.of(two, Bool.not(r), Bn.Pow(c), vs, bs, us, ds, yb, La.Rep.as(q), g, fx, e, b6, ha, K.p2.snd(Re.Mode(two, vs, bs), Fm.Aside(two, vs, bs), Fm.two.words(two, Bool.not(r), Bn.Pow(c), vs, bs, rm, g, fx, wo))))), (af, mv)))

def led.of(+two: Nat, +r: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, +sm: Sw.Small(two), +wh: M.Whole(yb, 1), +va: Vars.first(two, Bool.not(r), c, vs, bs), h: Re.Firsts(two, Bool.not(r), c, vs, bs, yb, us, ds, q, en, jo, rd, cs, w, v, z)) -> Led(two, r, c, vs, bs, yb, z):
  match h:
    case ((run, ((+e, +b6), ((+sv, +nu), ((+af, +mv), (an, tk))))), ho):
      ((run, ((%He.twice(r) : As.Ended(0n, _, two, yb, z); an), tk)), (q, (en, (jo, (rd, (cs, (w, (v, (knows.of(two, r, c, vs, bs, yb, us, ds, q, en, jo, rd, cs, z, sm, wh, e, b6, sv, af, mv, nu, va), ho)))))))))

def led.run(+two: Nat, +r: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +sm: Sw.Small(two), +wh: M.Whole(yb, 1), +va: Vars.first(two, Bool.not(r), c, vs, bs), h: Hp.Ex(Fw.Words, w => Hp.Ex(Fw.Vals, v => Hp.Ex(Mm.Buffers, z => Re.Firsts(two, Bool.not(r), c, vs, bs, yb, us, ds, q, en, jo, rd, cs, w, v, z))))) -> Hp.Ex(Mm.Buffers, z => Led(two, r, c, vs, bs, yb, z)):
  match h:
    case (+w, (+v, (+z, x))):
      (z, led.of(two, r, c, vs, bs, yb, us, ds, q, en, jo, rd, cs, w, v, z, sm, wh, va, x))

def led(+two: Nat, +r: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +g: Et.Longs(two, yb), +wh: M.Whole(yb, 1), va: Vars.first(two, Bool.not(r), c, vs, bs), h: Ra.Halves(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, yb)) -> Hp.Ex(Mm.Buffers, z => Led(two, r, c, vs, bs, yb, z)):
  match va h:
    case Tuple{+rm, Tuple{+gb, Tuple{+fx, +wo}}} Tuple{+us, Tuple{+ds, Tuple{+q, Tuple{+en, Tuple{+jo, Tuple{+rd, Tuple{+cs, Tuple{+x, y}}}}}}}}:
      +nb = {Bool.not(r) : Bool}
      led.run(two, r, c, vs, bs, yb, us, ds, q, en, jo, rd, cs, Et.small(two, yb, g), wh, (rm, (gb, (fx, wo))), Re.first(two, nb, c, vs, bs, yb, us, ds, q, en, jo, rd, cs, x, hc, g, gb, fx, K.p2.fst(Re.Mode(two, vs, bs), Fm.Aside(two, vs, bs), Fm.two.words(two, nb, Bn.Pow(c), vs, bs, rm, gb, fx, wo)), y))

# What it tells the others
# ------------------------

def firsts.on(+two: Nat, +r: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, +e: U32, +m: U32, +p: U32, +k: U32, +cl: U32, +ep: S.Link.is(yb, two, G.At.epoch(), e), +em: S.Link.is(yb, two, G.At.mode(), m), +ks: S.Cells, +pi: N.Pieces.are(yb, two, m, p, k, cl, ks), h: Hosts(two, r, c, yb, cs, w, v, z)) -> N.Firsts(z, two, Me.Bit(r), e, Bn.Pow(c), m, p, k, cl):
  match h:
    case (+t, _):
      %He.twice(r) : N.Firsts(z, two, Me.Bit(_), e, Bn.Pow(c), m, p, k, cl)
      Ho.firsts.on(w, v, two, Bool.not(r), c, yb, cs, z, e, m, p, k, cl, ep, em, t, ks, pi)

def firsts.none(+two: Nat, +r: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, +e: U32, +m: U32, +m1: U32, +n: Ho.Zero(m), +n1: Ho.Zero(m1), +ep: S.Link.is(yb, two, G.At.epoch(), e), +em: S.Link.is(yb, two, G.At.mode(), m), h: Hosts(two, r, c, yb, cs, w, v, z)) -> N.Firsts(z, two, Me.Bit(r), e, Bn.Pow(c), m1, 0, 0, 0):
  match h:
    case (+t, _):
      %He.twice(r) : N.Firsts(z, two, Me.Bit(_), e, Bn.Pow(c), m1, 0, 0, 0)
      Ho.firsts.none(w, v, two, Bool.not(r), c, yb, cs, z, e, m, m1, n, n1, ep, em, t)

def on.join(+g: N.Prog, +r: Bool, +e: U32, +w: Nat, +ts: List<&2, S.Task>, +ks: S.Cells, +z: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, f: N.Firsts(z, N.Prog.two(g), Me.Bit(r), e, w, m, p, k, c), h: Root.Tells.board(g, r, e, ts, z, m)) -> E.Tells.on(g, r, e, w, 0n, ts, ks, z, m, p, k, c):
  match h:
    case (a, (b, d)):
      (a, (Unit{}, (b, (Inr{f}, d))))

def on(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +vw: Root.View(N.Prog.two(g), yb), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +ho: Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z), +an: As.Ended(0n, r, N.Prog.two(g), yb, z), +ks: S.Cells, +m: U32, +p: U32, +k: U32, +cl: U32,
  h: Lane.Body(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, a, ks, yb, m, p, k, cl)) -> E.Tells.on(g, r, e, Bn.Pow(c), 0n, N.All.tasks(a), ks, z, m, p, k, cl):
  match h:
    case (+x1, (+x2, (+x3, (+x4, (((+ep, +x5), +x6), (+em, (+pi, +x7))))))):
      on.join(g, r, e, Bn.Pow(c), N.All.tasks(a), ks, z, m, p, k, cl, firsts.on(N.Prog.two(g), r, c, yb, cs, w, v, z, e, m, p, k, cl, ep, em, ks, pi, ho), Root.on.epoch(g, q0, s, r, e, Bn.Pow(c), q, en, jo, rd, a, yb, cs, z, ks, m, p, k, cl, kn, vw, an, (x1, (x2, (x3, (x4, (((ep, x5), x6), (em, (pi, x7)))))))))

# the mode after a stop, or while it goes on
def new.mode(+g: N.Prog, +q0: Ss.Fix, +e: U32, +a: S.All, +yb: Mm.Buffers, h: Lane.Root.new(g, q0, e, a, yb)) -> Hp.Ex(U32, m => Gc.And(Ho.Zero(m), S.Link.is(yb, N.Prog.two(g), G.At.mode(), m))):
  match h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, x}}}}:
      (G.Mode.stop(), ({==}, x))
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}:
      (G.Mode.off(), ({==}, x))

def off.join(+two: Nat, +r: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, +e: U32, +ep: S.Link.is(yb, two, G.At.epoch(), e), +ho: Hosts(two, r, c, yb, cs, w, v, z), x: Hp.Ex(U32, m => Gc.And(Ho.Zero(m), S.Link.is(yb, two, G.At.mode(), m)))) -> N.Firsts(z, two, Me.Bit(r), e, Bn.Pow(c), 0, 0, 0, 0):
  match x:
    case (+m, (n, em)):
      firsts.none(two, r, c, yb, cs, w, v, z, e, m, 0, n, {==}, ep, em, ho)

def off(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +vw: Root.View(N.Prog.two(g), yb), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +ho: Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z),
  h: Lane.Open.off(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb)) -> E.Tells.off(g, r, e, Bn.Pow(c), 0n, z):
  match h:
    case (+ks, (+p, (+k, (+cl, (+x1, (+x2, (+ne, ((+ep, +x3), +x4)))))))):
      (Unit{}, Inr{(Root.off.epoch(g, q0, s, r, e, Bn.Pow(c), w0, q, en, jo, rd, a, yb, cs, z, kn, vw, (ks, (p, (k, (cl, (x1, (x2, (ne, ((ep, x3), x4))))))))), off.join(N.Prog.two(g), r, c, yb, cs, w, v, z, U32.inc(e), ep, ho, new.mode(g, q0, e, a, yb, Sd.lane(None{}, g, q0, e, a, ks, yb, ne))))})

def stops(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +vw: Root.View(N.Prog.two(g), yb), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +ho: Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z),
  h: Lane.Open.stop(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb)) -> E.Tells.stop(g, r, e, Bn.Pow(c), 0n, z):
  match h:
    case (+x1, (+x2, (+x3, ((+ep, +x4), ((+em, +x5), +x6))))):
      (Root.in.stop(g, q0, s, r, e, Bn.Pow(c), w0, q, en, jo, rd, a, yb, cs, z, kn, vw, (x1, (x2, (x3, ((ep, x4), ((em, x5), x6)))))), Inr{firsts.none(N.Prog.two(g), r, c, yb, cs, w, v, z, e, G.Mode.stop(), G.Mode.stop(), {==}, {==}, ep, em, ho)})

# the epoch of a program that is back at its checkpoint
def back.epoch.of(+two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +e: U32, +sm: Sw.Small(two), +vw: S.View.of(yb, 0n, two, v), h: S.Link.is(v, two, G.At.epoch(), e)) -> S.Link.is(yb, two, G.At.epoch(), e):
  +n = {Nat.add(Sl.Slice.links(two), 47n) : Nat}
  +a = {K.p2.fst({Me.Read(yb, 0, Ar.Addr(Fm.Areas(two), Ln.Start(0n, two), 1n, Gr.U(47n))) == Some{e} : Maybe<&2, U32>}, {Ar.Has(Fm.Areas(two), 1n, Gr.U(47n)) == True{} : Bool}, Ln.holds(yb, two, 0n, Ln.Halves(two), v, 47n, e, Ln.halves(two), sm, vw, h, {==})) : {Me.Read(yb, 0, Ar.Addr(Fm.Areas(two), Ln.Start(0n, two), 1n, Gr.U(47n))) == Some{e} : Maybe<&2, U32>}}
  Fm.link.to(two, yb, 47n, e, (%Gr.nat(0n, n) : {Me.Read(yb, 0, _) == Some{e} : Maybe<&2, U32>}; %Ln.place(two, 0n, Ln.Halves(two), 47n, Ln.halves(two)) : {Me.Read(yb, 0, _) == Some{e} : Maybe<&2, U32>}; a))

def back.epoch(+g: N.Prog, +q0: Ss.Fix, +e: U32, +c: Ss.Call, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), h: N.Root.back(g, q0, e, c, yb)) -> S.Link.is(yb, N.Prog.two(g), G.At.epoch(), e):
  match h:
    case (+m, (+x, ((_, (_, (_, (+v, (vw, (a, _)))))), _))):
      back.epoch.of(N.Prog.two(g), yb, v, e, sm, vw, a)

def backed(+g: N.Prog, +q0: Ss.Fix, +r: Bool, +e: U32, +d: Ss.Call, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +vw: Root.View(N.Prog.two(g), yb), +an: As.Ended(0n, r, N.Prog.two(g), yb, z), +h: N.Root.back(g, q0, e, d, yb)) -> Gc.And(N.Board.now(z, N.Prog.two(g), Me.Bit(r), e, N.All.tasks(N.Alone(d, None{})), 0n), N.Lined(z, N.Prog.two(g), Me.Bit(r), e, 0n)):
  Root.off.back(g, q0, r, e, d, q, en, jo, rd, yb, cs, z, kn, vw, back.epoch(g, q0, e, d, yb, sm, h), an, h)

def size.one(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, m: Q.Sim(True{}, r, two, v, u)) -> {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}:
  (_, (_, (+e, _))) = m
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, b => W.Size.of(b), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e)

def word(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(True{}, r, two, v, u), +q: U32, h: S.Control.is(v, 34, q)) -> S.Control.is(u, 34, q):
  Q.control(True{}, r, two, v, u, 34n, q, m, {==}, {==}, h)

def question.of(+two: Nat, +r: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, +an: As.Ended(0n, r, two, yb, z), o: Lane.Question.open(yb, two), h: Hosts(two, r, c, yb, cs, w, v, z)) -> N.Question.now(z, two):
  match h:
    case (+t, (+k1, (+k2, +k3))):
      +sm = {As.first(0n, r, two, yb, z, an) : Q.Sim(True{}, r, two, yb, z)}
      Ho.question(w, v, two, Bool.not(r), c, yb, cs, z, k1, k2, k3, t, q => b => word(r, two, yb, z, sm, q, b), size.one(r, two, yb, z, sm), o)

def fit.of(-p: Data, +two: Nat, +r: Bool, +c: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, f: N.Asks.fit(p, two, a, yb), h: Hosts(two, r, c, yb, cs, w, v, z)) -> N.Asks.fit(p, two, a, z):
  match h:
    case (+t, (_, (+k2, _))):
      Ho.fit(p, w, v, two, Bool.not(r), c, a, yb, cs, z, k2, t, f)

# LEMMA
def first.tells(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +sm: Sw.Small(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +bk: N.Banks.now(z, N.Prog.two(g), Me.Bit(r), 1n, Bn.Pow(c)), +o: Lane.Question.open(yb, N.Prog.two(g)), +ft: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, yb), +an: As.Ended(0n, r, N.Prog.two(g), yb, z), +kn: Root.Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +ho: Hosts(N.Prog.two(g), r, c, yb, cs, w, v, z)) -> E.Tells(ix, g, q0, s, r, e, Bn.Pow(c), 0n, w0, a, yb, z):
  (+ks => +m => +p => +k => +cl => h => _ => on(g, q0, s, r, e, c, a, yb, z, q, en, jo, rd, cs, w, v, vw, kn, ho, an, ks, m, p, k, cl, J.plain.body(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, a, ks, yb, m, p, k, cl, h)),
    (h => off(g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, w, v, vw, kn, ho, J.plain.off(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb, h)),
      (+d => h => _ => _ => backed(g, q0, r, U32.inc(e), d, q, en, jo, rd, yb, cs, z, sm, kn, vw, an, Pl.back(ix, g, q0, U32.inc(e), d, yb, h)),
        (h => stops(g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, w, v, vw, kn, ho, J.plain.stop(ix, E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb, h)), (bk, Inr{(question.of(N.Prog.two(g), r, c, yb, cs, w, v, z, an, o, ho), fit.of(N.Stuck(g, s), N.Prog.two(g), r, c, a, yb, cs, w, v, z, ft, ho))})))))

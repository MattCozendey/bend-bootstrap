# What a helper tells the others
# ==============================
#
# The three states of Open of ./lanes_lane.bend, for the lane 1 + i: the parts of Tells of ./lanes_still_end.bend that speak of its board. r: whether the bank that the lane writes is the bank 1.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks.bend as Bk
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_still_end.bend as E
import ./lanes_end_ids.bend as Id
import ./lanes_end_lanes.bend as La
import ./lanes_end_lead.bend as Le
import ./lanes_end_one.bend as On
import ./lanes_end_lined.bend as Li
import ./lanes_still_state.bend as St
import ./lanes_end_other.bend as Ot
import ./lanes_end_pages.bend as Pg
import ./lanes_end_report.bend as Er
import ./lanes_end_says.bend as Sa
import ./lanes_end_shown.bend as Sh
import ./lanes_end_tasks.bend as Ta

def twice(r: Bool) -> {Bool.not(Bool.not(r)) == r : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def Knows(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  On.Known(q, en, jo, rd, i, two, Bool.not(r), yb, cs, z)

# What each state gives
# ---------------------

# the parts that all three need. fb: whether its piece is full
def Said(+q: Er.Rep, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +e: U32, +ts: Sh.Tasks(), +fb: Bool) -> Data:
  Gc.And(Gc.And({Sa.Rep.full(q) == Me.Bit(fb) : U32}, Gc.And(Pg.Right(Sa.Rep.pages(q), ks, i, p, c), La.Placed(q, i, k))), Gc.And({Sa.Rep.epoch(q) == e : U32}, Gc.And(Ot.Lane.idle(q, i, two, yb, ts), Sa.Headed(q, 1n+i, two, z, r, fb))))

def said.of(+q: Er.Rep, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +e: U32, +ts: Sh.Tasks(), +sm: Sw.Small(two), +eb: {Er.Rep.bank(q) == Bool.not(r) : Bool}, +al: Sa.After(q, 1n+i, two, cs), +mv: On.Moves(1n+i, two, Bool.not(Bool.not(r)), cs, z), h: Gc.And(Ot.Fits(q, i, ks, p, k, c), Gc.And({Sa.Rep.epoch(q) == e : U32}, Ot.Lane.idle(q, i, two, yb, ts)))) -> Hp.Ex(Bool, fb => Said(q, i, two, r, yb, z, ks, p, k, c, e, ts, fb)):
  match h:
    case (((+fb, +hf), (+pg, fr)), (+ee, id)):
      (fb, ((hf, (pg, fr)), (ee, (id, (%twice(r) : Sa.Headed(q, 1n+i, two, z, _, fb); On.head(q, 1n+i, two, Bool.not(r), fb, cs, z, sm, eb, hf, Sa.right.few(Sa.Rep.pages(q), ks, i, p, c, pg), al, mv))))))

def said(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +o: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +ts: Sh.Tasks(), +ids: Le.Ids(), +p: U32, +k: U32, +c: U32, +re: N.Cells.real(N.Prog.layout(g), yb, ks), +la: N.Lanes.now(63n, N.Turn{g, q0, s, Me.Bit(r), e, w}, g, e, o, ts, ids, ks, yb, p, k, c), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), +wh: La.Where(q, i, p, k, c, ks),
  h: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z)) -> Hp.Ex(Bool, fb => Said(q, i, N.Prog.two(g), r, yb, z, ks, p, k, c, e, ts, fb)):
  match h:
    case ((+sm, (+hi, (+wo, +eb))), ((+sv, (+me, _)), (+al, +mv))):
      +t = {N.Turn{g, q0, s, Me.Bit(r), e, w} : N.Turn}
      said.of(q, i, N.Prog.two(g), r, yb, cs, z, ks, p, k, c, e, ts, sm, eb, al, mv, Ot.fits.of(t, g, e, o, ts, ids, ks, yb, p, k, c, i, q, en, jo, rd, sm, hi, wo, re, wh, sv, me, Ot.now.of(t, g, e, o, ts, ids, ks, yb, p, k, c, i, sm, Ot.at(63n, i, t, g, e, o, ts, ids, ks, yb, p, k, c, K.le.lt(i, 63n, hi), la), ep)))

def resting(+q: Er.Rep, +i: Nat, +two: Nat, +v: Mm.Buffers, +ts: Sh.Tasks(), h: Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)), Gc.And(N.Offers.none(two, v), Gc.Alt({Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, Li.Zero(v, two))))) -> Li.Rests(q, 1n+i, two, v, ts):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{_, x}}:
      Inr{x}

# its own board and its entries
def lined(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ts: Sh.Tasks(), +e: U32, +fb: Bool, +an: St.Ended(1n+i, r, two, yb, z), +ee: {Sa.Rep.epoch(q) == e : U32}, +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n), see: Sh.All.see(1n+i, two, yb, Sh.Rep.sees(q)), t: Sh.Tells(Sh.Rep.sees(q), ts, 1n+i), id: Ot.Lane.idle(q, i, two, yb, ts), hd: Sa.Headed(q, 1n+i, two, z, r, fb), h: Knows(q, en, jo, rd, i, two, r, yb, cs, z)) -> N.Lined(z, two, Me.Bit(r), e, 1n+i):
  match id h:
    case Tuple{+v, Tuple{+vw, x}} Tuple{Tuple{+sm, Tuple{+hi, Tuple{_, +eb}}}, Tuple{_, Tuple{al, mv}}}:
      Li.lined(q, 1n+i, two, ts, e, fb, r, yb, cs, z, v, hi, sm, eb, ee, hq, Inl{K.le.of_zero(i)}, al, mv, an, vw, K.p2.fst(Sh.Has(v, two, Sh.Rep.sees(q)), Sh.Place(1n+i, v, two, Sh.Rep.sees(q)), see(v)(vw)), t, resting(q, i, two, v, ts, x), hd)

# the word of the pieces, from the clause of the state
def place(+g: N.Prog, +r: Bool, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +rp: N.Read.pieces(yb, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks), h: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z)) -> La.Where(q, i, p, k, c, ks):
  match h:
    case ((_, (+hi, (_, +eb))), ((_, (_, (+lo, +x))), _)):
      La.where.of(q, i, p, k, c, ks, yb, N.Prog.two(g), N.Other(Me.Bit(r)), K.le.trans(i, 2n+i, 448n, K.le.succ(i, 1n+i, K.le.succ(i, i, K.le.refl(i))), K.le.trans(2n+i, 64n, 448n, hi, {==})), lo,
        (%Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : S.Link.is(yb, N.Prog.two(g), U32.add(G.At.pieces(), _), La.Rep.p(q)); %eb : S.Link.is(yb, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(_)), La.Rep.p(q)); x), rp)

def see(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, h: Knows(q, en, jo, rd, i, two, r, yb, cs, z)) -> Sh.All.see(1n+i, two, yb, Sh.Rep.sees(q)):
  match h:
    case ((+sm, _), ((+sv, (+me, _)), _)):
      La.one.p(q, en, jo, rd, i, two, yb, sm, me, sv)

def some(+g: N.Prog, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +re: N.Cells.real(N.Prog.layout(g), yb, ks), h: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z)) -> Id.Notes.some(N.Cells.notes(ks)):
  match h:
    case ((_, (_, (+wo, _))), _):
      Id.notes.some(N.Prog.layout(g), yb, ks, wo, re)

def board(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ts: Sh.Tasks(), +fb: Bool, +e: U32, +ee: {Sa.Rep.epoch(q) == e : U32}, +hf: {Sa.Rep.full(q) == Me.Bit(fb) : U32}, +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n), t: Sh.Tells(Sh.Rep.sees(q), ts, 1n+i), h: Knows(q, en, jo, rd, i, two, r, yb, cs, z)) -> N.Board.now(z, two, Me.Bit(r), e, ts, 1n+i):
  match h:
    case ((+sm, (_, (_, +eb))), (_, (+al, +mv))):
      %ee : N.Board.now(z, two, Me.Bit(r), _, ts, 1n+i)
      %twice(r) : N.Board.now(z, two, Me.Bit(_), Sa.Rep.epoch(q), ts, 1n+i)
      On.board(q, 1n+i, two, Bool.not(r), fb, ts, cs, z, sm, eb, hf, hq, t, al, mv)

# WITH THE EPOCH OF THE TURN
# --------------------------

def on.of(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +kn: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z), +an: St.Ended(1n+i, r, N.Prog.two(g), yb, z), +mo: N.Mode.now(yb, N.Prog.two(g), Me.Bit(r), e, N.All.tasks(a), 1n+i, m), +pi: N.Pieces.are(yb, N.Prog.two(g), m, p, k, c, ks), +so: Id.Notes.some(N.Cells.notes(ks)), +ro: Ta.Roots(N.All.tasks(a)), +ta: N.Tasks.now(N.All.tasks(a), N.Turn{g, q0, s, Me.Bit(r), e, w}, 2n+i, S.Said.ids(N.All.said(a)), ks, yb),
  h: Hp.Ex(Bool, fb => Said(q, i, N.Prog.two(g), r, yb, z, ks, p, k, c, e, N.All.tasks(a), fb))) -> E.Tells.on(g, r, e, w, 1n+i, N.All.tasks(a), ks, z, m, p, k, c):
  match h:
    case (+fb, ((+hf, (+pg, +fr)), (+ee, (+id, +hd)))):
      +two = {N.Prog.two(g) : Nat}
      +ts = {N.All.tasks(a) : Sh.Tasks()}
      +tl = {On.tells.if(S.Nats.has(S.Tasks.lanes(ts), 1n+i), g, q0, s, Me.Bit(r), e, w, q, i, ts, S.Said.ids(N.All.said(a)), ks, yb, {==}, so, see(q, en, jo, rd, i, two, r, yb, cs, z, kn), ro, ta, id) : Sh.Tells(Sh.Rep.sees(q), ts, 1n+i)}
      +hq = {Sa.right.few(Sa.Rep.pages(q), ks, i, p, c, pg) : Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n)}
      (board(q, en, jo, rd, i, two, r, yb, cs, z, ts, fb, e, ee, hf, hq, tl, kn),
        ((%ee : N.Board.pages(z, two, Me.Bit(r), _, ks, p, k, c, i); Sa.pages(q, i, two, z, r, ks, p, k, c, fb, pg, fr, hd)),
          ((%ee : Gc.Alt({m == G.Mode.many() : U32}, N.Board.quiet(z, two, Me.Bit(r), _, 1n+i)); On.quiet.on(q, i, two, Me.Bit(r), r, fb, yb, z, ts, e, m, p, k, c, 1n+i, ks, see(q, en, jo, rd, i, two, r, yb, cs, z, kn), fr, id, hd, mo, pi)), (Inl{K.le.of_zero(i)}, lined(q, en, jo, rd, i, two, r, yb, cs, z, ts, e, fb, an, ee, hq, see(q, en, jo, rd, i, two, r, yb, cs, z, kn), tl, id, hd, kn)))))

def on.parts(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +kn: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z), +an: St.Ended(1n+i, r, N.Prog.two(g), yb, z), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), +rp: N.Read.pieces(yb, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks), +mo: N.Mode.now(yb, N.Prog.two(g), Me.Bit(r), e, N.All.tasks(a), 1n+i, m), +pi: N.Pieces.are(yb, N.Prog.two(g), m, p, k, c, ks),
  h: On.Parts(N.Turn{g, q0, s, Me.Bit(r), e, w}, g, e, 2n+i, a, N.All.tasks(a), ks, yb, p, k, c)) -> E.Tells.on(g, r, e, w, 1n+i, N.All.tasks(a), ks, z, m, p, k, c):
  match h:
    case (+re, (+ro, (+ta, +la))):
      on.of(g, q0, s, r, e, w, q, en, jo, rd, i, a, yb, cs, z, ks, m, p, k, c, kn, an, mo, pi, some(g, q, en, jo, rd, i, r, yb, cs, z, ks, re, kn), ro, ta,
        said(g, q0, s, r, e, w, 2n+i, q, en, jo, rd, i, yb, cs, z, ks, N.All.tasks(a), S.Said.ids(N.All.said(a)), p, k, c, re, la, ep, place(g, r, q, en, jo, rd, i, yb, cs, z, ks, p, k, c, rp, kn), kn))

# LEMMA
def on.epoch(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +kn: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z), +an: St.Ended(1n+i, r, N.Prog.two(g), yb, z), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: L.Body(N.Turn{g, q0, s, Me.Bit(r), e, w}, 1n+i, a, ks, yb, m, p, k, c), +rp: N.Read.pieces(yb, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks)) -> E.Tells.on(g, r, e, w, 1n+i, N.All.tasks(a), ks, z, m, p, k, c):
  match h:
    case (ot, (_, ((+mo, _), (_, (_, (_, (+pi, _))))))):
      on.parts(g, q0, s, r, e, w, q, en, jo, rd, i, a, yb, cs, z, ks, m, p, k, c, kn, an, ep, rp, mo, pi, On.parts(g, q0, s, Me.Bit(r), e, w, 2n+i, a, N.All.tasks(a), ks, yb, p, k, c, ot))

# WHEN THE FIRST LANE BEGAN A NEW EPOCH
# -------------------------------------

def known.of(+l: Nat, +cs: Mm.Buffers, +two: Nat, +r: Bool, +e: U32, h: Sa.Known(cs, two, l, r, e)) -> Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(cs, l, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(r))), w), N.Board.epoch(w, e))))):
  match h:
    case (+x, ((+v, (vw, a)), b)):
      (v, (vw, (x, (a, b))))

def off.of(+q: Er.Rep, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +e: U32, +ts: Sh.Tasks(), h: Hp.Ex(Bool, fb => Said(q, i, two, r, yb, z, ks, p, k, c, e, ts, fb))) -> E.Tells.known(1n+i, z, two, r, e):
  match h:
    case (+fb, (_, (+ee, (_, hd)))):
      known.of(1n+i, z, two, r, e, (%ee : Sa.Known(z, two, 1n+i, r, _); Sa.known(q, 1n+i, two, z, r, fb, hd)))

def off.parts(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +a: S.All, +us: Sh.Tasks(), +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +kn: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), +rp: N.Read.pieces(yb, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks),
  h: On.Parts(N.Turn{g, q0, s, Me.Bit(r), e, w}, g, e, 2n+i, a, us, ks, yb, p, k, c)) -> E.Tells.off(g, r, e, w, 1n+i, z):
  match h:
    case (+re, (_, (_, +la))):
      (off.of(q, i, N.Prog.two(g), r, yb, z, ks, p, k, c, e, N.All.tasks(a), said(g, q0, s, r, e, w, 2n+i, q, en, jo, rd, i, yb, cs, z, ks, N.All.tasks(a), S.Said.ids(N.All.said(a)), p, k, c, re, la, ep, place(g, r, q, en, jo, rd, i, yb, cs, z, ks, p, k, c, rp, kn), kn)), Inl{K.le.of_zero(i)})

# LEMMA
def off.epoch(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +kn: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: L.Open.off(N.Turn{g, q0, s, Me.Bit(r), e, w}, 1n+i, w0, a, yb)) -> E.Tells.off(g, r, e, w, 1n+i, z):
  match h:
    case (+ks, (+p, (+k, (+c, (ot, ((_, (_, (+rp, _))), _)))))):
      off.parts(g, q0, s, r, e, w, q, en, jo, rd, i, a, S.Tasks.rest(N.All.tasks(a)), yb, cs, z, ks, p, k, c, kn, ep, rp, On.parts(g, q0, s, Me.Bit(r), e, w, 2n+i, a, S.Tasks.rest(N.All.tasks(a)), ks, yb, p, k, c, ot))

# IN A STOP
# ---------

def None.cells() -> S.Cells:
  S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}

def none.real(+y: Rt.Layout, +yb: Mm.Buffers, w: M.Whole(yb, 1)) -> N.Cells.real(y, yb, None.cells()):
  match w:
    case (+n, (a, _)):
      (Unit{}, (n, (a, Unit{})))

def stop.where(+g: N.Prog, +r: Bool, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +x: S.Link.is(yb, N.Prog.two(g), U32.add(G.At.pieces(), N.Other(Me.Bit(r))), 0), h: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z)) -> La.Where(q, i, 0, 0, 0, None.cells()):
  match h:
    case ((_, (_, (_, +eb))), ((_, (_, (_, +y))), _)):
      Inr{({==}, Id.link.one(yb, N.Prog.two(g), U32.add(G.At.pieces(), N.Other(Me.Bit(r))), La.Rep.p(q), 0, (%Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : S.Link.is(yb, N.Prog.two(g), U32.add(G.At.pieces(), _), La.Rep.p(q)); %eb : S.Link.is(yb, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(_)), La.Rep.p(q)); y), x))}

def stop.of(+q: Er.Rep, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +e: U32, see: Sh.All.see(1n+i, two, yb, Sh.Rep.sees(q)), h: Hp.Ex(Bool, fb => Said(q, i, two, r, yb, z, None.cells(), 0, 0, 0, e, Nil{}, fb))) -> N.Board.quiet(z, two, Me.Bit(r), e, 1n+i):
  match h:
    case (+fb, ((_, (_, fr)), (+ee, (id, hd)))):
      %ee : N.Board.quiet(z, two, Me.Bit(r), _, 1n+i)
      Sa.quiet(q, 1n+i, two, z, r, fb, On.no.piece(q, i, 0, {==}, fr), On.nothing(q, i, two, yb, Nil{}, see, {==}, id), hd)

def stop.whole(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +kn: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), +x: S.Link.is(yb, N.Prog.two(g), U32.add(G.At.pieces(), N.Other(Me.Bit(r))), 0), +re: N.Cells.real(N.Prog.layout(g), yb, None.cells()),
  +la: N.Lanes.now(63n, N.Turn{g, q0, s, Me.Bit(r), e, w}, g, e, 2n+i, Nil{}, Nil{}, None.cells(), yb, 0, 0, 0)) -> E.Tells.stop(g, r, e, w, 1n+i, z):
  (stop.of(q, i, N.Prog.two(g), r, yb, z, e, see(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z, kn), said(g, q0, s, r, e, w, 2n+i, q, en, jo, rd, i, yb, cs, z, None.cells(), Nil{}, Nil{}, 0, 0, 0, re, la, ep, stop.where(g, r, q, en, jo, rd, i, yb, cs, z, x, kn), kn)), Inl{K.le.of_zero(i)})

def whole(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, h: Knows(q, en, jo, rd, i, two, r, yb, cs, z)) -> M.Whole(yb, 1):
  match h:
    case ((_, (_, (w, _))), _):
      w

# LEMMA
def in.stop(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +kn: Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: L.Open.stop(N.Turn{g, q0, s, Me.Bit(r), e, w}, 1n+i, w0, a, yb)) -> E.Tells.stop(g, r, e, w, 1n+i, z):
  match h:
    case (_, (la, (_, (_, (_, (((_, (_, x)), _), _)))))):
      stop.whole(g, q0, s, r, e, w, q, en, jo, rd, i, yb, cs, z, kn, ep, x, none.real(N.Prog.layout(g), yb, whole(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z, kn)), la)

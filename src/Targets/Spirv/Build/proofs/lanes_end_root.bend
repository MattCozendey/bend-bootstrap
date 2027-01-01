# What the first lane tells the others: its board
# ===============================================
#
# As ./lanes_end_helper.bend, for the first lane. It says no pages and no full piece. It is free only while its place is parked, and then its other work has no task or is one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_boards.bend as Bo
import ./lanes_still_end.bend as E
import ./lanes_end_helper.bend as He
import ./lanes_end_lined.bend as Ld
import ./lanes_still_state.bend as St
import ./lanes_end_ids.bend as Id
import ./lanes_end_lanes.bend as La
import ./lanes_end_lead.bend as Le
import ./lanes_end_offers.bend as Of
import ./lanes_end_one.bend as On
import ./lanes_end_other.bend as Ot
import ./lanes_end_report.bend as Er
import ./lanes_end_says.bend as Sa
import ./lanes_end_shown.bend as Sh
import ./lanes_end_tasks.bend as Ta
import ./lanes_stood.bend as Sd

# what is known without the state. r: whether the lane writes the bank 1
def Knows(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sw.Small(two), Gc.And(M.Whole(yb, 1), {Er.Rep.bank(q) == Bool.not(r) : Bool})), Gc.And(Gc.And(La.Saved(q, en, jo, rd, 0n, two, yb), Gc.And({La.Rep.me(q) == 0 : U32}, S.Link.is(yb, two, G.At.park(), La.Rep.as(q)))), Gc.And(Sa.After(q, 0n, two, cs), On.Moves(0n, two, Bool.not(Bool.not(r)), cs, z))))

# The words of the first slice
# ----------------------------

# the first lane finds its links in all the buffers, and each view of its slice has them
def link.in(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(bs, two, Gr.U(i), x)) -> S.Link.is(v, two, Gr.U(i), x):
  Sw.slot.link(bs, 0n, two, v, i, x, Ln.fits(two, sm), hi, vw, (%Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.nat(Sl.Slice.links(two), i)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def none.in(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), h: N.Offers.none(two, bs)) -> N.Offers.none(two, v):
  match h:
    case (+x, (+y, (a, (b, c)))):
      (x, (y, (link.in(bs, two, v, 44n, x, sm, {==}, vw, a), (link.in(bs, two, v, 45n, y, sm, {==}, vw, b), c))))

def see(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, h: Knows(q, en, jo, rd, two, r, yb, cs, z)) -> Sh.All.see(0n, two, yb, Sh.Rep.sees(q)):
  match h:
    case ((+sm, _), ((+sv, (+me, +pk)), _)):
      +v => +vw => (La.see.of(q, en, jo, rd, 0n, two, yb, v, sm, vw, sv), (me, Inr{link.in(yb, two, v, 119n, La.Rep.as(q), sm, {==}, vw, pk)}))

# there is a view of the first slice in yb
def View(+two: Nat, +yb: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => S.View.of(yb, 0n, two, u)>

# Its numbers
# -----------

def me.none(r: Er.Rep, e: {La.Rep.me(r) == 0 : U32}) -> Gc.And({Sa.Rep.pages(r) == 0 : U32}, {Sa.Rep.full(r) == Me.Bit(False{}) : U32}):
  match r e:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} e:
      %Equal.sym(U32, me, 0, e) : Gc.And({Y.Pages(_, Y.Rec(w, 11n), ep, old, lo) == 0 : U32}, {Y.Full(_, fl) == 0 : U32})
      ({==}, {==})

def Said(+q: Er.Rep, +two: Nat, +r: Bool, +z: Mm.Buffers) -> Data:
  Gc.And({Sa.Rep.full(q) == Me.Bit(False{}) : U32}, Gc.And(Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n), Sa.Headed(q, 0n, two, z, r, False{})))

def said.of(+q: Er.Rep, +two: Nat, +r: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +eb: {Er.Rep.bank(q) == Bool.not(r) : Bool}, +al: Sa.After(q, 0n, two, cs), +mv: On.Moves(0n, two, Bool.not(Bool.not(r)), cs, z), h: Gc.And({Sa.Rep.pages(q) == 0 : U32}, {Sa.Rep.full(q) == Me.Bit(False{}) : U32})) -> Said(q, two, r, z):
  match h:
    case (+p0, +f0):
      +le = {(%Equal.sym(U32, Sa.Rep.pages(q), 0, p0) : Gc.Le(U32.to_nat(_), 64n); {==}) : Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n)}
      (f0, (le, (%He.twice(r) : Sa.Headed(q, 0n, two, z, _, False{}); On.head(q, 0n, two, Bool.not(r), False{}, cs, z, sm, eb, f0, le, al, mv))))

def said(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, h: Knows(q, en, jo, rd, two, r, yb, cs, z)) -> Said(q, two, r, z):
  match h:
    case ((+sm, (_, +eb)), ((_, (+me, _)), (+al, +mv))):
      said.of(q, two, r, cs, z, sm, eb, al, mv, me.none(q, me))

def board.of(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ts: Sh.Tasks(), t: Sh.Tells(Sh.Rep.sees(q), ts, 0n), +a: Said(q, two, r, z), h: Knows(q, en, jo, rd, two, r, yb, cs, z)) -> N.Board.now(z, two, Me.Bit(r), Sa.Rep.epoch(q), ts, 0n):
  match a h:
    case Tuple{+f0, Tuple{+le, _}} Tuple{Tuple{+sm, Tuple{_, +eb}}, Tuple{_, Tuple{+al, +mv}}}:
      %He.twice(r) : N.Board.now(z, two, Me.Bit(_), Sa.Rep.epoch(q), ts, 0n)
      On.board(q, 0n, two, Bool.not(r), False{}, ts, cs, z, sm, eb, f0, le, t, al, mv)

def board(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ts: Sh.Tasks(), +e: U32, +ee: {Sa.Rep.epoch(q) == e : U32}, t: Sh.Tells(Sh.Rep.sees(q), ts, 0n), +kn: Knows(q, en, jo, rd, two, r, yb, cs, z)) -> N.Board.now(z, two, Me.Bit(r), e, ts, 0n):
  %ee : N.Board.now(z, two, Me.Bit(r), _, ts, 0n)
  board.of(q, en, jo, rd, two, r, yb, cs, z, ts, t, said(q, en, jo, rd, two, r, yb, cs, z, kn), kn)

def quiet.of(+q: Er.Rep, +two: Nat, +r: Bool, +z: Mm.Buffers, +e: U32, +ee: {Sa.Rep.epoch(q) == e : U32}, +fr: {Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, +no: {Sa.Rep.offers(q) == 0 : U32}, h: Said(q, two, r, z)) -> N.Board.quiet(z, two, Me.Bit(r), e, 0n):
  match h:
    case (_, (_, hd)):
      %ee : N.Board.quiet(z, two, Me.Bit(r), _, 0n)
      Sa.quiet(q, 0n, two, z, r, False{}, fr, no, hd)

# no offer among none
def no.offer(r: Er.Rep, h: Sh.Gives(Sh.Rep.sees(r), Nil{})) -> {Sa.Rep.offers(r) == 0 : U32}:
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{+ids, Tuple{Tuple{+ho, _}, Tuple{+ys, +e}}}:
      Equal.trans(U32, Y.Offers(w, Y.Skip(w, k, rp), rp, sp), U32.from_nat(List.length(&2, Nat, ids)), 0, ho, Equal.cong(Nat, U32, x => U32.from_nat(x), List.length(&2, Nat, ids), 0n, Bo.start.none(ids, ys, e)))

def quiet.fine(+q: Er.Rep, +two: Nat, +r: Bool, +z: Mm.Buffers, +e: U32, +ee: {Sa.Rep.epoch(q) == e : U32}, +sa: Said(q, two, r, z), h: Ta.Fine(Sh.Rep.sees(q), Nil{})) -> N.Board.quiet(z, two, Me.Bit(r), e, 0n):
  match h:
    case (a, +b):
      quiet.of(q, two, r, z, e, ee, b, no.offer(q, a), sa)

# In a stop, and after it
# -----------------------

def halts.none(+g: N.Prog, +q0: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at(g, q0, c, ck, v)) -> Gc.And(S.Link.is(v, N.Prog.two(g), G.At.park(), 0), N.Offers.none(N.Prog.two(g), v)):
  match h:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, ((_, (_, (p, (a, (b, _))))), _)))))))))):
      (p, Sh.none.of(0n, v, N.Prog.two(g), {==}, a, b))

def halts.fine(+q: Er.Rep, +two: Nat, +v: Mm.Buffers, h: Gc.And(S.Link.is(v, two, G.At.park(), 0), N.Offers.none(two, v)), s: Gc.And(Sh.Has(v, two, Sh.Rep.sees(q)), Sh.Place(0n, v, two, Sh.Rep.sees(q)))) -> Ta.Fine(Sh.Rep.sees(q), Nil{}):
  match h s:
    case Tuple{p, no} Tuple{a, b}:
      (Sh.gives.none(Sh.Rep.sees(q), v, two, Nil{}, a, no), Sh.root.free(0n, v, two, Sh.Rep.sees(q), b, {==}, p))

def halted(+g: N.Prog, +q0: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +q: Er.Rep, +yb: Mm.Buffers, see: Sh.All.see(0n, N.Prog.two(g), yb, Sh.Rep.sees(q)), h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(yb, 0n, N.Prog.two(g), v), N.Halts.at(g, q0, c, ck, v)))) -> Ta.Fine(Sh.Rep.sees(q), Nil{}):
  match h:
    case (+v, (vw, a)):
      halts.fine(q, N.Prog.two(g), v, halts.none(g, q0, c, ck, v, a), see(v)(vw))

def whole(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, h: Knows(q, en, jo, rd, two, r, yb, cs, z)) -> M.Whole(yb, 1):
  match h:
    case ((_, (w, _)), _):
      w

# the program is back at its checkpoint
def back(+g: N.Prog, +q0: Ss.Fix, +e: U32, +c: Ss.Call, +q: Er.Rep, +yb: Mm.Buffers, +wo: M.Whole(yb, 1), see: Sh.All.see(0n, N.Prog.two(g), yb, Sh.Rep.sees(q)), h: N.Root.back(g, q0, e, c, yb)) -> Ta.Fine(Sh.Rep.sees(q), Nil{}):
  match h:
    case (+m, (+x, ((((_, (re, _)), _), (_, a)), _))):
      +ks = {S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]} : S.Cells}
      Sh.runs.at(g, e, 0n, None{}, c, Nil{}, Nil{}, ks, yb, Sh.Rep.sees(q), Id.notes.some(N.Prog.layout(g), yb, ks, wo, re), see, {==}, a)

# The epoch that it writes
# ------------------------

def epoch.at(+q: Er.Rep, +two: Nat, +yb: Mm.Buffers, +e: U32, +sm: Sw.Small(two), +a: S.Link.is(yb, two, G.At.epoch(), e), +v: Mm.Buffers, +vw: S.View.of(yb, 0n, two, v), s: Gc.And(Sh.Has(v, two, Sh.Rep.sees(q)), Sh.Place(0n, v, two, Sh.Rep.sees(q)))) -> {Sa.Rep.epoch(q) == e : U32}:
  match s:
    case (+h, _):
      Ot.epoch.of(q, v, two, e, h, link.in(yb, two, v, 47n, e, sm, {==}, vw, a))

def epoch.of(+q: Er.Rep, +two: Nat, +yb: Mm.Buffers, +e: U32, +sm: Sw.Small(two), +a: S.Link.is(yb, two, G.At.epoch(), e), see: Sh.All.see(0n, two, yb, Sh.Rep.sees(q)), vs: View(two, yb)) -> {Sa.Rep.epoch(q) == e : U32}:
  match vs:
    case (+v, +vw):
      epoch.at(q, two, yb, e, sm, a, v, vw, see(v)(vw))

# its own board and its entries
def no.pages(q: Er.Rep, me: {La.Rep.me(q) == 0 : U32}) -> {Sa.Rep.pages(q) == 0 : U32}:
  match q me:
    case Er.Rep{+b, +me0, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} me:
      %Equal.sym(U32, me0, 0, me) : {Y.Pages(_, Y.Rec(w, 11n), ep, old, lo) == 0 : U32}
      {==}

def Nothing(+two: Nat, +yb: Mm.Buffers, +ts: Sh.Tasks()) -> Data:
  Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n)), Ld.Zero(yb, two))

def resting(+q: Er.Rep, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +ts: Sh.Tasks(), +sm: Sw.Small(two), +vw: S.View.of(yb, 0n, two, v), h: Nothing(two, yb, ts)) -> Ld.Rests(q, 0n, two, v, ts):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{a, Tuple{b, c}}}:
      Inr{Inr{(link.in(yb, two, v, 17n, 0, sm, {==}, vw, a), (link.in(yb, two, v, 44n, 0, sm, {==}, vw, b), link.in(yb, two, v, 45n, 0, sm, {==}, vw, c)))}}

def lined.of(+q: Er.Rep, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ts: Sh.Tasks(), +e: U32, +sm: Sw.Small(two), +eb: {Er.Rep.bank(q) == Bool.not(r) : Bool}, +me: {La.Rep.me(q) == 0 : U32}, +al: Sa.After(q, 0n, two, cs), +mv: On.Moves(0n, two, Bool.not(Bool.not(r)), cs, z), +an: St.Ended(0n, r, two, yb, z), +ee: {Sa.Rep.epoch(q) == e : U32}, see: Sh.All.see(0n, two, yb, Sh.Rep.sees(q)), t: Sh.Tells(Sh.Rep.sees(q), ts, 0n), re: Nothing(two, yb, ts), vs: View(two, yb), sa: Said(q, two, r, z)) -> N.Lined(z, two, Me.Bit(r), e, 0n):
  match vs sa:
    case Tuple{+v, +vw} Tuple{_, Tuple{+hq, hd}}:
      Ld.lined(q, 0n, two, ts, e, False{}, r, yb, cs, z, v, {==}, sm, eb, ee, hq, Inr{no.pages(q, me)}, al, mv, an, vw, K.p2.fst(Sh.Has(v, two, Sh.Rep.sees(q)), Sh.Place(0n, v, two, Sh.Rep.sees(q)), see(v)(vw)), t, resting(q, two, yb, v, ts, sm, vw, re), hd)

def lined(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ts: Sh.Tasks(), +e: U32, +kn: Knows(q, en, jo, rd, two, r, yb, cs, z), +vs: View(two, yb), +an: St.Ended(0n, r, two, yb, z), +ee: {Sa.Rep.epoch(q) == e : U32}, t: Sh.Tells(Sh.Rep.sees(q), ts, 0n), re: Nothing(two, yb, ts), h: Knows(q, en, jo, rd, two, r, yb, cs, z)) -> N.Lined(z, two, Me.Bit(r), e, 0n):
  match h:
    case ((+sm, (_, +eb)), ((_, (+me, _)), (+al, +mv))):
      lined.of(q, two, r, yb, cs, z, ts, e, sm, eb, me, al, mv, an, ee, see(q, en, jo, rd, two, r, yb, cs, z, kn), t, re, vs, said(q, en, jo, rd, two, r, yb, cs, z, kn))

def idle.zero(+g: N.Prog, +ts: Sh.Tasks(), +ks: S.Cells, +yb: Mm.Buffers, h: N.Root.idle(g, ts, ks, yb)) -> Nothing(N.Prog.two(g), yb, ts):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{x, _}}:
      Inr{x}

# While the program runs
# ----------------------

def tells.root(+g: N.Prog, +q: Er.Rep, +ts: Sh.Tasks(), +ks: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +n: {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}, see: Sh.All.see(0n, N.Prog.two(g), yb, Sh.Rep.sees(q)), vs: View(N.Prog.two(g), yb), h: N.Root.idle(g, ts, ks, yb)) -> Sh.Tells(Sh.Rep.sees(q), ts, 0n):
  match vs h:
    case _ Inl{h}:
      K.ft(Sh.Tells(Sh.Rep.sees(q), ts, 0n), Equal.trans(Bool, True{}, S.Nats.has(S.Tasks.lanes(ts), 0n), False{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 0n), True{}, h), n))
    case Tuple{+v, +vw} Inr{Tuple{Tuple{_, Tuple{+a, +b}}, _}}:
      On.idle.tells(Sh.Rep.sees(q), ts, 0n, v, N.Prog.two(g), n, none.in(yb, N.Prog.two(g), v, sm, vw, Sh.none.of(0n, yb, N.Prog.two(g), {==}, a, b)), see(v)(vw))

def tells.if(b: Bool, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +q: Er.Rep, +ts: Sh.Tasks(), +said: Le.Ids(), +ks: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +eb: {S.Nats.has(S.Tasks.lanes(ts), 0n) == b : Bool}, +so: Id.Notes.some(N.Cells.notes(ks)), see: Sh.All.see(0n, N.Prog.two(g), yb, Sh.Rep.sees(q)), vs: View(N.Prog.two(g), yb), ro: Ta.Roots(ts), a: N.Tasks.now(ts, N.Turn{g, q0, s, r0, e, w}, 1n, said, ks, yb), h: N.Root.idle(g, ts, ks, yb)) ->
    Sh.Tells(Sh.Rep.sees(q), ts, 0n):
  match b:
    case True{}:
      Ta.lead.tells(Sh.Rep.sees(q), ts, 0n, Ta.tasks(ts, g, q0, s, r0, e, w, 0n, said, ks, yb, Sh.Rep.sees(q), so, see, ro, a, eb))
    case False{}:
      tells.root(g, q, ts, ks, yb, sm, eb, see, vs, h)

# the program is alone, and offers nothing
def alone(ts: Sh.Tasks(), h: S.Tasks.are_one(ts)) -> {S.Tasks.offers(ts, 0n) == Nil{} : Le.Ids()}:
  match ts h:
    case Con{S.Task{None{}, S.Hand.runs{0n}, _, Nil{}}, Nil{}} _:
      {==}
    case Con{S.Task{None{}, S.Hand.runs{1n+_}, _, Nil{}}, Nil{}} _:
      {==}
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, Nil{}}, Nil{}} _:
      {==}
    case Con{S.Task{None{}, S.Hand.parks{}, _, Nil{}}, Nil{}} _:
      {==}
    case Con{S.Task{None{}, S.Hand.left{}, _, Nil{}}, Nil{}} _:
      {==}
    case Nil{} _:
      {==}
    case Con{S.Task{Some{+o}, +x, +p, +es}, +rest} h:
      Empty.absurd({S.Tasks.offers(Con{S.Task{Some{o}, x, p, es}, rest}, 0n) == Nil{} : Le.Ids()}, h)
    case Con{S.Task{None{}, +x, +p, Con{+f, +es}}, +rest} h:
      Empty.absurd({S.Tasks.offers(Con{S.Task{None{}, x, p, Con{f, es}}, rest}, 0n) == Nil{} : Le.Ids()}, h)
    case Con{S.Task{None{}, +x, +p, Nil{}}, Con{+u, +rest}} h:
      Empty.absurd({S.Tasks.offers(Con{S.Task{None{}, x, p, Nil{}}, Con{u, rest}}, 0n) == Nil{} : Le.Ids()}, h)

def quiet.on(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +q: Er.Rep, +ts: Sh.Tasks(), +ids: Le.Ids(), +ks: S.Cells, +yb: Mm.Buffers, +z: Mm.Buffers, +m: U32, +ee: {Sa.Rep.epoch(q) == e : U32}, +sa: Said(q, N.Prog.two(g), r, z), +so: Id.Notes.some(N.Cells.notes(ks)), see: Sh.All.see(0n, N.Prog.two(g), yb, Sh.Rep.sees(q)), ro: Ta.Roots(ts), a: N.Tasks.now(ts, N.Turn{g, q0, s, Me.Bit(r), e, w}, 1n, ids, ks, yb), h: N.Mode.now(yb, N.Prog.two(g), Me.Bit(r), e, ts, l, m)) -> Gc.Alt(On.Many(m), N.Board.quiet(z, N.Prog.two(g), Me.Bit(r), e, 0n)):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{Tuple{+x, +y}, _}}:
      Inr{quiet.fine(q, N.Prog.two(g), r, z, e, ee, sa, (%alone(ts, x) : Ta.Fine(Sh.Rep.sees(q), _); Ta.tasks(ts, g, q0, s, Me.Bit(r), e, w, 0n, ids, ks, yb, Sh.Rep.sees(q), so, see, ro, a, y)))}

# the parts of Tells.on that speak of the board
def Tells.board(+g: N.Prog, +r: Bool, +e: U32, +ts: Sh.Tasks(), +z: Mm.Buffers, +m: U32) -> Data:
  Gc.And(N.Board.now(z, N.Prog.two(g), Me.Bit(r), e, ts, 0n), Gc.And(Gc.Alt(On.Many(m), N.Board.quiet(z, N.Prog.two(g), Me.Bit(r), e, 0n)), N.Lined(z, N.Prog.two(g), Me.Bit(r), e, 0n)))

def small(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, h: Knows(q, en, jo, rd, two, r, yb, cs, z)) -> Sw.Small(two):
  match h:
    case ((a, _), _):
      a

def on.of(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +kn: Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +vs: View(N.Prog.two(g), yb), +an: St.Ended(0n, r, N.Prog.two(g), yb, z), +ee: {Sa.Rep.epoch(q) == e : U32}, +mo: N.Mode.now(yb, N.Prog.two(g), Me.Bit(r), e, N.All.tasks(a), l, m), +ri: N.Root.idle(g, N.All.tasks(a), ks, yb),
  h: On.Parts(N.Turn{g, q0, s, Me.Bit(r), e, w}, g, e, 1n, a, N.All.tasks(a), ks, yb, p, k, c)) -> Tells.board(g, r, e, N.All.tasks(a), z, m):
  match h:
    case (+re, (+ro, (+ta, _))):
      +two = {N.Prog.two(g) : Nat}
      +ts = {N.All.tasks(a) : Sh.Tasks()}
      +ids = {S.Said.ids(N.All.said(a)) : Le.Ids()}
      +so = {Id.notes.some(N.Prog.layout(g), yb, ks, whole(q, en, jo, rd, two, r, yb, cs, z, kn), re) : Id.Notes.some(N.Cells.notes(ks))}
      +tl = {tells.if(S.Nats.has(S.Tasks.lanes(ts), 0n), g, q0, s, Me.Bit(r), e, w, q, ts, ids, ks, yb, small(q, en, jo, rd, two, r, yb, cs, z, kn), {==}, so, see(q, en, jo, rd, two, r, yb, cs, z, kn), vs, ro, ta, ri) : Sh.Tells(Sh.Rep.sees(q), ts, 0n)}
      (board(q, en, jo, rd, two, r, yb, cs, z, ts, e, ee, tl, kn),
        (quiet.on(g, q0, s, r, e, w, l, q, ts, ids, ks, yb, z, m, ee, said(q, en, jo, rd, two, r, yb, cs, z, kn), so, see(q, en, jo, rd, two, r, yb, cs, z, kn), ro, ta, mo), lined(q, en, jo, rd, two, r, yb, cs, z, ts, e, kn, vs, an, ee, tl, idle.zero(g, ts, ks, yb, ri), kn)))

# LEMMA
def on.epoch(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ks: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +kn: Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +vs: View(N.Prog.two(g), yb), +an: St.Ended(0n, r, N.Prog.two(g), yb, z), h: L.Body(N.Turn{g, q0, s, Me.Bit(r), e, w}, 0n, a, ks, yb, m, p, k, c)) -> Tells.board(g, r, e, N.All.tasks(a), z, m):
  match h:
    case (ot, (_, ((+mo, _), (_, (((+ep, _), (+ri, _)), _))))):
      on.of(g, q0, s, r, e, w, 0n, q, en, jo, rd, a, yb, cs, z, ks, m, p, k, c, kn, vs, an, epoch.of(q, N.Prog.two(g), yb, e, small(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z, kn), ep, see(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z, kn), vs), mo, ri, On.parts(g, q0, s, Me.Bit(r), e, w, 1n, a, N.All.tasks(a), ks, yb, p, k, c, ot))

# When it begins a new epoch
# --------------------------

def new.fine(+g: N.Prog, +q0: Ss.Fix, +e: U32, +a: S.All, +q: Er.Rep, +yb: Mm.Buffers, +wo: M.Whole(yb, 1), see: Sh.All.see(0n, N.Prog.two(g), yb, Sh.Rep.sees(q)), h: L.Root.new(g, q0, e, a, yb)) -> Ta.Fine(Sh.Rep.sees(q), Nil{}):
  match h:
    case Inl{Tuple{+c, Tuple{_, Tuple{x, _}}}}:
      halted(g, q0, c, N.All.check(a), q, yb, see, x)
    case Inr{Tuple{+c, Tuple{_, Tuple{_, Tuple{x, _}}}}}:
      back(g, q0, U32.inc(e), c, q, yb, wo, see, x)

# LEMMA
def off.epoch(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +w0: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +kn: Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +vs: View(N.Prog.two(g), yb), h: L.Open.off(N.Turn{g, q0, s, Me.Bit(r), e, w}, 0n, w0, a, yb)) -> N.Board.quiet(z, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n):
  match h:
    case (+ks, (+p, (+k, (+c, (_, (_, (ne, ((+ep, _), _)))))))):
      +two = {N.Prog.two(g) : Nat}
      quiet.fine(q, two, r, z, U32.inc(e), epoch.of(q, two, yb, U32.inc(e), small(q, en, jo, rd, two, r, yb, cs, z, kn), ep, see(q, en, jo, rd, two, r, yb, cs, z, kn), vs), said(q, en, jo, rd, two, r, yb, cs, z, kn), new.fine(g, q0, e, a, q, yb, whole(q, en, jo, rd, two, r, yb, cs, z, kn), see(q, en, jo, rd, two, r, yb, cs, z, kn), Sd.lane(None{}, g, q0, e, a, ks, yb, ne)))

# LEMMA. The epoch is a link of yb here
def off.back(+g: N.Prog, +q0: Ss.Fix, +r: Bool, +e: U32, +c: Ss.Call, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +kn: Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +vs: View(N.Prog.two(g), yb), +ep: S.Link.is(yb, N.Prog.two(g), G.At.epoch(), e), +an: St.Ended(0n, r, N.Prog.two(g), yb, z), h: N.Root.back(g, q0, e, c, yb)) -> Gc.And(N.Board.now(z, N.Prog.two(g), Me.Bit(r), e, N.All.tasks(N.Alone(c, None{})), 0n), N.Lined(z, N.Prog.two(g), Me.Bit(r), e, 0n)):
  +two = {N.Prog.two(g) : Nat}
  +ts = {N.All.tasks(N.Alone(c, None{})) : Sh.Tasks()}
  +ee = {epoch.of(q, two, yb, e, small(q, en, jo, rd, two, r, yb, cs, z, kn), ep, see(q, en, jo, rd, two, r, yb, cs, z, kn), vs) : {Sa.Rep.epoch(q) == e : U32}}
  +tl = {Ta.lead.tells(Sh.Rep.sees(q), ts, 0n, back(g, q0, e, c, q, yb, whole(q, en, jo, rd, two, r, yb, cs, z, kn), see(q, en, jo, rd, two, r, yb, cs, z, kn), h)) : Sh.Tells(Sh.Rep.sees(q), ts, 0n)}
  (board(q, en, jo, rd, two, r, yb, cs, z, ts, e, ee, tl, kn), lined(q, en, jo, rd, two, r, yb, cs, z, ts, e, kn, vs, an, ee, tl, Inl{{==}}, kn))

# LEMMA
def in.stop(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +w0: Nat, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +kn: Knows(q, en, jo, rd, N.Prog.two(g), r, yb, cs, z), +vs: View(N.Prog.two(g), yb), h: L.Open.stop(N.Turn{g, q0, s, Me.Bit(r), e, w}, 0n, w0, a, yb)) -> N.Board.quiet(z, N.Prog.two(g), Me.Bit(r), e, 0n):
  match h:
    case ((+c, (+ck, (_, x))), (_, (_, ((+ep, _), _)))):
      +two = {N.Prog.two(g) : Nat}
      quiet.fine(q, two, r, z, e, epoch.of(q, two, yb, e, small(q, en, jo, rd, two, r, yb, cs, z, kn), ep, see(q, en, jo, rd, two, r, yb, cs, z, kn), vs), said(q, en, jo, rd, two, r, yb, cs, z, kn), halted(g, q0, c, ck, q, yb, see(q, en, jo, rd, two, r, yb, cs, z, kn), x))

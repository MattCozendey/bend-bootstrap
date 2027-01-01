# The records that the pass of a leaving first lane reads
# ======================================================
#
# own: its work. id: the record that the lane waits for. rec: the one that the program waits for. id is none of the other two, for the ids that are waited for are all different.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/leave_end_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_leave_end.bend as Ld
import ./lanes_away_look.bend as Al
import ./lanes_away_needs.bend as Ne
import ./lanes_away_opened.bend as Ao
import ./lanes_away_state.bend as Ap
import ./lanes_away_turns.bend as At
import ./lanes_away_words.bend as Aw
import ./lanes_bridge.bend as Br
import ./lanes_gone_none.bend as Gn
import ./lanes_left_given.bend as Lg
import ./lanes_left_outcome.bend as Lo
import ./lanes_left_reads.bend as Lrd
import ./lanes_left_records.bend as Re
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb

def Xs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Ts() -> Data:
  List<&2, S.Task>

# The record of the program is another one
# ----------------------------------------

def Is.parks(t: S.Task) -> Bool:
  match t:
    case S.Task{_, S.Hand.parks{}, _, _}:
      True{}
    case _:
      False{}

def neq(c: Bool, +a: Nat, +b: Nat, +ys: List<&2, Nat>, +e: {Nat.is_eq(a, b) == c : Bool}, +h: {S.Nats.has(ys, a) == True{} : Bool}, +g: {S.Nats.has(ys, b) == False{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match c e:
    case True{} +e:
      K.ff({Nat.is_eq(a, b) == False{} : Bool}, Equal.trans(Bool, False{}, S.Nats.has(ys, b), True{}, Equal.sym(Bool, S.Nats.has(ys, b), False{}, g), (%K.eq.nat(a, b, e) : {S.Nats.has(ys, _) == True{} : Bool}; h)))
    case False{} +e:
      e

def other(+rec: Nat, +es0: Es(), +rest: Ts(), +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +on: S.Yes(S.Nats.once(Con{rec, List.append(&2, Nat, S.Entries.ids(es0), S.Tasks.wants(rest))})), +i: N.Task.in(rest, S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es})) -> {Nat.is_eq(id, rec) == False{} : Bool}:
  +ys = List.append(&2, Nat, S.Entries.ids(es0), S.Tasks.wants(rest))
  neq(Nat.is_eq(id, rec), id, rec, ys, {==}, Tb.has.right(S.Entries.ids(es0), S.Tasks.wants(rest), id, Re.wants(rest, own, S.Hand.leaves{0n}, id, o, qn, fs, es, i)), K.not.t(S.Nats.has(ys, rec), K.and.l(Bool.not(S.Nats.has(ys, rec)), S.Nats.once(ys), on)))

# the record that the program waits for. id: the one of the lane
def Program(+ts: Ts(), +us: Mm.Buffers, +two: Nat, +id: Nat) -> Data:
  Hp.Ex(Nat, rec => Gc.And(Gc.And({S.Nats.has(S.Tasks.wants(ts), rec) == True{} : Bool}, S.Link.is(us, two, G.At.wait(), S.Bytes(rec))), {Nat.is_eq(id, rec) == False{} : Bool}))

def program.in(+rec: Nat, +o0: S.Offer, +r0: Nc.Beside, +f0: S.Frames(), +es0: Es(), +rest: Ts(), +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +on: S.Yes(S.Nats.once(S.Tasks.wants(Con{Ap.Root(S.Point.waits{rec, o0, r0, f0}, es0), rest}))), h: N.Task.in(Con{Ap.Root(S.Point.waits{rec, o0, r0, f0}, es0), rest}, S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es})) -> {Nat.is_eq(id, rec) == False{} : Bool}:
  match h:
    case Inl{+x}:
      K.ft({Nat.is_eq(id, rec) == False{} : Bool}, Equal.cong(S.Task, Bool, t => Is.parks(t), Ap.Root(S.Point.waits{rec, o0, r0, f0}, es0), S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}, x))
    case Inr{+x}:
      other(rec, es0, rest, own, id, o, qn, fs, es, on, x)

def program.at(+g: N.Prog, +said: List<&2, Nat>, +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ts: Ts(), p: S.Point, +es0: Es(), +rest: Ts(), +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +e: {ts == Con{Ap.Root(p, es0), rest} : Ts()}, +on: S.Yes(S.Nats.once(S.Tasks.wants(ts))), +ti: N.Task.in(ts, S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), h: N.Task.parks(g, said, cs, us, Ap.Root(p, es0))) -> Program(ts, us, N.Prog.two(g), id):
  match p e h:
    case S.Point.waits{+rec, +o0, +r0, +f0} +e Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+s, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+lw, _}, _}}}}}}}}}}}}}}:
      (rec, (((%Equal.sym(Ts(), ts, Con{Ap.Root(S.Point.waits{rec, o0, r0, f0}, es0), rest}, e) : {S.Nats.has(S.Tasks.wants(_), rec) == True{} : Bool}; Re.here(rec, List.append(&2, Nat, S.Entries.ids(es0), S.Tasks.wants(rest)))),
        Aw.seen(N.Prog.two(g), us, v, 120n, G.At.wait(), S.Bytes(rec), sm, vw, {==}, lw)), program.in(rec, o0, r0, f0, es0, rest, own, id, o, qn, fs, es, (%e : S.Yes(S.Nats.once(S.Tasks.wants(_))); on), (%e : N.Task.in(_, S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}); ti))))
    case S.Point.call{_} _ h:
      Empty.absurd(Program(ts, us, N.Prog.two(g), id), h)

def program(+g: N.Prog, +said: List<&2, Nat>, +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ts: Ts(), +m: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +on: S.Yes(S.Nats.once(S.Tasks.wants(ts))), +ti: N.Task.in(ts, S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), h: Ap.Heads(ts, g, said, cs, us, m)) -> Program(ts, us, N.Prog.two(g), id):
  match h:
    case Tuple{+p, Tuple{+es0, Tuple{+rest, Tuple{+e0, Tuple{+a, _}}}}}:
      program.at(g, said, cs, us, sm, ts, p, es0, rest, own, id, o, qn, fs, es, e0, on, ti, a)

# The records, as areas
# ---------------------

# own: its work, id: the record of the lane, rec: the one of the program
def Apart(+two: Nat, +own: Nat, +id: Nat, +rec: Nat) -> Data:
  Gc.And(Gc.And(A.Area.fits(Nr.Rec(own)), A.Area.fits(Nr.Rec(rec))), Gc.And(Ne.Kin(two, own, rec), Gc.And(Ld.Fine(two, id, rec), Ld.Fine(two, id, own))))

def fine(+y: Rt.Layout, +cl: S.Cells, +two: Nat, +a: Nat, +c: Nat, +sm: Sw.Small(two), +e: {Nat.is_eq(a, c) == False{} : Bool}, +cf: S.Cells.fine(y, cl), +sa: Gc.Spots.has(N.Cells.notes(cl), a, S.Record.words()), +sc: Gc.Spots.has(N.Cells.notes(cl), c, S.Record.words()), +fa: A.Area.fits(Nr.Rec(a)), +fc: A.Area.fits(Nr.Rec(c))) -> Ld.Fine(two, a, c):
  Ne.four(two, a, c, Ln.fine(two, sm), fa, fc, Nr.apart(y, cl, a, c, e, cf, sa, sc))

def apart(+y: Rt.Layout, +cl: S.Cells, +us: Mm.Buffers, +two: Nat, +own: Nat, +id: Nat, +rec: Nat, +sm: Sw.Small(two), +wh: M.Whole(us, 1), +re: N.Cells.real(y, us, cl), +cf: S.Cells.fine(y, cl), +e1: {Nat.is_eq(own, id) == False{} : Bool}, +e2: {Nat.is_eq(id, rec) == False{} : Bool}, +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +si: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +sr: Gc.Spots.has(N.Cells.notes(cl), rec, S.Record.words())) -> Apart(two, own, id, rec):
  +fo = {Nr.fits(y, cl, us, own, re, wh, so) : A.Area.fits(Nr.Rec(own))}
  +fi = {Nr.fits(y, cl, us, id, re, wh, si) : A.Area.fits(Nr.Rec(id))}
  +fr = {Nr.fits(y, cl, us, rec, re, wh, sr) : A.Area.fits(Nr.Rec(rec))}
  ((fo, fr), (Ne.kin.if(Nat.is_eq(own, rec), y, cl, two, own, rec, {==}, sm, cf, so, sr, fo, fr), (fine(y, cl, two, id, rec, sm, e2, cf, si, sr, fi, fr), fine(y, cl, two, id, own, sm, Lrd.turned(own, id, e1), cf, si, so, fi, fo))))

# What the two records and the look say
# -------------------------------------

def Look.of(+two: Nat, +b: Bool, +pk: U32, +rec: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, idle => Hp.Ex(U32, solo => Al.Look(two, bs, b, rec, x, idle, solo, pk))))

def look.of(+two: Nat, +b: Bool, +pk: U32, +rec: Nat, +bs: Mm.Buffers, +f: A.Area.fits(Nr.Rec(rec)), +lw: S.Link.is(bs, two, G.At.wait(), S.Bytes(rec)), +lp: S.Link.is(bs, two, G.At.park(), pk), n: Al.Says(bs, rec, b), i: Lg.Known(two, bs, G.At.idle()), s: Lg.Known(two, bs, G.At.solo())) -> Look.of(two, b, pk, rec, bs):
  match n i s:
    case Tuple{+x, +nx} Tuple{+idle, +li} Tuple{+solo, +ls}:
      (x, (idle, (solo, ((f, nx), ((lw, li), (ls, lp))))))

# the words of its record, for some values
def Hears(+bs: Mm.Buffers, +id: Nat, +b: Bool) -> Data:
  Hp.Ex(Y.Heard, h => Hp.Ex(U32, y => Hp.Ex(Bool, lf => Hp.Ex(U32, t => Ld.Record(bs, id, b, Y.Heard.word(h), y, lf, t)))))

def heard.bit(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +d: U32, +id: Nat, +wh: M.Whole(us, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +wa: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d)) -> Lo.Heard(us, id, Ao.Reads(Me.Bit(c))):
  %Al.turn(c) : Lo.Heard(us, id, _)
  Re.heard(i, g, q, s, c, e, w, 0n, a, N.All.tasks(a), cl, us, p, k, d, id, wh, sp, wa, ot)

def heard(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +c: Bool, +ec: {r == Me.Bit(c) : U32}, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +d: U32, +id: Nat, +wh: M.Whole(us, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +wa: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, +ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d)) -> Lo.Heard(us, id, Ao.Reads(r)):
  %Equal.sym(U32, r, Me.Bit(c), ec) : Lo.Heard(us, id, Ao.Reads(_))
  heard.bit(i, g, q, s, c, e, w, a, cl, us, p, k, d, id, wh, sp, wa, (%ec : N.Others.now.far(i, N.Turn{g, q, s, _, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d); ot))

def hears(+two: Nat, +us: Mm.Buffers, +bs: Mm.Buffers, +id: Nat, +b: Bool, +wr: Aw.Wrote(two, bs, us), h: Lo.Heard(us, id, b), f: Lrd.Flags(us, id, b)) -> Hears(bs, id, b):
  match h f:
    case Tuple{Tuple{+h, +a}, Tuple{+y, +c}} Tuple{+lf, Tuple{+t, Tuple{+d, +e}}}:
      (h, (y, (lf, (t, ((Al.note(us, bs, two, id, U32.add(2, Me.Bit(b)), Y.Heard.word(h), wr, a), Al.note(us, bs, two, id, U32.add(2, Me.Bit(Bool.not(b))), y, wr, c)), (Al.note(us, bs, two, id, U32.add(6, Me.Bit(b)), Me.Bit(lf), wr, d), Al.note(us, bs, two, id, U32.add(6, Me.Bit(Bool.not(b))), t, wr, e)))))))

# All that the state says of the two records, in the memory of the pass
def Reads(+two: Nat, +b: Bool, +pk: U32, +own: Nat, +id: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, rec => Gc.And(Gc.And(Apart(two, own, id, rec), Look.of(two, b, pk, rec, bs)), Hears(bs, id, b)))

def reads.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +bs: Mm.Buffers, +p: U32, +k: U32, +d: U32, +pk: U32, +own: Nat, +id: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +r2: S.Yes(U32.is_lt(r, 2)), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), own) == True{} : Bool}, +wi: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, +ne: {Nat.is_eq(own, id) == False{} : Bool}, +fl: Lrd.Flags(us, id, Ao.Reads(r)),
    +ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d), h: Program(N.All.tasks(a), us, N.Prog.two(g), id)) -> Reads(N.Prog.two(g), Ao.Reads(r), pk, own, id, bs):
  match h:
    case Tuple{+rec, Tuple{Tuple{+wa, +lw}, +e2}}:
      +two = N.Prog.two(g)
      +y = N.Prog.layout(g)
      +wh = {Al.size(us, bs, two, w, wr, gv) : M.Whole(us, 1)}
      +sr = {Al.spot(i, g, q, s, r, e, w, a, N.All.tasks(a), cl, us, p, k, d, rec, wa, ot) : Gc.And(Gc.Spots.has(N.Cells.notes(cl), rec, S.Record.words()), N.Cells.real(y, us, cl))}
      +si = {Al.spot(i, g, q, s, r, e, w, a, N.All.tasks(a), cl, us, p, k, d, id, wi, ot) : Gc.And(Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), N.Cells.real(y, us, cl))}
      +so = {Ne.own.spot(i, g, q, s, r, e, w, a, cl, us, p, k, d, own, ow, ot) : Gc.And(S.Cells.fine(y, cl), Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()))}
      +r1 = {K.p2.fst(Gc.Spots.has(N.Cells.notes(cl), rec, S.Record.words()), N.Cells.real(y, us, cl), sr) : Gc.Spots.has(N.Cells.notes(cl), rec, S.Record.words())}
      +re = {K.p2.snd(Gc.Spots.has(N.Cells.notes(cl), rec, S.Record.words()), N.Cells.real(y, us, cl), sr) : N.Cells.real(y, us, cl)}
      +i1 = {K.p2.fst(Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), N.Cells.real(y, us, cl), si) : Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words())}
      +ec = {Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, r2)) : {r == Me.Bit(U32.is_eq(r, 1)) : U32}}
      (rec, ((apart(y, cl, us, two, own, id, rec, sm, wh, re, K.p2.fst(S.Cells.fine(y, cl), Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), so), ne, e2, K.p2.snd(S.Cells.fine(y, cl), Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), so), i1, r1),
        look.of(two, Ao.Reads(r), pk, rec, bs, Nr.fits(y, cl, us, rec, re, wh, r1), Aw.link(two, bs, us, G.At.wait(), S.Bytes(rec), sm, {==}, wr, lw), lp, Al.moved(us, bs, two, rec, Ao.Reads(r), wr, Al.says(i, g, q, s, r, U32.is_eq(r, 1), ec, e, w, a, N.All.tasks(a), cl, us, p, k, d, rec, wh, r1, wa, ot)),
          Lg.link(two, w, bs, 121n, G.At.idle(), {==}, {==}, gv), Lg.link(two, w, bs, 122n, G.At.solo(), {==}, {==}, gv))),
        hears(two, us, bs, id, Ao.Reads(r), wr, heard(i, g, q, s, r, e, w, U32.is_eq(r, 1), ec, a, cl, us, p, k, d, id, wh, i1, wi, ot), fl)))

def once.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +d: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d)) -> S.Yes(S.Nats.once(S.Tasks.wants(N.All.tasks(a)))):
  match h:
    case Tuple{Tuple{_, Tuple{_, +o}}, _}:
      Gn.wants(a, o)

# LEMMA
def reads(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +bs: Mm.Buffers, +pk: U32, +i1: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == True{} : Bool}, +ne: {Nat.is_eq(i1, id) == False{} : Bool}, +fl: Lrd.Flags(us, id, Ao.Reads(r)), +ti: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Reads(N.Prog.two(g), Ao.Reads(r), pk, i1, id, bs):
  match h:
    case Tuple{+cl, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+d, Tuple{+hd, Tuple{Tuple{+ot, _}, Tuple{_, Tuple{+r2, _}}}}}}}}}:
      reads.of(i, g, q, s, r, e, w, a, cl, us, bs, p, k, d, pk, i1, id, gv, sm, wr, r2, lp, ow, Re.wants(N.All.tasks(a), own, S.Hand.leaves{0n}, id, o, qn, fs, es, ti), ne, fl, ot,
        program(g, S.Said.ids(N.All.said(a)), cl, us, sm, N.All.tasks(a), m, own, id, o, qn, fs, es, once.of(i, g, q, s, r, e, w, a, cl, us, p, k, d, ot), ti, hd))

# What the first lane reads when it looks whether its program may go on
# =====================================================================
#
# The program is parked, and waits for the record id (Root.parks of ./lanes_now.bend). Here: the links that the look reads, the word of the record in the bank of this dispatch, and that the record is a place of its own. All of it in bs, the buffers at the start of the pass.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ./lanes_away_opened.bend as Ao
import ./lanes_away_state.bend as Ap
import ./lanes_away_words.bend as Aw
import ./lanes_bridge.bend as Br
import ./lanes_end_law.bend as El
import ./lanes_left_given.bend as Lg
import ./lanes_left_outcome.bend as Lo
import ./lanes_left_records.bend as Re
import ./lanes_main.bend as M
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb

def Ids() -> Data:
  List<&2, Nat>

# x: what the record says in the bank b
def Look(+two: Nat, +bs: Mm.Buffers, +b: Bool, +id: Nat, +x: U32, +idle: U32, +solo: U32, +pk: U32) -> Data:
  Gc.And(Gc.And(A.Area.fits(Nr.Rec(id)), S.Note.is(bs, id, U32.add(2, Me.Bit(b)), x)), Gc.And(Gc.And(S.Link.is(bs, two, G.At.wait(), S.Bytes(id)), S.Link.is(bs, two, G.At.idle(), idle)), Gc.And(S.Link.is(bs, two, G.At.solo(), solo), S.Link.is(bs, two, G.At.park(), pk))))

def Looks(+two: Nat, +bs: Mm.Buffers, +b: Bool, +pk: U32) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(U32, x => Hp.Ex(U32, idle => Hp.Ex(U32, solo => Look(two, bs, b, id, x, idle, solo, pk)))))

# The task of the program
# -----------------------

# it waits for the record id
def Waits(+ts: Ap.Ts(), +us: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(Nat, id => Gc.And({S.Nats.has(S.Tasks.wants(ts), id) == True{} : Bool}, S.Link.is(us, two, G.At.wait(), S.Bytes(id))))

def waits.at(+g: N.Prog, +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ts: Ap.Ts(), p: S.Point, +es: Ap.Es(), +rest: Ap.Ts(), +e: {ts == Con{Ap.Root(p, es), rest} : Ap.Ts()}, h: N.Task.parks(g, said, cs, us, Ap.Root(p, es))) -> Waits(ts, us, N.Prog.two(g)):
  match p e h:
    case S.Point.waits{+id, +o, +r, +fs} +e Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+s, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+lw, _}, _}}}}}}}}}}}}}}:
      (id, ((%Equal.sym(Ap.Ts(), ts, Con{Ap.Root(S.Point.waits{id, o, r, fs}, es), rest}, e) : {S.Nats.has(S.Tasks.wants(_), id) == True{} : Bool}; Re.here(id, List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)))),
        Aw.seen(N.Prog.two(g), us, v, 120n, G.At.wait(), S.Bytes(id), sm, vw, {==}, lw)))
    case S.Point.call{_} _ h:
      Empty.absurd(Waits(ts, us, N.Prog.two(g)), h)

def waits(+g: N.Prog, +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ts: Ap.Ts(), +m: U32, h: Ap.Heads(ts, g, said, cs, us, m)) -> Waits(ts, us, N.Prog.two(g)):
  match h:
    case (+p, (+es, (+rest, (+e, (+a, _))))):
      waits.at(g, said, cs, us, sm, ts, p, es, rest, e, a)

# The record
# ----------

def spot(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +ts: Ap.Ts(), +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +c: U32, +id: Nat, +wa: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, ts, cl, us, p, k, c)) -> Gc.And(Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), N.Cells.real(N.Prog.layout(g), us, cl)):
  match ot:
    case Tuple{Tuple{Tuple{_, Tuple{+re, _}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, +no}, _}, _}}}}:
      (Nr.noted(N.Numbers(a), N.Cells.notes(cl), id, no, Tb.has.right(S.Tasks.owns(N.All.tasks(a)), List.append(&2, Nat, S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))), id, Tb.has.left(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), id, wa))), re)

def turn(c: Bool) -> {Bool.not(c) == Ao.Reads(Me.Bit(c)) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def Says(+us: Mm.Buffers, +id: Nat, +b: Bool) -> Data:
  Hp.Ex(U32, x => S.Note.is(us, id, U32.add(2, Me.Bit(b)), x))

def says.of(+us: Mm.Buffers, +id: Nat, +b: Bool, h: Lo.Heard(us, id, b)) -> Says(us, id, b):
  match h:
    case Tuple{Tuple{+z, +a}, _}:
      (Lt.Heard.word(z), a)

def says.bit(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +a: S.All, +ts: Ap.Ts(), +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +d: U32, +id: Nat, +wh: M.Whole(us, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +wa: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 0n, a, ts, cl, us, p, k, d)) -> Says(us, id, Ao.Reads(Me.Bit(c))):
  %turn(c) : Says(us, id, _)
  says.of(us, id, Bool.not(c), Re.heard(i, g, q, s, c, e, w, 0n, a, ts, cl, us, p, k, d, id, wh, sp, wa, ot))

def says(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +c: Bool, +ec: {r == Me.Bit(c) : U32}, +e: U32, +w: Nat, +a: S.All, +ts: Ap.Ts(), +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +d: U32, +id: Nat, +wh: M.Whole(us, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +wa: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, +ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, ts, cl, us, p, k, d)) -> Says(us, id, Ao.Reads(r)):
  %Equal.sym(U32, r, Me.Bit(c), ec) : Says(us, id, Ao.Reads(_))
  says.bit(i, g, q, s, c, e, w, a, ts, cl, us, p, k, d, id, wh, sp, wa, (%ec : N.Others.now.far(i, N.Turn{g, q, s, _, e, w}, 0n, a, ts, cl, us, p, k, d); ot))

# In the buffers of the pass
# --------------------------

def note(+us: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +id: Nat, +q: U32, +x: U32, +wr: Aw.Wrote(two, bs, us), h: S.Note.is(us, id, q, x)) -> S.Note.is(bs, id, q, x):
  Aw.read(two, bs, us, 1, U32.add(Ls.At(id), q), x, {==}, wr, h)

def size(+us: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +w: Nat, +wr: Aw.Wrote(two, bs, us), h: Lg.Given(two, w, bs)) -> M.Whole(us, 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+wh, _}}}}}:
      El.whole.move(1, bs, us, Aw.whole(two, bs, us, 1, {==}, wr), wh)

def put(+two: Nat, +bs: Mm.Buffers, +b: Bool, +pk: U32, +id: Nat, +lw: S.Link.is(bs, two, G.At.wait(), S.Bytes(id)), +lp: S.Link.is(bs, two, G.At.park(), pk), +f: A.Area.fits(Nr.Rec(id)), n: Says(bs, id, b), i: Lg.Known(two, bs, G.At.idle()), s: Lg.Known(two, bs, G.At.solo())) -> Looks(two, bs, b, pk):
  match n i s:
    case Tuple{+x, +nx} Tuple{+idle, +li} Tuple{+solo, +ls}:
      (id, (x, (idle, (solo, ((f, nx), ((lw, li), (ls, lp)))))))

def moved(+us: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +id: Nat, +b: Bool, +wr: Aw.Wrote(two, bs, us), h: Says(us, id, b)) -> Says(bs, id, b):
  match h:
    case Tuple{+x, +a}:
      (x, note(us, bs, two, id, U32.add(2, Me.Bit(b)), x, wr, a))

def from(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +bs: Mm.Buffers, +p: U32, +k: U32, +d: U32, +pk: U32, +id: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +r2: S.Yes(U32.is_lt(r, 2)), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +wa: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, +lw: S.Link.is(us, N.Prog.two(g), G.At.wait(), S.Bytes(id)), +ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d),
    h: Gc.And(Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), N.Cells.real(N.Prog.layout(g), us, cl))) -> Looks(N.Prog.two(g), bs, Ao.Reads(r), pk):
  match h:
    case (+sp, +re):
      +two = N.Prog.two(g)
      +wh = {size(us, bs, two, w, wr, gv) : M.Whole(us, 1)}
      put(two, bs, Ao.Reads(r), pk, id, Aw.link(two, bs, us, G.At.wait(), S.Bytes(id), sm, {==}, wr, lw), lp, Nr.fits(N.Prog.layout(g), cl, us, id, re, wh, sp),
        moved(us, bs, two, id, Ao.Reads(r), wr, says(i, g, q, s, r, U32.is_eq(r, 1), Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, r2)), e, w, a, N.All.tasks(a), cl, us, p, k, d, id, wh, sp, wa, ot)),
        Lg.link(two, w, bs, 121n, G.At.idle(), {==}, {==}, gv), Lg.link(two, w, bs, 122n, G.At.solo(), {==}, {==}, gv))

def wanted(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +bs: Mm.Buffers, +p: U32, +k: U32, +d: U32, +pk: U32, +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +r2: S.Yes(U32.is_lt(r, 2)), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d), h: Waits(N.All.tasks(a), us, N.Prog.two(g))) -> Looks(N.Prog.two(g), bs, Ao.Reads(r), pk):
  match h:
    case (+id, (+wa, +lw)):
      from(i, g, q, s, r, e, w, a, cl, us, bs, p, k, d, pk, id, gv, sm, wr, r2, lp, wa, lw, ot, spot(i, g, q, s, r, e, w, a, N.All.tasks(a), cl, us, p, k, d, id, wa, ot))

# LEMMA
def looks(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +bs: Mm.Buffers, +pk: U32, +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Looks(N.Prog.two(g), bs, Ao.Reads(r), pk):
  match h:
    case (+cl, (+m, (+p, (+k, (+d, (+hd, (Tuple{+ot, _}, (_, Tuple{+r2, _})))))))):
      wanted(i, g, q, s, r, e, w, a, cl, us, bs, p, k, d, pk, gv, sm, wr, r2, lp, ot, waits(g, S.Said.ids(N.All.said(a)), cl, us, sm, N.All.tasks(a), m, hd))

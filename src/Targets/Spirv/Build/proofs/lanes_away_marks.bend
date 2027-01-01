# What the marks of the first lane away leave, and the record of its work
# =======================================================================
#
# The marks are phases of its entries (Marks.places of ./lanes_owner_writes.bend). All that the second half of the work reads is as before (LEMMAS link, look, reg). The record of the own work is a place of its own, and has a word in
# each bank that says whether somebody needs the work (LEMMA record).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_look.bend as Al
import ./lanes_away_words.bend as Aw
import ./lanes_behind_tasked.bend as Tt
import ./lanes_enter_places.bend as Ep
import ./lanes_first_kept.bend as Fk
import ./lanes_first_words.bend as Fw
import ./lanes_left_given.bend as Lg
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_owner_writes.bend as Lw
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb

def Wrote(+two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Kw.Wrote(Lw.Marks.places(), Lw.Symbols(Lw.Rel(two), 0), cs, ds)

def Mu() -> Data:
  Maybe<&2, U32>

# LEMMA
def link(+two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Lw.Marks.places(), Fw.Spot.link{q}) == True{} : Bool}, +w: Wrote(two, cs, ds), h: S.Link.is(cs, two, q, x)) -> S.Link.is(ds, two, q, x):
  Equal.trans(Mu(), S.Link(ds, two, q), S.Link(cs, two, q), Some{x}, Fw.same(Lw.Marks.places(), Fw.Spot.link{q}, two, 0, cs, ds, sm, m, w), h)

# LEMMA. A word of another buffer
def read(+two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers, +c: U32, +j: U32, +k: {Fw.No.buffer(Lw.Marks.places(), c) == True{} : Bool}, +w: Wrote(two, cs, ds)) -> {Me.Read(ds, c, j) == Me.Read(cs, c, j) : Mu()}:
  Equal.sym(Mu(), Me.Read(cs, c, j), Me.Read(ds, c, j), Fk.read.same(cs, ds, c, j, Fw.whole(Lw.Marks.places(), Lw.Symbols(Lw.Rel(two), 0), cs, ds, c, k, w)))

def note(+two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers, +id: Nat, +q: U32, +x: U32, +w: Wrote(two, cs, ds), h: S.Note.is(cs, id, q, x)) -> S.Note.is(ds, id, q, x):
  Equal.trans(Mu(), Me.Read(ds, 1, U32.add(Ls.At(id), q)), Me.Read(cs, 1, U32.add(Ls.At(id), q)), Some{x},
    Equal.sym(Mu(), Me.Read(cs, 1, U32.add(Ls.At(id), q)), Me.Read(ds, 1, U32.add(Ls.At(id), q)), Fk.read.same(cs, ds, 1, U32.add(Ls.At(id), q), Fw.whole(Lw.Marks.places(), Lw.Symbols(Lw.Rel(two), 0), cs, ds, 1, {==}, w))), h)

# LEMMA. The start of the room
def reg(+two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +w: Wrote(two, cs, ds), h: {Me.Read(cs, 0, G.Reg.start()) == Some{x} : Mu()}) -> {Me.Read(ds, 0, G.Reg.start()) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(ds, 0, 40), Me.Read(cs, 0, 40), Some{x}, Fw.same(Lw.Marks.places(), Fw.Spot.low{40}, two, 0, cs, ds, sm, {==}, w), h)

# LEMMA
def look(+two: Nat, +b: Bool, +id: Nat, +x: U32, +idle: U32, +solo: U32, +pk: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +w: Wrote(two, cs, ds), h: Al.Look(two, cs, b, id, x, idle, solo, pk)) -> Al.Look(two, ds, b, id, x, idle, solo, pk):
  match h:
    case Tuple{Tuple{+ft, +nx}, Tuple{Tuple{+lw, +li}, Tuple{+ls, +lp}}}:
      ((ft, note(two, cs, ds, id, U32.add(2, Me.Bit(b)), x, w, nx)), ((link(two, cs, ds, 120, S.Bytes(id), sm, {==}, w, lw), link(two, cs, ds, 121, idle, sm, {==}, w, li)), (link(two, cs, ds, 122, solo, sm, {==}, w, ls), link(two, cs, ds, 119, pk, sm, {==}, w, lp))))

# LEMMA. g: how many, f: behind how many
def wrote(+g: Nat, +f: Nat, +two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers, +h8: Gc.Le(Nat.add(g, f), 8n), h: {Bt.Marked(g, f, cs, two, 0n) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Wrote(two, cs, ds):
  Lw.marks(g, f, two, 0, cs, ds, h8, h)

# The record of the own work
# --------------------------

# y: 0 when somebody needs the work
def Record(+bs: Mm.Buffers, +b: Bool, +id: Nat) -> Data:
  Gc.And(A.Area.fits(Nr.Rec(id)), Hp.Ex(U32, y => S.Note.is(bs, id, U32.add(9, Me.Bit(b)), y)))

def nine(+us: Mm.Buffers, +id: Nat, +q: Nat, h: Hp.Ex(U32, y => {Me.Read(us, 1, Gr.U(Sn.At(id, q))) == Some{y} : Mu()})) -> Hp.Ex(U32, y => S.Note.is(us, id, Gr.U(q), y)):
  match h:
    case Tuple{+y, +a}:
      (y, (%Equal.sym(U32, U32.add(Ls.At(id), Gr.U(q)), Gr.U(Nat.add(Nat.double(id), q)), Ep.local(id, q)) : {Me.Read(us, 1, _) == Some{y} : Mu()}
        %K.add.comm(q, Nat.double(id)) : {Me.Read(us, 1, Gr.U(_)) == Some{y} : Mu()}
        a))

def bank(b: Bool, +us: Mm.Buffers, +id: Nat, h: Sn.In.memory(id, us)) -> Hp.Ex(U32, y => S.Note.is(us, id, U32.add(9, Me.Bit(b)), y)):
  match b:
    case False{}:
      nine(us, id, 9n, Sn.some.word(us, id, 9n, {==}, h))
    case True{}:
      nine(us, id, 10n, Sn.some.word(us, id, 10n, {==}, h))

def moved(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +id: Nat, +q: U32, +wr: Aw.Wrote(two, bs, us), h: Hp.Ex(U32, y => S.Note.is(us, id, q, y))) -> Hp.Ex(U32, y => S.Note.is(bs, id, q, y)):
  match h:
    case Tuple{+y, +a}:
      (y, Al.note(us, bs, two, id, q, y, wr, a))

# LEMMA. id: an offer that a task owns
def record(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +bs: Mm.Buffers, +p: U32, +k: U32, +d: U32, +b: Bool, +id: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == True{} : Bool}, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d)) -> Record(bs, b, id):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{+re, _}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, +no}, _}, _}}}}:
      +two = N.Prog.two(g)
      +wh = Al.size(us, bs, two, w, wr, gv)
      +hi = {Tb.has.left(S.Tasks.owns(N.All.tasks(a)), List.append(&2, Nat, S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))), id, ow) : {S.Nats.has(N.Numbers(a), id) == True{} : Bool}}
      (Nr.fits(N.Prog.layout(g), cl, us, id, re, wh, Nr.noted(N.Numbers(a), N.Cells.notes(cl), id, no, hi)), moved(two, bs, us, id, U32.add(9, Me.Bit(b)), wr, bank(b, us, id, Sn.in.memory(a, cl, N.Prog.layout(g), us, id, (no, (re, wh)), hi))))

def self(+id: Nat, +b: Bool) -> {Bool.or(Nat.is_eq(id, id), b) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(id, id), True{}, Tt.eq.self(id)) : {Bool.or(_, b) == True{} : Bool}
  {==}

def late(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# LEMMA. The task owns its offer
def owns(ts: List<&2, S.Task>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, i: N.Task.in(ts, S.Task{Some{S.Own{id, o, fs}}, h, p, es})) -> {S.Nats.has(S.Tasks.owns(ts), id) == True{} : Bool}:
  match ts i:
    case Nil{} n:
      Empty.absurd({False{} == True{} : Bool}, n)
    case Con{+t, +rest} Inl{+e}:
      %Equal.sym(S.Task, t, S.Task{Some{S.Own{id, o, fs}}, h, p, es}, e) : {S.Nats.has(S.Tasks.owns(Con{_, rest}), id) == True{} : Bool}
      self(id, S.Nats.has(S.Tasks.owns(rest), id))
    case Con{S.Task{None{}, _, _, _}, +rest} Inr{+a}:
      owns(rest, id, o, fs, h, p, es, a)
    case Con{S.Task{Some{S.Own{+j, _, _}}, _, _, _}, +rest} Inr{+a}:
      late(Nat.is_eq(id, j), S.Nats.has(S.Tasks.owns(rest), id), owns(rest, id, o, fs, h, p, es, a))

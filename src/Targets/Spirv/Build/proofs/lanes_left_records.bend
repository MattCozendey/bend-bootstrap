import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/leave_end_text.bend as Lt
import ./lanes_lane.bend as La
import ./lanes_left_outcome.bend as Lo
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_noted_left.bend as Nd
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb

# The two records of a lane that leaves, from the state
# =====================================================
#
# The lane waits for an offer that a task wants. The record says 0 or 3 (N.Records.quiet of ./lanes_now.bend), or the offer has a value (N.Saids.now). And the record of its own work is a note.

def Ids() -> Data:
  List<&2, Nat>

def Has(+xs: Ids(), +x: Nat) -> Data:
  {S.Nats.has(xs, x) == True{} : Bool}

# Lists of numbers
# ----------------

def here(+x: Nat, +ys: Ids()) -> Has(Con{x, ys}, x):
  %Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)) : {Bool.or(_, S.Nats.has(ys, x)) == True{} : Bool}
  {==}

# Its task is one of the state
# ----------------------------

def wants(ts: List<&2, S.Task>, +own: Maybe<&2, S.Own>, +h: S.Hand, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, i: N.Task.in(ts, S.Task{own, h, S.Point.waits{id, o, q, fs}, es})) -> Has(S.Tasks.wants(ts), id):
  match ts i:
    case Nil{} i:
      Empty.absurd(Has(Nil{}, id), i)
    case Con{+t, +rest} Inl{+e}:
      %Equal.sym(S.Task, t, S.Task{own, h, S.Point.waits{id, o, q, fs}, es}, e) : Has(S.Tasks.wants(Con{_, rest}), id)
      here(id, List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)))
    case Con{S.Task{+ow, +hd, +p, +ens}, +rest} Inr{+a}:
      Tb.has.right(S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(ens), S.Tasks.wants(rest)), id, Tb.has.right(S.Entries.ids(ens), S.Tasks.wants(rest), id, wants(rest, own, h, id, o, q, fs, es, a)))

def owns(ts: List<&2, S.Task>, +w: Nat, +o1: S.Offer, +f1: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, i: N.Task.in(ts, S.Task{Some{S.Own{w, o1, f1}}, h, p, es})) -> Has(S.Tasks.owns(ts), w):
  match ts i:
    case Nil{} i:
      Empty.absurd(Has(Nil{}, w), i)
    case Con{+t, +rest} Inl{+e}:
      %Equal.sym(S.Task, t, S.Task{Some{S.Own{w, o1, f1}}, h, p, es}, e) : Has(S.Tasks.owns(Con{_, rest}), w)
      here(w, S.Tasks.owns(rest))
    case Con{S.Task{None{}, _, _, _}, +rest} Inr{+a}:
      owns(rest, w, o1, f1, h, p, es, a)
    case Con{S.Task{Some{S.Own{+y, _, _}}, _, _, _}, +rest} Inr{+a}:
      %Equal.sym(Bool, S.Nats.has(S.Tasks.owns(rest), w), True{}, owns(rest, w, o1, f1, h, p, es, a)) : {Bool.or(Nat.is_eq(w, y), _) == True{} : Bool}
      K.or.t(Nat.is_eq(w, y))

def rest.in(ts: List<&2, S.Task>, +z: S.Task, h: N.Task.in(S.Tasks.rest(ts), z)) -> N.Task.in(ts, z):
  match ts:
    case Nil{}:
      h
    case Con{+t, +more}:
      Inr{h}

# us: the tasks of ./lanes_left_which.bend
def part.in(+us: List<&2, S.Task>, +ts: List<&2, S.Task>, +z: S.Task, p: Lh.Part(us, ts), +h: N.Task.in(us, z)) -> N.Task.in(ts, z):
  match p:
    case Inl{+e}:
      %e : N.Task.in(_, z)
      h
    case Inr{Tuple{+e, _}}:
      rest.in(ts, z, (%e : N.Task.in(_, z); h))

# What the record says
# --------------------

# it says nothing, or that there is a value, or that there never will be one
def Says(+cs: Mm.Buffers, +id: Nat, +j: U32) -> Data:
  Hp.Ex(Lt.Heard, z => S.Note.is(cs, id, j, Lt.Heard.word(z)))

# THE WORD OF A VALUE THAT IS STILL TO BE SAID. A named premise: a lane has to write 2 into this word yet (N.Echo.waits), and it has nothing else than 0, 2 or 3 now
def Owed.law() -> Type:
  @+i: Maybe<&2, N.Far> -> @+t: N.Turn -> @+o: Nat -> @+a: S.All -> @+us: List<&2, S.Task> -> @+cl: S.Cells -> @+cs: Mm.Buffers -> @+p: U32 -> @+m: U32 -> @+d: U32 -> N.Others.now.far(i, t, o, a, us, cl, cs, p, m, d) -> @+id: Nat -> @+j: U32 -> Has(S.Said.ids(N.All.said(a)), id) -> N.Echo.waits(cs, N.Turn.two(t), La.Turn.e(t), 0n, id, j, 2) -> Says(cs, id, j)

def quiet.of(+cs: Mm.Buffers, +id: Nat, +j: U32, h: N.Word.quiet(cs, id, j)) -> Says(cs, id, j):
  match h:
    case Tuple{+x, Tuple{+a, Inl{+e}}}:
      (Lt.Heard.none{}, (%e : S.Note.is(cs, id, j, _); a))
    case Tuple{+x, Tuple{+a, Inr{+e}}}:
      (Lt.Heard.never{}, (%e : S.Note.is(cs, id, j, _); a))

def quiet(b: Bool, +cs: Mm.Buffers, +id: Nat, h: N.Record.quiet(cs, id)) -> Says(cs, id, U32.add(2, Me.Bit(b))):
  match b h:
    case True{} Tuple{_, +a}:
      quiet.of(cs, id, 3, a)
    case False{} Tuple{+a, _}:
      quiet.of(cs, id, 2, a)

def record.if(q: Bool, +id: Nat, +x: Nat, +rest: Ids(), +vs: Ids(), +cs: Mm.Buffers, +e: {Nat.is_eq(id, x) == q : Bool}, +a: Gc.Alt(S.Yes(S.Nats.has(vs, x)), N.Record.quiet(cs, x)), h: {Bool.or(q, S.Nats.has(rest, id)) == True{} : Bool}, more: Has(rest, id) -> Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(cs, id))) -> Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(cs, id)):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Gc.Alt(S.Yes(S.Nats.has(vs, _)), N.Record.quiet(cs, _))
      a
    case False{}:
      more(h)

# one of the wanted numbers
def record(ids: Ids(), +vs: Ids(), +cs: Mm.Buffers, +id: Nat, h: N.Records.quiet(ids, vs, cs), i: Has(ids, id)) -> Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(cs, id)):
  match ids h:
    case Nil{} _:
      K.ff(Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(cs, id)), i)
    case Con{+x, +rest} Tuple{+a, +more}:
      record.if(Nat.is_eq(id, x), id, x, rest, vs, cs, {==}, a, i, z => record(rest, vs, cs, id, more, z))

# the word of a value, in the bank that this dispatch reads
def Comes(+g: N.Prog, +r: U32, +e: U32, +cs: Mm.Buffers, +id: Nat) -> Data:
  N.Word.comes(cs, N.Prog.two(g), e, 0n, id, U32.add(2, N.Other(r)), 2)

def said.one(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, cl: S.Cells, +cs: Mm.Buffers, +x: Nat, +o1: S.Offer, +y: Fl.Val, h: N.Said.now(N.Turn{g, q, s, r, e, w}, o, cl, cs, S.Said{x, o1, y})) -> Comes(g, r, e, cs, x):
  match cl h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{+a, _}}:
      a

def said.if(z: Bool, +g: N.Prog, +r: U32, +e: U32, +cs: Mm.Buffers, +id: Nat, +x: Nat, +rest: Ids(), +ez: {Nat.is_eq(id, x) == z : Bool}, +a: Comes(g, r, e, cs, x), h: {Bool.or(z, S.Nats.has(rest, id)) == True{} : Bool}, more: Has(rest, id) -> Comes(g, r, e, cs, id)) -> Comes(g, r, e, cs, id):
  match z:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, ez)) : Comes(g, r, e, cs, _)
      a
    case False{}:
      more(h)

def said(ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +cl: S.Cells, +cs: Mm.Buffers, +id: Nat, h: N.Saids.now(ss, N.Turn{g, q, s, r, e, w}, o, cl, cs), i: Has(S.Said.ids(ss), id)) -> Comes(g, r, e, cs, id):
  match ss h:
    case Nil{} _:
      K.ff(Comes(g, r, e, cs, id), i)
    case Con{S.Said{+x, +o1, +y}, +rest} Tuple{+a, +more}:
      said.if(Nat.is_eq(id, x), g, r, e, cs, id, x, S.Said.ids(rest), {==}, said.one(g, q, s, r, e, w, o, cl, cs, x, o1, y, a), i, z => said(rest, g, q, s, r, e, w, o, cl, cs, id, more, z))

# Both together
# -------------

def heard.said(owed: Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +d: U32, +id: Nat, +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, o, a, us, cl, cs, p, m, d), +k: Has(S.Said.ids(N.All.said(a)), id), h: Comes(g, Me.Bit(c), e, cs, id)) -> Says(cs, id, U32.add(2, N.Other(Me.Bit(c)))):
  match h:
    case Inl{+x}:
      (Lt.Heard.value{}, x)
    case Inr{+x}:
      owed(i)(N.Turn{g, q, s, Me.Bit(c), e, w})(o)(a)(us)(cl)(cs)(p)(m)(d)(ot)(id)(U32.add(2, N.Other(Me.Bit(c))))(k)(x)

def heard.word(owed: Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +d: U32, +id: Nat, +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, o, a, us, cl, cs, p, m, d), +sd: N.Saids.now(N.All.said(a), N.Turn{g, q, s, Me.Bit(c), e, w}, o, cl, cs), h: Gc.Alt(S.Yes(S.Nats.has(S.Said.ids(N.All.said(a)), id)), N.Record.quiet(cs, id))) -> Says(cs, id, U32.add(2, Me.Bit(Bool.not(c)))):
  match h:
    case Inr{+k}:
      quiet(Bool.not(c), cs, id, k)
    case Inl{+k}:
      %Equal.sym(U32, Me.Bit(Bool.not(c)), N.Other(Me.Bit(c)), Lh.turn(c)) : Says(cs, id, U32.add(2, _))
      heard.said(owed, i, g, q, s, c, e, w, o, a, us, cl, cs, p, m, d, id, ot, k, said(N.All.said(a), g, q, s, Me.Bit(c), e, w, o, cl, cs, id, sd, k))

def other(+ly: Rt.Layout, +cl: S.Cells, +cs: Mm.Buffers, +id: Nat, b: Bool, +re: N.Cells.real(ly, cs, cl), +wh: M.Whole(cs, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words())) -> Hp.Ex(U32, y => S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), y)):
  match b:
    case True{}:
      Nd.read(ly, cl, cs, id, 6n, 2n, re, wh, sp, {==})
    case False{}:
      Nd.read(ly, cl, cs, id, 6n, 3n, re, wh, sp, {==})

# LEMMA. What the record says: the premise of ./lanes_left_outcome.bend
def heard(owed: Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +d: U32, +id: Nat, +wh: M.Whole(cs, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), +wa: Has(S.Tasks.wants(N.All.tasks(a)), id), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, o, a, us, cl, cs, p, m, d)) -> Lo.Heard(cs, id, Bool.not(c)):
  match ot:
    case Tuple{Tuple{Tuple{_, Tuple{+re, _}}, _}, Tuple{_, Tuple{+sd, Tuple{Tuple{Tuple{+qu, _}, _}, _}}}}:
      (heard.word(owed, i, g, q, s, c, e, w, o, a, us, cl, cs, p, m, d, id, ot, sd, record(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), cs, id, qu, wa)), other(N.Prog.layout(g), cl, cs, id, Bool.not(c), re, wh, sp))

# LEMMA. The record of the own work of a task is a note
def noted(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +d: U32, +own: Nat, +ow: Has(S.Tasks.owns(N.All.tasks(a)), own), ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, o, a, us, cl, cs, p, m, d)) -> Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()):
  match ot:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, +no}, _}, _}}}}:
      Nr.noted(N.Numbers(a), N.Cells.notes(cl), own, no, Tb.has.left(S.Tasks.owns(N.All.tasks(a)), List.append(&2, Nat, S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))), own, ow))

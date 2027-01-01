import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as Fo
import ./lanes_bulk_touches.bend as Bo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_first.bend as Fi
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Shared/proofs/order.bend as Od
import ./lanes_walk_reads.bend as Wr
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/host/model.bend as Md

# The way of a lane, and what holds at each step of it
# ====================================================
#
# For Turns.law of ./lanes_turns.bend, and for each function of the runtime: a schedule that the lane has made (Hosted: the host puts what a host puts), one that goes on from it (Along), and what each step touches and leaves (Says).

# q lets no word of ps be written
def Spot.shut(n: Nat, +q: Ck.Rule, +a: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.not(Ck.Put.ok(q, Nat.add(a, p))) && Spot.shut(p, q, a)

def Shut(ps: Bl.Spots(), +q: Ck.Rule) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Spot.shut(n, q, a) && Shut(rest, q)

# one schedule goes on where the other one ends
def Along(+as: Tr.Acts(), +bs: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), r => Gc.Alt({as == List.append(&2, Tr.Act, bs, r) : Tr.Acts()}, {bs == List.append(&2, Tr.Act, as, r) : Tr.Acts()}))

# The host
# --------

def Is.first(l: Nat) -> Bool:
  match l:
    case 0n:
      True{}
    case 1n+_:
      False{}

def Cpu.pc(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{pc, _, _, _, _}:
      pc

# No turn of a helper is one at which it gives up (Poor). What the host puts on the way as is what a host puts: an answer to a question, or more memory that the lanes need (N.Break.next), and the pages are those that a host gives (Answers of ./lanes_follow.bend). A lane other
# than the first one has no host
def Hosted(as: Tr.Acts(), +waits: Bool, +l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.host{+w}, rest}:
      Hp.Ex(Bool, b => Gc.And(Gc.And(N.Break.next(waits, v, w, b), Gc.And(Fo.Answers(Is.first(l), Gr.U(N.Pages.most()), v, w), N.Served.low(v, w))), Hosted(rest, b, l, two, d, w)))
    case Con{Tr.Act.turn{}, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Tr.Poor(l, two, d, v)), Hosted(rest, False{}, l, two, d1, u)))))
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Gc.And(Fo.Stays(v, d, d1), Hosted(rest, False{}, l, two, d1, u))

# What holds at each step of the way
# ----------------------------------
#
#   touches     a turn touches in the memory only what q allows, and in control only what a turn of the first module may (../../Machine/proofs/may_loose.bend). At the depth 0 it may save in the words 64 and 65 too (../../Machine/proofs/may_first.bend)
#   places      the places ps have the same words in the memory after the step. A word that the memory has not got yet may come with new pages
#   status      after a turn the machine asks nothing (0), or for pages (4) of the memory or of the flat arrays, and its frame is not 0. A turn that ends the run may leave the status of this end
#   asked       behind the steps that the lane has made, the host puts something only when the machine asks: with no question open the next step is a turn
#   reads       a turn reads in control only the words from the registers on up to the links, and the words 4 and 5 when an answer of the host waits (Reads.own of ./lanes_walk_reads.bend)
#   marks       of a turn with a mark nothing is said here: what it touches ./lanes_scans.bend says

# A memory of this size has no half word k. The number k is no word of 32 bits: past the last one it would name another word
def Lacks(size: Maybe<&2, U32>, +k: Nat) -> Data:
  match size:
    case None{}:
      Unit
    case Some{s}:
      Gc.Le(U32.to_nat(s), k)

# each of the n half words from i on is the same in the memory of v and of u, when v has it
def Halves.same(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt(Lacks(W.Size(v, 1), Nat.add(i, p)), {Me.Read(u, 1, Gr.U(Nat.add(i, p))) == Me.Read(v, 1, Gr.U(Nat.add(i, p))) : Maybe<&2, U32>}), Halves.same(p, v, u, i))

def Places.same(ps: Bl.Spots(), +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Halves.same(Nat.add(n, n), v, u, Nat.add(a, a)), Places.same(rest, v, u))

def Asks(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Control.is(v, 0, x), {U32.is_eq(x, 0) == False{} : Bool}))

# st: the status. more: the way goes on behind this turn
def Status.of(st: Maybe<&2, U32>, more: Bool, asks: Bool) -> Bool:
  match st more:
    case Some{0} _:
      asks
    case Some{4} _:
      asks
    case Some{_} False{}:
      True{}
    case Some{_} True{}:
      False{}
    case None{} _:
      False{}

def Cpu.fp(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{_, fp, _, _, _}:
      fp

def Status(+d: S.Cpu, +u: Mm.Buffers, +more: Bool) -> Data:
  {Status.of(Me.Read(u, 0, 0), more, Ru.Asks.of(Me.Read(u, 0, 0), Some{Cpu.fp(d)}, Me.Read(u, 0, 3), Me.Read(u, 0, 5))) == True{} : Bool}

# a turn with cells, at the machine d: g says where its frame is, which fits in the slice, and k which function it does the work of. So ./lanes_bulk_touches.bend says what it touches
def Step.cells(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, g => Hp.Ex(U32, k => Gc.And({Cpu.fp(d) == Bo.Frame(g) : U32}, Gc.And(Bo.Room(g, two), Gc.And(Bo.Code(v, Cpu.pc(d), k), Gc.Alt({k == 1 : U32}, Gc.Alt({k == 2 : U32}, {k == 3 : U32})))))))

def Cpu.sp(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{_, _, _, sp, _}:
      sp

# what a turn at the machine d touches in control: the rule of each turn, or, at the depth 0, that of a turn that may call
def May(+two: U32, +d: S.Cpu, +ts: T.Touches()) -> Data:
  Gc.Alt({Ls.Touches.may(two, ts) == True{} : Bool}, Gc.And({Cpu.sp(d) == 0 : U32}, {Fi.Touches.may(two, ts) == True{} : Bool}))

# in each case the rule of ../../Machine/proofs/may_first.bend
def may.first(+two: U32, +d: S.Cpu, +ts: T.Touches(), h: May(two, d, ts)) -> {Fi.Touches.may(two, ts) == True{} : Bool}:
  match h:
    case Inl{+a}:
      Fi.loose(ts, two, a)
    case Inr{Tuple{_, b}}:
      b

# old: the lane has made the step already. more: the way goes on behind this one. waits: whether an answer of the host waits
def Step.says(a: Tr.Act, +old: Bool, +more: Bool, +waits: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      Gc.And(Status(d1, u, more),
        Hp.Ex(Tr.Vs(), vs => Gc.And(Tr.From(two, vs, d), Gc.And(May(Gr.U(two), d, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)), Gc.And(Mo.Yes(Mo.Touches.may(q, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))), {Wr.Reads.own(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), two, waits) == True{} : Bool})))))
    case Tr.Act.bulk{_, _}:
      Step.cells(two, d, v)
    case Tr.Act.host{_}:
      Bool.pick(Data, old, Unit, Asks(v))

def Is.more(as: Tr.Acts()) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Is.old(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

# whether an answer waits behind the step
def Waits(a: Tr.Act, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +next: Bool) -> Data:
  match a:
    case Tr.Act.turn{}:
      {next == False{} : Bool}
    case Tr.Act.bulk{_, _}:
      {next == False{} : Bool}
    case Tr.Act.host{_}:
      N.Break.next(waits, v, u, next)

# From d and v on, along as. old: how many of its steps the lane has made. waits: whether an answer of the host waits at d
def Says(as: Tr.Acts(), +old: Nat, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.And(Step.says(a, Is.old(old), Is.more(rest), waits, q, two, d, v, d1, u),
        Gc.And(Places.same(ps, v, u), Hp.Ex(Bool, b => Gc.And(Waits(a, waits, v, u, b), Says(rest, Nat.sub(old, 1n), b, q, ps, two, d1, u)))))))))

# The host's side
# ---------------

# LEMMA: what N.Served says of a step of the host gives the answers of Hosted
def cap(+q: U32, h: {U32.is_lt(q, 65536) == True{} : Bool}) -> {U32.is_le(q, Md.Cap(Gr.U(N.Pages.most()))) == True{} : Bool}:
  Od.lt.le(q, 65536, h)

def count(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: U32, o: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), h: Gc.Alt(S.Control.is(w, N.Served.count(b), q), N.Word.stays(v, w, N.Served.count(b)))) -> Gc.Alt(S.Control.is(w, Fo.Count(b), q), Fo.Word.same(v, w, Fo.Count(b))):
  match o:
    case Inl{+e}:
      +f = Equal.sym(U32, b, 1, e)
      %f : Gc.Alt(S.Control.is(w, Fo.Count(_), q), Fo.Word.same(v, w, Fo.Count(_)))
      %e : Gc.Alt(S.Control.is(w, N.Served.count(_), q), N.Word.stays(v, w, N.Served.count(_)))
      h
    case Inr{+e}:
      +f = Equal.sym(U32, b, 2, e)
      %f : Gc.Alt(S.Control.is(w, Fo.Count(_), q), Fo.Word.same(v, w, Fo.Count(_)))
      %e : Gc.Alt(S.Control.is(w, N.Served.count(_), q), N.Word.stays(v, w, N.Served.count(_)))
      h

def granted(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Served.pages(v, w)) -> Fo.Granted(Gr.U(N.Pages.most()), v, w):
  (+b, (+y, (+p, (+q, ((+o, ws), ((a, (+lt, sz)), ((w4, (w5, c)), m))))))) = h
  (b, (y, (p, (q, ((o, ws), ((a, (lt, sz)), ((w4, (w5, count(v, w, b, q, o, c))), (cap(q, lt), m))))))))

def asked(+v: Mm.Buffers, +w: Mm.Buffers, h: Gc.Alt(S.Control.is(v, 0, 0), N.Served.pages(v, w))) -> Gc.Alt(S.Control.is(v, 0, 0), Fo.Granted(Gr.U(N.Pages.most()), v, w)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{g}:
      Inr{granted(v, w, g)}

def memory.of(+v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +lt: {U32.is_lt(q, 65536) == True{} : Bool}, h: Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(N.Word.stays(v, w, 34), S.Control.is(w, 34, q))), Gc.And(S.Yes(U32.is_le(p, q)), Gc.Alt(S.Control.is(w, 34, q), N.Pages.asked(v, w))))) ->
  Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(Fo.Word.same(v, w, 34), S.Control.is(w, 34, q))), Gc.And(Gc.Alt(S.Control.is(w, 34, q), Gc.And(Fo.Wants(v), Fo.Word.same(v, w, 34))), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(Gr.U(N.Pages.most()))) == True{} : Bool}))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{le, a}}:
      Inr{(a, (le, cap(q, lt)))}

def memory(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Served.memory(v, w)) -> Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Fo.Pages(v, 1, p), Fo.Pages(w, 1, q)),
  Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(Fo.Word.same(v, w, 34), S.Control.is(w, 34, q))), Gc.And(Gc.Alt(S.Control.is(w, 34, q), Gc.And(Fo.Wants(v), Fo.Word.same(v, w, 34))), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(Gr.U(N.Pages.most()))) == True{} : Bool})))))):
  (+p, (+q, ((a, (+lt, sz)), m))) = h
  (p, (q, ((a, (lt, sz)), memory.of(v, w, p, q, lt, m))))

# LEMMA
def answers(l: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Served(l, v, w)) -> Fo.Answers(Is.first(l), Gr.U(N.Pages.most()), v, w):
  match l h:
    case 0n Tuple{_, Tuple{a, Tuple{b, m}}}:
      (asked(v, w, a), (b, memory(v, w, m)))
    case 1n+_ Tuple{_, h0}:
      h0

# The watched words
# -----------------

# The watched words from a on hold the trees zs, in the memory of the lane and the shown cells: as S.Watched.at. Lane.tight does not say it, since there a word may hold a tree in any place where the lane does not write
def Watch.holds(zs: Gc.Tree, +m: Bl.Words(), +y: S.Lay, +shown: Bl.Spots(), +a: Nat) -> Data:
  match zs:
    case Gc.Tree.con{x, rest}:
      Gc.And(S.Holds(m, y, shown, x, Nt.Mem.get(m, a)), Watch.holds(rest, m, y, shown, 1n+a))
    case _:
      Unit

def Cells.shown(cs: S.Cells) -> Bl.Spots():
  match cs:
    case S.Cells{_, shown, _, _}:
      shown

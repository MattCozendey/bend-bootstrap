# The state of many lanes, as a dispatch keeps it
# ===============================================
#
# UNFINISHED: definitions only, for X1 of handover/lemmas.txt (lanes_main.bend). S.All.at of lanes_state.bend says what the lanes stand for. A proof that goes on from one
# dispatch to the next needs more, and a little less:
#   away     a lane that was not in the last dispatch did not say its words a second time (At.echo, Leave.end). So for its records one bank may be behind
#   nothing  the record of an offer without a value says so, else a lane would take a value that nobody gave
#   free     what a lane without a task has: its memory of this epoch, or the piece that it did not use yet
#   later    no lane knows a later epoch than the first one
#   stops    a stop takes several dispatches, and in between S.Cells.fine is false
#   talks    the host answers in the middle of a function
#   boards   a board has only 16 bits of its epoch
#   twice    a proof uses the state more than once, so all but S.All.fine is Data here. In that one only the value of an offer (S.Said.one) is a function
#
# A lane that has not had its turn in this dispatch is like one that is away: so the state after the first o lanes (Now) is the state after the dispatch when o is all of them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../../shared/place.bend as Pl
import ../../../../Compiler/Select/impl.bend as Slt
import ../../Link/impl.bend as Lk
import ../../tuning.bend as Tn
import ../../Code/impl.bend as Cd
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/fetch.bend as Fe
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_stopped.bend as Sd
import ./lanes_memory.bend as Em
import ./lanes_holds.bend as Ho
import ./lanes_state.bend as S
import ./lanes_sole.bend as Ow
import ./lanes_apart.bend as Ap
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_offer_real.bend as Of
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_words.bend as Lw
import ./seen_law/asks.bend as Ak
import ./lanes_program.bend as Pr

# The program
# -----------

# As S.Prog, with the marks of the headers: the module writes flags of the forks there, and lanes_words.bend says the words of the memory with them
type Prog is Data:
  Prog{bs: S.Blocks(), n: Lr.Nums, y: Rt.Layout, top: Nat, two: Nat, ms: Lw.Marks()}

def Prog.blocks(g: Prog) -> S.Blocks():
  match g:
    case Prog{bs, _, _, _, _, _}:
      bs

def Prog.nums(g: Prog) -> Lr.Nums:
  match g:
    case Prog{_, n, _, _, _, _}:
      n

def Prog.marks(g: Prog) -> Lw.Marks():
  match g:
    case Prog{_, _, _, _, _, ms}:
      ms

def Prog.layout(g: Prog) -> Rt.Layout:
  match g:
    case Prog{_, _, y, _, _, _}:
      y

def Prog.two(g: Prog) -> Nat:
  match g:
    case Prog{_, _, _, _, two, _}:
      two

def Prog.old(g: Prog) -> S.Prog:
  match g:
    case Prog{bs, n, y, top, two, _}:
      S.Prog{bs, n, y, top, two}

# A dispatch
# ----------

# what does not change in it. r: the bank that the next dispatch reads. e: the epoch. w: how many lanes take part
type Turn is Data:
  Turn{g: Prog, q: Ss.Fix, s: Fl.Step, r: U32, e: U32, w: Nat}

def Turn.two(t: Turn) -> Nat:
  match t:
    case Turn{g, _, _, _, _, _}:
      Prog.two(g)

def Other(+b: U32) -> U32:
  U32.xor(b, 1)

def Cells.notes(c: S.Cells) -> List<&2, Gc.Spot>:
  match c:
    case S.Cells{_, _, notes, _}:
      notes

def Cells.lanes(c: S.Cells) -> List<&2, S.Lane>:
  match c:
    case S.Cells{_, _, _, ss}:
      ss

# the lanes that there can be
def Lanes.most() -> Nat:
  U32.to_nat(G.Lanes())

# the lane l has the word x at the place i behind its machine
def Lane.link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32, +x: U32) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), S.Link.is(v, two, i, x)))

# Records
# -------

# the lane l, from the number o on, still has to write x into the word i of the record id
def Echo.waits(+bs: Mm.Buffers, +two: Nat, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32) -> Data:
  Hp.Ex(Nat, l => Gc.And(Gc.Le(o, l), Gc.And(Gc.Le(1n+l, Lanes.most()), Gc.And(Lane.link(bs, two, l, G.At.epoch(), e),
    Gc.And(Lane.link(bs, two, l, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n))), Lane.link(bs, two, l, U32.inc(G.At.echo()), x))))))

# the word i of the record id says that there is no value
def Word.quiet(+bs: Mm.Buffers, +id: Nat, +i: U32) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Note.is(bs, id, i, x), Gc.Alt({x == 0 : U32}, {x == 3 : U32})))

# the word i of the record is x, or a lane from o on has still to write it, and the word says yet that there is no value
def Word.comes(+bs: Mm.Buffers, +two: Nat, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32) -> Data:
  Gc.Alt(S.Note.is(bs, id, i, x), Gc.And(Word.quiet(bs, id, i), Echo.waits(bs, two, e, o, id, i, x)))

# the value of an offer: the bank r has the word for sure when the lane that said it was in the last dispatch
def Said.now(t: Turn, +o: Nat, cs: S.Cells, +bs: Mm.Buffers, x: S.Said) -> Data:
  match t cs x:
    case Turn{+g, _, _, +r, +e, _} S.Cells{+m, +shown, _, _} S.Said{+id, _, +y}:
      Gc.And(Word.comes(bs, Prog.two(g), e, o, id, U32.add(2, r), 2), Gc.And(Word.comes(bs, Prog.two(g), e, 0n, id, U32.add(2, Other(r)), 2), S.Holds.shown(m, shown, Re.Tree.of(y), Nat.add(2n, id))))

def Saids.each(ss: List<&2, S.Said>, +t: Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Said.now(t, o, cs, bs, x), Saids.each(rest, t, o, cs, bs))

# the values, and no two lanes owe a half of the same record (./lanes_sole.bend)
def Saids.now(+ss: List<&2, S.Said>, t: Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Ow.Sole(bs, Prog.two(g), e), Saids.each(ss, Turn{g, q, s, r, e, w}, o, cs, bs))

def Record.quiet(+bs: Mm.Buffers, +id: Nat) -> Data:
  Gc.And(Word.quiet(bs, id, 2), Word.quiet(bs, id, 3))

# the words 9 and 10 say that nobody needs the value (Drop of ../../Machine/group.bend)
def Record.needed(+bs: Mm.Buffers, +id: Nat) -> Data:
  Gc.And(S.Note.is(bs, id, 9, 0), S.Note.is(bs, id, 10, 0))

# each number of ids has a value among those of vs, or its record says that it has none. Somebody needs the value
def Records.quiet(ids: List<&2, Nat>, +vs: List<&2, Nat>, +bs: Mm.Buffers) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Gc.And(Gc.Alt(S.Yes(S.Nats.has(vs, id)), Record.quiet(bs, id)), Record.needed(bs, id)), Records.quiet(rest, vs, bs))

# Turns, and what the host says between two of them
# -------------------------------------------------

# the first words of two buffers: all that v has, w has too
def Longer(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, b) == Some{n} : Maybe<&2, U32>}, S.Words.both(U32.to_nat(n), v, b, 0n, w, b, 0n)))

# the word 4 says how many pages the buffer b has: the answer of the host
def Pages.said(+v: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(U32, p => Gc.And({Me.Read(v, 0, 4) == Some{p} : Maybe<&2, U32>}, {W.Size(v, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}))

# the word i is as it was, or it is this answer
def Page.puts(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +b: U32) -> Data:
  Gc.Alt({Me.Read(w, 0, i) == Me.Read(v, 0, i) : Maybe<&2, U32>}, Gc.And({Me.Read(w, 0, i) == Me.Read(w, 0, 4) : Maybe<&2, U32>}, Pages.said(w, b)))

# the lane asks for nothing, or for pages
def Status.open(+v: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), S.Control.is(v, 0, 4))

# The walk came to the buffers w, and the slice is v now. The word 5 is not said: the end of a dispatch writes it for the host. A question that no answer of pages settles is still open: after such an answer the state is another one (lanes_boots.bend)
def Status.last(+w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(w, 0, 0), S.Words.both(5n, w, 0, 0n, v, 0, 0n))

# the first lane. The walk asks for nothing: then the lane asks for nothing too, or for pages of its own, and then At.asks is 0. Or the status is that of the walk: when the walk asks for pages, At.asks says for which buffer
def Status.first(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And(S.Control.is(w, 0, 0), Gc.Alt(S.Control.is(v, 0, 0), Gc.And(S.Control.is(v, 0, 4), S.Link.is(v, two, G.At.asks(), 0)))),
    Gc.And(S.Words.both(5n, w, 0, 0n, v, 0, 0n), Gc.Alt(Hp.Ex(U32, q => Gc.And(S.Control.is(w, 0, q), {U32.is_eq(q, 4) == False{} : Bool})), Gc.Alt(S.Link.is(v, two, G.At.asks(), 1), S.Link.is(v, two, G.At.asks(), 2)))))

# of a helper the status is always 0 (Status.right)
def Status.now(l: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Status.first(two, w, v)
    case 1n+_:
      Status.last(w, v)

# all words of a buffer, those behind its end too
def Buffer.all(m: Maybe<&2, Mm.Buffer>) -> Maybe<&2, Mt.Tree<Word(Nms.n32())>>:
  match m:
    case None{}:
      None{}
    case Some{Mm.Buffer{_, ws, _}}:
      Some{ws}

# The arrays keep all words, and may only get longer. So where they have 0 behind the last array (S.Arrays.zero), the new pages have it too
def Arrays.stay(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {Buffer.all(Mm.Buffers.at(w, 2)) == Buffer.all(Mm.Buffers.at(v, 2)) : Maybe<&2, Mt.Tree<Word(Nms.n32())>>}

# what stays when the host answers, but for the first words of the machine. It was asked for nothing, or for pages: after the other questions the program is at no call (lanes_boots.bend)
def Host.rest(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Status.open(v), Gc.And(S.Words.both(3n, v, 0, 35n, w, 0, 35n), Gc.And(S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n), Gc.And(Page.puts(v, w, 34, 1), Gc.And(Page.puts(v, w, 38, 2),
    Gc.And(Longer(v, w, 1), Gc.And(Longer(v, w, 2), {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>})))))))

# the host changed the words 0 to 5 of control, and the memory and the arrays may have got longer. The words 34 and 38 say how many pages they have: Owner.start of
# ../../Machine/group.bend keeps the answer there when the program had asked for them (At.asks)
def Host.puts(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Gc.And(S.Words.both(28n, v, 0, 6n, w, 0, 6n), Host.rest(v, w, two)), Arrays.stay(v, w))

# the buffer b has p pages
def Pages.are(+v: Mm.Buffers, +b: U32, +p: U32) -> Data:
  Gc.And(S.Yes(U32.is_lt(p, 65536)), {W.Size(v, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>})

# the program asked for y more pages of the buffer b: now there are q, as many as before, or at least those y more
def Pages.more(+v: Mm.Buffers, +b: U32, +q: U32) -> Data:
  Hp.Ex(U32, y => Hp.Ex(U32, p => Gc.And(S.Control.is(v, 4, y), Gc.And(Pages.are(v, b, p), Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))))))

# the program asked for the memory itself, and nobody wrote the word 34 yet: it does so when it goes on (Grow.put of ../../Code/impl.bend). So it is in the first module, which has no Owner.start
def Pages.asked(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 1)), {Me.Read(w, 0, 34) == Me.Read(v, 0, 34) : Maybe<&2, U32>})

# when the memory got longer, the word 34 of the first lane says so, whoever asked, or the program writes it (Pages.asked). A helper has 0 there
def Pages.known(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages.are(v, 1, p), Pages.are(w, 1, q)), Gc.And(S.Yes(U32.is_le(p, q)), Gc.Alt({p == q : U32}, Gc.Alt(S.Control.is(w, 34, q), Gc.Alt(S.Control.is(w, 34, 0), Pages.asked(v, w))))))))

# What the host puts for a question of the program, for pages of the memory or of the arrays: how many pages there are now, more than before or as many. A helper gets none, and nothing changes (Asked of
# ../../Machine/group.bend). The high half of the answer, the word 5, is 0
def Answer.puts(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), Gc.And(S.Control.is(w, 5, 0), Gc.Alt(Hp.Ex(U32, b => Gc.And(S.Control.is(v, 3, b), Gc.And(Gc.Alt({b == 1 : U32}, {b == 2 : U32}), Gc.And(Pages.said(w, b), Hp.Ex(U32, p => Gc.And(S.Control.is(w, 4, p), Gc.And(S.Yes(U32.is_lt(p, 65536)), Pages.more(v, b, p)))))))),
    Gc.And(S.Control.is(w, 4, 0), Gc.And({Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(w, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>})))))

# In the middle of a walk a dispatch may end, and the host answers before the next one starts: the end writes the place of the machine too, into the words 6 to 10, and no turn reads them.
# Break.reads is what the turns can read
def Break.reads(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Control.is(w, 0, 0), Gc.And(S.Words.both(23n, v, 0, 11n, w, 0, 11n), Gc.And(Gc.And(Answer.puts(v, w), Pages.known(v, w)), Host.rest(v, w, two))))

# the size of the buffer b is as it was
def Size.stays(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32) -> Data:
  {W.Size(w, b) == W.Size(v, b) : Maybe<&2, U32>}

# and control is not longer than before: else a store behind the slice would go through on the walk, and not in the lane
def Break.puts(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Break.reads(v, w, two), Gc.And(Arrays.stay(v, w), Size.stays(v, w, 0)))

# WHOSE HOST IT IS. Break.puts says what the host puts for any lane, Served what it puts for the lane l.
# the word i of control is as it was
def Word.stays(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(w, 0, i) == Me.Read(v, 0, i) : Maybe<&2, U32>}

# the word that says how many pages the buffer b has
def Served.count(b: U32) -> U32:
  match b:
    case 1:
      34
    case _:
      38

# the program asked for y more pages of the buffer b, which has p. Now there are q: p, or at least p + y. The answer is in the words 4 and 5. The word that counts the pages of b has q too, or the program writes it when it goes on (Pages.asked)
def Served.pages(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Gc.Alt({b == 1 : U32}, {b == 2 : U32}), Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y))),
    Gc.And(Gc.And(Pages.are(v, b, p), Pages.are(w, b, q)), Gc.And(Gc.And(S.Control.is(w, 4, q), Gc.And(S.Control.is(w, 5, 0), Gc.Alt(S.Control.is(w, Served.count(b), q), Word.stays(v, w, Served.count(b))))),
      Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q))))))))))

# when the memory got longer, the word 34 says so, or the program asked for it itself
def Served.memory(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages.are(v, 1, p), Pages.are(w, 1, q)), Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(Word.stays(v, w, 34), S.Control.is(w, 34, q))), Gc.And(S.Yes(U32.is_le(p, q)), Gc.Alt(S.Control.is(w, 34, q), Pages.asked(v, w)))))))

# the first lane gets pages when it asks. The arrays and their count stay when it did not ask for them
def Served.first(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt(S.Control.is(v, 0, 0), Served.pages(v, w)), Gc.And(Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(Size.stays(v, w, 2), Word.stays(v, w, 38))), Served.memory(v, w)))

# no host writes the word 1, and behind each answer the word 5 is 0
def Served.low(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Word.stays(v, w, 1), S.Control.is(w, 5, 0))

# a helper has no host: the answer is 0, and its counts stay. The arrays do not get longer while it works: who asks for more of them is the first lane, in its own walk
def Served.of(l: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Served.first(v, w)
    case 1n+_:
      Gc.And(Gc.Alt(S.Control.is(v, 0, 0), Gc.And(S.Control.is(w, 4, 0), S.Control.is(w, 5, 0))), Gc.And(Word.stays(v, w, 34), Gc.And(Word.stays(v, w, 38), Size.stays(v, w, 2))))

def Served(l: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Served.low(v, w), Served.of(l, v, w))

# nobody asks the host for anything in w, or the question is that of v
def Unasked(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(w, 0, 0), {Me.Read(w, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>})

# When an answer waits, the words 3 to 5 of w are those of v, and no other question is there, whose answer would come in its place: the first lane asks for pages of its own only after a turn of the program
def Unread(+waits: Bool, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt({waits == False{} : Bool}, Gc.And(S.Words.both(3n, v, 0, 3n, w, 0, 3n), Unasked(v, w)))

def unasked.same(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +e: {Me.Read(u, 0, 0) == Me.Read(w, 0, 0) : Maybe<&2, U32>}, h: Unasked(v, w)) -> Unasked(v, u):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(w, 0, 0), Some{0}, e, a)}
    case Inr{a}:
      Inr{Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(w, 0, 0), Me.Read(v, 0, 0), e, a)}

# the memory got longer: the first lane had not enough for the others, and asked the host for more after its last turn (Owner.end of ../../Machine/group.bend), while the program asked nothing
def Break.grown(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 0), Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages.are(v, 1, p), Pages.are(w, 1, q)), S.Yes(U32.is_lt(p, q))))))

# The program reads an answer in the first turn after it, and until then the answer stays: waits says whether there is one, next whether there is one after this break. While an answer waits no other memory comes: the first lane takes a turn before it asks the host for the others (unread.more of ./lanes_grow_bond.bend). A break with neither a question nor more memory changes nothing
# that a turn reads, so it is no step of a walk: else a walk could be of any length and stay where it is
def Break.next(+waits: Bool, +v: Mm.Buffers, +w: Mm.Buffers, +next: Bool) -> Data:
  Gc.Alt(Gc.And(S.Control.is(v, 0, 4), {next == True{} : Bool}), Gc.And(Break.grown(v, w), Gc.And({waits == False{} : Bool}, {next == False{} : Bool})))

# the flag behind such a break is that in front of it
def next.same(+waits: Bool, +next: Bool, +a: {waits == False{} : Bool}, +b: {next == False{} : Bool}) -> {next == waits : Bool}:
  Equal.trans(Bool, next, False{}, waits, b, Equal.sym(Bool, waits, False{}, a))

# An instruction that only goes on, with a mark: the lane machine does the work of Rt.slide or Rt.scan there, more than one word in a turn
def Marked(+vs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, pc => Hp.Ex(U32, k => Gc.And(S.Vars.has(vs, Ma.Pc(), pc), Gc.And({Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, Gc.And({U32.and(k, 127) == Ma.Op.number(Ma.Op.go{}) : U32}, {U32.and(k, 128) == 128 : U32})))))

# the own variable i of the lane has the value x: those come after the ones of the machine
def More.has(+more: List<&2, U32>, +i: U32, +x: U32) -> Data:
  {Me.At(U32, more, i, Ma.Vars.count()) == Some{x} : Maybe<&2, U32>}

# Not Marked: 189 is the code of an instruction with a mark. Bulk leaves a cell half moved between two turns, so a lane does no other turn there: a plain one would go on in the middle of the work
def Unmarked(+vs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, pc => Hp.Ex(U32, k => Gc.And(S.Vars.has(vs, Ma.Pc(), pc), Gc.And({Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, {U32.is_eq(U32.and(k, 255), 189) == False{} : Bool}))))

# the words 96 to 99 are for a scan in bulk. Outside of one there is nothing to go on with
def Scan.none(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Link.is(v, two, G.At.follow(), 0), S.Link.is(v, two, G.At.copy(), 0))

# the buffers where a call begins: no scan is open, and control is that of one slice
def Calls.in(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Scan.none(v, two), {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>})

# a turn of the machine may start here
def Turn.may(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Gc.Alt(Unmarked(vs, v), Scan.none(v, two))

# A turn of the machine. No question is open then. The turns of the first module (Ma.Turn) go over a mark as over any other instruction, so a turn at a mark may also be such a one; no cell is half moved then
def Turned(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(v, 0, 0), Turn.may(two, vs, v)), {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>})

# a turn at a mark, of ../../Machine/group.bend
def Bulk(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, xs => Hp.Ex(List<&2, U32>, ys => Gc.And(Gc.And(S.Control.is(v, 0, 0), Marked(vs, v)), Gc.And(Gc.And(More.has(xs, G.On(), 1), Gc.And(More.has(xs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(More.has(xs, G.Goes(), 0), More.has(xs, G.Again(), 0)))),
    Gc.And({List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}, {Me.Code.run(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, xs), v) == Some{Me.St{List.append(&2, U32, ws, ys), u}} : Maybe<&2, Me.St>})))))

# j steps from vs and v to the machine d and the buffers w: turns, those with a mark, and answers of the host. waits, last: whether an answer waits now, and at the end
def Steps.go(j: Nat, +waits: Bool, +last: Bool, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  match j:
    case 0n:
      Gc.And({w == v : Mm.Buffers}, Gc.And(S.Vars.cpu(vs, d), {last == waits : Bool}))
    case 1n+k:
      Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Gc.And(Turned(two, vs, v, ws, u), Steps.go(k, False{}, last, two, ws, u, d, w)))), Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Gc.And(Bulk(two, vs, v, ws, u), Steps.go(k, False{}, last, two, ws, u, d, w)))),
        Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(Break.puts(v, u, two), Break.next(waits, v, u, b)), Steps.go(k, b, last, two, vs, u, d, w))))))

def Steps.on(+j: Nat, +two: Nat, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +last: Bool) -> Data:
  Steps.go(j, False{}, last, two, S.Cpu.vars(c, Gr.U(two)), v, d, w)

def Steps(+j: Nat, +two: Nat, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Bool, last => Steps.on(j, two, c, v, d, w, last))

# The forks that these turns push. Me.Exp.eval looks at the variables after a turn: RL and RH point to the new cell
def Turn.forks() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.new{}))), Ma.And(G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL()))))

# the two halves of a pointer
type Half is Data:
  Half{lo: U32, hi: U32}

def Halfs() -> Data:
  List<&2, Half>

def Half.of(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Halfs():
  match a b:
    case Some{x} Some{y}:
      [Half{x, y}]
    case _ _:
      Nil{}

def Half.if(ok: Bool, +vs: List<&2, U32>) -> Halfs():
  match ok:
    case True{}:
      Half.of(Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0))
    case False{}:
      Nil{}

def Turn.is_fork(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{n}:
      U32.is_eq(U32.and(n, 1), 1)
    case None{}:
      False{}

def Turn.half(+vs: List<&2, U32>, +v: Mm.Buffers) -> Halfs():
  Half.if(Turn.is_fork(Me.Exp.eval(Turn.forks(), 0, vs, v)), vs)

# as Steps.go. hs: the forks, from the first one on. last: whether an answer waits at the end
def Walk.go(j: Nat, +waits: Bool, +last: Bool, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: Halfs()) -> Data:
  match j:
    case 0n:
      Gc.And({hs == Nil{} : Halfs()}, Gc.And({w == v : Mm.Buffers}, Gc.And(S.Vars.cpu(vs, d), {last == waits : Bool})))
    case 1n+k:
      Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(Halfs(), gs => Gc.And(Turned(two, vs, v, ws, u),
        Gc.And({hs == List.append(&2, Half, Turn.half(ws, u), gs) : Halfs()}, Walk.go(k, False{}, last, two, ws, u, d, w, gs)))))), Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Gc.And(Bulk(two, vs, v, ws, u), Walk.go(k, False{}, last, two, ws, u, d, w, hs)))),
          Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(Break.puts(v, u, two), Break.next(waits, v, u, b)), Walk.go(k, b, last, two, vs, u, d, w, hs))))))

def Walk.on(+j: Nat, +two: Nat, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +last: Bool, +hs: Halfs()) -> Data:
  Walk.go(j, False{}, last, two, S.Cpu.vars(c, Gr.U(two)), v, d, w, hs)

def Walk(+j: Nat, +two: Nat, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: Halfs()) -> Data:
  Hp.Ex(Bool, last => Walk.on(j, two, c, v, d, w, last, hs))

# THE WALK STAYS IN ITS CALL
# Walk says that the machine came from the start of the call c to where the lane is, and not that it is in c still: a walk may go on through the next call. The lane takes each jump to one as a new c. So:
# it comes to no function of the program. The ways to the start of one are a call, the end of a collection, and Rt.eval when it goes into itself: each begins a new walk.
# This speaks of where the machine is, not of the jumps that the lane machine looks at: a jump on a frame that is no fork is a turn as one lane does it

# those that a call of Flow goes to (Ss.Call.fn): the blocks, and four of the runtime
def Fns(bs: S.Blocks()) -> List<&2, Nt.Fn>:
  match bs:
    case Nil{}:
      [Nt.Fn.rt{Slt.Rt.done()}, Nt.Fn.rt{Slt.Rt.eval()}, Nt.Fn.rt{Slt.Rt.apply(False{})}, Nt.Fn.rt{Slt.Rt.apply(True{})}, Nt.Fn.rt{Rt.Rt.call(False{})}, Nt.Fn.rt{Rt.Rt.call(True{})}]
    case Con{Fl.Block{f, _, _, _}, rest}:
      Con{f, Fns(rest)}

def Place.is(m: Maybe<&2, U32>, +pc: U32) -> Bool:
  match m:
    case Some{at}:
      U32.is_eq(pc, U32.inc(at))
    case None{}:
      False{}

# one of fs starts at pc
def Starts.at(fs: List<&2, Nt.Fn>, +ps: Pl.Places, +pc: U32) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), pc) || Starts.at(rest, ps, pc)

def Starts.nums(n: Lr.Nums, +fs: List<&2, Nt.Fn>, +pc: U32) -> Bool:
  match n:
    case Lr.Nums{ps, _, _}:
      Starts.at(fs, ps, pc)

# the machine is at the start of a function of the program, and in no call of the runtime
def Enters(g: Prog, d: S.Cpu) -> Bool:
  match g d:
    case Prog{bs, n, _, _, _, _} S.Cpu{pc, _, _, sp, _}:
      U32.is_eq(sp, 1) && Starts.nums(n, Fns(bs), pc)

# The machine is in the call still, and not behind the return of it: the return at the depth 1 goes to the depth 0
def Above(d: S.Cpu) -> Data:
  match d:
    case S.Cpu{_, _, _, sp, _}:
      {U32.is_eq(sp, 0) == False{} : Bool}

# the number k of an instruction that goes on in its function, and calls none: a load, a test whether two words are the same or whether they are not, and the status for the host
def Exits.op(+k: U32) -> Data:
  Gc.Alt({U32.and(k, 127) == Ma.Op.number(Ma.Op.load{}) : U32}, Gc.Alt({U32.and(k, 127) == Ma.Op.number(Ma.Op.eq{}) : U32}, {U32.and(k, 127) == Ma.Op.number(Ma.Op.host{}) : U32}))

# The run of the program gave its result, or the driver has no more memory (Rt.collect returns at the depth 1). The machine is at the depth 0, in the code of Turn.out of ../../Link/impl.bend that says the status to the host. Behind the last instruction
# of this code, which said 5, there is no instruction of it: there the next function begins, with the number of its words. No turn starts there
def Exits(d: S.Cpu, +u: Mm.Buffers) -> Data:
  match d:
    case S.Cpu{pc, _, _, sp, _}:
      Gc.And({sp == 0 : U32}, Gc.Alt(S.Control.is(u, 0, 5), Hp.Ex(U32, k => Gc.And({Me.Read(u, 3, pc) == Some{k} : Maybe<&2, U32>}, Exits.op(k)))))

# behind a turn of the walk the machine is in the call, or on its way to the end of the turn of the host
def Within.call(+d: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Above(d), Exits(d, u))

def Rests(+g: Prog, +d: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And({Enters(g, d) == False{} : Bool}, Within.call(d, u))

# not 0 when a helper gives up at this instruction: it writes a word of the arrays, or reads one that it does not have (Alone and Arrays of ../../Machine/group.bend)
def Gives.out() -> Sh.Exp:
  Ma.Join(G.Op.is(Ma.Op.flat_set{}), Ma.And(G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)))))

# After a turn of the lane l, ws and u: a helper did not give up there, so the turn was at no such instruction
def Poor(l: Nat, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      {Me.Exp.eval(Gives.out(), 0, ws, u) == Some{0} : Maybe<&2, U32>}

def Inside(+l: Nat, +g: Prog, +vs: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Gc.And(Poor(l, vs, u), Hp.Ex(S.Cpu, d => Gc.And(S.Vars.cpu(vs, d), Rests(g, d, u))))

# A turn with a mark goes from the word pc to the word q and stays in its function: it is the mark of Rt.slide or Rt.scan, or the one with the number 3, and the machine goes on where the instruction says (its word 3). The turn at the front of a block may also go
# to the early copy of the block (Go.early of ../../Machine/group.bend): there the lane is at a new call, and no walk goes over it
def Stays(+v: Mm.Buffers, +pc: U32, +q: U32) -> Data:
  Gc.Alt({Mk.At(v, pc) == True{} : Bool}, Hp.Ex(U32, n => Gc.And(Gc.And(Gc.And({Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}, {Me.Read(v, 3, U32.add(pc, 1)) == Some{3} : Maybe<&2, U32>}), {Me.Read(v, 3, U32.add(pc, 3)) == Some{n} : Maybe<&2, U32>}), {q == U32.add(pc, n) : U32})))

def Bulk.stays(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>) -> Data:
  Hp.Ex(U32, pc => Hp.Ex(U32, q => Gc.And(S.Vars.has(vs, Ma.Pc(), pc), Gc.And(S.Vars.has(ws, Ma.Pc(), q), Stays(v, pc, q)))))

# as Walk.go, and no turn comes to a function of the program
def Within.go(j: Nat, +waits: Bool, +last: Bool, +l: Nat, +g: Prog, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: Halfs()) -> Data:
  match j:
    case 0n:
      Gc.And({hs == Nil{} : Halfs()}, Gc.And({w == v : Mm.Buffers}, Gc.And(S.Vars.cpu(vs, d), {last == waits : Bool})))
    case 1n+k:
      Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(Halfs(), gs => Gc.And(Gc.And(Turned(Prog.two(g), vs, v, ws, u), Inside(l, g, ws, u)),
        Gc.And({hs == List.append(&2, Half, Turn.half(ws, u), gs) : Halfs()}, Within.go(k, False{}, last, l, g, ws, u, d, w, gs)))))), Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(Bulk(Prog.two(g), vs, v, ws, u), Bulk.stays(vs, v, ws)), Within.go(k, False{}, last, l, g, ws, u, d, w, hs)))),
          Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(Break.puts(v, u, Prog.two(g)), Gc.And(Break.next(waits, v, u, b), Served(l, v, u))), Within.go(k, b, last, l, g, vs, u, d, w, hs))))))

# After a turn the variables still say what it did. Not 0: it gave a value to a frame, but not that of a collection, or it went to a function of a def (the mark of ../../Machine/group.bend). These are the jumps where Before
# there leaves Goes. The other ways to the start of a function are the collection, and the jumps of the runtime
def Sure() -> Sh.Exp:
  Ma.Join(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920))), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(Ma.Op.number(Ma.Op.jump_one{}))), Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(Ma.Op.number(Ma.Op.jump_two{}))))))

# After such a turn: not 0 when a collection went back to its function. The lane begins a new walk there, since the collection may have dropped some of the frames that it watches (Collected of ../../Machine/group.bend)
def Back() -> Sh.Exp:
  Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), Ma.K(1920)))

# a turn of a collection that is not at its end: its jump is not sure, and it is not the return to the function (Back). The return begins a new walk
def Gathering(+ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Gc.And({Me.Exp.eval(Sure(), 0, ws, u) == Some{0} : Maybe<&2, U32>}, {Me.Exp.eval(Back(), 0, ws, u) == Some{0} : Maybe<&2, U32>})

# as Steps.go, from the start of a collection to a place before its end
def Collects.go(j: Nat, +waits: Bool, +last: Bool, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  match j:
    case 0n:
      Gc.And({w == v : Mm.Buffers}, Gc.And(S.Vars.cpu(vs, d), {last == waits : Bool}))
    case 1n+k:
      Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(Turned(two, vs, v, ws, u), Gathering(ws, u)), Collects.go(k, False{}, last, two, ws, u, d, w)))), Gc.Alt(Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(Bulk(two, vs, v, ws, u), Bulk.stays(vs, v, ws)), Collects.go(k, False{}, last, two, ws, u, d, w)))),
        Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(Break.puts(v, u, two), Gc.And(Break.next(waits, v, u, b), Served(0n, v, u))), Collects.go(k, b, last, two, vs, u, d, w))))))

def Collects.on(+j: Nat, +two: Nat, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +last: Bool) -> Data:
  Collects.go(j, False{}, last, two, S.Cpu.vars(c, Gr.U(two)), v, d, w)

# as Walk.on, and the walk stays in its call: no turn comes to a function of the program, with a fork or without. At such a start the next call begins
def Since(+j: Nat, +l: Nat, +g: Prog, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +last: Bool, +hs: Halfs()) -> Data:
  Within.go(j, False{}, last, l, g, S.Cpu.vars(c, Gr.U(Prog.two(g))), v, d, w, hs)

# the words of the places ps are in m what they are in k
def Stay(ps: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, +k: List<&2, Nt.Wd>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And({Hp.Mem.words(n, m, a) == Hp.Mem.words(n, k, a) : List<&2, Nt.Wd>}, Stay(rest, m, k))

# where the lane l never writes, but for the bottom frame: all that is shown, the notes, and what the others have. A record is a note too: its halves are words that no turn
# reads or writes, but those of the jumps that have to do with forks. The first lane may get more words at the end of its memory; those are in none of these places
def Lane.apart(+l: Nat, +y: Rt.Layout, c: S.Cells) -> List<&2, Gc.Spot>:
  match c:
    case S.Cells{_, +shown, +notes, +ss}:
      List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(P.Lanes.less(ss, l), y)))

# and with the bottom frame, and the word Spare.kept: no block writes it, only the turns that note a fork or take a value away
def Lane.others(+l: Nat, +y: Rt.Layout, +c: S.Cells) -> List<&2, Gc.Spot>:
  Con{Gc.Spot{2n, 2n}, Con{Gc.Spot{Nat.sub(Rt.Layout.start(y), 1n), 1n}, Lane.apart(l, y, c)}}

def Words.last(ws: List<&2, Nt.Wd>, w: Nt.Wd) -> Nt.Wd:
  match ws:
    case Nil{}:
      w
    case Con{v, rest}:
      Words.last(rest, v)

# the last but one
def Words.near(ws: List<&2, Nt.Wd>, w: Nt.Wd) -> Nt.Wd:
  match ws:
    case Nil{}:
      w
    case Con{_, Nil{}}:
      w
    case Con{v, Con{u, rest}}:
      Words.near(Con{u, rest}, v)

# the word of ws, with which c is called, that points to its frames. After it comes only the word that says that an argument is dead
def Call.word(c: Ss.Call, ws: List<&2, Nt.Wd>) -> Nt.Wd:
  match c:
    case Ss.Call.block{_, Fl.Way.fun{True{}}, _, _}:
      Words.near(ws, Nt.Wd.none{})
    case _:
      Words.last(ws, Nt.Wd.none{})

# the frame 0 of a slice: in that of the first lane, where the turn of the program made its call, the place of this call (the instruction 8 of Turn.out, behind the word of its arguments); a helper has none, and no pages of its own
def Ground.frame(l: Nat, +n: Lr.Nums, +top: Nat, +v: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Hp.Ex(U32, t => Hp.Ex(Bool, bank => Gc.And(Lr.Place.at(n, Lk.Fn.turn(), t), Gc.And(S.Control.is(v, 64, U32.add(t, 33)), S.Control.is(v, 65, Gr.U(Fr.Fp(0n, top, bank)))))))
    case 1n+_:
      Gc.And(Gc.And(S.Control.is(v, 64, 0), S.Control.is(v, 65, 0)), Gc.And(Gc.And(S.Control.is(v, 32, 0), S.Control.is(v, 34, 0)), Gc.And(S.Control.is(v, 36, 0), S.Control.is(v, 38, 0))))

# a helper has no arrays in its memory either
def Bare(l: Nat, +m: List<&2, Nt.Wd>) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Ho.Flat.none(m)

# no question is open, and no answer is left. In a slice the word 5 may have another value then, that is for the host (Owner.end of ../../Machine/group.bend): no turn reads it, so the walk may start without it. The word 1 may be any: in the module of many lanes it is 1, and no turn writes it
def Calm(+v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 0), S.Control.is(v, 5, 0))

# as S.Call.at, with the marks of the headers in the memory. w: the word of the frames
# the most pages that a memory may have
def Pages.most() -> Nat:
  U32.to_nat(Gc.Pages.most())

# the most pages that a buffer has: its size in bytes is a U32
def Pages.all() -> Nat:
  U32.to_nat(65535)

# the high half of the register that a stop or a new space writes in part. Those of to and full may be 1: the old space may end near 4 GB
def Highs.zero(+v: Mm.Buffers) -> Data:
  S.Control.is(v, 57, 0)

def Space.old(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, _, old, _, _}:
      old

# the words that a word with the high half 0 names
def Words.low() -> Nat:
  Nat.mul(U32.to_nat(65536), Nt.Page.words())

# A helper turns no word with a high half that is not 0 into a register (../../Link/proofs/asked.bend), so its collections may not come near 4 GB: to and full get as much as its memory may hold, twice, and the slack.
# This is so since the pages that are free behind the pieces are more than that (Spare.pages). The first lane has no such bound: its old space ends where the memory does
def Space.low(s: S.Space) -> Data:
  match s:
    case S.Space{_, _, +base, _, Gc.Regs{_, _, +from, +to, _, _, +end, _}, _}:
      Gc.And(Gc.And(Gc.Le(1n+Gc.Wd.place(from), Words.low()), Gc.Le(1n+Gc.Wd.place(to), Words.low())), Gc.Le(1n+Nat.add(U32.to_nat(G.Slack()), Nat.add(end, Nat.sub(end, base))), Words.low()))

def Helper.low(l: Nat, +s: S.Space) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Space.low(s)

def Call.at(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space) -> Data:
  match x cs:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cells{+m, +shown, _, _}:
      Hp.Ex(Bool, bank => Hp.Ex(U32, at => Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And(Gc.And({sp == 1 : U32}, Gc.And({fp == Gr.U(Fr.Fp(1n, top, bank)) : U32}, {alt == Gr.U(Fr.Alt(1n, top, bank)) : U32})),
        Gc.And(Lr.Place.at(n, Ss.Call.fn(c), at), Gc.And({pc == U32.inc(at) : U32},
          Gc.And(Ls.Words(ws, n, v, 0, Fr.Fp(1n, top, bank)), Gc.And(Gc.And({w == Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(c), ws)), Gc.And(Lw.Words(m, n, ms, v, 1, 0n), Gc.And(S.Space.at(n, v, s), Gc.And(Gc.And(S.Space.is_tight(s), Gc.And(Gc.And(Highs.zero(v), Helper.low(l, s)), Ls.Has(n, Nt.Wd.adr{Space.old(s)}, v, 0, 28n))), Gc.And(S.Arrays.at(l, n, v, m, s), Gc.And(Ah.Flats(m, Pages.most()), Gc.And({acc == 4294967295 : U32}, Gc.And(Calm(v), Gc.And(Ground.frame(l, n, top, v), Bare(l, m)))))))))))))))))

def Prog.calls(g: Prog, +l: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space) -> Data:
  match g:
    case Prog{_, +n, _, +top, _, +ms}:
      Call.at(n, ms, top, l, c, w, x, v, cs, s)

# as S.On
def On(+js: S.Frames(), +fs: S.Frames()) -> Data:
  Hp.Ex(S.Frames(), us => {js == List.append(&2, Fl.Frame, us, fs) : S.Frames()})

# What a lane watches
# -------------------
#
# The words that were there at the call are said of the memory at the call. What the lane noted since then is a new cell, so only its pointer is said, and that it is one of the forks of
# these turns, in their order.

# how many frames the last one of these entries waits on, or n without one
def Entries.deep(es: List<&2, S.Entry>, n: Nat) -> Nat:
  match es:
    case Nil{}:
      n
    case Con{e, rest}:
      Entries.deep(rest, S.Entry.depth(e))

# each is one of the frames of the call c, above the frame before it, and the first one is above the k frames of the last entry
def Noted.fine(xs: List<&2, S.Noted>, +c: Ss.Call, +k: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{S.Noted{+f, +fs}, rest}:
      Gc.And(Gc.And(On(S.Call.frames(c), Con{f, fs}), Gc.Le(k, List.length(&2, Fl.Frame, fs))), Noted.fine(rest, c, 1n+List.length(&2, Fl.Frame, fs)))

# the frame below the one that w points to
def Frame.next(+m: List<&2, Nt.Wd>, w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      Nt.Mem.get(m, 1n+a)
    case _:
      Nt.Wd.none{}

# the word that points to the frame after i others, from w on
def Frame.down(i: Nat, +m: List<&2, Nt.Wd>, w: Nt.Wd) -> Nt.Wd:
  match i:
    case 0n:
      w
    case 1n+p:
      Frame.down(p, m, Frame.next(m, w))

# The words from a on point to the frames of each of xs in the chain of frames: w points to the n frames of the call. The machine compares pointers, so it must be the same cell and not
# one with the same tree. A call that gives a value to a frame still has the word of this frame, and its function takes the frame. So a frame that just got its value is the first one here
def Watched.at(xs: List<&2, S.Frames()>, +m: List<&2, Nt.Wd>, +y: S.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +n: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+fs, rest}:
      +k = List.length(&2, Fl.Frame, fs)
      Gc.And(Gc.And(S.Holds(m, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, a)), Gc.And(Gc.Le(k, n), {Nt.Mem.get(m, a) == Frame.down(Nat.sub(n, k), m, w) : Nt.Wd})),
        Watched.at(rest, m, y, shown, 1n+a, w, n))

def Note.put(+a: Nat, +i: U32, +x: U32, +v: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  Me.Write(v, 1, U32.add(Ls.At(a), i), x)

# v with the pointers xs in the words from a on
def Halves.put(xs: Halfs(), +a: Nat, v: Maybe<&2, Mm.Buffers>) -> Maybe<&2, Mm.Buffers>:
  match xs:
    case Nil{}:
      v
    case Con{Half{+lo, +hi}, rest}:
      Halves.put(rest, 1n+a, Maybe.bind(&2, Mm.Buffers, Mm.Buffers, v, +u => Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Note.put(a, 0, lo, u), w => Note.put(a, 1, hi, w))))

# ys are the first ones of xs
def Halves.start(ys: Halfs(), +xs: Halfs()) -> Data:
  Hp.Ex(Halfs(), zs => {xs == List.append(&2, Half, ys, zs) : Halfs()})

# u with the frames ys noted, behind n others, and how many there are now
def Notes.put(ys: Halfs(), +n: Nat, +s: S.Space, u: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  match ys:
    case Nil{}:
      Some{u}
    case Con{+h, +rest}:
      Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Halves.put(Con{h, rest}, S.Space.watch(s, n), Some{u}), t => Note.put(Nat.sub(S.Space.watch(s, 0n), 1n), 0, Gr.U(Nat.add(n, 1n+List.length(&2, Half, rest))), t))

# The last word of the list is none of them: the start of each dispatch writes what is there already (Cap.now of ./lanes_sees.bend)
def Notes.kept(+ys: Halfs(), +n: Nat, +s: S.Space, +u: Mm.Buffers, +t: Mm.Buffers) -> Data:
  Gc.And({Notes.put(ys, n, s, u) == Some{t} : Maybe<&2, Mm.Buffers>}, Gc.Le(Nat.add(n, List.length(&2, Half, ys)), 24n))

# how many frames the lane watched at the call: the one of its own work, the offers, and those that it noted
def Task.count(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> Nat:
  Nat.add(Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), List.length(&2, S.Noted, xs))

# an open offer, or an entry that is none: nobody has it
def Entries.wait(es: List<&2, S.Entry>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry{_, _, S.Phase.open{}, _}, rest}:
      Entries.wait(rest)
    case Con{S.Entry.closed{_, _}, rest}:
      Entries.wait(rest)
    case Con{S.Entry{_, _, _, _}, _}:
      Empty

# a lane has words for so many offers, with its own work
def Offers.most() -> Nat:
  8n

# the word 45 counts all offers with the own work. With 8 of them it may count frames that the lane only watches too, up to the word 20. The word 44 counts those before the first one that may still be on a board: no open one is among them, and those after it are open or closed
def Entries.count(+v: Mm.Buffers, +two: Nat, +o: Nat, +es: List<&2, S.Entry>) -> Data:
  Hp.Ex(List<&2, S.Entry>, ds => Hp.Ex(List<&2, S.Entry>, os => Gc.And({es == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}, Gc.And({S.Entries.open(ds) == Nil{} : List<&2, Nat>}, Gc.And(Entries.wait(os),
    Gc.And(Gc.Le(Nat.add(o, List.length(&2, S.Entry, es)), Offers.most()), Gc.And(S.Link.is(v, two, 44, Gr.U(Nat.add(o, List.length(&2, S.Entry, ds)))), Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, 45, x),
      Gc.Alt({x == Gr.U(Nat.add(o, List.length(&2, S.Entry, es))) : U32}, Gc.And({Nat.add(o, List.length(&2, S.Entry, es)) == Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y))))))))))))))))

def Frames.last(xs: List<&2, S.Frames()>, x: Maybe<&2, S.Frames()>) -> Maybe<&2, S.Frames()>:
  match xs:
    case Nil{}:
      x
    case Con{y, rest}:
      Frames.last(rest, Some{y})

# The word 21 says whether the call gives a value to the last frame that the lane watches, so that the next jump is the call beside. A lane that enters the frame of its own work does
# who waits watches the frames of its offers, and no others
def Joined(+v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, 20, x), Gc.And(S.Link.is(v, two, 44, x), S.Yes(U32.is_lt(0, x)))))

# or the call gives its value to another frame, or to none. The function of the call takes this frame, so the word of a watched one would point to nothing at the next call
def Call.spares(c: Ss.Call, w: Maybe<&2, S.Frames()>) -> Data:
  match c w:
    case Ss.Call.block{_, Fl.Way.frame{}, _, +fs} Some{+gs}:
      Gc.Le(List.length(&2, Fl.Frame, gs), List.length(&2, Fl.Frame, fs))
    case _ _:
      Unit

# The word 21, and which of the two it says
def Join.now(+v: Mm.Buffers, +two: Nat, +c: Ss.Call, +own: Bool, +xs: List<&2, S.Frames()>) -> Data:
  Gc.Alt(Gc.And(S.Link.is(v, two, 21, 1), Gc.And(Joined(v, two), S.Call.enters(c, Frames.last(xs, None{})))), Gc.And(S.Link.is(v, two, 21, 0), Gc.And({own == False{} : Bool}, Call.spares(c, Frames.last(xs, None{})))))

# the words of the list of watched frames: how many there are, and in the last one of its room how many fewer than 64 a collection may keep
def Room.now(+m: List<&2, Nt.Wd>, +s: S.Space, +n: Nat) -> Data:
  Gc.And({Nt.Mem.get(m, Nat.sub(S.Space.watch(s, 0n), 1n)) == Nt.Wd.num{n} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, S.Space.watch(s, 958n)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(n, 24n)))))

# with the pieces, in a stop, and in the mode new, a collection keeps 64 frames, and else 40
def Room.keeps(+m: List<&2, Nt.Wd>, +s: S.Space, +x: Nat) -> Data:
  {Nt.Mem.get(m, S.Space.watch(s, 958n)) == Nt.Wd.num{x} : Nt.Wd}

# the phase of the last entry
def Entry.phase(e: S.Entry) -> S.Phase:
  match e:
    case S.Entry{_, _, p, _}:
      p
    case S.Entry.closed{_, _}:
      S.Phase.open{}

def Entries.phase(es: List<&2, S.Entry>, d: S.Phase) -> S.Phase:
  match es:
    case Nil{}:
      d
    case Con{e, rest}:
      Entries.phase(rest, Entry.phase(e))

def Last.given(+es: List<&2, S.Entry>) -> Data:
  {Entries.phase(es, S.Phase.given{}) == S.Phase.given{} : S.Phase}

# The next jump is the call beside only for the own work of the lane, or for an offer that another lane has. For an offer whose call beside the lane runs itself (the phase self), a value that comes to the frame does not set the word 21
def Join.given(+v: Mm.Buffers, +two: Nat, +es: List<&2, S.Entry>) -> Data:
  Gc.Alt(S.Link.is(v, two, 21, 0), Last.given(es))

# as S.Task.words: what the task watches, and the words of its slice. ys: what it noted since the call. The count in the list is that at the call
def Task.words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: Halfs(), +v: Mm.Buffers, +two: Nat, cs: S.Cells, +s: S.Space) -> Data:
  match cs:
    case S.Cells{+m, +shown, _, _}:
      +n = Task.count(own, es, xs)
      +fs = S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs)))
      Gc.And(Entries.count(v, two, S.Own.count(own), es), Gc.And(S.Link.is(v, two, 20, Gr.U(Nat.add(n, List.length(&2, Half, ys)))), Gc.And(S.Own.at(own, v, two), Gc.And(S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
        Gc.And(Gc.And(Join.now(v, two, c, S.Call.is_own(own, c), fs), Join.given(v, two, es)), Gc.And(Room.now(m, s, n), Watched.at(fs, m, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c)))))))))

# A task that waits: it gave all its offers, and the last frame that it watches is the one below the call beside, which c, the start of this call, has
def Waits.words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: List<&2, S.Entry>, +gs: S.Frames(), cs: S.Cells, +s: S.Space) -> Data:
  match cs:
    case S.Cells{+m, +shown, _, _}:
      Gc.And(Room.now(m, s, Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es))),
        Watched.at(S.Watched.own(own, False{}, List.append(&2, S.Frames(), S.Watched.entries(es, Nil{}), [gs])), m, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))))

# and the words of its entries: those of the offers, and the last one, of the offer id
def Waits.at(+v: Mm.Buffers, +two: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +id: Nat) -> Data:
  +k = Nat.add(S.Own.count(own), List.length(&2, S.Entry, es))
  Gc.And(Gc.And(Gc.Le(1n+k, Offers.most()), {S.Entries.open(es) == Nil{} : List<&2, Nat>}), Gc.And(S.Own.at(own, v, two), Gc.And(S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), S.Bytes(id)), S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(k))), 5)))))

def Comes.above(+bs: S.Blocks(), +s: Fl.Step, +t: Fl.Step, +fs: S.Frames()) -> Data:
  Hp.Ex(Nat, n => Gc.And({Fl.State.run(n, bs, s) == t : Fl.Step}, Ss.Above(Nat.sub(n, 1n), bs, s, fs)))

def Scan.same(+u: Mm.Buffers, +v: Mm.Buffers, +two: Nat) -> Data:
  S.Words.both(4n, u, 0, Nat.add(Sl.Slice.links(two), 96n), v, 0, Nat.add(Sl.Slice.links(two), 96n))

# the state u ends its block with some call that has the frames of c. It need not be c: Rt.eval of a constructor goes over into Rt.eval of its pair, and then u evaluates the constructor and c is the other one (./lanes_leaves_makes.bend)
def Tells(+u: Fl.State, +c: Ss.Call) -> Data:
  Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(u) == Some{e} : Maybe<&2, Ss.Call>}, {S.Call.frames(e) == S.Call.frames(c) : S.Frames()}))

# From the start of the call beside r on the frames fs, its block ends in a state that makes the call c. The state is named, since a frame waits where a block ends (lanes_live.bend)
def Makes(+bs: S.Blocks(), +r: Nc.Beside, +fs: S.Frames(), +c: Ss.Call) -> Data:
  Gc.And(Comes.above(bs, S.Beside.go(r, fs), Ss.Call.step(bs, c), Nc.Beside.frames(r, fs)), Gc.And(On(S.Call.frames(c), Nc.Beside.frames(r, fs)),
    Hp.Ex(Fl.State, u => Gc.And(Comes.above(bs, S.Beside.go(r, fs), Fl.Step.next{u}, Nc.Beside.frames(r, fs)), Tells(u, c)))))

# a helper reads 0 in place of the first words of the arrays, also at the end of its walk: it gives up when it would write one
def Arrays.none(l: Nat, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      S.Words.zero(17n, w, 2)

# At its call a helper has all that it sees, and its own places, in the memory of that time. The host may give more memory before the call ends, and then the first lane makes places there: those are not in the memory of this call
def Helper.far(l: Nat, +y: Rt.Layout, +u: Mm.Buffers, +ks: List<&2, Gc.Spot>, +s: S.Space) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Gc.And(Hp.Ex(U32, q => Pages.are(u, 1, q)), Hp.Ex(U32, n => Gc.And({W.Size(u, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(List.append(&2, Gc.Spot, ks, S.Space.spans(y, s)), 0n, U32.to_nat(U32.shrn(n, 1n))))))

# HOW FAR THE FIRST LANE IS, for the progress of a turn (./lanes_went.bend): so many turns since the start of its call, or so many before it on the way back, or so many since it began to collect for a call that it then makes again.
# again: the call started again after a collection (Roomed). last: the last step was an answer of the host, and no turn has read it yet (Unread)
type Far is Data:
  Far.on{again: Bool, n: Nat, last: Bool}
  Far.to{n: Nat}
  Far.gathers{n: Nat, last: Bool}

# X, and when i names the number of the first lane, it is f. Each clause of the state that knows the walk of a lane has a form .far with this i, and its plain name asks for no number
def Asked(i: Maybe<&2, Far>, l: Nat, +f: Far, X: Data) -> Data:
  match i l:
    case None{} _:
      X
    case Some{+g} 0n:
      Gc.And({g == f : Far}, X)
    case Some{_} 1n+_:
      X

# the registers of the heap
def Space.heap(s: S.Space) -> Gc.Regs:
  match s:
    case S.Space{_, _, _, _, r, _}:
      r

# again: a collection made room for the call c, and the call started again. So it does not ask for it a second time
def Roomed(+again: Bool, +g: Prog, +c: Ss.Call, +s: S.Space) -> Data:
  Gc.Alt({again == False{} : Bool}, {Ak.Asks(Ak.Call.room(Prog.blocks(g), c), Space.heap(s)) == False{} : Bool})

def Roomed.and(-R: Data, -A: Data, -B: Data, f: A -> B, h: Gc.And(R, A)) -> Gc.And(R, B):
  match h:
    case Tuple{r, a}:
      (r, f(a))

# As S.Lane.runs, with answers of the host. t is what the turns since the call left, with the notes. m, ks: the memory and the shown cells of the time of the call, see ./lanes_sees.bend
def Lane.goes.far(+i: Maybe<&2, Far>, g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  match g:
    case Prog{+bs, +n, +y, +top, +two, +ms}:
      Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(List<&2, Gc.Spot>, ks => Hp.Ex(Nat, j => Hp.Ex(Halfs(), hs => Hp.Ex(Nt.Wd, k => Hp.Ex(Bool, last => Hp.Ex(Bool, again => Asked(i, l, Far.on{again, j, last}, Gc.And(Roomed(again, Prog{bs, n, y, top, two, ms}, c, s),
        Gc.And(Gc.And(Gc.And(Calls.in(u, two), Helper.far(l, y, u, ks, s)), Call.at(n, ms, top, l, c, k, x, u, Se.Cells.seen(cs, m, ks), s)), Gc.And(Since(j, l, Prog{bs, n, y, top, two, ms}, x, u, z, w, last, hs), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Gc.And(Status.now(l, two, w, v), Unread(last, w, v)), Arrays.none(l, w))),
          Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(Halfs(), ys => Hp.Ex(Mm.Buffers, t => Gc.And(Noted.fine(xs, c, Entries.deep(es, S.Own.depth(own))), Gc.And(Halves.start(ys, hs), Gc.And(Notes.kept(ys, Task.count(own, es, xs), s, w, t),
            Gc.And(Gc.And(Se.Lane.held(l, y, ks, cs, s, m, t, v, two), Scan.same(t, v, two)), Task.words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), s))))))))))))))))))))))))

def Lane.goes(g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Lane.goes.far(None{}, g, l, own, c, es, cs, s, v)

# The bit i of the word rs says that the offer i, of those from the number i on, has its value. No other bit is there
def Ready.bits(es: List<&2, S.Entry>, +i: Nat, +rs: U32, +said: List<&2, Nat>) -> Data:
  match es:
    case Nil{}:
      {U32.shrn(rs, i) == 0 : U32}
    case Con{S.Entry.closed{_, _}, rest}:
      Gc.And({As.Bit(i, rs) == False{} : Bool}, Ready.bits(rest, 1n+i, rs, said))
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And(Gc.Alt({As.Bit(i, rs) == False{} : Bool}, S.Yes(S.Nats.has(said, id))), Ready.bits(rest, 1n+i, rs, said))

def Own.bit(o: Nat, +rs: U32) -> Data:
  match o:
    case 0n:
      Unit
    case 1n+_:
      {As.Bit(0n, rs) == False{} : Bool}

def Ready.now(+rs: U32, +o: Nat, +es: List<&2, S.Entry>, +said: List<&2, Nat>) -> Data:
  Gc.And(Own.bit(o, rs), Ready.bits(es, o, rs, said))

# the word 103 of the lane that has the task
def Ready.of(+v: Mm.Buffers, +two: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +said: List<&2, Nat>) -> Data:
  Hp.Ex(U32, rs => Gc.And(S.Link.is(v, two, G.At.ready(), rs), Ready.now(rs, S.Own.count(own), es, said)))

# As S.Lane.jumps: one more turn, and the lane is at the start of the call beside, r on fs. own, es: what the task has
def Lane.jumps(g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +x: S.Cpu, +u: Mm.Buffers, +cs: S.Cells, +s: S.Space) -> Data:
  match g:
    case Prog{+bs, +n, _, +top, +two, +ms}:
      +gs = Nc.Beside.frames(r, fs)
      +cs2 = S.Cells.with(cs, S.Mem.of(l, S.Cells.mem(cs)))
      Hp.Ex(Ss.Call, c => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, w => Gc.And(Makes(bs, r, fs, c), Gc.And(S.Call.suits(bs, c),
        Gc.And(S.Turns(1n, Gr.U(two), x, u, z, w), Gc.And(Scan.none(u, two), Hp.Ex(Nt.Wd, k => Gc.And(Call.at(n, ms, top, l, c, k, z, w, cs2, s), Waits.words(own, c, k, es, gs, cs2, s))))))))))

# where the space of a lane starts, and its watched frames, in the registers of the lane
def Space.regs(+n: Lr.Nums, +v: Mm.Buffers, s: S.Space) -> Data:
  match s:
    case S.Space{+start, _, +base, _, _, _}:
      Gc.And(Ls.Has(n, Nt.Wd.adr{start}, v, 0, 20n), Ls.Has(n, Nt.Wd.adr{base}, v, 0, 27n))

# the places of a lane without a task, and that its registers are addresses: Clean of ../../Machine/group.bend needs no more
def Space.idle(+n: Lr.Nums, +v: Mm.Buffers, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      Cc.Idle(n, v, start, lim, base, old, end, next)

# and the two words of its watched frames that count are numbers, in the memory and in the buffer: Top writes their low halves only
def Room.rests(+n: Lr.Nums, cs: S.Cells, +v: Mm.Buffers, +s: S.Space) -> Data:
  match cs:
    case S.Cells{+m, _, _, _}:
      Gc.And(Space.idle(n, v, s), Gc.And(Hp.Ex(Nat, k => Room.now(m, s, k)),
        Hp.Ex(Nat, a => Hp.Ex(Nat, x => Gc.And(Ls.Has(n, Nt.Wd.num{a}, v, 1, Nat.sub(S.Space.watch(s, 0n), 1n)), Ls.Has(n, Nt.Wd.num{x}, v, 1, S.Space.watch(s, 958n)))))))

# The first lane asks the host for nothing, and will not before it goes on in the program: it is not short of memory, the program has no question, and it does not wait for its pieces. The host makes no buffer longer then. Leave and Back.go of
# ../../Machine/group.bend take the wish for memory back
def Silent(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {U32.is_eq(m, G.Mode.asked()) == False{} : Bool})), Gc.And(S.Link.is(v, two, G.At.short(), 0), S.Link.is(v, two, G.At.asks(), 0)))

# The first lane on its way back to the checkpoint. It owes no half of a record either: Forget of ../../Machine/group.bend has written the 0, and no turn on that way says a record. A half that it still said would change a note, and the
# memory from which it reads the arguments of the call has to stay as the checkpoint has it
def Silent.back(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Silent(v, two), S.Link.is(v, two, G.At.echo(), 0))

def Silent.lane(l: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match l:
    case 0n:
      Silent(v, two)
    case 1n+_:
      Unit

# the program asks for no pages of the arrays
def Asks.flat.no(+v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, a => Gc.And(S.Link.is(v, two, G.At.asks(), a), {U32.is_eq(a, 2) == False{} : Bool}))

# Top of ../../Machine/group.bend has written how many entries the lane has: this is the count k in the room of its watched frames
def Room.count(+n: Lr.Nums, +k: Nat, +u: Mm.Buffers, +s: S.Space) -> Data:
  Ls.Has(n, Nt.Wd.num{k}, u, 1, Nat.sub(S.Space.watch(s, 0n), 1n))

# A lane that works for an offer has nothing left to say, also when it is about to leave: what it owes of an older value it says before it takes work. When it gives its offer up, it owes that instead
def Own.silent(own: Maybe<&2, S.Own>, +v: Mm.Buffers, +two: Nat) -> Data:
  match own:
    case None{}:
      Unit
    case Some{_}:
      S.Link.is(v, two, G.At.echo(), 0)

# as S.Lane.leaves. m, ks: as in Lane.goes. When the lane has turns again, Top writes the count once more: it is there already. The lane may give its offer up, and somebody else may end it: then it has no task any more, and nobody cleans its registers. So they say a space without a task already
def Lane.leaves(+g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  +two = Prog.two(g)
  +k = Gr.U(Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)))
  Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(List<&2, Gc.Spot>, ks => Gc.And(Se.Lane.held(l, Prog.layout(g), ks, cs, s, m, u, v, two), Gc.And(Scan.same(u, v, two), Gc.And(S.Cpu.stands(x, v), Gc.And(Gc.And(Lane.jumps(g, l, own, es, r, fs, x, u, Se.Cells.seen(cs, m, ks), s), Room.count(Prog.nums(g), Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)), u, s)),
    Gc.And(Gc.And(S.Link.is(v, two, 17, 4), Gc.And(Silent.lane(l, v, two), Own.silent(own, v, two))), Gc.And(S.Link.is(v, two, 21, 1), Gc.And(Gc.And(S.Link.is(v, two, 20, k), Gc.And(S.Link.is(v, two, 44, k), S.Link.is(v, two, 45, k))), Gc.And(Waits.at(v, two, own, es, id), Gc.And(Space.regs(Prog.nums(g), v, s), Room.rests(Prog.nums(g), cs, v, s))))))))))))))

# the memory of the first lane when it comes back to its place: all that it showed stays, and all else is free (Clean of ../../Machine/group.bend). p: its space when it parked. Show of later work
# moves the start, the limit and the old space, and only the base stays: that is the one of the space s of now
def Space.clean(s: S.Space, p: S.Space, +next: Nt.Wd) -> S.Space:
  match s p:
    case S.Space{_, _, +base, _, _, _} S.Space{+start, +lim, _, +old, Gc.Regs{_, _, _, _, _, _, +end, _}, _}:
      +o = Nat.add(U32.to_nat(G.Slack()), old)
      S.Space{start, lim, base, old, Gc.Regs{start, lim, Nt.Wd.adr{old}, Nt.Wd.adr{o}, old, o, end, next}, S.Lay{Nil{}, Nil{}}}

def Page.words() -> Nat:
  Nt.Page.words()

# the pages of a piece of the class c
def Piece.pages(+c: U32) -> Nat:
  U32.to_nat(U32.shrn(G.Helper.pages(), U32.to_nat(c)))

# The pages that are free behind the pieces of the class c: so many, and more, are in Pieces.need of ../../Machine/group.bend, beside the pieces and what is before them. The registers to and full of a lane may point past its piece, and stay below 2^32 by this room
def Spare.pages(+c: U32) -> Nat:
  U32.to_nat(U32.shrn(U32.add(G.Spare.pages(), U32.shrn(G.Nursery(), 13n)), U32.to_nat(c)))

# the word a is behind the pieces, where the first lane has its memory while they are there
def Pieces.before(+bs: Mm.Buffers, +two: Nat, +a: Nat) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(S.Link.is(bs, two, G.At.base(), p), Gc.And(S.Link.is(bs, two, G.At.many(), k), Gc.And(S.Link.is(bs, two, G.At.class(), c),
    Gc.Le(Nat.mul(Nat.add(Nat.mul(U32.to_nat(k), Piece.pages(c)), U32.to_nat(p)), Page.words()), a)))))))

# As S.Root.parks. The place a says too how many offers there are, which of them has its value (rs), and what the lane watches: so the memory m of the place is that of the lane, but for this list. All
# that this lane has is shown: so of the memory only that is tied to the one of now, and the code and the arrays
def Root.parks(+g: Prog, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +said: List<&2, Nat>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  +two = Prog.two(g)
  +k = {1n+List.length(&2, S.Entry, es) : Nat}
  Hp.Ex(Nat, a => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(List<&2, Gc.Spot>, ks => Hp.Ex(U32, rs => Gc.And(S.Link.is(v, two, G.At.park(), S.Bytes(a)), Gc.And(Gc.And(S.Link.is(v, two, G.At.wait(), S.Bytes(id)), Asks.flat.no(v, two)), Gc.And(Gc.And(Gc.Spots.has(Cells.notes(cs), a, Nat.add(24n, two)), Gc.And(Pieces.before(v, two, a), {Me.Read(v, 2, 0) == Some{0} : Maybe<&2, U32>})),
    Gc.And(S.Parked.at(Prog.old(g), a, x, u, v), Gc.And(Gc.And(S.Note.is(v, Nat.add(a, two), 32, Gr.U(k)), Gc.And(S.Note.is(v, Nat.add(a, two), 33, Gr.U(k)), Gc.And(S.Note.is(v, Nat.add(a, two), 34, Gr.U(k)), Gc.And(S.Note.is(v, Nat.add(a, two), 35, rs), Gc.And(S.Words.both(16n, u, 1, Nat.double(S.Space.watch(s, 0n)), v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n)), Gc.And({Me.Read(v, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1)) == Some{0} : Maybe<&2, U32>}, {Me.Read(v, 1, U32.add(Ls.At(S.Space.watch(s, 958n)), 1)) == Some{0} : Maybe<&2, U32>})))))),
      Gc.And(Gc.And(Gc.Le(k, Offers.most()), Gc.And(Ready.now(rs, 0n, es, said), Waits.at(u, two, None{}, es, id))), Gc.And(Gc.And(Se.Lane.memory(ks, cs, m), Gc.And(Sc.Buffer.same(u, v, 2), Sc.Buffer.same(u, v, 3))), Hp.Ex(S.Space, p => Hp.Ex(Nt.Wd, next => Lane.jumps(g, 0n, None{}, es, r, fs, x, u, Se.Cells.seen(cs, m, ks), Space.clean(s, p, next)))))))))))))))))

# Tasks
# -----

# what n lanes from the number l on show in the bank b, as ../../Machine/proofs/board_text.bend reads it
def Shows(+xs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32) -> Data:
  Bt.Shown(xs, 0n, bs, two, U32.is_eq(b, 1), e)

# the word 86 is one more than the epoch in which the lane used its piece last. That was before the epoch e
def Made.before(+v: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.made(), x), S.Yes(U32.is_lt(x, U32.inc(e)))))

# and the lane has no memory yet: the high halves of its registers are 0
def Made.not(+n: Lr.Nums, +v: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Gc.And(Made.before(v, two, e), Fc.Blank(n, v, Nt.Wd.raw{Nil{}}))

# the lane has no entry that it may offer: the word 45 is not past the word 44. Who goes away leaves the two as they are
def Offers.none(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 44, x), Gc.And(S.Link.is(v, two, 45, y), Gc.And(Gc.Le(U32.to_nat(y), U32.to_nat(x)), Gc.Le(U32.to_nat(x), Offers.most()))))))

def Still.offers(l: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match l:
    case 0n:
      Offers.none(two, v)
    case 1n+_:
      Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0))

# a lane that says it is free is free: it does no work, and offers nothing. Its registers are those of a lane without a cell, or it makes its nursery first
def Room.idle(+n: Lr.Nums, +two: Nat, +e: U32, +l: Nat, +cs: S.Cells, +v: Mm.Buffers) -> Data:
  Gc.Alt(Made.not(n, v, two, e), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Room.rests(n, cs, v, s))))

def Room.at(l: Nat, +n: Lr.Nums, +two: Nat, +e: U32, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Room.idle(n, two, e, 0n, cs, bs)
    case 1n++p:
      Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 1n+p, two, v), Room.idle(n, two, e, 1n+p, cs, v)))

# the first lane, when it is idle, may have the words of the offers that it had before
def Lane.still(l: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Link.is(v, two, 17, 0), Still.offers(l, v, two))

# the place of the piece of the lane 1 + l, when the first piece starts at the page p
def Piece.spot(+l: Nat, +p: U32, +c: U32) -> Gc.Spot:
  Gc.Spot{Nat.mul(Nat.add(U32.to_nat(p), Nat.mul(l, Piece.pages(c))), Page.words()), Nat.mul(Piece.pages(c), Page.words())}

def Notes.have(xs: List<&2, Gc.Spot>, +a: Gc.Spot) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == a : Gc.Spot}, Notes.have(rest, a))

# The memory of the lane 1 + l in the epoch e: it has used its piece, or its piece is a note, or there is none for it. busy: whether it has a task, which says more then
# the places of a lane are in its piece, and its memory ends where the piece does. The end of a dispatch counts the pages up to the register of the old space, which the runtime never writes
def Piece.has(x: Gc.Spot, +ps: List<&2, Gc.Spot>, +end: Nat) -> Data:
  match x:
    case Gc.Spot{+a, +n}:
      Gc.And(Ap.Within(ps, a, Nat.add(n, a)), {end == Nat.add(n, a) : Nat})

def Space.last(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, _, _, r, _}:
      Gc.Regs.end(r)

def Pieces.word(+m: U32, +p: U32, +k: U32, +c: U32) -> U32:
  Bool.pick(U32, U32.is_eq(m, G.Mode.many()), U32.or(p, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))), 0)

# the lane 1 + i, which will begin a work, has a piece in the word of the pieces that it reads: a lane says that it is free only then. It has made its nursery there, or the piece is a note yet. The first lane takes no offer by this way without a memory
def Due.piece(l: Nat, +y: Rt.Layout, +two: Nat, +b: U32, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Unit
    case 1n++i:
      Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(S.Link.is(bs, two, U32.add(G.At.pieces(), b), Pieces.word(G.Mode.many(), p, k, c)), Gc.And(Gc.And(Gc.Le(1n+i, U32.to_nat(k)), Gc.And(Gc.Le(U32.to_nat(k), 63n), Gc.Le(U32.to_nat(c), 3n))),
        Gc.And(Gc.Le(Nat.add(Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535)),
          Gc.Alt(Notes.have(Cells.notes(cs), Piece.spot(i, p, c)), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(Cells.lanes(cs), 1n+i) == Some{s} : Maybe<&2, S.Space>}, Piece.has(Piece.spot(i, p, c), S.Space.spans(y, s), Space.last(s)))))))))))

def Lane.waits(+n: Lr.Nums, +y: Rt.Layout, +two: Nat, +b: U32, +e: U32, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), Lane.still(l, v, two))), Gc.And(Room.at(l, n, two, e, cs, bs), Due.piece(l, y, two, b, cs, bs)))

# the list xs of the boards is no longer than the last dispatch was wide: the machine reads no more
def Read.wide(+xs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: U32, +w: Nat) -> Data:
  Gc.And(Gc.Le(List.length(&2, U32, xs), w), Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), b), x), Gc.Le(List.length(&2, U32, xs), U32.to_nat(x)))))

# the board gives the offer id to the lane l, which has not had its turn: it will begin the work for this offer
def Task.due(t: Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task) -> Data:
  match t u:
    case Turn{+g, _, _, +r, +e, +w} S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+l}, +p, +es}:
      Gc.And(Gc.And(Gc.And(Gc.Le(o, l), Gc.Le(1n+l, w)), Lane.waits(Prog.nums(g), Prog.layout(g), Prog.two(g), Other(r), e, l, cs, bs)), Gc.And({S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{l}, p, es} == S.Task.new(id, f, fs, l) : S.Task}, Gc.And(S.Record.at(cs, id, S.Offer.frame(f), fs),
        Hp.Ex(List<&2, U32>, xs => Hp.Ex(Nat, j => Hp.Ex(Nat, k => Gc.And(Gc.Le(1n+k, 4n), Gc.And(Shows(xs, bs, Prog.two(g), Other(r), e), Gc.And(Read.wide(xs, bs, Prog.two(g), Other(r), w), Gc.And(As.Takes(xs, l, j, k),
          Bt.Slot.is(bs, Prog.two(g), j, Bt.Place(U32.is_eq(Other(r), 1), 1n+k), S.Bytes(id))))))))))))
    case _ _:
      Empty

# When the first lane runs the program, it has parked no place. A lane that works for an offer has nothing left to say: it gets no work before
def Own.place(own: Maybe<&2, S.Own>, +v: Mm.Buffers, +two: Nat) -> Data:
  match own:
    case None{}:
      S.Link.is(v, two, G.At.park(), 0)
    case Some{_}:
      S.Link.is(v, two, G.At.echo(), 0)

# THE WAY BACK
# ------------
#
# The first lane went back to the checkpoint, the program is alone, and in j turns the lane comes to the start of the call c. The runtime first loads the words of the call, which stand in the memory (Back.go of ../../Machine/group.bend,
# Back.fn of ../../../../Compiler/Runtime/lanes.bend): so this way is before the call, and no walk from the call leads to it. The state names the place in this function, and not only that some turns lead to the call: so each turn is a known one,
# and what it reads is in the text.

# the word i of the call goes to the local 2
def Loads.moves(+i: Nat) -> Cd.Instr:
  Cd.Instr{Ma.Op.move{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{2}}

# the instructions for 1 + k words from the word i on, of ar words in all
def Loads.code(k: Nat, +i: Nat, +ar: U32) -> List<&2, Cd.Instr>:
  match k:
    case 0n:
      [Loads.moves(i), Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}]
    case 1n:
      Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Loads.code(0n, 1n+i, ar)}
    case 2n+j:
      Con{Loads.moves(1n+i), Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, Loads.code(j, 2n+i, ar)}}

# The call is one deep. The first frame of this depth has the two locals of the function, and the words of the call go to the second one, which is the frame of the next function
def Loads.frame(+tp: Nat) -> Nat:
  Fr.Fp(1n, tp, False{})

def Loads.next(+tp: Nat) -> Nat:
  Fr.Fp(1n, tp, True{})

# the words of the call: ar words from the word a on
def Loads.words(+m: List<&2, Nt.Wd>, +a: Nat, +ar: U32) -> List<&2, Nt.Wd>:
  Hp.Mem.words(U32.to_nat(ar), m, a)

# what the turns need, and leave as it was. a: where these words are; fw: the place of the next function, which has ar of them; hf: the high half of its name. s and m: the memory of the lane
def Loads.keep(+nn: Lr.Nums, +ms: Lw.Marks(), +m: List<&2, Nt.Wd>, +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Fr.Room(v, tp), Gc.And(Calm(v), Gc.And({Me.Read(v, 0, Ls.At(Loads.frame(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}, Gc.And(W.Holds(v, 0, Ls.At(1n+Loads.frame(tp)), fw, hf), Gc.And(Fe.At(v, 3, fw, ar), Gc.And(Ls.Words(Loads.words(m, a, ar), nn, v, 1, a),
    Gc.And(S.Space.at(nn, v, s), Gc.And(Gc.And(Highs.zero(v), Ls.Has(nn, Nt.Wd.adr{Space.old(s)}, v, 0, 28n)), Gc.And(Ground.frame(0n, nn, tp, v), Gc.And(S.Arrays.at(0n, nn, v, m, s), Lw.Words(m, nn, ms, v, 1, 0n)))))))))))

# which instruction is next: xs are the ones to come, and i words are there. Each takes one turn. Either the 2 + k instructions for 1 + k more words, or all of these but the first one: then the local 2 has the word h
def Loads.place(+j: Nat, +k: Nat, +i: Nat, +ar: U32, +xs: List<&2, Cd.Instr>, +nn: Lr.Nums, +m: List<&2, Nt.Wd>, +tp: Nat, +a: Nat, +v: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({j == 2n+k : Nat}, {xs == Loads.code(k, i, ar) : List<&2, Cd.Instr>}),
    Gc.And({j == 1n+k : Nat}, Hp.Ex(Nat, h => Gc.And({Con{Loads.moves(h), xs} == Loads.code(k, i, ar) : List<&2, Cd.Instr>}, Ls.Has(nn, Nt.Mem.get(m, Nat.add(h, a)), v, 0, 2n+Loads.frame(tp))))))

# the machine x is in this function, j turns before the call c
def Loads.at(+j: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +tp: Nat, +two: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space) -> Data:
  match cs:
    case S.Cells{+m, +shown, _, _}:
      Hp.Ex(Nat, a => Hp.Ex(U32, fw => Hp.Ex(U32, hf => Hp.Ex(U32, ar => Hp.Ex(Nat, k => Hp.Ex(Nat, i => Hp.Ex(U32, pc => Hp.Ex(List<&2, Cd.Instr>, xs => Hp.Ex(U32, kc =>
        Gc.And(Gc.And({x == S.Cpu{pc, U32.from_nat(Loads.frame(tp)), U32.from_nat(Loads.next(tp)), 1, 4294967295} : S.Cpu}, Gc.And({w == Call.word(c, Loads.words(m, a, ar)) : Nt.Wd}, Lr.Place.at(nn, Ss.Call.fn(c), fw))),
          Gc.And(Gc.And({two == Nat.double(tp) : Nat}, Gc.And(Gc.Le(3n, tp), Gc.And(Gc.Le(U32.to_nat(ar), tp), Gc.And(Gc.Le(U32.to_nat(ar), 41n), Gc.And({Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, {Nu.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}))))),
            Gc.And(Gc.And(S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(c), Loads.words(m, a, ar)), Gc.And(S.Space.is_tight(s), Ah.Flats(m, Pages.most()))),
              Gc.And(Loads.keep(nn, ms, m, s, tp, a, fw, hf, ar, v), Gc.And(Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Loads.next(tp)), Gc.And(Bl.Block(xs, nn, v, pc, kc), Loads.place(j, k, i, ar, xs, nn, m, tp, a, v))))))))))))))))

# j turns before the call c, or at it
def Loads.way(j: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +tp: Nat, +two: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space) -> Data:
  match j:
    case 0n:
      Call.at(nn, ms, tp, 0n, c, w, x, v, cs, s)
    case 1n+(+i):
      Loads.at(1n+i, nn, ms, tp, two, c, w, x, v, cs, s)

# u is what the lane left, and v is now. In the dispatch in which the first lane goes back, the other lanes go on and write cells of their own. The memory m of the way back ends with the checkpoint (lanes_home_memory.bend), and these turns read
# no word of the memory behind it: so only the words of m are the same, with the arrays, the code, and control from the registers on
def Loads.same(+m: List<&2, Nt.Wd>, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Words.both(Nat.double(List.length(&2, Nt.Wd, m)), u, 1, 0n, v, 1, 0n), Gc.And(Sc.Buffer.same(u, v, 2), Gc.And(Sc.Buffer.same(u, v, 3), S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n))))

# the lane l has the task, and is on this way
def Lane.comes.far(+i: Maybe<&2, Far>, g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  match g:
    case Prog{_, +n, +y, +top, +two, +ms}:
      Gc.And(Gc.And({l == 0n : Nat}, Gc.And({own == None{} : Maybe<&2, S.Own>}, {es == Nil{} : List<&2, S.Entry>})), Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, k => Asked(i, l, Far.to{j},
        Gc.And(Gc.And(S.Cpu.stands(x, v), Gc.And(Loads.same(S.Cells.mem(cs), u, v, two), Gc.And(Scan.same(u, v, two), Gc.And(S.Control.is(u, 0, 0), Gc.And(Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat})), Silent.back(v, two)))))), Gc.And(Gc.And(Calls.in(u, two), Loads.way(j, n, ms, top, two, c, k, x, u, cs, s)),
          Gc.And(Room.keeps(S.Cells.mem(cs), s, 24n), Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, s))))))))))

def Lane.comes(g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Lane.comes.far(None{}, g, l, own, c, es, cs, s, v)

# THE FIRST LANE COLLECTS BEFORE IT MAKES PIECES. Pieces.want of ../../Machine/group.bend begins this at the start of the call c, in the mode none, when the memory has room for the pieces: no turn of the machine leads from there into the
# collector, as the nursery is not full. So the walk begins behind Collect: y is the machine at the start of the call, and x is where Collect puts it. All that Collect writes is behind the words of the call: the function, as a place of the runtime
def Gathers.at(+n: Lr.Nums, +top: Nat, +c: Ss.Call, y: S.Cpu, x: S.Cpu, +v: Mm.Buffers) -> Data:
  match y x:
    case S.Cpu{_, +fp0, +alt0, +sp0, +acc0} S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Gc.And(Gc.And(Gc.And({fp == fp0 : U32}, {alt == alt0 : U32}), Gc.And({sp == sp0 : U32}, {acc == acc0 : U32})), Hp.Ex(Bool, bank => Hp.Ex(U32, at => Hp.Ex(U32, tb => Hp.Ex(U32, i => Hp.Ex(Nat, k => Gc.And({fp == Gr.U(Fr.Fp(1n, top, bank)) : U32}, Gc.And(Lr.Place.at(n, Ss.Call.fn(c), at),
        Gc.And(Gc.And({Me.Read(v, 3, at) == Some{Gr.U(k)} : Maybe<&2, U32>}, Gc.Le(1n+k, 41n)), Gc.And(Gc.And({Me.Read(v, 3, 1) == Some{tb} : Maybe<&2, U32>}, Gc.And({Me.Read(v, 3, U32.add(tb, Gr.U(1n+k))) == Some{i} : Maybe<&2, U32>}, {pc == U32.inc(i) : U32})),
          Gc.And(W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(1n, top, bank), k)), 0, 0), W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(1n, top, bank), 1n+k)), at, 1920))))))))))))

# there are no arrays, and the first lane has counted the pieces that it is to make
def Gathers.mode(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Link.is(v, two, G.At.mode(), G.Mode.none()), Gc.And({Me.Read(v, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.many(), x), {U32.is_eq(x, 0) == False{} : Bool}))))

# as Lane.goes, with the walk of Halts.at. A collection notes nothing
def Lane.gathers.far(+i: Maybe<&2, Far>, g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  match g:
    case Prog{+bs, +n, +y, +top, +two, +ms}:
      Gc.And(Gc.And({l == 0n : Nat}, {own == None{} : Maybe<&2, S.Own>}), Gc.And(Gathers.mode(v, two), Hp.Ex(S.Cpu, x0 => Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(List<&2, Gc.Spot>, ks => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, k => Hp.Ex(Bool, last => Asked(i, l, Far.gathers{j, last},
        Gc.And(Gc.And(Calls.in(u, two), Gc.And(Call.at(n, ms, top, 0n, c, k, x0, u, Se.Cells.seen(cs, m, ks), s), Gathers.at(n, top, c, x0, x, u))), Gc.And(Collects.on(j, two, x, u, z, w, last), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Status.now(0n, two, w, v), Unread(last, w, v))),
          Hp.Ex(List<&2, S.Noted>, xs => Gc.And(Noted.fine(xs, c, Entries.deep(es, 0n)), Gc.And(Gc.And(Se.Lane.held(0n, y, ks, cs, s, m, w, v, two), Scan.same(w, v, two)), Task.words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), s))))))))))))))))))))

def Lane.gathers(g: Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Lane.gathers.far(None{}, g, l, own, c, es, cs, s, v)

def Task.goes.far(+i: Maybe<&2, Far>, +g: Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task) -> Data:
  match u:
    case S.Task{+own, S.Hand.runs{+l}, S.Point.call{+c}, +es}:
      Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, Prog.two(g), v), Gc.And(S.Link.is(v, Prog.two(g), G.At.epoch(), e), Gc.And(Gc.And(S.Link.is(v, Prog.two(g), 17, S.Doing(l, own)), Gc.And(Own.place(own, v, Prog.two(g)), Ready.of(v, Prog.two(g), own, es, said))),
        Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Gc.Alt(Lane.goes.far(i, g, l, own, c, es, cs, s, v), Gc.Alt(Lane.comes.far(i, g, l, own, c, es, cs, s, v), Lane.gathers.far(i, g, l, own, c, es, cs, s, v))))))))))
    case _:
      Empty

def Task.goes(+g: Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task) -> Data:
  Task.goes.far(None{}, g, e, said, cs, bs, u)

# as S.Left.at. The place a is a note, of 24 words, and nobody writes it any more
def Left.words() -> Nat:
  24n

# The words that the lane watched, from the word a on, each two words behind the one before: they are the very words of the frames below the word w of the task, as in Watched.at, and not only words of
# frames that look the same. n: how many frames w has
def Left.watched(xs: List<&2, S.Frames()>, +m: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +n: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+fs, rest}:
      +k = List.length(&2, Fl.Frame, fs)
      Gc.And(Gc.And(Gc.Le(k, n), {Nt.Mem.get(m, a) == Frame.down(Nat.sub(n, k), m, w) : Nt.Wd}), Left.watched(rest, m, 2n+a, w, n))

def Left.at(+c: S.Cells, +v: Mm.Buffers, +b: U32, t: S.Task) -> Data:
  match c t:
    case S.Cells{+m, +shown, +notes, +ss} S.Task{Some{S.Own{+own, S.Offer{_, +ob}, +ofs}}, _, S.Point.waits{+id, _, +r, +fs}, +es}:
      +gs = Nc.Beside.frames(r, fs)
      Hp.Ex(Nat, a => Gc.And(Gc.Spots.has(notes, a, Left.words()), Gc.And(S.Note.is(v, id, U32.add(6, b), 1), Gc.And(S.Note.is(v, id, 8, S.Bytes(a)), Gc.And(S.Note.is(v, a, 0, Gr.U(1n+List.length(&2, S.Entry, es))),
        Gc.And(S.Holds.shown(m, shown, Re.Frames.tree(gs), 1n+a), Gc.And(S.Holds.shown(m, shown, Re.Frames.tree(Nc.Beside.frames(ob, ofs)), 2n+a),
          Gc.And(S.Note.is(v, 3n+a, 0, S.Bytes(own)), Gc.And(S.Note.is(v, 3n+a, 1, 3), Gc.And(S.Left.offers(es, S.Cells{m, shown, notes, ss}, v, 4n+a),
            Left.watched(Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, m, 2n+a, Nt.Mem.get(m, 1n+a), List.length(&2, Fl.Frame, gs))))))))))))
    case _ _:
      Empty

# the offer that a task waits for is not its own work
def Own.other(own: Maybe<&2, S.Own>, +id: Nat) -> Data:
  match own:
    case None{}:
      Unit
    case Some{S.Own{+i, _, _}}:
      {Nat.is_eq(i, id) == False{} : Bool}

# the lane l said it leaves the task, in the bank b, and not in the other one
def Task.leaves(+g: Prog, +b: U32, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task) -> Data:
  match u:
    case S.Task{+own, S.Hand.leaves{+l}, S.Point.waits{+id, +o, +r, +fs}, +es}:
      Gc.And(Gc.And(S.Record.at(cs, id, S.Offer.frame(o), fs), Own.other(own, id)), Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, Prog.two(g), v), Gc.And(Gc.And(S.Link.is(v, Prog.two(g), G.At.epoch(), e), Ready.of(v, Prog.two(g), own, es, said)),
        Gc.And(Gc.And(Left.at(cs, v, b, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, r, fs}, es}), S.Note.is(v, id, U32.add(6, Other(b)), 0)), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>},
          Lane.leaves(g, l, own, es, r, fs, id, cs, s, v)))))))))
    case _:
      Empty

# nobody has the task, and the bank b says so
def Task.left(+b: U32, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task) -> Data:
  match u:
    case S.Task{+own, S.Hand.left{}, S.Point.waits{+id, +o, +r, +fs}, +es}:
      Gc.And(S.Record.at(cs, id, S.Offer.frame(o), fs), Gc.And(Gc.And(S.Records.at(es, cs), Gc.And(Gc.Le(1n+List.length(&2, S.Entry, es), Offers.most()), {S.Entries.open(es) == Nil{} : List<&2, Nat>})), Left.at(cs, bs, b, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, r, fs}, es})))
    case _:
      Empty

def Task.parks(+g: Prog, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task) -> Data:
  match u:
    case S.Task{None{}, S.Hand.parks{}, S.Point.waits{+id, +o, +r, +fs}, +es}:
      Gc.And(S.Record.at(cs, id, S.Offer.frame(o), fs), Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, Prog.two(g), v), Hp.Ex(S.Space, s =>
        Gc.And({S.Spaces.of(Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, Root.parks(g, es, r, fs, id, said, cs, s, v)))))))
    case _:
      Empty

# A task after the first o lanes. A lane that was away may have said in the other bank only that it leaves. For a task that is left, both banks say it
def Task.now.far(+i: Maybe<&2, Far>, t: Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.Alt(Task.goes.far(i, g, e, said, cs, bs, u), Gc.Alt(Task.due(Turn{g, q, s, r, e, w}, o, cs, bs, u), Gc.Alt(Task.leaves(g, r, e, said, cs, bs, u), Gc.Alt(Task.leaves(g, Other(r), e, said, cs, bs, u),
        Gc.Alt(Gc.And(Task.left(r, cs, bs, u), Task.left(Other(r), cs, bs, u)), Task.parks(g, said, cs, bs, u))))))

def Task.now(t: Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task) -> Data:
  Task.now.far(None{}, t, o, said, cs, bs, u)

# Who takes an offer
# ------------------
#
# A dispatch gives the offers of the last boards to the free lanes, and each lane finds out in its own turn what it gets. The lane that made the offer may forget it before the other one has
# its turn, so all lanes that will get one have their task before the first lane begins (lanes_open.bend).

# the offers that nobody has
def Tasks.open(ts: List<&2, S.Task>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{S.Task{_, _, _, es}, rest}:
      List.append(&2, Nat, S.Entries.open(es), Tasks.open(rest))

# the lane j shows the offer id, somebody gets it in this dispatch, and j will see so in its turn
def Taken(t: Turn, +o: Nat, +bs: Mm.Buffers, +id: Nat) -> Data:
  match t:
    case Turn{+g, _, _, +r, +e, +w}:
      Hp.Ex(List<&2, U32>, xs => Hp.Ex(Nat, l => Hp.Ex(Nat, j => Hp.Ex(Nat, k => Gc.And(Gc.And(Gc.Le(o, j), Gc.Le(1n+j, w)), Gc.And(Shows(xs, bs, Prog.two(g), Other(r), e), Gc.And(Read.wide(xs, bs, Prog.two(g), Other(r), w),
        Gc.And(As.Takes(xs, l, j, k), Bt.Slot.is(bs, Prog.two(g), j, Bt.Place(U32.is_eq(Other(r), 1), 1n+k), S.Bytes(id))))))))))

# an offer that nobody has is not worked for, and has no value, but when somebody gets it in this dispatch
def Opens.now(ids: List<&2, Nat>, +t: Turn, +o: Nat, +owns: List<&2, Nat>, +bs: Mm.Buffers) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Gc.Alt(S.Yes(Bool.not(S.Nats.has(owns, id))), Taken(t, o, bs, id)), Opens.now(rest, t, o, owns, bs))

# the offers whose value a task waits for that has no lane, or whose lane said that it leaves
def Tasks.lefts(ts: List<&2, S.Task>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{S.Task{_, S.Hand.left{}, S.Point.waits{id, _, _, _}, _}, rest}:
      Con{id, Tasks.lefts(rest)}
    case Con{S.Task{_, S.Hand.leaves{_}, S.Point.waits{id, _, _, _}, _}, rest}:
      Con{id, Tasks.lefts(rest)}
    case Con{_, rest}:
      Tasks.lefts(rest)

# For all other offers the words 6 and 7 of the record say in both banks that nobody left: else the lane that works for it would go on with a task that is not there
def Flags.now(ids: List<&2, Nat>, +lefts: List<&2, Nat>, +bs: Mm.Buffers) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Gc.Alt(S.Yes(S.Nats.has(lefts, id)), Gc.And(S.Note.is(bs, id, 6, 0), S.Note.is(bs, id, 7, 0))), Flags.now(rest, lefts, bs))

# Who works for an offer has not said yet what comes of it, and nobody did before: the words 2 and 3 of its record are 0. So are they when nobody works for it and it can still be taken. Else the offer was given away in this dispatch, and
# its lane, which has not had its turn, will see so; or a lane said it just now, and has still to write the other half
def Fresh.one(t: Turn, +o: Nat, +owns: List<&2, Nat>, +bs: Mm.Buffers, +id: Nat) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.Alt(Gc.And(S.Note.is(bs, id, 2, 0), S.Note.is(bs, id, 3, 0)), Gc.Alt(Gc.And(S.Yes(Bool.not(S.Nats.has(owns, id))), Taken(Turn{g, q, s, r, e, w}, o, bs, id)),
        Hp.Ex(U32, i => Hp.Ex(U32, x => Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), Echo.waits(bs, Prog.two(g), e, 0n, id, i, x))))))

def Fresh.now(ids: List<&2, Nat>, +t: Turn, +o: Nat, +owns: List<&2, Nat>, +bs: Mm.Buffers) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Fresh.one(t, o, owns, bs, id), Fresh.now(rest, t, o, owns, bs))

# u is one of ts
def Task.in(ts: List<&2, S.Task>, +u: S.Task) -> Data:
  match ts:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == u : S.Task}, Task.in(rest, u))

# the lane l was not free, or there are not offers enough, or it has its task
def Taker.now(+t: Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +ts: List<&2, S.Task>, +l: Nat) -> Data:
  Gc.Alt({As.Free(Gr.Nth(l, xs)) == False{} : Bool}, Gc.Alt(Gc.Le(As.Opens(xs), As.Frees(As.First(l, xs))),
    Hp.Ex(S.Task, u => Gc.And(Task.in(ts, u), Gc.And({S.Tasks.lanes([u]) == [l] : List<&2, Nat>}, Task.due(t, o, cs, bs, u))))))

# n lanes from l on
def Takers.now(n: Nat, +l: Nat, +t: Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +ts: List<&2, S.Task>) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+k:
      Gc.And(Taker.now(t, o, cs, bs, xs, ts, l), Takers.now(k, 1n+l, t, o, cs, bs, xs, ts))

# w0: how many lanes the last dispatch had. A lane reads the boards of those that take part in both
def Deal.now(t: Turn, +o: Nat, +w0: Nat, +ts: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(List<&2, U32>, xs => Gc.And(Shows(xs, bs, Prog.two(g), Other(r), e), Gc.And({List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, Takers.now(Nat.sub(w, o), o, Turn{g, q, s, r, e, w}, o, cs, bs, xs, ts))))

def Tasks.now.far(+i: Maybe<&2, Far>, ts: List<&2, S.Task>, +t: Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{u, rest}:
      Gc.And(Task.now.far(i, t, o, said, cs, bs, u), Tasks.now.far(i, rest, t, o, said, cs, bs))

def Tasks.now(ts: List<&2, S.Task>, +t: Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Tasks.now.far(None{}, ts, t, o, said, cs, bs)

# Lanes without a task
# --------------------

# only the first lane has memory
def Alone.first(+cs: S.Cells) -> Data:
  Hp.Ex(S.Space, s => {Cells.lanes(cs) == [S.Lane{0n, s}] : List<&2, S.Lane>})

# the pieces of the mode m, as the first lane keeps them for itself: the first page, how many they are, and their class. Without lanes there are none, and only the first lane has memory
def Pieces.are(+bs: Mm.Buffers, +two: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells) -> Data:
  Gc.Alt(Gc.And({m == G.Mode.many() : U32}, Gc.And(S.Link.is(bs, two, G.At.base(), p), Gc.And(S.Link.is(bs, two, G.At.many(), k), Gc.And(S.Link.is(bs, two, G.At.class(), c), Gc.And(Gc.Le(Nat.add(Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535)), Gc.Le(U32.to_nat(k), 63n)))))),
    Gc.And({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Gc.And({k == 0 : U32}, Alone.first(cs))))

# the first lane has parked its place, and does no other work: it says so. Its memory is ready for the next work
def Root.idle(+g: Prog, +ts: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n)), Gc.And(Gc.And(S.Link.is(bs, Prog.two(g), 17, 0), Gc.And(S.Link.is(bs, Prog.two(g), 44, 0), S.Link.is(bs, Prog.two(g), 45, 0))), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, Room.rests(Prog.nums(g), cs, bs, s)))))

def Piece.now(+g: Prog, +e: U32, +l: Nat, cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool) -> Data:
  match cs:
    case S.Cells{+m, +shown, +notes, +ss}:
      Gc.Alt(Gc.And(Gc.And(S.Link.is(v, Prog.two(g), G.At.made(), U32.inc(e)), Gc.Le(1n+l, U32.to_nat(k))), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(ss, 1n+l) == Some{s} : Maybe<&2, S.Space>}, Gc.And(Piece.has(Piece.spot(l, p, c), S.Space.spans(Prog.layout(g), s), Space.last(s)), Gc.And(Gc.And(S.Control.is(v, G.Reg.old(), S.Bytes(Space.old(s))), Gc.Le(Space.old(s), Space.last(s))), Gc.Alt(S.Yes(busy), Room.rests(Prog.nums(g), S.Cells{m, shown, notes, ss}, v, s))))))),
        Gc.And(Made.before(v, Prog.two(g), e), Gc.And({S.Spaces.of(ss, 1n+l) == None{} : Maybe<&2, S.Space>},
          Gc.Alt(Gc.Le(1n+U32.to_nat(k), 1n+l), Notes.have(notes, Piece.spot(l, p, c))))))

# What a lane still has to say is that there is a value (2), of an offer that has one or that nobody asks for, or that there is none (3), of an offer without a value. Nobody works for this offer any more, so no other lane writes that word, and nobody gets it again. The other half of the record (5 - i) says x already
def Echo.now(+t: Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: List<&2, S.Task>, +said: List<&2, Nat>) -> Data:
  Gc.Alt(S.Link.is(v, two, G.At.echo(), 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n))), Gc.And(S.Link.is(v, two, U32.inc(G.At.echo()), x),
    Gc.And(Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), S.Note.is(bs, id, U32.sub(5, i), x)), Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Gc.And(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))),
      Gc.Alt(Gc.And(Gc.And({x == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.Alt(S.Yes(Bool.not(S.Nats.has(Tasks.open(ts), id))), Taken(t, o, bs, id))),
        Gc.And({x == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id)))))))))))))))

# each of the k entries from the number i on is closed, or it is the own work, or it has a record
def Entries.noted(k: Nat, +i: Nat, +v: Mm.Buffers, +two: Nat, +notes: List<&2, Gc.Spot>) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+rest:
      Gc.And(Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(i))), 3),
        Hp.Ex(Nat, id => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words()))))), Entries.noted(rest, 1n+i, v, two, notes))

def Flag.right(+bs: Mm.Buffers, +id: Nat, +i: U32) -> Data:
  Gc.Alt(S.Note.is(bs, id, i, 0), S.Note.is(bs, id, i, 1))

# A lane that said it leaves, and does not know that another one has taken its task: there is no value for it, and there will be none, as nobody works for it. When the lane decides, it reads the records of its entries, and
# whether the task was left
def Lane.gone(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: List<&2, Nat>, +wants: List<&2, Nat>, +said: List<&2, Nat>) -> Data:
  Gc.And(S.Link.is(v, two, 17, 4), Gc.And(Offers.none(two, v), Hp.Ex(Nat, id => Hp.Ex(Nat, k => Gc.And(Gc.Le(1n+k, Offers.most()), Gc.And(S.Link.is(v, two, 20, Gr.U(1n+k)), Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), S.Bytes(id)),
    Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Gc.And(S.Yes(Bool.not(S.Nats.has(wants, id))), Gc.And(S.Yes(Bool.not(S.Nats.has(said, id))), Gc.And(Gc.And(S.Note.is(bs, id, 2, 0), S.Note.is(bs, id, 3, 0)),
      Gc.And(S.Yes(Bool.not(S.Nats.has(owns, id))), Gc.And(Gc.And(Flag.right(bs, id, 6), Flag.right(bs, id, 7)), Gc.And(Gc.And(S.Link.is(v, two, 44, Gr.U(1n+k)), S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(k))), 5)), Entries.noted(1n+k, 0n, v, two, notes)))))))))))))))

def Lane.free(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: List<&2, Nat>, +wants: List<&2, Nat>, +said: List<&2, Nat>) -> Data:
  Gc.Alt(Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0))), Lane.gone(two, v, bs, notes, owns, wants, said))

# what the lane 1 + l has when it knows the epoch
# whether the lane filled its piece, or could not go on: 0 or 1
def Full.right(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.Alt(S.Link.is(v, two, G.At.full(), 0), S.Link.is(v, two, G.At.full(), 1))

# the lane has no memory, and nobody uses its piece, when there is one
def Piece.free(+l: Nat, cs: S.Cells, +p: U32, +k: U32, +c: U32) -> Data:
  match cs:
    case S.Cells{_, _, +notes, +ss}:
      Gc.And({S.Spaces.of(ss, 1n+l) == None{} : Maybe<&2, S.Space>}, Gc.Alt(Gc.Le(1n+U32.to_nat(k), 1n+l), Notes.have(notes, Piece.spot(l, p, c))))

def Lane.has(+t: Turn, +g: Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  Gc.And(Full.right(Prog.two(g), v), Gc.And(Echo.now(t, o, Prog.two(g), v, bs, Cells.notes(cs), ts, said), Gc.And(Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+l)), Lane.free(Prog.two(g), v, bs, Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said)),
    Piece.now(g, e, l, cs, bs, v, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+l)))))

# The lanes from 1 to k. The high halves of the registers of a lane are 0 at all times, as they are in the slices of the start: Fresh of ../../Machine/group.bend writes the low ones only when the lane makes its nursery.
# A lane with an older epoch forgets all in its next dispatch; none has a later one
# the status of a lane that is not the first one is 0: only the first lane asks the host, and a wrong jump was seen in the dispatch in which it was
def Status.right(+v: Mm.Buffers) -> Data:
  S.Control.is(v, 0, 0)

def Lanes.now(k: Nat, +t: Turn, +g: Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++l:
      Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+l, Prog.two(g), v), Gc.And(Status.right(v), Fc.Helper(Prog.nums(g), v))), Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(Made.before(v, Prog.two(g), e), Piece.free(l, cs, p, n, c))),
        Gc.And(S.Link.is(v, Prog.two(g), G.At.epoch(), e), Lane.has(t, g, e, o, ts, said, cs, bs, v, p, n, c, l))))), Lanes.now(l, t, g, e, o, ts, said, cs, bs, p, n, c))

# The boards
# ----------

# The bits from 16 on of a board are those of its epoch: the one that the lane had in that dispatch
def Board.epoch(+w: U32, +e: U32) -> Data:
  {U32.shrn(w, 16n) == U32.and(e, 65535) : U32}

# A lane that was in the last dispatch knew the epoch e, or the one before it when the first lane began e in that dispatch. No other epoch is there: with S.Board.fine a
# board of an epoch 2^16 stops ago would count
# the word of a board has 11 bits for the pages: a piece has at most 64
def Board.small(x: S.Board) -> Data:
  match x:
    case S.Board{_, _, _, +pages}:
      S.Yes(U32.is_lt(pages, 2048))

def Board.now(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, r)), w),
    Gc.Alt(Gc.And(Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(Board.epoch(w, e), Hp.Ex(S.Board, x => Gc.And({w == S.Board.word(x, e) : U32}, Gc.And(Gc.And(S.Board.ids.fine(x, ts, l), Board.small(x)),
      S.Board.records(S.Board.offers(x), v, two, U32.add(110, U32.mul(5, r))))))))))))

# the first k lanes
def Boards.now(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Board.now(bs, two, r, e, ts, p), Boards.now(p, bs, two, r, e, ts))

# the lane l shows nothing in the epoch e
def Board.quiet(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, r)), w),
    Gc.Alt(Gc.And(Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(Board.epoch(w, e), {U32.and(w, 29) == 0 : U32}))))))

def Boards.quiet(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Board.quiet(bs, two, r, e, p), Boards.quiet(p, bs, two, r, e))

# THE LANE l IS CALM: when it has seen the epoch e, nobody reads its work (17), and it says nothing at its next start (104)
def Lane.calm(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Data:
  Gc.Alt(Hp.Ex(U32, x => Gc.And(Lane.link(bs, two, l, G.At.epoch(), x), {U32.is_eq(x, e) == False{} : Bool})), Gc.And(Lane.link(bs, two, l, 17, 0), Lane.link(bs, two, l, G.At.echo(), 0)))

# the lanes from 1 to k are, but for the lane l. With l = 0 all of them
def Lanes.calm(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt({Nat.is_eq(1n+p, l) == True{} : Bool}, Lane.calm(bs, two, e, 1n+p)), Lanes.calm(p, l, bs, two, e))

# in each mode but the one with many lanes the program is alone, nobody shows anything, and all others are calm. Mode.but: what the lane l has to say of itself is not in it
def Mode.but(+l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, +o: Nat, +m: U32) -> Data:
  Gc.Alt({m == G.Mode.many() : U32}, Gc.And(Gc.And(S.Tasks.are_one(ts), S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n))), Gc.And(Boards.quiet(o, bs, two, r, e), Lanes.calm(Nat.sub(Lanes.most(), 1n), l, bs, two, e))))

def Mode.now(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, +o: Nat, +m: U32) -> Data:
  Mode.but(0n, bs, two, r, e, ts, o, m)

# Words of the first lane for all others
# --------------------------------------

# the bank b, after a dispatch of w lanes. How many they were counts only when somebody reads the board: at the start of a program nobody has said it
def Firsts(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(S.Link.is(bs, two, U32.add(G.At.epochs(), b), e), Gc.And(Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), b), x), Gc.Le(U32.to_nat(x), w)))), S.Link.is(bs, two, U32.add(G.At.width(), b), Gr.U(w))), S.Link.is(bs, two, U32.add(G.At.pieces(), b), Pieces.word(m, p, k, c))))

# which bank the lane l reads next, after the first o lanes of w: r when it had its turn, or when the first lane counted that it is away
def Bank.next(+r: U32, +o: Nat, +w: Nat, +l: Nat) -> U32:
  Bool.pick(U32, Nat.is_le(1n, o) && (Nat.is_lt(l, o) || Nat.is_le(w, l)), r, Other(r))

def Banks.next(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(S.Bank.of(bs, two, Bank.next(r, o, w, 1n+p), 1n+p), Banks.next(p, bs, two, r, o, w))

def Banks.now(+bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat) -> Data:
  Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(S.Link.is(bs, two, G.At.parity(), Bank.next(r, o, w, 0n)), Banks.next(Nat.sub(Lanes.most(), 1n), bs, two, r, o, w)))

# The state
# ---------

def All.tasks(a: S.All) -> List<&2, S.Task>:
  match a:
    case S.All{ts, _, _}:
      ts

def All.said(a: S.All) -> List<&2, S.Said>:
  match a:
    case S.All{_, ss, _}:
      ss

def All.check(a: S.All) -> Maybe<&2, Ss.Call>:
  match a:
    case S.All{_, _, ck}:
      ck

# there are at most 64 lanes
def Spaces.few(ss: List<&2, S.Lane>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{S.Lane{+l, _}, rest}:
      Gc.And(Gc.Le(1n+l, Lanes.most()), Spaces.few(rest))

# the watched frames of each lane are before its nursery, and this ends, with its spare words, before the old space starts
def Spaces.order(ss: List<&2, S.Lane>, +y: Rt.Layout) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, _, _}}, rest}:
      Gc.And(Gc.And(Gc.Le(base, start), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old)), Spaces.order(rest, y))

# no place is empty, and each is above the bottom frame
def Places.real(ps: List<&2, Gc.Spot>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Le(4n, a), Places.real(rest))

# all of them are in the memory of the module, whose words have two halves
def Cells.real(+y: Rt.Layout, +bs: Mm.Buffers, c: S.Cells) -> Data:
  match c:
    case S.Cells{_, +shown, +notes, +ss}:
      +ps = {List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y))) : List<&2, Gc.Spot>}
      Gc.And(Places.real(ps), Hp.Ex(U32, n => Gc.And({W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(ps, 0n, U32.to_nat(U32.shrn(n, 1n))))))

# Where the answer goes that the first lane waits for: 1 for the pages of the memory, 2 for those of the arrays, 0 when it asked for none
def Asks.now(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, G.At.asks(), x), S.Yes(U32.is_lt(x, 3))))

# a piece has all pages that it may have, a half, a quarter or an eighth of them
def Class.now(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, c => Gc.And(S.Link.is(bs, two, G.At.class(), c), S.Yes(U32.is_lt(c, 4))))

# WHO HAS MEMORY SAYS SO. Each lane of ss is among the first w
def Lanes.below(ss: List<&2, S.Lane>, +w: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{S.Lane{+l, _}, rest}:
      Gc.And(Gc.Le(1n+l, w), Lanes.below(rest, w))

# each lane with memory, of ss, was in the last dispatch, of w lanes, and its board says its pages. Or the first lane knows that one was away, and counts all pages of the pieces
def Away.now(+bs: Mm.Buffers, +two: Nat, +w: Nat, +ss: List<&2, S.Lane>) -> Data:
  Gc.Alt(S.Link.is(bs, two, G.At.away.now(), 1), Lanes.below(ss, w))

# what the first lane has heard of the pieces, in two words: how many pages the others use (At.used), and whether a lane was away and has said too little (At.away.now). It hears only while there are pieces, and who stops forgets both. So without
# pieces both are 0, and the pieces that come next begin with that
def Used.now(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, m => Hp.Ex(U32, u => Hp.Ex(U32, a => Gc.And(Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.used(), u), S.Link.is(bs, two, G.At.away.now(), a))), Gc.Alt({m == G.Mode.many() : U32}, Gc.And({u == 0 : U32}, {a == 0 : U32}))))))

# HOW OFTEN THE HOST REFUSED, AS A SHIFT: each answer without room for the smallest pieces halves their number, and the most of all lanes is 63. Pieces.most of ../../Machine/group.bend shifts 63 by it, and a shift counts only the low 5 bits of its number
def Less.now(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, n => Gc.And(S.Link.is(bs, two, G.At.less(), n), Gc.Le(U32.to_nat(n), 6n)))

# what else the first lane has at all times
def Root.now(+bs: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Asks.now(bs, two), Gc.And(Class.now(bs, two), Gc.And(Less.now(bs, two), Used.now(bs, two))))

def Spot.start(a: Gc.Spot) -> Nat:
  match a:
    case Gc.Spot{x, _}:
      x

# The board of the lane 1 + l, when it is one of this epoch. It is free only when there is a piece for it: k is how many there are. It says how many pages of its piece are before its old
# space, or more: a stop counts them as words that are no cells
def Board.pages(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +cs: S.Cells, +p: U32, +k: U32, +c: U32, +l: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(Lane.link(bs, two, 1n+l, U32.add(109, U32.mul(5, r)), w), Gc.Alt(Gc.And(Gc.And(Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Piece.free(l, cs, p, k, c)),
    Gc.And(Gc.And(Board.epoch(w, e), Gc.Alt(Gc.Le(1n+l, U32.to_nat(k)), Gc.And({U32.and(w, 1) == 0 : U32}, {U32.and(U32.shrn(w, 5n), 2047) == 0 : U32}))), Gc.And(Gc.Le(U32.to_nat(U32.and(U32.shrn(w, 5n), 2047)), Piece.pages(c)), Gc.Alt({S.Spaces.of(Cells.lanes(cs), 1n+l) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(Cells.lanes(cs), 1n+l) == Some{s} : Maybe<&2, S.Space>},
      Gc.Le(Space.old(s), Nat.add(Nat.mul(U32.to_nat(U32.and(U32.shrn(w, 5n), 2047)), Page.words()), Spot.start(Piece.spot(l, p, c))))))))))))

def Boards.pages(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +cs: S.Cells, +p: U32, +n: U32, +c: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++l:
      Gc.And(Board.pages(bs, two, r, e, cs, p, n, c, l), Boards.pages(l, bs, two, r, e, cs, p, n, c))

# The records of the offers that a task owns or wants, or that has a value, are notes. So two of them never have one address: an address in bytes forgets the number past 2^29
def Numbers(+a: S.All) -> List<&2, Nat>:
  List.append(&2, Nat, S.Tasks.owns(All.tasks(a)), List.append(&2, Nat, S.Tasks.wants(All.tasks(a)), S.Said.ids(All.said(a))))

def Noted(ids: List<&2, Nat>, +notes: List<&2, Gc.Spot>) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Noted(rest, notes))

# What the tasks us, the values and the lanes from 1 on have, after the first o lanes. us: all tasks, or all but the first one
def Others.now.far(+i: Maybe<&2, Far>, t: Turn, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Gc.And(Gc.And(S.Cells.fine(Prog.layout(g), cs), Gc.And(Cells.real(Prog.layout(g), bs, cs), Se.Cells.told(Prog.nums(g), Prog.marks(g), bs, cs))), Gc.And(Gc.And(Spaces.order(Cells.lanes(cs), Prog.layout(g)), Spaces.few(Cells.lanes(cs))), S.All.once(a))), Gc.And(Tasks.now.far(i, us, Turn{g, q, s, r, e, w}, o, S.Said.ids(All.said(a)), cs, bs), Gc.And(Saids.now(All.said(a), Turn{g, q, s, r, e, w}, o, cs, bs),
        Gc.And(Gc.And(Gc.And(Records.quiet(S.Tasks.wants(All.tasks(a)), S.Said.ids(All.said(a)), bs), Noted(Numbers(a), Cells.notes(cs))), Gc.And(Opens.now(Tasks.open(All.tasks(a)), Turn{g, q, s, r, e, w}, o, List.append(&2, Nat, S.Tasks.owns(All.tasks(a)), S.Said.ids(All.said(a))), bs),
            Gc.And(Flags.now(List.append(&2, Nat, S.Tasks.owns(All.tasks(a)), Tasks.open(All.tasks(a))), Tasks.lefts(All.tasks(a)), bs),
              Fresh.now(List.append(&2, Nat, S.Tasks.owns(All.tasks(a)), Tasks.open(All.tasks(a))), Turn{g, q, s, r, e, w}, o, S.Tasks.owns(All.tasks(a)), bs)))),
          Gc.And(Echo.now(Turn{g, q, s, r, e, w}, o, Prog.two(g), bs, bs, Cells.notes(cs), All.tasks(a), S.Said.ids(All.said(a))), Lanes.now(Nat.sub(Lanes.most(), 1n), Turn{g, q, s, r, e, w}, g, e, o, All.tasks(a), S.Said.ids(All.said(a)), cs, bs, p, k, c))))))

def Others.now(t: Turn, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Others.now.far(None{}, t, o, a, us, cs, bs, p, k, c)

# the memory has not got shorter since the checkpoint: it ends at the word e now, which its address does not forget
def Check.ends(+v: Mm.Buffers, +end: Nat) -> Data:
  Hp.Ex(Nat, e => Gc.And(Cc.Adr(v, 14n, e), Gc.And(Cc.Low(e), Gc.Le(end, e))))

# as S.Check.regs and S.Check.at
def Check.regs(+y: Rt.Layout, +two: Nat, h: Ss.Here, +v: Mm.Buffers, +m: List<&2, Nt.Wd>, +b: Nat) -> Data:
  match h:
    case Ss.Here{+k, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, _}, _, +new, +old}:
      Gc.And({hp == Rt.Layout.start(y) : Nat}, Gc.And({lim == Rt.Layout.lim(y) : Nat}, Gc.And({new == Nil{} : List<&2, Gc.Spot>}, Gc.And(Gc.Le(top, b),
        Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))),
          Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 4), S.Bytes(top)), Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 5), S.Bytes(full)),
            Gc.And({Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), m, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), k, Rt.Layout.old(y)) : List<&2, Nt.Wd>}, Check.ends(v, end))))))))))

# whether the turn does not end at c: no checkpoint is there
def Call.goes(c: Ss.Call) -> Data:
  match c:
    case Ss.Call.done{_}:
      Empty
    case _:
      Unit

def Regs.top(r: Gc.Regs) -> Nat:
  match r:
    case Gc.Regs{_, _, _, _, top, _, _, _}:
      top

# n words of the call stand at the word a, in the old space of then. The checkpoint has more words than the spare ones of a nursery: a stop that collects it has the room. The bottom frame is as it was then, and there was no array
def Check.sure(+y: Rt.Layout, h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +n: Nat, +b: Nat) -> Data:
  match h:
    case Ss.Here{+k, +r, _, _, _}:
      Gc.And(Gc.And(Gc.Le(Rt.Layout.old(y), a), Gc.And(Gc.Le(Nat.add(n, a), Regs.top(r)), Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b))),
        Gc.And({Hp.Mem.words(2n, m, Rt.Bottom.frame()) == Hp.Mem.words(2n, k, Rt.Bottom.frame()) : List<&2, Nt.Wd>}, Ho.Flat.none(k)))

def Check.at(g: Prog, +q: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +b: Nat) -> Data:
  match g cs ck:
    case Prog{_, _, _, _, +two, _} _ None{}:
      S.Link.is(v, two, G.At.ground(), 0)
    case Prog{_, +n, +y, _, +two, _} S.Cells{+m, +shown, _, _} Some{+c}:
      Hp.Ex(Ss.Here, h => Hp.Ex(Nat, a => Hp.Ex(U32, at => Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And(Gc.And(S.Link.is(v, two, G.At.ground(), S.Bytes(b)), {U32.is_eq(S.Bytes(b), 0) == False{} : Bool}),
        Gc.And(S.Link.is(v, two, G.At.back(), S.Bytes(a)), Gc.And(S.Link.is(v, two, U32.inc(G.At.back()), at), Gc.And(Lr.Place.at(n, Ss.Call.fn(c), at), Gc.And({ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>},
          Gc.And(Ss.Here.tight(q, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(c), ws), Gc.And(Call.goes(c), Gc.And(Check.regs(y, two, h, v, m, b), Check.sure(y, h, m, a, List.length(&2, Nt.Wd, ws), b))))))))))))))

# the lanes have their nurseries and their old spaces from the word b on
def Spaces.past(ss: List<&2, S.Lane>, +b: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{S.Lane{_, S.Space{+start, _, _, +old, _, _}}, rest}:
      Gc.And(Gc.And(Gc.Le(b, start), Gc.Le(b, old)), Spaces.past(rest, b))

# the words from b on that hold no cell since the pieces came: a stop counts them as gaps
def Hole.now(+v: Mm.Buffers, +two: Nat, +b: Nat, +m: U32, cs: S.Cells) -> Data:
  match cs:
    case S.Cells{_, +shown, +notes, +ss}:
      Hp.Ex(Nat, n => Gc.And(S.Link.is(v, two, G.At.hole(), S.Bytes(n)), Gc.Alt({n == 0n : Nat}, Gc.And({m == G.Mode.many() : U32}, Gc.And(Spaces.past(ss, Nat.add(n, b)), Hp.Spots.apart(List.append(&2, Gc.Spot, shown, notes), b, n))))))

# the shown cells that end before the word b
def Shown.low(ps: List<&2, Gc.Spot>, +b: Nat) -> List<&2, Gc.Spot>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      Bool.pick(List<&2, Gc.Spot>, Nat.is_le(Nat.add(n, a), b), Con{Gc.Spot{a, n}, Shown.low(rest, b)}, Shown.low(rest, b))

# each shown cell is before the word b, or behind it
def Shown.sides(ps: List<&2, Gc.Spot>, +b: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(b, a)), Shown.sides(rest, b))

# a shown cell has a word, and is behind the start of the old space: nothing is shown out of the first nursery of one lane
def Shown.real(ps: List<&2, Gc.Spot>, +y: Rt.Layout) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.And(Gc.Le(1n, n), Gc.Le(Rt.Layout.old(y), a)), Shown.real(rest, y))

def Notes.past(ps: List<&2, Gc.Spot>, +b: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, _}, rest}:
      Gc.And(Gc.Le(b, a), Notes.past(rest, b))

# the notes and the places of the lanes from 1 on: all begin at b or behind it
def Others.past(+y: Rt.Layout, +b: Nat, cs: S.Cells) -> Data:
  match cs:
    case S.Cells{_, _, +notes, Con{_, +rest}}:
      Notes.past(List.append(&2, Gc.Spot, notes, S.Spaces.spans(rest, y)), b)
    case S.Cells{_, _, +notes, Nil{}}:
      Notes.past(notes, b)

# with pieces there is a checkpoint, and without one no lane has shown a cell or made a note. No lane writes before the word b where the memory behind it starts, and the shown cells
# before it point only to such ones: so a stop may leave them where they are
def Check.kept(+y: Rt.Layout, ck: Maybe<&2, Ss.Call>, +b: Nat, +m: U32, cs: S.Cells) -> Data:
  match ck cs:
    case None{} S.Cells{_, +shown, +notes, _}:
      Gc.And({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Gc.And({shown == Nil{} : List<&2, Gc.Spot>}, {notes == Nil{} : List<&2, Gc.Spot>}))
    case Some{_} S.Cells{+k, +shown, +notes, +ss}:
      Gc.And(Gc.And(Spaces.past(ss, b), Hp.Spots.apart(List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), Rt.Layout.old(y), Nat.sub(b, Rt.Layout.old(y)))), Gc.And(Shown.sides(shown, b), Gc.And(Lh.Closed(Shown.low(shown, b), Shown.low(shown, b), k), Gc.And(Shown.real(shown, y), Others.past(y, b, S.Cells{k, shown, notes, ss})))))

def Nursery.words(+c: U32) -> Nat:
  U32.to_nat(U32.shrn(G.Nursery(), U32.to_nat(c)))

# where the nursery of the first lane is when there are no pieces, and its old space when there is no checkpoint. b: the end of the checkpoint, c: the class
def Rested(+y: Rt.Layout, ck: Maybe<&2, Ss.Call>, +b: Nat, +c: U32, s: S.Space) -> Data:
  match ck s:
    case None{} S.Space{+start, +lim, _, +old, _, _}:
      Gc.And({start == Rt.Layout.start(y) : Nat}, Gc.And({lim == Rt.Layout.lim(y) : Nat}, {old == Rt.Layout.old(y) : Nat}))
    case Some{_} S.Space{+start, +lim, _, _, _, _}:
      Gc.And({start == b : Nat}, Gc.Le(Nat.add(Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim)))

def Root.rests(ss: List<&2, S.Lane>, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat) -> Data:
  match ss:
    case Con{S.Lane{_, s}, _}:
      Gc.Alt({m == G.Mode.many() : U32}, Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), Rested(y, ck, b, c, s))))
    case Nil{}:
      Unit

# with a checkpoint the limit of the first lane is the words of a nursery behind it, or more, in each mode: so what a stop gathers starts before the old space ends
def Root.room(ck: Maybe<&2, Ss.Call>, ss: List<&2, S.Lane>, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +b: Nat) -> Data:
  match ck ss:
    case Some{_} Con{S.Lane{_, S.Space{_, +lim, _, _, _, _}}, _}:
      Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), Gc.Le(Nat.add(Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim))))
    case _ _:
      Unit

# The last word before the first nursery of one lane is the one that the first lane writes in the mode o: 0 in the mode new, and 24 when it is alone, so a collection keeps 40 frames then. In the modes many and stop it is 0 too, and there is a checkpoint then
def Spare.kept(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +o: U32) -> Data:
  {Nt.Mem.get(m, Nat.sub(Rt.Layout.start(y), 1n)) == Nt.Wd.num{Se.Cap.of(o)} : Nt.Wd}

# the buffer has the words of the checkpoint, from the old space of one lane up to its top t: the way back reads the words of its call there. Without a checkpoint: Spare.kept
def Check.told(ck: Maybe<&2, Ss.Call>, g: Prog, cs: S.Cells, +v: Mm.Buffers, +o: U32, +b: Nat) -> Data:
  match ck g cs:
    case None{} Prog{_, _, +y, _, _, _} S.Cells{+m, _, _, _}:
      Spare.kept(y, m, o)
    case Some{_} Prog{_, +n, +y, _, +two, +ms} S.Cells{+m, _, _, _}:
      Hp.Ex(Nat, t => Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 4), S.Bytes(t)), Gc.And(Gc.Le(t, b), Lw.Words(Hp.Mem.words(Nat.sub(t, Rt.Layout.old(y)), m, Rt.Layout.old(y)), n, ms, v, 1, Rt.Layout.old(y)))))

# the checkpoint while the lanes work, and no stop is the last one of the turn
def Check.now(+g: Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>) -> Data:
  Hp.Ex(Nat, b => Gc.And(Check.at(g, q, cs, v, ck, b), Gc.And(Check.kept(Prog.layout(g), ck, b, m, cs), Gc.And(Hole.now(v, Prog.two(g), b, m, cs), Gc.And(S.Link.is(v, Prog.two(g), G.At.last(), 0), Gc.And(Root.rests(Cells.lanes(cs), Prog.layout(g), Prog.two(g), v, m, ck, b), Gc.And(Root.room(ck, Cells.lanes(cs), Prog.layout(g), Prog.two(g), v, b), Check.told(ck, g, cs, v, m, b))))))))

# the memory of each lane has whole pages, as many as the runtime starts with, or more
def Regs.ends(r: Gc.Regs) -> Data:
  match r:
    case Gc.Regs{_, _, _, _, +top, _, +end, _}:
      Gc.Le(top, end)

def Spaces.pages(ss: List<&2, S.Lane>, +y: Rt.Layout) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{S.Lane{_, S.Space{_, _, _, _, +r, _}}, rest}:
      Gc.And(Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(r) == Nat.mul(p, Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, Pages.most())))), Gc.And(Regs.ends(r), Spaces.pages(rest, y)))

# the first lane watches its frames before the first nursery of one lane. Without a checkpoint its registers have the limit of the turn (lanes_memory.bend)
def Root.limits(ss: List<&2, S.Lane>, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>) -> Data:
  match ss:
    case Con{S.Lane{_, S.Space{_, _, +base, _, +r, _}}, _}:
      Gc.And({base == Rt.Layout.start(y) : Nat}, Em.First(q, ck, r))
    case Nil{}:
      Unit

# the memory behind the checkpoint and before it
def Memory.now(+g: Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>) -> Data:
  Gc.And(Check.now(g, q, cs, v, m, ck), Gc.And(Spaces.pages(Cells.lanes(cs), Prog.layout(g)), Root.limits(Cells.lanes(cs), Prog.layout(g), q, ck)))

# At the last call of the turn the mode is none, or new when the first lane came to no frame since this machine runs: the jump to the bottom frame ends the mode off, and with a checkpoint it stops the lanes
def Done.task(t: S.Task, +m: U32) -> Data:
  match t:
    case S.Task{_, _, S.Point.call{Ss.Call.done{_}}, _}:
      Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32})
    case _:
      Unit

def Done.mode(ts: List<&2, S.Task>, +m: U32) -> Data:
  match ts:
    case Con{t, _}:
      Done.task(t, m)
    case Nil{}:
      Unit

# a program that made no offer yet has none, and there is no checkpoint
def New.now(+bs: Mm.Buffers, +two: Nat, +m: U32) -> Data:
  Gc.Alt({U32.is_eq(m, G.Mode.new()) == False{} : Bool}, Gc.And(S.Link.is(bs, two, G.At.ground(), 0), Gc.And(Gc.And(S.Link.is(bs, two, 20, 0), S.Link.is(bs, two, 21, 0)), Gc.And(S.Link.is(bs, two, 44, 0), S.Link.is(bs, two, 45, 0)))))

# the first lane asked for the memory of so many pieces: 1, 3, 7 .. 63 of them, and the fewer the more often it had too little work for them
def Asked.now(+bs: Mm.Buffers, +two: Nat, +m: U32) -> Data:
  Gc.Alt({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, Hp.Ex(U32, x => Hp.Ex(U32, n => Hp.Ex(Nat, k => Gc.And(Gc.And(S.Link.is(bs, two, G.At.many(), x), S.Link.is(bs, two, G.At.less(), n)),
    Gc.And({x == U32.sub(U32.shln(1, 1n+k), 1) : U32}, Gc.And(Gc.Le(Nat.add(1n+k, U32.to_nat(n)), 6n), Gc.Le(U32.to_nat(n), 5n))))))))

# THE OFFERS THAT A BOARD SHOWS ARE THE ENTRIES FROM THE WORD 44 ON. The end of a lane ends its list at the first entry without a record, and has moved the word 44 over one that comes first. A lane that gives offers away
# marks the entries from there on, one after the other
# the entries from f + i on, n of them, have the records that the board in the bank b shows from its offer i on, and each has one
def Rows(n: Nat, +i: Nat, +f: Nat, +v: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(Nat.add(i, f)))), x), Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(b, 1n+i)), x), Gc.And({U32.is_eq(x, 0) == False{} : Bool}, Gc.Le(1n+Nat.add(i, f), Offers.most()))))), Rows(p, 1n+i, f, v, two, b))

# the first lane says no pages
def First.pages(l: Nat, +w: U32) -> Data:
  match l:
    case 0n:
      {U32.and(U32.shrn(w, 5n), 2047) == 0 : U32}
    case 1n+_:
      Unit

# the lane l. A board of another epoch does not count. When it says that the lane is free, the lane does no work
def Lined(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, Lane.still(l, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), Rows(As.Open(w), 0n, f, v, two, U32.is_eq(b, 1)))), First.pages(l, w))))))))

# n lanes from l on
def Lines(n: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Lined(bs, two, b, e, l), Lines(p, 1n+l, bs, two, b, e))

# What the first lane still has to say is for the bank that the next dispatch does not read: so its next start writes it. After its turn, o >= 1, that is the bank of this dispatch
def Echo.first(o: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32) -> Data:
  Gc.Alt(S.Link.is(bs, two, G.At.echo(), 0), Hp.Ex(Nat, id => S.Link.is(bs, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, Bool.pick(U32, Nat.is_eq(o, 0n), r, Other(r))), 2n)))))

# THE NUMBER OF THE EPOCH. It must not come round, so no pieces are made when it is 4294967288 or more (Pieces.most of ../../Machine/group.bend). After that a turn has at most three more stops. end: every epoch of a turn is before it
def Epoch.end() -> U32:
  4294967292

# before which number the epoch is between two stops: with pieces no stop came yet. Without them, but with a checkpoint, one came. m: the mode
def Epoch.top(+m: U32, ck: Maybe<&2, Ss.Call>) -> U32:
  match ck:
    case None{}:
      Epoch.end()
    case Some{_}:
      Bool.pick(U32, U32.is_eq(m, G.Mode.many()), 4294967288, 4294967289)

# and in a stop, where the word At.last says x: the last stop of the turn, 1, can come after another one, 2. The checkpoint is there until the last one ends
def Epoch.stops(+v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, e => Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.epoch(), e), Gc.And(S.Link.is(v, two, G.At.last(), x), Gc.And(S.Yes(U32.is_lt(e, Bool.pick(U32, U32.is_eq(x, 0), 4294967289, Bool.pick(U32, U32.is_eq(x, 1), 4294967291, 4294967290)))), Hp.Ex(U32, a => Gc.And(S.Link.is(v, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool})))))))

# All but the banks of the first lane
def Body.far(+i: Maybe<&2, Far>, t: Turn, +o: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Others.now.far(i, Turn{g, q, s, r, e, w}, o, a, All.tasks(a), cs, bs, p, k, c), Gc.And(Gc.And(Gc.And(Boards.now(o, bs, Prog.two(g), r, e, All.tasks(a)), Lines(o, 0n, bs, Prog.two(g), r, e)), Boards.pages(Nat.sub(o, 1n), bs, Prog.two(g), r, e, cs, p, k, c)), Gc.And(Gc.And(Mode.now(bs, Prog.two(g), r, e, All.tasks(a), o, m), Gc.And(Done.mode(All.tasks(a), m), Gc.And(New.now(bs, Prog.two(g), m), Asked.now(bs, Prog.two(g), m)))), Gc.And(Memory.now(g, q, cs, bs, m, All.check(a)),
        Gc.And(Gc.And(Gc.And(S.Link.is(bs, Prog.two(g), G.At.epoch(), e), Root.now(bs, Prog.two(g))), Gc.And(Root.idle(g, All.tasks(a), cs, bs), Echo.first(o, bs, Prog.two(g), r))), Gc.And(S.Link.is(bs, Prog.two(g), G.At.mode(), m), Gc.And(Pieces.are(bs, Prog.two(g), m, p, k, c, cs), S.Yes(U32.is_lt(e, Epoch.top(m, All.check(a)))))))))))

def Body(t: Turn, +o: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Body.far(None{}, t, o, a, cs, bs, m, p, k, c)

# ALL LANES AT WORK, between two dispatches, of which the last one had w lanes
def Works.now.far(+i: Maybe<&2, Far>, t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(Body.far(i, Turn{g, q, s, r, e, w}, w, a, cs, bs, m, p, k, c), Gc.And(Firsts(bs, Prog.two(g), r, e, w, m, p, k, c), Gc.And(Banks.now(bs, Prog.two(g), r, w, w), Away.now(bs, Prog.two(g), w, Cells.lanes(cs))))))))))

def Works.now(t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  Works.now.far(None{}, t, a, bs)

# A stop
# ------
#
# The first lane ended the epoch before this one, and moves all that the program needs to one old space. The collection takes several dispatches, and until it ends the memory has
# gaps, no lane has a place of its own, and S.Cells.fine says nothing true.

# the registers as Halt of ../../Machine/group.bend leaves them. o: where the old space starts that the stop collects, z: where the new one starts. gaps: how many words from o on are no cells, at least
def Halted.regs(+n: Lr.Nums, +v: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs) -> Data:
  Gc.And(Ls.Words(Gc.Regs.words(r), n, v, 0, 8n), Gc.And(Ls.Has(n, Nt.Wd.adr{start}, v, 0, 20n), Gc.And(Ls.Has(n, Nt.Wd.adr{o}, v, 0, 21n),
    Gc.And(Ls.Has(n, Nt.Wd.num{gaps}, v, 0, 22n), Gc.And(Ls.Has(n, Nt.Wd.adr{lim}, v, 0, 25n), Gc.And(Ls.Has(n, Nt.Wd.adr{base}, v, 0, 27n), Ls.Has(n, Nt.Wd.adr{z}, v, 0, 28n)))))))

# A stop collects from the word o on, as lane_stopped.bend takes it: all cells there that the program needs are in the nursery, or in the old space, where the gaps have room. The nursery of the
# first lane is in the middle of this old space, so no old cell is in it. The cells before o stay: they are shown
def Halted.places(+y: Rt.Layout, +shown: List<&2, Gc.Spot>, +news: List<&2, Gc.Spot>, +olds: List<&2, Gc.Spot>, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs) -> Data:
  match r:
    case Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}:
      Gc.And(Gc.And({from == Nt.Wd.adr{o} : Nt.Wd}, Gc.And({to == Nt.Wd.adr{0n} : Nt.Wd}, {full == 0n : Nat})), Gc.And(Hp.Ex(Nat, h => Hp.Ex(Nat, t => Sd.Fits(y, start, lim, o, z, gaps, hp, l, top, end, next, news, olds, h, t))),
        Gc.And(Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), Gc.And(Gc.Le(base, Rt.Layout.start(y)), Gc.And(Gc.Le(Rt.Layout.start(y), o), Gc.And(Gc.Le(o, start), Gc.And(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), end))))))),
          Gc.And(Gc.And(Lh.Cells(shown), Ap.Within(shown, 32n, o)), Hp.Spots.apart(shown, Nat.sub(base, S.Watch.words()), S.Watch.words())))))

# where a stop starts to collect: behind the checkpoint, or, when nobody needs one any more, where one lane does. x: whether the stop is the last one of the turn: 1; or the one before it: 2
def Halted.from(ck: Maybe<&2, Ss.Call>, +y: Rt.Layout, +b: Nat, +x: U32, +shown: List<&2, Gc.Spot>, +o: Nat, +z: Nat) -> Data:
  match ck:
    case None{}:
      Gc.And({x == 0 : U32}, Gc.And({shown == Nil{} : List<&2, Gc.Spot>}, Gc.And({o == Rt.Layout.start(y) : Nat}, {z == Rt.Layout.old(y) : Nat})))
    case Some{_}:
      Gc.Alt(Gc.And({U32.is_eq(x, 1) == False{} : Bool}, {o == b : Nat}), Gc.And({x == 1 : U32}, Gc.And({shown == Nil{} : List<&2, Gc.Spot>}, Gc.And({o == Rt.Layout.start(y) : Nat}, {z == Rt.Layout.old(y) : Nat}))))

# the lane still watches the frames xs of the call c, but offers none of them. The next collection drops the last ones when there are too many
def Halted.watched(+c: Ss.Call, +w: Nt.Wd, +xs: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +s: S.Space) -> Data:
  Gc.And(Noted.fine(xs, c, 0n), Gc.And(Gc.And(Room.now(m, s, List.length(&2, S.Noted, xs)), Room.keeps(m, s, 0n)), Watched.at(S.Watched.noted(xs), m, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c)))))

# a stop that is not the last one gathers behind the nursery that comes after it: this has the words that the class of the pieces gives
def Halted.room(ck: Maybe<&2, Ss.Call>, +two: Nat, +v: Mm.Buffers, +b: Nat, +x: U32, +z: Nat) -> Data:
  match ck:
    case None{}:
      Unit
    case Some{_}:
      Gc.Alt({x == 1 : U32}, Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), Gc.And(S.Yes(U32.is_lt(c, 4)), {z == Nat.add(Nursery.words(c), b) : Nat}))))

def Halted.real(ck: Maybe<&2, Ss.Call>, +y: Rt.Layout, +shown: List<&2, Gc.Spot>) -> Data:
  match ck:
    case None{}:
      Unit
    case Some{_}:
      Shown.real(shown, y)

# the cells that the stop shows are apart, and none of them points out of them. With a checkpoint they are behind the start of the old space
def Halted.shown(ck: Maybe<&2, Ss.Call>, +y: Rt.Layout, +shown: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>) -> Data:
  Gc.And(Gc.And(S.Yes(S.Spots.are_apart(shown)), Lh.Closed(shown, shown, m)), Halted.real(ck, y, shown))

# the memory m of the lane there. The checkpoint is in it: as long as the collection has no memory, the program may go back
# also the last stop of a turn, which gathers the checkpoint too, starts behind it
def Halted.past(ck: Maybe<&2, Ss.Call>, +b: Nat, +start: Nat) -> Data:
  match ck:
    case None{}:
      Unit
    case Some{_}:
      Gc.Le(b, start)

# The places that the stop starts from: the bottom frame, the checkpoint, the watched frames, the shown cells and those of the lane
def Halted.spots(+y: Rt.Layout, +b: Nat, +shown: List<&2, Gc.Spot>, +news: List<&2, Gc.Spot>, +olds: List<&2, Gc.Spot>, +base: Nat) -> List<&2, Gc.Spot>:
  Con{Se.Bottom(), Con{Gc.Spot{Rt.Layout.old(y), Nat.sub(b, Rt.Layout.old(y))}, Con{Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, news, olds))}}}

def Halted.memory(g: Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +v: Mm.Buffers, +ps: List<&2, Gc.Spot>) -> Data:
  match g:
    case Prog{+bs, +n, +y, +top, +two, +ms}:
      Hp.Ex(List<&2, Gc.Spot>, shown => Hp.Ex(List<&2, Gc.Spot>, news => Hp.Ex(List<&2, Gc.Spot>, olds => Hp.Ex(Gc.Regs, r => Hp.Ex(Nat, start => Hp.Ex(Nat, lim => Hp.Ex(Nat, base => Hp.Ex(Nat, o => Hp.Ex(Nat, z => Hp.Ex(Nat, gaps => Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(Nat, b => Hp.Ex(U32, x =>
        Gc.And(Gc.And(Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r), Gc.And(Halted.regs(n, v, start, lim, base, o, z, gaps, r), Gc.And(S.Arrays.at(0n, n, v, m, S.Space{start, lim, base, o, r, S.Lay{news, olds}}), Gc.And(Ah.Flats(m, Pages.most()), Spaces.pages([S.Lane{0n, S.Space{start, lim, base, o, r, S.Lay{news, olds}}}], y))))),
          Gc.And(Gc.And(S.Holds.all(m, S.Lay{news, olds}, shown, Ss.Call.trees(c), ws), Halted.watched(c, Call.word(c, ws), xs, m, shown, S.Space{start, lim, base, o, r, S.Lay{news, olds}})),
            Gc.And(Check.at(Prog{bs, n, y, top, two, ms}, q, S.Cells{m, Nil{}, Nil{}, Nil{}}, v, ck, b), Gc.And(S.Link.is(v, two, G.At.last(), x), Gc.And(Halted.from(ck, y, b, x, shown, o, z), Gc.And(Halted.past(ck, b, start), Gc.And({base == Rt.Layout.start(y) : Nat}, Gc.And(Halted.room(ck, two, v, b, x, z), Gc.And(Halted.shown(ck, y, shown, m), {ps == Halted.spots(y, b, shown, news, olds, base) : List<&2, Gc.Spot>}))))))))))))))))))))))

# the machine is at the collection for the function of the call c, as Collect of ../../Machine/group.bend leaves it: behind the words of the call is the function, as a place of the runtime
def Halted.at(g: Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, x: S.Cpu, +v: Mm.Buffers, +ps: List<&2, Gc.Spot>) -> Data:
  match g x:
    case Prog{+bs, +n, +y, +top, +two, +ms} S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Hp.Ex(Bool, bank => Hp.Ex(U32, at => Hp.Ex(U32, tb => Hp.Ex(U32, i => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(List<&2, Nt.Wd>, m =>
        Gc.And(Gc.And({sp == 1 : U32}, Gc.And({fp == Gr.U(Fr.Fp(1n, top, bank)) : U32}, {alt == Gr.U(Fr.Alt(1n, top, bank)) : U32})),
          Gc.And(Gc.And({acc == 4294967295 : U32}, Calm(v)),
          Gc.And(Lr.Place.at(n, Ss.Call.fn(c), at), Gc.And(Gc.And({Me.Read(v, 3, 1) == Some{tb} : Maybe<&2, U32>}, Gc.And({Me.Read(v, 3, U32.add(tb, Gr.U(1n+List.length(&2, Nt.Wd, ws)))) == Some{i} : Maybe<&2, U32>}, {pc == U32.inc(i) : U32})),
            Gc.And(Ls.Words(ws, n, v, 0, Fr.Fp(1n, top, bank)), Gc.And(W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(1n, top, bank), List.length(&2, Nt.Wd, ws))), 0, 0), Gc.And(W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(1n, top, bank), 1n+List.length(&2, Nt.Wd, ws))), at, 1920),
              Gc.And(Lw.Words(m, n, ms, v, 1, 0n), Halted.memory(Prog{bs, n, y, top, two, ms}, q, c, ck, ws, m, v, ps)))))))))))))))

# the words of the first lane in a stop: no fork parks, it offers no call (44, 45), it still has its entries (20), 24 at most, and no call beside waits (21)
def Stop.links(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Link.is(v, two, G.At.park(), 0), Gc.And(S.Link.is(v, two, 44, 0), Gc.And(S.Link.is(v, two, 45, 0), Gc.And(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, 20, x), Gc.Le(U32.to_nat(x), 24n))), S.Link.is(v, two, 21, 0)), Epoch.stops(v, two)))))

# In the dispatch in which the first lane starts the stop, the other lanes go on and write cells of their own. The first lane takes no turn of the stop then: so only the places ps are as they were. From its first turn on
# nobody else writes, and the walk has the whole memory
def Halted.held(+j: Nat, +ps: List<&2, Gc.Spot>, +w: Mm.Buffers, +v: Mm.Buffers, +two: Nat) -> Data:
  Gc.Alt(S.View.same(0n, w, v, two), Gc.And({j == 0n : Nat}, Gc.And(Se.Spots.both(ps, w, v), Gc.And({W.Size(v, 1) == W.Size(w, 1) : Maybe<&2, U32>}, Gc.And(Sc.Buffer.same(w, v, 2), Gc.And(Sc.Buffer.same(w, v, 3),
    S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), w, 0, 16n, v, 0, 16n)))))))

# the first lane in a stop of the program at the call c, on its slice v
def Halts.body(+g: Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +last: Bool, +ps: List<&2, Gc.Spot>) -> Data:
  Gc.And(Gc.And(Calls.in(u, Prog.two(g)), Halted.at(g, q, c, ck, x, u, ps)), Gc.And(Collects.on(j, Prog.two(g), x, u, z, w, last), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Gc.And(Status.now(0n, Prog.two(g), w, v), Unread(last, w, v)), Stop.links(v, Prog.two(g)))), Gc.And(Halted.held(j, ps, w, v, Prog.two(g)), Scan.same(w, v, Prog.two(g))))))

def Halts.at.far(+i: Maybe<&2, Far>, +g: Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(Nat, j => Hp.Ex(Bool, last => Hp.Ex(List<&2, Gc.Spot>, ps => Asked(i, 0n, Far.on{False{}, j, last}, Halts.body(g, q, c, ck, v, x, z, u, w, j, last, ps)))))))))

def Halts.at(+g: Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers) -> Data:
  Halts.at.far(None{}, g, q, c, ck, v)

# the program alone, at the call c
def Alone(c: Ss.Call, ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{[S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}], Nil{}, ck}

# a stop as S.All.stop, where the program may still go back to the checkpoint
def All.halt(a: S.All) -> S.All:
  match a:
    case S.All{Con{t, _}, _, ck}:
      S.All{[S.Task.stop(t)], Nil{}, ck}
    case a0:
      a0

# the state in a stop after the first o lanes: the program is all that is left. e: the epoch that the stop began
def Stop.body.far(+i: Maybe<&2, Far>, t: Turn, +o: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => Gc.And({a == Alone(c, ck) : S.All}, Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, Prog.two(g), v), Halts.at.far(i, g, q, c, ck, v)))))),
        Gc.And(Lanes.now(Nat.sub(Lanes.most(), 1n), Turn{g, q, s, r, e, w}, g, e, o, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0), Gc.And(Boards.quiet(o, bs, Prog.two(g), r, e),
          Gc.And(Gc.And(S.Link.is(bs, Prog.two(g), G.At.epoch(), e), Root.now(bs, Prog.two(g))), Gc.And(S.Link.is(bs, Prog.two(g), G.At.mode(), G.Mode.stop()), S.Yes(U32.is_lt(e, Epoch.end())))))))

def Stop.body(t: Turn, +o: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Stop.body.far(None{}, t, o, a, bs)

def Stops.now.far(+i: Maybe<&2, Far>, t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Stop.body.far(i, Turn{g, q, s, r, e, w}, w, a, bs), Gc.And(Firsts(bs, Prog.two(g), r, e, w, G.Mode.stop(), 0, 0, 0), Banks.now(bs, Prog.two(g), r, w, w)))

def Stops.now(t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  Stops.now.far(None{}, t, a, bs)

# THE STATE BETWEEN TWO DISPATCHES, where a is what the lanes do
def Between.lanes.far(+i: Maybe<&2, Far>, +t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Works.now.far(i, t, a, bs), Stops.now.far(i, t, a, bs))

def Between.lanes(+t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  Between.lanes.far(None{}, t, a, bs)

# The word 34 of control says no more pages than the memory has. It says fewer from an answer of the host on until the program writes it: a collection in the first module may have asked, and the module of many lanes comes before the program does so
# p: what the word says, n: the words of the memory, q: its pages
def Counted(+bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, n => Gc.And(S.Control.is(bs, 34, p), Gc.And({W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, Gc.And(S.Yes(U32.is_lt(p, 65536)), Hp.Ex(U32, q => Gc.And(Gc.And(S.Yes(U32.is_lt(q, 65536)), {n == U32.mul(q, 16384) : U32}), S.Yes(U32.is_le(p, q)))))))))

# n places from that of Back.fn(i) on, at the words tb + 42 + i of the code: the function of ../../../../Compiler/Runtime/lanes.bend that loads i words and goes to the next one
def Back.places(n: Nat, +i: Nat, +nn: Lr.Nums, +tb: U32, +v: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Hp.Ex(U32, at => Gc.And(Lr.Place.at(nn, Nt.Fn.rt{Rl.Back.fn(i)}, at), {Me.Read(v, 3, U32.add(tb, U32.add(U32.from_nat(i), 42))) == Some{at} : Maybe<&2, U32>})), Back.places(p, 1n+i, nn, tb, v))

def Back.table(+nn: Lr.Nums, +tb: U32, +v: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 3, 1) == Some{tb} : Maybe<&2, U32>}, Back.places(41n, 0n, nn, tb, v))

# The buffer 3 has the program, with the table that the way back reads, by the layout of the target, and at most 64 lanes take part. Each block of it fits into a frame: it has at most 39 words in use (Ss.Fix.fine)
def Loaded(t: Turn, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{Prog{+ps, +n, +y, +top, +two, +ms}, +q, _, _, _, +w}:
      Gc.And(Gc.Le(w, Lanes.most()), Gc.And(Pr.Loaded(q, ps, n, y, top, two, ms, bs), Gc.And(Counted(bs), Gc.And(Hp.Ex(U32, tb => Back.table(n, tb, bs)), Gc.And({y == Tn.layout() : Rt.Layout}, Ss.Fix.fine(q))))))

# The turn that starts at s, with the answer of the host in it, gets stuck: Flow has no rule for it, and no result. A turn may end with a value that is no function, like Do{[], 0}, and ask for an input. When the program has got it, it says that it
# has no result (6). A program whose types are right never does so (found by rolecall)
def Stuck(+g: Prog, +s: Fl.Step) -> Data:
  Hp.Ex(Nat, n => {Fl.State.run(n, Prog.blocks(g), s) == Fl.Step.stuck{} : Fl.Step})

def Turn.stuck(t: Turn) -> Data:
  match t:
    case Turn{+g, _, +s, _, _, _}:
      Stuck(g, s)

# The host is asked for nothing, or for pages, or the run ends (5: no memory; 6: the turn gets stuck, so p). It may be asked for something else only after the last call: then no other task and no checkpoint is left
def Goes(-p: Data, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, q => Gc.And(S.Control.is(bs, 0, q), Gc.Alt({q == 0 : U32}, Gc.Alt({q == 4 : U32}, Gc.Alt({q == 5 : U32}, Gc.And({q == 6 : U32}, p))))))

def Is.over(+a: S.All) -> Data:
  Hp.Ex(Fl.Val, v => {a == Alone(Ss.Call.done{v}, None{}) : S.All})

# the last call, and the mode is none or new, as Done.task says: no lane stops then
def Lasts(+two: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.And(Is.over(a), Hp.Ex(U32, m => Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}))))

def Asks.fit(-p: Data, +two: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Goes(p, bs), Lasts(two, a, bs))

def Between.far(+i: Maybe<&2, Far>, +t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.And(Between.lanes.far(i, t, a, bs), Gc.And(Loaded(t, bs), Asks.fit(Turn.stuck(t), Turn.two(t), a, bs)))

def Between(+t: Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  Between.far(None{}, t, a, bs)

# each task is of the program (Task.real of lanes_offer_real.bend), so the offers of its frames are
def Owns.real(ts: List<&2, S.Task>, +bs: S.Blocks(), +s: Fl.Step) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(Of.Task.real(bs, s, t), Owns.real(rest, bs, s))

# and the call after a stop is too
def All.real(a: S.All, +bs: S.Blocks(), +s: Fl.Step) -> Data:
  match a:
    case S.All{ts, _, ck}:
      Gc.And(Owns.real(ts, bs, s), Of.Check.real(bs, s, ck))

# what the lanes do is what the program does, from the start of its turn
def Means(t: Turn, +a: S.All) -> Type:
  match t:
    case Turn{+g, _, +s, _, _, _}:
      S.All.fine(Prog.blocks(g), s, a) & All.real(a, Prog.blocks(g), s)

# The next dispatch begins with buffers without marks, so the state is said of those
def State.far(+i: Maybe<&2, Far>, +t: Turn, +bs: Mm.Buffers) -> Type:
  Sigma<S.All, a => Means(t, a) & Between.far(i, t, a, Mm.Buffers.settle(bs))>

def State(+t: Turn, +bs: Mm.Buffers) -> Type:
  State.far(None{}, t, bs)

# In the middle of a dispatch
# ---------------------------

# the offers that the lanes from o on, n of them, show in the bank that this dispatch reads are those that they still have
def Offers.same(n: Nat, +o: Nat, +ts0: List<&2, S.Task>, +ts: List<&2, S.Task>) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+k:
      Gc.And({S.Tasks.offers(ts0, o) == S.Tasks.offers(ts, o) : List<&2, Nat>}, Offers.same(k, 1n+o, ts0, ts))

# What this dispatch reads is what the last one, of w0 lanes, wrote. ts: the tasks now
def Read.now(t: Turn, +o: Nat, +w0: Nat, +ts: List<&2, S.Task>, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, _, _, +r, +e, +w}:
      Gc.And(Lines(Nat.sub(w0, o), o, bs, Prog.two(g), Other(r), e), Gc.And(Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Firsts(bs, Prog.two(g), Other(r), e, w0, m, p, k, c))))),
        Hp.Ex(List<&2, S.Task>, ts0 => Gc.And(Boards.now(w0, bs, Prog.two(g), Other(r), e, ts0), Offers.same(Nat.sub(w, o), o, ts0, ts)))))

# the first lane has written its words for the next dispatch, once it had its turn
def Said.first(+o: Nat, f: Data) -> Data:
  Gc.Alt({o == 0n : Nat}, f)

# all lanes go on
# the boards that the first lane reads say the pages of now: nobody had a turn since
def Heard.pages(o: Nat, +w0: Nat, +w: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +cs: S.Cells, +p: U32, +k: U32, +c: U32) -> Data:
  match o:
    case 0n:
      Gc.And(Boards.pages(Nat.sub(w0, 1n), bs, two, b, e, cs, p, k, c), Away.now(bs, two, w0, Cells.lanes(cs)))
    case 1n+_:
      Away.now(bs, two, w, Cells.lanes(cs))

# What the first lane said of the pieces in the last dispatch, from which the other lanes know theirs: it is so still, or there were none, and then only the first lane has memory. This does not ask the mode of now, which may
# have changed in this dispatch: a lane that goes on then still says the pages of its piece
def Read.pieces(+bs: Mm.Buffers, +two: Nat, +b: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells) -> Data:
  Gc.Alt(Gc.And(S.Link.is(bs, two, U32.add(G.At.pieces(), b), Pieces.word(G.Mode.many(), p, k, c)), Gc.And(Gc.Le(U32.to_nat(p), U32.to_nat(65535)), Gc.And(Gc.Le(U32.to_nat(k), 63n), Gc.Le(U32.to_nat(c), 3n)))),
    Gc.And(S.Link.is(bs, two, U32.add(G.At.pieces(), b), 0), Alone.first(cs)))

# the pieces when the first lane is in a new epoch: a lane from 1 on works on in its own, and the words of the pieces are as they were
def Old.pieces(+bs: Mm.Buffers, +two: Nat, +b: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells) -> Data:
  Gc.And(Read.pieces(bs, two, b, p, k, c, cs), Hp.Ex(U32, m => Pieces.are(bs, two, m, p, k, c, cs)))

def Mid.on.far(+i: Maybe<&2, Far>, t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(Body.far(i, Turn{g, q, s, r, e, w}, o, a, cs, bs, m, p, k, c), Gc.And(Gc.And(Read.now(Turn{g, q, s, r, e, w}, o, w0, All.tasks(a), bs), Gc.And(Deal.now(Turn{g, q, s, r, e, w}, o, w0, All.tasks(a), cs, bs), Gc.And(Heard.pages(o, w0, w, bs, Prog.two(g), Other(r), e, cs, p, k, c), Read.pieces(bs, Prog.two(g), Other(r), p, k, c, cs)))), Gc.And(Said.first(o, Firsts(bs, Prog.two(g), r, e, w, m, p, k, c)), Banks.now(bs, Prog.two(g), r, o, w)))))))))

def Mid.on(t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Mid.on.far(None{}, t, o, w0, a, bs)

# the program at the call c has the memory of one lane again
def Root.back.at(+g: Prog, +q: Ss.Fix, +c: Ss.Call, +bs: Mm.Buffers, +m: List<&2, Nt.Wd>, +x: S.Space, -walk: Data) -> Data:
  Gc.And(Gc.And(Gc.And(Gc.And(S.Cells.fine(Prog.layout(g), S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}), Gc.And(Cells.real(Prog.layout(g), bs, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}), Se.Cells.told(Prog.nums(g), Prog.marks(g), bs, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}))), Spaces.order([S.Lane{0n, x}], Prog.layout(g))),
    Gc.And(S.Link.is(bs, Prog.two(g), G.At.echo(), 0), walk)),
      Gc.And(Memory.now(g, q, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, bs, G.Mode.off(), None{}), Call.goes(c)))

def Root.back.far(+i: Maybe<&2, Far>, +g: Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +bs: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(S.Space, x => Root.back.at(g, q, c, bs, m, x, Task.goes.far(i, g, e, Nil{}, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}))))

def Root.back(+g: Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +bs: Mm.Buffers) -> Data:
  Root.back.far(None{}, g, q, e, c, bs)

# the first lane began the epoch 1 + e: it stopped the others at its call c, and keeps the checkpoint, or the program is back at the call of the checkpoint
def Root.new.far(+i: Maybe<&2, Far>, +g: Prog, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(Ss.Call, c => Gc.And({All.halt(a) == Alone(c, All.check(a)) : S.All}, Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, Prog.two(g), v), Halts.at.far(i, g, q, c, All.check(a), v))), S.Link.is(bs, Prog.two(g), G.At.mode(), G.Mode.stop())))),
    Hp.Ex(Ss.Call, c => Gc.And({S.All.back(a) == Alone(c, None{}) : S.All}, Gc.And({All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Gc.And(Gc.And(Root.back.far(i, g, q, U32.inc(e), c, bs), Gc.And(Board.now(bs, Prog.two(g), r, U32.inc(e), All.tasks(Alone(c, None{})), 0n), Lined(bs, Prog.two(g), r, U32.inc(e), 0n))), S.Link.is(bs, Prog.two(g), G.At.mode(), G.Mode.off()))))))

def Root.new(+g: Prog, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +bs: Mm.Buffers) -> Data:
  Root.new.far(None{}, g, q, r, e, a, bs)

# While the lanes from 1 on work on the cells cs, the program needs places that none of them writes: the checkpoint ends at the word b, and they write only behind it
def Check.place(+y: Rt.Layout, +b: Nat) -> Gc.Spot:
  Gc.Spot{Rt.Layout.old(y), Nat.sub(b, Rt.Layout.old(y))}

def Space.places(+y: Rt.Layout, s: Maybe<&2, S.Space>) -> List<&2, Gc.Spot>:
  match s:
    case None{}:
      Nil{}
    case Some{+s}:
      S.Space.spans(y, s)

def Space.cells(s: S.Space) -> List<&2, Gc.Spot>:
  match s:
    case S.Space{_, _, _, _, _, S.Lay{+new, +old}}:
      List.append(&2, Gc.Spot, new, old)

# what stays as it is while the first lane is out of the way: the bottom frame, the checkpoint, the shown cells, and the places that the first lane has in cs
def Root.places(+y: Rt.Layout, +b: Nat, cs: S.Cells) -> List<&2, Gc.Spot>:
  match cs:
    case S.Cells{_, +shown, _, +ss}:
      Con{Se.Bottom(), Con{Check.place(y, b), List.append(&2, Gc.Spot, shown, Space.places(y, S.Spaces.of(ss, 0n)))}}

# as Halts.at, in the dispatch that begins the stop
def Halts.first.far(+i: Maybe<&2, Far>, +g: Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +cs: S.Cells, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(Bool, last => Hp.Ex(List<&2, Gc.Spot>, ps => Asked(i, 0n, Far.on{False{}, 0n, last}, Gc.And(P.Cover(ps, Root.places(Prog.layout(g), b, cs)), Halts.body(g, q, c, ck, v, x, z, u, w, 0n, last, ps)))))))))

# as Root.back, while others still work: the memory and the cells of the program are before b, and it is on the way back to its call c. It takes no turn in this dispatch
def Root.walk.far(+i: Maybe<&2, Far>, +g: Prog, +e: U32, +c: Ss.Call, +cs: S.Cells, +s: S.Space, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, Prog.two(g), v), Gc.And(S.Link.is(v, Prog.two(g), G.At.epoch(), e), Gc.And(Gc.And(S.Link.is(v, Prog.two(g), 17, S.Doing(0n, None{})), Gc.And(Own.place(None{}, v, Prog.two(g)), Ready.of(v, Prog.two(g), None{}, Nil{}, Nil{}))), Lane.comes.far(i, g, 0n, None{}, c, Nil{}, cs, s, v)))))

def Root.aside.far(+i: Maybe<&2, Far>, +g: Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +b: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(S.Space, x => Gc.And(Gc.And(Gc.Le(List.length(&2, Nt.Wd, m), b), P.Cover(Space.cells(x), [Check.place(Prog.layout(g), b)])), Root.back.at(g, q, c, bs, m, x, Root.walk.far(i, g, e, c, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, x, bs)))))

# the others begin behind b, and b is not before the old space of one lane. The shown cells are behind its start: a helper that goes on in its call still names them
def Others.stood(+y: Rt.Layout, +b: Nat, +cs: S.Cells) -> Data:
  Gc.And(Others.past(y, b, cs), Gc.And(Gc.Le(Rt.Layout.old(y), b), Shown.real(Se.Cells.shown(cs), y)))

# as Root.new, while others still work on the cells cs
def Root.stood.far(+i: Maybe<&2, Far>, +g: Prog, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, b => Gc.And(Others.stood(Prog.layout(g), b, cs), Gc.Alt(Hp.Ex(Ss.Call, c => Gc.And({All.halt(a) == Alone(c, All.check(a)) : S.All}, Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, Prog.two(g), v), Halts.first.far(i, g, q, c, All.check(a), b, cs, v))), S.Link.is(bs, Prog.two(g), G.At.mode(), G.Mode.stop())))),
    Hp.Ex(Ss.Call, c => Gc.And({S.All.back(a) == Alone(c, None{}) : S.All}, Gc.And({All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Gc.And(Gc.And(Root.aside.far(i, g, q, U32.inc(e), c, b, bs), Gc.And(Board.now(bs, Prog.two(g), r, U32.inc(e), All.tasks(Alone(c, None{})), 0n), Lined(bs, Prog.two(g), r, U32.inc(e), 0n))), S.Link.is(bs, Prog.two(g), G.At.mode(), G.Mode.off()))))))))

# the lanes from 1 to k wrote their boards in the epoch e
def Boards.known(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 1n+p, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, r)), w), Board.epoch(w, e))))), Boards.known(p, bs, two, r, e))

# THE FIRST LANE STOPPED THE OTHERS in this dispatch. They do not know it yet, and go on in the epoch e: nobody asks for what they do
def Mid.off.far(+i: Maybe<&2, Far>, t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(Gc.Le(1n, o), Gc.And(Others.now(Turn{g, q, s, r, e, w}, o, a, S.Tasks.rest(All.tasks(a)), cs, bs, p, k, c), Gc.And(Gc.And(Boards.known(Nat.sub(o, 1n), bs, Prog.two(g), r, e), Board.quiet(bs, Prog.two(g), r, U32.inc(e), 0n)), Gc.And(Gc.And(Read.now(Turn{g, q, s, r, e, w}, o, w0, All.tasks(a), bs), Gc.And(Deal.now(Turn{g, q, s, r, e, w}, o, w0, All.tasks(a), cs, bs), Old.pieces(bs, Prog.two(g), Other(r), p, k, c, cs))),
          Gc.And(Root.stood.far(i, g, q, r, e, a, cs, bs), Gc.And(Gc.And(S.Link.is(bs, Prog.two(g), G.At.epoch(), U32.inc(e)), Root.now(bs, Prog.two(g))), Gc.And(Firsts(bs, Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0), Gc.And(Banks.now(bs, Prog.two(g), r, o, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), Epoch.end())))))))))))))))

def Mid.off(t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Mid.off.far(None{}, t, o, w0, a, bs)

# in a stop that began in a dispatch before
def Mid.stop.far(+i: Maybe<&2, Far>, t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Stop.body.far(i, Turn{g, q, s, r, e, w}, o, a, bs), Gc.And(Gc.And(Firsts(bs, Prog.two(g), Other(r), e, w0, G.Mode.stop(), 0, 0, 0), Boards.quiet(w0, bs, Prog.two(g), Other(r), e)), Gc.And(Said.first(o, Firsts(bs, Prog.two(g), r, e, w, G.Mode.stop(), 0, 0, 0)), Banks.now(bs, Prog.two(g), r, o, w))))

def Mid.stop(t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Mid.stop.far(None{}, t, o, w0, a, bs)

# the word 34 is the number of the pages of the memory. Counted says only that it is no more
def Pages.exact(+bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, q => Gc.And(S.Control.is(bs, 34, q), Pages.are(bs, 1, q)))

# When the first lane asks for its own memory, the word 34 is exact: with fewer pages in it, the program would take a refusal for more memory. Own memory is asked for when At.short is own, or in the mode asked. own is 1 before the end of the turn has asked, and 2 behind it
def Question.pages(+bs: Mm.Buffers, +own: U32, +p: U32, +m: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(p, own) == False{} : Bool}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}), Pages.exact(bs))

# As Question.pages with own 1. Also in the mode many: there the first lane may find in its turn that it is short, and sets At.short to 1
def Question.pages.first(+bs: Mm.Buffers, +p: U32, +m: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(p, 1) == False{} : Bool}, Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {U32.is_eq(m, G.Mode.many()) == False{} : Bool})), Pages.exact(bs))

# What the first lane asks the host after its turn. s: the status, x: the word 3, a: At.asks, which says for which buffer the program asks for pages, p: At.short, m: the mode. Either nobody asks for
# pages; or the first lane asks for its own memory, for pieces or as it is short; or the program asks. The last ones to end a turn are alone, without entries (lanes_boots.bend)
def Question.words(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, s => Hp.Ex(U32, x => Hp.Ex(U32, a => Hp.Ex(U32, p => Hp.Ex(U32, m => Gc.And(Gc.And(S.Control.is(bs, 0, s), Gc.And(S.Control.is(bs, 3, x), Gc.And(S.Link.is(bs, two, G.At.asks(), a), Gc.And(S.Link.is(bs, two, G.At.short(), p), S.Link.is(bs, two, G.At.mode(), m))))),
    Gc.And(Gc.Alt(Gc.And({U32.is_eq(s, 4) == False{} : Bool}, Gc.And({a == 0 : U32}, Gc.And({U32.is_eq(p, 2) == False{} : Bool}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))),
      Gc.Alt(Gc.And({s == 4 : U32}, Gc.And({x == 1 : U32}, Gc.And({a == 0 : U32}, Gc.Alt(Gc.And({m == G.Mode.asked() : U32}, {U32.is_eq(p, 2) == False{} : Bool}), Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {p == 2 : U32}))))),
        Gc.And({s == 4 : U32}, Gc.And(Gc.And({x == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), Gc.And({U32.is_eq(p, 2) == False{} : Bool}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))))),
      Gc.And(Gc.Alt({s == 0 : U32}, S.Control.is(bs, 5, 0)), Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), S.Link.is(bs, two, 20, 0)))))))))))))

# As Question.words, and the word 34 is exact when the first lane asks for its own memory
def Question.now(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, s => Hp.Ex(U32, x => Hp.Ex(U32, a => Hp.Ex(U32, p => Hp.Ex(U32, m => Gc.And(Gc.And(S.Control.is(bs, 0, s), Gc.And(S.Control.is(bs, 3, x), Gc.And(S.Link.is(bs, two, G.At.asks(), a), Gc.And(S.Link.is(bs, two, G.At.short(), p), S.Link.is(bs, two, G.At.mode(), m))))),
    Gc.And(Gc.Alt(Gc.And({U32.is_eq(s, 4) == False{} : Bool}, Gc.And({a == 0 : U32}, Gc.And({U32.is_eq(p, 2) == False{} : Bool}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))),
      Gc.Alt(Gc.And({s == 4 : U32}, Gc.And({x == 1 : U32}, Gc.And({a == 0 : U32}, Gc.Alt(Gc.And({m == G.Mode.asked() : U32}, {U32.is_eq(p, 2) == False{} : Bool}), Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {p == 2 : U32}))))),
        Gc.And({s == 4 : U32}, Gc.And(Gc.And({x == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), Gc.And({U32.is_eq(p, 2) == False{} : Bool}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))))),
      Gc.And(Gc.Alt({s == 0 : U32}, S.Control.is(bs, 5, 0)), Gc.And(Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), S.Link.is(bs, two, 20, 0))))), Question.pages(bs, 2, p, m))))))))))

# THE START OF A DISPATCH. The host answered, and the first lane has not read it yet: the word i of control that counts the pages gets the answer, the word 4, first of all (Owner.start of ../../Machine/group.bend). The first lane asked for the memory
# (At.asks is 1, or it asked for pages of its own) or for the arrays (At.asks is 2). Before that the word i is the old count, and the lanes are at the walk of a state that has the new one
def Word.says(m: Maybe<&2, U32>, +x: U32) -> Bool:
  match m:
    case Some{y}:
      U32.is_eq(y, x)
    case None{}:
      False{}

def Owed.own(+two: Nat, +bs: Mm.Buffers) -> Bool:
  Bool.and(Word.says(S.Link(bs, two, G.At.asks()), 0), Bool.or(Word.says(S.Link(bs, two, G.At.short()), 2), Word.says(S.Link(bs, two, G.At.mode()), G.Mode.asked())))

def Owed.word(+two: Nat, +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, Bool.or(Word.says(S.Link(bs, two, G.At.asks()), 1), Owed.own(two, bs)), Some{34}, Bool.pick(Maybe<&2, U32>, Word.says(S.Link(bs, two, G.At.asks()), 2), Some{38}, None{}))

# the word that the first lane writes first of all
def Owed(+two: Nat, +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, Word.says(Me.Read(bs, 0, 0), 0), Owed.word(two, bs), None{})

def Started.put(i: Maybe<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, U32, Mm.Buffers, i, +j => Maybe.bind(&2, U32, Mm.Buffers, Me.Read(bs, 0, 4), +q => Me.Write(bs, 0, j, q)))

def Started.or(m: Maybe<&2, Mm.Buffers>, bs: Mm.Buffers) -> Mm.Buffers:
  match m:
    case Some{u}:
      u
    case None{}:
      bs

def Started(+two: Nat, +bs: Mm.Buffers) -> Mm.Buffers:
  Started.or(Started.put(Owed(two, bs), bs), bs)

# the buffers that the lane l finds at its start, as the state has them: the lanes after the first one find the words written
def Now(l: Nat, +two: Nat, +bs: Mm.Buffers) -> Mm.Buffers:
  match l:
    case 0n:
      Started(two, bs)
    case 1n+_:
      bs

def Within.lanes.far(+i: Maybe<&2, Far>, +t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt(Mid.on.far(i, t, o, w0, a, bs), Gc.Alt(Mid.off.far(i, t, o, w0, a, bs), Mid.stop.far(i, t, o, w0, a, bs))), Said.first(o, Gc.And(Question.now(bs, Turn.two(t)), Asks.fit(Turn.stuck(t), Turn.two(t), a, bs))))

def Within.lanes(+t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Within.lanes.far(None{}, t, o, w0, a, bs)

def Within.far(+i: Maybe<&2, Far>, +t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.And(Within.lanes.far(i, t, o, w0, a, bs), Gc.And(Gc.Le(w0, Lanes.most()), Loaded(t, bs)))

def Within(+t: Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Within.far(None{}, t, o, w0, a, bs)

# AFTER THE FIRST o LANES of a dispatch of w, one after the other. w0: how many the last one had
def Mid.far(+i: Maybe<&2, Far>, +t: Turn, +o: Nat, +w0: Nat, +bs: Mm.Buffers) -> Type:
  Sigma<S.All, a => Means(t, a) & Within.far(i, t, o, w0, a, bs)>

def Mid(+t: Turn, +o: Nat, +w0: Nat, +bs: Mm.Buffers) -> Type:
  Mid.far(None{}, t, o, w0, bs)

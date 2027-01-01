# THE OTHERS: what stays of the state after a turn of one lane
# ============================================================
#
# UNFINISHED: statements, no proofs. Part A of "Saved holds again" (./lanes_saved.bend). A turn of the lane l takes the buffers u, with what the lane saves, to w, and the cells cs to cs2. All clauses of the state that are not about
# this lane hold again. The owner of a kind of turn then says two things: the clause of the lane's own task, and the clause of its own slot (Own.lane).
#
# One file for each group of clauses, with one law or more. A law is about ONE clause of ./lanes_now.bend, with the same lists of tasks and offers before and after. When the turn changes its own task, the owner
# goes on from w and cs2 with the new list.
#   ./lanes_rest_cells.bend     the cells: that they are in the buffers, and told there
#   ./lanes_rest_tasks.bend     the tasks of the other lanes
#   ./lanes_rest_records.bend   the records: values, quiet ones, open offers, flags
#   ./lanes_rest_boards.bend    boards, banks, who takes what, and the numbers in control
#   ./lanes_rest_root.bend      the first lane: the checkpoint, the spaces, the pieces
#   ./lanes_rest_lanes.bend     what is said a second time, and the lanes without a task
#   ./lanes_rest_all.bend       all of them in one state

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_fresh_code.bend as Fc
import ./lanes_saved.bend as Sa

def Tasks() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

def Spots() -> Data:
  List<&2, Gc.Spot>

# What else the turn writes
# -------------------------

# the half i of the record id is x now
type Rec is Data:
  Rec{id: Nat, i: U32, x: U32}

def Recs() -> Data:
  List<&2, Rec>

def Rec.zones(rs: Recs()) -> Zo.Zones():
  match rs:
    case Nil{}:
      Nil{}
    case Con{Rec{id, i, _}, rest}:
      Con{Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(id), i)), 1n}, Rec.zones(rest)}

# the places of the memory with these halves
def Rec.spots(rs: Recs()) -> Spots():
  match rs:
    case Nil{}:
      Nil{}
    case Con{Rec{+id, i, _}, rest}:
      Con{Gc.Spot{Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n}, Rec.spots(rest)}

# each is a half of a record that is a note, which had some word y before, and has x now
def Recs.now(rs: Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Rec{+id, +i, +x}, rest}:
      Gc.And(Gc.And(Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), Gc.Le(1n+U32.to_nat(i), Nat.double(S.Record.words()))), Gc.And(Gc.And(Hp.Ex(U32, y => S.Note.is(u, id, i, y)), S.Note.is(w, id, i, x)), Recs.now(rest, cs, u, w)))

# No clause reads the halves 9 and 10: that nobody needs a value
def Half.unread(+i: U32) -> Data:
  Gc.Alt({i == 9 : U32}, {i == 10 : U32})

# The half 2 or 3 said that there is no value, and says so now
def Half.none(+u: Mm.Buffers, +id: Nat, +i: U32, +x: U32) -> Data:
  Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), Gc.And({U32.is_eq(x, 2) == False{} : Bool}, Hp.Ex(U32, y => Gc.And(S.Note.is(u, id, i, y), {U32.is_eq(y, 2) == False{} : Bool}))))

# what a task that has a record of ids may see in rs: nothing, a half that nobody reads, or that there still is no value
def Recs.harmless(rs: Recs(), +ids: Nats(), +u: Mm.Buffers) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Rec{+id, +i, +x}, rest}:
      Gc.And(Gc.Alt({S.Nats.has(ids, id) == False{} : Bool}, Gc.Alt(Half.unread(i), Half.none(u, id, i, x))), Recs.harmless(rest, ids, u))

# each record with a new half that is not one of 9 and 10 is one of ids
def Recs.known(rs: Recs(), +ids: Nats()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Rec{+id, +i, _}, rest}:
      Gc.And(Gc.Alt(S.Yes(S.Nats.has(ids, id)), Half.unread(i)), Recs.known(rest, ids))

# words behind the machine of the lane, beside those of Sa.Control: a: where its slice starts in control
def Link.zones(ls: List<&2, U32>, +a: Nat, +two: Nat) -> Zo.Zones():
  match ls:
    case Nil{}:
      Nil{}
    case Con{i, rest}:
      Con{Sa.One.word(Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i))), Link.zones(rest, a, two)}

# The words behind the machine that the state names in a clause on epochs, banks, the mode, the pieces, the boards, or the first lane: 47 to 63, 80 to 95, 100, 101 and 106 to 127, but not 86 to 89 and 122, which only the clause of
# the lane itself reads
def Told.links() -> List<&2, U32>:
  [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 80, 81, 82, 83, 84, 85, 90, 91, 92, 93, 94, 95, 100, 101, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127]

def Told.has(xs: List<&2, U32>, +i: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(U32.is_eq(x, i), Told.has(rest, i))

# the lane l keeps what it still has to say (104, 105) and the epoch of it, or had nothing to say before
def Echo.over(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({Told.has(ls, G.At.echo()) == False{} : Bool}, Gc.And({Told.has(ls, U32.inc(G.At.echo())) == False{} : Bool}, {Told.has(ls, G.At.epoch()) == False{} : Bool})), N.Lane.link(u, N.Prog.two(g), l, G.At.echo(), 0))

# So is the word that it has to say behind the turn: it is that of before; or it had none, and has none, or a half of a record whose offer it worked for. owns: the offers that somebody works for
def Echo.right(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +owns: Nats(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({Told.has(ls, G.At.echo()) == False{} : Bool}, Gc.And({Told.has(ls, U32.inc(G.At.echo())) == False{} : Bool}, {Told.has(ls, G.At.epoch()) == False{} : Bool})),
    Gc.And(N.Lane.link(u, N.Prog.two(g), l, G.At.echo(), 0), Gc.Alt(N.Lane.link(w, N.Prog.two(g), l, G.At.echo(), 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), Gc.And(S.Yes(S.Nats.has(owns, id)), N.Lane.link(w, N.Prog.two(g), l, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n))))))))))

def right.over(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +owns: Nats(), +u: Mm.Buffers, +w: Mm.Buffers, h: Echo.right(g, l, ls, owns, u, w)) -> Echo.over(g, l, ls, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, _}}:
      Inr{a}

# the turn writes none of them
def Echo.still(+ls: List<&2, U32>) -> Data:
  Gc.And({Told.has(ls, G.At.echo()) == False{} : Bool}, Gc.And({Told.has(ls, U32.inc(G.At.echo())) == False{} : Bool}, {Told.has(ls, G.At.epoch()) == False{} : Bool}))

# the lane l with its memory, when it has one
def Lanes.only(ss: List<&2, S.Lane>, +l: Nat) -> List<&2, S.Lane>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{S.Lane{+k, s}, rest}:
      Bool.pick(List<&2, S.Lane>, Nat.is_eq(k, l), [S.Lane{k, s}], Lanes.only(rest, l))

# What it does to the cells
# -------------------------

# each place of ps is one of qs
def All.had(ps: Spots(), +qs: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Spots.has(qs, a, n), All.had(rest, qs))

# each of js has a word, and is in one of the places ps
def Shown.new(js: Spots(), +ps: Spots()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.And(Gc.Le(1n, n), S.In(ps, a, n)), Shown.new(rest, ps))

# the spans of the lane l alone
def Own.spans(+ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout) -> Spots():
  S.Spaces.spans(Lanes.only(ss, l), y)

# how many cells all words have that a number of 32 bits names
def Ahead() -> Nat:
  2147483648n

# The first lane writes two more places in its own call, which no other lane has: the word 0, where a program leaves its output, and all words from its old space on. The memory grows there before the call ends, and the state has the new end only
# after it. os is the lane alone
def Whole(os: List<&2, S.Lane>, l: Nat) -> Spots():
  match os l:
    case Nil{} _:
      Nil{}
    case Con{S.Lane{_, S.Space{_, _, _, +old, _, _}}, _} 0n:
      [Gc.Spot{0n, 1n}, Gc.Spot{old, Ahead()}]
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} 1n+_:
      Nil{}

# all places of its own where the lane l may write
def Own.all(+ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout) -> Spots():
  List.append(&2, Gc.Spot, Whole(Lanes.only(ss, l), l), Own.spans(ss, l, y))

def Places.rest(ps: Spots()) -> Spots():
  match ps:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# those of its spans that have cells: not the first one, the watched frames
def Own.room(+ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout) -> Spots():
  Places.rest(Own.spans(ss, l, y))

# where new cells and new notes of the lane l may be
def New.places(+ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +gone: Spots()) -> Spots():
  List.append(&2, Gc.Spot, Own.room(ss, l, y), gone)

# the notes notes2 are some new ones, and some of notes
def Notes.step(+notes: Spots(), +notes2: Spots(), +ps: Spots()) -> Data:
  Hp.Ex(Spots(), ns => Hp.Ex(Spots(), ks => Gc.And({notes2 == List.append(&2, Gc.Spot, ns, ks) : Spots()}, Gc.And(Shown.new(ns, ps), All.had(ks, notes)))))

# The lane l may show cells of its own (js), write new records beside them, take the notes gone for its own memory (its piece), and get another space. All that the other lanes have stays. What it takes was a note, and is none after it
def Cells.step(+y: Rt.Layout, +l: Nat, +rs: Recs(), +gone: Spots(), cs: S.Cells, cs2: S.Cells) -> Data:
  match cs cs2:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{+m2, +shown2, +notes2, +ss2}:
      Gc.And(Gc.And(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), S.Cells.fine(y, S.Cells{m2, shown2, notes2, ss2})),
        Gc.And(Gc.And(Hp.Ex(Spots(), js => Gc.And({shown2 == List.append(&2, Gc.Spot, js, shown) : Spots()}, Shown.new(js, New.places(ss, l, y, gone)))), {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}),
          Gc.And(Gc.And(Gc.And(Notes.step(notes, notes2, New.places(ss, l, y, gone)), All.had(notes, List.append(&2, Gc.Spot, notes2, gone))), Gc.And(All.had(gone, notes), Ap.Apart(gone, notes2))), Gc.And(Gc.And(N.Spaces.order(ss2, y), N.Spaces.few(ss2)),
            S.Wrote(m, m2, List.append(&2, Gc.Spot, Own.spans(ss, l, y), List.append(&2, Gc.Spot, gone, Rec.spots(rs))))))))

# The step
# --------

# where the lane may write: its own places in the state before, what it takes, the records, and more words of its slice
def Zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Recs(), +ls: List<&2, U32>, +gone: Spots()) -> Zo.Zones():
  +a = Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))
  List.append(&2, Zo.Zone, Sa.Control(a, N.Prog.two(g)), List.append(&2, Zo.Zone, Link.zones(ls, a, N.Prog.two(g)), List.append(&2, Zo.Zone, Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l),
    List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))))))))

def Piece.gone(l: Nat, +g: N.Prog, +gone: Spots(), +cs: S.Cells, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Empty
    case 1n++i:
      Hp.Ex(U32, p => Hp.Ex(U32, c => Gc.And(Gc.And(S.Link.is(u, N.Prog.two(g), G.At.base(), p), S.Link.is(u, N.Prog.two(g), G.At.class(), c)), Gc.And({gone == [N.Piece.spot(i, p, c)] : Spots()},
        Gc.And({S.Spaces.of(N.Cells.lanes(cs), 1n+i) == None{} : Maybe<&2, S.Space>}, {Nat.is_eq(Nat.mul(N.Piece.pages(c), N.Page.words()), Nat.add(N.Left.words(), N.Prog.two(g))) == False{} : Bool})))))

# control has numbers of 30 bits for the words of all lanes, as Fits of ./lanes_boots_act.bend
def Room(+two: Nat) -> Data:
  S.Yes(Nu.fits(Nm.n30(), Nat.mul(N.Lanes.most(), Sl.Slice.size(two))))

# What the lane takes out of the notes: nothing, or its own piece when it had no space before. p and c are the words of the first lane: where the pieces start, and their class. The place where the first lane parks has another size, so it is
# no piece
def Gone.right(l: Nat, +g: N.Prog, +gone: Spots(), +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.Alt({gone == Nil{} : Spots()}, Piece.gone(l, g, gone, cs, u))

# the turn writes none of the words xs
def Links.apart(ls: List<&2, U32>, +xs: List<&2, U32>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({Told.has(xs, i) == False{} : Bool}, Links.apart(rest, xs))

def Links.miss(+ls: List<&2, U32>) -> Data:
  Links.apart(ls, Told.links())

# Those of the banks and the boards alone. A turn that begins an epoch, or that stops the lanes, writes others of Told.links(), but none of these
def Bank.links() -> List<&2, U32>:
  [48, 50, 51, 52, 53, 82, 83, 90, 91, 92, 93, 94, 95, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118]

def Links.boards(+ls: List<&2, U32>) -> Data:
  Links.apart(ls, Bank.links())

# the words of a lane that others read also after its turn: its boards
def Shared.links() -> List<&2, U32>:
  [109, 110, 111, 112, 113, 114, 115, 116, 117, 118]

# they are in the slice, and none is one of these
def Links.fine(ls: List<&2, U32>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Gc.And(Gc.Le(1n+U32.to_nat(i), 128n), {Told.has(Shared.links(), i) == False{} : Bool}), Links.fine(rest))

# the space of the first lane ends in the memory. For another lane this follows, as its space is before the old one of the first
def Ends.right(l: Nat, +g: N.Prog, +cs2: S.Cells, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(Own.spans(N.Cells.lanes(cs2), 0n, N.Prog.layout(g)), 0n, U32.to_nat(U32.shrn(n, 1n)))))
    case 1n+_:
      Unit

# the shader reads no word of a buffer from the number 2^30 on
def Memory.fits(+w: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(U32.to_nat(n), 1073741824n)))

# THE PREMISE OF ALL LAWS. A law that reads the words of the first lane has Links.miss too, one on the boards or the banks Links.boards, so a turn that writes such a word can still use the other laws. rs, ls and gone are Nil for a turn that stays in its call
def Step(+g: N.Prog, +l: Nat, +rs: Recs(), +ls: List<&2, U32>, +gone: Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Room(N.Prog.two(g))), Gc.And(Sa.Keeps(Zones(g, l, cs, rs, ls, gone), u, w), Gc.And(Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Gc.And(Gc.And(Gone.right(l, g, gone, cs, u), Recs.now(rs, cs, u, w)), Gc.And(Links.fine(ls), Gc.And(Ends.right(l, g, cs2, w), Memory.fits(w)))))))

# Holes
# -----

# the lane that has the task. A program that is parked is of the first lane: when this has the turn, its owner says the clause again
def Hand.lanes(h: S.Hand) -> Nats():
  match h:
    case S.Hand.parks{}:
      [0n]
    case h:
      S.Hand.lane(h)

def Hand.not(ls: Nats(), +l: Nat) -> Bool:
  Bool.not(S.Nats.has(ls, l))

# the tasks that are not in the hand of the lane l
def Tasks.but(ts: Tasks(), +l: Nat) -> Tasks():
  match ts:
    case Nil{}:
      Nil{}
    case Con{S.Task{own, +h, p, es}, rest}:
      +r = Tasks.but(rest, l)
      Bool.pick(Tasks(), Hand.not(Hand.lanes(h), l), Con{S.Task{own, h, p, es}, r}, r)

# the clause of N.Lanes.now on the lane 1 + l
def Own.lane(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+l, N.Prog.two(g), v), Gc.And(N.Status.right(v), Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}}))), Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, cs, p, n, c))),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, said, cs, bs, v, p, n, c, l)))))

# N.Lanes.now without that on the lane l
def Lanes.but(k: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++i:
      Gc.And(Gc.Alt({1n+i == l : Nat}, Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i)), Lanes.but(i, l, t, g, e, o, ts, said, cs, bs, p, n, c))

# The first lane may be on its way back to the checkpoint (N.Lane.comes), and then it reads all of the memory. So another lane either writes no memory in its turn, or there are many lanes, and then nobody is on that way
def Back.fine(+l: Nat, +g: N.Prog, +rs: Recs(), +gone: Spots(), +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.Alt({l == 0n : Nat}, Gc.Alt(Gc.And({rs == Nil{} : Recs()}, Gc.And({gone == Nil{} : Spots()}, {Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)) == Nil{} : Spots()})), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many())))

# Who may write each word of the memory in a dispatch
# ====================================================
#
# The relation Of of ./lanes_stay_one.bend, from the state before the first lane. LAW places: Places.law of ./lanes_stay_deal.bend.
#
# The places are those of the cells of the state (Places of ./lanes_deal.bend). A note has owners by its kind (Notes below), and each word that is in no place has one too (Free): in the piece of a lane it is of this lane, and any
# other one is of the first lane, which grows its old space there and reads the words of the checkpoint. In a stop the first lane has all.
#
# THE RECORDS. Work: the lane that may write the value of an offer. This is not only the lane of the task that works for it. A lane that finishes its work and sees that the lane which waits for the value has left takes the task that was left
# (Adopt of ../../Machine/group.bend), in the same dispatch: then it writes the records of that task, and may finish this one too. So a task that is left, or that its lane leaves without the value, is in the keeping of the lane that works for
# the value that it waits for (Keeper). Before the task was left no lane but its own touches these words, and the other one sees that it is left only in the dispatch after.
# Two kinds of lanes come late: a lane that said its value a dispatch ago writes the other bank (Echoes), and a lane that was away says once more that it leaves (Gones).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/lane_spots.bend as Sp
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_deal.bend as Ld
import ./lanes_stay_deal.bend as De

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Spots() -> Data:
  List<&2, Gc.Spot>

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

# The tasks
# ---------

# the task that works for the offer id
def Task.of(ts: Tasks(), +id: Nat) -> Maybe<&2, S.Task>:
  match ts:
    case Nil{}:
      None{}
    case Con{S.Task{None{}, _, _, _}, rest}:
      Task.of(rest, id)
    case Con{S.Task{Some{S.Own{+x, +o, +fs}}, +h, +p, +es}, rest}:
      Bool.pick(Maybe<&2, S.Task>, Nat.is_eq(id, x), Some{S.Task{Some{S.Own{x, o, fs}}, h, p, es}}, Task.of(rest, id))

# the offer whose value the task waits for
def Task.waits(t: S.Task) -> Nat:
  match t:
    case S.Task{_, _, S.Point.waits{id, _, _, _}, _}:
      id
    case _:
      0n

def Task.wants(t: S.Task) -> Nats():
  match t:
    case S.Task{_, _, p, es}:
      List.append(&2, Nat, S.Point.ids(p), S.Entries.ids(es))

# As an owner: 0 is nobody, and 1 + l the lane l. got: whether the value has been said that the task waits for. other: the lane that works for it
def Hand.keeper(t: S.Task, got: Bool, +other: Nat) -> Nat:
  match t:
    case S.Task{_, S.Hand.runs{l}, _, _}:
      1n+l
    case S.Task{_, S.Hand.parks{}, _, _}:
      1n
    case S.Task{_, S.Hand.leaves{+l}, _, _}:
      Bool.pick(Nat, got, 1n+l, other)
    case S.Task{_, S.Hand.left{}, _, _}:
      other

def Keeper.of(m: Maybe<&2, S.Task>, +said: Nats(), +other: Nat) -> Nat:
  match m:
    case None{}:
      0n
    case Some{+t}:
      Hand.keeper(t, S.Nats.has(said, Task.waits(t)), other)

def Wait.of(m: Maybe<&2, S.Task>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{t}:
      Task.waits(t)

# the lane that may write the value of the offer id. n: how many tasks one lane may take, one after the other
def Work(n: Nat, +ts: Tasks(), +said: Nats(), +id: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Keeper.of(Task.of(ts, id), said, Work(p, ts, said, Wait.of(Task.of(ts, id))))

def Worker(+ts: Tasks(), +said: Nats(), +id: Nat) -> Nat:
  Work(List.length(&2, S.Task, ts), ts, said, id)

def Keeper(+t: S.Task, +ts: Tasks(), +said: Nats()) -> Nat:
  Hand.keeper(t, S.Nats.has(said, Task.waits(t)), Worker(ts, said, Task.waits(t)))

# the first task of us that wants the value of the offer id
def Waits.of(us: Tasks(), +id: Nat) -> Maybe<&2, S.Task>:
  match us:
    case Nil{}:
      None{}
    case Con{+t, rest}:
      Bool.pick(Maybe<&2, S.Task>, S.Nats.has(Task.wants(t), id), Some{t}, Waits.of(rest, id))

def Waiter.of(m: Maybe<&2, S.Task>, +ts: Tasks(), +said: Nats()) -> Nat:
  match m:
    case None{}:
      0n
    case Some{+t}:
      Keeper(t, ts, said)

def First(ls: Nats()) -> Nat:
  match ls:
    case Nil{}:
      0n
    case Con{l, _}:
      1n+l

# the lane that says that it leaves this offer
def Leaves.of(m: Maybe<&2, S.Task>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{S.Task{_, h, _, _}}:
      First(S.Hand.lane(h))

# the same for an offer that the task t wants: the one that it waits for, or one of its entries. Of an entry it is the lane that runs the task or may go on with it in this dispatch, as that one may come to this entry and leave too
def Leaver(b: Bool, +t: S.Task, +ts: Tasks(), +said: Nats()) -> Nat:
  match b:
    case True{}:
      Leaves.of(Some{t})
    case False{}:
      Keeper(t, ts, said)

def Leaver.of(m: Maybe<&2, S.Task>, +ts: Tasks(), +said: Nats(), +id: Nat) -> Nat:
  match m:
    case None{}:
      0n
    case Some{+t}:
      Leaver(Nat.is_eq(id, Task.waits(t)), t, ts, said)

# The lanes that come late
# ------------------------

# the lane l has still to write in the record id, or has the place id
type Late is Data:
  Late{id: Nat, l: Nat}

def Lates() -> Data:
  List<&2, Late>

def Find(xs: Lates(), +id: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Late{+x, +l}, rest}:
      Bool.pick(Nat, Nat.is_eq(id, x), 1n+l, Find(rest, id))

def Ids(xs: Lates()) -> Nats():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Late{x, _}, rest}:
      Con{x, Ids(rest)}

def Else(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n:
      b
    case 1n+l:
      1n+l

# the word i behind the machine of the lane l
def Link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32) -> U32:
  Maybe.default(&2, U32, Bt.Slot(bs, two, l, U32.to_nat(i)), 0)

# the place whose address in bytes is x, or up to 7 more
def Place(+x: U32) -> Nat:
  U32.to_nat(U32.shrn(x, 3n))

# a lane of the epoch e that has an echo: the address of the word i of the record, where i is 2 or 3
def Echo.is(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Bool:
  Bool.and(U32.is_eq(Link(bs, two, l, G.At.epoch()), e), U32.is_ne(Link(bs, two, l, G.At.echo()), 0))

def Echoes(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Lates():
  match n:
    case 0n:
      Nil{}
    case 1n++l:
      Bool.pick(Lates(), Echo.is(bs, two, e, l), Con{Late{Place(U32.sub(Link(bs, two, l, G.At.echo()), 8)), l}, Echoes(l, bs, two, e)}, Echoes(l, bs, two, e))

# a lane of the epoch e that leaves: its last entry is the offer that it waits for
def Gone.is(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Bool:
  Bool.and(U32.is_eq(Link(bs, two, l, G.At.epoch()), e), U32.is_eq(Link(bs, two, l, 17), 4))

def Gones(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Lates():
  match n:
    case 0n:
      Nil{}
    case 1n++l:
      Bool.pick(Lates(), Gone.is(bs, two, e, l), Con{Late{Place(Link(bs, two, l, U32.add(62, U32.shln(Link(bs, two, l, 20), 1n)))), l}, Gones(l, bs, two, e)}, Gones(l, bs, two, e))

# Which lane has a note
# ---------------------

# x: what counts of the state
type Notes is Data:
  Notes{ts: Tasks(), said: Nats(), echoes: Lates(), gones: Lates(), places: Lates()}

def Record(x: Notes, +b: Bool, +id: Nat) -> C.Parts():
  match x:
    case Notes{+ts, +said, +echoes, +gones, _}:
      +w = Worker(ts, said, id)
      +t = Waits.of(ts, id)
      Cu.Record(b, Else(w, Find(echoes, id)), w, Else(Leaver.of(t, ts, said, id), Find(gones, id)), Waiter.of(t, ts, said))

def Alone(x: Notes, +a: Nat) -> Nat:
  match x:
    case Notes{_, _, _, _, places}:
      Find(places, a)

# a note of 6 words is a record, as no other kind has this length
def Parts(+x: Notes, +b: Bool, s: Gc.Spot) -> C.Parts():
  match s:
    case Gc.Spot{+a, +n}:
      Bool.pick(C.Parts(), Nat.is_eq(n, S.Record.words()), Record(x, b, a), [C.Part{Nat.double(n), Alone(x, a)}])

def Noted(xs: Spots(), +x: Notes, +b: Bool) -> Dd.Places():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+s, rest}:
      Con{Dd.Place{s, Parts(x, b, s)}, Noted(rest, x, b)}

def Spot.start(s: Gc.Spot) -> Nat:
  match s:
    case Gc.Spot{a, _}:
      a

# the pieces of the lanes from 1 to n. p, c: the first page and the class
def Pieces(n: Nat, +p: U32, +c: U32) -> Lates():
  match n:
    case 0n:
      Nil{}
    case 1n++i:
      Con{Late{Spot.start(N.Piece.spot(i, p, c)), 1n+i}, Pieces(i, p, c)}

# The words in no place
# ---------------------

def Spot.has(s: Gc.Spot, +w: Nat) -> Bool:
  match s:
    case Gc.Spot{+a, +n}:
      Bool.and(Nat.is_le(a, w), Nat.is_lt(w, Nat.add(n, a)))

# the lane whose piece has the word w, or the first one
def Free.who(n: Nat, +p: U32, +c: U32, +w: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n++i:
      Bool.pick(Nat, Spot.has(N.Piece.spot(i, p, c), w), 2n+i, Free.who(i, p, c, w))

# those below n that are in none of the places ps, each one with its lane
def Free(n: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32) -> Dd.Places():
  match n:
    case 0n:
      Nil{}
    case 1n++w:
      Bool.pick(Dd.Places(), S.Spots.miss(ps, Gc.Spot{w, 1n}), Con{Dd.Place{Gc.Spot{w, 1n}, [C.Part{2n, Free.who(k, p, c, w)}]}, Free(w, ps, k, p, c)}, Free(w, ps, k, p, c))

# how many words of 64 bits the memory has
def Memory(+bs: Mm.Buffers) -> Nat:
  U32.to_nat(U32.shrn(Maybe.default(&2, U32, W.Size(bs, 1), 0), 1n))

# THE RELATION
# ------------

def Turn.r(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, r, _, _}:
      r

def Turn.e(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, _, e, _}:
      e

def Turn.y(t: N.Turn) -> Rt.Layout:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      N.Prog.layout(g)

# the note where the first lane has parked its place is its own
def Late.notes(+t: N.Turn, +a: S.All, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Notes:
  +two = M.Turn.two(t)
  Notes{N.All.tasks(a), S.Said.ids(N.All.said(a)), Echoes(N.Lanes.most(), bs, two, Turn.e(t)), Gones(N.Lanes.most(), bs, two, Turn.e(t)), Con{Late{Place(Link(bs, two, 0n, G.At.park())), 0n}, Pieces(U32.to_nat(k), p, c)}}

def Places.cells(+y: Rt.Layout, +b: Bool, +x: Notes, cs: S.Cells, +n: Nat, +p: U32, +k: U32, +c: U32) -> Dd.Places():
  match cs:
    case S.Cells{_, +shown, +notes, +ss}:
      Ld.And(Ld.Places(y, shown, Noted(notes, x, b), ss), Free(n, Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)))}, U32.to_nat(k), p, c))

def Places.on(+t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Dd.Places():
  Places.cells(Turn.y(t), De.Bank(t), Late.notes(t, a, bs, p, k, c), cs, Memory(bs), p, k, c)

# N.Mid.on before the first lane, for these cells and these pieces
def On(t: N.Turn, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(N.Body(N.Turn{g, q, s, r, e, w}, 0n, a, cs, bs, m, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), cs, bs),
        Gc.And(N.Heard.pages(0n, w0, w, bs, N.Prog.two(g), N.Other(r), e, cs, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))), Gc.And(N.Said.first(0n, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, 0n, w))))

def Rel() -> De.Rel():
  +t => +w0 => +a => +bs => +xs => Gc.Alt(Hp.Ex(S.Cells, cs => Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(On(t, w0, a, cs, bs, m, p, k, c), {xs == Places.on(t, a, cs, bs, p, k, c) : Dd.Places()})))))),
    Gc.And(N.Mid.stop(t, 0n, w0, a, bs), {xs == Free(Memory(bs), Nil{}, 0n, 0, 0) : Dd.Places()}))

# The places are apart, and have parts as long as they are
# ---------------------------------------------------------

def noted.spots(xs: Spots(), +x: Notes, +b: Bool) -> {Dd.Spots(Noted(xs, x, b)) == xs : Spots()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.cong(Spots(), Spots(), z => Con{s, z}, Dd.Spots(Noted(rest, x, b)), rest, noted.spots(rest, x, b))

def record.len(x: Notes, +b: Bool, +id: Nat) -> {C.Len(Record(x, b, id)) == 12n : Nat}:
  match x:
    case Notes{+ts, +said, +echoes, +gones, _}:
      +w = Worker(ts, said, id)
      +t = Waits.of(ts, id)
      Cu.record(b, Else(w, Find(echoes, id)), w, Else(Leaver.of(t, ts, said, id), Find(gones, id)), Waiter.of(t, ts, said))

def len.if(c: Bool, +x: Notes, +b: Bool, +a: Nat, +n: Nat, e: {Nat.is_eq(n, S.Record.words()) == c : Bool}) -> {C.Len(Bool.pick(C.Parts(), c, Record(x, b, a), [C.Part{Nat.double(n), Alone(x, a)}])) == Nat.double(n) : Nat}:
  match c:
    case True{}:
      %Equal.sym(Nat, n, 6n, K.eq.nat(n, 6n, e)) : {C.Len(Record(x, b, a)) == Nat.double(_) : Nat}
      record.len(x, b, a)
    case False{}:
      K.add.zero(Nat.double(n))

def noted.full(xs: Spots(), +x: Notes, +b: Bool) -> Dd.Full(Noted(xs, x, b)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (len.if(Nat.is_eq(n, S.Record.words()), x, b, a, n, {==}), noted.full(rest, x, b))

def free.full.if(q: Bool, +w: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, h: Dd.Full(Free(w, ps, k, p, c))) -> Dd.Full(Bool.pick(Dd.Places(), q, Con{Dd.Place{Gc.Spot{w, 1n}, [C.Part{2n, Free.who(k, p, c, w)}]}, Free(w, ps, k, p, c)}, Free(w, ps, k, p, c))):
  match q:
    case True{}:
      ({==}, h)
    case False{}:
      h

def free.full(n: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32) -> Dd.Full(Free(n, ps, k, p, c)):
  match n:
    case 0n:
      Unit{}
    case 1n++w:
      free.full.if(S.Spots.miss(ps, Gc.Spot{w, 1n}), w, ps, k, p, c, free.full(w, ps, k, p, c))

def free.behind.if(q: Bool, +w: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +v: Nat, +le: Gc.Le(1n+w, v), +h: Yes(Sp.Spots.miss(Dd.Spots(Free(w, ps, k, p, c)), Gc.Spot{v, 1n}))) ->
  Yes(Sp.Spots.miss(Dd.Spots(Bool.pick(Dd.Places(), q, Con{Dd.Place{Gc.Spot{w, 1n}, [C.Part{2n, Free.who(k, p, c, w)}]}, Free(w, ps, k, p, c)}, Free(w, ps, k, p, c))), Gc.Spot{v, 1n})):
  match q:
    case True{}:
      K.and.i(Sp.Spot.is_apart(Gc.Spot{v, 1n}, Gc.Spot{w, 1n}), Sp.Spots.miss(Dd.Spots(Free(w, ps, k, p, c)), Gc.Spot{v, 1n}), Bo.or.r(Nat.is_le(Nat.add(v, 1n), w), Nat.is_le(Nat.add(w, 1n), v), (%K.add.comm(1n, w) : Yes(Nat.is_le(_, v)); le)), h)
    case False{}:
      h

# each word that is taken is behind those that are left, and it is in none of the places
def free.behind(n: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +v: Nat, +h: Gc.Le(n, v)) -> Yes(Sp.Spots.miss(Dd.Spots(Free(n, ps, k, p, c)), Gc.Spot{v, 1n})):
  match n:
    case 0n:
      {==}
    case 1n++w:
      free.behind.if(S.Spots.miss(ps, Gc.Spot{w, 1n}), w, ps, k, p, c, v, h, free.behind(w, ps, k, p, c, v, K.lt.weak(w, v, K.le.lt(w, v, h))))

def free.miss.if(q: Bool, +w: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +e: {S.Spots.miss(ps, Gc.Spot{w, 1n}) == q : Bool}, h: Yes(Sp.Apart(ps, Dd.Spots(Free(w, ps, k, p, c))))) ->
  Yes(Sp.Apart(ps, Dd.Spots(Bool.pick(Dd.Places(), q, Con{Dd.Place{Gc.Spot{w, 1n}, [C.Part{2n, Free.who(k, p, c, w)}]}, Free(w, ps, k, p, c)}, Free(w, ps, k, p, c))))):
  match q:
    case True{}:
      Sp.add.one(ps, Gc.Spot{w, 1n}, Dd.Spots(Free(w, ps, k, p, c)), Ld.miss(ps, Gc.Spot{w, 1n}, e), h)
    case False{}:
      h

def free.miss(n: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32) -> Yes(Sp.Apart(ps, Dd.Spots(Free(n, ps, k, p, c)))):
  match n:
    case 0n:
      Sp.apart.nil(ps)
    case 1n++w:
      free.miss.if(S.Spots.miss(ps, Gc.Spot{w, 1n}), w, ps, k, p, c, {==}, free.miss(w, ps, k, p, c))

def free.apart.if(q: Bool, +w: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +h: Yes(Sp.Spots.are_apart(Dd.Spots(Free(w, ps, k, p, c))))) ->
  Yes(Sp.Spots.are_apart(Dd.Spots(Bool.pick(Dd.Places(), q, Con{Dd.Place{Gc.Spot{w, 1n}, [C.Part{2n, Free.who(k, p, c, w)}]}, Free(w, ps, k, p, c)}, Free(w, ps, k, p, c))))):
  match q:
    case True{}:
      K.and.i(Sp.Spots.miss(Dd.Spots(Free(w, ps, k, p, c)), Gc.Spot{w, 1n}), Sp.Spots.are_apart(Dd.Spots(Free(w, ps, k, p, c))), free.behind(w, ps, k, p, c, w, K.le.refl(w)), h)
    case False{}:
      h

def free.apart(n: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32) -> Yes(Sp.Spots.are_apart(Dd.Spots(Free(n, ps, k, p, c)))):
  match n:
    case 0n:
      {==}
    case 1n++w:
      free.apart.if(S.Spots.miss(ps, Gc.Spot{w, 1n}), w, ps, k, p, c, free.apart(w, ps, k, p, c))

def miss.both(xs: Spots(), +ys: Spots(), +a: Gc.Spot, +h: Yes(Sp.Spots.miss(xs, a)), +g: Yes(Sp.Spots.miss(ys, a))) -> Yes(Sp.Spots.miss(List.append(&2, Gc.Spot, xs, ys), a)):
  match xs:
    case Nil{}:
      g
    case Con{+x, +rest}:
      K.and.i(Sp.Spot.is_apart(a, x), Sp.Spots.miss(List.append(&2, Gc.Spot, rest, ys), a), K.and.l(Sp.Spot.is_apart(a, x), Sp.Spots.miss(rest, a), h), miss.both(rest, ys, a, K.and.r(Sp.Spot.is_apart(a, x), Sp.Spots.miss(rest, a), h), g))

def join(xs: Spots(), +ys: Spots(), +h: Yes(Sp.Spots.are_apart(xs)), +a: Yes(Sp.Apart(xs, ys)), +g: Yes(Sp.Spots.are_apart(ys))) -> Yes(Sp.Spots.are_apart(List.append(&2, Gc.Spot, xs, ys))):
  match xs:
    case Nil{}:
      g
    case Con{+x, +rest}:
      +more = List.append(&2, Gc.Spot, rest, ys)
      K.and.i(Sp.Spots.miss(more, x), Sp.Spots.are_apart(more), miss.both(rest, ys, x, K.and.l(Sp.Spots.miss(rest, x), Sp.Spots.are_apart(rest), h), K.and.l(Sp.Spots.miss(ys, x), Sp.Apart(rest, ys), a)),
        join(rest, ys, K.and.r(Sp.Spots.miss(rest, x), Sp.Spots.are_apart(rest), h), K.and.r(Sp.Spots.miss(ys, x), Sp.Apart(rest, ys), a), g))

# THE PLACES OF THE CELLS
# -----------------------

def Taken(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>) -> Spots():
  Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)))}

def taken(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +x: Notes, +b: Bool) -> {Dd.Spots(Ld.Places(y, shown, Noted(notes, x, b), ss)) == Taken(y, shown, notes, ss) : Spots()}:
  Equal.trans(Spots(), Dd.Spots(Ld.Places(y, shown, Noted(notes, x, b), ss)), Taken(y, shown, Dd.Spots(Noted(notes, x, b)), ss), Taken(y, shown, notes, ss), Ld.places(y, shown, Noted(notes, x, b), ss),
    Equal.cong(Spots(), Spots(), z => Taken(y, shown, z, ss), Dd.Spots(Noted(notes, x, b)), notes, noted.spots(notes, x, b)))

def cells.apart(+y: Rt.Layout, +b: Bool, +x: Notes, cs: S.Cells, +n: Nat, +p: U32, +k: U32, +c: U32, h: S.Cells.fine(y, cs)) -> Yes(Sp.Spots.are_apart(Dd.Spots(Places.cells(y, b, x, cs, n, p, k, c)))):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{_, Tuple{_, +a}}:
      +ps = Taken(y, shown, notes, ss)
      +one = Ld.Places(y, shown, Noted(notes, x, b), ss)
      +two = Free(n, ps, U32.to_nat(k), p, c)
      %Equal.sym(Spots(), Dd.Spots(Ld.And(one, two)), List.append(&2, Gc.Spot, Dd.Spots(one), Dd.Spots(two)), Ld.both(one, two)) : Yes(Sp.Spots.are_apart(_))
      %Equal.sym(Spots(), Dd.Spots(one), ps, taken(y, shown, notes, ss, x, b)) : Yes(Sp.Spots.are_apart(List.append(&2, Gc.Spot, _, Dd.Spots(two))))
      join(ps, Dd.Spots(two), Ld.same(ps, a), free.miss(n, ps, U32.to_nat(k), p, c), free.apart(n, ps, U32.to_nat(k), p, c))

def cells.full(+y: Rt.Layout, +b: Bool, +x: Notes, cs: S.Cells, +n: Nat, +p: U32, +k: U32, +c: U32) -> Dd.Full(Places.cells(y, b, x, cs, n, p, k, c)):
  match cs:
    case S.Cells{_, +shown, +notes, +ss}:
      Ld.full.both(Ld.Places(y, shown, Noted(notes, x, b), ss), Free(n, Taken(y, shown, notes, ss), U32.to_nat(k), p, c), Ld.full(y, shown, Noted(notes, x, b), ss, noted.full(notes, x, b)), free.full(n, Taken(y, shown, notes, ss), U32.to_nat(k), p, c))

# LAW
# ---

def code.has(q: Bool, +d: Mm.Buffer, +x: U32, +e: {Me.Has(d, 4) == q : Bool}, h: {Bool.pick(Maybe<&2, U32>, q, Some{U32{Mm.Buffer.word(d, 4)}}, None{}) == Some{x} : Maybe<&2, U32>}) -> Gc.Le(5n, U32.to_nat(Mm.Buffer.size(d))):
  match q:
    case False{}:
      K.none.some(U32, Gc.Le(5n, U32.to_nat(Mm.Buffer.size(d))), x, h)
    case True{}:
      K.lt.le(4n, U32.to_nat(Mm.Buffer.size(d)), (%Na.lt.to(4, Mm.Buffer.size(d)) : Yes(_); K.and.r(U32.is_lt(4, 1073741824), U32.is_lt(4, Mm.Buffer.size(d)), e)))

def code.of(m: Maybe<&2, Mm.Buffer>, +x: U32, h: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 4)) == Some{x} : Maybe<&2, U32>}) -> Gc.Le(5n, U32.to_nat(Maybe.default(&2, U32, W.Size.of(m), 0))):
  match m h:
    case None{} h:
      K.none.some(U32, Gc.Le(5n, 0n), x, h)
    case Some{+d} h:
      code.has(Me.Has(d, 4), d, x, {==}, h)

def Got(+t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Dd.Places(), xs => Gc.And(Gc.And(Dd.Full(xs), Yes(Sp.Spots.are_apart(Dd.Spots(xs)))), Rel()(t)(w0)(a)(bs)(xs)))

def got.stop(+t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Mid.stop(t, 0n, w0, a, bs)) -> Got(t, w0, a, bs):
  (Free(Memory(bs), Nil{}, 0n, 0, 0), ((free.full(Memory(bs), Nil{}, 0n, 0, 0), free.apart(Memory(bs), Nil{}, 0n, 0, 0)), Inr{(h, {==})}))

def fine.of(t: N.Turn, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: On(t, w0, a, cs, bs, m, p, k, c)) -> S.Cells.fine(Turn.y(t), cs):
  match t h:
    case N.Turn{+g, _, _, _, _, _} Tuple{Tuple{Tuple{Tuple{Tuple{f, _}, _}, _}, _}, _}:
      f

def got.at(+t: N.Turn, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +h: On(t, w0, a, cs, bs, m, p, k, c)) -> Got(t, w0, a, bs):
  +y = Turn.y(t)
  +x = Late.notes(t, a, bs, p, k, c)
  (Places.on(t, a, cs, bs, p, k, c), ((cells.full(y, De.Bank(t), x, cs, Memory(bs), p, k, c), cells.apart(y, De.Bank(t), x, cs, Memory(bs), p, k, c, fine.of(t, w0, a, cs, bs, m, p, k, c, h))), Inl{(cs, (m, (p, (k, (c, (h, {==}))))))}))

def got.on(t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Mid.on(t, 0n, w0, a, bs)) -> Got(t, w0, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, +x}}}}}:
      got.at(N.Turn{g, q, s, r, e, w}, w0, a, cs, bs, m, p, k, c, x)

def got.off(t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Mid.off(t, 0n, w0, a, bs)) -> Got(t, w0, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{no, _}}}}}:
      K.ff(Got(N.Turn{g, q, s, r, e, w}, w0, a, bs), no)

def got(+t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Within(t, 0n, w0, a, bs)) -> Got(t, w0, a, bs):
  match h:
    case Tuple{Tuple{Inl{x}, _}, _}:
      got.on(t, w0, a, bs, x)
    case Tuple{Tuple{Inr{Inl{x}}, _}, _}:
      got.off(t, w0, a, bs, x)
    case Tuple{Tuple{Inr{Inr{x}}, _}, _}:
      got.stop(t, w0, a, bs, x)

def code(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> Gc.Le(5n, De.Code(bs)):
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{r, _}}}}}:
      code.of(Mm.Buffers.at(bs, 3), Gr.U(two), r)

def places.of(+t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +us: Mm.Buffers, +five: Gc.Le(5n, De.Code(bs)), h: Got(t, w0, a, us)) ->
  Sigma<&2, &2, Dd.Places(), xs => Gc.And(Gc.And(Gc.Le(5n, De.Code(bs)), Gc.And(Dd.Full(xs), Yes(Sp.Spots.are_apart(Dd.Spots(xs))))), Rel()(t)(w0)(a)(us)(xs))>:
  (+xs, (f, r)) = h
  (xs, ((five, f), r))

# LAW
def places() -> De.Places.law(Rel()):
  +t => +d => +w0 => +a => +bs => +f => +y => +h => places.of(t, w0, a, bs, N.Started(M.Turn.two(t), bs), code(d, M.Turn.two(t), M.Turn.w(t), bs, f), got(t, w0, a, N.Started(M.Turn.two(t), bs), h))

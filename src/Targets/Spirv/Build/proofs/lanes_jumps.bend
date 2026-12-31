# The jumps of a lane that have to do with forks: the statements
# ==============================================================
#
# UNFINISHED: definitions and statements only (W4 of handover/stop/lemmas.txt). A statement is a Type here, X.law; a proof has this type.
#
# The state is ./lanes_state.bend, which speaks of the time between two dispatches. This file speaks of one turn: the variables of the lane hold what
# its slice holds there (Tracks). The code runs as lane 0 on the view of the slice. A task may always forget an offer that it only made: nobody asks for its value then. So
# most jumps keep the task, or leave out its last entry.
#
# NOT HERE: Finish, Leave, Late, Adopt and Park. Where a jump goes on with one of them, its statement says in which state that code starts.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../shared/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../tuning.bend as Tune
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uw
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as Nw

# Running a piece of the turn
# ---------------------------

# the code c takes the variables vs and the buffers v to ws and u
def Runs(c: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  {Me.Code.run(c, 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}

# i is one of js
def Word.in(js: List<&2, U32>, +i: U32) -> Data:
  match js:
    case Nil{}:
      Empty
    case Con{+j, rest}:
      Gc.Alt({i == j : U32}, Word.in(rest, i))

def Stores.in(cs: St.Stores(), +js: List<&2, U32>, +ks: List<&2, U32>) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{+b, +i, _}, rest}:
      Gc.And(Gc.Alt(Gc.And({b == 0 : U32}, Word.in(js, i)), Gc.And({b == 1 : U32}, Word.in(ks, i))), Stores.in(rest, js, ks))

# the buffers u are v after some writes, each to one of the words js of control or ks of the cells
def Writes(+v: Mm.Buffers, +u: Mm.Buffers, +js: List<&2, U32>, +ks: List<&2, U32>) -> Data:
  Hp.Ex(St.Stores(), cs => Gc.And({u == St.After(cs, v) : Mm.Buffers}, Gc.And(St.There(cs, v), Stores.in(cs, js, ks))))

# the variables ws are vs after some of js were set
def Sets(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>) -> Data:
  Hp.Ex(Le.Sets(), us => Gc.And({ws == Le.Puts(us, vs) : List<&2, U32>}, Gc.And(Le.Yes(Le.Sets.ok(us)), Le.Yes(Le.Sets.of(us, js)))))

# The entries in the variables
# ----------------------------

# how many entries are offers or the own work, and how many there are
def Offered(own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>) -> Nat:
  Nat.add(S.Own.count(own), List.length(&2, S.Entry, es))

def Count(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> Nat:
  Nat.add(Offered(own, es), List.length(&2, S.Noted, xs))

# the word of the buffer of the cells where the frame of the entry i is
def Root(+s: S.Space, +i: Nat) -> U32:
  Ls.At(S.Space.watch(s, i))

# the last entry: its frame is in the variable Watch, and its phase in Phase, when it is an offer or the own work
def Last(n: Nat, +k: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space) -> Data:
  match n:
    case 0n:
      Gc.And(S.Vars.has(vs, G.Watch(), 4294967295), S.Vars.has(vs, G.Phase(), 0))
    case 1n++p:
      Hp.Ex(U32, w => Gc.And({Me.Read(v, 1, Root(s, p)) == Some{w} : Maybe<&2, U32>}, Gc.And(S.Vars.has(vs, G.Watch(), w),
        Gc.Alt(Gc.And({Nat.is_eq(1n+p, k) == True{} : Bool}, Hp.Ex(U32, f => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(p))), f), S.Vars.has(vs, G.Phase(), f)))),
          Gc.And({Nat.is_eq(1n+p, k) == False{} : Bool}, S.Vars.has(vs, G.Phase(), 0))))))

def Bit(b: Bool) -> U32:
  S.Bit(b)

# as Nw.Entries.count of the state. k: how many entries are before the first offer that may still be on a board, with the own work. No open one is among them, and those after it are open or closed
def Split(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +k: Nat) -> Data:
  Hp.Ex(List<&2, S.Entry>, ds => Hp.Ex(List<&2, S.Entry>, os => Gc.And({es == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}, Gc.And({S.Entries.open(ds) == Nil{} : List<&2, Nat>}, Gc.And(Nw.Entries.wait(os), {k == Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)) : Nat})))))

# x says that there are o offers of c entries. With 8 of them, as many as a lane has words for, it may count noted frames too
def Ripe.is(+o: Nat, +c: Nat, +x: Nat) -> Data:
  Gc.Alt({x == o : Nat}, Gc.And({o == 8n : Nat}, Gc.And(Gc.Le(8n, x), Gc.Le(x, c))))

def Counted(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +c: Nat, +k: Nat, +vs: List<&2, U32>) -> Data:
  Gc.And(Split(own, es, k), Gc.And(S.Vars.has(vs, G.Fc(), Gr.U(k)), Hp.Ex(Nat, x => Gc.And(S.Vars.has(vs, G.Ripe(), Gr.U(x)), Ripe.is(Offered(own, es), c, x)))))

# THE LANE TRACKS its task: own, the offers es and the forks xs that it noted. enters: it is in the frame of its last entry, on the way to the call beside.
# The words are those of Nw.Task.words, but how many there are and Join are in variables during a dispatch
def Tracks(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +hole: Bool, +enters: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +c: S.Cells, +s: S.Space) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      Hp.Ex(Nat, k => Gc.And(Gc.And(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(S.Vars.has(vs, G.On(), 1), Gc.And(S.Vars.has(vs, G.Ent(), Gr.U(Count(own, es, xs))), Gc.And(Counted(own, es, Count(own, es, xs), k, vs), S.Vars.has(vs, G.Join(), Bit(enters)))))),
        Gc.And(Last(Count(own, es, xs), k, vs, v, two, s), Gc.And(S.Own.at(own, v, two), Gc.And(S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
          Gc.And(S.Watched.at(S.Watched.own(own, hole, S.Watched.entries(es, S.Watched.noted(xs))), m, S.Space.lay(s), shown, S.Space.watch(s, 0n)), Gc.And(S.Space.at(n, v, s), Lw.Words(m, n, ms, v, 1, 0n))))))))

# the word l, h is a pointer to the frame f on the frames fs
def Frame.word(+n: Lr.Nums, +c: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      Hp.Ex(Nt.Wd, w => Gc.And(Lr.Is(n, w, l, h), S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(Con{f, fs}), w)))

# The entries can still grow: G.Entries.most
def Room(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> Data:
  Gc.And(Gc.Le(Count(own, es, xs), 24n), Gc.Le(Offered(own, es), 8n))

def Cells.lanes(c: S.Cells) -> List<&2, S.Lane>:
  match c:
    case S.Cells{_, _, _, ss}:
      ss

# the buffer of the cells has q pages, as Ls.Counts says it, and the word a of 64 bits is in them
def Reaches(+v: Mm.Buffers, +a: Nat) -> Data:
  Hp.Ex(Nat, q => Gc.And({N.fits(Nu.n16(), q) == True{} : Bool}, Gc.And({W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, Gc.Le(1n+a, Q.times2(13n, q)))))

# the lane l has the memory s. So its watched frames are words that the buffer of the cells has, and that no cell and no other lane has: a jump writes there
def Stands(+l: Nat, +c: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Gc.And(S.Cells.fine(Tune.layout(), c), Gc.And({S.Spaces.of(Cells.lanes(c), l) == Some{s} : Maybe<&2, S.Space>}, Reaches(v, S.Space.watch(s, 958n))))

# Note and Pushed
# ---------------

# the variables that Top sets
def Top.vars() -> List<&2, U32>:
  [G.Aged(), G.Fc(), G.Ripe(), G.Spec(), G.Ready(), G.Watch(), G.Phase()]

# the words that Top writes: how many frames are watched, and how many words a collection may keep
def Top.words(+s: S.Space) -> List<&2, U32>:
  [U32.sub(Root(s, 0n), 2), Root(s, 958n)]

# the watched frames, with these two words: only this lane has them
def Watch.spot(+s: S.Space) -> Gc.Spot:
  Gc.Spot{Nat.sub(S.Space.watch(s, 0n), 1n), S.Watch.words()}

# what Note, and Top after it, may change: variables, and words of the watched frames
def Note.vars() -> List<&2, U32>:
  Con{G.Ent(), Con{G.U0(), List.append(&2, U32, Top.vars(), [G.Again()])}}

def Note.words(+s: S.Space, +i: Nat) -> List<&2, U32>:
  Con{Root(s, i), Con{U32.inc(Root(s, i)), Top.words(s)}}

# the list with one more fork, or the same one
def Noted.next(+xs: List<&2, S.Noted>, +f: Fl.Frame, +fs: S.Frames(), +ys: List<&2, S.Noted>) -> Data:
  Gc.Alt({ys == xs : List<&2, S.Noted>}, {ys == List.append(&2, S.Noted, xs, [S.Noted{f, fs}]) : List<&2, S.Noted>})

# after the code c the lane tracks the same task, with ys in place of xs
def Notes(c: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +js: List<&2, U32>) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m =>
    Runs(c, vs, v, ws, u) & Noted.next(xs, f, fs, ys) & Room(own, es, ys) & Tracks(own, es, ys, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, Count(own, es, ys)) &
      S.Wrote(S.Cells.mem(cs), m, [Watch.spot(s)]) & Sets(vs, ws, js) & Writes(v, u, Nil{}, Note.words(s, Count(own, es, xs)))>>>>

# A FORK IS NOTED before a jump goes on under it, or it is left out: the task does not change
def Note.law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+f: Fl.Frame -> @+fs: S.Frames() -> @+l: U32 -> @+h: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Room(own, es, xs) -> Stands(lane, cs, s, v) -> Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, Count(own, es, xs)) ->
  S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Again(), 0) -> Frame.word(n, cs, s, f, fs, l, h) ->
  Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, Note.vars())

# A NEW FRAME that is a fork is noted at once. The result of Op.new is in RL and RH
def Pushed.law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+f: Fl.Frame -> @+fs: S.Frames() -> @+l: U32 -> @+h: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Room(own, es, xs) -> Stands(lane, cs, s, v) -> Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, Count(own, es, xs)) ->
  S.Vars.has(vs, Ma.RL(), l) -> S.Vars.has(vs, Ma.RH(), h) -> S.Vars.has(vs, G.Again(), 0) -> Frame.word(n, cs, s, f, fs, l, h) ->
  Notes(G.Seq(G.Pushed(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, Con{G.KL(), Con{G.KH(), Note.vars()}})

# IN THE FRAME OF ITS LAST ENTRY, on the way to the call beside, a lane notes no new frame
def Pushed.still.law() -> Type:
  @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+hole: Bool -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Tracks(own, es, xs, hole, True{}, vs, v, n, ms, two, cs, s) -> @+l: U32 -> @+h: U32 -> @+g: U32 -> @+sp: U32 -> S.Vars.has(vs, Ma.RL(), l) -> S.Vars.has(vs, Ma.RH(), h) -> S.Vars.has(vs, Ma.Sp(), sp) ->
  {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>} -> Runs(G.Pushed(), vs, v, vs, v)

# Say
# ---

def Read.some(+v: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Hp.Ex(U32, x => {Me.Read(v, b, i) == Some{x} : Maybe<&2, U32>})

# the word i of the links of the slice, as a place in control
def Link.word(+two: Nat, +i: U32) -> U32:
  U32.add(Gr.U(Sl.Slice.links(two)), i)

# the bank b is the one that this dispatch reads; the next one reads the other
def Other(+b: U32) -> U32:
  U32.xor(b, 1)

# THE LANE SAYS x OF ITS OWN WORK, with the record id: in the bank of the next dispatch; the other one gets it in the next dispatch, by the two words of the echo
def Say.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+two: Nat -> @+id: Nat -> @+b: U32 -> @+x: U32 -> S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> S.Vars.has(vs, G.Bank(), b) -> {U32.is_lt(b, 2) == True{} : Bool} ->
  S.Link.is(v, two, G.At.own(), S.Bytes(id)) -> {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool} -> Read.some(v, 1, U32.add(Ls.At(id), U32.add(2, Other(b)))) ->
  Read.some(v, 0, Link.word(two, G.At.echo())) -> Read.some(v, 0, Link.word(two, U32.inc(G.At.echo()))) -> Read.some(v, 0, Link.word(two, 17)) ->
  Sigma<Mm.Buffers, u => Runs(G.Say(Ma.K(x), Ma.End()), vs, v, vs, u) & S.Note.is(u, id, U32.add(2, Other(b)), x) & S.Link.is(u, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, b), 2n))) &
    S.Link.is(u, two, U32.inc(G.At.echo()), x) & S.Link.is(u, two, 17, 0) & Writes(v, u, [Link.word(two, G.At.echo()), Link.word(two, U32.inc(G.At.echo())), Link.word(two, 17)], [U32.add(Ls.At(id), U32.add(2, Other(b)))])>

# Back
# ----

# es and xs without the last entry of both
def Popped(+es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>) -> Data:
  Gc.Alt(Gc.And({as == es : List<&2, S.Entry>}, Hp.Ex(S.Noted, z => {xs == List.append(&2, S.Noted, ys, [z]) : List<&2, S.Noted>})),
    Gc.And(Gc.And({xs == Nil{} : List<&2, S.Noted>}, {ys == Nil{} : List<&2, S.Noted>}), Hp.Ex(S.Entry, e => {es == List.append(&2, S.Entry, as, [e]) : List<&2, S.Entry>})))

# the word of the record of an entry that says that nobody needs its value any more
def Dropped(es: List<&2, S.Entry>, +b: U32) -> List<&2, U32>:
  match es:
    case Nil{}:
      Nil{}
    case Con{S.Entry.closed{_, _}, rest}:
      Dropped(rest, b)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Con{U32.add(Ls.At(id), U32.add(9, Other(b))), Dropped(rest, b)}

# the record of each offer is a note, and the buffer reaches it
def Kept.one(e: S.Entry, +notes: List<&2, Gc.Spot>, +v: Mm.Buffers) -> Data:
  match e:
    case S.Entry.closed{_, _}:
      Unit
    case S.Entry{+id, _, _, _}:
      Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Reaches(v, 5n+id))

def Kept(es: List<&2, S.Entry>, +notes: List<&2, Gc.Spot>, +v: Mm.Buffers) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      Gc.And(Kept.one(e, notes, v), Kept(rest, notes, v))

def Kept.in(es: List<&2, S.Entry>, c: S.Cells, +v: Mm.Buffers) -> Data:
  match c:
    case S.Cells{_, _, +notes, _}:
      Kept(es, notes, v)

# the words of the records where a lane says that it needs a value no more
def Told.spots(es: List<&2, S.Entry>) -> List<&2, Gc.Spot>:
  match es:
    case Nil{}:
      Nil{}
    case Con{S.Entry.closed{_, _}, rest}:
      Told.spots(rest)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Con{Gc.Spot{4n+id, 2n}, Told.spots(rest)}

# the lane forgets its last entry. What it writes: that it needs the value of this entry no more, and the words of Top
def Pops(c: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m =>
    Runs(c, vs, v, ws, u) & Popped(es, xs, as, ys) & Tracks(own, as, ys, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, Count(own, as, ys)) &
      S.Wrote(S.Cells.mem(cs), m, Con{Watch.spot(s), Told.spots(es)}) & Sets(vs, ws, Con{G.Ent(), Top.vars()}) & Writes(v, u, Nil{}, List.append(&2, U32, Dropped(es, b), Top.words(s)))>>>>>

# the phase of the last entry, and whether the frame l is the one that it watches
def Last.is(+vs: List<&2, U32>, +x: U32, +w: U32) -> Data:
  Gc.And(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), w))

# A VALUE GOES BACK TO ANOTHER FRAME than the one of the last entry: nothing has to do with forks
def Back.past.law() -> Type:
  @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+f: Fl.Frame -> @+fs: S.Frames() -> @+l: U32 -> @+h: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> @+x: U32 -> @+w: U32 -> Last.is(vs, x, w) -> {U32.is_eq(l, w) == False{} : Bool} -> Runs(G.Back(), vs, v, vs, v)

# IT GOES TO THE FRAME OF AN OFFER THAT ANOTHER LANE HAS: the next jump under a frame is the call beside. The task goes on by Flow, with the value in the frame
def Back.enters.law() -> Type:
  @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+f: Fl.Frame -> @+fs: S.Frames() -> @+l: U32 -> @+h: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> Last.is(vs, 1, l) ->
  Sigma<List<&2, U32>, ws => Runs(G.Back(), vs, v, ws, v) & Tracks(own, es, xs, False{}, True{}, ws, v, n, ms, two, cs, s) & Sets(vs, ws, [G.Join()])>

# IT GOES TO THE FRAME OF ANOTHER ENTRY: the frame has its value, so it is no fork any more. A call that the lane ran itself has ended.
# l is the word of a frame: with no entry Watch is the word that says that there is none
def Back.pops.law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+f: Fl.Frame -> @+fs: S.Frames() -> @+l: U32 -> @+h: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Room(own, es, xs) -> Stands(lane, cs, s, v) -> Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s) ->
  Nw.Room.now(S.Cells.mem(cs), s, Count(own, es, xs)) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> Frame.word(n, cs, s, f, fs, l, h) -> S.Vars.has(vs, G.Again(), 0) -> @+b: U32 -> S.Vars.has(vs, G.Bank(), b) -> Gc.Alt({b == 0 : U32}, {b == 1 : U32}) -> Kept.in(es, cs, v) ->
  @+x: U32 -> Last.is(vs, x, l) -> {U32.is_eq(x, 1) == False{} : Bool} -> {U32.is_eq(x, 3) == False{} : Bool} -> Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, b)

# THE OWN WORK HAS ITS VALUE: Finish starts in the same state
def Back.finish.law() -> Type:
  @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+f: Fl.Frame -> @+fs: S.Frames() -> @+l: U32 -> @+h: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> Last.is(vs, 3, l) ->
  {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Me.Code.run(G.Finish(), 0, 0, 0, vs, v) : Maybe<&2, Me.St>}

# A LANE IN THE FRAME OF AN OFFER ends a call before it comes to the call beside. By Offer.fine this does not happen; the code forgets the entry
def Back.first() -> Sh.Code:
  Ma.Let(G.Join(), G.K(0), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), G.Seq(G.Pop(), G.Top.late()), Ma.End()})

# Under and Before
# ----------------

# A JUMP UNDER A FRAME is the call beside, when the lane is in the frame of its last entry, and else a call whose frame may be a fork
def Under.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+enters: Bool -> S.Vars.has(vs, G.Join(), Bit(enters)) ->
  {Me.Code.run(G.Under(), 0, 0, 0, vs, v) == Bool.pick(Maybe<&2, Me.St>, enters, Me.Code.run(G.Beside(), 0, 0, 0, vs, v), Me.Code.run(G.Note(), 0, 0, 0, vs, v)) : Maybe<&2, Me.St>}

# what Before does, once it knows the frame l, h of the jump
type Way is Data:
  # a value goes back to the frame
  Way.back{}
  # a call goes on under it
  Way.under{}
  # the jump does not go on with a frame
  Way.none{}

def Way.code(w: Way) -> Sh.Code:
  match w:
    case Way.back{}:
      G.Back()
    case Way.under{}:
      G.Under()
    case Way.none{}:
      Ma.End()

def Goto() -> U32:
  Ma.Op.number(Ma.Op.goto_one{})

def Jump.is_goto(+c: U32) -> Bool:
  U32.is_eq(c, Goto())

# the word of the frame under which the instruction c goes on: the first operand of a jump with one value, else the second one
def Jump.word(+c: U32, +x: U32, +y: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.and(c, 127), Ma.Op.number(Ma.Op.jump_one{})), x, y)

# whether the high half h is of a pointer to a frame
def Jump.is_frame(+h: U32) -> Bool:
  U32.is_eq(U32.shrn(h, 7n), Wo.Kind.frame())

# a goto to the function of the frame itself is a return: xl is where it goes to, and g the first word of the frame
def Jump.way(+c: U32, +xl: U32, +h: U32, +g: U32) -> Way:
  Bool.pick(Way, Jump.is_frame(h), Bool.pick(Way, Bool.and(Jump.is_goto(c), U32.is_eq(g, xl)), Way.back{}, Way.under{}), Way.none{})

# whether the first lane looks now which forks are there (Learn): it was asked to (2 of its late value q), and has the turns k left
def Jump.learns(+q: U32, +k: U32) -> Bool:
  Bool.and(U32.is_ne(U32.shrn(q, 1n), 0), U32.is_ne(k, 0))

# BEFORE A JUMP THE LANE KNOWS ITS FRAME l, h, and does what the way says. Not for a goto of the first word of a collection (1920) or to the bottom frame, the end of a turn, and
# not when a late value is there after the way (Late), or the first lane looks which forks are there before a jump with a frame (Learn): these are Before.lates.law and Before.learns.law. It may still have to look (2), when it has no turn left. c: the word of the instruction without its operands; d: where it goes to when that is known
def Before.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+c: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+d: U32 -> @+g: U32 -> @+q: U32 -> @+k: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} ->
  S.Vars.has(vs, Ma.Code(), c) -> S.Vars.has(vs, Ma.XL(), xl) -> S.Vars.has(vs, Ma.XHi(), xh) -> S.Vars.has(vs, Ma.YL(), yl) -> S.Vars.has(vs, Ma.YHi(), yh) -> S.Vars.has(vs, Ma.PD(), d) -> S.Vars.has(vs, G.Late.var(), q) -> S.Vars.has(vs, Ma.Left(), k) ->
  {Bool.and(Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool} -> {Bool.and(Jump.is_goto(c), U32.is_eq(Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool} ->
  Gc.Alt({Jump.is_frame(Jump.word(c, xh, yh)) == False{} : Bool}, Gc.And({Me.Read(v, 1, U32.shrn(Jump.word(c, xl, yl), 2n)) == Some{g} : Maybe<&2, U32>}, {Jump.learns(q, k) == False{} : Bool})) ->
  Sigma<List<&2, U32>, ws => Sets(vs, ws, [G.KL(), G.KH(), G.KF(), G.Goes()]) & S.Vars.has(ws, G.KL(), Jump.word(c, xl, yl)) & S.Vars.has(ws, G.KH(), Jump.word(c, xh, yh)) &
    S.Vars.has(ws, G.KF(), Bool.pick(U32, Jump.is_goto(c), xl, d)) & S.Vars.has(ws, G.Goes(), U32.or(Bit(Jump.is_goto(c)), U32.shrn(c, 7n))) &
      @+ds: List<&2, U32> -> @+u: Mm.Buffers -> Runs(Way.code(Jump.way(c, xl, Jump.word(c, xh, yh), g)), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> Runs(G.Before(), vs, v, ds, u)>

# THE FIRST LANE BEGINS TO LOOK WHICH FORKS ARE THERE, at the frame l, h of its first jump. It writes no memory; the jump, whose instruction is at p, comes again after the walk
def Learn.vars() -> List<&2, U32>:
  [G.KL(), G.KH(), G.KF(), G.Goes(), G.Late.var(), G.CL(), G.CH(), G.J(), G.Ent(), G.Stage(), Ma.Next(), Ma.Many.var(), G.Taken()]

def Learn.begins(+ws: List<&2, U32>, +l: U32, +h: U32, +p: U32) -> Data:
  Gc.And(S.Vars.has(ws, G.KL(), l), Gc.And(S.Vars.has(ws, G.KH(), h), Gc.And(S.Vars.has(ws, G.CL(), l), Gc.And(S.Vars.has(ws, G.CH(), h), Gc.And(S.Vars.has(ws, G.KF(), 0), Gc.And(S.Vars.has(ws, G.J(), 0), Gc.And(S.Vars.has(ws, G.Ent(), 0),
    Gc.And(S.Vars.has(ws, G.Late.var(), 0), Gc.And(S.Vars.has(ws, G.Stage(), 12), Gc.And(S.Vars.has(ws, Ma.Next(), p), Gc.And(S.Vars.has(ws, Ma.Many.var(), 0), S.Vars.has(ws, G.Taken(), 1))))))))))))

def Before.learns.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+c: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+d: U32 -> @+k: U32 -> @+p: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} ->
  S.Vars.has(vs, Ma.Code(), c) -> S.Vars.has(vs, Ma.XL(), xl) -> S.Vars.has(vs, Ma.XHi(), xh) -> S.Vars.has(vs, Ma.YL(), yl) -> S.Vars.has(vs, Ma.YHi(), yh) -> S.Vars.has(vs, Ma.PD(), d) -> S.Vars.has(vs, G.Late.var(), 2) -> S.Vars.has(vs, Ma.Left(), k) ->
  {Bool.and(Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool} -> {Bool.and(Jump.is_goto(c), U32.is_eq(Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool} -> S.Vars.has(vs, Ma.Pc(), p) -> {Jump.is_frame(Jump.word(c, xh, yh)) == True{} : Bool} -> {U32.is_ne(k, 0) == True{} : Bool} ->
  Sigma<List<&2, U32>, ws => Runs(G.Before(), vs, v, ws, v) & Sets(vs, ws, Learn.vars()) & Learn.begins(ws, Jump.word(c, xl, yl), Jump.word(c, xh, yh), p)>

# whether the lane goes on after a call whose result came late: the jump goes to a known function (g), nothing else was done (t, f), and the late value p says so
def Jump.lates(+g: U32, +t: U32, +f: U32, +p: U32) -> Bool:
  U32.is_ne(U32.and(g, Bit(U32.is_lt(U32.or(t, f), U32.and(p, 1)))), 0)

def Late.code(b: Bool) -> Sh.Code:
  match b:
    case True{}:
      G.Late()
    case False{}:
      Ma.End()

# A LATE RESULT is looked at after the way of the jump. This is Before.law with what comes then: Late, whose law is in ./lanes_late.bend, or nothing
def Before.lates.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+c: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+d: U32 -> @+g: U32 -> @+q: U32 -> @+k: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} ->
  S.Vars.has(vs, Ma.Code(), c) -> S.Vars.has(vs, Ma.XL(), xl) -> S.Vars.has(vs, Ma.XHi(), xh) -> S.Vars.has(vs, Ma.YL(), yl) -> S.Vars.has(vs, Ma.YHi(), yh) -> S.Vars.has(vs, Ma.PD(), d) -> S.Vars.has(vs, G.Late.var(), q) -> S.Vars.has(vs, Ma.Left(), k) ->
  {Bool.and(Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool} -> {Bool.and(Jump.is_goto(c), U32.is_eq(Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool} ->
  Gc.Alt({Jump.is_frame(Jump.word(c, xh, yh)) == False{} : Bool}, Gc.And({Me.Read(v, 1, U32.shrn(Jump.word(c, xl, yl), 2n)) == Some{g} : Maybe<&2, U32>}, {Jump.learns(q, k) == False{} : Bool})) ->
  Sigma<List<&2, U32>, ws => Sets(vs, ws, [G.KL(), G.KH(), G.KF(), G.Goes()]) & S.Vars.has(ws, G.KL(), Jump.word(c, xl, yl)) & S.Vars.has(ws, G.KH(), Jump.word(c, xh, yh)) &
    S.Vars.has(ws, G.KF(), Bool.pick(U32, Jump.is_goto(c), xl, d)) & S.Vars.has(ws, G.Goes(), U32.or(Bit(Jump.is_goto(c)), U32.shrn(c, 7n))) &
      @+ds: List<&2, U32> -> @+u: Mm.Buffers -> Runs(Way.code(Jump.way(c, xl, Jump.word(c, xh, yh), g)), ws, v, ds, u) ->
        @+gs: U32 -> @+t: U32 -> @+f: U32 -> @+p: U32 -> S.Vars.has(ds, G.Goes(), gs) -> S.Vars.has(ds, G.Taken(), t) -> S.Vars.has(ds, G.Fail(), f) -> S.Vars.has(ds, G.Late.var(), p) ->
          @+es: List<&2, U32> -> @+w: Mm.Buffers -> Runs(Late.code(Jump.lates(gs, t, f, p)), ds, u, es, w) -> Runs(G.Before(), vs, v, es, w)>

# Beside
# ------

# the word l, h points to the frames of the call beside r, on the frames fs
def Beside.frame(+n: Lr.Nums, +c: S.Cells, +s: S.Space, +r: Nc.Beside, +fs: S.Frames(), +l: U32, +h: U32) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      Hp.Ex(Nt.Wd, w => Gc.And(Lr.Is(n, w, l, h), S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(Nc.Beside.frames(r, fs)), w)))

# the walk of Beside from the frame l, h down to the frame stop finds the frame r of the call beside: F3 of lemmas.txt, a premise here
def Finds(+v: Mm.Buffers, +vs: List<&2, U32>, +gl: U32, +gh: U32) -> Type:
  Sigma<List<&2, U32>, ws => Runs(G.Seq(G.Below(), G.Seq(G.Below(), G.Seq(G.Below(), G.Seq(G.Below(), G.Below())))), vs, v, ws, v) & S.Vars.has(ws, G.Came(), 1) & S.Vars.has(ws, G.GL(), gl) & S.Vars.has(ws, G.GH(), gh) & {U32.is_eq(gl, 0) == False{} : Bool} &
    Sets(vs, ws, [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()])>

# the variables where the walk starts
def Walk.vars(+vs: List<&2, U32>, +l: U32, +h: U32, +stop: U32) -> List<&2, U32>:
  S.Vars.put(S.Vars.put(S.Vars.put(S.Vars.put(S.Vars.put(S.Vars.put(S.Vars.put(vs, G.Join(), 0), G.GL(), 0), G.Came(), 0), G.CL(), l), G.CH(), h), G.T(), 1), G.Stop(), stop)

def Beside.vars() -> List<&2, U32>:
  List.append(&2, U32, [G.Join(), G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came(), G.Stop(), G.J()], Note.vars())

# the frame of a last entry, and the frame below it where the walk ends
def Walks(+vs: List<&2, U32>, +v: Mm.Buffers, +s: S.Space, +p: Nat, +l: U32, +h: U32, +gl: U32, +gh: U32) -> Type:
  Sigma<U32, w => Sigma<U32, z => {Me.Read(v, 1, Root(s, p)) == Some{w} : Maybe<&2, U32>} & {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>} & Finds(v, Walk.vars(vs, l, h, z), gl, gh)>>

# THE OWN WORK COMES TO ITS CALL BESIDE b, on the frames fs below the frame of the offer: from now on the lane watches the frame of this call. l, h: the frame under which the call goes on
def Beside.own.law() -> Type:
  @+lane: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space -> @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 ->
  {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Stands(lane, cs, s, v) -> Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, vs, v, n, ms, two, cs, s) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Again(), 0) -> Walks(vs, v, s, 0n, l, h, gl, gh) -> Beside.frame(n, cs, s, S.Offer.beside(o), fs, gl, gh) ->
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => Runs(G.Beside(), vs, v, ws, u) & Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    Sets(vs, ws, Beside.vars()) & Writes(v, u, Nil{}, [Root(s, 0n), U32.inc(Root(s, 0n))])>>>

# the last entry is the offer id, which another lane has, and r is the call beside with the value that came to the frame
def Last.given(+es: List<&2, S.Entry>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames()) -> Data:
  {es == List.append(&2, S.Entry, as, [S.Entry{id, o, S.Phase.given{}, fs}]) : List<&2, S.Entry>}

# NOBODY GIVES THE VALUE (the word 3): the last entry goes away, and the lane runs the call itself

# the ready bit of the entry c is not set
def Beside.Waits(+ready: U32, +c: Nat) -> Data:
  {U32.and(U32.shrn(ready, c), 1) == 0 : U32}

# what the lane has after it: the last entry is gone. As Pops, with the variables of Beside
def Beside.Gone(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +as: List<&2, S.Entry>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => Runs(G.Seq(G.Beside(), G.Top.late()), vs, v, ws, u) & Tracks(own, as, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    Nw.Room.now(m, s, Count(own, as, Nil{})) & S.Wrote(S.Cells.mem(cs), m, Con{Watch.spot(s), Told.spots(es)}) & Sets(vs, ws, Beside.vars()) & Writes(v, u, Nil{}, List.append(&2, U32, Dropped(es, b), Top.words(s)))>>>

# b: the bank that this dispatch reads. KL and KH are not in the variables that change, so the jump goes on with the call
def Beside.none.law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+as: List<&2, S.Entry> -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 -> @+b: U32 -> @+ready: U32 -> Last.given(es, as, id, o, fs) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Room(own, es, Nil{}) -> Stands(lane, cs, s, v) ->
  Tracks(own, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, Count(own, es, Nil{})) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Again(), 0) -> S.Vars.has(vs, G.Bank(), b) -> Gc.Alt({b == 0 : U32}, {b == 1 : U32}) -> Kept.in(es, cs, v) ->
  Walks(vs, v, s, Nat.sub(Offered(own, es), 1n), l, h, gl, gh) -> S.Note.is(v, id, U32.add(2, b), 3) -> S.Vars.has(vs, G.Ready(), ready) -> Beside.Waits(ready, Nat.sub(Offered(own, es), 1n)) -> Beside.Gone(own, es, as, vs, v, n, ms, two, cs, s, b)

# THE FIRST LANE RUNS THE CALL BESIDE ITSELF, when it does not park its place: S Task.alone. It watches the frame of this call then

# whether the lane parks its place. The words: solo, the turns left, Wish, Flat, the registers 16, 18 and Reg.lim(), and how large a frame is
def Beside.Parks(+solo: U32, +turns: U32, +wish: U32, +flat: U32, +hp: U32, +to: U32, +li: U32, +tw: U32) -> Bool:
  Bool.and(Bool.and(Bool.and(U32.is_eq(solo, 0), U32.is_ne(turns, 0)), U32.is_eq(wish, 0)), Bool.and(U32.is_eq(flat, 0), Bool.and(U32.is_eq(to, li), U32.is_lt(U32.add(hp, U32.add(O.Left(tw, 3n), 192)), to))))

def Beside.Stays(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, solo => Hp.Ex(U32, turns => Hp.Ex(U32, wish => Hp.Ex(U32, flat => Hp.Ex(U32, hp => Hp.Ex(U32, to => Hp.Ex(U32, li => Gc.And(S.Link.is(v, two, G.At.solo(), solo), Gc.And(S.Vars.has(vs, Ma.Left(), turns), Gc.And(S.Vars.has(vs, G.Wish(), wish), Gc.And(S.Vars.has(vs, G.Flat(), flat),
    Gc.And(S.Control.is(v, 16, hp), Gc.And(S.Control.is(v, 18, to), Gc.And(S.Control.is(v, G.Reg.lim(), li), {Beside.Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two)) == False{} : Bool}))))))))))))))

def Beside.Self(+id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames()) -> S.Entry:
  S.Entry{id, o, S.Phase.self{r9}, fs}

# the word of the phase of the last of c entries
def Beside.Phase.word(+two: Nat, +c: Nat) -> U32:
  Link.word(two, Gr.U(Nat.add(65n, Nat.double(c))))

def Beside.Taken(+es: List<&2, S.Entry>, +c: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => Runs(G.Seq(G.Beside(), G.Top.late()), vs, v, ws, u) & Tracks(None{}, es, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    Nw.Room.now(m, s, Count(None{}, es, Nil{})) & S.Wrote(S.Cells.mem(cs), m, [Watch.spot(s)]) & Sets(vs, ws, Beside.vars()) & Writes(v, u, [Link.word(two, G.At.solo()), Beside.Phase.word(two, c)], Con{Root(s, c), Con{U32.inc(Root(s, c)), Top.words(s)}})>>>

# b: the bank; j: what the record says there, which is no value (2) and no "nobody gives it" (3); r9: the call beside with the value that came to the frame
def Beside.alone.law() -> Type:
  @+lane: Nat -> @+es: List<&2, S.Entry> -> @+as: List<&2, S.Entry> -> @+id: Nat -> @+o: S.Offer -> @+r9: Nc.Beside -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 -> @+b: U32 -> @+j: U32 -> @+ready: U32 -> Last.given(es, as, id, o, fs) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Sw.Small(two) -> Room(None{}, es, Nil{}) -> Stands(lane, cs, s, v) ->
  Tracks(None{}, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, Count(None{}, es, Nil{})) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Again(), 0) -> S.Vars.has(vs, G.Bank(), b) -> S.Vars.has(vs, G.Me(), 0) -> S.Vars.has(vs, G.Aside(), 0) -> S.Vars.has(vs, Ma.Two(), Gr.U(two)) ->
  Kept.in(es, cs, v) -> Walks(vs, v, s, List.length(&2, S.Entry, as), l, h, gl, gh) -> Beside.frame(n, cs, s, r9, fs, gl, gh) -> S.Note.is(v, id, U32.add(2, b), j) -> {U32.is_eq(j, 2) == False{} : Bool} -> {U32.is_eq(j, 3) == False{} : Bool} -> S.Vars.has(vs, G.Ready(), ready) -> Beside.Waits(ready, List.length(&2, S.Entry, as)) ->
  Beside.Stays(vs, v, two) -> Beside.Taken(List.append(&2, S.Entry, as, [Beside.Self(id, o, r9, fs)]), List.length(&2, S.Entry, as), vs, v, n, ms, two, cs, s)

# THE VALUE IS THERE: the lane goes on with the frame of the call beside, as Ss.Give.call(y, frames) does (S Task.waits and Task.gets)

# the value of the entry c is there: j is what the record says, and ready the bits of the lane
def Beside.Here(+j: U32, +ready: U32, +c: Nat) -> Data:
  {Bool.or(Uw.Bit(U32.shrn(ready, c)), U32.is_eq(j, 2)) == True{} : Bool}

# the first four words of the frame at f
def Beside.Place(+f: Nat, +i: Nat) -> U32:
  Gr.U(Nat.add(i, Nat.double(f)))

def Beside.Four(+f: Nat) -> List<&2, U32>:
  [Beside.Place(f, 0n), Beside.Place(f, 1n), Beside.Place(f, 2n), Beside.Place(f, 3n)]

def Beside.Fours.are(+u: Mm.Buffers, +f: Nat, +a: U32, +b: U32, +c: U32, +d: U32) -> Data:
  Gc.And(S.Control.is(u, Beside.Place(f, 0n), a), Gc.And(S.Control.is(u, Beside.Place(f, 1n), b), Gc.And(S.Control.is(u, Beside.Place(f, 2n), c), S.Control.is(u, Beside.Place(f, 3n), d))))

# they are words of the frames of the slice: behind the registers and before the links, and they are there
def Beside.Frame.place(+two: Nat, +f: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(64n, Nat.double(f)), Gc.Le(Nat.add(4n, Nat.double(f)), Sl.Slice.links(two))), Gc.And(W.In(v, 0, Beside.Place(f, 0n)), Gc.And(W.In(v, 0, Beside.Place(f, 1n)), Gc.And(W.In(v, 0, Beside.Place(f, 2n)), W.In(v, 0, Beside.Place(f, 3n))))))

def Beside.Gets.vars() -> List<&2, U32>:
  List.append(&2, U32, [G.KL(), G.KH(), G.Taken(), Ma.Next(), Ma.Many.var()], Beside.vars())

def Beside.Got(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +as: List<&2, S.Entry>, +f: Nat, +xl: U32, +xh: U32, +gl: U32, +gh: U32, +at: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => Runs(G.Seq(G.Beside(), G.Top.late()), vs, v, ws, u) & Tracks(own, as, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    Nw.Room.now(m, s, Count(own, as, Nil{})) & Gc.And(S.Vars.has(ws, G.Taken(), 1), Gc.And(S.Vars.has(ws, Ma.Next(), U32.add(at, 1)), S.Vars.has(ws, Ma.Many.var(), 0))) & Beside.Fours.are(u, f, xl, xh, gl, gh) & S.Wrote(S.Cells.mem(cs), m, Con{Watch.spot(s), Told.spots(es)}) &
      Sets(vs, ws, Beside.Gets.vars()) & Writes(v, u, Beside.Four(f), List.append(&2, U32, Dropped(es, b), Top.words(s)))>>>

# b: the bank; xl, xh: the value in the record; at: the first word of the frame of the call beside, its function
def Beside.gets.law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+as: List<&2, S.Entry> -> @+id: Nat -> @+o: S.Offer -> @+r9: Nc.Beside -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 -> @+b: U32 -> @+j: U32 -> @+ready: U32 -> @+f: Nat -> @+xl: U32 -> @+xh: U32 -> @+at: U32 -> Last.given(es, as, id, o, fs) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Sw.Small(two) -> Room(own, es, Nil{}) -> Stands(lane, cs, s, v) ->
  Tracks(own, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, Count(own, es, Nil{})) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Bank(), b) -> Gc.Alt({b == 0 : U32}, {b == 1 : U32}) -> S.Vars.has(vs, Ma.Fp(), Gr.U(f)) -> Beside.Frame.place(two, f, v) ->
  Kept.in(es, cs, v) -> Walks(vs, v, s, Offered(own, as), l, h, gl, gh) -> Beside.frame(n, cs, s, r9, fs, gl, gh) -> S.Note.is(v, id, U32.add(2, b), j) -> S.Vars.has(vs, G.Ready(), ready) -> Beside.Here(j, ready, Offered(own, as)) -> S.Note.is(v, id, 4, xl) -> S.Note.is(v, id, 5, xh) ->
  {Me.Read(v, 1, U32.shrn(gl, 2n)) == Some{at} : Maybe<&2, U32>} -> Beside.Got(own, es, as, f, xl, xh, gl, gh, at, vs, v, n, ms, two, cs, s, b)

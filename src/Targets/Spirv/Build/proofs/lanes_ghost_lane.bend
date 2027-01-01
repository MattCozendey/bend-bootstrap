# A lane and its task, in another tree of the same words
# ======================================================
#
# The laws of ./lanes_rest_others.bend and ./lanes_rest_tasks_law.bend are on all lanes but the one that writes. Here nobody wrote, so the first lane stands for the writer (step); what makes the cells another tree is a half of a record that no
# clause reads (Half). LEMMAS lane, tasks: what the state says of the lane 1 + k, and of its task.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_decide_rests.bend as Dr
import ./lanes_ghost.bend as Gh
import ./lanes_give.bend as Gv
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rest_tasks_law.bend as Tl
import ./lanes_rest_waits.bend as Wa
import ./lanes_boots_act.bend as Ba
import ./lanes_state.bend as S
import ./lanes_first_step.bend as Fs

# The half i of the record id, which nobody reads: its word is y
def Half(+cs: S.Cells, +u: Mm.Buffers, +id: Nat, +i: U32, +y: U32) -> Data:
  Gc.And(Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), Gc.And(Re.Half.unread(i), S.Note.is(u, id, i, y)))

# what is known of the two memories
def Ghost(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32) -> Data:
  Gc.And(Gc.And(Gh.Only(u, w), Re.Room(N.Prog.two(g))), Gc.And(Dr.Cells(g, cs, u), Gc.And(Re.Memory.fits(u), Half(cs, u, id, i, y))))

def Recs(+id: Nat, +i: U32, +y: U32) -> Re.Recs():
  [Re.Rec{id, i, y}]

def low(+i: U32, h: Re.Half.unread(i)) -> Gc.Le(1n+U32.to_nat(i), Nat.double(S.Record.words())):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 9, e) : Gc.Le(1n+U32.to_nat(_), Nat.double(S.Record.words()))
      {==}
    case Inr{+e}:
      %Equal.sym(U32, i, 10, e) : Gc.Le(1n+U32.to_nat(_), Nat.double(S.Record.words()))
      {==}

def cells(+g: N.Prog, cs: S.Cells, +u: Mm.Buffers, +rs: Re.Recs(), h: Dr.Cells(g, cs, u)) -> Re.Cells.step(N.Prog.layout(g), 0n, rs, Nil{}, cs, cs):
  match cs h:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{+f, Tuple{_, Tuple{+o, +w}}}:
      ((f, f), (((Nil{}, ({==}, Unit{})), {==}), (((((Nil{}, (notes, ({==}, (Unit{}, Fs.had.self(notes))))), Fs.had.app(notes, Nil{})), (Unit{}, Unit{})), ((o, w), (Nil{}, ({==}, Unit{})))))))

def real(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, h: Dr.Cells(g, cs, u)) -> N.Cells.real(N.Prog.layout(g), u, cs):
  match h:
    case Tuple{_, Tuple{+r, _}}:
      r

# LEMMA. As if the first lane had written the half again
def step(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, h: Ghost(g, cs, u, w, id, i, y)) -> Re.Step(g, 0n, Recs(id, i, y), Nil{}, Nil{}, cs, cs, u, w):
  match h:
    case Tuple{Tuple{+o, +ro}, Tuple{+ce, Tuple{+mf, Tuple{+no, Tuple{+un, +yy}}}}}:
      +sz = {Gh.size.cells(u, w, o) : {W.Size(w, 1) == W.Size(u, 1) : Gh.Mu()}}
      (({==}, ro), (Gh.keeps(Re.Zones(g, 0n, cs, Recs(id, i, y), Nil{}, Nil{}), u, w, {==}, o), (cells(g, cs, u, Recs(id, i, y), ce), ((Inl{{==}}, ((no, low(i, un)), (((y, yy), Gh.note(u, w, id, i, y, o, yy)), Unit{}))),
        (Unit{}, (Dr.ends(0n, g, cs, u, w, sz, real(g, cs, u, ce)), Fs.fits.of(u, w, sz, mf)))))))

def unread(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, h: Ghost(g, cs, u, w, id, i, y)) -> Re.Half.unread(i):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+un, _}}}}}:
      un

def facts(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, h: Ghost(g, cs, u, w, id, i, y)) -> Dr.Cells(g, cs, u):
  match h:
    case Tuple{_, Tuple{+ce, _}}:
      ce

def two(+i: U32, h: Re.Half.unread(i)) -> Gc.And({U32.is_eq(i, 2) == False{} : Bool}, {U32.is_eq(i, 3) == False{} : Bool}):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 9, e) : Gc.And({U32.is_eq(_, 2) == False{} : Bool}, {U32.is_eq(_, 3) == False{} : Bool})
      ({==}, {==})
    case Inr{+e}:
      %Equal.sym(U32, i, 10, e) : Gc.And({U32.is_eq(_, 2) == False{} : Bool}, {U32.is_eq(_, 3) == False{} : Bool})
      ({==}, {==})

# nobody has to work for it
def works(+id: Nat, +i: U32, +y: U32, +owns: Re.Nats(), h: Re.Half.unread(i)) -> Rr.Works(Recs(id, i, y), owns):
  (Inr{two(i, h)}, Unit{})

# The lane
# --------

def Lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, +p: U32, +n: U32, +c: U32, +k: Nat) -> Data:
  Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c, k)

def one(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +w: Mm.Buffers, +p: U32, +n: U32, +c: U32, +k: Nat, h: Gc.Alt({1n+k == 0n : Nat}, Lane(g, q, s, r, e, wd, o, ts, said, cs, w, p, n, c, k))) -> Lane(g, q, s, r, e, wd, o, ts, said, cs, w, p, n, c, k):
  match h:
    case Inl{e0}:
      K.ft(Lane(g, q, s, r, e, wd, o, ts, said, cs, w, p, n, c, k), Equal.cong(Nat, Bool, x => Bool.not(Nat.is_eq(x, 0n)), 1n+k, 0n, e0))
    case Inr{a}:
      a

# LEMMA. m, p, n, c: the pieces
def lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, +m: U32, +p: U32, +n: U32, +c: U32, +k: Nat, +l64: Gc.Le(2n+k, 64n), +ho: Gc.Le(1n, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +gh: Ghost(g, cs, u, w, id, i, y), +mp: Ot.Many(g, cs, u, m, p, n, c),
  h: Lane(g, q, s, r, e, wd, o, ts, said, cs, u, p, n, c, k)) -> Lane(g, q, s, r, e, wd, o, ts, said, cs, w, p, n, c, k):
  one(g, q, s, r, e, wd, o, ts, said, cs, w, p, n, c, k, Ot.lane.if(False{}, g, 0n, Recs(id, i, y), Nil{}, Nil{}, cs, cs, u, w, q, s, r, e, wd, o, ts, said, m, p, n, c, k, {==}, l64,
    (Ot.pre(g, 0n, Recs(id, i, y), Nil{}, Nil{}, cs, cs, u, w, Ot.Ids(ts, said), step(g, cs, u, w, id, i, y, gh), real(g, cs, u, facts(g, cs, u, w, id, i, y, gh)), (Inr{unread(g, cs, u, w, id, i, y, gh)}, Unit{}), Unit{}), (mp, (ho, (hw, (hr, (step(g, cs, u, w, id, i, y, gh), (real(g, cs, u, facts(g, cs, u, w, id, i, y, gh)), works(id, i, y, S.Tasks.owns(ts), unread(g, cs, u, w, id, i, y, gh))))))))), h))

# Its task
# --------

def but(ts: Re.Tasks(), +ix: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, h: N.Tasks.now.far(ix, ts, t, o, said, cs, u)) -> N.Tasks.now.far(ix, Re.Tasks.but(ts, 0n), t, o, said, cs, u):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+ow, S.Hand.runs{0n}, +p, +es}, +rest} Tuple{_, more}:
      but(rest, ix, t, o, said, cs, u, more)
    case Con{S.Task{+ow, S.Hand.runs{1n++j}, +p, +es}, +rest} Tuple{a, more}:
      (a, but(rest, ix, t, o, said, cs, u, more))
    case Con{S.Task{+ow, S.Hand.leaves{0n}, +p, +es}, +rest} Tuple{_, more}:
      but(rest, ix, t, o, said, cs, u, more)
    case Con{S.Task{+ow, S.Hand.leaves{1n++j}, +p, +es}, +rest} Tuple{a, more}:
      (a, but(rest, ix, t, o, said, cs, u, more))
    case Con{S.Task{+ow, S.Hand.parks{}, +p, +es}, +rest} Tuple{_, more}:
      but(rest, ix, t, o, said, cs, u, more)
    case Con{S.Task{+ow, S.Hand.left{}, +p, +es}, +rest} Tuple{a, more}:
      (a, but(rest, ix, t, o, said, cs, u, more))

# LEMMA. The tasks of all lanes but the first
def tasks(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +gh: Ghost(g, cs, u, w, id, i, y), +de: Tk.Dealt(g, N.Other(r), cs, u), h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, wd}, o, said, cs, u)) ->
  N.Tasks.now.far(ix, Re.Tasks.but(ts, 0n), N.Turn{g, q, s, r, e, wd}, o, said, cs, w):
  Tl.of(ix, g, q, s, r, e, wd, 0n, Recs(id, i, y), Nil{}, Nil{}, cs, cs, u, w, step(g, cs, u, w, id, i, y, gh), ts, o, said, hw, Ba.bit(r, b => Wa.Bank(b), hr, Inl{{==}}, Inr{{==}}), Inl{Inl{{==}}}, Unit{}, de, real(g, cs, u, facts(g, cs, u, w, id, i, y, gh)), (Inr{Inl{unread(g, cs, u, w, id, i, y, gh)}}, Unit{}), but(ts, ix, N.Turn{g, q, s, r, e, wd}, o, said, cs, u, h))

def lifts(ts: Re.Tasks(), +ix: Maybe<&2, N.Far>, +k: Nat, +d: Nat, +t: N.Turn, +said: Re.Nats(), +cs: S.Cells, +w: Mm.Buffers, h: Al.Tasks.own(ix, Gv.Tasks.give(1n+k, d, Re.Tasks.but(ts, 0n)), 1n+k, t, said, cs, w)) -> Al.Tasks.own(ix, Gv.Tasks.give(1n+k, d, ts), 1n+k, t, said, cs, w):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+ow, S.Hand.runs{0n}, +p, +es}, +rest} h:
      (Inl{{==}}, lifts(rest, ix, k, d, t, said, cs, w, h))
    case Con{S.Task{+ow, S.Hand.runs{1n++j}, +p, +es}, +rest} Tuple{a, more}:
      (a, lifts(rest, ix, k, d, t, said, cs, w, more))
    case Con{S.Task{+ow, S.Hand.leaves{0n}, +p, +es}, +rest} h:
      (Inl{{==}}, lifts(rest, ix, k, d, t, said, cs, w, h))
    case Con{S.Task{+ow, S.Hand.leaves{1n++j}, +p, +es}, +rest} Tuple{a, more}:
      (a, lifts(rest, ix, k, d, t, said, cs, w, more))
    case Con{S.Task{+ow, S.Hand.parks{}, +p, +es}, +rest} h:
      (Inl{{==}}, lifts(rest, ix, k, d, t, said, cs, w, h))
    case Con{S.Task{+ow, S.Hand.left{}, +p, +es}, +rest} Tuple{a, more}:
      (a, lifts(rest, ix, k, d, t, said, cs, w, more))

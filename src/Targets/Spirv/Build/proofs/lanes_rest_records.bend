# What stays of the state: the records
# ====================================
#
# Statements; the proofs are in ./lanes_rest_saids.bend, ./lanes_rest_flags.bend and ./lanes_rest_opens.bend. See ./lanes_rest.bend: u and cs are before the turn of the lane l, w and cs2 after it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re

# A turn may write into records (rs). For each clause its own premise says what these words are.
# The ids are notes before the turn and after it: a record that the turn makes in its own room was no record before, and what stood there says nothing.

# none of these halves is a half of the value of one of ids (4 and 5), and each half 2 or 3 of one of them is 2
def Values(rs: Re.Recs(), +ids: Re.Nats()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{id, +i, +x}, rest}:
      Gc.And(Gc.Alt({S.Nats.has(ids, id) == False{} : Bool}, Gc.And(Gc.And({U32.is_eq(i, 4) == False{} : Bool}, {U32.is_eq(i, 5) == False{} : Bool}), Gc.Alt(Gc.And({U32.is_eq(i, 2) == False{} : Bool}, {U32.is_eq(i, 3) == False{} : Bool}), {x == 2 : U32}))), Values(rest, ids))

# a half that a record without a value does not ask for
def Plain(+i: U32) -> Data:
  Gc.And(Gc.And({U32.is_eq(i, 2) == False{} : Bool}, {U32.is_eq(i, 3) == False{} : Bool}), Gc.And({U32.is_eq(i, 9) == False{} : Bool}, {U32.is_eq(i, 10) == False{} : Bool}))

# each is 0 or 3 when it is the half 2 or 3 of one of ids, and 0 when it is the half 9 or 10
def Quiets(rs: Re.Recs(), +ids: Re.Nats()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{id, +i, +x}, rest}:
      Gc.And(Gc.Alt({S.Nats.has(ids, id) == False{} : Bool}, Gc.Alt(Plain(i), Gc.Alt({x == 0 : U32}, Gc.And({x == 3 : U32}, Gc.And({U32.is_eq(i, 9) == False{} : Bool}, {U32.is_eq(i, 10) == False{} : Bool}))))), Quiets(rest, ids))

# each half 2 or 3 is of an offer that somebody works for: who works for it says what comes of it, and nobody else does
def Works(rs: Re.Recs(), +owns: Re.Nats()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{id, +i, _}, rest}:
      Gc.And(Gc.Alt(S.Yes(S.Nats.has(owns, id)), Gc.And({U32.is_eq(i, 2) == False{} : Bool}, {U32.is_eq(i, 3) == False{} : Bool})), Works(rest, owns))

# each is 0 when it is the half 6 or 7 of one of ids
def Zeros(rs: Re.Recs(), +ids: Re.Nats()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{id, +i, +x}, rest}:
      Gc.And(Gc.Alt({S.Nats.has(ids, id) == False{} : Bool}, Gc.Alt(Gc.And({U32.is_eq(i, 6) == False{} : Bool}, {U32.is_eq(i, 7) == False{} : Bool}), {x == 0 : U32})), Zeros(rest, ids))

# when one of these halves is the half 2 or 3 of one of ids, it is 0, or after the turn the state knows why it is not (Fresh.one of ./lanes_now.bend)
def Freshes(rs: Re.Recs(), +ids: Re.Nats(), +t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+id, +i, +x}, rest}:
      Gc.And(Gc.Alt({S.Nats.has(ids, id) == False{} : Bool}, Gc.Alt(Gc.And({U32.is_eq(i, 2) == False{} : Bool}, {U32.is_eq(i, 3) == False{} : Bool}), Gc.Alt({x == 0 : U32}, N.Fresh.one(t, o, owns, w, id)))), Freshes(rest, ids, t, o, owns, w))

# the two things that the last clause on records asks of them
def Marks(rs: Re.Recs(), +ids: Re.Nats(), +t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Gc.And(Zeros(Con{x, rest}, ids), Freshes(Con{x, rest}, ids, t, o, owns, w))

# each of ids is a record among the notes
def Noted(ids: Re.Nats(), +cs: S.Cells) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), Noted(rest, cs))

# LAW: saids.law of ./lanes_rest_saids.bend. The values
def Saids.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+ss: List<&2, S.Said> -> @+o: Nat -> Gc.Le(1n+l, o) -> S.Yes(U32.is_lt(r, 2)) -> N.Cells.real(N.Prog.layout(g), u, cs) -> Noted(S.Said.ids(ss), cs) -> Noted(S.Said.ids(ss), cs2) -> Values(rs, S.Said.ids(ss)) -> Re.Echo.over(g, l, rs, ls, u, w) -> N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs, u) -> N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, o, cs2, w)

# LAW: quiet.law of ./lanes_rest_flags.bend. The records without a value
def Quiet.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+ids: Re.Nats() -> @+vs: Re.Nats() -> N.Cells.real(N.Prog.layout(g), u, cs) -> Noted(ids, cs) -> Noted(ids, cs2) -> Quiets(rs, ids) -> N.Records.quiet(ids, vs, u) -> N.Records.quiet(ids, vs, w)

# LAW: opens.law of ./lanes_rest_opens.bend. The offers that nobody has. This clause reads only control, and there also the board of the lane l itself
def Opens.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+ids: Re.Nats() -> @+owns: Re.Nats() -> @+o: Nat -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Links.boards(ls) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w)

# LAW: flags.law of ./lanes_rest_flags.bend. Who gave a task up
def Flags.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+ids: Re.Nats() -> @+lefts: Re.Nats() -> N.Cells.real(N.Prog.layout(g), u, cs) -> Noted(ids, cs) -> Noted(ids, cs2) -> Zeros(rs, ids) -> N.Flags.now(ids, lefts, u) -> N.Flags.now(ids, lefts, w)

# LAW: fresh.law of ./lanes_rest_fresh.bend. The offers that have no result yet
def Fresh.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+ids: Re.Nats() -> @+owns: Re.Nats() -> @+o: Nat -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Links.boards(ls) -> N.Cells.real(N.Prog.layout(g), u, cs) -> Noted(ids, cs) -> Noted(ids, cs2) -> Re.Echo.over(g, l, rs, ls, u, w) ->
      Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, o, owns, w) -> N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u) -> N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w)

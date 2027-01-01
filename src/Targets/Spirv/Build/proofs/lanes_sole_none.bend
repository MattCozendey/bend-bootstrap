# No lane owes an offer
# =====================
#
# For Sole of ./lanes_sole.bend. LEMMA bare: in a state of ./lanes_now.bend without notes no lane owes a word, so no two lanes owe the same offer. LEMMA none: the same, when each lane is free.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_rest_slots.bend as Ss
import ./lanes_sole.bend as Ec
import ./lanes_now.bend as N

def Mu() -> Data:
  Maybe<&2, U32>

def Free(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Data:
  {Ec.Echo.is(bs, two, e, l) == False{} : Bool}

def Frees(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++l:
      Gc.And(Free(bs, two, e, l), Frees(l, bs, two, e))

def empty(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, h: Frees(n, bs, two, e)) -> {Ec.Echoes(n, bs, two, e) == Nil{} : Ec.Lates()}:
  match n h:
    case 0n _:
      {==}
    case 1n++l Tuple{a, r}:
      %Equal.sym(Bool, Ec.Echo.is(bs, two, e, l), False{}, a) : {Bool.pick(Ec.Lates(), _, Con{Ec.Late{Ec.Place(U32.sub(Ec.Link(bs, two, l, G.At.echo()), 8)), l}, Ec.Echoes(l, bs, two, e)}, Ec.Echoes(l, bs, two, e)) == Nil{} : Ec.Lates()}
      empty(l, bs, two, e, r)

# LEMMA
def none(+n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +h: Frees(n, bs, two, e)) -> Ec.Sole(n, bs, two, e):
  %Equal.sym(Ec.Lates(), Ec.Echoes(n, bs, two, e), Nil{}, empty(n, bs, two, e, h)) : {S.Nats.once(Ec.Ids(_)) == True{} : Bool}
  {==}

# The words of a lane
# -------------------

def to.slot(+bs: Mm.Buffers, +two: Nat, +i: Nat, +q: U32, +x: U32, +e: {Gr.U(i) == q : U32}, h: S.Link.is(bs, two, q, x)) -> Bt.Slot.is(bs, two, 0n, i, x):
  %Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.nat(Sl.Slice.links(two), i)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(U32, Gr.U(i), q, e) : {Me.Read(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), _)) == Some{x} : Maybe<&2, U32>}
  h

def told(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32, +x: U32, +h: Bt.Slot.is(bs, two, l, U32.to_nat(i), x)) -> {Ec.Link(bs, two, l, i) == x : U32}:
  Equal.cong(Mu(), U32, m => Maybe.default(&2, U32, m, 0), Bt.Slot(bs, two, l, U32.to_nat(i)), Some{x}, h)

def and.no(a: Bool, +b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def free.zero(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +h: Bt.Slot.is(bs, two, l, 104n, 0)) -> Free(bs, two, e, l):
  and.no(U32.is_eq(Ec.Link(bs, two, l, 47), e), U32.is_ne(Ec.Link(bs, two, l, 104), 0), (%Equal.sym(U32, Ec.Link(bs, two, l, 104), 0, told(bs, two, l, 104, 0, h)) : {U32.is_ne(_, 0) == False{} : Bool}; {==}))

def free.old(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +x: U32, +h: Bt.Slot.is(bs, two, l, 47n, x), +ne: {U32.is_eq(x, e) == False{} : Bool}) -> Free(bs, two, e, l):
  %Equal.sym(U32, Ec.Link(bs, two, l, 47), x, told(bs, two, l, 47, x, h)) : {Bool.and(U32.is_eq(_, e), U32.is_ne(Ec.Link(bs, two, l, 104), 0)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(x, e), False{}, ne) : {Bool.and(_, U32.is_ne(Ec.Link(bs, two, l, 104), 0)) == False{} : Bool}
  {==}

# a link of the slice of a lane is a word of control
def slot.of(+bs: Mm.Buffers, +two: Nat, +m: Nat, +v: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 128n), vw: S.View.of(bs, m, two, v)) -> {Bt.Slot(bs, two, m, p) == Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), p))) : Mu()}:
  match vw:
    case Tuple{+a, _}:
      +q = Nat.add(Sl.Slice.links(two), p)
      %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), q)), U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(two))), Gr.U(q)), Gr.nat(Nat.mul(m, Sl.Slice.size(two)), q)) : {Me.Read(bs, 0, _) == Me.Read(v, 0, Gr.U(q)) : Mu()}
      Equal.sym(Mu(), Me.Read(v, 0, Gr.U(q)), Me.Read(bs, 0, U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(two))), Gr.U(q))), Sc.words.at(Sl.Slice.size(two), v, bs, Gr.U(Nat.mul(m, Sl.Slice.size(two))), q, K.le.lt(q, Sl.Slice.size(two), Ss.in.slice(two, p, hp)), a))

def seen(+bs: Mm.Buffers, +two: Nat, +m: Nat, +v: Mm.Buffers, +p: Nat, +x: U32, +hp: Gc.Le(1n+p, 128n), +vw: S.View.of(bs, m, two, v), +h: S.Link.is(v, two, Gr.U(p), x)) -> Bt.Slot.is(bs, two, m, p, x):
  +q = Nat.add(Sl.Slice.links(two), p)
  Equal.trans(Mu(), Bt.Slot(bs, two, m, p), Me.Read(v, 0, Gr.U(q)), Some{x}, slot.of(bs, two, m, v, p, hp, vw), (%Equal.sym(U32, Gr.U(q), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(p)), Gr.nat(Sl.Slice.links(two), p)) : {Me.Read(v, 0, _) == Some{x} : Mu()}; h))

# A state without notes
# ---------------------

def zero(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +en: {notes == Nil{} : List<&2, Gc.Spot>}, h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> S.Link.is(v, two, G.At.echo(), 0):
  match h:
    case Inl{a}:
      a
    case Inr{(+id, (+i, (+x, (_, (_, (_, (+c, _)))))))}:
      Empty.absurd(S.Link.is(v, two, G.At.echo(), 0), (%en : Gc.Spots.has(_, id, S.Record.words()); c))

def one(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +l: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +en: {N.Cells.notes(cs) == Nil{} : List<&2, Gc.Spot>}, h: N.Lanes.now(1n+l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Free(bs, N.Prog.two(g), e, 1n+l):
  match h:
    case Tuple{Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{+lx, +lt}}, _}}}}, _}:
      free.old(bs, N.Prog.two(g), e, 1n+l, x, seen(bs, N.Prog.two(g), 1n+l, v, 47n, x, {==}, vw, lx), Q.lt.ne(x, e, lt))
    case Tuple{Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{_, Tuple{_, Tuple{+ec, _}}}}}}, _}:
      free.zero(bs, N.Prog.two(g), e, 1n+l, seen(bs, N.Prog.two(g), 1n+l, v, 104n, 0, {==}, vw, zero(t, o, N.Prog.two(g), v, bs, N.Cells.notes(cs), ts, said, en, ec)))

def rest(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: N.Lanes.now(1n+k, t, g, e, o, ts, said, cs, bs, p, n, c)) -> N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c):
  (_, r) = h
  r

def frees(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +en: {N.Cells.notes(cs) == Nil{} : List<&2, Gc.Spot>}, +f: Free(bs, N.Prog.two(g), e, 0n), +h: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Frees(1n+k, bs, N.Prog.two(g), e):
  match k h:
    case 0n _:
      (f, Unit{})
    case 1n++l +h:
      (one(t, g, e, o, l, ts, said, cs, bs, p, n, c, en, h), frees(l, t, g, e, o, ts, said, cs, bs, p, n, c, en, f, rest(l, t, g, e, o, ts, said, cs, bs, p, n, c, h)))

# LEMMA
def bare(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +en: {N.Cells.notes(cs) == Nil{} : List<&2, Gc.Spot>}, +f: S.Link.is(bs, N.Prog.two(g), G.At.echo(), 0), +h: N.Lanes.now(63n, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e):
  none(64n, bs, N.Prog.two(g), e, frees(63n, t, g, e, o, ts, said, cs, bs, p, n, c, en, free.zero(bs, N.Prog.two(g), e, 0n, to.slot(bs, N.Prog.two(g), 104n, 104, 0, {==}, f)), h))

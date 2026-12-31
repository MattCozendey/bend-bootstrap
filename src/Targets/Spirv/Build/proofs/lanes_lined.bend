# The offers that a board shows are the entries from the word 44 on
# ==================================================================
#
# NOT IN THE STATE YET (lanes_now.bend), and a lane that gives offers away needs it. Report of ../../Machine/group.bend ends its list at the first entry without a record, and Skip has moved the word 44 over one that comes first. So
# Given may mark the entries from the word 44 on, one after the other. N.Entries.count allows a closed entry among them, and N.Board.now says only that the board has the first open offers. With the entries [closed, open id],
# the word 44 at the closed one and id on the board, the state holds, some lane takes id, and Given writes 1 into the phase of the closed entry.
#
# Lined is said in words, so it can be asked of the memory of a run. It is so for the lanes that had their turn, in the bank that they wrote, and for the others in the bank that they read:
#   N.Body       Lines(o, 0n, bs, two, r, e)
#   N.Read.now   Lines(Nat.sub(w0, o), o, bs, two, Other(r), e)

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_real_offer.bend as Re

# the entries from f + i on, n of them, have the records that the board in the bank b shows from its offer i on, and each has one
def Rows(n: Nat, +i: Nat, +f: Nat, +v: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(Nat.add(i, f)))), x), Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(b, 1n+i)), x), {U32.is_eq(x, 0) == False{} : Bool}))), Rows(p, 1n+i, f, v, two, b))

# the lane l. A board of another epoch does not count
def Lined(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), Rows(As.Open(w), 0n, f, v, two, U32.is_eq(b, 1)))))))))

# n lanes from l on
def Lines(n: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Lined(bs, two, b, e, l), Lines(p, 1n+l, bs, two, b, e))

# It is so in the written state of lanes_real_offer.bend, where all four boards show no offer
# -------------------------------------------------------------------------------------------

def rows.none(+n: Nat, +f: Nat, +v: Mm.Buffers, e: {n == 0n : Nat}) -> Rows(n, 0n, f, v, 8n, False{}):
  %(Equal.sym(Nat, n, 0n, e)) : Rows(_, 0n, f, v, 8n, False{})
  Unit{}

def quiet(+l: Nat, +w: U32, +f: Nat, vw: S.View.of(Re.Bs(), l, 8n, Re.V(l)), a: S.Link.is(Re.V(l), 8n, 109, w), b: S.Link.is(Re.V(l), 8n, 44, Gr.U(f)), c: {As.Open(w) == 0n : Nat}) -> Lined(Re.Bs(), 8n, 0, 1, l):
  rows : Rows(As.Open(w), 0n, f, Re.V(l), 8n, False{}) = rows.none(As.Open(w), f, Re.V(l), c)
  (Re.V(l), (vw, (w, (a, Inr{(f, (b, rows))}))))

def real() -> Lines(4n, 0n, Re.Bs(), 8n, 0, 1):
  (quiet(0n, S.Board.word(Re.Busy.board(), 1), 1n, Re.view(0n, {==}), {==}, {==}, {==}), (quiet(1n, S.Board.word(Re.Help.board(), 1), 1n, Re.view(1n, {==}), {==}, {==}, {==}),
    (quiet(2n, S.Board.word(Re.Free.board(), 1), 0n, Re.view(2n, {==}), {==}, {==}, {==}), (quiet(3n, S.Board.word(Re.Busy.board(), 1), 0n, Re.view(3n, {==}), {==}, {==}, {==}), Unit{}))))

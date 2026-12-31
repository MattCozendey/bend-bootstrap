# lanes: the laws of the memory speak of states that there are
# ============================================================
#
# The premises of lanes_pieces.bend (change), lanes_clean.bend (clean.fine, fresh.fine) hold together in the first state of a program with four lanes: the first lane has shown its cells and
# made three pieces of 8 pages, and the lanes 1, 2 and 3 have not begun. The numbers are those of ../../tuning.bend and ../../Machine/group.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_show.bend as Sh
import ./lanes_fresh.bend as Fr
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P

# in words: a page, and a piece
def Page() -> Nat:
  U32.to_nat(8192)

def Piece() -> Nat:
  U32.to_nat(65536)

# the pieces start at the page 34, behind 1000 words that the first lane has shown
def Pieces.at() -> Nat:
  U32.to_nat(278528)

def Slack() -> Nat:
  U32.to_nat(65536)

def Root() -> S.Space:
  Sh.Space.empty(Slack(), U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), U32.to_nat(475136), U32.to_nat(786432), Nt.Wd.num{0n})

def Shown() -> List<&2, Gc.Spot>:
  [Gc.Spot{U32.to_nat(263168), U32.to_nat(1000)}]

def Start() -> S.Cells:
  S.Cells{Nil{}, Shown(), Fr.Pieces(3n, Pieces.at(), Piece()), [S.Lane{0n, Root()}]}

def start.fine() -> S.Cells.fine(Tune.layout(), Start()):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (({==}, Unit{}), (({==}, ({==}, ({==}, Unit{}))), Unit{}))), {==}))

# Fresh, by each lane
# -------------------

def Words() -> Nat:
  U32.to_nat(32768)

def At(+l: Nat) -> Nat:
  Nat.add(Nat.mul(l, Piece()), Pieces.at())

def Mem(+l: Nat) -> S.Space:
  Cl.Piece.space(Tune.layout(), Slack(), Words(), At(l), Piece(), Nt.Wd.num{0n})

def One() -> List<&2, S.Lane>:
  P.Lanes.put([S.Lane{0n, Root()}], 1n, Mem(0n))

def Two() -> List<&2, S.Lane>:
  P.Lanes.put(One(), 2n, Mem(1n))

def Three() -> List<&2, S.Lane>:
  P.Lanes.put(Two(), 3n, Mem(2n))

def one.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown(), Fr.Pieces(2n, At(1n), Piece()), One()}):
  Cl.fresh.fine(Tune.layout(), Slack(), Nil{}, Shown(), Nil{}, Fr.Pieces(2n, At(1n), Piece()), [S.Lane{0n, Root()}], 1n, Words(), At(0n), Piece(), Nt.Wd.num{0n}, start.fine(), {==}, {==}, {==},
    ({==}, (({==}, Unit{}), (({==}, ({==}, Unit{})), ({==}, ({==}, ({==}, Unit{})))))))

def two.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown(), Fr.Pieces(1n, At(2n), Piece()), Two()}):
  Cl.fresh.fine(Tune.layout(), Slack(), Nil{}, Shown(), Nil{}, Fr.Pieces(1n, At(2n), Piece()), One(), 2n, Words(), At(1n), Piece(), Nt.Wd.num{0n}, one.fine(), {==}, {==}, {==},
    ({==}, (({==}, Unit{}), (({==}, Unit{}), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))

# four lanes at work
def three.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown(), Nil{}, Three()}):
  Cl.fresh.fine(Tune.layout(), Slack(), Nil{}, Shown(), Nil{}, Nil{}, Two(), 3n, Words(), At(2n), Piece(), Nt.Wd.num{0n}, two.fine(), {==}, {==}, {==}, ({==}, (({==}, Unit{}), (Unit{}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))

# The lane 1 at work
# ------------------
#
# It has two cells of 5 words in its nursery and one of 4 in its old space. It shows them with a record of 6 words, takes another nursery, and is cancelled then.

def Lane.start() -> Nat:
  Nat.add(U32.to_nat(1024), At(0n))

def Lane.old() -> Nat:
  Nat.add(Words(), Lane.start())

def Lane.lim() -> Nat:
  Nat.sub(Lane.old(), 64n)

def Lane.end() -> Nat:
  Nat.add(Piece(), At(0n))

def Busy() -> S.Space:
  S.Space{Lane.start(), Lane.lim(), Lane.start(), Lane.old(), Gc.Regs{Nat.add(10n, Lane.start()), Lane.lim(), Nt.Wd.adr{Lane.old()}, Nt.Wd.adr{Lane.end()}, Nat.add(4n, Lane.old()), Lane.end(), Lane.end(), Nt.Wd.num{0n}},
    S.Lay{[Gc.Spot{Nat.add(5n, Lane.start()), 5n}, Gc.Spot{Lane.start(), 5n}], [Gc.Spot{Lane.old(), 4n}]}}

def Works() -> List<&2, S.Lane>:
  [S.Lane{0n, Root()}, S.Lane{1n, Busy()}, S.Lane{2n, Mem(1n)}, S.Lane{3n, Mem(2n)}]

def works.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown(), Nil{}, Works()}):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}),
    (({==}, Inl{({==}, (({==}, ({==}, ({==}, ({==}, {==})))), ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}),
    (({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), (({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{})))), (({==}, (({==}, Unit{}), (Unit{}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))), {==}))

def Rec() -> List<&2, Gc.Spot>:
  [Gc.Spot{Nat.add(10n, Lane.start()), 6n}]

def Hp() -> Nat:
  Nat.add(16n, Lane.start())

def Done() -> List<&2, S.Lane>:
  P.Lanes.put(Works(), 1n, Sh.Space.empty(Slack(), Hp(), Lane.lim(), Lane.start(), Nat.add(4n, Lane.old()), Lane.end(), Nt.Wd.num{0n}))

def Shown.more() -> List<&2, Gc.Spot>:
  H.Show.of(S.Lay{[Gc.Spot{Nat.add(5n, Lane.start()), 5n}, Gc.Spot{Lane.start(), 5n}], [Gc.Spot{Lane.old(), 4n}]}, Shown())

def shows.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown.more(), Rec(), Done()}):
  Sh.show.small(Tune.layout(), Slack(), Nil{}, Shown(), Nil{}, Works(), 1n, Lane.start(), Lane.lim(), Lane.start(), Lane.old(), Nat.add(10n, Lane.start()), Nt.Wd.adr{Lane.old()}, Nt.Wd.adr{Lane.end()}, Nat.add(4n, Lane.old()), Lane.end(), Lane.end(), Nt.Wd.num{0n},
    [Gc.Spot{Nat.add(5n, Lane.start()), 5n}, Gc.Spot{Lane.start(), 5n}], [Gc.Spot{Lane.old(), 4n}], Hp(), Rec(), {==}, works.fine(), {==}, ({==}, ({==}, ({==}, ({==}, {==})))), ({==}, ({==}, {==})), {==}, ({==}, ({==}, {==})), {==}, ({==}, (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, Unit{}), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))), ((Inl{{==}}, (Inl{{==}}, Unit{})), ((Inl{{==}}, Unit{}), (Unit{}, Unit{}))))

# another nursery, of 8192 words
def Again() -> S.Space:
  Sh.Space.empty(Slack(), Nat.add(4n, Lane.old()), Nat.sub(Nat.add(Page(), Nat.add(4n, Lane.old())), Rt.Layout.spare(Tune.layout())), Lane.start(), Nat.add(Page(), Nat.add(4n, Lane.old())), Lane.end(), Nt.Wd.num{0n})

def again.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown.more(), Rec(), P.Lanes.put(Done(), 1n, Again())}):
  Fr.next.fine(Tune.layout(), Slack(), Nil{}, Shown.more(), Rec(), Done(), 1n, Hp(), Lane.lim(), Lane.start(), Nat.add(4n, Lane.old()), Lane.end(), Nt.Wd.num{0n}, Page(), {==}, shows.fine(), {==}, {==}, ({==}, (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, Unit{}), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))

# Clean, from any hp, from, to and top: here those of the state before
def clean.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown(), Nil{}, P.Lanes.put(Works(), 1n, Sh.Space.empty(Slack(), Lane.start(), Lane.lim(), Lane.start(), Lane.old(), Lane.end(), Nt.Wd.num{0n}))}):
  Cl.clean.fine(Tune.layout(), Slack(), Nil{}, Shown(), Nil{}, Works(), 1n, Lane.start(), Lane.lim(), Lane.start(), Lane.old(), Nat.add(10n, Lane.start()), Lane.lim(), Nt.Wd.adr{Lane.old()}, Nt.Wd.adr{Lane.end()}, Nat.add(4n, Lane.old()), Lane.end(), Lane.end(), Nt.Wd.num{0n}, Nt.Wd.num{0n},
    S.Lay{[Gc.Spot{Nat.add(5n, Lane.start()), 5n}, Gc.Spot{Lane.start(), 5n}], [Gc.Spot{Lane.old(), 4n}]}, {==}, works.fine(), {==}, {==}, {==}, ({==}, (({==}, Unit{}), (Unit{}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))

# Pieces.start: one lane, whose old space goes on at the word 264168 behind the 1000 words that it has shown
# ----------------------------------------------------------------------------------------------------------

def Alone() -> S.Space:
  Sh.Space.empty(Slack(), U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), U32.to_nat(264168), U32.to_nat(270336), Nt.Wd.num{0n})

def alone.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, Shown(), Nil{}, [S.Lane{0n, Alone()}]}):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (({==}, Unit{}), (Unit{}, Unit{}))), {==}))

# it comes to the state that this file starts with
def pieces.fine() -> S.Cells.fine(Tune.layout(), Start()):
  Fr.pieces.fine(Tune.layout(), Slack(), Nil{}, Shown(), Nil{}, [S.Lane{0n, Alone()}], 0n, U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), U32.to_nat(264168), U32.to_nat(270336), Nt.Wd.num{0n}, 3n, Pieces.at(), Piece(), U32.to_nat(786432),
    {==}, alone.fine(), (({==}, Unit{}), (Unit{}, Unit{})), ({==}, Unit{}), ({==}, Unit{}), {==}, {==}, {==}, ({==}, (({==}, Unit{}), (({==}, ({==}, ({==}, Unit{}))), Unit{}))))

# What a word holds
# -----------------
#
# A small memory: a pair of two numbers at the word 7, in a nursery, and one at the word 5 that is shown, which the first one points to.

def Small.ptr(+a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, True{}, a, False{}}

def Small() -> H.Mem():
  [Nt.Wd.num{0n}, Nt.Wd.raw{Nil{}}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.nat{1n}, Nt.Wd.nat{2n}, Nt.Wd.nat{3n}, Small.ptr(5n)]

def Small.pair(x: Gc.Tree, y: Gc.Tree) -> Gc.Tree:
  Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, True{}, Gc.Tree.con{x, Gc.Tree.con{y, Gc.Tree.nil{}}}}

def Small.tree() -> Gc.Tree:
  Small.pair(Gc.Tree.leaf{Nt.Wd.nat{3n}}, Small.pair(Gc.Tree.leaf{Nt.Wd.nat{1n}}, Gc.Tree.leaf{Nt.Wd.nat{2n}}))

def Small.lay() -> S.Lay:
  S.Lay{[Gc.Spot{7n, 2n}], Nil{}}

def small.holds() -> S.Holds(Small(), Small.lay(), [Gc.Spot{5n, 2n}], Small.tree(), Small.ptr(7n)):
  Inl{({==}, ({==}, ({==}, ({==}, Inl{(Inl{({==}, {==})}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inl{(Inl{({==}, {==})}, ({==}, (({==}, {==}), (({==}, {==}), Unit{}))))}}})))), Unit{})))}))))}

# the word 4 is in no cell: another one there changes nothing
def small.keep() -> S.Holds(Nt.Wds.set(Small(), 4n, Nt.Wd.nat{9n}), Small.lay(), [Gc.Spot{5n, 2n}], Small.tree(), Small.ptr(7n)):
  H.keep(Small(), Small.lay(), [Gc.Spot{5n, 2n}], Nt.Wds.set(Small(), 4n, Nt.Wd.nat{9n}), Small.lay(), [Gc.Spot{5n, 2n}], Small.tree(), Small.ptr(7n), ((({==}, Unit{}), (Unit{}, ((Nil{}, {==}), ((Nil{}, {==}), {==})))), (({==}, Unit{}), (Nil{}, {==}))), Inl{{==}}, small.holds())

# both cells are shown
def small.show() -> S.Holds(Small(), S.Lay{Nil{}, Nil{}}, [Gc.Spot{7n, 2n}, Gc.Spot{5n, 2n}], Small.tree(), Small.ptr(7n)):
  H.show(Small(), Small.lay(), [Gc.Spot{5n, 2n}], Small.tree(), Small.ptr(7n), {==}, ({==}, (({==}, ({==}, Unit{})), Unit{})), small.holds())

# the lane 2 of the four writes the first word of its nursery: the lane 1 holds what it held, in any memory
def writes.keep(+m: H.Mem(), +w: Nt.Wd) -> H.Keeps(m, S.Space.lay(Busy()), Shown(), Nt.Wds.set(m, Nat.add(U32.to_nat(1024), At(1n)), w), S.Space.lay(Busy()), Shown()):
  Ap.others(Tune.layout(), Busy(), m, Nt.Wds.set(m, Nat.add(U32.to_nat(1024), At(1n)), w), Shown(), Shown(), S.Space.spans(Tune.layout(), Mem(1n)), ({==}, Inl{({==}, (({==}, ({==}, ({==}, ({==}, {==})))), ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}), ((Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))), ((Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))), ((Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))), Unit{}))),
    ((Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))), Unit{}), (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))), (Nil{}, {==}), Ap.wrote.one(m, Nat.add(U32.to_nat(1024), At(1n)), w, S.Space.spans(Tune.layout(), Mem(1n)), Inr{Inl{({==}, {==})}}))

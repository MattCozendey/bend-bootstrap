import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./lets.bend as L
import ./places.bend as P
import ./finds.bend as Fs
import ./questions.bend as Q
import ./begins.bend as Be

# One board on which all premises of the statements hold
# ======================================================
#
# Four lanes, frames of 16 words, the epoch 7, and the bank 1. The lane 0 has two offers, the lane 1 works, the lanes 2 and 3 are free.
# Each premise is a computation on these words, so none of the statements is empty.

def Xs() -> Data:
  List<&2, U32>

def Two() -> Nat:
  16n

# 7 * 2^16, and: two offers; nothing; free; free
def Words() -> Xs():
  [458760, 458752, 458753, 458753]

type Put is Data:
  Put{l: Nat, i: Nat, x: U32}

def Puts(ps: List<&2, Put>, t: Tr.Tree<Word(32n)>) -> Tr.Tree<Word(32n)>:
  match ps:
    case Nil{}:
      t
    case Con{Put{+l, +i, x}, rest}:
      Tr.Tree.set(Word(32n), Puts(rest, t), P.At(l, Two(), i), Me.Word.of(x))

# control: the epoch and the board of each lane, and how many lanes the last dispatch had
def Control() -> Mm.Buffer:
  Mm.Buffer{4096, Puts([Put{0n, 47n, 7}, Put{1n, 47n, 7}, Put{2n, 47n, 7}, Put{3n, 47n, 7}, Put{0n, 114n, 458760}, Put{1n, 114n, 458752}, Put{2n, 114n, 458753}, Put{3n, 114n, 458753}, Put{0n, 83n, 4}], Tr.Tree.none{}), Tr.Tree.none{}}

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Control())}

# the variables of the lane l before it reads the board
def Before(+l: Nat) -> Xs():
  L.Puts([L.Known{G.Me(), Gr.U(l)}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(Two())))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(Two()))}, L.Known{Ma.Two(), 16}, L.Known{G.Bank(), 1}, L.Known{Ma.Run(), 1}, L.Known{G.Vars(), 4}], Sr.Zeros(90n))

# and after it: how many lanes count, and the bits of the four lanes. The first lane has two offers from its entry 1 on
def After(+l: Nat) -> Xs():
  L.Puts([L.Known{G.J(), 4}, L.Known{G.FL(), 12}, L.Known{G.OL(), 0}, L.Known{G.PL(), 1}, L.Known{G.QL(), 0}, L.Known{G.Fc(), 1}], Before(l))

def shown() -> Bt.Shown(Words(), 0n, Memory(), Two(), True{}, 7):
  ((458760, ({==}, {==})), ((458752, ({==}, {==})), ((458753, ({==}, {==})), ((458753, ({==}, {==})), Unit{}))))

def knows.before() -> Bt.Knows(Before(3n), Memory(), Two(), 3n, True{}, 7):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))

def knows.after(l: Nat, h: Li.Le(1n+l, 4n)) -> Bt.Knows(After(l), Memory(), Two(), l, True{}, 7):
  match l:
    case 0n:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case 1n:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case 2n:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case 3n:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case 4n+(+p):
      K.ff(Bt.Knows(After(4n+p), Memory(), Two(), 4n+p, True{}, 7), h)

def read(l: Nat, h: Li.Le(1n+l, 4n)) -> Bt.Board.read(After(l), Words()):
  match l:
    case 0n:
      ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==})))))
    case 1n:
      ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==})))))
    case 2n:
      ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==})))))
    case 3n:
      ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==})))))
    case 4n+(+p):
      K.ff(Bt.Board.read(After(4n+p), Words()), h)

# The assignment: the lane 2 takes the offer 0 of the lane 0, and the lane 3 the offer 1. The lane 0 gives two
def takes.first() -> A.Takes(Words(), 2n, 0n, 0n):
  ({==}, ({==}, {==}))

def takes.second() -> A.Takes(Words(), 3n, 0n, 1n):
  ({==}, ({==}, {==}))

def gives.two() -> {A.Gives(Words(), 0n) == 2n : Nat}:
  {==}

# Begins, Asks and Finds for the lane 3
def begins.last() -> Sigma<Xs(), ws => {Me.Code.run(G.Group.slice(G.Board.begin()), 3, 0, 0, Before(3n), Memory()) == Some{Me.St{ws, Memory()}} : Maybe<&2, Me.St>} & Bt.Cleared(ws) & Bt.Vars.has(ws, G.J(), 4) &
    Bt.Vars.but(Con{G.J(), Bt.Read.vars()}, Before(3n), ws)>:
  Be.begins()(Before(3n))(Memory())(Two())(3n)(True{})(7)(4n)(4n)({==})({==})(knows.before())({==})({==})({==})

def asks.last() -> {Me.Exp.eval(G.Bits.mine(G.V(G.FL()), G.V(G.FH())), 3, After(3n), Memory()) == Some{1} : Maybe<&2, U32>} & {Me.Exp.eval(G.Bits.before(G.V(G.FL()), G.V(G.FH())), 3, After(3n), Memory()) == Some{1} : Maybe<&2, U32>} &
    {Me.Exp.eval(G.Offers.all(), 3, After(3n), Memory()) == Some{2} : Maybe<&2, U32>}:
  Q.asks()(After(3n))(Memory())(Two())(3n)(True{})(7)(Words())({==})({==})(knows.after(3n, {==}))(read(3n, {==}))

def Ready() -> Xs():
  L.Puts([L.Known{G.T2(), 1}], After(3n))

def finds.last() -> Fs.Done(3, 3n, Ready(), Memory(), Words()):
  Fs.finds()(Ready())(Memory())(Two())(3n)(True{})(7)(Words())({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))(({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==}))))))({==})({==})({==})

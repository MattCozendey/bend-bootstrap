import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./assign.bend as A
import ./board_text.bend as Bt
import ./banks_text.bend as T

# The banks in the middle of a dispatch
# =====================================
#
# The lanes of a dispatch have their turns one after the other. This is Banks.now of ../../Build/proofs/lanes_now.bend, said of the words of control.

# whether the lane l reads the bank 1 in the next dispatch, after the first o lanes of w. r: the bank of the next dispatch. A lane that had its turn has turned its
# parity, and the first lane counts for those that are away. Each other lane still finds the bank of this dispatch
def Next(+r: Bool, +o: Nat, +w: Nat, +l: Nat) -> Bool:
  Bool.pick(Bool, Nat.is_le(1n, o) && (Nat.is_lt(l, o) || Nat.is_le(w, l)), r, Bool.not(r))

def Nexts(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: Bool, +o: Nat, +w: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2(T.Bank.of(bs, two, Next(r, o, w, 1n+p), 1n+p), Nexts(p, bs, two, r, o, w))

def Now(+bs: Mm.Buffers, +two: Nat, +r: Bool, +o: Nat, +w: Nat) -> Data:
  K.P2(Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(Next(r, o, w, 0n))), Nexts(63n, bs, two, r, o, w))

# what the turn of the lane o does to these words: only it turns its parity
def Own.turned(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +o: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2(T.Turned(Nat.is_eq(p, o), bs, cs, two, p, 48n), Own.turned(p, bs, cs, two, o))

# and the first lane turns those of the classes that are away
def Classes.turned(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +o: Nat, +w: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2(T.Turned(Nat.is_eq(o, 0n) && Nat.is_le(w, T.Pow(p)), bs, cs, two, 0n, Nat.add(90n, p)), Classes.turned(p, bs, cs, two, o, w))

def Took(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +o: Nat, +w: Nat) -> Data:
  K.P2(Own.turned(64n, bs, cs, two, o), Classes.turned(6n, bs, cs, two, o, w))

# before the first lane all read the bank of this dispatch, each turn keeps Now, and after the last one all read the other bank
def Begins() -> Type:
  @+bs: Mm.Buffers -> @+two: Nat -> @+r: Bool -> @+w: Nat -> T.Banks.fine(bs, two, Bool.not(r)) -> Now(bs, two, r, 0n, w)

def Steps() -> Type:
  @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+two: Nat -> @+c: Nat -> @+r: Bool -> @+o: Nat -> A.Yes(Nat.is_le(c, 6n)) -> A.Yes(Nat.is_lt(o, T.Pow(c))) -> Now(bs, two, r, o, T.Pow(c)) -> Took(bs, cs, two, o, T.Pow(c)) -> Now(cs, two, r, 1n+o, T.Pow(c))

def Ends() -> Type:
  @+bs: Mm.Buffers -> @+two: Nat -> @+c: Nat -> @+r: Bool -> Now(bs, two, r, T.Pow(c), T.Pow(c)) -> T.Banks.fine(bs, two, r)

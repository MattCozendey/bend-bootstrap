import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ./board_text.bend as Bt

# The word that one lane shows
# ============================

def Xs() -> Data:
  List<&2, U32>

def Word.at(+xs: Xs(), +m: Nat, +i: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32) -> Type:
  Sigma<U32, w => Bt.Slot.is(bs, two, Nat.add(m, i), Bt.Place(b, 0n), w) & {Gr.Nth(i, xs) == Bt.Counted(w, e) : U32}>

def word.next(+xs: Xs(), +x: U32, +m: Nat, +i: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, h: Word.at(xs, 1n+m, i, bs, two, b, e)) -> Word.at(Con{x, xs}, m, 1n+i, bs, two, b, e):
  match h:
    case (+w, (s, c)):
      (w, ((%Equal.sym(Nat, Nat.add(m, 1n+i), 1n+Nat.add(m, i), K.add.succ(m, i)) : Bt.Slot.is(bs, two, _, Bt.Place(b, 0n), w); s), c))

def word.at(i: Nat, xs: Xs(), +m: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, h: Bt.Shown(xs, m, bs, two, b, e), g: Li.Le(1n+i, List.length(&2, U32, xs))) -> Word.at(xs, m, i, bs, two, b, e):
  match i xs h:
    case +i Nil{} _:
      K.ff(Word.at(Nil{}, m, i, bs, two, b, e), g)
    case 0n Con{+x, +rest} Tuple{(+w, (s, c)), _}:
      (w, ((%Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)) : Bt.Slot.is(bs, two, _, Bt.Place(b, 0n), w); s), c))
    case 1n+(+i) Con{+x, +rest} Tuple{_, more}:
      word.next(rest, x, m, i, bs, two, b, e, word.at(i, rest, 1n+m, bs, two, b, e, more, g))

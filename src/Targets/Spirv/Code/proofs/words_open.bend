# The words of an instruction, with their constants by the modes
# =============================================================
#
# Instrs.words takes the constants of an instruction, and the place of the next one, from its operands. Here is what they are by the modes of the
# operands, which know that place. The proofs about the words stand on this text.

import Base
import ../../../../Shared/proofs/half.bend as H
import ../../Machine/impl.bend as Ma
import ../impl.bend as Cd

def next.is(r: Cd.Ref, +at: U32) -> {Cd.At.next(r, at) == U32.add(at, Cd.Mode.size(Cd.Ref.mode(r, at))) : U32}:
  match r:
    case Cd.Ref.local{_}:
      Equal.sym(U32, U32.add(at, 0), at, H.u32.add.zero(at))
    case Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.cell{_, _}:
      Equal.sym(U32, U32.add(at, 0), at, H.u32.add.zero(at))
    case Cd.Ref.reg{_}:
      Equal.sym(U32, U32.add(at, 0), at, H.u32.add.zero(at))
    case Cd.Ref.any{}:
      Equal.sym(U32, U32.add(at, 0), at, H.u32.add.zero(at))

def push.is(x: Cd.Ref, y: Cd.Ref, +at: U32, +b: U32, +ks: List<&2, Cd.Word32>) ->
  {Cd.Ref.push(y, Cd.Ref.push(x, ks)) == List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, b), Nil{})), ks) : List<&2, Cd.Word32>}:
  match x y:
    case Cd.Ref.local{_} Cd.Ref.local{_}:
      {==}
    case Cd.Ref.local{_} Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.local{_} Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.local{_} Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.local{_} Cd.Ref.any{}:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.any{}:
      {==}
    case Cd.Ref.cell{_, _} Cd.Ref.local{_}:
      {==}
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.cell{_, _} Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.cell{_, _} Cd.Ref.any{}:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.local{_}:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.any{}:
      {==}
    case Cd.Ref.any{} Cd.Ref.local{_}:
      {==}
    case Cd.Ref.any{} Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.any{} Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.any{} Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{} Cd.Ref.any{}:
      {==}

# FACT: the words of an instruction and those after it
def words.open(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>) ->
  {Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks) == Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Cd.Instrs.words(rest, U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4), List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), ks))) : List<&2, Cd.Word32>}:
  %next.is(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))) : {Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks) == Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Cd.Instrs.words(rest, U32.sub(_, 4), List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), ks))) : List<&2, Cd.Word32>}
  %next.is(x, at) : {Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks) == Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, _), Ma.Op.number(o), e, d, Cd.Instrs.words(rest, U32.sub(Cd.At.next(y, _), 4), List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, _), Nil{})), ks))) : List<&2, Cd.Word32>}
  %push.is(x, y, at, Cd.At.next(x, at), ks) : {Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks) == Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, Cd.At.next(x, at)), Ma.Op.number(o), e, d, Cd.Instrs.words(rest, U32.sub(Cd.At.next(y, Cd.At.next(x, at)), 4), _)) : List<&2, Cd.Word32>}
  {==}

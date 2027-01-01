# The slots and the table of a row, after one more set
# =====================================================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../relocate.bend as Rl
import ./sets.bend as Se

def Slots() -> Data:
  Ed.Bodies.Tree()

def slot.twice(k: U32, +a: Maybe<&2, Cd.Body>, +b: Maybe<&2, Cd.Body>, +t: Slots()) -> {Ed.Bodies.set.u32(Ed.Bodies.set.u32(t, k, b), k, a) == Ed.Bodies.set.u32(t, k, a) : Slots()}:
  match k:
    case U32{+w}:
      Se.twice(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(x => y => Ed.Measure.join(x, y)), Nu.n32(), w, Ed.Slot.of(a), Ed.Slot.of(b), t)

def slot.swap(i: U32, j: U32, +a: Maybe<&2, Cd.Body>, +b: Maybe<&2, Cd.Body>, +t: Slots(), ne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {Ed.Bodies.set.u32(Ed.Bodies.set.u32(t, j, b), i, a) == Ed.Bodies.set.u32(Ed.Bodies.set.u32(t, i, a), j, b) : Slots()}:
  match i j:
    case U32{+v} U32{+w}:
      Se.swap(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(x => y => Ed.Measure.join(x, y)), Nu.n32(), v, w, Ed.Slot.of(a), Ed.Slot.of(b), t, ne)

def cell.twice(k: U32, +a: Rl.Cell, +b: Rl.Cell, +t: Rl.Table()) -> {Rl.Table.set.u32(Rl.Table.set.u32(t, k, b), k, a) == Rl.Table.set.u32(t, k, a) : Rl.Table()}:
  match k:
    case U32{+w}:
      Se.twice(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, Nu.n32(), w, a, b, t)

def cell.swap(i: U32, j: U32, +a: Rl.Cell, +b: Rl.Cell, +t: Rl.Table(), ne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {Rl.Table.set.u32(Rl.Table.set.u32(t, j, b), i, a) == Rl.Table.set.u32(Rl.Table.set.u32(t, i, a), j, b) : Rl.Table()}:
  match i j:
    case U32{+v} U32{+w}:
      Se.swap(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, Nu.n32(), v, w, a, b, t, ne)

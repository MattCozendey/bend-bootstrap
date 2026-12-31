# From the state of a lane to the walk of the link
# ================================================
#
# UNFINISHED. For Turns.law of ./lanes_turns.bend: what ../../Link/proofs/lane_start.bend asks of a slice comes from Stands. LEMMA stands, for the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rg
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/over.bend as Ov
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Ls
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_block.bend as Bl
import ./lanes_follow.bend as Fo
import ./lanes_turns.bend as Tu

def Words() -> Data:
  List<&2, Nt.Wd>

# Registers
# ---------

# the registers of Native, and behind them those of the lane
def words.app(as: Words(), +bs: Words(), +n: Lr.Nums, +v: Mm.Buffers, +b: U32, +i: Nat, h: St.Words(as, n, v, b, i), k: St.Words(bs, n, v, b, Nat.add(Nv.Wds.length(as), i))) -> St.Words(List.append(&2, Nt.Wd, as, bs), n, v, b, i):
  match as h:
    case Nil{} _:
      k
    case Con{+a, +rest} Tuple{x, y}:
      (x, words.app(rest, bs, n, v, b, 1n+i, y, (%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : St.Words(bs, n, v, b, _); k)))

def regs(r: Gc.Regs, +us: Words(), +n: Lr.Nums, +v: Mm.Buffers, h: St.Words(Gc.Regs.words(r), n, v, 0, 8n), k: St.Words(us, n, v, 0, 16n)) -> St.Words(List.append(&2, Nt.Wd, Gc.Regs.words(r), us), n, v, 0, 8n):
  match r h:
    case Gc.Regs{+a, +b, +c, +d, +e, +f, +g, +w} h:
      words.app(Gc.Regs.words(Gc.Regs{a, b, c, d, e, f, g, w}), us, n, v, 0, 8n, h, k)

def regs.fit(r: Gc.Regs, +us: Words(), +b: St.Blanks(4n, us), +l: Li.Le(Nv.Wds.length(us), 16n)) -> St.Regs(List.append(&2, Nt.Wd, Gc.Regs.words(r), us)):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      (l, b)

# The state of Native
# -------------------

# in the form of the link
def Regs(h: Gc.Regs, +us: Words()) -> Words():
  List.append(&2, Nt.Wd, Gc.Regs.words(h), us)

def holds(+n: Lr.Nums, +v: Mm.Buffers, +m: Words(), +r: Gc.Regs, +us: Words(), +p: Nat, +most: Nat, +ok: List<&2, Bool>, a: St.Words(Gc.Regs.words(r), n, v, 0, 8n), b: St.Words(us, n, v, 0, 16n), c: St.Words(m, n, v, 1, 0n), d: St.Counts(Lr.Nums.has_host(n), v, 1, Nu.n16(), p),
  e: St.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v)) -> St.Is(n, Nt.State{m, Regs(r, us), p, most, ok}, v):
  (regs(r, us, n, v, a, b), (c, (d, e)))

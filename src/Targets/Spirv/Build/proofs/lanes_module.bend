import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_start.bend as Sa
import ../../Machine/proofs/dispatch_size.bend as Dz
import ../../Machine/proofs/group_tree.bend as Gt
import ../../Machine/proofs/group_lanes.bend as Gl
import ../../Machine/proofs/group_starts.bend as Gs
import ../../Machine/proofs/group_counted.bend as Cn
import ../../Machine/proofs/took_need.bend as Nd
import ./lanes_main.bend as M

# What the host starts for the module of many lanes
# =================================================
#
# Started of ./lanes_x2_laws.bend: the lanes of a dispatch, their steps, and what the shader finds in the buffers.

# The lanes
# ---------

def go(c: Nat, +g: Nd.Weights, +en: Nd.Enough(g), +l: Nat, +words: Nat, +n: Nat, +size: U32, +turns: U32, +two: Nat, +k: Nat, +left: Nat, +bs: Mm.Buffers, +v: Cn.Given(Mm.Buffers.settle(bs), turns, two), +le: L.Le(Cn.Steps(g, turns), left), +e: Gs.Long(Mm.Buffers.settle(bs), size)) ->
  M.Module.go(c, l, Gs.Lanes(c, words, Gr.U(n), left, l), M.Disp{n, size, k}, Gl.Code(words), Cn.Bound(Cn.Steps(g, turns)), Mm.Buffers.settle(bs)):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (some => Cn.stands(g, en, words, Gr.U(n), left, l, size, turns, two, k, bs, v, le, e, some), (Cn.alone(g, en, words, Gr.U(n), left, l, size, turns, two, k, Mm.Buffers.settle(bs), v, le, e), go(p, g, en, 1n+l, words, n, size, turns, two, k, left, bs, v, le, e)))

# LEMMA: as starts of ./lanes_started.bend, and the steps are enough for each number of turns
def starts(+g: Nd.Weights, +en: Nd.Enough(g), +words: Nat, +n: Nat, +size: U32, +turns: U32, +two: Nat, +k: Nat, +left: Nat, +bs: Mm.Buffers, +v: Cn.Given(Mm.Buffers.settle(bs), turns, two), +le: L.Le(Cn.Steps(g, turns), left), +small: {N.fits(30n, U32.to_nat(size)) == True{} : Bool}, +s: {W.Size(Mm.Buffers.settle(bs), 0) == Some{size} : Maybe<&2, U32>}) ->
  M.Starts(M.Disp{n, size, k}, Gs.Lanes(n, words, Gr.U(n), left, 0n), Gl.Code(words), Cn.Bound(Cn.Steps(g, turns)), Mm.Buffers.settle(bs)):
  go(n, g, en, 0n, words, n, size, turns, two, k, left, bs, v, le, Dz.size(Mm.Buffers.settle(bs), size, small, s))


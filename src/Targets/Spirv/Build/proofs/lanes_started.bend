import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_start.bend as Sa
import ../../Machine/proofs/dispatch_size.bend as Dz
import ../../Machine/proofs/group_tree.bend as Gt
import ../../Machine/proofs/group_lanes.bend as Gl
import ../../Machine/proofs/group_starts.bend as Gs
import ./lanes_main.bend as M

# How a dispatch of the lane machine starts in the model
# ======================================================
#
# Starts of ./lanes_main.bend holds for the lanes that the model makes from the module, whatever is in the buffers.

def go(c: Nat, +l: Nat, +words: Nat, +n: Nat, +size: U32, +k: Nat, +left: Nat, +bs: Mm.Buffers, +le: L.Le(Gl.Cost(k), left), +e: Gs.Long(Mm.Buffers.settle(bs), size)) ->
  M.Module.go(c, l, Gs.Lanes(c, words, Gr.U(n), left, l), M.Disp{n, size, k}, Gl.Code(words), Gl.Bound(k), Mm.Buffers.settle(bs)):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (some => Gs.stands(words, Gr.U(n), left, l, size, k, bs, le, e, some), (Gs.alone(words, Gr.U(n), left, l, size, k, Mm.Buffers.settle(bs), le, e), go(p, 1n+l, words, n, size, k, left, bs, le, e)))

# LEMMA: small: control has fewer than 2^30 words. left: how many steps a lane may take, but for its first ones
def starts(+words: Nat, +n: Nat, +size: U32, +k: Nat, +left: Nat, +bs: Mm.Buffers, +le: L.Le(Gl.Cost(k), left), +small: {N.fits(30n, U32.to_nat(size)) == True{} : Bool}, +s: {W.Size(Mm.Buffers.settle(bs), 0) == Some{size} : Maybe<&2, U32>}) ->
  M.Starts(M.Disp{n, size, k}, Gs.Lanes(n, words, Gr.U(n), left, 0n), Gl.Code(words), Gl.Bound(k), Mm.Buffers.settle(bs)):
  go(n, 0n, words, n, size, k, left, bs, le, Dz.size(Mm.Buffers.settle(bs), size, small, s))

# LEMMA: and these are the lanes that the model makes, for the module that the words of the lane machine decode to (../../Machine/proofs/group_tree.bend)
def made(+words: Nat, +n: Nat, +left: Nat, +fits: {N.fits(Nu.n32(), n) == True{} : Bool}) ->
  {Ds.Lanes.new(n, 0, Gt.Module(words), Gl.Code(words), Gs.Groups(Gr.U(n)), Gs.Turns(left)) == Some{Gs.Lanes(n, words, Gr.U(n), left, 0n)} : Maybe<&2, Od.Lanes()>}:
  Gs.started(n, words, Gr.U(n), left, 0n, (%Equal.sym(Nat, U32.to_nat(Gr.U(n)), n, N.fits.eq(Nu.n32(), n, fits)) : L.Le(n, _); K.le.refl(n)))

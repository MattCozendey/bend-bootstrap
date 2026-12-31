# lanes: the first lane goes back, in the words of the loop
# =========================================================
#
# Turn.law(Deed.again{}) of lanes_lane.bend, up to what the state says of the other lanes: one pass, after it the loop stops, the lane has its variables (Known), and when it saves its words, the program is at the call of its checkpoint, with one
# lane (N.Root.back; Goes.law says N.Root.aside, which has more). Goes.law of lanes_home_goes.bend says of the checkpoint what has to be there before.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/refs.bend as Rf
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_home_arrays.bend as Aw
import ./lanes_home_cells.bend as Ce
import ./lanes_home_frame.bend as Fw
import ./lanes_home_heap.bend as Hh
import ./lanes_home_keep.bend as Ke
import ./lanes_home_proof.bend as Hp2
import ./lanes_home_regs.bend as Rg
import ./lanes_home_state.bend as St2
import ./lanes_home_view.bend as Vw
import ./lanes_loads_proof.bend as Lp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_boots.bend as Bo
import ./lanes_home_goes_proof.bend as Gp
import ./lanes_home_known.bend as Kn
import ./lanes_home_pass.bend as Ps
import ./lanes_lane.bend as La
import ./lanes_main.bend as M

def Head(+vs0: List<&2, U32>, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Vars.has(vs0, G.Stage(), 0), S.Vars.has(vs0, Ma.Run(), 1)), Gc.And({T.Code(La.Fetch.code(), 0, vs0, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, Gc.And(S.Vars.has(vs, Ma.Code(), 70), Gc.And(S.Vars.has(vs, G.Me(), 0), S.Vars.has(vs, Ma.PD(), 5)))))

# what the pass, the test of the loop and the save give. cs: after the pass, ds: after the save
def Ran(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +bs0: Mm.Buffers, +flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +vs0: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Gc.And(La.Passes(1n, 0, Me.St{vs0, bs}, Me.St{Kn.Vars(flat, vs, bs, two, z, le), cs}), Gc.And(La.Stopped(0, Me.St{Kn.Vars(flat, vs, bs, two, z, le), cs}), Gc.And(Gc.And(La.Known(La.Here{t, d, 0n, w0, most, a0, j, bs0}, Me.St{Kn.Vars(flat, vs, bs, two, z, le), cs}), La.Stays(La.Lo.code(0n), 0, Me.St{Kn.Vars(flat, vs, bs, two, z, le), cs})), {La.Does(La.Save.code(), 0, Me.St{Kn.Vars(flat, vs, bs, two, z, le), cs}) == Some{Me.St{Kn.Vars(flat, vs, bs, two, z, le), ds}} : Maybe<&2, Me.St>})))

def saves(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, r: Hk.Runs(flat, vs, bs, two, 0, tb, k, z, le, cs, ds)) -> {La.Does(La.Save.code(), 0, Me.St{Kn.Vars(flat, vs, bs, two, z, le), cs}) == Some{Me.St{Kn.Vars(flat, vs, bs, two, z, le), ds}} : Maybe<&2, Me.St>}:
  match r:
    case (_, b):
      b

def ready.room(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le)) -> L.Room(vs):
  match h:
    case (_, (_, (_, (_, (r, _))))):
      r

# LEMMA ran
def ran(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +bs0: Mm.Buffers, +flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +vs0: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, +r0: L.Room(vs0), a: Head(vs0, vs, bs), +y: {U32.is_ne(Hk.link(bs, two, G.At.ground()), 0) == True{} : Bool}, +h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, 0, tb, k, z, le, cs, ds), k0: La.Known(La.Here{t, d, 0n, w0, most, a0, j, bs0}, Me.St{vs0, bs})) -> Ran(t, d, w0, most, a0, j, bs0, flat, vs, bs, two, tb, k, z, le, vs0, cs, ds):
  match a:
    case ((+st, +ru), (+hf, (+hc, (+me, +pd)))):
      +mt = {Kn.mid(flat, vs, bs, two, 0, tb, k, z, le, 0, 2, cs, ds, {==}, Hq.missed(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), Kn.Rs(two), 0, 0n, 2, Hk.ready.fine(flat, vs, bs, two, 0, tb, k, z, le, h), {==}, {==}), h, r) : Kn.Mid(bs, two, cs, 0, 2)}
      ((Me.St{Kn.Vars(flat, vs, bs, two, z, le), cs}, (((1, (ru, {==})), Ps.pass(flat, vs, bs, two, tb, k, z, le, vs0, cs, ds, st, hf, hc, me, pd, y, h, r)), {==})),
        (Kn.set.of(flat, vs, bs, two, tb, k, z, le, cs, Ma.V(Ma.Run()), A.Num{0}, h, Kn.mid.all(bs, two, cs, 0, 2, mt), Ps.run.zero(flat, U32.is_ne(le, 0), Hk.Olds.of(bs, two), two, z, le, Kn.Tops(bs, two))),
          ((Kn.known(t, d, w0, most, a0, j, bs0, flat, vs, bs, two, tb, k, z, le, vs0, cs, ds, r0, hf, h, r, k0), {==}), saves(flat, vs, bs, two, tb, k, z, le, cs, ds, r))))

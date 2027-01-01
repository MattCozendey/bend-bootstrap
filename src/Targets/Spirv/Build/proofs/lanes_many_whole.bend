# The cells of the module of many lanes may be half moved
# =======================================================
#
# For Done.law. ./lanes_done_whole.bend says of the way in the module of one lane that no scan is open. In the module of many lanes the way has turns in bulk, and nothing is asked here: the files lanes_many_* are those of lanes_done_* with this one

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_host.bend as Bh
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lane_group.bend as Lg
import ./lanes_solo_turn.bend as Ot
import ./lanes_done_turned.bend as Td

def Whole(+m: Mm.Buffers, +two: Nat) -> Data:
  Unit

def none(+m: Mm.Buffers, +two: Nat, h: N.Scan.none(m, two)) -> Whole(m, two):
  Unit{}

# LEMMA
def turn(+two: Nat, +i: U32, +more: Bool, +last: Bool, +r: Ck.Rule, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), +f: Ac.Fits(two), +rn: B.Runs(vs, two, d, i), +says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), +lk: Wy.Looks(Tr.Act.turn{}, two, d, m), st: Tr.Step(Tr.Act.turn{}, two, d, m, d1, m2, gs), h: Whole(m, two)) -> Whole(m2, two):
  Unit{}

# LEMMA
def host(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, p: N.Break.puts(m, w, two), h: Whole(m, two)) -> Whole(w, two):
  Unit{}

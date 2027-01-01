# The kinds calls and notes have jumps that are not sure
# =====================================================
#
# L.Deed.of gives these kinds to each marked jump, and Marked of ../../Machine/group.bend marks a jump with no mark of its own too: when Join, Late, Due or Soon is not 0, or when the frame has the flag of a fork. The jumps of a def and of the runtime to a
# function of the runtime have no mark of their own (Op.to of ../group.bend). So N.Sure is 0 behind them.
#
# FACTs, closed: a jump_two with the code 64, at the depth 1.
#   calls   to the collector, with the header of the function as its last word (the high half is 1920, which is no frame). Wish is 2, so Due is not 0. The lane stays in its call
#   notes   to Rt.eval, with a frame that is a fork as its last word. This is the next call, which gives no value

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ./lanes_jumps_real.bend as Jr
import ./lanes_lane.bend as L
import ./lanes_now.bend as N

def Full.vars() -> List<&2, U32>:
  Jr.Vars([Le.Known{G.Rel(), Jr.Rel()}, Le.Known{G.Wish(), 2}, Le.Known{Ma.Left(), 5}, Le.Known{Ma.Sp(), 1}, Le.Known{Ma.Fp(), 8}, Le.Known{Ma.Code(), 64}, Le.Known{Ma.PD(), 500}, Le.Known{Ma.XL(), 3}, Le.Known{Ma.YL(), 300}, Le.Known{Ma.YHi(), 1920}])

def Full() -> Me.St:
  Me.St{Full.vars(), Jr.Buffers(Nil{}, Nil{})}

def calls() -> {L.Deed.op(1, Full()) == L.Deed.calls{} : L.Deed}:
  {==}

def calls.unsure() -> {Me.Exp.eval(N.Sure(), 0, Full.vars(), Jr.Buffers(Nil{}, Nil{})) == Some{0} : Maybe<&2, U32>}:
  {==}

def Eval.vars() -> List<&2, U32>:
  Jr.Vars([Le.Known{G.Rel(), Jr.Rel()}, Le.Known{Ma.Left(), 5}, Le.Known{Ma.Sp(), 1}, Le.Known{Ma.Fp(), 8}, Le.Known{Ma.Code(), 64}, Le.Known{Ma.PD(), 500}, Le.Known{Ma.XL(), 800}, Le.Known{Ma.YL(), 8240}, Le.Known{Ma.YHi(), 1536}])

def Eval.buffers() -> Mm.Buffers:
  Jr.Buffers(Nil{}, [Jr.Spot{2060, 700}, Jr.Spot{2061, 1}])

def notes() -> {L.Deed.op(1, Me.St{Eval.vars(), Eval.buffers()}) == L.Deed.notes{} : L.Deed}:
  {==}

def notes.unsure() -> {Me.Exp.eval(N.Sure(), 0, Eval.vars(), Eval.buffers()) == Some{0} : Maybe<&2, U32>}:
  {==}

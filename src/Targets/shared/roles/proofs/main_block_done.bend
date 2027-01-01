# Main.block.law, with no premise
# ===============================
#
# FACT wasm, spirv: Main.block.law of steps.bend, from main_block.bend, the proof of Safe.law in run_safe.bend, and that of Turns.live in turns_live.bend.

import Base
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ./main_block.bend as Mb
import ./run_safe.bend as Rs
import ./steps.bend as Sb
import ./turns_live.bend as Tl

def wasm() -> Sb.Main.block.law(~Tune.layout(), ~Tune.limits(), ~(r => Mb.Most(r))):
  Mb.wasm((Rs.wasm(), (Rs.wasm(), (Rs.wasm(), Unit{}))), Tl.wasm.turns(False{}))

def spirv() -> Sb.Main.block.law(~Stu.layout(), ~Stu.limits(), ~(r => Mb.Most(r))):
  Mb.spirv((Rs.spirv(), (Rs.spirv(), (Rs.spirv(), Unit{}))), Tl.spirv.turns(False{}))

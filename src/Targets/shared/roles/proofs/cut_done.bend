# Cut.law, with no premise
# ========================
#
# FACT wasm, spirv: Cut.law of steps.bend, from cut_law.bend and the proof of Safe.law in run_safe.bend.

import Base
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ./cut_law.bend as L
import ./cut_step.bend as Cs
import ./run_safe.bend as Rs
import ./steps.bend as Sb

def wasm() -> Sb.Cut.law(~Tune.layout(), ~Tune.limits(), ~(r => Cs.Big(r))):
  L.wasm((Rs.wasm(), (Rs.wasm(), (Rs.wasm(), Rs.wasm()))))

def spirv() -> Sb.Cut.law(~Stu.layout(), ~Stu.limits(), ~(r => Cs.Big(r))):
  L.spirv((Rs.spirv(), (Rs.spirv(), (Rs.spirv(), Rs.spirv()))))

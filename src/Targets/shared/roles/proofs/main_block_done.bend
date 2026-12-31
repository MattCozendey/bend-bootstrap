# Main.block.law, from what is said of an offer
# =============================================
#
# FACT wasm, spirv: Main.block.law of steps.bend, from main_block.bend and the proof of Safe.law in run_safe.bend.

import Base
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ./main_block.bend as Mb
import ./run_safe.bend as Rs
import ./steps.bend as Sb

def wasm(offer: Mb.Offer.law(~Tune.layout(), ~Tune.limits())) -> Sb.Main.block.law(~Tune.layout(), ~Tune.limits(), ~(r => Mb.Most(r))):
  Mb.wasm((Rs.wasm(), (Rs.wasm(), (Rs.wasm(), Unit{}))), offer)

def spirv(offer: Mb.Offer.law(~Stu.layout(), ~Stu.limits())) -> Sb.Main.block.law(~Stu.layout(), ~Stu.limits(), ~(r => Mb.Most(r))):
  Mb.spirv((Rs.spirv(), (Rs.spirv(), (Rs.spirv(), Unit{}))), offer)

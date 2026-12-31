# The offer of a main, with the program of a book
# ===============================================
#
# FACT wasm, spirv: Offer.law of steps.bend, from Kinds.law alone (offer_right.bend with run_safe.bend).

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ./offer_right.bend as Or
import ./run_safe.bend as Rs
import ./steps.bend as St

def wasm(kinds: St.Kinds.law(~Tune.limits())) -> St.Offer.law(~Tune.layout(), ~Tune.limits(), ~(r => Or.Offer.count(r))):
  Or.wasm(kinds, Rs.wasm())

def spirv(kinds: St.Kinds.law(~Stu.limits())) -> St.Offer.law(~Stu.layout(), ~Stu.limits(), ~(r => Or.Offer.count(r))):
  Or.spirv(kinds, Rs.spirv())

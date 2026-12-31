# roles: the first stretch of a step of a helper is right
# =======================================================
#
# FACT wasm, spirv: Work.enter.law of steps.bend for both targets. Eh.Steps(r) steps are enough for each row.

import Base
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ./alloc_any.bend as Aa
import ./enter_helper.bend as Eh
import ./steps.bend as Sp

def alloc.any() -> Eh.Alloc.any():
  +y => +s => +k => +fs => +core => +b0 => +other => +m => +r => +g => +new => +old => +z => +ss => +sl => +b => +le => +heap => +spans => +pz => +flats => +hz => +t => +room => +q => +goal =>
    Aa.alloc(y, s, k, fs, core, b0, other, m, r, g, new, old, z, ss, sl, b, le, heap, spans, pz, flats, hz, t, room, q, goal)

def collect.any() -> Eh.Collect.any():
  +y => +s => +k => +fs => +core => +b0 => +other => +m => +r => +g => +new => +old => +z => +ss => +sl => +b => +le => +heap => +spans => +pz => +flats => +hz => +t => +room => +q =>
    Aa.collect(y, s, k, fs, core, b0, other, m, r, g, new, old, z, ss, sl, b, le, heap, spans, pz, flats, hz, t, room, q)

# FACT
def wasm() -> Sp.Work.enter.law(~Tune.layout(), ~Tune.limits(), ~(r => Eh.Steps(r))):
  Eh.wasm(alloc.any(), collect.any())

# FACT
def spirv() -> Sp.Work.enter.law(~Tus.layout(), ~Tus.limits(), ~(r => Eh.Steps(r))):
  Eh.spirv(alloc.any(), collect.any())

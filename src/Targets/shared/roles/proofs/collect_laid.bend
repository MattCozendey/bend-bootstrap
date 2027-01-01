# roles: the layouts of both targets have a place for the slots
# =============================================================

import Base
import ../../../Wasm/tuning.bend as W
import ../../../Spirv/tuning.bend as S
import ./collect_room.bend as Cr

def wasm() -> Cr.Laid(W.layout()):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def spirv() -> Cr.Laid(S.layout()):
  ({==}, ({==}, ({==}, ({==}, {==}))))

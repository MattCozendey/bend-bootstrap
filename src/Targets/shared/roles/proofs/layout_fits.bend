# roles: the layout of a role fits, for both targets
# ==================================================
#
# Layout.fits adds up the pages one by one, and with a parameter in scope the kernel does the inner sums again for each bit. These
# have none, and each sum goes one step on. valid_big.bend, fits.at gives them to a template.

import Base
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../Spirv/tuning.bend as S
import ../../../Wasm/tuning.bend as W
import ../slots.bend as Ss
import ./valid_big.bend as Bg

def wasm() -> V.T(Lm.Layout.fits(Ss.Layout.role(W.layout()))):
  Bg.fits(Ss.Layout.role(W.layout()), ({==}, ({==}, {==})), {==})

def spirv() -> V.T(Lm.Layout.fits(Ss.Layout.role(S.layout()))):
  Bg.fits(Ss.Layout.role(S.layout()), ({==}, ({==}, {==})), {==})

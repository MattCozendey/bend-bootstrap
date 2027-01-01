import Base
import ./spec.bend as D
import ./wasm.bend as Wd

# WASM corollary of edit_advances_revision. The old edit effect holds on the actual selected engine. Preserves both statements of Edit.Good.
law edit_advances_revision:
  D.Edit.advances(~Wd.Engine(), ~Wd.Server.step)

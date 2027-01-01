import Base
import ./spec.bend as D
import ./spirv.bend as Spd

# SPIR-V instance of edit_advances_revision. The same edit effect holds with the SPIR-V engine and its host. Covers state kept across edits.
law edit_advances_revision:
  D.Edit.advances(~Spd.Engine(), ~Spd.Server.step)

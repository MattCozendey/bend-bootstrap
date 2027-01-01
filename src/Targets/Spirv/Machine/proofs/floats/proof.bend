import Base
import ../../../../../Shared/f32.bend as F32
import ./law.bend as Lw
import ./add.bend as Ad
import ./mul.bend as Mu
import ./div.bend as Dv
import ./root.bend as Rt
import ./whole.bend as Wh
import ./convert.bend as Cv

# All nine float operations
# =========================

# LAW: every float operation of the machine matches Shared/f32.bend
def flo(f: F32.Flo) -> Lw.Law(f):
  match f:
    case F32.Flo.add{}:
      Ad.add()
    case F32.Flo.sub{}:
      Ad.sub()
    case F32.Flo.mul{}:
      Mu.mul()
    case F32.Flo.div{}:
      Dv.div()
    case F32.Flo.sqrt{}:
      Rt.sqrt()
    case F32.Flo.floor{}:
      Wh.floor()
    case F32.Flo.ceil{}:
      Wh.ceil()
    case F32.Flo.trunc{}:
      Wh.trunc()
    case F32.Flo.convert{}:
      Cv.convert()

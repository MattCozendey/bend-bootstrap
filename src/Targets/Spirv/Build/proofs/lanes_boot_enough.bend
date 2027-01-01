# A driver that refuses nothing has the pages of the start
# ========================================================
#
# LAW enough: Enough.law of ./lanes_boot_rich.bend.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/target.bend as T
import ../../tuning.bend as Tune
import ../../Model/impl.bend as Sv
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Re
import ./alone_x2.bend as Ax
import ./lanes_boot.bend as Lb
import ./lanes_boot_rich.bend as Ri
import ./lanes_four.bend as R
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_native.bend as Na
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_x2.bend as X

def pages.at(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +free: Bool, +i: T.Bytes(), +rs: X.Bs(), +pages0: Word(64n), +lim: Gc.Lim, d: Ax.Dist(Fs.Prog{st, ps}), e: {free == True{} : Bool}, s: X.Source(R.Run{Fs.Prog{st, ps}, i, rs, free}, pages0, lim)) -> Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(Sv.Spirv.most(pages0))):
  (+n, (+ds, (+hs, (+hk, (+ok, (+q, (am, _))))))) = s
  Na.start.pages(Fs.Prog{st, ps}, n, ds, hs, hk, ok, q, d, i, rs, pages0, Na.room(free, ds, i, rs, pages0, am)(e))

def enough.at(z: X.Fixed, h: X.Fixed.fine(z)) -> Ri.Enough(z):
  match z h:
    case X.Fixed{R.Run{Fs.Prog{+st, +ps}, +i, +rs, +free}, X.Made{N.Prog{_, +nn, +y, +top, +two, +ms}, _, _, +code}, +pages0, _, +lim} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ey, +m}}}}}}}, Tuple{_, s}}:
      e => pages.at(st, ps, free, i, rs, pages0, lim, Na.dist.at(st, ps, y, top, two, nn, ms, code, ey, m), e, s)

# LAW
def enough() -> Ri.Enough.law():
  +z => +h => enough.at(z, h)

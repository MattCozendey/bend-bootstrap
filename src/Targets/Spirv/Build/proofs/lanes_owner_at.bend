import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_inside_law.bend as I
import ./lanes_after_at.bend as At
import ./lanes_stay_ways.bend as Wy

# The first lane decides, with its own work at hand
# =================================================
#
# Way.at(Way.owner{}) of ./lanes_stay_ways.bend from two premises: how the pass runs and where it lands (Runs.law), and the state right after it (After.law). It lands at a turn of its machine, or it is done for this dispatch: then the host refused the memory for its pieces, and it asks again for fewer.

def Lands(asks: Bool, +h: L.Here, +y: Me.St) -> Data:
  match asks:
    case True{}:
      L.Stopped(L.Here.n(h), y)
    case False{}:
      I.Works(h, y)

# THE PASS. Open
def Runs.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+wc: Wy.Cells() -> I.Wide(h) -> {L.Way.of(h, x) == L.Way.owner{} : L.Way} -> Wy.Decides(wc, h, x, u) -> Hp.Ex(Bool, b => Hp.Ex(Me.St, y => Gc.And(L.Pass(L.Here.n(h), x, y), Lands(b, h, y))))

# THE STATE RIGHT AFTER THE PASS. Open
def After.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+wc: Wy.Cells() -> M.Right(L.Here.t(h)) -> I.Wide(h) -> {L.Way.of(h, x) == L.Way.owner{} : L.Way} -> N.Means(L.Here.t(h), L.Here.a(h)) -> Wy.Decides(wc, h, x, u) -> @+b: Bool -> @+y: Me.St -> L.Pass(L.Here.n(h), x, y) -> Lands(b, h, y) -> At.Saved(b, h, wc, C.St.bs(u), y)

def lands(b: Bool, +h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), +k: Lands(b, h, y), s: At.Saved(b, h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match b k s:
    case True{} +k s:
      At.stopped(h, x, u, wc, y, p, k, s)
    case False{} +k s:
      At.works(h, x, u, wc, y, p, k, s)

def ran(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), g: Hp.Ex(Bool, b => Hp.Ex(Me.St, y => Gc.And(L.Pass(L.Here.n(h), x, y), Lands(b, h, y)))), after: @+b: Bool -> @+y: Me.St -> L.Pass(L.Here.n(h), x, y) -> Lands(b, h, y) -> At.Saved(b, h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match g:
    case Tuple{+b, Tuple{+y, Tuple{+p, +k}}}:
      lands(b, h, x, u, wc, y, p, k, after(b)(y)(p)(k))

# LAW: Way.at of ./lanes_stay_ways.bend for this way
def owner(runs: Runs.law(), after: After.law()) -> Wy.Way.at(L.Way.owner{}):
  +h => +x => +u => +wc => right => +wi => +e => me => +d => ran(h, x, u, wc, runs(h)(x)(u)(wc)(wi)(e)(d), after(h)(x)(u)(wc)(right)(wi)(e)(me)(d))

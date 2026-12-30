import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_layout.bend as Gl
import ../../Runtime/proofs/gc_num.bend as M
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./valid.bend as V

def Layout.sums(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, _, d, _, f, _, extra}:
      Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(1n+extra, U32.to_nat(f)), 8192))

# The sums held by runtime functions fit in a word.
def Layout.fits(+y: Rt.Layout) -> Bool:
  Layout.sums(y) && Gl.Again.test(y, 4294967295)

type Memory is Data:
  Memory{y: Rt.Layout, bound: Gc.And(Gc.Layout.fine(y), Gc.Le(Gc.Need.fixed(y), U32.to_nat(1050000))), fits: V.T(Layout.fits(y)), start: Gc.Lt(Nat.mul(Nat.sub(Rt.Layout.pages(y), 1n), Nt.Page.words()), U32.to_nat(1051000))}

def Memory.layout(m: Memory) -> Rt.Layout:
  match m:
    case Memory{y, _, _, _}:
      y

# Keep the result abstract at the match. Otherwise comparing y with Memory.layout(Memory{...})
# unfolds the tests on the large bounds.
def Memory.project(m: Memory, -P: Rt.Layout -> Data, f: @+y: Rt.Layout -> Gc.Layout.fine(y) -> Gc.Le(Gc.Need.fixed(y), U32.to_nat(1050000)) -> P(y)) -> P(Memory.layout(m)):
  match m:
    case Memory{+y, Tuple{fine, bound}, _, _}:
      f(y, fine, bound)

def Memory.bound(m: Memory) -> Gc.Le(Gc.Need.fixed(Memory.layout(m)), U32.to_nat(1050000)):
  Memory.project(m, y => Gc.Le(Gc.Need.fixed(y), U32.to_nat(1050000)), y => _ => bound => bound)

def Memory.fine(m: Memory) -> Gc.Layout.fine(Memory.layout(m)):
  Memory.project(m, y => Gc.Layout.fine(y), y => fine => _ => fine)

def Memory.fits(m: Memory) -> V.T(Layout.fits(Memory.layout(m))):
  match m:
    case Memory{_, _, fits, _}:
      fits

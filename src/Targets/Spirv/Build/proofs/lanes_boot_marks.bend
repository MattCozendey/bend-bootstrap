# The registers of a place, after writes
# ======================================
#
# Means of ./lanes_boot_steps.bend after writes to low words, and after the write of a register.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo
import ../../Link/proofs/state.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/boot_line.bend as Ln
import ./lanes_boot_steps.bend as Bs

def Rg() -> Data:
  List<&2, Ln.Reg>

# what a register says, if it may not change between two dispatches
def Says(loose: Bool, +v: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32) -> Data:
  Bool.pick(Data, loose, Unit, W.Holds(v, 0, Sl.At(i), lo, hi))

def says.to(loose: Bool, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32, h: Says(loose, v, i, lo, hi), f: W.Holds(v, 0, Sl.At(i), lo, hi) -> W.Holds(w, 0, Sl.At(i), lo, hi)) -> Says(loose, w, i, lo, hi):
  match loose h:
    case True{} _:
      Unit{}
    case False{} x:
      f(x)

def says.of(loose: Bool, +w: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32, h: W.Holds(w, 0, Sl.At(i), lo, hi)) -> Says(loose, w, i, lo, hi):
  match loose:
    case True{}:
      Unit{}
    case False{}:
      h

def regs.low(rs: Rg(), +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2), h: Bs.Regs(rs, m)) -> Bs.Regs(rs, m2):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Ln.Reg{+i, +lo, +hi}, +rest} Tuple{Tuple{+f, Tuple{+g, r}}, t}:
      ((f, (g, says.to(Bs.Is.loose(i), m, m2, i, lo, hi, r, x => St.holds.low(ws, m, m2, 0, St.At(i), lo, hi, l, St.at.far.lo(i, f, g), St.at.far.hi(i, f, g), x)))), regs.low(rest, ws, m, m2, l, t))

def regs.pick(b: Bool, +j: Nat, +lo: U32, +hi: U32, +more: Rg(), +i: Nat, +l0: U32, +h0: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool}, +p: W.Put(m, 0, St.At(i), l0, h0, m2), +e: {Nat.is_eq(j, i) == b : Bool},
  h: Gc.And({Nm.fits(Nu.n31(), j) == True{} : Bool}, Gc.And(Gc.Le(6n, j), Says(Bs.Is.loose(j), m, j, lo, hi))), t: Bs.Regs(more, m2)) -> Bs.Regs(Bool.pick(Rg(), b, more, Con{Ln.Reg{j, lo, hi}, more}), m2):
  match b h:
    case True{} _:
      t
    case False{} Tuple{+f, Tuple{g, r}}:
      ((f, (g, says.to(Bs.Is.loose(j), m, m2, j, lo, hi, r, x => St.holds.put.other(m, 0, St.At(i), l0, h0, m2, 0, St.At(j), lo, hi, p, St.apart.at.ll(0, i, j, fi, f, e), St.apart.at.hl(0, i, j, fi, f), St.apart.at.lh(0, i, j, fi, f), St.apart.at.hh(0, i, j, fi, f, e), x)))), t)

def regs.but(rs: Rg(), +i: Nat, +l0: U32, +h0: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool}, +p: W.Put(m, 0, St.At(i), l0, h0, m2), h: Bs.Regs(rs, m)) -> Bs.Regs(Ln.But(rs, i), m2):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Ln.Reg{+j, +lo, +hi}, +rest} Tuple{x, t}:
      regs.pick(Nat.is_eq(j, i), j, lo, hi, Ln.But(rest, i), i, l0, h0, m, m2, fi, p, {==}, x, regs.but(rest, i, l0, h0, m, m2, fi, p, t))

def regs.put(+rs: Rg(), +i: Nat, +l0: U32, +h0: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool}, +gi: Gc.Le(6n, i), +p: W.Put(m, 0, St.At(i), l0, h0, m2), h: Bs.Regs(rs, m)) -> Bs.Regs(Con{Ln.Reg{i, l0, h0}, Ln.But(rs, i)}, m2):
  ((fi, (gi, says.of(Bs.Is.loose(i), m2, i, l0, h0, W.puts.there(m, 0, St.At(i), l0, h0, m2, St.at.ne.next(i, fi), p)))), regs.but(rs, i, l0, h0, m, m2, fi, p, h))

def means.low(+s: Ln.State, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2), h: Bs.Means(s, m)) -> Bs.Means(s, m2):
  (a, b) = h
  (Ln.sizes.low(s, ws, m, m2, l, a), regs.low(Ln.State.rs(s), ws, m, m2, l, b))

def means.put(s: Ln.State, +i: Nat, +lo: U32, +hi: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool}, +gi: Gc.Le(6n, i), +p: W.Put(m, 0, St.At(i), lo, hi, m2), h: Bs.Means(s, m)) -> Bs.Means(Ln.State.put(s, i, lo, hi), m2):
  match s h:
    case Ln.State{+q0, +q1, +q2, +a, +rs} Tuple{x, r}:
      (Ln.sizes.put(Ln.State{q0, q1, q2, a, rs}, i, lo, hi, m, m2, p, x), regs.put(rs, i, lo, hi, m, m2, fi, gi, p, r))

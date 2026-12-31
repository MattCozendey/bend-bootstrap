# A lane that sees more pages than those of its piece
# ===================================================
#
# The collector of a lane is proven in the pages of its piece, of which there will be no more. A lane that sees the cells of other lanes runs in a memory with more pages: then each function that the
# collector calls ends in the same way (run of Compiler/Runtime/proofs/lane_pages.bend), in each program that has these functions (Shared roles, closed.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_pages.bend as Pg
import ../../../../Compiler/Runtime/proofs/lane_paged.bend as Pd
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../shared/roles/proofs/closed.bend as Cl

def Words() -> Data:
  List<&2, Nt.Wd>

# far: how many pages the whole memory has, for a lane that has only a piece of it. g: the engine of the piece
def Eng(far: Maybe<&2, Nat>, +g: Hp.Eng) -> Hp.Eng:
  match far:
    case None{}:
      g
    case Some{+n}:
      Hp.Eng{n, Hp.Eng.max(g), Hp.Eng.oks(g)}

# a piece has all pages that it may have, and the whole memory has no fewer
def Ok(far: Maybe<&2, Nat>, +g: Hp.Eng) -> Data:
  match far:
    case None{}:
      Unit
    case Some{+n}:
      Gc.And({Hp.Eng.pages(g) == Hp.Eng.max(g) : Nat}, Gc.And(Gc.Le(Hp.Eng.pages(g), n), Gc.Le(n, U32.to_nat(Gc.Pages.most()))))

def grown.eq(+a: Nat, +b: Nat, +c: Nat, +d: Nat, e1: {a == b : Nat}, e2: {d == b : Nat}, +l1: Gc.Le(a, c), +l2: Gc.Le(c, d)) -> {c == d : Nat}:
  L.le.anti(c, d, l2, (%Equal.trans(Nat, a, b, d, e1, Equal.sym(Nat, d, b, e2)) : Gc.Le(_, c); l1))

def ok.later(far: Maybe<&2, Nat>, +g: Hp.Eng, +h: Hp.Eng, gr: En.Grown(g, h), o: Ok(far, g)) -> Ok(far, h):
  match far:
    case None{}:
      Unit{}
    case Some{+n}:
      (+em, (+a, (+b, _))) = gr
      (+e, (+l, +m)) = o
      +ph = {grown.eq(Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.pages(h), Hp.Eng.max(h), e, em, a, b) : {Hp.Eng.pages(h) == Hp.Eng.max(h) : Nat}}
      (ph, ((%Equal.trans(Nat, Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.pages(h), e, Equal.trans(Nat, Hp.Eng.max(g), Hp.Eng.max(h), Hp.Eng.pages(h), Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), em), Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.max(h), ph))) : Gc.Le(_, n); l), m))

def reach(far: Maybe<&2, Nat>, +g: Hp.Eng, +e: En.Engine(g), o: Ok(far, g)) -> Ow.Reach(Eng(far, g)):
  match far:
    case None{}:
      Ow.reach.of(g, e)
    case Some{+n}:
      (_, (_, m)) = o
      (m, Ow.max.most(g, Ow.reach.of(g, e)))

def pages.le(far: Maybe<&2, Nat>, +g: Hp.Eng, o: Ok(far, g)) -> Gc.Le(Hp.Eng.pages(g), Hp.Eng.pages(Eng(far, g))):
  match far:
    case None{}:
      K.le.refl(Hp.Eng.pages(g))
    case Some{+n}:
      (_, (l, _)) = o
      l

def Top(+far: Maybe<&2, Nat>, +g: Hp.Eng) -> Nat:
  Nat.mul(Hp.Eng.pages(Eng(far, g)), Nt.Page.words())

def cap(+far: Maybe<&2, Nat>, +g: Hp.Eng, +e: En.Engine(g), o: Ok(far, g)) -> Ft.Cap(Gc.Pages.most(), Top(far, g)):
  Ow.cap(Eng(far, g), reach(far, g, e, o))

def mul.le(a: Nat, b: Nat, +k: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, k), Nat.mul(b, k)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, k))
    case 1n+(+p) 1n+(+q):
      K.le.mono(k, Nat.mul(p, k), Nat.mul(q, k), mul.le(p, q, k, h))
    case 1n+(+p) 0n:
      K.ff(Gc.Le(Nat.mul(1n+p, k), Nat.mul(0n, k)), h)

# the end of the piece is not past the end of the memory
def end.le(+far: Maybe<&2, Nat>, +g: Hp.Eng, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, o: Ok(far, g)) -> Gc.Le(end, Top(far, g)):
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), pg) : Gc.Le(_, Top(far, g))
  mul.le(Hp.Eng.pages(g), Hp.Eng.pages(Eng(far, g)), Nt.Page.words(), pages.le(far, g, o))

# The functions that the collector calls
# --------------------------------------

def Cs() -> Cl.Us():
  [8n, 9n, 10n, 11n, 12n, 13n, 14n, 15n, 16n, 17n, 74n, 76n, 77n, 78n, 79n, 84n, 87n, 88n, 90n, 91n, 92n, 93n, 94n, 95n, 96n, 97n, 98n, 99n, 101n, 103n]

# the program fs of a lane has them
def Has(+y: Rt.Layout, +fs: Cl.Funs()) -> Data:
  Gc.And(Cl.Agree(Cs(), Cs(), Rl.Runtime.funs(y), fs), Gc.Le(1n, Rt.Layout.grow(y)))

def is_ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

def ret.not(-G: Type, -w: Nt.Wd, -s: Nt.State, e: {Nt.Res.ret{w, s} == Nt.Res.wrong{} : Nt.Res}) -> G:
  K.ft(G, Equal.cong(Nt.Res, Bool, z => is_ret(z), Nt.Res.ret{w, s}, Nt.Res.wrong{}, e))

def far.of(-a: Nt.Res, -b: Nt.Res, -w: Nt.Wd, -s: Nt.State, +q: Nat, e: {b == Nt.Res.ret{w, s} : Nt.Res}, h: Gc.Alt({b == Nt.Res.wrong{} : Nt.Res}, {a == Pg.Res.paged(b, q) : Nt.Res})) -> {a == Nt.Res.ret{w, Pg.State.paged(s, q)} : Nt.Res}:
  match h:
    case Inl{z}:
      ret.not({a == Nt.Res.ret{w, Pg.State.paged(s, q)} : Nt.Res}, w, s, Equal.trans(Nt.Res, Nt.Res.ret{w, s}, b, Nt.Res.wrong{}, Equal.sym(Nt.Res, b, Nt.Res.ret{w, s}, e), z))
    case Inr{z}:
      %e : {a == Pg.Res.paged(_, q) : Nt.Res}
      z

def call.some(+n: Nat, +y: Rt.Layout, +fs: Cl.Funs(), has: Has(y, fs), +k: Nat, +u: Nat, +in: Cl.T(Cl.has(Cs(), u)), +ws: Words(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), o: Ok(Some{n}, g), +w: Nt.Wd, +m2: Words(), +r2: Gc.Regs, +h: Hp.Eng, +vs2: Words(),
  +run: {Gc.Fn.run(k, Nt.Fn.rt{u}, ws, Lm.St(m, r, g, us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}) -> {Gc.Fn.run(k, Nt.Fn.rt{u}, ws, Lm.St(m, r, Eng(Some{n}, g), us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, Eng(Some{n}, h), vs2)} : Nt.Res}:
  (+ag, +some) = has
  (+e, (+l, _)) = o
  +f0 = Rl.Runtime.funs(y)
  +s = Lm.St(m, r, g, us)
  +t = Lm.St(m, r, Eng(Some{n}, g), us)
  +run0 = {Equal.trans(Nt.Res, Gc.Fn.run(k, Nt.Fn.rt{u}, ws, s, f0), Gc.Fn.run(k, Nt.Fn.rt{u}, ws, s, fs), Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)}, Cl.helper(k, u, Cs(), f0, fs, ag, ws, s, in), run) : {Gc.Fn.run(k, Nt.Fn.rt{u}, ws, s, f0) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}}
  Equal.trans(Nt.Res, Gc.Fn.run(k, Nt.Fn.rt{u}, ws, t, fs), Gc.Fn.run(k, Nt.Fn.rt{u}, ws, t, f0), Nt.Res.ret{w, Lm.St(m2, r2, Eng(Some{n}, h), vs2)}, Equal.sym(Nt.Res, Gc.Fn.run(k, Nt.Fn.rt{u}, ws, t, f0), Gc.Fn.run(k, Nt.Fn.rt{u}, ws, t, fs), Cl.helper(k, u, Cs(), f0, fs, ag, ws, t, in)),
    far.of(Gc.Fn.run(k, Nt.Fn.rt{u}, ws, t, f0), Gc.Fn.run(k, Nt.Fn.rt{u}, ws, s, f0), w, Lm.St(m2, r2, h, vs2), n, run0, Pd.call(k, Nt.Fn.rt{u}, ws, s, f0, Hp.Eng.pages(g), n, l, Pd.funs(y, some), ({==}, Equal.sym(Nat, Hp.Eng.pages(g), Hp.Eng.max(g), e)))))

# LEMMA: a function of the collector that ends in the pages of the piece ends alike in the whole memory
def call(far: Maybe<&2, Nat>, +y: Rt.Layout, +fs: Cl.Funs(), +has: Has(y, fs), +k: Nat, +u: Nat, +in: Cl.T(Cl.has(Cs(), u)), +ws: Words(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +o: Ok(far, g), +w: Nt.Wd, +m2: Words(), +r2: Gc.Regs, +h: Hp.Eng, +vs2: Words(),
  +run: {Gc.Fn.run(k, Nt.Fn.rt{u}, ws, Lm.St(m, r, g, us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}) -> {Gc.Fn.run(k, Nt.Fn.rt{u}, ws, Lm.St(m, r, Eng(far, g), us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, Eng(far, h), vs2)} : Nt.Res}:
  match far:
    case None{}:
      run
    case Some{+n}:
      call.some(n, y, fs, has, k, u, in, ws, m, r, g, us, o, w, m2, r2, h, vs2, run)

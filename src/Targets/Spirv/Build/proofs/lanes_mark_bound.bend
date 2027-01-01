# The steps of a marked call, as a number
# =======================================
#
# The loop of ./lanes_mark_loop.bend gives a marked call at most Cost steps. LEMMA cost.most: that and the two steps of the return are at most Most, for a memory of at most Pages.most() pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_num.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_step.bend as Is
import ../../Link/proofs/ruled_ins.bend as Iq
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_quit.bend as Qt
import ./lanes_mark_loop.bend as Lo

# the largest word
def Top() -> Nat:
  U32.to_nat(4294967295)

# a marked call makes at most a word of rounds. A round is a run of fewer than Top() steps of Native, or the turns that move a word of cells
def Most(+fs: List<&2, Nt.Fun>) -> Nat:
  +w = Top()
  Nat.mul(Nat.add(Iq.BoundPrev(0n, w, fs), w), w)

# A longer bound of a call gives a longer bound of the code
# ---------------------------------------------------------

def add.up(+k: Nat, +x: Nat, +y: Nat, +h: Li.Le(x, y)) -> Li.Le(Nat.add(k, x), Nat.add(k, y)):
  Li.le([k, x, y], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (h, Unit{}), {==})

def max.up(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h: Li.Le(a, c), +g: Li.Le(b, d)) -> Li.Le(Nat.max(a, b), Nat.max(c, d)):
  Mx.max.le(a, b, Nat.max(c, d), K.le.trans(a, c, Nat.max(c, d), h, Mx.max.l(c, d)), K.le.trans(b, d, Nat.max(c, d), g, Mx.max.r(c, d)))

def fix.up(+p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +x: Nat, +y: Nat, +h: Li.Le(a, b), +g: Li.Le(x, y)) -> Li.Le(Nat.add(p, Nat.add(Nat.max(q, Nat.add(r, Nat.add(a, 4n))), x)), Nat.add(p, Nat.add(Nat.max(q, Nat.add(r, Nat.add(b, 4n))), y))):
  +m = Nat.max(q, Nat.add(r, Nat.add(a, 4n)))
  +n = Nat.max(q, Nat.add(r, Nat.add(b, 4n)))
  +l = {max.up(q, Nat.add(r, Nat.add(a, 4n)), q, Nat.add(r, Nat.add(b, 4n)), K.le.refl(q), Li.le([r, a, b], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{4n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.k{4n}}}, (h, Unit{}), {==})) : Li.Le(m, n)}
  Li.le([p, m, n, x, y], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{4n}}}, (l, (g, Unit{})), {==})

def call.up(+p: Nat, +a: Nat, +b: Nat, +x: Nat, +y: Nat, +h: Li.Le(a, b), +g: Li.Le(x, y)) -> Li.Le(Nat.add(p, Nat.add(a, x)), Nat.add(p, Nat.add(b, y))):
  Li.le([p, a, b, x, y], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{4n}}}, (h, (g, Unit{})), {==})

def ins.up(c: Nt.Ins, +a0: Nat, +b0: Nat, +h: Li.Le(a0, b0)) -> Li.Le(I.InsBound.go(c, a0), I.InsBound.go(c, b0)):
  match c:
    case Nt.Ins.let{+e, +d}:
      add.up(Ex.Exp.budget(e), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.cell{_, +es, +d}:
      add.up(Is.CellBudget(es), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.store{+a, _, +e, +d}:
      add.up(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.set{_, +e, +d}:
      add.up(Nat.add(Ex.Exp.budget(e), 2n), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.put{+a, +x, +e, +d}:
      add.up(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.grow{+e, +d}:
      add.up(Nat.add(Ex.Exp.budget(e), Nms.n23()), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.flat_get{+e, +d}:
      add.up(Nat.add(Ex.Exp.budget(e), 2n), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.flat_set{+a, +e, +d}:
      add.up(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.flat_grow{+e, +d}:
      add.up(Nat.add(Ex.Exp.budget(e), Nms.n23()), I.InsBound.go(d, a0), I.InsBound.go(d, b0), ins.up(d, a0, b0, h))
    case Nt.Ins.if{_, +x, +y, +t, +m}:
      add.up(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), Nat.max(I.InsBound.go(t, a0), I.InsBound.go(m, a0)), Nat.max(I.InsBound.go(t, b0), I.InsBound.go(m, b0)), max.up(I.InsBound.go(t, a0), I.InsBound.go(m, a0), I.InsBound.go(t, b0), I.InsBound.go(m, b0), ins.up(t, a0, b0, h), ins.up(m, a0, b0, h)))
    case Nt.Ins.call{_, +es, +d}:
      call.up(Nat.add(Ct.Exps.budget(es), 2n), a0, b0, I.InsBound.go(d, a0), I.InsBound.go(d, b0), h, ins.up(d, a0, b0, h))
    case Nt.Ins.fix{_, +x, +y, +a, _, +es, +d}:
      fix.up(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), Nat.add(Ex.Exp.budget(a), 2n), Nat.add(Ct.Exps.budget(es), 2n), a0, b0, I.InsBound.go(d, a0), I.InsBound.go(d, b0), h, ins.up(d, a0, b0, h))
    case Nt.Ins.jump{_, +es}:
      add.up(Nat.add(Ct.Exps.budget(es), 2n), a0, b0, h)
    case Nt.Ins.goto{+e, +es}:
      add.up(Nat.add(Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es)), 2n), a0, b0, h)
    case Nt.Ins.ret{+e}:
      K.le.refl(Nat.add(Ex.Exp.budget(e), 2n))
    case Nt.Ins.trap{}:
      {==}

def funs.up(fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +h: Li.Le(a, b)) -> Li.Le(I.MaxFunBound.go(fs, a), I.MaxFunBound.go(fs, b)):
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{_, _, +c}, +r}:
      max.up(I.InsBound.go(c, a), I.MaxFunBound.go(r, a), I.InsBound.go(c, b), I.MaxFunBound.go(r, b), ins.up(c, a, b, h), funs.up(r, a, b, h))

def prev.up(n: Nat, m: Nat, +hp: Nat, +fs: List<&2, Nt.Fun>, h: Li.Le(n, m)) -> Li.Le(Iq.BoundPrev(hp, n, fs), Iq.BoundPrev(hp, m, fs)):
  match n m h:
    case 0n +m0 _:
      K.le.add(0n, Iq.BoundPrev(hp, m0, fs))
    case 1n+(+p) 0n h0:
      K.ff(Li.Le(Iq.BoundPrev(hp, 1n+p, fs), 0n), h0)
    case 1n+(+p) 1n+(+q) h0:
      +a = Iq.BoundPrev(hp, p, fs)
      +b = Iq.BoundPrev(hp, q, fs)
      Li.le([I.MaxFunBound.go(fs, a), I.MaxFunBound.go(fs, b), hp], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (funs.up(fs, a, b, prev.up(p, q, hp, fs, h0)), Unit{}), {==})

# The code of a mark
# ------------------

def body.up(b: Bool, +n: Nat, +fs: List<&2, Nt.Fun>, h: Iq.Runs(fs)) -> Li.Le(Iq.InsBound(0n, n, Qt.Body(b), fs), Iq.BoundPrev(0n, 1n+n, fs)):
  match b h:
    case True{} Tuple{_, Tuple{+s, _}}:
      Iq.fn.bound.find(0n, n, fs, Nt.Fn.rt{11n}, Nt.Fn.rt{11n}, 1n, Qt.Body(True{}), s)
    case False{} Tuple{_, Tuple{_, +s}}:
      Iq.fn.bound.find(0n, n, fs, Nt.Fn.rt{12n}, Nt.Fn.rt{12n}, 2n, Qt.Body(False{}), s)

# The sum
# -------

def sum(+T: Nat, +B: Nat, +P: Nat, +W: Nat, +k: Nat, +z: Nat, +lb: Li.Le(B, P), +lt: Li.Le(Nat.add(Nat.double(T), 2n), W), +lz: Li.Le(z, T), +lk: Li.Le(2n+k, W)) -> Li.Le(Nat.add(Lo.Cost(T, B, k, z), 2n), Nat.mul(Nat.add(P, W), W)):
  +A = Nat.add(Nat.double(T), 2n+B)
  +S = Nat.add(P, W)
  +h1 = {Li.le([Nat.mul(k, A), T, B, z], [Li.Two{Li.E.v{3n}, Li.E.v{1n}}, Li.Two{Li.E.v{3n}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.d{Li.E.v{3n}}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}}, Li.E.k{2n}},
    Li.E.a{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.v{0n}}}, (lz, (lz, Unit{})), {==}) : Li.Le(Nat.add(Lo.Cost(T, B, k, z), 2n), Nat.mul(2n+k, A))}
  +h2 = {Li.le([T, B, P, W], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (lb, (lt, Unit{})), {==}) : Li.Le(A, S)}
  +h3 = {Gl.le.mul(2n+k, W, A, lk) : Li.Le(Nat.mul(2n+k, A), Nat.mul(W, A))}
  +h4 = {(%Equal.sym(Nat, Nat.mul(W, A), Nat.mul(A, W), Li.mul.flip(W, A)) : Li.Le(_, Nat.mul(S, W)); Gl.le.mul(A, S, W, h2)) : Li.Le(Nat.mul(W, A), Nat.mul(S, W))}
  K.le.trans(Nat.add(Lo.Cost(T, B, k, z), 2n), Nat.mul(2n+k, A), Nat.mul(S, W), h1, K.le.trans(Nat.mul(2n+k, A), Nat.mul(W, A), Nat.mul(S, W), h3, h4))

# The numbers
# -----------

def lit.up(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  K.lt.le(U32.to_nat(a), U32.to_nat(b), Q.lt.nat(a, b, h))

# X: the words of a whole memory. T: twice X. W: the largest word
def Nums(+X: Nat, +T: Nat, +W: Nat) -> Data:
  Gc.And(Li.Le(Nat.add(Nat.double(T), 2n), W), Gc.And({T == Nat.double(X) : Nat}, Li.Le(4n, X)))

def high(+a: Nat, +b: Nat, +c: Nat, +h: Li.Le(1n+a, b), +g: Li.Le(1n+b, c)) -> Li.Le(Nat.add(a, 2n), c):
  Li.le([a, b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{2n}, (h, (g, Unit{})), {==})

def nums() -> Nums(U32.to_nat(536870912), U32.to_nat(1073741824), Top()):
  +y = U32.to_nat(2147483648)
  +e = {M.lit.twice(1n, 1073741824, {==}) : {y == Nat.double(U32.to_nat(1073741824)) : Nat}}
  ((%e : Li.Le(Nat.add(_, 2n), Top()); high(y, U32.to_nat(2147483649), Top(), lit.up(2147483648, 2147483649, {==}), lit.up(2147483649, 4294967295, {==}))), (M.lit.twice(1n, 536870912, {==}), {==}))

def words(+pg: Nat, c: Ft.Cap(Gc.Pages.most(), Lf.Words(pg))) -> Li.Le(Lf.Words(pg), U32.to_nat(536870912)):
  Ft.cap.le(Gc.Pages.most(), Lf.Words(pg), {==}, c)

def depth(+X: Nat, +T: Nat, +W: Nat, +w: Nat, +h: Li.Le(w, X), n: Nums(X, T, W)) -> Li.Le(1n+(3n+Nat.add(Bm.Many(w), 1n+w)), W):
  (+a, (+e, +o)) = n
  +a2 = {(%e : Li.Le(Nat.add(Nat.double(_), 2n), W); a) : Li.Le(Nat.add(Nat.double(Nat.double(X)), 2n), W)}
  Li.le([X, W, w], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.k{4n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.d{Li.E.d{Li.E.v{0n}}}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.v{2n}}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}, Li.E.v{1n}, (h, (h, (h, (o, (a2, Unit{}))))), {==})

def count(+X: Nat, +T: Nat, +W: Nat, +w: Nat, +k: Nat, +h: Li.Le(w, X), +g: Li.Le(k, Bm.Many(w)), n: Nums(X, T, W)) -> Li.Le(2n+k, W):
  (+a, (+e, +o)) = n
  +a2 = {(%e : Li.Le(Nat.add(Nat.double(_), 2n), W); a) : Li.Le(Nat.add(Nat.double(Nat.double(X)), 2n), W)}
  Li.le([X, W, w, k], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.v{2n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.d{Li.E.d{Li.E.v{0n}}}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{3n}}, Li.E.v{1n}, (h, (h, (g, (a2, Unit{})))), {==})

def room(+X: Nat, +T: Nat, +W: Nat, n: Nums(X, T, W)) -> Li.Le(Nat.add(Nat.double(T), 2n), W):
  (+a, _) = n
  a

# LEMMA
def cost.most(+b: Bool, +pg: Nat, +fs: List<&2, Nt.Fun>, +k: Nat, +z: Nat, +c: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +rn: Iq.Runs(fs), +lk: Li.Le(k, Bm.Many(Lf.Words(pg))), +lz: Li.Le(1n+z, U32.to_nat(1073741824))) -> Li.Le(Nat.add(Lo.Cost(U32.to_nat(1073741824), Lo.Bound(b, pg, fs), k, z), 2n), Most(fs)):
  +T = U32.to_nat(1073741824)
  +X = U32.to_nat(536870912)
  +w = Lf.Words(pg)
  +n = {3n+Nat.add(Bm.Many(w), 1n+w) : Nat}
  +W = Top()
  +P = Iq.BoundPrev(0n, W, fs)
  sum(T, Lo.Bound(b, pg, fs), P, W, k, z, K.le.trans(Lo.Bound(b, pg, fs), Iq.BoundPrev(0n, 1n+n, fs), P, body.up(b, n, fs, rn), prev.up(1n+n, W, 0n, fs, depth(X, T, W, w, words(pg, c), nums()))),
    room(X, T, W, nums()), K.le.trans(z, 1n+z, T, K.le.succ(z, z, K.le.refl(z)), lz), count(X, T, W, w, k, words(pg, c), lk, nums()))

# selection: the functions of the runtime are valid
# =================================================
#
# In any program of blocks, and for any layout of the memory whose sums have 32 bits.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_num.bend as M
import ../../Runtime/proofs/gc_fits.bend as Fit
import ../../Runtime/proofs/gc_layout.bend as Gl
import ../../../Shared/proofs/lin.bend as L
import ./find.bend as F
import ./found.bend as Fo
import ./valid.bend as V
import ./valid_lax.bend as X
import ./valid_fun.bend as U
import ./valid_code.bend as C
import ../../../Shared/proofs/limits.bend as Zlimits
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/arith.bend as A
import ../../../Solver/Core/proofs/terms.bend as Te
import ../../Runtime/proofs/terms.bend as Te2

# The numbers of a layout
# -----------------------

def and.bits(d: U32, a: U32, b: U32, +f: U32) -> Bool:
  Bool.and(Bool.not(W.out(32n, H.bits(d), H.bits(U32.add(a, b)), False{}, False{})), M.Times.fits(Nat.add(U32.to_nat(f), Nat.add(U32.to_nat(f), Nat.add(U32.to_nat(f), Nat.add(U32.to_nat(f), Nat.add(U32.to_nat(f), Nat.add(U32.to_nat(f), Nat.add(U32.to_nat(f), Nat.add(U32.to_nat(f), 0n)))))))), 8192))

def Layout.sums(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, _, d, _, f, _}:
      Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192))

# the sums that the functions of the runtime hold have 32 bits
def Layout.fits(+y: Rt.Layout) -> Bool:
  Layout.sums(y) && Gl.Again.test(y, 4294967295)

# M.Times.fits(n, a) computes each product from the start; this test takes one sum a step from t
def Times.go(n: Nat, +a: U32, +t: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.not(H.carry(a, t)) && Times.go(p, a, U32.add(a, t))

def times.go(n: Nat, +k: Nat, +a: U32, +h: K.Yes(Times.go(n, a, M.Times(k, a))), +g: K.Yes(M.Times.fits(k, a))) -> K.Yes(M.Times.fits(Nat.add(n, k), a)):
  match n:
    case 0n:
      g
    case 1n+(+p):
      +c = Bool.not(H.carry(a, M.Times(k, a)))
      +r = Times.go(p, a, M.Times(1n+k, a))
      %K.add.succ(p, k) : K.Yes(M.Times.fits(_, a))
      times.go(p, 1n+k, a, K.and.r(c, r, h), K.and.i(c, M.Times.fits(k, a), K.and.l(c, r, h), g))

# Layout.sums with that test
def Layout.sums.go(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, _, d, _, f, _}:
      Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && Times.go(Nat.mul(8n, U32.to_nat(f)), 8192, 0))

# the layout of a module: a def without parameters, where the kernel computes a sum once
def main.fits() -> K.Yes(Layout.fits(Rt.Layout.main())):
  +t1 = Rt.Layout.main()
  +s = Layout.sums.go(t1)
  +t = Gl.Again.test(t1, 4294967295)
  K.and.i(Layout.sums(t1), t, {\{Rt.Layout: +a => +b => _ => d => _ => f => _ => +h2 => (+n = Nat.mul(8n, U32.to_nat(f)); +s2 = Gl.Sum.fits(a, b); +t2 = Gl.Sum.fits(d, U32.add(a, b)); +u = Times.go(n, 8192, 0); +r = {K.and.r(s2, t2 && u, h2) : K.Yes(t2 && u)}; K.and.i(s2, t2 && M.Times.fits(n, 8192), K.and.l(s2, t2 && u, h2), K.and.i(t2, M.Times.fits(n, 8192), K.and.l(t2, u, r), (%K.add.zero(n) : K.Yes(M.Times.fits(_, 8192)); times.go(n, 0n, 8192, K.and.r(t2, u, r), {==}))))); \{}} : @y2: Rt.Layout -> @+h2: K.Yes(Layout.sums.go(y2)) -> K.Yes(Layout.sums(y2))}(t1, K.and.l(s, t, {==})), K.and.r(s, t, {==}))

def start.ok(y: Rt.Layout) -> K.Yes(Nt.Nat.fits(Rt.Layout.start(y))):
  match y:
    case Rt.Layout{+a, _, _, _, _, _, _}:
      Zlimits.fits.u32(a)

def spare.ok(y: Rt.Layout) -> K.Yes(Nt.Nat.fits(Rt.Layout.spare(y))):
  match y:
    case Rt.Layout{_, _, +c, _, _, _, _}:
      Zlimits.fits.u32(c)

def slack.ok(y: Rt.Layout) -> K.Yes(Nt.Nat.fits(Rt.Layout.slack(y))):
  match y:
    case Rt.Layout{_, _, _, +d, _, _, _}:
      Zlimits.fits.u32(d)

# a number that is no more than one that fits
def less.ok(+n: Nat, +m: Nat, +k: U32, e: {U32.to_nat(k) == m : Nat}, h: V.Le(n, m)) -> K.Yes(Nt.Nat.fits(n)):
  Fit.fits.le(n, k, (%Equal.sym(Nat, U32.to_nat(k), m, e) : V.Le(n, _); h))

def old.ok(y: Rt.Layout, h: K.Yes(Layout.sums(y))) -> K.Yes(Nt.Nat.fits(Rt.Layout.old(y))):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      less.ok(Te.add.of2(a, b), Te.add.of2(a, b), U32.add(a, b),
        Gl.sum(a, b, U32.to_nat(a), U32.to_nat(b), K.and.l(Bool.not(W.out(32n, H.bits(a), H.bits(b), False{}, False{})), and.bits(d, a, b, f), h), {==}, {==}), K.le.refl(Te.add.of2(a, b)))

def lim.ok(y: Rt.Layout, h: K.Yes(Layout.sums(y))) -> K.Yes(Nt.Nat.fits(Rt.Layout.lim(y))):
  match y:
    case Rt.Layout{+a, +b, +c, +d, _, +f, _}:
      less.ok(Nat.sub(Te.add.of2(a, b), U32.to_nat(c)), Te.add.of2(a, b), U32.add(a, b),
        Gl.sum(a, b, U32.to_nat(a), U32.to_nat(b), K.and.l(Bool.not(W.out(32n, H.bits(a), H.bits(b), False{}, False{})), and.bits(d, a, b, f), h), {==}, {==}),
        A.sub.le(Te.add.of2(a, b), U32.to_nat(c)))

# n pages have at least n words
def le.words(n: Nat) -> V.Le(n, Nat.mul(n, Nt.Page.words())):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +x = Nat.mul(p, Nt.Page.words())
      K.le.trans(1n+p, Nat.add(1n, x), Nat.add(Nt.Page.words(), x), le.words(p), L.le.right(1n, Nt.Page.words(), x, {==}))

# a number that is no more than the words of the first try of a grow
def leap.le(+a: U32, +b: U32, +d: U32, +f: U32, +n: Nat, h: K.Yes(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192))), le: V.Le(n, Nat.mul(Nat.mul(8n, U32.to_nat(f)), Nt.Page.words()))) -> K.Yes(Nt.Nat.fits(n)):
  -t1 = M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192)
  +k = Nat.mul(8n, U32.to_nat(f))
  less.ok(n, Nat.mul(k, Nt.Page.words()), Gl.Pages.words(k), Gl.pages(k, K.and.r(Gl.Sum.fits(d, U32.add(a, b)), t1, K.and.r(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && t1, h))), le)

# The functions that hold numbers of the layout
# ---------------------------------------------

def Fun.lax(d: Nt.Fun, +fs: List<&2, Nt.Fun>) -> Bool:
  match d:
    case Nt.Fun{f, +n, c}:
      Nat.is_lt(n, Nt.Fun.limit()) && X.Ins.lax(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))

def Fun.nums(d: Nt.Fun) -> List<&2, Nat>:
  match d:
    case Nt.Fun{_, _, c}:
      X.Ins.nums(c)

def fun.strict(d: Nt.Fun, +fs: List<&2, Nt.Fun>, +h: K.Yes(Fun.lax(d, fs)), g: X.Nums.fit(Fun.nums(d))) -> K.Yes(U.Fun.is_valid(d, fs)):
  match d:
    case Nt.Fun{+f, +n, +c}:
      +t2 = Fun.lax(Nt.Fun{f, n, c}, fs)
      +t1 = X.Ins.lax(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))
      +a = Nat.is_lt(n, Nt.Fun.limit())
      +b = t1
      +h2 = {Equal.sym(Bool, True{}, a && b, Equal.sym(Bool, a && b, True{}, (%{(+b2 = Cmp.is_lt(Nat.cmp(n, Nt.Fun.limit())) && t1; %K.lt.cmp(n, Nt.Fun.limit()) : {t2 == (_ && t1) : Bool}; K.unfold.eq(t2, b2, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b2))) : {t2 == (Nat.is_lt(n, Nt.Fun.limit()) && t1) : Bool}} : K.Yes(_); h))) : K.Yes(a && b)}
      %U.valid.con(f, n, c, fs) : K.Yes(_)
      K.and.i(a, Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths())), Equal.sym(Bool, True{}, a, Equal.sym(Bool, a, True{}, K.and.l(a, b, h2))), X.ins.strict(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()), K.and.r(a, b, h2), g))

# The start of a turn
# -------------------

# the first block of the program takes the input
def Start(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  K.Yes(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n))

# All of them
# -----------

def Funs.ok(ds: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2(K.Yes(U.Fun.is_valid(d, fs)), Funs.ok(rest, fs))

def funs.valid(ds: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, h: Funs.ok(ds, fs)) -> K.Yes(Nt.Fun.all_valid(ds, fs, V.Depths())):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      (a, b) = h
      U.all.con(d, rest, fs, a, funs.valid(rest, fs, b))

# in the order of their numbers
def rt.ok(+y: Rt.Layout, +h: K.Yes(Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps), start: Start(st, ps)) ->
  Funs.ok(Rt.Runtime.funs.of(y), F.Prog.funs(y, st, ps)):
  +t4 = Rt.Reg(Nt.Reg.next())
  +t2 = K.and.l(Layout.sums(y), Gl.Again.test(y, 4294967295), h)
  +t1 = F.Prog.funs(y, st, ps)
  +s = {t2 : K.Yes(Layout.sums(y))}
  (fun.strict(Rt.Fun.done(y), t1, {==}, (lim.ok(y, s), (spare.ok(y), ({==}, ({==}, (lim.ok(y, s), (spare.ok(y), ({==}, ({==}, Unit{}))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (fun.strict(Rt.Fun.ensure(y), t1, {==}, ({\{Rt.Layout: a => b => _ => d => _ => +f2 => _ => h2 => leap.le(a, b, d, f2, Nat.mul(8n, U32.to_nat(f2)), h2, le.words(Nat.mul(8n, U32.to_nat(f2)))); \{}} : @y3: Rt.Layout -> @h2: K.Yes(Layout.sums(y3)) -> K.Yes(Nt.Nat.fits(Rt.Layout.leap(y3)))}(y, s), ({\{Rt.Layout: _ => _ => _ => _ => _ => f => _ => Zlimits.fits.u32(f); \{}} : @y2: Rt.Layout -> K.Yes(Nt.Nat.fits(Rt.Layout.grow(y2)))}(y), ({\{Rt.Layout: a3 => b3 => _ => d3 => _ => +f4 => _ => h4 => (+x = U32.to_nat(f4); leap.le(a3, b3, d3, f4, Nat.mul(x, Nt.Page.words()), h4, L.le.mul(x, Nat.mul(8n, x), Nt.Page.words(), K.le.add(x, Nat.mul(7n, x))))); \{}} : @y5: Rt.Layout -> @h4: K.Yes(Layout.sums(y5)) -> K.Yes(Nt.Nat.fits(Te2.mul.words(y5)))}(y, s), ({\{Rt.Layout: a2 => b2 => _ => d2 => _ => +f3 => _ => h3 => (+n = Nat.mul(Nat.mul(8n, U32.to_nat(f3)), Nt.Page.words()); leap.le(a2, b2, d2, f3, n, h3, K.le.refl(n))); \{}} : @y4: Rt.Layout -> @h3: K.Yes(Layout.sums(y4)) -> K.Yes(Nt.Nat.fits(Nat.mul(Rt.Layout.leap(y4), Nt.Page.words())))}(y, s), ({==}, Unit{})))))), ({==}, ({==}, ({==}, ({==},
    (fun.strict(Rt.Fun.reserve(y), t1, {==}, (lim.ok(y, s), (start.ok(y), (lim.ok(y, s), Unit{})))), (fun.strict(Rt.Fun.reserve.from(y), t1, {==}, (start.ok(y), Unit{})), ((+a4 = {old.ok(y, t2) : K.Yes(Nt.Nat.fits(Rt.Layout.old(y)))}; fun.strict(Rt.Fun.gather(y), t1, {==}, (start.ok(y), (start.ok(y), (a4, (Fit.fits.le(Rt.Layout.again(y), 4294967295, Gl.again.le(y, 4294967295, K.and.r(Layout.sums(y), Gl.Again.test(y, 4294967295), h))), (a4, Unit{}))))))), (fun.strict(Rt.Fun.room(y), t1, {==}, ({\{Rt.Layout: _ => +b4 => +c => _ => _ => _ => _ => less.ok(Nat.sub(U32.to_nat(b4), U32.to_nat(c)), U32.to_nat(b4), b4, {==}, A.sub.le(U32.to_nat(b4), U32.to_nat(c))); \{}} : @y22: Rt.Layout -> K.Yes(Nt.Nat.fits(Te2.sub.spare(y22)))}(y), (spare.ok(y), Unit{}))), (fun.strict(Rt.Fun.major(y), t1, {==}, (slack.ok(y), (old.ok(y, s), (old.ok(y, s), (slack.ok(y), (old.ok(y, s), (slack.ok(y), Unit{}))))))), ({==}, ({==},
    ({==}, ({==}, ({==}, ((+a5 = {old.ok(y, s) : K.Yes(Nt.Nat.fits(Rt.Layout.old(y)))}; fun.strict(Rt.Fun.alloc(y), t1, {==}, ({\{Rt.Layout: _ => _ => _ => _ => _ => _ => g => Zlimits.fits.u32(g); \{}} : @y23: Rt.Layout -> K.Yes(Nt.Nat.fits(Rt.Layout.input(y23)))}(y), ({==}, ({==}, ({==}, ({==}, (old.ok(y, s), (old.ok(y, s), ({==}, ({==}, ({==}, (slack.ok(y), (old.ok(y, s), (old.ok(y, s), (slack.ok(y), ({\{Rt.Layout: +a22 => +b5 => _ => +d4 => _ => +f5 => _ => +h22 => (-t3 = M.Times.fits(Nat.mul(8n, U32.to_nat(f5)), 8192); (+n2 = Nat.add(U32.to_nat(d4), Te.add.of2(a22, b5)); less.ok(n2, n2, U32.add(d4, U32.add(a22, b5)), Gl.sum(d4, U32.add(a22, b5), U32.to_nat(d4), Te.add.of2(a22, b5), K.and.l(Gl.Sum.fits(d4, U32.add(a22, b5)), t3, K.and.r(Gl.Sum.fits(a22, b5), Gl.Sum.fits(d4, U32.add(a22, b5)) && t3, h22)), {==}, Gl.sum(a22, b5, U32.to_nat(a22), U32.to_nat(b5), K.and.l(Bool.not(W.out(32n, H.bits(a22), H.bits(b5), False{}, False{})), and.bits(d4, a22, b5, f5), h22), {==}, {==})), K.le.refl(n2)))); \{}} : @y32: Rt.Layout -> @+h22: K.Yes(Layout.sums(y32)) -> K.Yes(Nt.Nat.fits(Nat.add(Rt.Layout.slack(y32), Rt.Layout.old(y32))))}(y, s), (old.ok(y, s), Unit{})))))))))))))))))), ({==}, ({==}, ((+k = Rt.W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}); U.fun.ok(Nt.Fn.rt{Rt.Rt.turn()}, 1n, Rt.If1(Nt.Test.nil{}, t4, Rt.Go(Rt.Rt.start(), [Rt.L(0n), k]), Sl.Ins.app(False{}, t4, Rt.L(0n), k)), t1, {==}, {==}, ({==}, ({==}, ({==}, ((({==}, ({==}, Unit{})), Fo.jump.in(y, st, ps, named, Nt.Fn.rt{Fs.Prog.start()}, 1n, start)), C.app.ok(t4, False{}, Rt.L(0n), k, 1n, y, st, ps, t1, {==}, {==}, {==}, {==}))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, (fun.strict(Rt.Fun.tidy(y, Rt.Sweep.pages()), t1, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, (old.ok(y, s), (old.ok(y, s), ({==}, Unit{}))))))))), (fun.strict(Rt.Fun.tidy.sweep(y, Rt.Sweep.pages()), t1, {==}, ({==}, ({==}, ({==}, (old.ok(y, s), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (old.ok(y, s), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, (fun.strict(Rt.Fun.tidy.walk(y, Rt.Sweep.pages()), t1, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (old.ok(y, s), ({==}, ({==}, (old.ok(y, s), (old.ok(y, s), ({==}, ({==}, (old.ok(y, s), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

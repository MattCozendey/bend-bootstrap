# selection: the functions of the runtime are valid
# =================================================
#
# In any program of blocks, and for any layout of the memory whose sums have 32 bits.

import Base
import ../../../Shared/proofs/nat.bend as Na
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
import ../../Runtime/proofs/gc_lin.bend as Ln
import ./find.bend as F
import ./found.bend as Fo
import ./valid.bend as V
import ./valid_lax.bend as X
import ./valid_fun.bend as U
import ./valid_code.bend as C

# The numbers of a layout
# -----------------------

def Layout.sums(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, _, d, _, f, _}:
      Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192))

# each of them
def sums.old(+a: U32, +b: U32, +d: U32, +f: U32, h: V.T(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192)))) -> V.T(Gl.Sum.fits(a, b)):
  K.and.l(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192), h)

def sums.slack(+a: U32, +b: U32, +d: U32, +f: U32, h: V.T(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192)))) -> V.T(Gl.Sum.fits(d, U32.add(a, b))):
  K.and.l(Gl.Sum.fits(d, U32.add(a, b)), M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192), K.and.r(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192), h))

def sums.grow(+a: U32, +b: U32, +d: U32, +f: U32, h: V.T(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192)))) -> V.T(M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192)):
  K.and.r(Gl.Sum.fits(d, U32.add(a, b)), M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192), K.and.r(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192), h))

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

def times.go(n: Nat, +k: Nat, +a: U32, +h: V.T(Times.go(n, a, M.Times(k, a))), +g: V.T(M.Times.fits(k, a))) -> V.T(M.Times.fits(Nat.add(n, k), a)):
  match n:
    case 0n:
      g
    case 1n+(+p):
      +c = Bool.not(H.carry(a, M.Times(k, a)))
      +r = Times.go(p, a, M.Times(1n+k, a))
      %K.add.succ(p, k) : V.T(M.Times.fits(_, a))
      times.go(p, 1n+k, a, K.and.r(c, r, h), V.both(c, M.Times.fits(k, a), K.and.l(c, r, h), g))

def times.of(+n: Nat, +a: U32, h: V.T(Times.go(n, a, 0))) -> V.T(M.Times.fits(n, a)):
  %K.add.zero(n) : V.T(M.Times.fits(_, a))
  times.go(n, 0n, a, h, {==})

# Layout.sums with that test
def Layout.sums.go(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, _, d, _, f, _}:
      Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && Times.go(Nat.mul(8n, U32.to_nat(f)), 8192, 0))

def sums.of(y: Rt.Layout, +h: V.T(Layout.sums.go(y))) -> V.T(Layout.sums(y)):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      +n = Nat.mul(8n, U32.to_nat(f))
      +s = Gl.Sum.fits(a, b)
      +t = Gl.Sum.fits(d, U32.add(a, b))
      +u = Times.go(n, 8192, 0)
      +r = {K.and.r(s, t && u, h) : V.T(t && u)}
      V.both(s, t && M.Times.fits(n, 8192), K.and.l(s, t && u, h), V.both(t, M.Times.fits(n, 8192), K.and.l(t, u, r), times.of(n, 8192, K.and.r(t, u, r))))

def fits.of(+y: Rt.Layout, +h: V.T(Layout.sums.go(y) && Gl.Again.test(y, 4294967295))) -> V.T(Layout.fits(y)):
  +s = Layout.sums.go(y)
  +t = Gl.Again.test(y, 4294967295)
  V.both(Layout.sums(y), t, sums.of(y, K.and.l(s, t, h)), K.and.r(s, t, h))

# the layout of a module: a def without parameters, where the kernel computes a sum once
def main.fits() -> V.T(Layout.fits(Rt.Layout.main())):
  fits.of(Rt.Layout.main(), {==})

def lit.ok(+a: U32) -> V.T(Nt.Nat.fits(U32.to_nat(a))):
  Fit.fits.of(U32.to_nat(a), Na.to.fits(a))

def start.ok(y: Rt.Layout) -> V.T(Nt.Nat.fits(Rt.Layout.start(y))):
  match y:
    case Rt.Layout{+a, _, _, _, _, _, _}:
      lit.ok(a)

def spare.ok(y: Rt.Layout) -> V.T(Nt.Nat.fits(Rt.Layout.spare(y))):
  match y:
    case Rt.Layout{_, _, +c, _, _, _, _}:
      lit.ok(c)

def slack.ok(y: Rt.Layout) -> V.T(Nt.Nat.fits(Rt.Layout.slack(y))):
  match y:
    case Rt.Layout{_, _, _, +d, _, _, _}:
      lit.ok(d)

def grow.ok(y: Rt.Layout) -> V.T(Nt.Nat.fits(Rt.Layout.grow(y))):
  match y:
    case Rt.Layout{_, _, _, _, _, +f, _}:
      lit.ok(f)

def input.ok(y: Rt.Layout) -> V.T(Nt.Nat.fits(Rt.Layout.input(y))):
  match y:
    case Rt.Layout{_, _, _, _, _, _, +g}:
      lit.ok(g)

def sub.le(a: Nat, b: Nat) -> V.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      K.le.succ(Nat.sub(p, q), p, sub.le(p, q))

# a number that is no more than one that fits
def less.ok(+n: Nat, +m: Nat, +k: U32, e: {U32.to_nat(k) == m : Nat}, h: V.Le(n, m)) -> V.T(Nt.Nat.fits(n)):
  Fit.fits.le(n, k, (%Equal.sym(Nat, U32.to_nat(k), m, e) : V.Le(n, _); h))

def old.ok(y: Rt.Layout, h: V.T(Layout.sums(y))) -> V.T(Nt.Nat.fits(Rt.Layout.old(y))):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      less.ok(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.add(a, b),
        Gl.sum(a, b, U32.to_nat(a), U32.to_nat(b), sums.old(a, b, d, f, h), {==}, {==}), K.le.refl(Nat.add(U32.to_nat(a), U32.to_nat(b))))

# where a small old space ends at most
def small.ok(y: Rt.Layout, +h: V.T(Layout.sums(y))) -> V.T(Nt.Nat.fits(Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y)))):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      +n = Nat.add(U32.to_nat(d), Nat.add(U32.to_nat(a), U32.to_nat(b)))
      less.ok(n, n, U32.add(d, U32.add(a, b)), Gl.sum(d, U32.add(a, b), U32.to_nat(d), Nat.add(U32.to_nat(a), U32.to_nat(b)), sums.slack(a, b, d, f, h), {==},
        Gl.sum(a, b, U32.to_nat(a), U32.to_nat(b), sums.old(a, b, d, f, h), {==}, {==})), K.le.refl(n))

def lim.ok(y: Rt.Layout, h: V.T(Layout.sums(y))) -> V.T(Nt.Nat.fits(Rt.Layout.lim(y))):
  match y:
    case Rt.Layout{+a, +b, +c, +d, _, +f, _}:
      less.ok(Nat.sub(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(c)), Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.add(a, b),
        Gl.sum(a, b, U32.to_nat(a), U32.to_nat(b), sums.old(a, b, d, f, h), {==}, {==}),
        sub.le(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(c)))

def room.ok(y: Rt.Layout) -> V.T(Nt.Nat.fits(Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)))):
  match y:
    case Rt.Layout{_, +b, +c, _, _, _, _}:
      less.ok(Nat.sub(U32.to_nat(b), U32.to_nat(c)), U32.to_nat(b), b, {==}, sub.le(U32.to_nat(b), U32.to_nat(c)))

# n pages have at least n words
def le.words(n: Nat) -> V.Le(n, Nat.mul(n, Nt.Page.words())):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +x = Nat.mul(p, Nt.Page.words())
      Ln.tr(1n+p, Nat.add(1n, x), Nat.add(Nt.Page.words(), x), le.words(p), Gl.le.right(1n, Nt.Page.words(), x, {==}))

# a number that is no more than the words of the first try of a grow
def leap.le(+a: U32, +b: U32, +d: U32, +f: U32, +n: Nat, h: V.T(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(Nat.mul(8n, U32.to_nat(f)), 8192))), le: V.Le(n, Nat.mul(Nat.mul(8n, U32.to_nat(f)), Nt.Page.words()))) -> V.T(Nt.Nat.fits(n)):
  +k = Nat.mul(8n, U32.to_nat(f))
  less.ok(n, Nat.mul(k, Nt.Page.words()), Gl.Pages.words(k), Gl.pages(k, sums.grow(a, b, d, f, h)), le)

def leap.ok(y: Rt.Layout, h: V.T(Layout.sums(y))) -> V.T(Nt.Nat.fits(Rt.Layout.leap(y))):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      leap.le(a, b, d, f, Nat.mul(8n, U32.to_nat(f)), h, le.words(Nat.mul(8n, U32.to_nat(f))))

def le.same(+n: Nat) -> V.Le(n, n):
  K.le.refl(n)

def leap.words.ok(y: Rt.Layout, h: V.T(Layout.sums(y))) -> V.T(Nt.Nat.fits(Nat.mul(Rt.Layout.leap(y), Nt.Page.words()))):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      +n = Nat.mul(Nat.mul(8n, U32.to_nat(f)), Nt.Page.words())
      leap.le(a, b, d, f, n, h, le.same(n))

def words.ok(y: Rt.Layout, h: V.T(Layout.sums(y))) -> V.T(Nt.Nat.fits(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()))):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      +x = U32.to_nat(f)
      leap.le(a, b, d, f, Nat.mul(x, Nt.Page.words()), h, Ln.le.mul(x, Nat.mul(8n, x), Nt.Page.words(), K.le.add(x, Nat.mul(7n, x))))

def again.ok(+y: Rt.Layout, +h: V.T(Layout.fits(y))) -> V.T(Nt.Nat.fits(Rt.Layout.again(y))):
  Fit.fits.le(Rt.Layout.again(y), 4294967295, Gl.again.le(y, 4294967295, K.and.r(Layout.sums(y), Gl.Again.test(y, 4294967295), h)))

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

def lax.con(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +fs: List<&2, Nt.Fun>) -> {Fun.lax(Nt.Fun{f, n, c}, fs) == (Nat.is_lt(n, Nt.Fun.limit()) && X.Ins.lax(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))) : Bool}:
  +b = Cmp.is_lt(Nat.cmp(n, Nt.Fun.limit())) && X.Ins.lax(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))
  %K.lt.cmp(n, Nt.Fun.limit()) : {Fun.lax(Nt.Fun{f, n, c}, fs) == (_ && X.Ins.lax(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))) : Bool}
  K.unfold.eq(Fun.lax(Nt.Fun{f, n, c}, fs), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b))

def fun.strict(d: Nt.Fun, +fs: List<&2, Nt.Fun>, +h: V.T(Fun.lax(d, fs)), g: X.Nums.fit(Fun.nums(d))) -> V.T(U.Fun.is_valid(d, fs)):
  match d:
    case Nt.Fun{+f, +n, +c}:
      +a = Nat.is_lt(n, Nt.Fun.limit())
      +b = X.Ins.lax(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))
      +h2 = {U.truth.is(a && b, (%lax.con(f, n, c, fs) : V.T(_); h)) : {a && b == True{} : Bool}}
      %U.valid.con(f, n, c, fs) : V.T(_)
      V.both(a, Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths())), U.truth(a, K.and.l(a, b, h2)), X.ins.strict(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()), K.and.r(a, b, h2), g))

def ensure.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.ensure(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.ensure(y), F.Prog.funs(y, st, ps), {==}, (leap.ok(y, h), (grow.ok(y), (words.ok(y, h), (leap.words.ok(y, h), ({==}, Unit{}))))))

def reserve.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.reserve(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.reserve(y), F.Prog.funs(y, st, ps), {==}, (lim.ok(y, h), (start.ok(y), (lim.ok(y, h), Unit{}))))

def reserve.from.ok(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.reserve.from(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.reserve.from(y), F.Prog.funs(y, st, ps), {==}, (start.ok(y), Unit{}))

def gather.ok(+y: Rt.Layout, +h: V.T(Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.gather(y), F.Prog.funs(y, st, ps))):
  +a = {old.ok(y, K.and.l(Layout.sums(y), Gl.Again.test(y, 4294967295), h)) : V.T(Nt.Nat.fits(Rt.Layout.old(y)))}
  fun.strict(Rt.Fun.gather(y), F.Prog.funs(y, st, ps), {==}, (start.ok(y), (start.ok(y), (a, (again.ok(y, h), (a, Unit{}))))))

def make.ok(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.room(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.room(y), F.Prog.funs(y, st, ps), {==}, (room.ok(y), (spare.ok(y), Unit{})))

def major.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.major(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.major(y), F.Prog.funs(y, st, ps), {==}, (slack.ok(y), (old.ok(y, h), (old.ok(y, h), (slack.ok(y), (old.ok(y, h), (slack.ok(y), Unit{})))))))

def tidy.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.tidy(y, Rt.Sweep.pages()), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.tidy(y, Rt.Sweep.pages()), F.Prog.funs(y, st, ps), {==}, ({==}, ({==}, ({==}, ({==}, ({==}, (old.ok(y, h), (old.ok(y, h), ({==}, Unit{})))))))))

def tidy.sweep.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.tidy.sweep(y, Rt.Sweep.pages()), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.tidy.sweep(y, Rt.Sweep.pages()), F.Prog.funs(y, st, ps), {==}, ({==}, ({==}, ({==}, (old.ok(y, h), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (old.ok(y, h), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))

def tidy.walk.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.tidy.walk(y, Rt.Sweep.pages()), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.tidy.walk(y, Rt.Sweep.pages()), F.Prog.funs(y, st, ps), {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (old.ok(y, h), ({==}, ({==}, (old.ok(y, h), (old.ok(y, h), ({==}, ({==}, (old.ok(y, h), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))

def alloc.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.alloc(y), F.Prog.funs(y, st, ps))):
  +a = {old.ok(y, h) : V.T(Nt.Nat.fits(Rt.Layout.old(y)))}
  fun.strict(Rt.Fun.alloc(y), F.Prog.funs(y, st, ps), {==}, (input.ok(y), ({==}, ({==}, ({==}, ({==}, (old.ok(y, h), (old.ok(y, h), ({==}, ({==}, ({==}, (slack.ok(y), (old.ok(y, h), (old.ok(y, h), (slack.ok(y), (small.ok(y, h), (old.ok(y, h), Unit{})))))))))))))))))

def done.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.done(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.done(y), F.Prog.funs(y, st, ps), {==}, (lim.ok(y, h), (spare.ok(y), ({==}, ({==}, (lim.ok(y, h), (spare.ok(y), ({==}, ({==}, Unit{})))))))))

# The start of a turn
# -------------------

# the first block of the program takes the input
def Start(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  V.T(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n))

def turn.ok(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps), start: Start(st, ps)) -> V.T(U.Fun.is_valid(Rt.Fun.turn(), F.Prog.funs(y, st, ps))):
  +k = Rt.W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}})
  U.fun.ok(Nt.Fn.rt{Rt.Rt.turn()}, 1n,
    Rt.If1(Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Rt.Go(Rt.Rt.start(), [Rt.L(0n), k]), Sl.Ins.app(False{}, Rt.Reg(Nt.Reg.next()), Rt.L(0n), k)), F.Prog.funs(y, st, ps), {==}, {==},
    ({==}, ({==}, ({==}, ((({==}, ({==}, Unit{})), Fo.jump.in(y, st, ps, named, Nt.Fn.rt{Fs.Prog.start()}, 1n, start)),
      C.app.ok(Rt.Reg(Nt.Reg.next()), False{}, Rt.L(0n), k, 1n, y, st, ps, F.Prog.funs(y, st, ps), {==}, {==}, {==}, {==}))))))

# All of them
# -----------

def Funs.ok(ds: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2(V.T(U.Fun.is_valid(d, fs)), Funs.ok(rest, fs))

def funs.valid(ds: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, h: Funs.ok(ds, fs)) -> V.T(Nt.Fun.all_valid(ds, fs, V.Depths())):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      (a, b) = h
      U.all.con(d, rest, fs, a, funs.valid(rest, fs, b))

# in the order of their numbers
def rt.ok(+y: Rt.Layout, +h: V.T(Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps), start: Start(st, ps)) ->
  Funs.ok(Rt.Runtime.funs.of(y), F.Prog.funs(y, st, ps)):
  +s = {K.and.l(Layout.sums(y), Gl.Again.test(y, 4294967295), h) : V.T(Layout.sums(y))}
  (done.ok(y, s, st, ps), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (ensure.ok(y, s, st, ps), ({==}, ({==}, ({==}, ({==},
    (reserve.ok(y, s, st, ps), (reserve.from.ok(y, st, ps), (gather.ok(y, h, st, ps), (make.ok(y, st, ps), (major.ok(y, s, st, ps), ({==}, ({==},
    ({==}, ({==}, ({==}, (alloc.ok(y, s, st, ps), ({==}, ({==}, (turn.ok(y, st, ps, named, start), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, (tidy.ok(y, s, st, ps), (tidy.sweep.ok(y, s, st, ps), ({==}, ({==}, ({==}, ({==}, (tidy.walk.ok(y, s, st, ps), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

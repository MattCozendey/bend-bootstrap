# selection: the functions of the runtime are valid
# =================================================
#
# In any program of blocks, and for any layout of the memory whose sums have 32 bits.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_num.bend as M
import ../../Runtime/proofs/gc_fits.bend as Fit
import ../../Runtime/proofs/gc_layout.bend as Gl
import ./find.bend as F
import ./valid.bend as V
import ./valid_lax.bend as X
import ./valid_fun.bend as U
import ./valid_code.bend as C

# The numbers of a layout
# -----------------------

def Layout.sums(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, _, d, _, f, _}:
      Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(U32.to_nat(f), 8192))

# each of them
def sums.old(+a: U32, +b: U32, +d: U32, +f: U32, h: V.T(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(U32.to_nat(f), 8192)))) -> V.T(Gl.Sum.fits(a, b)):
  K.and.l(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(U32.to_nat(f), 8192), h)

def sums.slack(+a: U32, +b: U32, +d: U32, +f: U32, h: V.T(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(U32.to_nat(f), 8192)))) -> V.T(Gl.Sum.fits(d, U32.add(a, b))):
  K.and.l(Gl.Sum.fits(d, U32.add(a, b)), M.Times.fits(U32.to_nat(f), 8192), K.and.r(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(U32.to_nat(f), 8192), h))

def sums.grow(+a: U32, +b: U32, +d: U32, +f: U32, h: V.T(Gl.Sum.fits(a, b) && (Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(U32.to_nat(f), 8192)))) -> V.T(M.Times.fits(U32.to_nat(f), 8192)):
  K.and.r(Gl.Sum.fits(d, U32.add(a, b)), M.Times.fits(U32.to_nat(f), 8192), K.and.r(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && M.Times.fits(U32.to_nat(f), 8192), h))

# the sums that the functions of the runtime hold have 32 bits
def Layout.fits(+y: Rt.Layout) -> Bool:
  Layout.sums(y) && Gl.Again.test(y, 4294967295)

def lit.ok(+a: U32) -> V.T(Nt.Nat.fits(U32.to_nat(a))):
  Fit.fits.of(U32.to_nat(a), M.lit.fits(a))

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

def words.ok(y: Rt.Layout, h: V.T(Layout.sums(y))) -> V.T(Nt.Nat.fits(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()))):
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _}:
      less.ok(Nat.mul(U32.to_nat(f), Nt.Page.words()), Nat.mul(U32.to_nat(f), Nt.Page.words()), Gl.Pages.words(U32.to_nat(f)),
        Gl.pages(U32.to_nat(f), sums.grow(a, b, d, f, h)), K.le.refl(Nat.mul(U32.to_nat(f), Nt.Page.words())))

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

def fun.strict(d: Nt.Fun, +fs: List<&2, Nt.Fun>, +h: V.T(Fun.lax(d, fs)), g: X.Nums.fit(Fun.nums(d))) -> V.T(U.Fun.is_valid(d, fs)):
  match d:
    case Nt.Fun{+f, +n, +c}:
      +a = Nat.is_lt(n, Nt.Fun.limit())
      +b = X.Ins.lax(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))
      V.both(a, Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths())), K.and.l(a, b, h), X.ins.strict(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()), K.and.r(a, b, h), g))

def ensure.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.ensure(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.ensure(y), F.Prog.funs(y, st, ps), {==}, (grow.ok(y), (words.ok(y, h), ({==}, Unit{}))))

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
  fun.strict(Rt.Fun.major(y), F.Prog.funs(y, st, ps), {==}, (slack.ok(y), (old.ok(y, h), (slack.ok(y), Unit{}))))

def alloc.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.alloc(y), F.Prog.funs(y, st, ps))):
  +a = {old.ok(y, h) : V.T(Nt.Nat.fits(Rt.Layout.old(y)))}
  fun.strict(Rt.Fun.alloc(y), F.Prog.funs(y, st, ps), {==}, (input.ok(y), ({==}, ({==}, ({==}, ({==}, (a, (a, ({==}, ({==}, ({==}, (small.ok(y, h), (a, Unit{})))))))))))))

def done.ok(+y: Rt.Layout, +h: V.T(Layout.sums(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(U.Fun.is_valid(Rt.Fun.done(y), F.Prog.funs(y, st, ps))):
  fun.strict(Rt.Fun.done(y), F.Prog.funs(y, st, ps), {==}, (lim.ok(y, h), (spare.ok(y), ({==}, ({==}, (lim.ok(y, h), (spare.ok(y), ({==}, ({==}, Unit{})))))))))

# The start of a turn
# -------------------

# the first block of the program takes the input
def Start(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  V.T(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n))

def turn.ok(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps), start: Start(st, ps)) -> V.T(U.Fun.is_valid(Rt.Fun.turn(), F.Prog.funs(y, st, ps))):
  +k = Rt.W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame()})
  U.fun.ok(Nt.Fn.rt{Rt.Rt.turn()}, 1n,
    Rt.If1(Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Rt.Go(Rt.Rt.start(), [Rt.L(0n), k]), Sl.Ins.app(False{}, Rt.Reg(Nt.Reg.next()), Rt.L(0n), k)), F.Prog.funs(y, st, ps), {==}, {==},
    ({==}, ({==}, ({==}, ((({==}, ({==}, Unit{})), F.jump.in(y, st, ps, named, Nt.Fn.rt{Fs.Prog.start()}, 1n, start)),
      C.app.ok(Rt.Reg(Nt.Reg.next()), False{}, Rt.L(0n), k, 1n, y, st, ps, {==}, {==}, {==}))))))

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
  (done.ok(y, s, st, ps), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (ensure.ok(y, s, st, ps), ({==}, ({==}, ({==}, ({==}, (reserve.ok(y, s,
    st, ps), (reserve.from.ok(y, st, ps), (gather.ok(y, h, st, ps), (make.ok(y, st, ps), (major.ok(y, s, st, ps), ({==}, ({==}, ({==}, ({==}, ({==},
    (alloc.ok(y, s, st, ps), ({==}, ({==}, (turn.ok(y, st, ps, named, start), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

# a run in a memory with more pages: the runtime of a lane
# ========================================================
#
# The premise of run (lane_pages.bend) holds for the functions of ../lanes.bend: only Rt.ensure asks for pages, and it asks for some.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./lane_pages.bend as Pg

# the code asks for no pages
def Quiet(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      Quiet(d)
    case Nt.Ins.if{_, _, _, h, m}:
      Quiet(h) && Quiet(m)
    case Nt.Ins.cell{_, _, d}:
      Quiet(d)
    case Nt.Ins.call{_, _, d}:
      Quiet(d)
    case Nt.Ins.fix{_, _, _, _, _, _, d}:
      Quiet(d)
    case Nt.Ins.store{_, _, _, d}:
      Quiet(d)
    case Nt.Ins.set{_, _, d}:
      Quiet(d)
    case Nt.Ins.put{_, _, _, d}:
      Quiet(d)
    case Nt.Ins.grow{_, _}:
      False{}
    case Nt.Ins.flat_get{_, d}:
      Quiet(d)
    case Nt.Ins.flat_set{_, _, d}:
      Quiet(d)
    case Nt.Ins.flat_grow{_, d}:
      Quiet(d)
    case Nt.Ins.jump{_, _}:
      True{}
    case Nt.Ins.goto{_, _}:
      True{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def quiet(c: Nt.Ins, +h: {Quiet(c) == True{} : Bool}) -> Pg.Grows(c):
  match c:
    case Nt.Ins.let{_, d}:
      quiet(d, h)
    case Nt.Ins.if{_, _, _, +a, +b}:
      (quiet(a, K.and.l(Quiet(a), Quiet(b), h)), quiet(b, K.and.r(Quiet(a), Quiet(b), h)))
    case Nt.Ins.cell{_, _, d}:
      quiet(d, h)
    case Nt.Ins.call{_, _, d}:
      quiet(d, h)
    case Nt.Ins.fix{_, _, _, _, _, _, d}:
      quiet(d, h)
    case Nt.Ins.store{_, _, _, d}:
      quiet(d, h)
    case Nt.Ins.set{_, _, d}:
      quiet(d, h)
    case Nt.Ins.put{_, _, _, d}:
      quiet(d, h)
    case Nt.Ins.grow{+e, +d}:
      K.ff(Pg.Grows(Nt.Ins.grow{e, d}), h)
    case Nt.Ins.flat_get{_, d}:
      quiet(d, h)
    case Nt.Ins.flat_set{_, _, d}:
      quiet(d, h)
    case Nt.Ins.flat_grow{_, d}:
      quiet(d, h)
    case Nt.Ins.jump{_, _}:
      Unit{}
    case Nt.Ins.goto{_, _}:
      Unit{}
    case Nt.Ins.ret{_}:
      Unit{}
    case Nt.Ins.trap{}:
      Unit{}

def Fun.code(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

def Quiets(fs: List<&2, Nt.Fun>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Quiet(Fun.code(f)) && Quiets(rest)

def quiets(fs: List<&2, Nt.Fun>, +h: {Quiets(fs) == True{} : Bool}) -> Pg.All(fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{_, _, +c}, +rest}:
      (quiet(c, K.and.l(Quiet(c), Quiets(rest), h)), quiets(rest, K.and.r(Quiet(c), Quiets(rest), h)))

# only the function after j others may ask for pages
def But(j: Nat, fs: List<&2, Nt.Fun>) -> Data:
  match j fs:
    case _ Nil{}:
      Unit
    case 0n Con{f, rest}:
      Sp.And(Pg.Grows(Fun.code(f)), {Quiets(rest) == True{} : Bool})
    case 1n+p Con{f, rest}:
      Sp.And({Quiet(Fun.code(f)) == True{} : Bool}, But(p, rest))

def but(j: Nat, fs: List<&2, Nt.Fun>, h: But(j, fs)) -> Pg.All(fs):
  match j fs h:
    case _ Nil{} _:
      Unit{}
    case 0n Con{Nt.Fun{_, _, +c}, +rest} Tuple{a, b}:
      (a, quiets(rest, b))
    case 1n+p Con{Nt.Fun{_, _, +c}, +rest} Tuple{a, b}:
      (quiet(c, a), but(p, rest, b))

# with functions that ask for no pages behind them, as those of a program
def all.app(fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, a: Pg.All(fs), b: Pg.All(gs)) -> Pg.All(List.append(&2, Nt.Fun, fs, gs)):
  match fs a:
    case Nil{} _:
      b
    case Con{Nt.Fun{_, _, _}, +rest} Tuple{x, t}:
      (x, all.app(rest, gs, t, b))

# in the form of a call
# ---------------------

def not.wrong(+a: Nt.Res, b: Nt.Res, +q: Nat, +p: Nat, h: Pg.Wide(a, b, q, p)) -> Sp.Alt({b == Nt.Res.wrong{} : Nt.Res}, {a == Pg.Res.paged(b, q) : Nt.Res}):
  match b h:
    case Nt.Res.ret{_, _} Tuple{e, _}:
      Inr{e}
    case Nt.Res.trap{} e:
      Inr{e}
    case Nt.Res.wrong{} _:
      Inl{{==}}
    case Nt.Res.more{} e:
      Inr{e}

# LEMMA: the same for a function f of n words
def call(+n: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +all: Pg.All(fs), +l: Pg.Full(s, p)) -> Sp.Alt({Sp.Fn.run(n, f, ws, s, fs) == Nt.Res.wrong{} : Nt.Res}, {Sp.Fn.run(n, f, ws, Pg.State.paged(s, q), fs) == Pg.Res.paged(Sp.Fn.run(n, f, ws, s, fs), q) : Nt.Res}):
  +d = Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws))
  not.wrong(Sp.Fn.run(n, f, ws, Pg.State.paged(s, q), fs), Sp.Fn.run(n, f, ws, s, fs), q, p,
    Pg.coded(d, c => Nt.Ins.run(n, c, ws, Pg.State.paged(s, q), fs), c => Nt.Ins.run(n, c, ws, s, fs), q, p, Pg.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), Pg.find(fs, f, all)), +c => +ok => Pg.run(n, c, ws, s, fs, p, q, le, all, ok, l)))

# The runtime of a lane
# ---------------------

def pages.some(+n: Nat, some: Sp.Le(1n, n)) -> Pg.Some.pages(Nt.Exp.imm{Nt.Wd.num{n}}):
  (n, ({==}, some))

def leap.some(+y: Rt.Layout, +some: Sp.Le(1n, Rt.Layout.grow(y))) -> Sp.Le(1n, Rt.Layout.leap(y)):
  +g = Rt.Layout.grow(y)
  +e = Rt.Layout.extra(y)
  K.le.trans(1n, g, Nat.add(g, Nat.mul(e, g)), some, K.le.add(g, Nat.mul(e, g)))

def ensure(+y: Rt.Layout, +some: Sp.Le(1n, Rt.Layout.grow(y))) -> Pg.Found(Some{Rl.Fun.of(Rt.Fun.ensure(y), y)}):
  (((pages.some(Rt.Layout.leap(y), leap.some(y, some)), ((pages.some(Rt.Layout.grow(y), some), (Unit{}, Unit{})), Unit{}))), Unit{})

# LEMMA: the premise holds for the runtime of a lane
def funs(+y: Rt.Layout, +some: Sp.Le(1n, Rt.Layout.grow(y))) -> Pg.All(Rl.Runtime.funs(y)):
  but(8n, Rl.Runtime.funs(y), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (ensure(y, some), {==}))))))))))

# and with the functions gs behind it
def funs.with(+y: Rt.Layout, +some: Sp.Le(1n, Rt.Layout.grow(y)), +gs: List<&2, Nt.Fun>, +h: {Quiets(gs) == True{} : Bool}) -> Pg.All(List.append(&2, Nt.Fun, Rl.Runtime.funs(y), gs)):
  all.app(Rl.Runtime.funs(y), gs, funs(y, some), quiets(gs, h))

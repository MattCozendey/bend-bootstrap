# roles: the program that a role is built from
# ============================================
#
# To a program p a role adds two homes: a block for each frame that can wait (cut.bend), and the hook, which is stuck here. The ordinary
# law says that the functions of this program are valid. The role has its own function in place of the hook.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../cut.bend as Cu
import ./valid_grow.bend as G
import ./valid_need.bend as N
import ./valid_role.bend as R
import ./valid_site.bend as Si
import ./valid_sub.bend as S

# a main calls the hook as a function, and a helper gives a value to it
def Hook.way(e: Cu.End) -> Fl.Way:
  match e:
    case Cu.End.value{}:
      Fl.Way.fun{False{}}
    case Cu.End.call{}:
      Fl.Way.frame{}

def Hook.words(e: Cu.End) -> Nat:
  match e:
    case Cu.End.value{}:
      3n
    case Cu.End.call{}:
      2n

def Hook.block(e: Cu.End) -> Fl.Block:
  Fl.Block{Cu.Hook.fn(), Hook.way(e), 1n, Fl.Code.stuck{}}

def Parts.more(+ps: List<&2, Fs.Part>, +e: Cu.End) -> List<&2, Fs.Part>:
  List.append(&2, Fs.Part, ps, [Fs.Part{Cu.Home.cuts(), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e))}, Fs.Part{Cu.Home.hook(), [Hook.block(e)]}])

def Prog.more(p: Fs.Prog, +e: Cu.End) -> Fs.Prog:
  match p:
    case Fs.Prog{st, +ps}:
      Fs.Prog{st, Parts.more(ps, e)}

# the function g that a role has for the hook takes as many words
def hook.same(~limits: Cfg.Limits, e: Cu.End, +c: Nt.Ins) -> {R.are.same(Sl.Home.funs(~limits, [Hook.block(e)]), [Nt.Fun{Cu.Hook.fn(), Hook.words(e), c}]) == True{} : Bool}:
  match e:
    case Cu.End.value{}:
      {==}
    case Cu.End.call{}:
      {==}

# The homes
# ---------

def Homes() -> Data:
  List<&2, Nt.Part>

# the functions of the two homes in the program of the ordinary law
def Hooked(~limits: Cfg.Limits, +ps: List<&2, Fs.Part>, +e: Cu.End) -> Homes():
  [Nt.Part{Cu.Home.cuts(), Sl.Home.funs(~limits, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)))}, Nt.Part{Cu.Home.hook(), Sl.Home.funs(~limits, [Hook.block(e)])}]

def Was(~limits: Cfg.Limits, +ps: List<&2, Fs.Part>, +e: Cu.End) -> Homes():
  R.More.parts(Cu.Parts.funs(~limits, ps), Hooked(~limits, ps, e))

# what the ordinary law says of the program p with the two homes. z: the layout of the role
def Law(~limits: Cfg.Limits, +z: Rt.Layout, p: Fs.Prog, +e: Cu.End) -> Data:
  match p:
    case Fs.Prog{+st, +ps}:
      R.Good(R.Cat(Rt.Runtime.funs.of(z), Sl.Home.funs(~limits, st)), Was(~limits, ps, e))

# hs: the homes that the role has for those of ps; f: its hook
def grown(~limits: Cfg.Limits, +hs: Homes(), +ps: List<&2, Fs.Part>, +e: Cu.End, +f: Nt.Fun, +same: V.T(R.are.same(Sl.Home.funs(~limits, [Hook.block(e)]), [f])), g: G.Grown(Cu.Parts.funs(~limits, ps), hs)) ->
  G.Grown(Was(~limits, ps, e), Cu.Homes.role(~limits, hs, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), f)):
  +cs = Sl.Home.funs(~limits, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)))
  R.grown.app(Cu.Parts.funs(~limits, ps), hs, Hooked(~limits, ps, e), [Nt.Part{Cu.Home.cuts(), cs}, Nt.Part{Cu.Home.hook(), [f]}], g,
    (({==}, R.ext.refl(cs, Cu.Home.cuts(), 0n)), (({==}, R.ext.same(Sl.Home.funs(~limits, [Hook.block(e)]), [f], Cu.Home.hook(), 0n, same)), Unit{})))

def each.hook(+a: List<&2, Nt.Fun>, +b: List<&2, Nt.Fun>, +f: Nt.Fun, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +xs: List<&2, Nat>, +s: S.Sub(fs, gs), +h: N.Is(f, 14n, gs, R.Join(ds, xs)),
  o: R.Each([Nt.Part{Cu.Home.cuts(), a}, Nt.Part{Cu.Home.hook(), b}], fs, ds)) -> R.Each([Nt.Part{Cu.Home.cuts(), a}, Nt.Part{Cu.Home.hook(), [f]}], gs, R.Join(ds, xs)):
  match o:
    case Tuple{c, _}:
      (S.are.sub(a, Si.ends(a), fs, gs, ds, xs, s, c), ((h, Unit{}), Unit{}))

# all functions of the homes of the role are valid
def each(~limits: Cfg.Limits, +hs: Homes(), +ps: List<&2, Fs.Part>, +e: Cu.End, +f: Nt.Fun, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +xs: List<&2, Nat>, +s: S.Sub(fs, gs), +h: N.Is(f, 14n, gs, R.Join(ds, xs)),
  o: R.Each(Was(~limits, ps, e), fs, ds), g: R.Each(hs, gs, R.Join(ds, xs))) -> R.Each(Cu.Homes.role(~limits, hs, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), f), gs, R.Join(ds, xs)):
  +cs = Sl.Home.funs(~limits, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)))
  R.each.app(hs, [Nt.Part{Cu.Home.cuts(), cs}, Nt.Part{Cu.Home.hook(), [f]}], gs, R.Join(ds, xs), g,
    each.hook(cs, Sl.Home.funs(~limits, [Hook.block(e)]), f, fs, gs, ds, xs, s, h, R.each.snd(Cu.Parts.funs(~limits, ps), Hooked(~limits, ps, e), fs, ds, o)))

# The hook has its place
# ----------------------

def Funs() -> Data:
  List<&2, Nt.Fun>

def With(ps: Homes(), a: Funs(), b: Funs()) -> Homes():
  R.More.parts(ps, [Nt.Part{Cu.Home.cuts(), a}, Nt.Part{Cu.Home.hook(), b}])

def has.hook(ps: Homes(), +a: Funs(), +b: Funs(), +i: Nt.Home, +no: {Nt.Parts.has(With(ps, a, b), i) == False{} : Bool}) -> {Nt.Home.is_eq(Cu.Home.hook(), i) == False{} : Bool}:
  match ps:
    case Nil{}:
      G.no.l(Nt.Home.is_eq(Cu.Home.hook(), i), False{}, G.no.r(Nt.Home.is_eq(Cu.Home.cuts(), i), Bool.or(Nt.Home.is_eq(Cu.Home.hook(), i), False{}), no))
    case Con{Nt.Part{+h, _}, +rest}:
      has.hook(rest, a, b, i, G.no.r(Nt.Home.is_eq(h, i), Nt.Parts.has(With(rest, a, b), i), no))

def in.hook(ps: Homes(), +a: Funs(), +n: Nat, +c: Nt.Ins, +nm: G.Are(With(ps, a, [Nt.Fun{Cu.Hook.fn(), n, c}]))) -> S.In(Nt.Parts.funs(With(ps, a, [Nt.Fun{Cu.Hook.fn(), n, c}])), Cu.Hook.fn(), n):
  match ps nm:
    case Nil{} +nm:
      +f = {[Nt.Fun{Cu.Hook.fn(), n, c}] : Funs()}
      G.skip(a, f, Cu.Hook.fn(), n, Cu.Home.cuts(), 0n, G.part.named(Cu.Home.cuts(), a, [Nt.Part{Cu.Home.hook(), f}], nm), {==}, G.is.found(f, Cu.Hook.fn(), Cu.Hook.fn(), n, c, {==}))
    case Con{Nt.Part{+i, +fs}, +rest} +nm:
      +b = {[Nt.Fun{Cu.Hook.fn(), n, c}] : Funs()}
      +more = With(rest, a, b)
      G.skip(fs, Nt.Parts.funs(more), Cu.Hook.fn(), n, i, 0n, G.part.named(i, fs, more, nm), has.hook(rest, a, b, i, G.part.new(i, fs, more, nm)), in.hook(rest, a, n, c, G.part.rest(i, fs, more, nm)))

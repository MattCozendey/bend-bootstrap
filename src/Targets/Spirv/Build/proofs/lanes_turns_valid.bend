# The program of a lane without a host is valid
# =============================================
#
# ../../Link/proofs/valid.bend asks of a program without a host that it asks for a fixed count of pages, and for some pages. No code of selection asks for pages (./lanes_asked.bend). The runtime asks for Layout.leap and Layout.grow in Rt.ensure, which a
# fine layout has.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/memory.bend as Mm
import ../../tuning.bend as Tune
import ../../Link/proofs/valid.bend as Va
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/alike_lane.bend as Al
import ./lanes_asked.bend as As
import ./lanes_homes.bend as Lh
import ./lanes_program.bend as Pr

def Funs() -> Data:
  List<&2, Nt.Fun>

def app(+a: Funs(), +b: Funs()) -> Funs():
  List.append(&2, Nt.Fun, a, b)

def some(+n: Nat) -> Bool:
  Va.Exp.is_some(Nt.Exp.imm{Nt.Wd.num{n}})

def succ.of(n: Nat, h: Gc.Lt(0n, n)) -> Hp.Ex(Nat, k => {n == 1n+k : Nat}):
  match n:
    case 0n:
      K.ff(Hp.Ex(Nat, k => {0n == 1n+k : Nat}), h)
    case 1n+(+k):
      (k, {==})

# what Rt.ensure asks for
def Asks(+leap: Nat, +grow: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(some(leap), Bool.and(Bool.and(some(grow), True{}), True{})), True{}), True{})

def runtime.of(+y: Rt.Layout, +g: Hp.Ex(Nat, k => {Rt.Layout.grow(y) == 1n+k : Nat})) -> As.All(Rl.Runtime.funs(y)):
  (+k, +e) = g
  %Equal.sym(Nat, Rt.Layout.grow(y), 1n+k, e) : {Asks(Nat.mul(1n+Rt.Layout.extra(y), _), _) == True{} : Bool}
  {==}

def runtime(+y: Rt.Layout, h: Gc.Layout.fine(y)) -> As.All(Rl.Runtime.funs(y)):
  (_, (_, (_, (_, (g, _))))) = h
  runtime.of(y, succ.of(Rt.Layout.grow(y), g))

def homes(ps: List<&2, Fs.Part>) -> As.All(Nt.Parts.funs(Pr.Parts.both(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{_, +bs}, +rest}:
      As.app(Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest)), As.app(Sl.Blocks.sel(bs), Sl.Blocks.each(Lh.Added(bs)), As.sel(bs), As.each(Lh.Added(bs))), homes(rest))

def All(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Funs():
  app(app(Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)))

def all(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +h: Gc.Layout.fine(y)) -> As.All(All(y, st, ps)):
  As.app(app(Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)), As.app(Rl.Runtime.funs(y), Sl.Blocks.sel(st), runtime(y, h), As.sel(st)), homes(ps))

# valid with a host, so valid without one
def valid(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ds: List<&2, Nat>, +f: Gc.Layout.fine(y), h: {Va.Program.is_valid(True{}, Rp.Source.program(~Tune.layout(), Pr.Source(y, st, ps)), ds) == True{} : Bool}) ->
  {Va.Program.is_valid(False{}, Rp.Source.program(~Tune.layout(), Pr.Source(y, st, ps)), ds) == True{} : Bool}:
  +fs = All(y, st, ps)
  %Equal.sym(Bool, Va.Fun.all_valid(False{}, fs, fs, ds), Va.Fun.all_valid(True{}, fs, fs, ds), As.strict.all(fs, fs, ds, all(y, st, ps, f))) :
    {Bool.and(Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n), Bool.and(Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n), _)) == True{} : Bool}
  h

# LEMMA. ms: the marks of the program, which has a host
def env(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ds: List<&2, Nat>, +top: Nat, +pl: Pl.Places, +ls: Lb.Labels, +ms: Lr.Marks(), +v: Mm.Buffers, +f: Gc.Layout.fine(y), +host: {Lr.Marks.has_host(ms) == True{} : Bool},
  +h: Ic.ProgEnv(Pr.Source(y, st, ps), ds, top, pl, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}, v)) -> Ic.ProgEnv(Pr.Source(y, st, ps), ds, top, pl, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, Con{Lr.Mark.lane{}, ms}}, v):
  (+va, _) = h
  Al.env(Pr.Source(y, st, ps), ds, top, pl, ls, ms, Nt.Fn.rt{0n}, v,
    valid(y, st, ps, ds, f, (%host : {Va.Program.is_valid(_, Rp.Source.program(~Tune.layout(), Pr.Source(y, st, ps)), ds) == True{} : Bool}; va)), h)

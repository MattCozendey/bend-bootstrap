# selection: the program of a module
# ==================================
#
# Compare runtime functions one by one so Bend need not evaluate the input limit.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./spec.bend as Sp
import ../../Runtime/program.bend as Rup

# the lists have the same functions
def Same(as: List<&2, Nt.Fun>, bs: List<&2, Nt.Fun>) -> Data:
  match as bs:
    case Nil{} Nil{}:
      Unit
    case Con{+a, as2} Con{+b, bs2}:
      K.P2({a == b : Nt.Fun}, Same(as2, bs2))
    case _ _:
      Empty

def same.eq(as: List<&2, Nt.Fun>, bs: List<&2, Nt.Fun>, h: Same(as, bs)) -> {as == bs : List<&2, Nt.Fun>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +as2} Con{+b, +bs2}:
      (e, r) = h
      %e : {Con{a, as2} == Con{_, bs2} : List<&2, Nt.Fun>}
      %same.eq(as2, bs2, r) : {Con{a, as2} == Con{a, _} : List<&2, Nt.Fun>}
      {==}
    case Nil{} Con{+b, +bs2}:
      Empty.absurd({Nil{} == Con{b, bs2} : List<&2, Nt.Fun>}, h)
    case Con{+a, +as2} Nil{}:
      Empty.absurd({Con{a, as2} == Nil{} : List<&2, Nt.Fun>}, h)

def runtime.same(~memory: Rt.Layout) -> Same(Rt.Runtime.funs(~memory), Rt.Runtime.funs.of(memory)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def runtime.eq(~memory: Rt.Layout) -> {Rt.Runtime.funs(~memory) == Rt.Runtime.funs.of(memory) : List<&2, Nt.Fun>}:
  same.eq(Rt.Runtime.funs(~memory), Rt.Runtime.funs.of(memory), runtime.same(~memory))

# the same for a layout y in another spelling. A checker then compares two layouts, and not two runtimes
def runtime.eq.at(~memory: Rt.Layout, +y: Rt.Layout, ey: {memory == y : Rt.Layout}) -> {Rt.Runtime.funs(~memory) == Rt.Runtime.funs.of(y) : List<&2, Nt.Fun>}:
  %ey : {Rt.Runtime.funs(~memory) == Rt.Runtime.funs.of(_) : List<&2, Nt.Fun>}
  runtime.eq(~memory)

# what Select and Runtime make of a program, with the layout y
def Source.of(+y: Rt.Layout, st: List<&2, Fl.Block>, ps: List<&2, Fs.Part>) -> Rup.Source:
  Rup.Source{Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)}

# the sources c and d have the same parts
def Source.same(c: Rup.Source, d: Rup.Source) -> Data:
  match c d:
    case Rup.Source{+a, +b, +e} Rup.Source{+x, +y, +z}:
      K.P2({a == x : List<&2, Nt.Fun>}, K.P2({b == y : List<&2, Nt.Fun>}, {e == z : List<&2, Nt.Part>}))

def source.same(c: Rup.Source, d: Rup.Source, h: Source.same(c, d)) -> {c == d : Rup.Source}:
  match c d:
    case Rup.Source{+a, +b, +e} Rup.Source{+x, +y, +z}:
      (f, (g, i)) = h
      %f : {Rup.Source{a, b, e} == Rup.Source{_, y, z} : Rup.Source}
      %g : {Rup.Source{a, b, e} == Rup.Source{a, _, z} : Rup.Source}
      %i : {Rup.Source{a, b, e} == Rup.Source{a, b, _} : Rup.Source}
      {==}

def source.eq(~memory: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Raw.Prog.sel(~memory, Fs.Prog{st, ps}) == Source.of(memory, st, ps) : Rup.Source}:
  source.same(Raw.Prog.sel(~memory, Fs.Prog{st, ps}), Source.of(memory, st, ps), (runtime.eq(~memory), ({==}, {==})))

# the same for a layout y in another spelling. A checker then compares two layouts, and not two programs
def source.eq.at(~memory: Rt.Layout, +y: Rt.Layout, ey: {memory == y : Rt.Layout}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Raw.Prog.sel(~memory, Fs.Prog{st, ps}) == Source.of(y, st, ps) : Rup.Source}:
  %ey : {Raw.Prog.sel(~memory, Fs.Prog{st, ps}) == Source.of(_, st, ps) : Rup.Source}
  source.eq(~memory, st, ps)

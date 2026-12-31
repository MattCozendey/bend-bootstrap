# Drive: the code of the whole book waits for the same
# ====================================================
#
# When a book has a cut, its code is another one (../../Code/impl.bend: Code.whole). A frame of it waits for a
# list exactly when the frame does.

import Base
import ../../Code/impl.bend as Cd
import ../impl.bend as Dr

def any.r(+a: Bool, -b: Bool, -c: Bool, e: {b == c : Bool}) -> {Dr.Bool.any(a, u => b) == Dr.Bool.any(a, u => c) : Bool}:
  Equal.cong(Bool, Bool, z => Dr.Bool.any(a, u => z), b, c, e)

def cut(m: Maybe<&2, Nat>, -f: Nat -> Bool, -g: Nat -> Bool, h: @+i: Nat -> {f(i) == g(i) : Bool}) -> {Dr.List.waits.cut(m, f) == Dr.List.waits.cut(m, g) : Bool}:
  match m:
    case Some{+i}:
      h(i)
    case None{}:
      {==}

def two(-a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == c : Bool}, f: {b == d : Bool}) -> {Dr.Bool.any(a, u => b) == Dr.Bool.any(c, u => d) : Bool}:
  %e : {Dr.Bool.any(a, u => b) == Dr.Bool.any(_, u => d) : Bool}
  %f : {Dr.Bool.any(a, u => b) == Dr.Bool.any(a, u => _) : Bool}
  {==}

# FACT
def waits(c: Cd.Code, +l: Nat) -> {Dr.List.waits(Cd.Code.whole(c), l) == Dr.List.waits(c, l) : Bool}:
  match c:
    case Cd.Code.open{+a, +d}:
      any.r(Dr.Atom.is_loc(a, l), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l), waits(d, l))
    case Cd.Code.con{_, +a, +d}:
      any.r(Dr.Atom.is_loc(a, l), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l), waits(d, l))
    case Cd.Code.pap{_, _, +a, +d}:
      any.r(Dr.Atom.is_loc(a, l), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l), waits(d, l))
    case Cd.Code.more{+a, +d, _}:
      any.r(Dr.Atom.is_loc(a, l), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l), waits(d, l))
    case Cd.Code.push{+f, +as, +d}:
      two(Dr.List.waits.cut(Dr.Atoms.find(as, l), i => Dr.List.waits(Cd.Code.whole(f), i)), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits.cut(Dr.Atoms.find(as, l), i => Dr.List.waits(f, i)), Dr.List.waits(d, l),
        cut(Dr.Atoms.find(as, l), i => Dr.List.waits(Cd.Code.whole(f), i), i => Dr.List.waits(f, i), +i => waits(f, i)), waits(d, l))
    case Cd.Code.cut{+as, +d}:
      cut(Dr.Atoms.find(as, l), i => Dr.List.waits(Cd.Code.whole(d), i), i => Dr.List.waits(d, i), +i => waits(d, i))
    case Cd.Code.tup{_, _, _, +d}:
      waits(d, l)
    case Cd.Code.clo{_, _, _, +d}:
      waits(d, l)
    case Cd.Code.exp{_, _, +d}:
      waits(d, l)
    case Cd.Code.split{_, _, +d}:
      waits(d, l)
    case Cd.Code.unpair{_, +d}:
      waits(d, l)
    case Cd.Code.data{_, +d}:
      waits(d, l)
    case Cd.Code.rfl{_, +d}:
      waits(d, l)
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

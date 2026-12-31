# The program of the state and its code
# =====================================
#
# Linked of lanes_loaded.bend, for a program g as lanes_now.bend has it.

import Base
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Book/impl.bend as Bk
import ../../tuning.bend as Tune
import ../group.bend as Bg
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_now.bend as N

# the code is that of the bodies of q, and g has the places and the numbers of its functions, their marks, and how many registers there are
def Linked(g: N.Prog, +code: List<&2, U32>, +q: Fs.Prog) -> Data:
  match g:
    case N.Prog{_, +n, +y, +top, +two, +ms}:
      Ld.Linked(n, y, top, two, ms, code, q)

# the program that the compiler makes, for the homes hs of the book
def Of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> N.Prog:
  N.Prog{Fs.Prog.blocks(Ld.Joined(n, ds, hs)), Lk2.Nums(Ld.Got(n, ds), True{}, Ld.MarksOf(n, ds, hs)), Bg.Layout(), Lk2.Top(Ld.Got(n, ds)), Nat.double(Lk2.Top(Ld.Got(n, ds))), Ld.MarksOf(n, ds, hs)}

# LAW: the code of the compiler is linked with it
def linked(+n: Nat, +ds: List<&2, Bk.Def>, +code: List<&2, U32>, +e: {Bg.Program.code(Ld.Got(n, ds), True{}, Lk2.Top(Ld.Got(n, ds))) == Some{code} : Maybe<&2, List<&2, U32>>}) ->
  Hp.Ex(List<&2, Nt.Home>, hs => Gc.And(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), Linked(Of(n, ds, hs), code, Ld.Joined(n, ds, hs)))):
  Ld.linked(n, ds, code, e)

# roles: the functions of a role are valid code
# =============================================
#
# A role adds functions of its own after the ones of the runtime and those that start the program. A
# linker takes the program with them when it is valid (Nt.Program.is_valid).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../codec.bend as Cd

# LAW: they call nothing, so any bounds are right
law codec.valid:
  for +b: Nat
  for +fs: List<&2, Nt.Fun>
  for +ds: List<&2, Nat>
  for +linked: Gc.Funs.in(Cd.Codec.funs(b), fs)
  {Nt.Fun.all_valid(Cd.Codec.funs(b), fs, ds) == True{} : Bool}

# LAW: a valid program stays valid with more functions gs at the end of its first part, when these are valid in the new program.
# So each group of functions is proven alone, and a new one changes nothing here
law more.valid:
  for +rs: List<&2, Nt.Fun>
  for +ps: List<&2, Nt.Part>
  for +alloc: Nat
  for +run: Nat
  for +ws: List<&2, Nt.Wd>
  for +pages: Nat
  for +ds: List<&2, Nat>
  for +all: {List.length(&2, Nat, ds) == List.length(&2, Nt.Fun, rs) : Nat}
  for +old: {Nt.Program.is_valid(Nt.Program{Con{Nt.Part{Nt.Home.rt{}, rs}, ps}, alloc, run, ws, pages}, ds) == True{} : Bool}
  for +gs: List<&2, Nt.Fun>
  for +es: List<&2, Nat>
  for +named: {Nt.Fun.are_of(gs, Nt.Home.rt{}, List.length(&2, Nt.Fun, rs)) == True{} : Bool}
  for +new: {Nt.Fun.all_valid(gs, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, gs), Nt.Parts.funs(ps)), List.append(&2, Nat, ds, es)) == True{} : Bool}
  {Nt.Program.is_valid(Nt.Program{Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, gs)}, ps}, alloc, run, ws, pages}, List.append(&2, Nat, ds, es)) == True{} : Bool}

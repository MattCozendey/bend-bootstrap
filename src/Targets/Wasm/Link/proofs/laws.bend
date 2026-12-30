# Link: the laws of sessions
# ==========================
#
# From what the linker guarantees of the module of a source (Li.of), the three laws of
# ../spec.bend.

import Base
import ../../tuning.bend as Tune
import ../../../../Compiler/Native/impl.bend as Nt
import ../spec.bend as Ls
import ./source.bend as So
import ./session_of.bend as Se
import ./linked.bend as Li
import ../../../../Compiler/Runtime/program.bend as Rup

def Valid(-c: Rup.Source, -ds: List<&2, Nat>) -> Data:
  {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}

def Ls.a_session_ends_only_as_its_program_does(c, ds, w, valid, made, f, i, as, m, gs, a, cs, x):
  +v = {valid : Valid(c, ds)}
  Se.ends_only(c, ds, w, v, Li.of(c, ds, w, v, made), f, i, as, m, gs, a, cs, x)

def Ls.a_session_ends_when_its_program_does(c, ds, w, valid, made, n, as):
  +v = {valid : Valid(c, ds)}
  Se.ends_when(c, ds, w, v, Li.of(c, ds, w, v, made), n, as)

def Ls.a_session_is_in_the_subset(c, ds, w, valid, made, f, i, as, eng):
  +v = {valid : Valid(c, ds)}
  So.session(c, ds, w, v, Li.of(c, ds, w, v, made), f, i, as, eng)

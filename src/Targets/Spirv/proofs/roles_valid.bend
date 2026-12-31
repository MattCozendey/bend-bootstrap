# spirv: the programs of a pair are valid in the memory of this target
# =====================================================================

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Select/proofs/valid.bend as V
import ../../shared/roles/main.bend as Ma
import ../../shared/roles/slots.bend as Ss
import ../../shared/roles/worker.bend as Wo
import ../../shared/roles/proofs/valid_fine.bend as F
import ../../shared/roles/proofs/valid_main.bend as M
import ../../shared/roles/proofs/valid_roles.bend as R
import ../../shared/roles/proofs/valid_work.bend as W
import ../../Pair/tuning.bend as Tu
import ../tuning.bend as Tune

def fine() -> F.Fine(Ss.Layout.role(Tune.layout()), Ss.Slots.of(Tune.layout())):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))), ({==}, ({==}, {==})))

# FACTS: for the main that offers calls, and for the helper
def main(+p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) ->
  {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), src), M.Depths(~Tune.limits(), p)) == True{} : Bool}:
  R.main(~Tune.layout(), ~Tune.limits(), {==}, fine(), p, ok, src, e)

def worker(+p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) ->
  {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), src), W.Depths(~Tune.limits(), p)) == True{} : Bool}:
  R.worker(~Tune.layout(), ~Tune.limits(), {==}, fine(), p, ok, src, e)

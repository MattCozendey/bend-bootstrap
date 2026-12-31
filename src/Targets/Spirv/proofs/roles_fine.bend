# spirv: the roles of a pair are ones that the laws are about, in the memory of this target
# ========================================================================================

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Runtime/proofs/gc_layout.bend as Gl
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../shared/roles/main.bend as Ma
import ../../shared/roles/slots.bend as Ss
import ../../shared/roles/worker.bend as Wo
import ../../shared/roles/proofs/role_fine.bend as R
import ../../Pair/tuning.bend as Tu
import ../tuning.bend as Tune

def layout() -> Gc.Layout.fine(Ss.Layout.role(Tune.layout())):
  Gl.fine(Ss.Layout.role(Tune.layout()), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# FACTS: the main that offers calls, and the helper
def main(+p: Fs.Prog, +ok: R.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat) ->
  R.Role.fine(R.Main.role(~Tune.layout(), ~Tune.limits(), p, src, q, max)):
  R.main(~Tune.layout(), ~Tune.limits(), p, R.layout.at(~Tune.layout(), Tune.layout(), {==}, layout()), ok, src, e, q, max)

def worker(+p: Fs.Prog, +ok: R.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat) ->
  R.Role.fine(R.Work.role(~Tune.layout(), ~Tune.limits(), p, src, q, max)):
  R.worker(~Tune.layout(), ~Tune.limits(), p, R.layout.at(~Tune.layout(), Tune.layout(), {==}, layout()), ok, src, e, q, max)

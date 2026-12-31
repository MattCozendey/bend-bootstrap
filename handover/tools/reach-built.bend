import Base
import ../../src/Targets/shared/roles/proofs/steps.bend as Sp
import ../../src/Targets/Wasm/tuning.bend as Tune
import ../../src/Targets/Spirv/tuning.bend as Stu
import ../../src/Compiler/Drive/proofs/run_prog.bend as P1
import ../../src/Compiler/Drive/proofs/prog_whole.bend as P2
import ../../src/Compiler/Drive/proofs/prog_room.bend as P3
import ../../src/Targets/shared/roles/proofs/names_fine.bend as P4
import ../../src/Targets/shared/roles/proofs/run_safe.bend as X
import ../../src/Targets/shared/roles/proofs/built.bend as Y

def main() -> Sp.Safe.law(~Tune.limits()) & Sp.Safe.law(~Stu.limits()):
  a = Y.main.wasm()
  b = Y.main.spirv()
  c = Y.worker.wasm()
  d = Y.worker.spirv()
  (X.wasm(), X.spirv())

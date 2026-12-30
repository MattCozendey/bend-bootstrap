import Base
import ../../../Compiler/Runtime/proofs/gc_layout.bend as Gl
import ../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../../Compiler/Select/proofs/valid_rt.bend as R
import ../tuning.bend as Tune
import ./layout.bend as Sp

def Sp.layout():
  (Gl.fine(Tune.layout(), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    Gl.fixed.le(Tune.layout(), 1050000, {==}, {==}))

def memory(u: Unit) -> Lm.Memory:
  match u:
    case Unit{}:
      Lm.Memory{Tune.layout(), Sp.layout(), R.fits.of(Tune.layout(), {==}), Rm.start(32, {==}, {==})}

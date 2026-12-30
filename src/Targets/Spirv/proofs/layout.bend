import Base
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../tuning.bend as Tune

# LAW: The layout satisfies the collector and contributes at most 1050000 fixed words.
law layout:
  Gc.And(Gc.Layout.fine(Tune.layout()), Gc.Le(Gc.Need.fixed(Tune.layout()), U32.to_nat(1050000)))

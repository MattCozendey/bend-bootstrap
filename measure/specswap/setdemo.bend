# Insertion sort followed by deduplication, with a proof of Set.Spec.
import Base
import ../../src/Theory/specs.bend as S
import ../../src/Theory/proofs/specs.bend as Sp
import ./demo.bend as D

def uniq(xs: D.Us()) -> D.Us():
  S.Set.dedup(D.isort(xs))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  D.Us.bytes(uniq(D.Us.of(i)))

def uniq.meets(+xs: D.Us()) -> S.Set.Spec(xs, uniq(xs)):
  Sp.set.of(xs, D.isort(xs), D.isort.meets(xs))

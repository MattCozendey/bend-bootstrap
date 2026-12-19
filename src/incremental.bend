import Base
import ./Compiler/Fast/Session/proof.bend as Verified
import ./Compiler/Fast/Session/impl.bend as Session
import ./Compiler/Fast/Session/wire.bend as Wire

def main(input: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Session.compile(Wire.read(input))

# Each framed output is the ordinary compiler's result for the ordered
# decoded Book after all edits through that publication.
def correct(+input: List<&2, Word(8n)>) ->
  {main(input) == Verified.fresh(Wire.read(input)) : List<&2, Word(8n)>}:
  Verified.equivalent(Wire.read(input))

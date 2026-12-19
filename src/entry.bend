# Verify the compiler-only assembly pass separately so its proof terms
# do not enter the self-hosted compiler's own serialized input.
import Base
import ./Compiler/Fast/Build/proof.bend as Build
import ./Compiler/Fast/Writer/proof.bend as Writer
import ./Compiler/Fast/Retrieval/proof.bend as Retrieval
import ./Compiler/Fast/Index/proof.bend as Index
import ./Compiler/Fast/State/proof.bend as State
import ./Compiler/Fast/Entry/binary.bend as Execution
import ./Compiler/Fast/Entry/load.bend as Loading
import ./Compiler/Fast/Entry/link.bend as Link

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Link.main(p)

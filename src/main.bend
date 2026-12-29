# compiler: the program that the interpreter runs (README 2.5)
# =============================================================
#
# main is our own compiler: it takes the bytes of a book, as the Lean writer
# writes them, and gives the bytes of its WASM module. The laws of Compiler/Wasm/spec.bend
# and their proofs (Compiler/Wasm/proof.bend) are in this file's book, so that a book that
# --verdict accepts for this file holds them. So are the laws of the log and of the origins
# (Compiler/Wasm/Build/spec.bend), and that the incremental compile gives what a fresh one gives
# (Incremental/Engine/spec.bend), and the laws of the compile server (Session/Server/spec.bend).
# So are the laws of the solver and of its program with commands (Law.All of Solver/Program/spec.bend, with the laws of
# Solver/Core/solver_laws.bend), which the Lean files of src/Solver ask of the book, and that no silent solver meets
# them (Solver/Core/proofs/solver_ties.bend). So is the proof that a part of a book with calls swapped by its laws gives
# what the whole book gives (Claim.whole of Theory/parts.bend). So is the law of the compiler with its own parser
# (Front/Gate/spec.bend): a module comes from a good part. So are the laws that no def that is not opaque rests on an opaque
# body: of the core (Law.Seals of Solver/Core/laws.bend), of the solver's program (Law.Found.Seals of
# Solver/Program/spec.bend) and of the parser's gate (Law.Module.Seals of Front/Gate/spec.bend). And so is the program of
# front.bend itself, so that trusted_front (src/Solver/Front.lean) speaks of the parser that runs, and not of any parser.
# And so is the proof that a module for a book with its fast swaps is right for the book of the source
# (Compiler/Wasm/Fast/proofs/transport.bend), and that a value of a type that holds no array holds none
# (Compiler/Facts/proofs/types_law.bend).

import Base
import ./Compiler/Wasm/impl.bend as C
import ./Compiler/Wasm/proof.bend as P
import ./Compiler/Spirv/proof.bend as SpirvProof
import ./Compiler/Wasm/Build/proof.bend as BuildProof
import ./Compiler/Wasm/Build/proofs/walk_orig.bend as OriginProof
import ./Compiler/Facts/proofs/types_law.bend as FactsProof
import ./Compiler/Wasm/Fast/proofs/transport.bend as FastProof
import ./Incremental/Engine/proof.bend as IncrementalProof
import ./Session/proof.bend as SessionProof
import ./Session/Server/proof.bend as ServerProof
import ./Session/Server/impl.bend as Server
import ./Solver/Program/proofs/main.bend as SolverProgram
import ./Solver/Core/proofs/solver_ties.bend as SolverTies
import ./Solver/Core/proofs/seal_proof.bend as SealProof
import ./Theory/proofs/part_whole.bend as TheoryProof
import ./Theory/proofs/specs.bend as SpecsProof
import ./Front/Gate/proof.bend as GateProof
import ./Front/Emit/proofs/uses.bend as EmitUses
import ./Front/Load/proofs.bend as LoadProof
import ./Demand/proof.bend as DemandProof
import ./front.bend as Front

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  C.Compiler.compile(p)

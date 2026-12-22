# compiler: the program that the interpreter runs (README 2.5)
# =============================================================
#
# main is our own compiler: it takes the bytes of a book, as the Lean writer
# writes them, and gives the bytes of its WASM module. The laws of Compiler/spec.bend
# and their proofs (Compiler/proof.bend) are in this file's book, so that a book that
# --verdict accepts for this file holds them. So are the laws of the log and of the origins
# (Compiler/Build/spec.bend), and that the incremental compile gives what a fresh one gives
# (Incremental/Engine/spec.bend), and that the WASM model gives what the model before it gave on that
# one's modules (Wasm/spec.bend).

import Base
import ./Compiler/impl.bend as C
import ./Compiler/proof.bend as P
import ./Compiler/Build/proof.bend as BuildProof
import ./Compiler/Build/proofs/walk_orig.bend as OriginProof
import ./Incremental/Engine/proof.bend as IncrementalProof
import ./Session/proof.bend as SessionProof
import ./Wasm/proofs/simulation.bend as WasmSimulation
import ./Session/Server/impl.bend as Server

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  C.Compiler.compile(p)

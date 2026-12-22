# compiler: the program that the interpreter runs (README 2.5)
# =============================================================
#
# main is our own compiler: it takes the bytes of a book, as the Lean writer
# writes them, and gives the bytes of its WASM module. The laws of Compiler/spec.bend
# and their proofs (Compiler/proof.bend) are in this file's book, so that a book that
# --verdict accepts for this file holds them.

import Base
import ./Compiler/impl.bend as C
import ./Compiler/proof.bend as P
import ./Compiler/Codegen/sem_bapps.bend as LawFillBapps
import ./Compiler/Codegen/sem_dtail.bend as LawFillDtail
import ./Supercompiler/tier1_opt_proof.bend as SuperOptProof
import ./Supercompiler/driving_fold_proof.bend as DrivingFoldProof
import ./Supercompiler/space_proof.bend as SpaceProof
import ./Supercompiler/Scc/proof.bend as SccProof
import ./Incremental/Trie/proof.bend as TrieProof
import ./Incremental/Engine/proof.bend as EngineProof
import ./Session/proof.bend as SessionProof
import ./Session/opt_proof.bend as SessionOptProof
import ./Session/Server/proof.bend as SessionServerProof
import ./Backend/Value/proof.bend as BackendValueProof
import ./Backend/Ir/proof.bend as BackendIrProof
import ./Backend/WasmEmit/module_proof.bend as WasmEmitModuleProof
import ./Backend/Lower/byteslice_proof.bend as ByteSliceProof
import ./Backend/Lower/byteslice_sem_proof.bend as ByteSliceSemProof
import ./Backend/Lower/e2e_bridge_proof.bend as NativeE2EProof
import ./Backend/Lower/flat_proof.bend as FlatProof
import ./Backend/Lower/flat_bump_proof.bend as FlatBumpProof
import ./Backend/Router/proof.bend as RouterProof
import ./Backend/Router/multi_def_proof.bend as MultiDefProof
import ./Backend/Router/session_e2e_proof.bend as SessionE2EProof
import ./Backend/Router/session_rc_proof.bend as SessionRcProof

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  C.Compiler.compile(p)

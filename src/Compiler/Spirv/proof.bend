# compiler: the proofs of the SPIR-V laws of README 2.5 and 3.2
# =============================================================
#
# Brings together the proofs of every law of the SPIR-V target:
#   Machine/proofs/host/proof.bend (L1-L7, host model and floats),
#   Link/proofs/laws.bend (L8, Native to the machine),
#   Build/proofs/{walk_prog,plain_code,plain_frames,status}.bend (L9, Build/program.bend),
#   proofs/laws.bend (the four laws of src/Compiler/Spirv/spec.bend).

import Base
import ./Machine/proofs/host/proof.bend as HostProof
import ./Link/proofs/laws.bend as LinkProof
import ./Build/proofs/walk_prog.bend as WalkProg
import ./Build/proofs/plain_code.bend as PlainCode
import ./Build/proofs/plain_frames.bend as PlainFrames
import ./Build/proofs/status.bend as StatusProof
import ./proofs/laws.bend as LawsProof

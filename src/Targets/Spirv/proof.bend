# compiler: the proofs of the SPIR-V laws of README 2.5 and 3.2
# =============================================================
#
# Brings together the proofs of every law of the SPIR-V target:
#   Machine/proofs/host/proof.bend (L1-L7, host model and floats),
#   Machine/proofs/lanes.bend (lane stack layout and bounds),
#   Link/proofs/patches.bend (incremental steps, patch application and host synchronization),
#   Link/proofs/laws.bend (L8, Native to the machine),
#   Build/proofs/{walk_prog,plain_code,plain_frames,status}.bend (L9, Build/program.bend),
#   Build/proofs/origin.bend (where each function comes from),
#   Session/Server/proofs/{spirv,reuse_spirv}.bend (what a client of the compile server gets, and what a compile makes again),
#   proofs/edits.bend (the laws of edits and of a client),
#   proofs/laws.bend (the other laws of src/Targets/Spirv/spec.bend).

import Base
import ./Machine/proofs/host/proof.bend as HostProof
import ./Machine/proofs/lanes.bend as LanesProof
import ./Link/proofs/laws.bend as LinkProof
import ./Link/proofs/patches.bend as PatchProof
import ./Build/proofs/walk_prog.bend as WalkProg
import ./Build/proofs/plain_code.bend as PlainCode
import ./Build/proofs/plain_frames.bend as PlainFrames
import ./Build/proofs/status.bend as StatusProof
import ./proofs/laws.bend as LawsProof
import ./Build/proof.bend as BuildProof
import ./Build/proofs/origin.bend as OriginProof
import ../../Session/Server/proofs/spirv.bend as ServerProof
import ../../Session/Server/proofs/reuse_spirv.bend as ReuseProof
import ./proofs/edits.bend as EditProof

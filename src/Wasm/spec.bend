# wasm: what the model keeps of the old one
# ===========================================
#
# On every module that the old model (Wasm/i32/impl.bend, the part of WASM that the
# compiler's proofs are about) runs, the model (impl.bend) gives the same
# outcome, on the engine of the same choices. So the laws of README 2.5,
# proven of the old model, hold of the model (Compiler/proof.bend).

import Base
import ./impl.bend as Wa
import ./i32/impl.bend as Old

def Sim.pages.if(le: Bool, n: Nat) -> U32:
  match le:
    case True{}:
      U32.from_nat(n)
    case False{}:
      65536

# the old engine's pages, of the engine's pages m: as many, up to 2^16, the
# most that a memory of the old model can have
def Sim.pages(m: Word(64n)) -> U32:
  +n = Word.to_nat(64n, m)
  Sim.pages.if(Nat.is_le(n, 65536n), n)

# the old engine of the engine's choices: its pages, its answers to grows,
# its acceptance of the module and its answers to calls; the old model takes
# no bits
def Sim.engine(e: Wa.Wasm.Engine) -> Old.Wasm.Engine:
  match e:
    case Wa.Wasm.Engine{+m, gs, a, cs, _}:
      Old.Wasm.Engine{Sim.pages(m), gs, a, cs}

# the outcome of the old outcome
def Sim.outcome(o: Old.Wasm.Outcome) -> Wa.Wasm.Outcome:
  match o:
    case Old.Wasm.Outcome.result{bs}:
      Wa.Wasm.Outcome.result{bs}
    case Old.Wasm.Outcome.out_of_memory{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Old.Wasm.Outcome.out_of_stack{}:
      Wa.Wasm.Outcome.out_of_stack{}
    case Old.Wasm.Outcome.refused{}:
      Wa.Wasm.Outcome.refused{}
    case Old.Wasm.Outcome.no_result{}:
      Wa.Wasm.Outcome.no_result{}
    case Old.Wasm.Outcome.unsupported{}:
      Wa.Wasm.Outcome.unsupported{}
    case Old.Wasm.Outcome.trap{}:
      Wa.Wasm.Outcome.trap{}
    case Old.Wasm.Outcome.not_done{}:
      Wa.Wasm.Outcome.not_done{}

# CLAIM, simulation: a run of the bytes w that the old model does not call
# unsupported gives, in the model, what it gives in the old one, in the same
# fuel f, on every input i and engine e
law simulation:
  for +f: Nat
  for +w: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +e: Wa.Wasm.Engine
  for ok: {Old.Wasm.run(f, w, i, Sim.engine(e)) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}
  {Wa.Wasm.run(f, w, i, e) == Sim.outcome(Old.Wasm.run(f, w, i, Sim.engine(e))) : Wa.Wasm.Outcome}

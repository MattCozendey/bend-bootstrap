# Compiler-only assembly pass. Its input is the result of compiling
# write(prune B) for the trusted compiler Book B.
import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/impl.bend as C
import ./install.bend as L

def encode(m: Maybe<&2, W.Wasm.Module>) -> List<&2, Word(8n)>:
  match m:
    case None{}: []
    case Some{m}: C.Wasm.encode(L.install(m))

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  encode(W.Wasm.decode.module(p))

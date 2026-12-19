# compiler: the program that the interpreter runs (AGENTS.md 3.6.6)
# =================================================================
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

import ./Shared/shared.bend as Sd
import ./Compiler/Fast/Session/impl.bend as Session
import ./Compiler/Fast/Session/wire.bend as Wire
import ./Compiler/Fast/Session/proof.bend as Verified

# The shipped entry. All Books start with 11. A session has one
# reserved leading byte, stripped before the batch decoder runs.
def select_mode(session: Bool, +tag: Word(8n), +tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match session:
    case False{}: C.Compiler.compile(tag <> tail)
    case True{}: Session.compile(Wire.read(tail))

def dispatch(+request: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match request:
    case Nil{}: C.Compiler.compile([])
    case Con{+tag, +tail}: select_mode(Sd.Byte.is_eq(tag, Sd.Byte.from_u32(255)), tag, tail)

def replay(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Verified.fresh(Wire.read(p))

def ordinary(+p: List<&2, Word(8n)>) ->
  {dispatch(WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}} <> p) == C.Compiler.compile(WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}} <> p) : List<&2, Word(8n)>}:
  {==}

def incremental(+p: List<&2, Word(8n)>) ->
  {dispatch(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}} <> p) == replay(p) : List<&2, Word(8n)>}:
  Verified.equivalent(Wire.read(p))

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  dispatch(p)

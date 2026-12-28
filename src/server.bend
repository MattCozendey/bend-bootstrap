# compile server: the program that keeps a book and compiles it again after each edit
# ===================================================================================
#
# main is a session (README 1.3): the input and the responses of the host are the commands
# (Session/Server/impl.bend), and each request that it makes of the host is the reply to one.
# The laws of Session/Server/spec.bend say what a client gets from the replies. They are in
# the book of src/main.bend, which has the same defs, so this file needs no proofs.

import Base
import ./Compiler/Wasm/impl.bend as C
import ./Compiler/Build/impl.bend as Bd
import ./Session/Server/impl.bend as Sv

# A session asks its host with a constructor whose name is Do (Session/impl.bend). In the book of
# this program only the names of this file have no path before them. So its type is here
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def main(i: List<&2, Word(8n)>) -> Live:
  Sv.Server.session(~Live, ~(r => k => Do{r, k}), ~End{}, U32.to_nat(4294967295), Sv.Server.open(Bd.Own{}, C.Compiler.fuel()), i)

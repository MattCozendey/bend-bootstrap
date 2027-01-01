# On-demand supercompiler server: the program
# ===========================================
#
# main is a session (README 1.3): each input is a command of src/Demand/impl.bend, and each request
# that it makes of the host is the reply. All kept state (front index/memo, proven solver session,
# per-def costs/hints, incremental compiler engine, and resumable fuel cursor) lives inside this
# Bend session.

import Base
import ./Demand/impl.bend as Dm
import ./Demand/wasm.bend as Wd

# A session asks its host with a constructor whose name is Do (Session/impl.bend). In the book of
# this program only the names of this file have no path before them. So its type is here.
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def main(i: List<&2, Word(8n)>) -> Live:
  Dm.Server.session(~Wd.Engine(), ~Wd.Server.step, ~Live, ~(r => k => Do{r, k}), ~End{}, U32.to_nat(4294967295),
    Dm.Demand.open(~Wd.Engine(), ~Wd.Engine.open), i)

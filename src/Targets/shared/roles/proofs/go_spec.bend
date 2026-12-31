# roles: a helper goes on after its row, when a stop has a cell
# =============================================================
#
# Go.law of steps.bend is false for a stop with no cell: us need not be the calls of the talk, so a call that waits for Fun.next need not be there. Next.law
# has that stop, with the calls of the talk. So the step of a helper takes Go.law for the three stops with a cell.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp
import ./work_row_spec.bend as Ws

def Cell(c: Sa.Stop) -> Data:
  match c:
    case Sa.Stop.none{}: Empty
    case Sa.Stop.next{}: Unit
    case Sa.Stop.refused{}: Unit
    case Sa.Stop.at{_}: Unit

def Go.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Sp.Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+js: List<&2, Th.Call> -> @+c: Sa.Stop -> Cell(c) -> @+qs: Th.Nexts() -> @+h: Ss.Here -> @+k: Ss.Here -> Ws.Work.goes(r, t, us, js, c, qs, h, k) ->
  @+n: Nat -> @+e: Nt.Res -> Ws.Starts(r, c, k, n, e) -> Sp.Work.next(r, t, us, Sp.Near{1n+List.length(&2, Th.Next, qs), 0n, 0n}, steps(r), n, e)

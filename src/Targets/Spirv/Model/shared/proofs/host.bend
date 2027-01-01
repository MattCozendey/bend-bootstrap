import Base
import ../../../../shared/outcome.bend as Oc
import ../lane.bend as Ln
import ../dispatch.bend as Ds
import ../../impl.bend as Sv

# The steps of a dispatch in a run of the host
# ============================================

def Bytes() -> Data:
  List<&2, List<&2, Word(8n)>>

def Grows() -> Data:
  List<&2, Maybe<&2, Nat>>

# the run of the host goes on with what a dispatch leaves of the steps and of the order
def On(x: Ds.Ran, c: Ln.Code, rounds: List<&2, Sv.Spirv.Round>, grows: Grows(), ins: Bytes(), reqs: Bytes(), h: Sv.Spirv.Host) -> Oc.Outcome:
  match x:
    case Ds.Ran{r, f, order}:
      Sv.Spirv.go(f, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, rounds, grows, ins, reqs}}, h)

def on.over(f: Nat, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Grows(), +ins: Bytes(), +reqs: Bytes(), +h: Sv.Spirv.Host) ->
  {Sv.Spirv.go(f, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, rounds, grows, ins, reqs}}, h) == On(Ds.Run.go.if(f, True{}, r, c, order), c, rounds, grows, ins, reqs, h) : Oc.Outcome}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# LAW: so Ds.Run.go is what the host does between two dispatches
def on(f: Nat, r: Ds.Run, +c: Ln.Code, order: List<&2, Nat>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Grows(), +ins: Bytes(), +reqs: Bytes(), +h: Sv.Spirv.Host) ->
  {Sv.Spirv.go(f, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, rounds, grows, ins, reqs}}, h) == On(Ds.Run.go(f, r, c, order), c, rounds, grows, ins, reqs, h) : Oc.Outcome}:
  match f r order:
    case +f Ds.Run.unsupported{} +order:
      on.over(f, Ds.Run.unsupported{}, c, order, rounds, grows, ins, reqs, h)
    case +f Ds.Run.on{Nil{}, +bs} +order:
      on.over(f, Ds.Run.on{Nil{}, bs}, c, order, rounds, grows, ins, reqs, h)
    case 0n Ds.Run.on{Con{+l, +ls}, +bs} +order:
      {==}
    case 1n++p Ds.Run.on{Con{+l, +ls}, +bs} Nil{}:
      on(p, Ds.Run.first(Ds.Run.on{Con{l, ls}, bs}, c), c, Nil{}, rounds, grows, ins, reqs, h)
    case 1n++p Ds.Run.on{Con{+l, +ls}, +bs} Con{+o, +rest}:
      on(p, Ds.Run.step(Ds.Run.on{Con{l, ls}, bs}, c, Nat.mod(o, List.length(&2, Ln.Lane, Con{l, ls}))), c, rest, rounds, grows, ins, reqs, h)

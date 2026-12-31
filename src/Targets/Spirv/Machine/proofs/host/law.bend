import Base
import ../../../../shared/outcome.bend as Oc
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/dispatch.bend as Ds
import ../../../Shader/proofs/lane.bend as L
import ../checks.bend as Ck
import ../turn.bend as T
import ./model.bend as M

# The run of the host is that of the model
# ========================================
#
# For each number of groups, each order of the lanes and each number of turns that the driver gives. These
# laws say nothing of a model that comes to Cfg.bad: that it does not is for the proof about our code.

# the steps of a lane that takes one turn, from its first step to its last
def Single() -> Nat:
  28n+Nat.add(28n, T.Cost(1n))

# words: how many the module has. A lane may take as many steps as this in each turn (Targets/Spirv/Model/impl.bend)
def Host(+words: Nat, +groups: U32, most: U32) -> Sv.Spirv.Host:
  Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], groups, most}

# the run of the host, for the most f steps
def Run(f: Nat, +h: Sv.Spirv.Host, code: List<&2, U32>, order: List<&2, Nat>, rounds: List<&2, Sv.Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>, ins: M.Bytes()) -> Oc.Outcome:
  Sv.Spirv.go(f, Sv.Spirv.dispatch(h, Sv.Spirv.first(code), order, rounds, grows, ins, Nil{}), h)

# as many steps as k steps of the model take at most: each other lane takes up to 71. Nothing that the driver
# decides later is in it
def Bound(k: Nat, groups: U32) -> Nat:
  Nat.mul(k, 1n+Nat.add(Single(), Nat.mul(U32.to_nat(groups), 71n)))

# A step pays at most for the widest dispatch in this schedule, including the default.
def Peak(+groups: U32, rounds: List<&2, Sv.Spirv.Round>) -> U32:
  match rounds:
    case Nil{}:
      groups
    case Con{r, rest}:
      U32.max(Sv.Spirv.groups([r], groups), Peak(groups, rest))

# as many steps of the model as the next f dispatches take at most: their turns, and the host after each one
def Long(f: Nat, +rounds: List<&2, Sv.Spirv.Round>) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      2n+Nat.add(Sv.Spirv.turn(rounds), Long(p, Sv.Spirv.rest(Sv.Spirv.Round, rounds)))

# LAW: when the model ends, the host ends the same way, in a number of steps that holds for every driver
law ends:
  for +words: Nat
  for +groups: U32
  for +most: U32
  for +code: List<&2, U32>
  for +order: List<&2, Nat>
  for +rounds: List<&2, Sv.Spirv.Round>
  for +grows: List<&2, Maybe<&2, Nat>>
  for +ins: M.Bytes()
  for +k: Nat
  for +f: Nat
  for +o: Oc.Outcome
  for few: L.Le(Single(), words)
  for some: {U32.is_lt(0, groups) == True{} : Bool}
  for small: {M.Has.host(most) == True{} : Bool}
  for e: {M.Steps(k, M.Start(code, rounds, grows, ins), most) == M.Cfg.end{o} : M.Cfg}
  for enough: L.Le(Bound(k, Peak(groups, rounds)), f)
  {Run(f, Host(words, groups, most), code, order, rounds, grows, ins) == o : Oc.Outcome}

# LAW: and with any number of steps, it ends that way or is not done
law early:
  for +words: Nat
  for +groups: U32
  for +most: U32
  for +code: List<&2, U32>
  for +order: List<&2, Nat>
  for +rounds: List<&2, Sv.Spirv.Round>
  for +grows: List<&2, Maybe<&2, Nat>>
  for +ins: M.Bytes()
  for +k: Nat
  for +f: Nat
  for +o: Oc.Outcome
  for few: L.Le(Single(), words)
  for some: {U32.is_lt(0, groups) == True{} : Bool}
  for small: {M.Has.host(most) == True{} : Bool}
  for e: {M.Steps(k, M.Start(code, rounds, grows, ins), most) == M.Cfg.end{o} : M.Cfg}
  {Run(f, Host(words, groups, most), code, order, rounds, grows, ins) == o : Oc.Outcome} |
    {Run(f, Host(words, groups, most), code, order, rounds, grows, ins) == Oc.Outcome.not_done{} : Oc.Outcome}

# LAW: while the model goes on, the host is not done
law goes_on:
  for +words: Nat
  for +groups: U32
  for +most: U32
  for +code: List<&2, U32>
  for +order: List<&2, Nat>
  for +rounds: List<&2, Sv.Spirv.Round>
  for +grows: List<&2, Maybe<&2, Nat>>
  for +ins: M.Bytes()
  for +f: Nat
  for +vs: List<&2, U32>
  for +m: Mm.Buffers
  for +b: Nat
  for +r: M.Rest
  for few: L.Le(Single(), words)
  for some: {U32.is_lt(0, groups) == True{} : Bool}
  for small: {M.Has.host(most) == True{} : Bool}
  for e: {M.Steps(Long(f, rounds), M.Start(code, rounds, grows, ins), most) == M.Cfg.on{vs, m, b, r} : M.Cfg}
  {Run(f, Host(words, groups, most), code, order, rounds, grows, ins) == Oc.Outcome.not_done{} : Oc.Outcome}

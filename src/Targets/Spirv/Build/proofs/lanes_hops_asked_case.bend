# Asked.law without a bound of the memory is false
# ================================================
#
# Two cases that Asked.law of ./lanes_hops_asked.bend allows, each with a word that Asked of ../../Link/proofs/asked.bend refuses, and the bound that takes both away (Fits). handover/gaps/GUARD.txt says how a run gets there.
#   wide    a helper: a collection of all the old space sets the register 3, to, to a mark behind the memory (Wider of ../../../../Compiler/Runtime/proofs/lane_major.bend). Here the slack is the real one, and the old space ends below 2^29
#   ends    the first lane: with 65536 pages its memory ends at 2^29

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/asked.bend as Ad
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# 2^29
def Top() -> Nat:
  Q.times2(29n, 1n)

# no address from top on is below it. top is free, so that nobody counts up to 2^29
def over(+a: Nat, +top: Nat) -> {Nat.is_lt(Nat.add(a, top), top) == False{} : Bool}:
  U.lt.no(Nat.add(a, top), top, K.le.right(a, top))

def refuse(b: Bool, +c: Bool, h: {b == False{} : Bool}) -> {(True{} && (b && c)) == False{} : Bool}:
  match b h:
    case False{} _:
      {==}
    case True{} e:
      K.ft({(True{} && (True{} && c)) == False{} : Bool}, e)

def refuse.end(b: Bool, +c: Bool, h: {b == False{} : Bool}) -> {(b && c) == False{} : Bool}:
  match b h:
    case False{} _:
      {==}
    case True{} e:
      K.ft({(True{} && c) == False{} : Bool}, e)

# the mark of a helper, a words behind the last address that has a high half of 0
def wide(+a: Nat, +st: Nt.State) -> {Ad.Set.in(True{}, 3n, Nt.Wd.adr{Nat.add(a, Top())}, st) == False{} : Bool}:
  refuse(Nat.is_lt(Nat.add(a, Top()), Top()), True{}, over(a, Top()))

# the end of a memory of 65536 pages
def ends(+st: Nt.State) -> {Ad.Set.in(False{}, 6n, Nt.Wd.adr{Top()}, st) == False{} : Bool}:
  refuse.end(Nat.is_lt(Top(), Top()), Ad.Rises(Ad.Reg(st, 6n), Nt.Wd.adr{Top()}), over(0n, Top()))

# The bound
# ---------

def Slack(x: Ss.Fix) -> Nat:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      Rt.Layout.slack(y)

# how far behind its end a helper may set a mark: its old space has n words, and 1024 are more than a collection has of roots
def Past(+n: Nat, +slack: Nat) -> Nat:
  Nat.add(1024n, Nat.add(slack, Nat.add(Nt.Nat.half(n), n)))

# THE NEW PREMISE of Asked.law. The memory has no more pages than a host gives (Engine.is of ./lanes_turns.bend), and the marks of a helper stay below 2^29 (Spare.pages of ./lanes_now.bend)
def Fits(l: Nat, +x: Ss.Fix, +s: S.Space) -> Data:
  match l:
    case 0n:
      Gc.Le(Ss.Fix.max(x), N.Pages.all())
    case 1n+_:
      Gc.And(Gc.Le(Ss.Fix.max(x), N.Pages.all()), Gc.Lt(Nat.add(Past(Nat.sub(N.Space.last(s), N.Space.old(s)), Slack(x)), N.Space.last(s)), Top()))

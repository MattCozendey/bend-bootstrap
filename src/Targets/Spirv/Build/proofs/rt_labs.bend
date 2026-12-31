# SPIR-V Build: O(size) label-count bound for runtime functions
# =============================================================
#
# Specializes rt_len.bend's parameterized measure W32.m(a, w) at a = 0n.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Code/impl.bend as Cd
import ../../Link/spec.bend as Ls
import ./rt_len.bend as Rln
import ../../../../Shared/proofs/nums.bend as Nu

def Ws.labs(ws: List<&2, Cd.Word32>) -> Nat:
  Rln.Ws.m(0n, ws)

def Body.labs(b: Cd.Body) -> Nat:
  Rln.Body.m(0n, b)

def Bodies.labs(bs: List<&2, Cd.Body>) -> Nat:
  Rln.Bodies.m(0n, bs)

def Out.labs(o: Cd.Out) -> Nat:
  Rln.Out.m(0n, o)

def bodies.labs.con(b: Cd.Body, +rest: List<&2, Cd.Body>) ->
  {Bodies.labs(Con{b, rest}) == Nat.add(Body.labs(b), Bodies.labs(rest)) : Nat}:
  Rln.bodies.m.con(0n, b, rest)

def out.body.labs(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.labs(Cd.Out.body(o, f, k)) == Out.labs(o) : Nat}:
  Rln.out.body.m(0n, o, f, k)

def rt.labs.bound(+y: Rt.Layout) -> {Nat.is_le(Rln.Funs.m(0n, Rt.Runtime.funs.of(y)), Nu.n2000()) == True{} : Bool}:
  {==}

# over any bodies bs, so that a checker does not write the runtime out to compare two spellings of a count
def labs.le(+bs: List<&2, Cd.Body>, +n: Nat, h: {Nat.is_le(Rln.Bodies.m(0n, bs), n) == True{} : Bool}) -> {Nat.is_le(Bodies.labs(bs), n) == True{} : Bool}:
  h

def rt.labs.le(+y: Rt.Layout) ->
  {Nat.is_le(Bodies.labs(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), Nu.n2000()) == True{} : Bool}:
  labs.le(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), Nu.n2000(),
    K.le.trans(Rln.Bodies.m(0n, Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), Rln.Funs.m(0n, Rt.Runtime.funs.of(y)), Nu.n2000(),
      Rln.funs.m.le(0n, Rt.Runtime.funs.of(y)), rt.labs.bound(y)))
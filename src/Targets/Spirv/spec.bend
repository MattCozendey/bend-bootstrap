# Spirv: the law of README 2.5 for the target of README 3.2
# =========================================================
#
# For every book bytes p, a program that the kernel accepts or not, and each amount of
# optimization n. Targets/shared/target.bend says what Right is. A program that asks for nothing is a
# session that ends in its first turn, so the law is also about it.

import Base
import ../shared/outcome.bend as Oc
import ../../Program/impl.bend as Pg
import ./Model/impl.bend as Sv
import ../../Session/impl.bend as Sn
import ../shared/target.bend as T
import ./Build/impl.bend as C
import ./Code/impl.bend as Cd
import ./tuning.bend as Tune
import ../shared/log.bend as Logs
import ../../Session/Server/contract.bend as G
import ./edits.bend as E

# the memory that a SPIR-V run needs for the book p: Session.need plus 960 more bytes per node of p
# (1024 bytes per node in all for the fixed-width shader bytecode and frame buffers)
def Spirv.need(+p: List<&2, Word(8n)>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Nat>) -> Nat:
  Nat.add(Sn.Session.need(p, i, rs, ns), Nat.mul(960n, Pg.Program.size(p)))

# one fuel is enough for all drivers with these pages and groups
type Size is Data:
  Size{pages: Word(64n), groups: Word(16n)}

def Size.of(d: Sv.Spirv.Driver) -> Size:
  match d:
    case Sv.Spirv.Driver{m, _, _, _, k, _}:
      Size{m, k}

# whether a driver of the size s has the memory that Spirv.need asks for
def Size.is_enough(+p: List<&2, Word(8n)>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Nat>, s: Size) -> Bool:
  match s:
    case Size{m, _}:
      Nat.is_le(Spirv.need(p, i, rs, ns), Sv.Spirv.memory(m))

# a driver may run out of memory or refuse the modules. It has no call stack to run out of
def Outcome.is_limit(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.out_of_memory{}:
      True{}
    case Oc.Outcome.refused{}:
      True{}
    case _:
      False{}

# the module w is right for the book bytes p
def Right(w: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Type:
  T.Right(Sv.Spirv.Driver, Size, d => Size.of(d), d => Sv.Spirv.Driver.is_open(d), o => Outcome.is_limit(o),
    q => i => rs => ns => s => Size.is_enough(q, i, rs, ns, s), f => v => i => rs => d => Sv.Spirv.run(f, v, i, rs, d), w, p)

# LAW (README 2.5): what the compiler makes of a book is right
law right:
  for +n: Nat
  for +p: List<&2, Word(8n)>
  Right(C.Bytes.build(n, p), p)

# The log recovers each symbolic body before relocation.
law the_log_is_the_truth:
  Logs.Truth(~Tune.limits(), ~List<&2, Cd.Body>, ~C.Obj.of)

# LAW: a client that asks often enough gets a last part
law a_module_has_a_last_part:
  G.Client.finishes(~E.Live)

# LAW, an untouched group is not optimized again: when no request touches a group of defs that use no
# others, no side of it that the program had is among those that the next compile made
law an_untouched_group_is_not_optimized_again:
  G.Server.reuses(~Tune.limits(), ~E.Has, ~E.Live)

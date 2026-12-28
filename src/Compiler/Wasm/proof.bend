# compiler: the proofs of the laws of README 2.5
# ================================================
#
# proofs/laws.bend has them for each amount of optimization, from the laws of the stages:
#   Naive (a book to K), Drive (the optimizer) and Flat (none), Select (to the low language
#   Native, with the runtime), Link and Module (to the bytes of a module).

import Base
import ./impl.bend as C
import ./spec.bend as S
import ./proofs/laws.bend as L

def S.no_wrong_result(f, p, i, eng, o, e):
  L.run.right(C.Compiler.fuel(), f, p, i, eng, o, e)

def S.no_other_failure(p, i, n, o, m, e):
  L.run.fine(C.Compiler.fuel(), p, i, n, o, m, e)

def S.enough_memory(p, i, n, o, m, e, big):
  L.run.holds(C.Compiler.fuel(), p, i, n, o, m, e, big)

def S.in_subset(f, p, i, eng):
  L.run.inside(C.Compiler.fuel(), f, p, i, eng)

def S.no_wrong_trace(n):
  L.no_wrong_trace(n)

def S.no_other_failure_in_sessions(n):
  L.no_other_failure(n)

def S.enough_memory_in_sessions(n):
  L.enough_memory(n)

def S.in_subset_in_sessions(n):
  L.in_subset(n)

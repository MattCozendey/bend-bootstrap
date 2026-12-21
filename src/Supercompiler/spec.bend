# supercompiler: top-level whole-book soundness & completeness laws
# =================================================================
#
# Top-level guarantees for the 2-tier whole-book supercompiler
# (Tier-1 closed `Data` constant inlining + Tier-0 guarded leaf reduction):
#   1. book_tier1_sound: for EVERY book ds (typed or untyped), every input i,
#      and every compiler_opt_fuel, any Program.result produced by the
#      optimized book is produced by the original book ds.
#   2. book_tier1_complete: for EVERY book ds, input i, and fuel, any
#      Program.result reached by ds in n Eval steps is reached by the
#      optimized book in k <= n Eval steps (never slows down evaluation).

import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ./impl.bend as Opt
import ./tier1_book_proof.bend as T1B

def Super.book_tier1(+fuel: U32, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Opt.Opt.book_safe(fuel, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds))

# Whole-book 2-tier supercompiler soundness on Program.result
law book_tier1_sound:
  for +ds: List<&2, Bk.Def>
  for +fuel: U32
  for +i: List<&2, Word(8n)>
  for +k: Nat
  for +o: List<&2, Word(8n)>
  for hres: {Pg.Program.result(Super.book_tier1(fuel, ds), El.Eval.steps(k, Super.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  exs n: Nat
  {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}

# Whole-book 2-tier supercompiler completeness on Program.result with strict step bound k <= n
law book_tier1_complete:
  for +ds: List<&2, Bk.Def>
  for +fuel: U32
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +o: List<&2, Word(8n)>
  for hres: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  exs k: Nat
  Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {Pg.Program.result(Super.book_tier1(fuel, ds), El.Eval.steps(k, Super.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>

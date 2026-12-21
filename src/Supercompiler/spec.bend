# supercompiler: whole-book soundness & completeness specs (internal lemmas, not top-level laws)
# ==============================================================================================
#
# Guarantees for the 2-tier whole-book supercompiler (`Opt.book_tier1`:
# Tier-1 closed `Data` constant inlining + Tier-0 guarded leaf reduction):
#   1. Super.BookTier1Sound: for EVERY book ds (typed or untyped), every input i,
#      and every compiler_opt_fuel, any Program.result produced by the
#      optimized book is produced by the original book ds.
#   2. Super.BookTier1Complete: for EVERY book ds, input i, and fuel, any
#      Program.result reached by ds in n Eval steps is reached by the
#      optimized book in k <= n Eval steps (never slows down evaluation).

import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ./impl.bend as Opt

def Super.book_tier1(+fuel: U32, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Opt.Opt.book_tier1(fuel, ds)

def Super.BookTier1Sound() -> Type:
  @+ds: List<&2, Bk.Def> ->
  @+fuel: U32 ->
  @+i: List<&2, Word(8n)> ->
  @+k: Nat ->
  @+o: List<&2, Word(8n)> ->
  {Pg.Program.result(Super.book_tier1(fuel, ds), El.Eval.steps(k, Super.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>

def Super.BookTier1Complete() -> Type:
  @+ds: List<&2, Bk.Def> ->
  @+fuel: U32 ->
  @+i: List<&2, Word(8n)> ->
  @+n: Nat ->
  @+o: List<&2, Word(8n)> ->
  {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  Sigma<Nat, k =>
    Sigma<{Nat.is_le(k, n) == True{} : Bool},
      _ => {Pg.Program.result(Super.book_tier1(fuel, ds), El.Eval.steps(k, Super.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>

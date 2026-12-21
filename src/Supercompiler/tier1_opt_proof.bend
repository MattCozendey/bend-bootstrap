import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/proof.bend as IncP
import ./impl.bend as Opt
import ./book_proof.bend as BP
import ./book_complete.bend as BC
import ./tier1_book_proof.bend as T1B

# Supercompiler.tier1_opt_proof
# =============================
#
# Composes the two proven whole-book supercompilation passes into one unified
# 2-tier whole-book optimizer `T1Opt.book_tier1(fuel, ds)`:
#   1. Tier-1 closed `Data` constant inlining (`T1B.book_inline(T1B.collect_env(ds), ds)`)
#   2. Tier-0 guarded leaf reduction (`Opt.book_safe(fuel, ...)`)
#
# Proves BOTH whole-book soundness (`T1Opt.book_tier1_sound`) AND completeness
# with strict step bound `k <= n` (`T1Opt.book_tier1_complete`) for EVERY book
# `ds`, EVERY input `i`, and EVERY `compiler_opt_fuel: U32`!

def T1Opt.book_tier1(+fuel: U32, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Opt.Opt.book_safe(fuel, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds))

def T1Opt.sound.unpack(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  sub: Sigma<Nat, m => {Pg.Program.result(T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds), El.Eval.steps(m, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match sub:
    case Tuple{+m, hm}:
      T1B.T1B.book_inline_sound(ds, T1B.T1B.collect_env(ds), T1B.T1B.env_ok_collect(ds), i, m, o, hm)

# THEOREM 1: Combined 2-tier whole-book supercompiler soundness
def T1Opt.book_tier1_sound(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +k: Nat, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result(T1Opt.book_tier1(fuel, ds), El.Eval.steps(k, T1Opt.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  +ds1 = T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds)
  T1Opt.sound.unpack(ds, i, o, BP.BP.book_safe_result_sound(ds1, fuel, i, k, o, hres))

def T1Opt.complete.pack(
  +ds1: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +o: List<&2, Word(8n)>,
  hm_le: {Nat.is_le(m, n) == True{} : Bool},
  sub: Sigma<Nat, k => Sigma<{Nat.is_le(k, m) == True{} : Bool},
    _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds1), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds1), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds1), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds1), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match sub:
    case Tuple{+k, Tuple{hk_le, hk}}:
      Tuple{k, Tuple{IncP.Fuel.nat_le_trans(k, m, n, hk_le, hm_le), hk}}

def T1Opt.complete.unpack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  sub: Sigma<Nat, m => Sigma<{Nat.is_le(m, n) == True{} : Bool},
    _ => {Pg.Program.result(T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds), El.Eval.steps(m, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(T1Opt.book_tier1(fuel, ds), El.Eval.steps(k, T1Opt.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match sub:
    case Tuple{+m, Tuple{hm_le, hm}}:
      +ds1 = T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds)
      T1Opt.complete.pack(ds1, fuel, i, m, n, o, hm_le,
        BC.BC.book_safe_result_complete(ds1, fuel, i, m, o, hm))

# THEOREM 2: Combined 2-tier whole-book supercompiler completeness with strict k <= n!
def T1Opt.book_tier1_complete(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(T1Opt.book_tier1(fuel, ds), El.Eval.steps(k, T1Opt.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  T1Opt.complete.unpack(ds, fuel, i, n, o,
    T1B.T1B.book_inline_complete(ds, T1B.T1B.collect_env(ds), T1B.T1B.env_ok_collect(ds), i, n, o, hres))

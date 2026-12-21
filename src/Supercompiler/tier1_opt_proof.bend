import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/proof.bend as IncP
import ./impl.bend as Opt
import ./book_proof.bend as BP
import ./book_complete.bend as BC
import ./tier1_book_proof.bend as T1B
import ./spec.bend as Sp

# Supercompiler.tier1_opt_proof
# =============================
#
# Fills the top-level whole-book laws of `src/Supercompiler/spec.bend`
# (`Sp.book_tier1_sound` and `Sp.book_tier1_complete` with strict `k <= n`)
# for `Sp.Super.book_tier1(fuel, ds)`.

def T1Opt.book_tier1(+fuel: U32, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Sp.Super.book_tier1(fuel, ds)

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
  hres: {Pg.Program.result(Sp.Super.book_tier1(fuel, ds), El.Eval.steps(k, Sp.Super.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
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
  _ => {Pg.Program.result(Sp.Super.book_tier1(fuel, ds), El.Eval.steps(k, Sp.Super.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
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
  _ => {Pg.Program.result(Sp.Super.book_tier1(fuel, ds), El.Eval.steps(k, Sp.Super.book_tier1(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  T1Opt.complete.unpack(ds, fuel, i, n, o,
    T1B.T1B.book_inline_complete(ds, T1B.T1B.collect_env(ds), T1B.T1B.env_ok_collect(ds), i, n, o, hres))

# Fill top-level laws of Supercompiler/spec.bend
def Sp.book_tier1_sound(ds, fuel, i, k, o, hres):
  T1Opt.book_tier1_sound(ds, fuel, i, k, o, hres)

def Sp.book_tier1_complete(ds, fuel, i, n, o, hres):
  T1Opt.book_tier1_complete(ds, fuel, i, n, o, hres)

# the compile with facts: what a true fact is, and the law to prove
# ================================================================
#
# Law.NoWrongResult is a statement with no proof yet, so it is a type and no `law`. The laws
# of ../spec.bend do not change: they are of the compile that takes no fact.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Wasm/impl.bend as Wa
import ../../Theory/impl.bend as Th
import ../../Theory/live.bend as Lv
import ../impl.bend as C
import ./impl.bend as F

# True facts
# ----------

def Defs.keep.if(kept: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match kept:
    case True{}:
      Con{d, rest}
    case False{}:
      rest

# the defs whose names are in ks, in their order
def Defs.keep(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Defs.keep(rest, ks))

# each of the defs rest, from the index i on, is typed in the book ds and passes the live
# check at its index, in the kernel's theory (src/Theory)
def Defs.Good(ds: List<&2, Bk.Def>, i: Nat, rest: List<&2, Bk.Def>) -> Type:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, T, v, o}, tail}:
      Sigma<
        Th.Def.Typed<ds, Bk.Def{k, T, v, o}>,
        _ => Sigma<{Lv.Def.is_live(ds, i, v) == True{} : Bool}, _ => Defs.Good(ds, 1n+i, tail)>>

# the book of a fact: the defs of ds that it names
def Fact.book(ds: List<&2, Bk.Def>, f: F.Fact) -> List<&2, Bk.Def>:
  match f:
    case F.Fact.good{ks}:
      Defs.keep(ds, ks)

# the fact is true of the book ds
def Fact.True(+ds: List<&2, Bk.Def>, +f: F.Fact) -> Type:
  Defs.Good(Fact.book(ds, f), 0n, Fact.book(ds, f))

# The start of a run
# ------------------

# when has: main on the input i (README 1.3) is typed in the book ds
def Start.Typed.if(has: Bool, ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Type:
  match has:
    case True{}:
      Sigma<Bk.Term, T => Th.Typed<ds, Nil{}, Pg.Program.start(i), T>>
    case False{}:
      Unit

def Fact.has_main(f: F.Fact) -> Bool:
  match f:
    case F.Fact.good{ks}:
      Th.Names.has(ks, Pg.Program.name.main())

# The hypothesis
# --------------

# each fact of fs is true of the book ds; and main on the input i is typed in the book of
# each fact that holds main
def Facts.True(+ds: List<&2, Bk.Def>, fs: List<&2, F.Fact>, +i: List<&2, Word(8n)>) -> Type:
  match fs:
    case Nil{}:
      Unit
    case Con{+f, rest}:
      Sigma<Fact.True(ds, f), _ => Sigma<Start.Typed.if(Fact.has_main(f), Fact.book(ds, f), i), _ => Facts.True(ds, rest, i)>>

# The law
# -------

# TO PROVE, no wrong result with facts: when p is the bytes of the book ds, and the facts fs
# are true of ds and of the input i, a result that the program compiled with fs gives is the
# one that Eval gives. It is no_wrong_result of ../spec.bend for F.Compiler.compile, with the
# hypothesis Facts.True
def Law.NoWrongResult() -> Type:
  @f: Nat -> @fs: List<&2, F.Fact> -> @p: List<&2, Word(8n)> -> @ds: List<&2, Bk.Def> -> @i: List<&2, Word(8n)> -> @eng: Wa.Wasm.Engine -> @o: List<&2, Word(8n)> -> {
    Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>
  } -> Facts.True(ds, fs, i) -> {
    Wa.Wasm.run(f, F.Compiler.compile(fs, p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome
  } -> Sigma<Nat, n => {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>

# TO PROVE, no fact: with no fact, the compile is that of ../impl.bend
def Law.NoFact() -> Type:
  @p: List<&2, Word(8n)> -> {F.Compiler.compile(Nil{}, p) == C.Compiler.compile(p) : List<&2, Word(8n)>}

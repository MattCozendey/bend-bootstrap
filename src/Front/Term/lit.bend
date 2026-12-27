import Base
import ./impl.bend as T
import ../Text/impl.bend as X

# Literals
# ========
#
# A literal stands for constructors, and shows them one step at a time.

def Bit.term(b: Bool) -> T.Term:
  match b:
    case True{}:
      T.Ctr{X.K.True, T.End{}}
    case False{}:
      T.Ctr{X.K.False, T.End{}}

# the n low bits of v as a Word
def Lit.word(n: Nat, +v: U32) -> T.Term:
  match n:
    case 0n:
      T.Ctr{X.K.WNil, T.End{}}
    case 1n+p:
      T.Ctr{X.K.WCon, T.Term.args2(Bit.term(U32.is_eq(U32.and(v, 1), 1)), Lit.word(p, U32.shr(v)))}

# a literal, one step further
def Lit.step(t: T.Term) -> T.Term:
  match t:
    case T.Num{+v}:
      Bool.pick(T.Term, U32.is_zero(v), T.Ctr{X.K.Zero, T.End{}}, T.Ctr{X.K.Succ, T.Term.args1(T.Num{U32.sub(v, 1)})})
    case T.Str{Nil{}}:
      T.Ctr{X.K.SNil, T.End{}}
    case T.Str{Con{c, r}}:
      T.Ctr{X.K.SCon, T.Term.args2(T.Ctr{X.K.Chr, T.Term.args1(T.Wrd{X.K.U32, c})}, T.Str{r})}
    case T.Wrd{k, v}:
      T.Ctr{k, T.Term.args1(Lit.word(32n, v))}
    case t:
      t

def Term.is_lit(t: T.Term) -> Bool:
  match t:
    case T.Num{_}:
      True{}
    case T.Wrd{_, _}:
      True{}
    case T.Str{_}:
      True{}
    case _:
      False{}

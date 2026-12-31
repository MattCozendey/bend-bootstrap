import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt

# The state of a role
# ===================
#
# A role has cells that no frame of the program points to: the values of other blocks, and what it
# published. Reg.next points to them for the whole step. A collection of the runtime keeps only the
# words of the function that asks for it, so the one of a role keeps this word too.

# Rt.collect (Runtime/impl.bend) of n words, with Reg.next as one word more
def Fun.collect(+n: Nat) -> Nt.Fun:
  +a = Rt.L(2n+n)
  +b = Rt.L(3n+n)
  +next = Nt.Reg.next()
  Rt.Def(Sl.Rt.collect(n), 2n+n, Nt.Ins.call{Rt.Rt.reserve(), [Rt.N(1n+n)], Rt.If1(Nt.Test.none{}, a, Rt.Ret(Nt.Status.memory()),
    Rt.Ins.save(n, a, 0n, Nt.Ins.store{a, n, Rt.Reg(next), Nt.Ins.call{Rt.Rt.tidy(), [a, Rt.N(1n+n), Rt.L(n), Rt.Reg(Nt.Reg.full())],
      Rt.If1(Nt.Test.none{}, b, Rt.Ret(Nt.Status.memory()), Nt.Ins.set{next, Nt.Exp.load{b, n}, Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, b, 0n)}})}}))})

# whether f is Rt.collect of a number of words from i on, below i + n
def Collect.find(n: Nat, +i: Nat, +f: Nt.Fn) -> Maybe<&2, Nat>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      Bool.pick(Maybe<&2, Nat>, Nt.Fn.is_eq(f, Nt.Fn.rt{Sl.Rt.collect(i)}), Some{i}, Collect.find(p, 1n+i, f))

def Collect.or(n: Maybe<&2, Nat>, f: Nt.Fun) -> Nt.Fun:
  match n:
    case Some{+m}:
      Fun.collect(m)
    case None{}:
      f

# the functions fs of the runtime, with the collections of a role
def Funs.collect(fs: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Nt.Fun{+f, n, c}, rest}:
      Con{Collect.or(Collect.find(41n, 0n, f), Nt.Fun{f, n, c}), Funs.collect(rest)}

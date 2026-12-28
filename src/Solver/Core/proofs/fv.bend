# The free indexes of a term, as bits
# ===================================
#
# Statements for the row field FV (one per stored term): Term.fv is what FV must hold (L1, beside Rowed.cl), and a clear
# bit says that the index is not in the term (L2). Bit k is the index k for k < 31; bit 31 says that an index of 31 or more
# may be there. Under d binders a part's bits go down by d, and bit 31 also fills the d bits below it, which it may now
# stand for: past 31 binders the bits only say "may be", never a wrong "not there".

import Base
import ../../../Book/impl.bend as Bk
import ./meaning.bend as Mg

# the bit of the index j
def Fv.bit(+j: Nat) -> U32:
  Bool.pick(U32, Nat.is_lt(j, 31n), U32.shln(1, j), 2147483648)

# the bits x of a part under d binders, as the term around it has them
def Fv.down(+x: U32, +d: Nat) -> U32:
  U32.or(U32.shrn(x, d), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, d))))

def Term.fv(T: Bk.Term) -> U32:
  match T:
    case Bk.Term.Var{j}:
      Fv.bit(j)
    case Bk.Term.Ref{_}:
      0
    case Bk.Term.Ann{x, A}:
      U32.or(Term.fv(x), Term.fv(A))
    case Bk.Term.Let{_, v, f}:
      U32.or(Term.fv(v), Fv.down(Term.fv(f), 1n))
    case Bk.Term.Typ{q}:
      Term.fv(q)
    case Bk.Term.Min{a, b}:
      U32.or(Term.fv(a), Term.fv(b))
    case Bk.Term.All{_, A, B}:
      U32.or(Term.fv(A), Fv.down(Term.fv(B), 1n))
    case Bk.Term.Lam{_, f}:
      Fv.down(Term.fv(f), 1n)
    case Bk.Term.App{_, f, x}:
      U32.or(Term.fv(f), Term.fv(x))
    case Bk.Term.Sig{_, A, B}:
      U32.or(Term.fv(A), Fv.down(Term.fv(B), 1n))
    case Bk.Term.Tup{_, a, b}:
      U32.or(Term.fv(a), Term.fv(b))
    case Bk.Term.Prj{h}:
      Term.fv(h)
    case Bk.Term.Enu{_}:
      0
    case Bk.Term.Lab{_}:
      0
    case Bk.Term.Mat{_, h, m}:
      U32.or(Term.fv(h), Term.fv(m))
    case Bk.Term.Efq{}:
      0
    case Bk.Term.Eql{a, b, A}:
      U32.or(Term.fv(a), U32.or(Term.fv(b), Term.fv(A)))
    case Bk.Term.Rfl{}:
      0
    case Bk.Term.Rwt{e, P, f}:
      U32.or(Term.fv(e), U32.or(Fv.down(Term.fv(P), 2n), Term.fv(f)))

# whether the bit i of x is clear
def Fv.clear(+x: U32, +i: Nat) -> Bool:
  U32.is_zero(U32.and(x, U32.shln(1, i)))

# L1: the row of a stored term holds its bits. It goes into Mg.Rowed beside cl, once the row model has the field fv:
#   fv: {fv == Term.fv(T) : U32}
# and each Mk.* of the store keeps it (the store's proofs, as for cl)
def L1(-fv: U32, -T: Bk.Term) -> Data:
  {fv == Term.fv(T) : U32}

# L2: a clear bit below 31 says that the index is not in the term
def fv_lacks(T: Bk.Term, +i: Nat, h: {Nat.is_lt(i, 31n) == True{} : Bool}, b: {Fv.clear(Term.fv(T), i) == True{} : Bool}) -> {Mg.Term.lacks(T, i) == True{} : Bool}:
  ?TODO

# compiler: the proof of img.small
# =================================
#
# The image of a book of fewer than 2^26 bytes has fewer than 2^26 cells:
#
#   cells = 290 + the nodes of the bodies <= 290 + W
#   2 W   <= |p| <= 2^26 - 1, so W < 2^25
#
# where W is the number of term nodes of the book that Book.read gives: each
# node comes from its own token of 2 bytes. The reader's invariant: the nodes
# in its stack are at most the tokens read so far.

import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ./Cir/impl.bend as Cr
import ./Machine/impl.bend as Mc
import ./need_big.bend as N

# Counting nodes
# --------------

# the nodes of t, plus n
def Nsz(t: Bk.Term, n: Nat) -> Nat:
  match t:
    case Bk.Term.Var{_}:
      1n+n
    case Bk.Term.Ref{_}:
      1n+n
    case Bk.Term.Ann{x, T}:
      1n+Nsz(x, Nsz(T, n))
    case Bk.Term.Let{_, v, f}:
      1n+Nsz(v, Nsz(f, n))
    case Bk.Term.Typ{q}:
      1n+Nsz(q, n)
    case Bk.Term.Min{a0, b0}:
      1n+Nsz(a0, Nsz(b0, n))
    case Bk.Term.All{_, A, B}:
      1n+Nsz(A, Nsz(B, n))
    case Bk.Term.Lam{_, f}:
      1n+Nsz(f, n)
    case Bk.Term.App{_, f, x}:
      1n+Nsz(f, Nsz(x, n))
    case Bk.Term.Sig{_, A, B}:
      1n+Nsz(A, Nsz(B, n))
    case Bk.Term.Tup{_, a0, b0}:
      1n+Nsz(a0, Nsz(b0, n))
    case Bk.Term.Prj{h}:
      1n+Nsz(h, n)
    case Bk.Term.Enu{_}:
      1n+n
    case Bk.Term.Lab{_}:
      1n+n
    case Bk.Term.Mat{_, h, m}:
      1n+Nsz(h, Nsz(m, n))
    case Bk.Term.Efq{}:
      1n+n
    case Bk.Term.Eql{a0, b0, T}:
      1n+Nsz(a0, Nsz(b0, Nsz(T, n)))
    case Bk.Term.Rfl{}:
      1n+n
    case Bk.Term.Rwt{e, P, f}:
      1n+Nsz(e, Nsz(P, Nsz(f, n)))

# Nsz moves an addend out
def shift(t: Bk.Term, +a: Nat, +b: Nat) -> {Nsz(t, Nat.add(a, b)) == Nat.add(Nsz(t, a), b) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %shift(x, Nsz(T, a), b) : {1n+Nsz(x, Nsz(T, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(T, a, b) : {1n+Nsz(x, Nsz(T, Nat.add(a, b))) == 1n+Nsz(x, _) : Nat}
      {==}
    case Bk.Term.Let{_, +v, +f}:
      %shift(v, Nsz(f, a), b) : {1n+Nsz(v, Nsz(f, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(f, a, b) : {1n+Nsz(v, Nsz(f, Nat.add(a, b))) == 1n+Nsz(v, _) : Nat}
      {==}
    case Bk.Term.Typ{+q}:
      %shift(q, a, b) : {1n+Nsz(q, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Min{+a0, +b0}:
      %shift(a0, Nsz(b0, a), b) : {1n+Nsz(a0, Nsz(b0, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(b0, a, b) : {1n+Nsz(a0, Nsz(b0, Nat.add(a, b))) == 1n+Nsz(a0, _) : Nat}
      {==}
    case Bk.Term.All{_, +A, +B}:
      %shift(A, Nsz(B, a), b) : {1n+Nsz(A, Nsz(B, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(B, a, b) : {1n+Nsz(A, Nsz(B, Nat.add(a, b))) == 1n+Nsz(A, _) : Nat}
      {==}
    case Bk.Term.Lam{_, +f}:
      %shift(f, a, b) : {1n+Nsz(f, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.App{_, +f, +x}:
      %shift(f, Nsz(x, a), b) : {1n+Nsz(f, Nsz(x, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(x, a, b) : {1n+Nsz(f, Nsz(x, Nat.add(a, b))) == 1n+Nsz(f, _) : Nat}
      {==}
    case Bk.Term.Sig{_, +A, +B}:
      %shift(A, Nsz(B, a), b) : {1n+Nsz(A, Nsz(B, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(B, a, b) : {1n+Nsz(A, Nsz(B, Nat.add(a, b))) == 1n+Nsz(A, _) : Nat}
      {==}
    case Bk.Term.Tup{_, +a0, +b0}:
      %shift(a0, Nsz(b0, a), b) : {1n+Nsz(a0, Nsz(b0, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(b0, a, b) : {1n+Nsz(a0, Nsz(b0, Nat.add(a, b))) == 1n+Nsz(a0, _) : Nat}
      {==}
    case Bk.Term.Prj{+h}:
      %shift(h, a, b) : {1n+Nsz(h, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      %shift(h, Nsz(m, a), b) : {1n+Nsz(h, Nsz(m, Nat.add(a, b))) == 1n+_ : Nat}
      %shift(m, a, b) : {1n+Nsz(h, Nsz(m, Nat.add(a, b))) == 1n+Nsz(h, _) : Nat}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a0, +b0, +T}:
      %shift(a0, Nsz(b0, Nsz(T, a)), b) : {1n+Nsz(a0, Nsz(b0, Nsz(T, Nat.add(a, b)))) == 1n+_ : Nat}
      %shift(b0, Nsz(T, a), b) : {1n+Nsz(a0, Nsz(b0, Nsz(T, Nat.add(a, b)))) == 1n+Nsz(a0, _) : Nat}
      %shift(T, a, b) : {1n+Nsz(a0, Nsz(b0, Nsz(T, Nat.add(a, b)))) == 1n+Nsz(a0, Nsz(b0, _)) : Nat}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %shift(e, Nsz(P, Nsz(f, a)), b) : {1n+Nsz(e, Nsz(P, Nsz(f, Nat.add(a, b)))) == 1n+_ : Nat}
      %shift(P, Nsz(f, a), b) : {1n+Nsz(e, Nsz(P, Nsz(f, Nat.add(a, b)))) == 1n+Nsz(e, _) : Nat}
      %shift(f, a, b) : {1n+Nsz(e, Nsz(P, Nsz(f, Nat.add(a, b)))) == 1n+Nsz(e, Nsz(P, _)) : Nat}
      {==}

# The cells of a term: 2 for Mat, Eql, Rwt; 1 for others (upper bound under folding)
def Csz(t: Bk.Term, n: Nat) -> Nat:
  match t:
    case Bk.Term.Var{_}:
      1n+n
    case Bk.Term.Ref{_}:
      1n+n
    case Bk.Term.Ann{x, T}:
      1n+Csz(x, Csz(T, n))
    case Bk.Term.Let{_, v, f}:
      1n+Csz(v, Csz(f, n))
    case Bk.Term.Typ{q}:
      1n+Csz(q, n)
    case Bk.Term.Min{a0, b0}:
      1n+Csz(a0, Csz(b0, n))
    case Bk.Term.All{_, A, B}:
      1n+Csz(A, Csz(B, n))
    case Bk.Term.Lam{_, f}:
      1n+Csz(f, n)
    case Bk.Term.App{_, f, x}:
      1n+Csz(f, Csz(x, n))
    case Bk.Term.Sig{_, A, B}:
      1n+Csz(A, Csz(B, n))
    case Bk.Term.Tup{_, a0, b0}:
      1n+Csz(a0, Csz(b0, n))
    case Bk.Term.Prj{h}:
      1n+Csz(h, n)
    case Bk.Term.Enu{_}:
      1n+n
    case Bk.Term.Lab{_}:
      1n+n
    case Bk.Term.Mat{_, h, m}:
      2n+Csz(h, Csz(m, n))
    case Bk.Term.Efq{}:
      1n+n
    case Bk.Term.Eql{a0, b0, T}:
      2n+Csz(a0, Csz(b0, Csz(T, n)))
    case Bk.Term.Rfl{}:
      1n+n
    case Bk.Term.Rwt{e, P, f}:
      2n+Csz(e, Csz(P, Csz(f, n)))

def Csz_shift(t: Bk.Term, +a: Nat, +b: Nat) -> {Csz(t, Nat.add(a, b)) == Nat.add(Csz(t, a), b) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Csz_shift(x, Csz(T, a), b) : {1n+Csz(x, Csz(T, Nat.add(a, b))) == 1n+_ : Nat}
      %Csz_shift(T, a, b) : {1n+Csz(x, Csz(T, Nat.add(a, b))) == 1n+Csz(x, _) : Nat}
      {==}
    case Bk.Term.Let{_, +v, +f}:
      %Csz_shift(v, Csz(f, a), b) : {1n+Csz(v, Csz(f, Nat.add(a, b))) == 1n+_ : Nat}
      %Csz_shift(f, a, b) : {1n+Csz(v, Csz(f, Nat.add(a, b))) == 1n+Csz(v, _) : Nat}
      {==}
    case Bk.Term.Typ{+q}:
      %Csz_shift(q, a, b) : {1n+Csz(q, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Min{+a0, +b0}:
      %Csz_shift(a0, Csz(b0, a), b) : {1n+Csz(a0, Csz(b0, Nat.add(a, b))) == 1n+_ : Nat}
      %Csz_shift(b0, a, b) : {1n+Csz(a0, Csz(b0, Nat.add(a, b))) == 1n+Csz(a0, _) : Nat}
      {==}
    case Bk.Term.All{_, +A, +B}:
      %Csz_shift(A, Csz(B, a), b) : {1n+Csz(A, Csz(B, Nat.add(a, b))) == 1n+_ : Nat}
      %Csz_shift(B, a, b) : {1n+Csz(A, Csz(B, Nat.add(a, b))) == 1n+Csz(A, _) : Nat}
      {==}
    case Bk.Term.Lam{_, +f}:
      %Csz_shift(f, a, b) : {1n+Csz(f, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.App{_, +f, +x}:
      %Csz_shift(f, Csz(x, a), b) : {1n+Csz(f, Csz(x, Nat.add(a, b))) == 1n+_ : Nat}
      %Csz_shift(x, a, b) : {1n+Csz(f, Csz(x, Nat.add(a, b))) == 1n+Csz(f, _) : Nat}
      {==}
    case Bk.Term.Sig{_, +A, +B}:
      %Csz_shift(A, Csz(B, a), b) : {1n+Csz(A, Csz(B, Nat.add(a, b))) == 1n+_ : Nat}
      %Csz_shift(B, a, b) : {1n+Csz(A, Csz(B, Nat.add(a, b))) == 1n+Csz(A, _) : Nat}
      {==}
    case Bk.Term.Tup{_, +a0, +b0}:
      %Csz_shift(a0, Csz(b0, a), b) : {1n+Csz(a0, Csz(b0, Nat.add(a, b))) == 1n+_ : Nat}
      %Csz_shift(b0, a, b) : {1n+Csz(a0, Csz(b0, Nat.add(a, b))) == 1n+Csz(a0, _) : Nat}
      {==}
    case Bk.Term.Prj{+h}:
      %Csz_shift(h, a, b) : {1n+Csz(h, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      %Csz_shift(h, Csz(m, a), b) : {2n+Csz(h, Csz(m, Nat.add(a, b))) == 2n+_ : Nat}
      %Csz_shift(m, a, b) : {2n+Csz(h, Csz(m, Nat.add(a, b))) == 2n+Csz(h, _) : Nat}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a0, +b0, +T}:
      %Csz_shift(a0, Csz(b0, Csz(T, a)), b) : {2n+Csz(a0, Csz(b0, Csz(T, Nat.add(a, b)))) == 2n+_ : Nat}
      %Csz_shift(b0, Csz(T, a), b) : {2n+Csz(a0, Csz(b0, Csz(T, Nat.add(a, b)))) == 2n+Csz(a0, _) : Nat}
      %Csz_shift(T, a, b) : {2n+Csz(a0, Csz(b0, Csz(T, Nat.add(a, b)))) == 2n+Csz(a0, Csz(b0, _)) : Nat}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Csz_shift(e, Csz(P, Csz(f, a)), b) : {2n+Csz(e, Csz(P, Csz(f, Nat.add(a, b)))) == 2n+_ : Nat}
      %Csz_shift(P, Csz(f, a), b) : {2n+Csz(e, Csz(P, Csz(f, Nat.add(a, b)))) == 2n+Csz(e, _) : Nat}
      %Csz_shift(f, a, b) : {2n+Csz(e, Csz(P, Csz(f, Nat.add(a, b)))) == 2n+Csz(e, Csz(P, _)) : Nat}
      {==}

def Csz_dec_r(t: Bk.Term, +b: Nat) -> {Nat.add(Csz(t, 0n), b) == Csz(t, b) : Nat}:
  Equal.sym(Nat, Csz(t, b), Nat.add(Csz(t, 0n), b), Csz_shift(t, 0n, b))

def Csz_succ(+t: Bk.Term, +n: Nat) -> {1n+Csz(t, n) == Csz(t, 1n+n) : Nat}:
  %Csz_dec_r(t, n) : {1n+_ == Csz(t, 1n+n) : Nat}
  %Csz_dec_r(t, 1n+n) : {1n+Nat.add(Csz(t, 0n), n) == _ : Nat}
  Equal.sym(Nat, Nat.add(Csz(t, 0n), 1n+n), 1n+Nat.add(Csz(t, 0n), n), N.add_succ_r(Csz(t, 0n), n))

def Csz_mono(+t: Bk.Term, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Csz(t, a), Csz(t, b)):
  %Csz_dec_r(t, a) : N.Le(_, Csz(t, b))
  %Csz_dec_r(t, b) : N.Le(Nat.add(Csz(t, 0n), a), _)
  N.add_mono(Csz(t, 0n), Csz(t, 0n), a, b, N.le_refl(Csz(t, 0n)), h)

def Csz_ge(+t: Bk.Term, +m: Nat) -> N.Le(m, Csz(t, m)):
  %Csz_dec_r(t, m) : N.Le(m, _)
  N.le_add_l(Csz(t, 0n), m)

# Twice the cells of a term, plus n
def Dsz(t: Bk.Term, n: Nat) -> Nat:
  match t:
    case Bk.Term.Var{_}:
      2n+n
    case Bk.Term.Ref{_}:
      2n+n
    case Bk.Term.Ann{x, T}:
      2n+Dsz(x, Dsz(T, n))
    case Bk.Term.Let{_, v, f}:
      2n+Dsz(v, Dsz(f, n))
    case Bk.Term.Typ{q}:
      2n+Dsz(q, n)
    case Bk.Term.Min{a0, b0}:
      2n+Dsz(a0, Dsz(b0, n))
    case Bk.Term.All{_, A, B}:
      2n+Dsz(A, Dsz(B, n))
    case Bk.Term.Lam{_, f}:
      2n+Dsz(f, n)
    case Bk.Term.App{_, f, x}:
      2n+Dsz(f, Dsz(x, n))
    case Bk.Term.Sig{_, A, B}:
      2n+Dsz(A, Dsz(B, n))
    case Bk.Term.Tup{_, a0, b0}:
      2n+Dsz(a0, Dsz(b0, n))
    case Bk.Term.Prj{h}:
      2n+Dsz(h, n)
    case Bk.Term.Enu{_}:
      2n+n
    case Bk.Term.Lab{_}:
      2n+n
    case Bk.Term.Mat{_, h, m}:
      4n+Dsz(h, Dsz(m, n))
    case Bk.Term.Efq{}:
      2n+n
    case Bk.Term.Eql{a0, b0, T}:
      4n+Dsz(a0, Dsz(b0, Dsz(T, n)))
    case Bk.Term.Rfl{}:
      2n+n
    case Bk.Term.Rwt{e, P, f}:
      4n+Dsz(e, Dsz(P, Dsz(f, n)))

def Dsz_shift(t: Bk.Term, +a: Nat, +b: Nat) -> {Dsz(t, Nat.add(a, b)) == Nat.add(Dsz(t, a), b) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Dsz_shift(x, Dsz(T, a), b) : {2n+Dsz(x, Dsz(T, Nat.add(a, b))) == 2n+_ : Nat}
      %Dsz_shift(T, a, b) : {2n+Dsz(x, Dsz(T, Nat.add(a, b))) == 2n+Dsz(x, _) : Nat}
      {==}
    case Bk.Term.Let{_, +v, +f}:
      %Dsz_shift(v, Dsz(f, a), b) : {2n+Dsz(v, Dsz(f, Nat.add(a, b))) == 2n+_ : Nat}
      %Dsz_shift(f, a, b) : {2n+Dsz(v, Dsz(f, Nat.add(a, b))) == 2n+Dsz(v, _) : Nat}
      {==}
    case Bk.Term.Typ{+q}:
      %Dsz_shift(q, a, b) : {2n+Dsz(q, Nat.add(a, b)) == 2n+_ : Nat}
      {==}
    case Bk.Term.Min{+a0, +b0}:
      %Dsz_shift(a0, Dsz(b0, a), b) : {2n+Dsz(a0, Dsz(b0, Nat.add(a, b))) == 2n+_ : Nat}
      %Dsz_shift(b0, a, b) : {2n+Dsz(a0, Dsz(b0, Nat.add(a, b))) == 2n+Dsz(a0, _) : Nat}
      {==}
    case Bk.Term.All{_, +A, +B}:
      %Dsz_shift(A, Dsz(B, a), b) : {2n+Dsz(A, Dsz(B, Nat.add(a, b))) == 2n+_ : Nat}
      %Dsz_shift(B, a, b) : {2n+Dsz(A, Dsz(B, Nat.add(a, b))) == 2n+Dsz(A, _) : Nat}
      {==}
    case Bk.Term.Lam{_, +f}:
      %Dsz_shift(f, a, b) : {2n+Dsz(f, Nat.add(a, b)) == 2n+_ : Nat}
      {==}
    case Bk.Term.App{_, +f, +x}:
      %Dsz_shift(f, Dsz(x, a), b) : {2n+Dsz(f, Dsz(x, Nat.add(a, b))) == 2n+_ : Nat}
      %Dsz_shift(x, a, b) : {2n+Dsz(f, Dsz(x, Nat.add(a, b))) == 2n+Dsz(f, _) : Nat}
      {==}
    case Bk.Term.Sig{_, +A, +B}:
      %Dsz_shift(A, Dsz(B, a), b) : {2n+Dsz(A, Dsz(B, Nat.add(a, b))) == 2n+_ : Nat}
      %Dsz_shift(B, a, b) : {2n+Dsz(A, Dsz(B, Nat.add(a, b))) == 2n+Dsz(A, _) : Nat}
      {==}
    case Bk.Term.Tup{_, +a0, +b0}:
      %Dsz_shift(a0, Dsz(b0, a), b) : {2n+Dsz(a0, Dsz(b0, Nat.add(a, b))) == 2n+_ : Nat}
      %Dsz_shift(b0, a, b) : {2n+Dsz(a0, Dsz(b0, Nat.add(a, b))) == 2n+Dsz(a0, _) : Nat}
      {==}
    case Bk.Term.Prj{+h}:
      %Dsz_shift(h, a, b) : {2n+Dsz(h, Nat.add(a, b)) == 2n+_ : Nat}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      %Dsz_shift(h, Dsz(m, a), b) : {4n+Dsz(h, Dsz(m, Nat.add(a, b))) == 4n+_ : Nat}
      %Dsz_shift(m, a, b) : {4n+Dsz(h, Dsz(m, Nat.add(a, b))) == 4n+Dsz(h, _) : Nat}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a0, +b0, +T}:
      %Dsz_shift(a0, Dsz(b0, Dsz(T, a)), b) : {4n+Dsz(a0, Dsz(b0, Dsz(T, Nat.add(a, b)))) == 4n+_ : Nat}
      %Dsz_shift(b0, Dsz(T, a), b) : {4n+Dsz(a0, Dsz(b0, Dsz(T, Nat.add(a, b)))) == 4n+Dsz(a0, _) : Nat}
      %Dsz_shift(T, a, b) : {4n+Dsz(a0, Dsz(b0, Dsz(T, Nat.add(a, b)))) == 4n+Dsz(a0, Dsz(b0, _)) : Nat}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Dsz_shift(e, Dsz(P, Dsz(f, a)), b) : {4n+Dsz(e, Dsz(P, Dsz(f, Nat.add(a, b)))) == 4n+_ : Nat}
      %Dsz_shift(P, Dsz(f, a), b) : {4n+Dsz(e, Dsz(P, Dsz(f, Nat.add(a, b)))) == 4n+Dsz(e, _) : Nat}
      %Dsz_shift(f, a, b) : {4n+Dsz(e, Dsz(P, Dsz(f, Nat.add(a, b)))) == 4n+Dsz(e, Dsz(P, _)) : Nat}
      {==}

def Dsz_dec_r(t: Bk.Term, +b: Nat) -> {Nat.add(Dsz(t, 0n), b) == Dsz(t, b) : Nat}:
  Equal.sym(Nat, Dsz(t, b), Nat.add(Dsz(t, 0n), b), Dsz_shift(t, 0n, b))

def Dsz_succ(+t: Bk.Term, +n: Nat) -> {1n+Dsz(t, n) == Dsz(t, 1n+n) : Nat}:
  %Dsz_dec_r(t, n) : {1n+_ == Dsz(t, 1n+n) : Nat}
  %Dsz_dec_r(t, 1n+n) : {1n+Nat.add(Dsz(t, 0n), n) == _ : Nat}
  Equal.sym(Nat, Nat.add(Dsz(t, 0n), 1n+n), 1n+Nat.add(Dsz(t, 0n), n), N.add_succ_r(Dsz(t, 0n), n))

def Dsz_mono(+t: Bk.Term, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Dsz(t, a), Dsz(t, b)):
  %Dsz_dec_r(t, a) : N.Le(_, Dsz(t, b))
  %Dsz_dec_r(t, b) : N.Le(Nat.add(Dsz(t, 0n), a), _)
  N.add_mono(Dsz(t, 0n), Dsz(t, 0n), a, b, N.le_refl(Dsz(t, 0n)), h)

def Dsz_ge(+t: Bk.Term, +m: Nat) -> N.Le(m, Dsz(t, m)):
  %Dsz_dec_r(t, m) : N.Le(m, _)
  N.le_add_l(Dsz(t, 0n), m)

def Dsz_eq(t: Bk.Term, +n: Nat) -> {Dsz(t, Nat.double(n)) == Nat.double(Csz(t, n)) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Dsz_eq(x, Csz(T, n)) : {2n+Dsz(x, Dsz(T, Nat.double(n))) == 2n+_ : Nat}
      %Dsz_eq(T, n) : {2n+Dsz(x, Dsz(T, Nat.double(n))) == 2n+Dsz(x, _) : Nat}
      {==}
    case Bk.Term.Let{_, +v, +f}:
      %Dsz_eq(v, Csz(f, n)) : {2n+Dsz(v, Dsz(f, Nat.double(n))) == 2n+_ : Nat}
      %Dsz_eq(f, n) : {2n+Dsz(v, Dsz(f, Nat.double(n))) == 2n+Dsz(v, _) : Nat}
      {==}
    case Bk.Term.Typ{+q}:
      %Dsz_eq(q, n) : {2n+Dsz(q, Nat.double(n)) == 2n+_ : Nat}
      {==}
    case Bk.Term.Min{+a0, +b0}:
      %Dsz_eq(a0, Csz(b0, n)) : {2n+Dsz(a0, Dsz(b0, Nat.double(n))) == 2n+_ : Nat}
      %Dsz_eq(b0, n) : {2n+Dsz(a0, Dsz(b0, Nat.double(n))) == 2n+Dsz(a0, _) : Nat}
      {==}
    case Bk.Term.All{_, +A, +B}:
      %Dsz_eq(A, Csz(B, n)) : {2n+Dsz(A, Dsz(B, Nat.double(n))) == 2n+_ : Nat}
      %Dsz_eq(B, n) : {2n+Dsz(A, Dsz(B, Nat.double(n))) == 2n+Dsz(A, _) : Nat}
      {==}
    case Bk.Term.Lam{_, +f}:
      %Dsz_eq(f, n) : {2n+Dsz(f, Nat.double(n)) == 2n+_ : Nat}
      {==}
    case Bk.Term.App{_, +f, +x}:
      %Dsz_eq(f, Csz(x, n)) : {2n+Dsz(f, Dsz(x, Nat.double(n))) == 2n+_ : Nat}
      %Dsz_eq(x, n) : {2n+Dsz(f, Dsz(x, Nat.double(n))) == 2n+Dsz(f, _) : Nat}
      {==}
    case Bk.Term.Sig{_, +A, +B}:
      %Dsz_eq(A, Csz(B, n)) : {2n+Dsz(A, Dsz(B, Nat.double(n))) == 2n+_ : Nat}
      %Dsz_eq(B, n) : {2n+Dsz(A, Dsz(B, Nat.double(n))) == 2n+Dsz(A, _) : Nat}
      {==}
    case Bk.Term.Tup{_, +a0, +b0}:
      %Dsz_eq(a0, Csz(b0, n)) : {2n+Dsz(a0, Dsz(b0, Nat.double(n))) == 2n+_ : Nat}
      %Dsz_eq(b0, n) : {2n+Dsz(a0, Dsz(b0, Nat.double(n))) == 2n+Dsz(a0, _) : Nat}
      {==}
    case Bk.Term.Prj{+h}:
      %Dsz_eq(h, n) : {2n+Dsz(h, Nat.double(n)) == 2n+_ : Nat}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      %Dsz_eq(h, Csz(m, n)) : {4n+Dsz(h, Dsz(m, Nat.double(n))) == 4n+_ : Nat}
      %Dsz_eq(m, n) : {4n+Dsz(h, Dsz(m, Nat.double(n))) == 4n+Dsz(h, _) : Nat}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a0, +b0, +T}:
      %Dsz_eq(a0, Csz(b0, Csz(T, n))) : {4n+Dsz(a0, Dsz(b0, Dsz(T, Nat.double(n)))) == 4n+_ : Nat}
      %Dsz_eq(b0, Csz(T, n)) : {4n+Dsz(a0, Dsz(b0, Dsz(T, Nat.double(n)))) == 4n+Dsz(a0, _) : Nat}
      %Dsz_eq(T, n) : {4n+Dsz(a0, Dsz(b0, Dsz(T, Nat.double(n)))) == 4n+Dsz(a0, Dsz(b0, _)) : Nat}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Dsz_eq(e, Csz(P, Csz(f, n))) : {4n+Dsz(e, Dsz(P, Dsz(f, Nat.double(n)))) == 4n+_ : Nat}
      %Dsz_eq(P, Csz(f, n)) : {4n+Dsz(e, Dsz(P, Dsz(f, Nat.double(n)))) == 4n+Dsz(e, _) : Nat}
      %Dsz_eq(f, n) : {4n+Dsz(e, Dsz(P, Dsz(f, Nat.double(n)))) == 4n+Dsz(e, Dsz(P, _)) : Nat}
      {==}

def go_2(+x: Bk.Term, +y: Bk.Term, +lx: Nat, +ly: Nat, +la: Nat,
  hy: N.Le(ly, Csz(y, la)), hx: N.Le(lx, Csz(x, ly))
) -> N.Le(lx, Csz(x, Csz(y, la))):
  N.le_trans(lx, Csz(x, ly), Csz(x, Csz(y, la)), hx, Csz_mono(x, ly, Csz(y, la), hy))

def go_3(+x: Bk.Term, +y: Bk.Term, +z: Bk.Term, +lx: Nat, +ly: Nat, +lz: Nat, +la: Nat,
  hz: N.Le(lz, Csz(z, la)), hy: N.Le(ly, Csz(y, lz)), hx: N.Le(lx, Csz(x, 1n+ly))
) -> N.Le(lx, 1n+Csz(x, Csz(y, Csz(z, la)))):
  +h1 = N.le_trans(ly, Csz(y, lz), Csz(y, Csz(z, la)), hy, Csz_mono(y, lz, Csz(z, la), hz))
  +h2 = N.le_trans(lx, Csz(x, 1n+ly), Csz(x, 1n+Csz(y, Csz(z, la))), hx, Csz_mono(x, 1n+ly, 1n+Csz(y, Csz(z, la)), h1))
  N.le_rw_r(lx, Csz(x, 1n+Csz(y, Csz(z, la))), 1n+Csz(x, Csz(y, Csz(z, la))),
    Equal.sym(Nat, 1n+Csz(x, Csz(y, Csz(z, la))), Csz(x, 1n+Csz(y, Csz(z, la))), Csz_succ(x, Csz(y, Csz(z, la)))), h2)

def go_tup(
  m: Maybe<&2, Cr.Cir.Cell>, +x: Bk.Term, +y: Bk.Term, +upto: U32, +acc: List<&2, Cr.Cir.Cell>,
  -more: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  hm: N.Le(List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(more(acc))), 1n+Csz(x, Csz(y, List.length(&2, Cr.Cir.Cell, acc))))
) -> N.Le(List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go.tup(m, upto, acc, more))), 1n+Csz(x, Csz(y, List.length(&2, Cr.Cir.Cell, acc)))):
  match m:
    case Some{_}:
      +la = List.length(&2, Cr.Cir.Cell, acc)
      N.le_trans(la, Csz(y, la), Csz(x, Csz(y, la)), Csz_ge(y, la), Csz_ge(x, Csz(y, la)))
    case None{}:
      hm

# the cells of a term: at most Csz
def go_len(t: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +upto: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  N.Le(List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go(t, ids, refs, prims, upto, acc))), Csz(t, List.length(&2, Cr.Cir.Cell, acc))):
  match t:
    case Bk.Term.Var{_}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Bk.Term.Ref{_}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Bk.Term.Ann{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
    case Bk.Term.Let{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
    case Bk.Term.Typ{+x}:
      go_len(x, ids, refs, prims, upto, acc)
    case Bk.Term.Min{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
    case Bk.Term.All{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
    case Bk.Term.Lam{_, +x}:
      go_len(x, ids, refs, prims, upto, acc)
    case Bk.Term.App{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
    case Bk.Term.Sig{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
    case Bk.Term.Tup{+q, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +hm = go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
      go_tup(Mc.Img.fold(Bk.Term.Tup{q, x, y}), x, y, upto, acc,
        a =>
          +oy2 = Mc.Img.go(y, ids, refs, prims, upto, a)
          +ox2 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(ox2)) && Mc.Img.Out.value(oy2)
          +d = (dead || Mc.Img.Out.data(ox2)) && Mc.Img.Out.data(oy2)
          Mc.Img.node(U32.sub(Mc.Img.Out.at(ox2), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(ox2), Mc.Img.Out.fv(oy2)),
            Mc.Img.Out.at(ox2), Mc.Img.Out.at(oy2), v, d, Mc.Img.Out.cells(ox2)),
        hm)
    case Bk.Term.Prj{+x}:
      go_len(x, ids, refs, prims, upto, acc)
    case Bk.Term.Enu{_}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Bk.Term.Lab{_}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Bk.Term.Mat{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      go_2(x, y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(y, ids, refs, prims, upto, acc), go_len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)))
    case Bk.Term.Efq{}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Bk.Term.Eql{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, prims, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))
      +pat = U32.sub(Mc.Img.Out.at(oy), 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv), Mc.Img.Out.at(oy), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oy))
      +ox = Mc.Img.go(x, ids, refs, prims, pat, pcells)
      go_3(x, y, z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)),
        List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oz)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(z, ids, refs, prims, upto, acc),
        go_len(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz)),
        go_len(x, ids, refs, prims, pat, pcells))
    case Bk.Term.Rfl{}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Bk.Term.Rwt{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, prims, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.down(Mc.Img.Out.fv(oy), 2), Mc.Img.Out.fv(oz))
      +pat = U32.sub(Mc.Img.Out.at(oy), 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv), Mc.Img.Out.at(oy), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oy))
      +ox = Mc.Img.go(x, ids, refs, prims, pat, pcells)
      go_3(x, y, z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)),
        List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oz)), List.length(&2, Cr.Cir.Cell, acc),
        go_len(z, ids, refs, prims, upto, acc),
        go_len(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz)),
        go_len(x, ids, refs, prims, pat, pcells))

# Nsz with no addend, the addend added after
def dec_r(t: Bk.Term, +b: Nat) -> {Nat.add(Nsz(t, 0n), b) == Nsz(t, b) : Nat}:
  Equal.sym(Nat, Nsz(t, b), Nat.add(Nsz(t, 0n), b), shift(t, 0n, b))

# a + (b + c) = b + (a + c)
def add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.add(b, 1n+Nat.add(p, c)), 1n+Nat.add(b, Nat.add(p, c)), N.add_succ_r(b, Nat.add(p, c))) : {1n+Nat.add(p, Nat.add(b, c)) == _ : Nat}
      %add_swap(p, b, c) : {1n+Nat.add(p, Nat.add(b, c)) == 1n+_ : Nat}
      {==}

# 2 + (a + l) = a + (2 + l)
def add_two(+a: Nat, +l: Nat) -> {2n+Nat.add(a, l) == Nat.add(a, 2n+l) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_two(p, l) : {3n+Nat.add(p, l) == 1n+_ : Nat}
      {==}

# x + x = 2x
def add_self(+x: Nat) -> {Nat.add(x, x) == Nat.double(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.add_succ_r(p, p)) : {1n+_ == Nat.double(1n+p) : Nat}
      %add_self(p) : {2n+Nat.add(p, p) == 2n+_ : Nat}
      {==}

# 1 + Nsz(t, n) = Nsz(t, 1 + n)
def Nsz_succ(+t: Bk.Term, +n: Nat) -> {1n+Nsz(t, n) == Nsz(t, 1n+n) : Nat}:
  %dec_r(t, n) : {1n+_ == Nsz(t, 1n+n) : Nat}
  %dec_r(t, 1n+n) : {1n+Nat.add(Nsz(t, 0n), n) == _ : Nat}
  Equal.sym(Nat, Nat.add(Nsz(t, 0n), 1n+n), 1n+Nat.add(Nsz(t, 0n), n), N.add_succ_r(Nsz(t, 0n), n))

# Nsz is monotone in its addend
def Nsz_mono(+t: Bk.Term, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nsz(t, a), Nsz(t, b)):
  %dec_r(t, a) : N.Le(_, Nsz(t, b))
  %dec_r(t, b) : N.Le(Nat.add(Nsz(t, 0n), a), _)
  N.add_mono(Nsz(t, 0n), Nsz(t, 0n), a, b, N.le_refl(Nsz(t, 0n)), h)

# the addend is at most Nsz
def Nsz_ge(+t: Bk.Term, +m: Nat) -> N.Le(m, Nsz(t, m)):
  %dec_r(t, m) : N.Le(m, _)
  N.le_add_l(Nsz(t, 0n), m)

# two Nsz commute
def Nsz_swap(+v: Bk.Term, +w: Bk.Term, +m: Nat) -> {Nsz(w, Nsz(v, m)) == Nsz(v, Nsz(w, m)) : Nat}:
  %dec_r(v, m) : {Nsz(w, _) == Nsz(v, Nsz(w, m)) : Nat}
  %dec_r(w, Nat.add(Nsz(v, 0n), m)) : {_ == Nsz(v, Nsz(w, m)) : Nat}
  %dec_r(w, m) : {Nat.add(Nsz(w, 0n), Nat.add(Nsz(v, 0n), m)) == Nsz(v, _) : Nat}
  %dec_r(v, Nat.add(Nsz(w, 0n), m)) : {Nat.add(Nsz(w, 0n), Nat.add(Nsz(v, 0n), m)) == _ : Nat}
  add_swap(Nsz(w, 0n), Nsz(v, 0n), m)

# The reader's stack
# ------------------

# the weighted nodes of a def, plus n
def Wdef(d: Bk.Def, n: Nat) -> Nat:
  match d:
    case Bk.Def{_, T, v, _}:
      Dsz(T, Dsz(v, n))

# the weighted nodes of defs, plus n
def Wd(ds: List<&2, Bk.Def>, n: Nat) -> Nat:
  match ds:
    case Nil{}:
      n
    case Con{d, rest}:
      Wd(rest, Wdef(d, n))

# the weighted nodes of an item, plus n
def Wi(it: Bk.Item, n: Nat) -> Nat:
  match it:
    case Bk.Item.term{t}:
      1n+Dsz(t, n)
    case Bk.Item.def{d}:
      Wdef(d, n)
    case Bk.Item.defs{ds}:
      Wd(ds, n)
    case _:
      n

# the weighted nodes of a stack, plus n
def Ws(st: List<&2, Bk.Item>, n: Nat) -> Nat:
  match st:
    case Nil{}:
      n
    case Con{it, rest}:
      Ws(rest, Wi(it, n))

# the weighted nodes of a reader's state
def Wm(m: Maybe<List<&2, Bk.Item>>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{s}:
      Ws(s, 0n)

def Wdef_succ(d: Bk.Def, +n: Nat) -> {1n+Wdef(d, n) == Wdef(d, 1n+n) : Nat}:
  match d:
    case Bk.Def{_, +T, +v, _}:
      %Dsz_succ(v, n) : {1n+Dsz(T, Dsz(v, n)) == Dsz(T, _) : Nat}
      Dsz_succ(T, Dsz(v, n))

def Wd_succ(ds: List<&2, Bk.Def>, +n: Nat) -> {1n+Wd(ds, n) == Wd(ds, 1n+n) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Wdef_succ(d, n) : {1n+Wd(rest, Wdef(d, n)) == Wd(rest, _) : Nat}
      Wd_succ(rest, Wdef(d, n))

def Wi_succ(it: Bk.Item, +n: Nat) -> {1n+Wi(it, n) == Wi(it, 1n+n) : Nat}:
  match it:
    case Bk.Item.term{+t}:
      %Dsz_succ(t, n) : {2n+Dsz(t, n) == 1n+_ : Nat}
      {==}
    case Bk.Item.def{+d}:
      Wdef_succ(d, n)
    case Bk.Item.defs{+ds}:
      Wd_succ(ds, n)
    case Bk.Item.quan{_}:
      {==}
    case Bk.Item.nat{_}:
      {==}
    case Bk.Item.name{_}:
      {==}
    case Bk.Item.names{_}:
      {==}
    case Bk.Item.bool{_}:
      {==}

def Ws_succ(st: List<&2, Bk.Item>, +n: Nat) -> {Ws(st, 1n+n) == 1n+Ws(st, n) : Nat}:
  match st:
    case Nil{}:
      {==}
    case Con{+it, +rest}:
      %Wi_succ(it, n) : {Ws(rest, _) == 1n+Ws(rest, Wi(it, n)) : Nat}
      Ws_succ(rest, Wi(it, n))

def Ws_2(+rest: List<&2, Bk.Item>, +x: Nat) -> {Ws(rest, 2n+x) == 2n+Ws(rest, x) : Nat}:
  Equal.trans(Nat, Ws(rest, 2n+x), 1n+Ws(rest, 1n+x), 2n+Ws(rest, x),
    Ws_succ(rest, 1n+x), Equal.cong(Nat, Nat, u => 1n+u, Ws(rest, 1n+x), 1n+Ws(rest, x), Ws_succ(rest, x)))

def Ws_3(+rest: List<&2, Bk.Item>, +x: Nat) -> {Ws(rest, 3n+x) == 3n+Ws(rest, x) : Nat}:
  Equal.trans(Nat, Ws(rest, 3n+x), 1n+Ws(rest, 2n+x), 3n+Ws(rest, x),
    Ws_succ(rest, 2n+x), Equal.cong(Nat, Nat, u => 1n+u, Ws(rest, 2n+x), 2n+Ws(rest, x), Ws_2(rest, x)))

# x <= 1 + x
def le_up(+x: Nat) -> N.Le(x, 1n+x):
  N.le_succ(x, x, N.le_refl(x))

def le_up2(+x: Nat) -> N.Le(x, 2n+x):
  N.le_succ(x, 1n+x, le_up(x))

def le_up3(+x: Nat) -> N.Le(x, 3n+x):
  N.le_succ(x, 2n+x, le_up2(x))

def le_up5(+x: Nat) -> N.Le(x, 5n+x):
  N.le_succ(x, 4n+x, N.le_succ(x, 3n+x, le_up3(x)))

def bump1(+rest: List<&2, Bk.Item>, +x: Nat) -> N.Le(Ws(rest, 1n+x), 3n+Ws(rest, x)):
  N.le_rw_l(1n+Ws(rest, x), Ws(rest, 1n+x), 3n+Ws(rest, x), Equal.sym(Nat, Ws(rest, 1n+x), 1n+Ws(rest, x), Ws_succ(rest, x)),
    le_up2(Ws(rest, x)))

def bump2(+rest: List<&2, Bk.Item>, +x: Nat) -> N.Le(Ws(rest, 2n+x), 3n+Ws(rest, x)):
  N.le_rw_l(2n+Ws(rest, x), Ws(rest, 2n+x), 3n+Ws(rest, x), Equal.sym(Nat, Ws(rest, 2n+x), 2n+Ws(rest, x), Ws_2(rest, x)),
    le_up(Ws(rest, x)))

def bump3(+rest: List<&2, Bk.Item>, +x: Nat) -> N.Le(Ws(rest, 3n+x), 3n+Ws(rest, x)):
  %Ws_3(rest, x) : N.Le(Ws(rest, 3n+x), _)
  N.le_refl(Ws(rest, 3n+x))

def bump_t2(+rest: List<&2, Bk.Item>, +a: Bk.Term, +b: Bk.Term) ->
  N.Le(Ws(rest, 3n+Dsz(a, Dsz(b, 0n))), 3n+Ws(rest, 1n+Dsz(a, 1n+Dsz(b, 0n)))):
  +z = Dsz(a, Dsz(b, 0n))
  N.le_rw_r(Ws(rest, 3n+z), 3n+Ws(rest, 2n+z), 3n+Ws(rest, 1n+Dsz(a, 1n+Dsz(b, 0n))),
    Equal.cong(Nat, Nat, u => 3n+Ws(rest, 1n+u), 1n+z, Dsz(a, 1n+Dsz(b, 0n)), Dsz_succ(a, Dsz(b, 0n))),
    bump1(rest, 2n+z))

def bump_mat(+rest: List<&2, Bk.Item>, +h: Bk.Term, +m: Bk.Term) ->
  N.Le(Ws(rest, 5n+Dsz(h, Dsz(m, 0n))), 3n+Ws(rest, 1n+Dsz(h, 1n+Dsz(m, 0n)))):
  +z = Dsz(h, Dsz(m, 0n))
  N.le_rw_r(Ws(rest, 5n+z), 3n+Ws(rest, 2n+z), 3n+Ws(rest, 1n+Dsz(h, 1n+Dsz(m, 0n))),
    Equal.cong(Nat, Nat, u => 3n+Ws(rest, 1n+u), 1n+z, Dsz(h, 1n+Dsz(m, 0n)), Dsz_succ(h, Dsz(m, 0n))),
    bump3(rest, 2n+z))

def bump_t3(+rest: List<&2, Bk.Item>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term) ->
  N.Le(Ws(rest, 5n+Dsz(a, Dsz(b, Dsz(c, 0n)))), 3n+Ws(rest, 1n+Dsz(a, 1n+Dsz(b, 1n+Dsz(c, 0n))))):
  +zc = Dsz(c, 0n)
  +zb = Dsz(b, zc)
  +za = Dsz(a, zb)
  +e1 = Equal.cong(Nat, Nat, u => 1n+u, 1n+za, Dsz(a, 1n+zb), Dsz_succ(a, zb))
  +e2 = Dsz_succ(a, 1n+zb)
  +e3 = Equal.cong(Nat, Nat, u => Dsz(a, 1n+u), 1n+zb, Dsz(b, 1n+zc), Dsz_succ(b, zc))
  +ea = Equal.trans(Nat, 2n+za, 1n+Dsz(a, 1n+zb), Dsz(a, 1n+Dsz(b, 1n+zc)), e1,
    Equal.trans(Nat, 1n+Dsz(a, 1n+zb), Dsz(a, 2n+zb), Dsz(a, 1n+Dsz(b, 1n+zc)), e2, e3))
  N.le_rw_r(Ws(rest, 5n+za), 3n+Ws(rest, 3n+za), 3n+Ws(rest, 1n+Dsz(a, 1n+Dsz(b, 1n+zc))),
    Equal.cong(Nat, Nat, u => 3n+Ws(rest, 1n+u), 2n+za, Dsz(a, 1n+Dsz(b, 1n+zc)), ea),
    bump2(rest, 3n+za))

def bump_def(+rest: List<&2, Bk.Item>, +T: Bk.Term, +v: Bk.Term) ->
  N.Le(Ws(rest, Dsz(T, Dsz(v, 0n))), 3n+Ws(rest, 1n+Dsz(T, 1n+Dsz(v, 0n)))):
  +z = Dsz(T, Dsz(v, 0n))
  +e1 = Equal.cong(Nat, Nat, u => 3n+u, 2n+Ws(rest, z), Ws(rest, 2n+z), Equal.sym(Nat, Ws(rest, 2n+z), 2n+Ws(rest, z), Ws_2(rest, z)))
  +e2 = Equal.cong(Nat, Nat, u => 3n+Ws(rest, 1n+u), 1n+z, Dsz(T, 1n+Dsz(v, 0n)), Dsz_succ(T, Dsz(v, 0n)))
  N.le_rw_r(Ws(rest, z), 5n+Ws(rest, z), 3n+Ws(rest, 1n+Dsz(T, 1n+Dsz(v, 0n))),
    Equal.trans(Nat, 5n+Ws(rest, z), 3n+Ws(rest, 2n+z), 3n+Ws(rest, 1n+Dsz(T, 1n+Dsz(v, 0n))), e1, e2),
    le_up5(Ws(rest, z)))

# Each token adds at most 3
# -------------------------

def succ.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.succ(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, +rest}:
      le_up3(Ws(rest, 0n))
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def names.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.names(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, +rest}:
          le_up3(Ws(rest, 0n))
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{_}, _}:
          Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def defs.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.defs(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{+d}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{_}, _}:
          Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{+ds}, +rest}:
          le_up3(Ws(rest, Wd(ds, Wdef(d, 0n))))
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def def.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.def(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+v}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{+T}, +s3}:
              match s3:
                case Nil{}:
                  Unit{}
                case Con{Bk.Item.quan{_}, _}:
                  Unit{}
                case Con{Bk.Item.nat{_}, _}:
                  Unit{}
                case Con{Bk.Item.name{_}, +rest}:
                  bump_def(rest, T, v)
                case Con{Bk.Item.names{_}, _}:
                  Unit{}
                case Con{Bk.Item.bool{_}, _}:
                  Unit{}
                case Con{Bk.Item.term{_}, _}:
                  Unit{}
                case Con{Bk.Item.def{_}, _}:
                  Unit{}
                case Con{Bk.Item.defs{_}, _}:
                  Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def var.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.var(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, +rest}:
      bump3(rest, 0n)
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def ref.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.ref(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +rest}:
      bump3(rest, 0n)
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def ann.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.ann(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+T}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+x}, +rest}:
          bump_t2(rest, x, T)
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def let.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.let(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+f}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+v}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              bump_t2(rest, v, f)
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def typ.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.typ(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+q}, +rest}:
      bump2(rest, 1n+Dsz(q, 0n))
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def min.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.min(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+b}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+a}, +rest}:
          bump_t2(rest, a, b)
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def all.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.all(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+B}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+A}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              bump_t2(rest, A, B)
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def lam.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.lam(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+f}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, +rest}:
          bump2(rest, 1n+Dsz(f, 0n))
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{_}, _}:
          Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def app.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.app(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+x}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+f}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              bump_t2(rest, f, x)
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def sig.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.sig(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+B}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+A}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              bump_t2(rest, A, B)
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def tup.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.tup(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+b}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+a}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              bump_t2(rest, a, b)
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def prj.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.prj(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+h}, +rest}:
      bump2(rest, 1n+Dsz(h, 0n))
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def enu.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.enu(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, +rest}:
      bump3(rest, 0n)
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def lab.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.lab(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +rest}:
      bump3(rest, 0n)
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def mat.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.mat(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+m}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+h}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, +rest}:
              bump_mat(rest, h, m)
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def eql.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.eql(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+T}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+b}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{+a}, +rest}:
              bump_t3(rest, a, b, T)
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def rwt.le(s0: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.rwt(s0)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+f}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+P}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{+e}, +rest}:
              bump_t3(rest, e, P, f)
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def byte.le(s0: List<&2, Bk.Item>, b: Word(8n)) -> N.Le(Wm(Bk.Book.read.byte(s0, b)), 3n+Ws(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +rest}:
      le_up3(Ws(rest, 0n))
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def token32.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.token32(n, st)), 3n+Ws(st, 0n)):
  match n:
    case 0n:
      rwt.le(st)
    case 1n+_:
      Unit{}

def token24.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.token24(n, st)), 3n+Ws(st, 0n)):
  match n:
    case 0n:
      tup.le(st)
    case 1n:
      prj.le(st)
    case 2n:
      enu.le(st)
    case 3n:
      lab.le(st)
    case 4n:
      mat.le(st)
    case 5n:
      bump3(st, 0n)
    case 6n:
      eql.le(st)
    case 7n:
      bump3(st, 0n)
    case 8n+p:
      token32.le(p, st)

def token16.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.token16(n, st)), 3n+Ws(st, 0n)):
  match n:
    case 0n:
      ann.le(st)
    case 1n:
      let.le(st)
    case 2n:
      typ.le(st)
    case 3n:
      min.le(st)
    case 4n:
      all.le(st)
    case 5n:
      lam.le(st)
    case 6n:
      app.le(st)
    case 7n:
      sig.le(st)
    case 8n+p:
      token24.le(p, st)

def token8.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(Wm(Bk.Book.read.token8(n, st)), 3n+Ws(st, 0n)):
  match n:
    case 0n:
      names.le(st)
    case 1n:
      le_up3(Ws(st, 0n))
    case 2n:
      le_up3(Ws(st, 0n))
    case 3n:
      le_up3(Ws(st, 0n))
    case 4n:
      defs.le(st)
    case 5n:
      def.le(st)
    case 6n:
      var.le(st)
    case 7n:
      ref.le(st)
    case 8n+p:
      token16.le(p, st)

def token.le(n: Nat, +st: List<&2, Bk.Item>, b: Word(8n)) -> N.Le(Wm(Bk.Book.read.token(n, st, b)), 3n+Ws(st, 0n)):
  match n:
    case 0n:
      le_up3(Ws(st, 0n))
    case 1n:
      le_up3(Ws(st, 0n))
    case 2n:
      le_up3(Ws(st, 0n))
    case 3n:
      le_up3(Ws(st, 0n))
    case 4n:
      succ.le(st)
    case 5n:
      le_up3(Ws(st, 0n))
    case 6n:
      byte.le(st, b)
    case 7n:
      le_up3(Ws(st, 0n))
    case 8n+p:
      token8.le(p, st)

def step.le(st: Maybe<List<&2, Bk.Item>>, tag: Word(8n), b: Word(8n)) -> N.Le(Wm(Bk.Book.read.step(st, tag, b)), 3n+Wm(st)):
  match st:
    case None{}:
      Unit{}
    case Some{+s}:
      token.le(Word.to_nat(8n, tag), s, b)


# Reading a book
# --------------

# None is not Some
def IsNone(m: Maybe<List<&2, Bk.Def>>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def none_ne_some(-ds: List<&2, Bk.Def>, e: {None{} == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> Empty:
  %e : IsNone(_)
  Unit{}

# the nodes of a read book
def Vd(m: Maybe<List<&2, Bk.Def>>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{ds}:
      Wd(ds, 0n)

# the end of the reading: the book's nodes are the stack's
def done.le(st: Maybe<List<&2, Bk.Item>>, +ds: List<&2, Bk.Def>, e: {Bk.Book.read.done(st) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)):
  match st:
    case None{}:
      Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
    case Some{s}:
      match s:
        case Nil{}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.quan{_}, _}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.nat{_}, _}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.name{_}, _}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.names{_}, _}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.bool{_}, _}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.term{_}, _}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.def{_}, _}:
          Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))
        case Con{Bk.Item.defs{+ds0}, t}:
          match t:
            case Nil{}:
              %e : N.Le(Nat.double(Vd(_)), Nat.add(Nat.double(Wd(ds0, 0n)), 0n))
              N.le_add_r(Nat.double(Wd(ds0, 0n)), 0n)
            case Con{_, _}:
              Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 0n)), none_ne_some(ds, e))

# 6 + (a + l) = a + (6 + l)
def add_6(a: Nat, +l: Nat) -> {6n+Nat.add(a, l) == Nat.add(a, 6n+l) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_6(p, l) : {7n+Nat.add(p, l) == 1n+_ : Nat}
      {==}

# 6 + 3l = 3(2 + l)
def mul3_add2(+l: Nat) -> {6n+Nat.mul(3n, l) == Nat.mul(3n, 2n+l) : Nat}:
  +x = Nat.add(l, 0n)
  +e1 = Equal.sym(Nat, 2n+Nat.add(l, x), Nat.add(l, 2n+x), add_two(l, x))
  +e2 = Equal.sym(Nat, 2n+Nat.add(l, 2n+Nat.add(l, x)), Nat.add(l, 4n+Nat.add(l, x)), add_two(l, 2n+Nat.add(l, x)))
  +e3 = Equal.sym(Nat, 2n+Nat.add(l, Nat.add(l, x)), Nat.add(l, 2n+Nat.add(l, x)), add_two(l, Nat.add(l, x)))
  +ea = Equal.cong(Nat, Nat, u => 2n+Nat.add(l, 2n+u), Nat.add(l, 2n+x), 2n+Nat.add(l, x), e1)
  +eb = Equal.cong(Nat, Nat, u => 2n+u, Nat.add(l, 4n+Nat.add(l, x)), 2n+Nat.add(l, 2n+Nat.add(l, x)), e2)
  +ec = Equal.cong(Nat, Nat, u => 4n+u, Nat.add(l, 2n+Nat.add(l, x)), 2n+Nat.add(l, Nat.add(l, x)), e3)
  Equal.sym(Nat, Nat.mul(3n, 2n+l), 6n+Nat.mul(3n, l),
    Equal.trans(Nat, Nat.mul(3n, 2n+l), 2n+Nat.add(l, 4n+Nat.add(l, x)), 6n+Nat.mul(3n, l), ea,
      Equal.trans(Nat, 2n+Nat.add(l, 4n+Nat.add(l, x)), 4n+Nat.add(l, 2n+Nat.add(l, x)), 6n+Nat.mul(3n, l), eb, ec)))

def le_up6(+x: Nat) -> N.Le(x, 6n+x):
  N.le_succ(x, 5n+x, le_up5(x))

# the reading: twice the book's weighted nodes are at most twice the stack's
# plus 3 times the bytes left
def go.le(xs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>, +ds: List<&2, Bk.Def>,
  e: {Bk.Book.read.go(xs, st) == Some{ds} : Maybe<List<&2, Bk.Def>>}
) -> N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), Nat.mul(3n, List.length(&2, Word(8n), xs)))):
  match xs:
    case Nil{}:
      done.le(st, ds, e)
    case Con{_, Nil{}}:
      Empty.absurd(N.Le(Nat.double(Wd(ds, 0n)), Nat.add(Nat.double(Wm(st)), 3n)), none_ne_some(ds, e))
    case Con{+tag, Con{+b, +rest}}:
      match st:
        case None{}:
          +l = List.length(&2, Word(8n), rest)
          +dw = Nat.double(Wd(ds, 0n))
          +h1 = N.le_trans(dw, Nat.mul(3n, l), 6n+Nat.mul(3n, l), go.le(rest, None{}, ds, e), le_up6(Nat.mul(3n, l)))
          N.le_rw_r(dw, 6n+Nat.mul(3n, l), Nat.mul(3n, 2n+l), mul3_add2(l), h1)
        case Some{+s}:
          +w1 = Nat.double(Wm(Bk.Book.read.token(Word.to_nat(8n, tag), s, b)))
          +w0 = Nat.double(Ws(s, 0n))
          +l = List.length(&2, Word(8n), rest)
          +l3 = Nat.mul(3n, l)
          +ih = go.le(rest, Bk.Book.read.token(Word.to_nat(8n, tag), s, b), ds, e)
          +hs = N.double_mono(Wm(Bk.Book.read.token(Word.to_nat(8n, tag), s, b)), 3n+Ws(s, 0n), token.le(Word.to_nat(8n, tag), s, b))
          +h = N.le_trans(Nat.double(Wd(ds, 0n)), Nat.add(w1, l3), 6n+Nat.add(w0, l3), ih,
            N.add_mono(w1, 6n+w0, l3, l3, hs, N.le_refl(l3)))
          +h2 = N.le_rw_r(Nat.double(Wd(ds, 0n)), 6n+Nat.add(w0, l3), Nat.add(w0, 6n+l3), add_6(w0, l3), h)
          N.le_rw_r(Nat.double(Wd(ds, 0n)), Nat.add(w0, 6n+l3), Nat.add(w0, Nat.mul(3n, 2n+l)),
            Equal.cong(Nat, Nat, u => Nat.add(w0, u), 6n+l3, Nat.mul(3n, 2n+l), mul3_add2(l)), h2)

# a book read from p has 2 * Wd(ds, 0) <= 3 * |p|
def read.le(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(Nat.double(Wd(ds, 0n)), Nat.mul(3n, List.length(&2, Word(8n), p))):
  go.le(p, Some{Nil{}}, ds, rd)

# The image's length
# ------------------

# the 307 cells of the prefix
def prefix_len(+main: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(main, acc)) == Nat.add(307n, List.length(&2, Cr.Cir.Cell, acc)) : Nat}:
  {==}

# the nodes of the bodies of ds, plus n
def Bl(ds: List<&2, Bk.Def>, n: Nat) -> Nat:
  match ds:
    case Nil{}:
      n
    case Con{Bk.Def{_, _, v, _}, rest}:
      Nsz(v, Bl(rest, n))

# a node of a body moves through the bodies
def bl_swap(ds: List<&2, Bk.Def>, +v: Bk.Term, +a: Nat) -> {Bl(ds, Nsz(v, a)) == Nsz(v, Bl(ds, a)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, +w, _}, +rest}:
      %Nsz_swap(v, w, Bl(rest, a)) : {Nsz(w, Bl(rest, Nsz(v, a))) == _ : Nat}
      %bl_swap(rest, v, a) : {Nsz(w, Bl(rest, Nsz(v, a))) == Nsz(w, _) : Nat}
      {==}

# the cell-bound of the bodies of ds, plus n
def Cl(ds: List<&2, Bk.Def>, n: Nat) -> Nat:
  match ds:
    case Nil{}:
      n
    case Con{Bk.Def{_, _, v, _}, rest}:
      Csz(v, Cl(rest, n))

def Csz_swap(+v: Bk.Term, +w: Bk.Term, +m: Nat) -> {Csz(w, Csz(v, m)) == Csz(v, Csz(w, m)) : Nat}:
  %Csz_dec_r(v, m) : {Csz(w, _) == Csz(v, Csz(w, m)) : Nat}
  %Csz_dec_r(w, Nat.add(Csz(v, 0n), m)) : {_ == Csz(v, Csz(w, m)) : Nat}
  %Csz_dec_r(w, m) : {Nat.add(Csz(w, 0n), Nat.add(Csz(v, 0n), m)) == Csz(v, _) : Nat}
  %Csz_dec_r(v, Nat.add(Csz(w, 0n), m)) : {Nat.add(Csz(w, 0n), Nat.add(Csz(v, 0n), m)) == _ : Nat}
  add_swap(Csz(w, 0n), Csz(v, 0n), m)

def cl_swap(ds: List<&2, Bk.Def>, +v: Bk.Term, +a: Nat) -> {Cl(ds, Csz(v, a)) == Csz(v, Cl(ds, a)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, +w, _}, +rest}:
      %Csz_swap(v, w, Cl(rest, a)) : {Csz(w, Cl(rest, Csz(v, a))) == _ : Nat}
      %cl_swap(rest, v, a) : {Csz(w, Cl(rest, Csz(v, a))) == Csz(w, _) : Nat}
      {==}

def Cl_mono(ds: List<&2, Bk.Def>, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Cl(ds, a), Cl(ds, b)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      Csz_mono(v, Cl(rest, a), Cl(rest, b), Cl_mono(rest, a, b, h))

def Cl_ge(ds: List<&2, Bk.Def>, +a: Nat) -> N.Le(a, Cl(ds, a)):
  match ds:
    case Nil{}:
      N.le_refl(a)
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      N.le_trans(a, Cl(rest, a), Csz(v, Cl(rest, a)), Cl_ge(rest, a), Csz_ge(v, Cl(rest, a)))

def Cl_rev_go(ds: List<&2, Bk.Def>, +acc: List<&2, Bk.Def>, +n: Nat) ->
  {Cl(List.reverse.go(&2, Bk.Def, ds, acc), n) == Cl(ds, Cl(acc, n)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +d = {Bk.Def{k, T, v, o} : Bk.Def}
      Equal.trans(Nat, Cl(List.reverse.go(&2, Bk.Def, rest, Con{d, acc}), n),
        Cl(rest, Csz(v, Cl(acc, n))), Csz(v, Cl(rest, Cl(acc, n))),
        Cl_rev_go(rest, Con{d, acc}, n), cl_swap(rest, v, Cl(acc, n)))

def Cl_rev(+ds: List<&2, Bk.Def>) -> {Cl(List.reverse(&2, Bk.Def, ds), 0n) == Cl(ds, 0n) : Nat}:
  Cl_rev_go(ds, Nil{}, 0n)

# the cells of the bodies: at most Cl
def bodies.go.len(
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +acc: List<&2, Cr.Cir.Cell>
) -> N.Le(List.length(&2, Cr.Cir.Cell, Mc.Img.bodies.go(ds, es, ids, refs, prims, acc)), Cl(ds, List.length(&2, Cr.Cir.Cell, acc))):
  match ds es:
    case Con{Bk.Def{_, _, +v, _}, +rds} Con{Mc.Img.Def{_, _, +upto}, +res}:
      +acc2 = Mc.Img.Out.cells(Mc.Img.go(v, ids, refs, prims, upto, acc))
      +h1 = bodies.go.len(rds, res, ids, refs, prims, acc2)
      +h2 = Cl_mono(rds, List.length(&2, Cr.Cir.Cell, acc2), Csz(v, List.length(&2, Cr.Cir.Cell, acc)),
        go_len(v, ids, refs, prims, upto, acc))
      N.le_rw_r(List.length(&2, Cr.Cir.Cell, Mc.Img.bodies.go(rds, res, ids, refs, prims, acc2)),
        Cl(rds, Csz(v, List.length(&2, Cr.Cir.Cell, acc))), Csz(v, Cl(rds, List.length(&2, Cr.Cir.Cell, acc))),
        cl_swap(rds, v, List.length(&2, Cr.Cir.Cell, acc)),
        N.le_trans(List.length(&2, Cr.Cir.Cell, Mc.Img.bodies.go(rds, res, ids, refs, prims, acc2)),
          Cl(rds, List.length(&2, Cr.Cir.Cell, acc2)), Cl(rds, Csz(v, List.length(&2, Cr.Cir.Cell, acc))), h1, h2))
    case Nil{} Nil{}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Nil{} Con{_, _}:
      N.le_refl(List.length(&2, Cr.Cir.Cell, acc))
    case Con{Bk.Def{_, _, +v, _}, +rds} Nil{}:
      N.le_trans(List.length(&2, Cr.Cir.Cell, acc), Cl(rds, List.length(&2, Cr.Cir.Cell, acc)),
        Csz(v, Cl(rds, List.length(&2, Cr.Cir.Cell, acc))),
        Cl_ge(rds, List.length(&2, Cr.Cir.Cell, acc)), Csz_ge(v, Cl(rds, List.length(&2, Cr.Cir.Cell, acc))))

def bodies_len(+ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie) ->
  N.Le(List.length(&2, Cr.Cir.Cell, Mc.Img.bodies(ds, es, ids, refs, prims)), Cl(ds, 0n)):
  +rds = List.reverse(&2, Bk.Def, ds)
  +res = List.reverse(&2, Mc.Img.Def, es)
  N.le_rw_r(List.length(&2, Cr.Cir.Cell, Mc.Img.bodies.go(rds, res, ids, refs, prims, Nil{})), Cl(rds, 0n), Cl(ds, 0n),
    Cl_rev(ds), bodies.go.len(rds, res, ids, refs, prims, Nil{}))

# the cells of the image: at most 307 + Cl(ds, 0)
def cells_len(+ds: List<&2, Bk.Def>) -> N.Le(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, Cl(ds, 0n))):
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +refs = Mc.Img.refs(es, Mc.Img.Trie.none{})
  +prims = Mc.Img.prims(ds, refs)
  +bd = Mc.Img.bodies(ds, es, ids, refs, prims)
  +h1 = bodies_len(ds, es, ids, refs, prims)
  N.le_rw_l(Nat.add(307n, List.length(&2, Cr.Cir.Cell, bd)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, Cl(ds, 0n)),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, List.length(&2, Cr.Cir.Cell, bd)),
      prefix_len(Mc.Img.trie.find(refs, Pg.Program.name.main()), bd)),
    N.add_mono(307n, 307n, List.length(&2, Cr.Cir.Cell, bd), Cl(ds, 0n), N.le_refl(307n), h1))

# twice the cell-bound of the bodies is at most Wd
def clwd(ds: List<&2, Bk.Def>, +a: Nat, +b: Nat, h: N.Le(Nat.double(a), b)) -> N.Le(Nat.double(Cl(ds, a)), Wd(ds, b)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      +h1 = N.le_rw_l(Dsz(v, Nat.double(a)), Nat.double(Csz(v, a)), Dsz(v, b), Dsz_eq(v, a), Dsz_mono(v, Nat.double(a), b, h))
      +h2 = N.le_trans(Nat.double(Csz(v, a)), Dsz(v, b), Dsz(T, Dsz(v, b)), h1, Dsz_ge(T, Dsz(v, b)))
      %cl_swap(rest, v, a) : N.Le(Nat.double(_), Wd(rest, Dsz(T, Dsz(v, b))))
      clwd(rest, Csz(v, a), Dsz(T, Dsz(v, b)), h2)

def enc_len_step1(+n: U32, +rest: List<&2, Cr.Cir.Cell>,
  ih: N.Le(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, rest, U32.inc(n))), Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Cr.Cir.Cell, rest)))
) -> N.Le(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, rest, U32.inc(n))), Nat.add(U32.to_nat(n), 1n+List.length(&2, Cr.Cir.Cell, rest))):
  +l = List.length(&2, Cr.Cir.Cell, rest)
  N.le_rw_r(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, rest, U32.inc(n))), 1n+Nat.add(U32.to_nat(n), l), Nat.add(U32.to_nat(n), 1n+l),
    Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+l), 1n+Nat.add(U32.to_nat(n), l), N.add_succ_r(U32.to_nat(n), l)),
    N.le_trans(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, rest, U32.inc(n))), Nat.add(U32.to_nat(U32.inc(n)), l), 1n+Nat.add(U32.to_nat(n), l),
      ih, N.add_mono(U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), l, l, N.U32.inc_le(n), N.le_refl(l))))

def enc_len_go_le(xs: List<&2, Cr.Cir.Cell>, +n: U32) ->
  N.Le(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, xs, n)), Nat.add(U32.to_nat(n), List.length(&2, Cr.Cir.Cell, xs))):
  match xs:
    case Nil{}:
      N.le_add_r(U32.to_nat(n), 0n)
    case Con{_, Nil{}}:
      +rest = {Nil{} : List<&2, Cr.Cir.Cell>}
      enc_len_step1(n, rest, enc_len_go_le(rest, U32.inc(n)))
    case Con{_, Con{+a, Nil{}}}:
      +rest = {Con{a, Nil{}} : List<&2, Cr.Cir.Cell>}
      enc_len_step1(n, rest, enc_len_go_le(rest, U32.inc(n)))
    case Con{_, Con{+a, Con{+b, Nil{}}}}:
      +rest = {Con{a, Con{b, Nil{}}} : List<&2, Cr.Cir.Cell>}
      enc_len_step1(n, rest, enc_len_go_le(rest, U32.inc(n)))
    case Con{_, Con{+a, Con{+b, Con{+c, Nil{}}}}}:
      +rest = {Con{a, Con{b, Con{c, Nil{}}}} : List<&2, Cr.Cir.Cell>}
      enc_len_step1(n, rest, enc_len_go_le(rest, U32.inc(n)))
    case Con{_, Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}}}:
      +rest = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : List<&2, Cr.Cir.Cell>}
      enc_len_step1(n, rest, enc_len_go_le(rest, U32.inc(n)))
    case Con{_, Con{+a, Con{+b, Con{+c, Con{+d, Con{+f, Nil{}}}}}}}:
      +rest = {Con{a, Con{b, Con{c, Con{d, Con{f, Nil{}}}}}} : List<&2, Cr.Cir.Cell>}
      enc_len_step1(n, rest, enc_len_go_le(rest, U32.inc(n)))
    case Con{_, Con{+a, Con{+b, Con{+c, Con{+d, Con{+f, Con{+g, Nil{}}}}}}}}:
      +rest = {Con{a, Con{b, Con{c, Con{d, Con{f, Con{g, Nil{}}}}}}} : List<&2, Cr.Cir.Cell>}
      enc_len_step1(n, rest, enc_len_go_le(rest, U32.inc(n)))
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}}:
      +l = List.length(&2, Cr.Cir.Cell, rest)
      N.le_rw_r(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, rest, U32.add(n, 8))), 8n+Nat.add(U32.to_nat(n), l), Nat.add(U32.to_nat(n), 8n+l),
        N.add_8_r(U32.to_nat(n), l),
        N.le_trans(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, rest, U32.add(n, 8))), Nat.add(U32.to_nat(U32.add(n, 8)), l), 8n+Nat.add(U32.to_nat(n), l),
          enc_len_go_le(rest, U32.add(n, 8)), N.add_mono(U32.to_nat(U32.add(n, 8)), 8n+U32.to_nat(n), l, l, N.U32.add8_le(n), N.le_refl(l))))

# the U32 count of a list is at most its length
def enc_len_le(+xs: List<&2, Cr.Cir.Cell>) -> N.Le(U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, xs)), List.length(&2, Cr.Cir.Cell, xs)):
  +l = List.length(&2, Cr.Cir.Cell, xs)
  N.le_rw_r(U32.to_nat(Cr.Wasm.encode.len.go(Cr.Cir.Cell, xs, 0)), Nat.add(U32.to_nat(0), l), l, N.zero_add(l), enc_len_go_le(xs, 0))

# Halves and powers
# -----------------

# 2a <= 2b gives a <= b
def half_le(+a: Nat, +b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a:
    case 0n:
      N.le_zero(b)
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(N.Le(1n+p, 0n), h)
        case 1n+q:
          half_le(p, q, h)

# 1 + 2a <= 2b gives 1 + a <= b
def half_lt(+a: Nat, +b: Nat, h: N.Le(1n+Nat.double(a), Nat.double(b))) -> N.Le(1n+a, b):
  match a:
    case 0n:
      match b:
        case 0n:
          Empty.absurd(N.Le(1n, 0n), h)
        case 1n+q:
          N.le_zero(q)
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(N.Le(2n+p, 0n), h)
        case 1n+q:
          half_lt(p, q, h)

# y <= 2y
def le_double(+y: Nat) -> N.Le(y, Nat.double(y)):
  match y:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), le_double(p))

# x <= 2^k x
def D_ge(+k: Nat, +x: Nat) -> N.Le(x, N.D(k, x)):
  match k:
    case 0n:
      N.le_refl(x)
    case 1n+q:
      N.le_trans(x, N.D(q, x), Nat.double(N.D(q, x)), D_ge(q, x), le_double(N.D(q, x)))

# 67108864 is the word of bit 26
def lit_M2() -> {67108864 == U32{N.bit(32n, 26n)} : U32}:
  {==}

# 67108864 = 2^26
def val_M2() -> {U32.to_nat(67108864) == N.D(26n, 1n) : Nat}:
  %Equal.sym(U32, 67108864, U32{N.bit(32n, 26n)}, lit_M2()) : {U32.to_nat(_) == N.D(26n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 26n)}), Word.to_nat(32n, N.bit(32n, 26n)), N.u32_to_nat(N.bit(32n, 26n))) : {_ == N.D(26n, 1n) : Nat}
  N.bit_val(32n, 26n, Unit{})

# The counter of Img.small
# ------------------------

# an increment below a bigger word adds 1
def Word.inc_ge(+n: Nat, w: Word(n), w2: Word(n), h: N.Le(1n+Word.to_nat(n, w), Word.to_nat(n, w2))) ->
  N.Le(1n+Word.to_nat(n, w), Word.to_nat(n, Word.inc(n, w))):
  match n:
    case 0n:
      match w w2:
        case WNil{} WNil{}:
          h
    case 1n+p:
      match w w2:
        case WCon{False{}, +t} WCon{False{}, _}:
          N.le_refl(1n+Nat.double(Word.to_nat(p, t)))
        case WCon{False{}, +t} WCon{True{}, _}:
          N.le_refl(1n+Nat.double(Word.to_nat(p, t)))
        case WCon{True{}, +t} WCon{False{}, +t2}:
          N.double_mono(1n+Word.to_nat(p, t), Word.to_nat(p, Word.inc(p, t)),
            Word.inc_ge(p, t, t2, half_le(1n+Word.to_nat(p, t), Word.to_nat(p, t2), h)))
        case WCon{True{}, +t} WCon{True{}, +t2}:
          N.double_mono(1n+Word.to_nat(p, t), Word.to_nat(p, Word.inc(p, t)),
            Word.inc_ge(p, t, t2, half_lt(Word.to_nat(p, t), Word.to_nat(p, t2), h)))

def U32.inc_ge(a: U32, b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> N.Le(1n+U32.to_nat(a), U32.to_nat(U32.inc(a))):
  match a b:
    case U32{x} U32{y}:
      Word.inc_ge(32n, x, y, h)

def bnat_lt(b: Bool, +x: Nat, +y: Nat, h: N.Le(1n+N.bnat(b, x), Nat.double(y))) -> N.Le(1n+x, y):
  match b:
    case False{}:
      half_lt(x, y, h)
    case True{}:
      half_le(1n+x, y, h)

def bnat3_ge(+b0: Bool, +b1: Bool, +b2: Bool, +x: Nat, +y: Nat, h: N.Le(1n+x, y)) ->
  N.Le(8n+N.bnat(b0, N.bnat(b1, N.bnat(b2, x))), N.bnat(b0, N.bnat(b1, N.bnat(b2, y)))):
  +h2 = N.le_rw_l(N.bnat(b2, 1n+x), 2n+N.bnat(b2, x), N.bnat(b2, y), N.bnat_add(b2, 1n, x), N.bnat_mono(b2, 1n+x, y, h))
  +h1 = N.le_rw_l(N.bnat(b1, 2n+N.bnat(b2, x)), 4n+N.bnat(b1, N.bnat(b2, x)), N.bnat(b1, N.bnat(b2, y)),
    N.bnat_add(b1, 2n, N.bnat(b2, x)), N.bnat_mono(b1, 2n+N.bnat(b2, x), N.bnat(b2, y), h2))
  N.le_rw_l(N.bnat(b0, 4n+N.bnat(b1, N.bnat(b2, x))), 8n+N.bnat(b0, N.bnat(b1, N.bnat(b2, x))), N.bnat(b0, N.bnat(b1, N.bnat(b2, y))),
    N.bnat_add(b0, 4n, N.bnat(b1, N.bnat(b2, x))), N.bnat_mono(b0, 4n+N.bnat(b1, N.bnat(b2, x)), N.bnat(b1, N.bnat(b2, y)), h1))

def U32.add8_ge(a: U32, +M8: U32, +w2: Word(29n),
  eM8: {M8 == U32{WCon{False{}, WCon{False{}, WCon{False{}, w2}}}} : U32},
  h: N.Le(1n+U32.to_nat(a), U32.to_nat(M8))
) -> N.Le(8n+U32.to_nat(a), U32.to_nat(U32.add(a, 8))):
  match a:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +t}}}}:
      +w = {WCon{b0, WCon{b1, WCon{b2, t}}} : Word(32n)}
      +w8 = {WCon{False{}, WCon{False{}, WCon{False{}, w2}}} : Word(32n)}
      +h0 = N.le_rw_r(1n+Word.to_nat(32n, w), U32.to_nat(M8), Word.to_nat(32n, w8),
        Equal.trans(Nat, U32.to_nat(M8), U32.to_nat(U32{w8}), Word.to_nat(32n, w8),
          Equal.cong(U32, Nat, u => U32.to_nat(u), M8, U32{w8}, eM8), N.u32_to_nat(w8)), h)
      +h1 = N.le_rw_l(1n+Word.to_nat(32n, w), 1n+N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, t)))),
        Nat.double(Nat.double(Nat.double(Word.to_nat(29n, w2)))),
        Equal.cong(Nat, Nat, z => 1n+z, Word.to_nat(32n, w), N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, t)))),
          N.Word.to_nat_3(b0, b1, b2, t)), h0)
      +lt2 = bnat_lt(b2, Word.to_nat(29n, t), Word.to_nat(29n, w2),
        bnat_lt(b1, N.bnat(b2, Word.to_nat(29n, t)), Nat.double(Word.to_nat(29n, w2)),
          bnat_lt(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, t))), Nat.double(Nat.double(Word.to_nat(29n, w2))), h1)))
      +hi = Word.inc_ge(29n, t, w2, lt2)
      +h2 = bnat3_ge(b0, b1, b2, Word.to_nat(29n, t), Word.to_nat(29n, Word.inc(29n, t)), hi)
      +h3 = N.le_rw_l(8n+N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, t)))), 8n+Word.to_nat(32n, w),
        N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, Word.inc(29n, t))))),
        Equal.cong(Nat, Nat, z => 8n+z, N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, t)))), Word.to_nat(32n, w),
          Equal.sym(Nat, Word.to_nat(32n, w), N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, t)))), N.Word.to_nat_3(b0, b1, b2, t))), h2)
      +h4 = N.le_rw_r(8n+Word.to_nat(32n, w), N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, Word.inc(29n, t))))),
        Word.to_nat(32n, N.add8_word(w)),
        Equal.sym(Nat, Word.to_nat(32n, N.add8_word(w)), N.bnat(b0, N.bnat(b1, N.bnat(b2, Word.to_nat(29n, Word.inc(29n, t))))),
          N.Word.to_nat_3(b0, b1, b2, Word.inc(29n, t))), h3)
      N.le_rw_r(8n+Word.to_nat(32n, w), U32.to_nat(N.add8_u32(U32{w})), U32.to_nat(U32.add(U32{w}, 8)),
        Equal.cong(U32, Nat, u => U32.to_nat(u), N.add8_u32(U32{w}), U32.add(U32{w}, 8),
          Equal.sym(U32, U32.add(U32{w}, 8), N.add8_u32(U32{w}), N.U32.add8_eq(U32{w}))), h4)

def small_go_false(xs: List<&2, Word(8n)>, +n: U32) -> {Mc.Img.small.go(xs, False{}, n) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}}}:
      {==}

def val_M8_M() -> {8n+U32.to_nat(67108856) == 1n+U32.to_nat(67108863) : Nat}:
  Equal.trans(Nat, 8n+U32.to_nat(67108856), N.D(26n, 1n), 1n+U32.to_nat(67108863),
    N.val_M8(), Equal.sym(Nat, 1n+U32.to_nat(67108863), N.D(26n, 1n), N.val_M()))

def small.step1(
  b: Bool, +n: U32, +M1: U32, +rest: List<&2, Word(8n)>,
  eb: {U32.is_lt(n, M1) == b : Bool},
  e: {Mc.Img.small.go(rest, b, U32.inc(n)) == True{} : Bool},
  ih: {Mc.Img.small.go(rest, True{}, U32.inc(n)) == True{} : Bool} -> N.Le(U32.to_nat(U32.inc(n)), U32.to_nat(M1)) ->
    N.Le(Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)), U32.to_nat(M1))
) -> N.Le(Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)), U32.to_nat(M1)):
  match b:
    case False{}:
      +ef = Equal.trans(Bool, False{}, Mc.Img.small.go(rest, False{}, U32.inc(n)), True{},
        Equal.sym(Bool, Mc.Img.small.go(rest, False{}, U32.inc(n)), False{}, small_go_false(rest, U32.inc(n))), e)
      Empty.absurd(N.Le(Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)), U32.to_nat(M1)), N.false_ne_true(ef))
    case True{}:
      +x = U32.to_nat(n)
      +m = U32.to_nat(M1)
      +l = List.length(&2, Word(8n), rest)
      +lt = N.rel_lt(U32.cmp(n, M1), x, m, N.U32.rel(n, M1), eb)
      +hi = U32.inc_ge(n, M1, lt)
      +hn2 = N.le_trans(U32.to_nat(U32.inc(n)), 1n+x, m, N.U32.inc_le(n), lt)
      N.le_rw_l(1n+Nat.add(x, l), Nat.add(x, 1n+l), m, Equal.sym(Nat, Nat.add(x, 1n+l), 1n+Nat.add(x, l), N.add_succ_r(x, l)),
        N.le_trans(1n+Nat.add(x, l), Nat.add(U32.to_nat(U32.inc(n)), l), m,
          N.add_mono(1n+x, U32.to_nat(U32.inc(n)), l, l, hi, N.le_refl(l)), ih(e, hn2)))

def small.step8(
  b: Bool, +n: U32, +M1: U32, +M8: U32, +w2: Word(29n), +rest: List<&2, Word(8n)>,
  eb: {U32.is_lt(n, M8) == b : Bool},
  eM8w: {M8 == U32{WCon{False{}, WCon{False{}, WCon{False{}, w2}}}} : U32},
  vm8: {8n+U32.to_nat(M8) == 1n+U32.to_nat(M1) : Nat},
  e: {Mc.Img.small.go(rest, b, U32.add(n, 8)) == True{} : Bool},
  ih: {Mc.Img.small.go(rest, True{}, U32.add(n, 8)) == True{} : Bool} -> N.Le(U32.to_nat(U32.add(n, 8)), U32.to_nat(M1)) ->
    N.Le(Nat.add(U32.to_nat(U32.add(n, 8)), List.length(&2, Word(8n), rest)), U32.to_nat(M1))
) -> N.Le(Nat.add(U32.to_nat(n), 8n+List.length(&2, Word(8n), rest)), U32.to_nat(M1)):
  match b:
    case False{}:
      +ef = Equal.trans(Bool, False{}, Mc.Img.small.go(rest, False{}, U32.add(n, 8)), True{},
        Equal.sym(Bool, Mc.Img.small.go(rest, False{}, U32.add(n, 8)), False{}, small_go_false(rest, U32.add(n, 8))), e)
      Empty.absurd(N.Le(Nat.add(U32.to_nat(n), 8n+List.length(&2, Word(8n), rest)), U32.to_nat(M1)), N.false_ne_true(ef))
    case True{}:
      +x = U32.to_nat(n)
      +m = U32.to_nat(M1)
      +l = List.length(&2, Word(8n), rest)
      +lt = N.rel_lt(U32.cmp(n, M8), x, U32.to_nat(M8), N.U32.rel(n, M8), eb)
      +hi = U32.add8_ge(n, M8, w2, eM8w, lt)
      +h8m = N.le_rw_r(1n+(8n+x), 8n+U32.to_nat(M8), 1n+m, vm8, lt)
      +hn2 = N.le_trans(U32.to_nat(U32.add(n, 8)), 8n+x, m, N.U32.add8_le(n), h8m)
      N.le_rw_l(8n+Nat.add(x, l), Nat.add(x, 8n+l), m, N.add_8_r(x, l),
        N.le_trans(8n+Nat.add(x, l), Nat.add(U32.to_nat(U32.add(n, 8)), l), m,
          N.add_mono(8n+x, U32.to_nat(U32.add(n, 8)), l, l, hi, N.le_refl(l)), ih(e, hn2)))

def small.go.le(
  xs: List<&2, Word(8n)>, +n: U32,
  +M1: U32, +eM1: {M1 == 67108863 : U32},
  +M8: U32, +eM8: {M8 == 67108856 : U32},
  +w2: Word(29n), +eM8w: {M8 == U32{WCon{False{}, WCon{False{}, WCon{False{}, w2}}}} : U32},
  +vm8: {8n+U32.to_nat(M8) == 1n+U32.to_nat(M1) : Nat},
  hn: N.Le(U32.to_nat(n), U32.to_nat(M1)),
  e: {Mc.Img.small.go(xs, True{}, n) == True{} : Bool}
) -> N.Le(Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs)), U32.to_nat(M1)):
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), N.add_zero(U32.to_nat(n))) : N.Le(_, U32.to_nat(M1))
      hn
    case Con{_, Nil{}}:
      +rest = {Nil{} : List<&2, Word(8n)>}
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M1, 67108863, eM1)
      small.step1(U32.is_lt(n, 67108863), n, M1, rest, eb, e, e2 => h2 => small.go.le(rest, U32.inc(n), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))
    case Con{_, Con{+a, Nil{}}}:
      +rest = {Con{a, Nil{}} : List<&2, Word(8n)>}
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M1, 67108863, eM1)
      small.step1(U32.is_lt(n, 67108863), n, M1, rest, eb, e, e2 => h2 => small.go.le(rest, U32.inc(n), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))
    case Con{_, Con{+a, Con{+b, Nil{}}}}:
      +rest = {Con{a, Con{b, Nil{}}} : List<&2, Word(8n)>}
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M1, 67108863, eM1)
      small.step1(U32.is_lt(n, 67108863), n, M1, rest, eb, e, e2 => h2 => small.go.le(rest, U32.inc(n), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))
    case Con{_, Con{+a, Con{+b, Con{+c, Nil{}}}}}:
      +rest = {Con{a, Con{b, Con{c, Nil{}}}} : List<&2, Word(8n)>}
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M1, 67108863, eM1)
      small.step1(U32.is_lt(n, 67108863), n, M1, rest, eb, e, e2 => h2 => small.go.le(rest, U32.inc(n), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))
    case Con{_, Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}}}:
      +rest = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : List<&2, Word(8n)>}
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M1, 67108863, eM1)
      small.step1(U32.is_lt(n, 67108863), n, M1, rest, eb, e, e2 => h2 => small.go.le(rest, U32.inc(n), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))
    case Con{_, Con{+a, Con{+b, Con{+c, Con{+d, Con{+f, Nil{}}}}}}}:
      +rest = {Con{a, Con{b, Con{c, Con{d, Con{f, Nil{}}}}}} : List<&2, Word(8n)>}
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M1, 67108863, eM1)
      small.step1(U32.is_lt(n, 67108863), n, M1, rest, eb, e, e2 => h2 => small.go.le(rest, U32.inc(n), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))
    case Con{_, Con{+a, Con{+b, Con{+c, Con{+d, Con{+f, Con{+g, Nil{}}}}}}}}:
      +rest = {Con{a, Con{b, Con{c, Con{d, Con{f, Con{g, Nil{}}}}}}} : List<&2, Word(8n)>}
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M1, 67108863, eM1)
      small.step1(U32.is_lt(n, 67108863), n, M1, rest, eb, e, e2 => h2 => small.go.le(rest, U32.inc(n), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}}:
      +eb = Equal.cong(U32, Bool, u => U32.is_lt(n, u), M8, 67108856, eM8)
      small.step8(U32.is_lt(n, 67108856), n, M1, M8, w2, rest, eb, eM8w, vm8, e, e2 => h2 => small.go.le(rest, U32.add(n, 8), M1, eM1, M8, eM8, w2, eM8w, vm8, h2, e2))

# Img.small(xs, n) true, n <= M = 67108863: n + |xs| <= M
def small.le(xs: List<&2, Word(8n)>, +n: U32, +M: U32, +eM: {M == 67108863 : U32}, hn: N.Le(U32.to_nat(n), U32.to_nat(M)),
  e: {Mc.Img.small(xs, n) == True{} : Bool}
) -> N.Le(Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs)), U32.to_nat(M)):
  +vm8 = Equal.trans(Nat, 8n+U32.to_nat(67108856), 1n+U32.to_nat(67108863), 1n+U32.to_nat(M),
    val_M8_M(), Equal.cong(U32, Nat, u => 1n+U32.to_nat(u), 67108863, M, Equal.sym(U32, M, 67108863, eM)))
  small.go.le(xs, n, M, eM, 67108856, {==}, N.ones(29n, 23n), N.lit_M8(), vm8, hn, e)

# The image
# ---------

# x < y makes the comparison LT
def lt_true(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, r), h)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, N.weaken(x, y, h))))

# a < c rewritten on the left
def lt_rw_l(-a: Nat, -b: Nat, -c: Nat, e: {a == b : Nat}, h: N.Le(1n+a, c)) -> N.Le(1n+b, c):
  %e : N.Le(1n+_, c)
  h

# 0 is at most every U32
def le_zero_u32(+M: U32) -> N.Le(U32.to_nat(0), U32.to_nat(M)):
  N.le_zero(U32.to_nat(M))

# 2^(1 + q) x = 2 (2^q x)
def D_succ(+q: Nat, +x: Nat) -> {N.D(1n+q, x) == Nat.double(N.D(q, x)) : Nat}:
  {==}

# 2^2 x = 4x
def D_2(+x: Nat) -> {N.D(2n, x) == Nat.double(Nat.double(x)) : Nat}:
  {==}

# 3 + 3m = 3(1 + m)
def mul3_succ(+m: Nat) -> {3n+Nat.mul(3n, m) == Nat.mul(3n, 1n+m) : Nat}:
  +x = Nat.add(m, 0n)
  +e1 = Equal.sym(Nat, Nat.add(m, 1n+x), 1n+Nat.add(m, x), N.add_succ_r(m, x))
  +e2 = add_two(m, Nat.add(m, x))
  +ea = Equal.cong(Nat, Nat, u => 1n+Nat.add(m, 1n+u), 1n+Nat.add(m, x), Nat.add(m, 1n+x), e1)
  +eb = Equal.cong(Nat, Nat, u => 1n+u, 2n+Nat.add(m, Nat.add(m, x)), Nat.add(m, 2n+Nat.add(m, x)), e2)
  Equal.trans(Nat, 3n+Nat.mul(3n, m), 1n+Nat.add(m, 2n+Nat.add(m, x)), Nat.mul(3n, 1n+m), eb, ea)

# 3(2x) = 2(3x)
def mul3_double(+x: Nat) -> {Nat.mul(3n, Nat.double(x)) == Nat.double(Nat.mul(3n, x)) : Nat}:
  +e1 = N.double_add(x, 0n)
  +e2 = N.double_add(x, Nat.add(x, 0n))
  +e3 = N.double_add(x, Nat.add(x, Nat.add(x, 0n)))
  +ea = Equal.cong(Nat, Nat, u => Nat.add(Nat.double(x), Nat.add(Nat.double(x), u)),
    Nat.add(Nat.double(x), 0n), Nat.double(Nat.add(x, 0n)), Equal.sym(Nat, Nat.double(Nat.add(x, 0n)), Nat.add(Nat.double(x), 0n), e1))
  +eb = Equal.cong(Nat, Nat, u => Nat.add(Nat.double(x), u),
    Nat.add(Nat.double(x), Nat.double(Nat.add(x, 0n))), Nat.double(Nat.add(x, Nat.add(x, 0n))),
    Equal.sym(Nat, Nat.double(Nat.add(x, Nat.add(x, 0n))), Nat.add(Nat.double(x), Nat.double(Nat.add(x, 0n))), e2))
  +ec = Equal.sym(Nat, Nat.double(Nat.mul(3n, x)), Nat.add(Nat.double(x), Nat.double(Nat.add(x, Nat.add(x, 0n)))), e3)
  Equal.trans(Nat, Nat.mul(3n, Nat.double(x)), Nat.add(Nat.double(x), Nat.add(Nat.double(x), Nat.double(Nat.add(x, 0n)))),
    Nat.double(Nat.mul(3n, x)), ea,
    Equal.trans(Nat, Nat.add(Nat.double(x), Nat.add(Nat.double(x), Nat.double(Nat.add(x, 0n)))),
      Nat.add(Nat.double(x), Nat.double(Nat.add(x, Nat.add(x, 0n)))), Nat.double(Nat.mul(3n, x)), eb, ec))

# 3(4x) = 4(3x)
def mul3_quad(+x: Nat) -> {Nat.mul(3n, Nat.double(Nat.double(x))) == Nat.double(Nat.double(Nat.mul(3n, x))) : Nat}:
  Equal.trans(Nat, Nat.mul(3n, Nat.double(Nat.double(x))), Nat.double(Nat.mul(3n, Nat.double(x))),
    Nat.double(Nat.double(Nat.mul(3n, x))), mul3_double(Nat.double(x)),
    Equal.cong(Nat, Nat, u => Nat.double(u), Nat.mul(3n, Nat.double(x)), Nat.double(Nat.mul(3n, x)), mul3_double(x)))

# x + 3x = 4x
def add_mul3(+x: Nat) -> {Nat.add(x, Nat.mul(3n, x)) == Nat.double(Nat.double(x)) : Nat}:
  N.mul_D(2n, x)

# a book of at most m bytes, 1 + m = 4h, 307 <= h, has an image of fewer
# than 4h cells (m and h stay variables: the checker never expands them)
def core.len(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +m: Nat, +h24: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hl: N.Le(List.length(&2, Word(8n), p), m),
  vm: {1n+m == Nat.double(Nat.double(h24)) : Nat},
  h307: N.Le(307n, h24)
) -> N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.double(Nat.double(h24))):
  +l = List.length(&2, Word(8n), p)
  +w = Wd(ds, 0n)
  +b = Cl(ds, 0n)
  +cells = Mc.Img.cells(ds)
  +h2 = N.le_trans(Nat.double(w), Nat.mul(3n, l), Nat.mul(3n, m), read.le(p, ds, rd), N.mul_mono_r(3n, l, m, hl))
  +hb4 = N.le_trans(Nat.double(Nat.double(b)), Nat.double(w), Nat.mul(3n, m),
    N.double_mono(Nat.double(b), w, clwd(ds, 0n, 0n, Unit{})), h2)
  +h3 = N.le_trans(1n+Nat.double(Nat.double(b)), 1n+Nat.mul(3n, m), 3n+Nat.mul(3n, m), hb4, le_up2(1n+Nat.mul(3n, m)))
  +e3 = Equal.trans(Nat, 3n+Nat.mul(3n, m), Nat.mul(3n, 1n+m), Nat.double(Nat.double(Nat.mul(3n, h24))),
    mul3_succ(m),
    Equal.trans(Nat, Nat.mul(3n, 1n+m), Nat.mul(3n, Nat.double(Nat.double(h24))), Nat.double(Nat.double(Nat.mul(3n, h24))),
      Equal.cong(Nat, Nat, u => Nat.mul(3n, u), 1n+m, Nat.double(Nat.double(h24)), vm), mul3_quad(h24)))
  +h4 = N.le_rw_r(1n+Nat.double(Nat.double(b)), 3n+Nat.mul(3n, m), Nat.double(Nat.double(Nat.mul(3n, h24))), e3, h3)
  +h5 = half_lt(b, Nat.mul(3n, h24), half_lt(Nat.double(b), Nat.double(Nat.mul(3n, h24)), h4))
  +h6 = N.add_mono(307n, h24, 1n+b, Nat.mul(3n, h24), h307, h5)
  +h7 = N.le_rw_r(Nat.add(307n, 1n+b), Nat.add(h24, Nat.mul(3n, h24)), Nat.double(Nat.double(h24)), add_mul3(h24), h6)
  +h8 = N.le_rw_l(Nat.add(307n, 1n+b), 1n+Nat.add(307n, b), Nat.double(Nat.double(h24)), N.add_succ_r(307n, b), h7)
  N.le_trans(1n+List.length(&2, Cr.Cir.Cell, cells), 1n+Nat.add(307n, b), Nat.double(Nat.double(h24)), cells_len(ds), h8)

# the same, for the U32 count of the cells
def core(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +m: Nat, +h24: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hl: N.Le(List.length(&2, Word(8n), p), m),
  vm: {1n+m == Nat.double(Nat.double(h24)) : Nat},
  h307: N.Le(307n, h24)
) -> N.Le(1n+U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))), Nat.double(Nat.double(h24))):
  +cells = Mc.Img.cells(ds)
  +len = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  N.le_trans(1n+U32.to_nat(len), 1n+List.length(&2, Cr.Cir.Cell, cells), Nat.double(Nat.double(h24)), enc_len_le(cells),
    core.len(p, ds, m, h24, rd, hl, vm, h307))

# the image of a book of fewer than 2^26 bytes has fewer than 2^26 cells
def img.small.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {U32.is_lt(Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), 67108864) == True{} : Bool}:
  +l = List.length(&2, Word(8n), p)
  +m = U32.to_nat(67108863)
  +d9 = N.D(9n, 1n)
  +h24 = N.D(24n, 1n)
  +h26 = N.D(26n, 1n)
  +len = Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))
  +h0 = small.le(p, 0, 67108863, {==}, le_zero_u32(67108863), small)
  +h1 = N.le_rw_l(Nat.add(U32.to_nat(0), l), l, m, N.zero_add(l), h0)
  +eq26 = Equal.trans(Nat, h26, N.D(2n, h24), Nat.double(Nat.double(h24)),
    Equal.sym(Nat, N.D(2n, h24), h26, N.D_add(2n, 24n, 26n, 1n, {==})), D_2(h24))
  +vm = Equal.trans(Nat, 1n+m, h26, Nat.double(Nat.double(h24)), N.val_M(), eq26)
  +h307 = N.le_trans(307n, d9, h24, Unit{},
    N.le_rw_r(d9, N.D(15n, d9), h24, N.D_add(15n, 9n, 24n, 1n, {==}), D_ge(15n, d9)))
  +h10 = core(p, ds, m, h24, rd, h1, vm, h307)
  +e = Equal.trans(Nat, Nat.double(Nat.double(h24)), h26, U32.to_nat(67108864),
    Equal.sym(Nat, h26, Nat.double(Nat.double(h24)), eq26), Equal.sym(Nat, U32.to_nat(67108864), h26, val_M2()))
  +h11 = N.le_rw_r(1n+U32.to_nat(len), Nat.double(Nat.double(h24)), U32.to_nat(67108864), e, h10)
  lt_true(U32.cmp(len, 67108864), U32.to_nat(len), U32.to_nat(67108864), N.U32.rel(len, 67108864), h11)

# 1 + a <= b makes a < b
def lt_nat(+a: Nat, +b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a:
    case 0n:
      match b:
        case 0n:
          Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
        case 1n+q:
          {==}
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h)
        case 1n+q:
          lt_nat(p, q, h)

# the image of a book of fewer than 2^26 bytes has fewer than 2^26 cells,
# counted as a Nat
def img.small.nat(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {Nat.is_lt(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864)) == True{} : Bool}:
  +l = List.length(&2, Word(8n), p)
  +m = U32.to_nat(67108863)
  +d9 = N.D(9n, 1n)
  +h24 = N.D(24n, 1n)
  +h26 = N.D(26n, 1n)
  +n = List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))
  +h0 = small.le(p, 0, 67108863, {==}, le_zero_u32(67108863), small)
  +h1 = N.le_rw_l(Nat.add(U32.to_nat(0), l), l, m, N.zero_add(l), h0)
  +eq26 = Equal.trans(Nat, h26, N.D(2n, h24), Nat.double(Nat.double(h24)),
    Equal.sym(Nat, N.D(2n, h24), h26, N.D_add(2n, 24n, 26n, 1n, {==})), D_2(h24))
  +vm = Equal.trans(Nat, 1n+m, h26, Nat.double(Nat.double(h24)), N.val_M(), eq26)
  +h307 = N.le_trans(307n, d9, h24, Unit{},
    N.le_rw_r(d9, N.D(15n, d9), h24, N.D_add(15n, 9n, 24n, 1n, {==}), D_ge(15n, d9)))
  +h10 = core.len(p, ds, m, h24, rd, h1, vm, h307)
  +e = Equal.trans(Nat, Nat.double(Nat.double(h24)), h26, U32.to_nat(67108864),
    Equal.sym(Nat, h26, Nat.double(Nat.double(h24)), eq26), Equal.sym(Nat, U32.to_nat(67108864), h26, val_M2()))
  +h11 = N.le_rw_r(1n+n, Nat.double(Nat.double(h24)), U32.to_nat(67108864), e, h10)
  lt_nat(n, U32.to_nat(67108864), h11)

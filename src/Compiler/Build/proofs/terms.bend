# names for the terms that the proofs of this area write again and again

import Base
import ../../../Shared/shared.bend as Sh
import ../../../Program/impl.bend as Im
import ../../../Book/impl.bend as Im2
import ../../Flow/impl.bend as Im3
import ../../Recode/impl.bend as Im4

def Tup.Q13(k: List<&2, Word(8n)>, q2: Im2.Quan, c: Im2.Term, d: Im2.Term) -> Im2.Term:
  Im2.Term.Tup{Im2.Quan.Q1{}, Im2.Term.Lab{k}, Im2.Term.Tup{q2, c, d}}

def Sig.Q1(A: Im2.Term, B: Im2.Term) -> Im2.Term:
  Im2.Term.Sig{Im2.Quan.Q1{}, A, B}

def Tup.Tup(q2: Im2.Quan, x: Im2.Term, q3: Im2.Quan, r: Im2.Term, v: List<&2, Word(8n)>) -> Im2.Term:
  Im2.Term.Tup{q2, x, Im2.Term.Tup{q3, r, Im2.Term.Lab{v}}}

def code.one(c: Im3.Code, t: Im4.Mode, d0: Im3.Code, ls: Im4.Levels(), +m: Nat, ks: Im4.Seens()) -> Bool:
  Im4.Same.code(c, t, Im4.Code.one(d0), Im4.Levels.more(ls, 1n, m), 1n+m, ks)

def Tup.Q12(rest: Im2.Term, u: List<&2, Word(8n)>) -> Im2.Term:
  Im2.Term.Tup{Im2.Quan.Q1{}, rest, Im2.Term.Lab{u}}

def and.fits2(a: Im3.Atom, b: Im3.Atom) -> Bool:
  Bool.and(Im3.Atom.fits(a), Im3.Atom.fits(b))

def Tup.Lab(k: List<&2, Word(8n)>, w: Im2.Term, rest: Im2.Term, u: List<&2, Word(8n)>) -> Im2.Term:
  Im2.Term.Tup{Im2.Quan.Q1{}, Im2.Term.Lab{k}, Im2.Term.Tup{Im2.Quan.Q1{}, w, Im2.Term.Tup{Im2.Quan.Q1{}, rest, Im2.Term.Lab{u}}}}

def and.fits(a: Im3.Atom, u: Im3.Atom, i: Im3.Atom) -> Bool:
  Bool.and(Bool.and(Im3.Atom.fits(a), Im3.Atom.fits(u)), Im3.Atom.fits(i))

def Tup.Q1(bv: List<&2, Word(8n)>, u1: List<&2, Word(8n)>) -> Im2.Term:
  Im2.Term.Tup{Im2.Quan.Q1{}, Im2.Term.Lab{bv}, Im2.Term.Lab{u1}}

def Tup.Q14(k: List<&2, Word(8n)>, bt: List<&2, Word(8n)>, u1: List<&2, Word(8n)>, w: Im2.Term, u2: List<&2, Word(8n)>) -> Im2.Term:
  Im2.Term.Tup{Im2.Quan.Q1{}, Im2.Term.Lab{k}, Im2.Term.Tup{Im2.Quan.Q1{}, Tup.Q1(bt, u1), Tup.Q12(w, u2)}}

def is_eq.unit(u1: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(u1, Im.Program.name.unit())


# names for the terms that the proofs of this area write again and again

import Base
import ../../Eval/impl.bend as Im
import ../../Book/impl.bend as Im2
import ../live.bend as Li
import ../impl.bend as Im3

def is_quan.Q2(a2: Im2.Term) -> Bool:
  Im3.Term.is_quan(a2, Im2.Quan.Q2{})

def Lab.name(p: Im2.Quan, q: Im2.Quan) -> Im2.Term:
  Im2.Term.Lab{Im.Quan.name(Im.Quan.min(p, q))}

def App.Lab(q: Im2.Quan, m1: Im2.Term, j: List<&2, Word(8n)>) -> Im2.Term:
  Im2.Term.App{q, m1, Im2.Term.Lab{j}}

def App.Prj(q: Im2.Quan, h: Im2.Term, r: Im2.Quan, a: Im2.Term, b: Im2.Term) -> Im2.Term:
  Im2.Term.App{q, Im2.Term.Prj{h}, Im2.Term.Tup{r, a, b}}

def App.Mat(q: Im2.Quan, k: List<&2, Word(8n)>, h: Im2.Term, m: Im2.Term, j: List<&2, Word(8n)>) -> Im2.Term:
  Im2.Term.App{q, Im2.Term.Mat{k, h, m}, Im2.Term.Lab{j}}

def is_quan.Q0(a2: Im2.Term) -> Bool:
  Im3.Term.is_quan(a2, Im2.Quan.Q0{})

def Piece.of2(cols: List<&2, Bool>, ps: List<&2, Bool>) -> Li.Piece:
  Li.Piece{List.length(&2, Bool, cols), ps}

def is_quan.Q1(a2: Im2.Term) -> Bool:
  Im3.Term.is_quan(a2, Im2.Quan.Q1{})

def App.App(+q: Im2.Quan, q2: Im2.Quan, h1: Im2.Term, a2: Im2.Term, b2: Im2.Term) -> Im2.Term:
  Im2.Term.App{q, Im2.Term.App{Im.Quan.fld(q2, q), h1, a2}, b2}

def allows.uses(z0: Im2.Quan, z2: Im2.Term) -> Bool:
  Li.Quan.allows(z0, Li.Term.uses(z2, 0n))

def spine.subst(ys: List<&2, Im.Arg>, u: Im2.Term, e: List<&2, Im2.Term>) -> Im2.Term:
  Im.Term.spine(ys, Im.Term.subst(u, e, 0n))


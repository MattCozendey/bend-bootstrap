# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../../../Program/impl.bend as Im2
import ../../../Eval/impl.bend as Im3
import ../spec.bend as Sp
import ../impl.bend as Im4
import ../../../Shared/num/float.bend as Fl

def flt.real_div() -> Im4.Prim:
  Im4.Prim.flt{Im4.Flt.real_div{}}

def flt.dir_is_up() -> Im4.Prim:
  Im4.Prim.flt{Im4.Flt.dir_is_up{}}

def is_former.ren(r: Im4.Ren, t: Im.Term) -> Bool:
  Im3.Term.is_former(Im4.Term.ren(r, t))

def flt.real_integral() -> Im4.Prim:
  Im4.Prim.flt{Im4.Flt.real_integral{}}

def flt.round_final() -> Im4.Prim:
  Im4.Prim.flt{Im4.Flt.round_final{}}

def App.Q0(k: List<&2, Word(8n)>, tm0: Im.Term) -> Im.Term:
  Im.Term.App{Im.Quan.Q0{}, Im.Term.Ref{k}, tm0}

def flt.classify_of() -> Im4.Prim:
  Im4.Prim.flt{Im4.Flt.classify_of{}}

def word.width(m: Nat, e: Nat, z: Word(Fl.Float.width(m, e))) -> Im.Term:
  Sp.T.word(Fl.Float.width(m, e), z)

def flt.add_class() -> Im4.Prim:
  Im4.Prim.flt{Im4.Flt.add_class{}}

def shift.u32(x: U32) -> Im.Term:
  Im3.Term.shift(Sp.T.u32(x), 1n, 0n)

def ren.ren(+r: Im4.Ren, t: Im.Term) -> Im.Term:
  Im4.Term.ren(r, Im4.Term.ren(r, t))

def or.vals(q: Im.Quan, ds: List<&2, Im.Def>, x: Im.Term) -> Bool:
  Bool.or(Bool.not(Im3.Quan.live(q)), Im3.Eval.vals(ds, x, False{}))

def and.vals(+ds: List<&2, Im.Def>, f: Im.Term, q: Im.Quan, x: Im.Term) -> Bool:
  Bool.and(Im3.Eval.vals(ds, f, True{}), or.vals(q, ds, x))

def shift.nat(p: Nat) -> Im.Term:
  Im3.Term.shift(Sp.T.nat(p), 2n, 0n)

def Lab.unit() -> Im.Term:
  Im.Term.Lab{Im2.Program.name.unit()}

def Tup.Tup(rq2: Im.Term, tf2: Im.Term) -> Im.Term:
  Im.Term.Tup{Im.Quan.Q1{}, rq2, Im.Term.Tup{Im.Quan.Q1{}, tf2, Lab.unit()}}

def Tup.Q1() -> Im.Term:
  Im.Term.Tup{Im.Quan.Q1{}, Im.Term.Var{1n}, Im.Term.Tup{Im.Quan.Q1{}, Im.Term.Var{0n}, Lab.unit()}}


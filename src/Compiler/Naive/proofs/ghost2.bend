# Naive: what a ghost's term is
# =============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./nodes.bend as N
import ./nodes2.bend as M
import ./walk.bend as W
import ./kind.bend as Kd
import ./eval.bend as E
import ./ghost.bend as Gh
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../Prims/proofs/terms.bend as Te

def ff.No(-t: Bk.Term, -e: List<&2, Bk.Term>, h: {False{} == True{} : Bool}) -> Ki.No(El.Term.is_data(El.Term.subst(t, e, 0n))):
  Ki.ff(Ki.No(El.Term.is_data(El.Term.subst(t, e, 0n))), h)

def isT(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def ff.isT(-t: Bk.Term, -e: List<&2, Bk.Term>, h: {False{} == True{} : Bool}) -> Ki.No(isT(El.Term.subst(t, e, 0n))):
  Ki.ff(Ki.No(isT(El.Term.subst(t, e, 0n))), h)


def isL(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

def ff.isL(-t: Bk.Term, -e: List<&2, Bk.Term>, h: {False{} == True{} : Bool}) -> Ki.No(isL(El.Term.subst(t, e, 0n))):
  Ki.ff(Ki.No(isL(El.Term.subst(t, e, 0n))), h)


# The kinds of terms
# ------------------

def ty.data(t: Bk.Term, h: Ki.Yes(Gh.is_ty(t))) -> Ki.No(El.Term.is_data(t)):
  match t:
    case Bk.Term.Var{_}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Ref{_}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Ann{_, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.App{_, _, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Prj{_}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Efq{}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff(Ki.No(El.Term.is_data(t)), h)

def ty.tup(t: Bk.Term, h: Ki.Yes(Gh.is_ty(t))) -> Ki.No(isT(t)):
  match t:
    case Bk.Term.Var{_}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Ref{_}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Ann{_, _}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.App{_, _, _}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Prj{_}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Efq{}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      Ki.ff(Ki.No(isT(t)), h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff(Ki.No(isT(t)), h)

def ty.lab(t: Bk.Term, h: Ki.Yes(Gh.is_ty(t))) -> Ki.No(isL(t)):
  match t:
    case Bk.Term.Var{_}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Ref{_}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Ann{_, _}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.App{_, _, _}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Prj{_}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Efq{}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      Ki.ff(Ki.No(isL(t)), h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff(Ki.No(isL(t)), h)

def ty.vl(t: Bk.Term, -ds: List<&2, Bk.Def>, h: Ki.Yes(Gh.is_ty(t))) -> E.Vl(ds, t):
  match t:
    case Bk.Term.Var{_}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Ref{_}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Ann{_, _}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.App{_, _, _}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Prj{_}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Efq{}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      Ki.ff(E.Vl(ds, t), h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff(E.Vl(ds, t), h)

def node.data(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(El.Term.takes(t))) -> Ki.No(El.Term.is_data(El.Term.subst(t, e, 0n))):
  match t:
    case Bk.Term.Var{_}:
      ff.No(t, e, h)
    case Bk.Term.Ref{_}:
      ff.No(t, e, h)
    case Bk.Term.Ann{_, _}:
      ff.No(t, e, h)
    case Bk.Term.Let{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Typ{_}:
      ff.No(t, e, h)
    case Bk.Term.Min{_, _}:
      ff.No(t, e, h)
    case Bk.Term.All{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Sig{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Tup{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      ff.No(t, e, h)
    case Bk.Term.Lab{_}:
      ff.No(t, e, h)
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Rfl{}:
      ff.No(t, e, h)
    case Bk.Term.Rwt{_, _, _}:
      ff.No(t, e, h)

def node.tup(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(El.Term.takes(t))) -> Ki.No(isT(El.Term.subst(t, e, 0n))):
  match t:
    case Bk.Term.Var{_}:
      ff.isT(t, e, h)
    case Bk.Term.Ref{_}:
      ff.isT(t, e, h)
    case Bk.Term.Ann{_, _}:
      ff.isT(t, e, h)
    case Bk.Term.Let{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Typ{_}:
      ff.isT(t, e, h)
    case Bk.Term.Min{_, _}:
      ff.isT(t, e, h)
    case Bk.Term.All{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Sig{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Tup{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      ff.isT(t, e, h)
    case Bk.Term.Lab{_}:
      ff.isT(t, e, h)
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Rfl{}:
      ff.isT(t, e, h)
    case Bk.Term.Rwt{_, _, _}:
      ff.isT(t, e, h)

def node.lab(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(El.Term.takes(t))) -> Ki.No(isL(El.Term.subst(t, e, 0n))):
  match t:
    case Bk.Term.Var{_}:
      ff.isL(t, e, h)
    case Bk.Term.Ref{_}:
      ff.isL(t, e, h)
    case Bk.Term.Ann{_, _}:
      ff.isL(t, e, h)
    case Bk.Term.Let{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Typ{_}:
      ff.isL(t, e, h)
    case Bk.Term.Min{_, _}:
      ff.isL(t, e, h)
    case Bk.Term.All{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Sig{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Tup{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      ff.isL(t, e, h)
    case Bk.Term.Lab{_}:
      ff.isL(t, e, h)
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Rfl{}:
      ff.isL(t, e, h)
    case Bk.Term.Rwt{_, _, _}:
      ff.isL(t, e, h)

def node.vl(t: Bk.Term, -ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, h: Ki.Yes(El.Term.takes(t))) -> E.Vl(ds, El.Term.subst(t, e, 0n)):
  match t:
    case Bk.Term.Var{_}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Ref{_}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Ann{_, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Typ{_}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Min{_, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.All{_, _, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Lab{_}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Rfl{}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff(E.Vl(ds, El.Term.subst(t, e, 0n)), h)

def node.waits(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(El.Term.takes(t))) -> {W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}:
  match t:
    case Bk.Term.Var{_}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Ref{_}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Ann{_, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Typ{_}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Min{_, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.All{_, _, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff({W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}, h)

def runs.data(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(Gh.runs(t))) -> Ki.No(El.Term.is_data(El.Term.subst(t, e, 0n))):
  match t:
    case Bk.Term.Var{_}:
      ff.No(t, e, h)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      ff.No(t, e, h)
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Lam{_, _}:
      ff.No(t, e, h)
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Tup{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Prj{_}:
      ff.No(t, e, h)
    case Bk.Term.Enu{_}:
      ff.No(t, e, h)
    case Bk.Term.Lab{_}:
      ff.No(t, e, h)
    case Bk.Term.Mat{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Efq{}:
      ff.No(t, e, h)
    case Bk.Term.Eql{_, _, _}:
      ff.No(t, e, h)
    case Bk.Term.Rfl{}:
      ff.No(t, e, h)
    case Bk.Term.Rwt{_, _, _}:
      {==}

def runs.tup(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(Gh.runs(t))) -> Ki.No(isT(El.Term.subst(t, e, 0n))):
  match t:
    case Bk.Term.Var{_}:
      ff.isT(t, e, h)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      ff.isT(t, e, h)
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Lam{_, _}:
      ff.isT(t, e, h)
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Tup{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Prj{_}:
      ff.isT(t, e, h)
    case Bk.Term.Enu{_}:
      ff.isT(t, e, h)
    case Bk.Term.Lab{_}:
      ff.isT(t, e, h)
    case Bk.Term.Mat{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Efq{}:
      ff.isT(t, e, h)
    case Bk.Term.Eql{_, _, _}:
      ff.isT(t, e, h)
    case Bk.Term.Rfl{}:
      ff.isT(t, e, h)
    case Bk.Term.Rwt{_, _, _}:
      {==}

def runs.lab(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(Gh.runs(t))) -> Ki.No(isL(El.Term.subst(t, e, 0n))):
  match t:
    case Bk.Term.Var{_}:
      ff.isL(t, e, h)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      ff.isL(t, e, h)
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Lam{_, _}:
      ff.isL(t, e, h)
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Tup{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Prj{_}:
      ff.isL(t, e, h)
    case Bk.Term.Enu{_}:
      ff.isL(t, e, h)
    case Bk.Term.Lab{_}:
      ff.isL(t, e, h)
    case Bk.Term.Mat{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Efq{}:
      ff.isL(t, e, h)
    case Bk.Term.Eql{_, _, _}:
      ff.isL(t, e, h)
    case Bk.Term.Rfl{}:
      ff.isL(t, e, h)
    case Bk.Term.Rwt{_, _, _}:
      {==}

def data.eq(g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> {Cd.Val.is_data(Gh.val(sg, g)) == El.Term.is_data(Gh.tm(g)) : Bool}:
  match g:
    case Gh.G.tup{+q, +a, +b}:
      (ha, hb) = h
      -t2 = Cd.Val.is_data(Gh.val(sg, b))
      -t1 = Cd.Val.is_data(Gh.val(sg, a))
      -t3 = Bool.and(Bool.or(Cd.Quan.is_dead(q), t1), t2)
      %data.eq(a, sg, ds, ha) : {t3 == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Term.is_data(Gh.tm(b))) : Bool}
      %data.eq(b, sg, ds, hb) : {t3 == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), t1), _) : Bool}
      {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}} : @q2: Bk.Quan -> {Bool.and(Bool.or(Cd.Quan.is_dead(q2), t1), t2) == Bool.and(Bool.or(Bool.not(El.Quan.live(q2)), t1), t2) : Bool}}(q)
    case Gh.G.opq{t}:
      Equal.sym(Bool, El.Term.is_data(t), False{}, ty.data(t, h))
    case Gh.G.fun{u, es}:
      (hu, _) = h
      Equal.sym(Bool, El.Term.is_data(Gh.subst.te(u, es)), False{}, node.data(u, Gh.te(es), hu))
    case Gh.G.par{k, _, xs, _, _}:
      Equal.sym(Bool, El.Term.is_data(Gh.rt(Gh.xa(xs), k)), False{}, {\{Nil: {==}; \{Con: \{El.Arg: _ => _ => _ => {==}; \{}}; \{}}} : @xs2: List<&2, El.Arg> -> Ki.No(El.Term.is_data(Gh.rt(xs2, k)))}(Gh.xa(xs)))
    case Gh.G.thk{u, es}:
      (hu, _) = h
      Equal.sym(Bool, El.Term.is_data(Gh.subst.te(u, es)), False{}, runs.data(u, Gh.te(es), hu))
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

def fits.eq(p: Bk.Quan, g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> {N.fits(p, Gh.val(sg, g)) == El.Quan.fits(p, Gh.tm(g)) : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      data.eq(g, sg, ds, h)

# Pairs and labels
# ----------------

type TV<-sg: Nm.Trie<Nv.Sig>, -g: Gh.G> is Data:
  TV.tup{r: Bk.Quan, a: Gh.G, b: Gh.G, e: {Gh.G.tup{r, a, b} == g : Gh.G}}
  TV.no{ht: Ki.No(isT(Gh.tm(g))), hv: Ki.No(M.is_tup(Gh.val(sg, g)))}

type LV<-sg: Nm.Trie<Nv.Sig>, -g: Gh.G> is Data:
  LV.lab{j: List<&2, Word(8n)>, e: {Gh.G.lab{j} == g : Gh.G}}
  LV.no{ht: Ki.No(isL(Gh.tm(g))), hv: Ki.No(M.is_lab(Gh.val(sg, g)))}

def tv(g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> TV<sg, g>:
  match g:
    case Gh.G.tup{+r, +a, +b}:
      TV.tup{r, a, b, {==}}
    case Gh.G.opq{t}:
      TV.no{ty.tup(t, h), {==}}
    case Gh.G.fun{u, es}:
      (hu, _) = h
      TV.no{node.tup(u, Gh.te(es), hu), {==}}
    case Gh.G.par{k, _, xs, _, _}:
      TV.no{{\{Nil: {==}; \{Con: \{El.Arg: _ => _ => _ => {==}; \{}}; \{}}} : @xs2: List<&2, El.Arg> -> Ki.No(isT(Gh.rt(xs2, k)))}(Gh.xa(xs)), {==}}
    case Gh.G.thk{u, es}:
      (hu, _) = h
      TV.no{runs.tup(u, Gh.te(es), hu), {==}}
    case Gh.G.lab{_}:
      TV.no{{==}, {==}}
    case Gh.G.rfl{}:
      TV.no{{==}, {==}}
    case Gh.G.bad{_}:
      TV.no{{==}, {==}}
    case Gh.G.ref{_, _}:
      TV.no{{==}, {==}}
    case Gh.G.nil{}:
      TV.no{{==}, {==}}
    case Gh.G.con{_, _, _}:
      TV.no{{==}, {==}}
    case Gh.G.arg{_, _, _}:
      TV.no{{==}, {==}}

def lv(g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> LV<sg, g>:
  match g:
    case Gh.G.lab{+j}:
      LV.lab{j, {==}}
    case Gh.G.opq{t}:
      LV.no{ty.lab(t, h), {==}}
    case Gh.G.fun{u, es}:
      (hu, _) = h
      LV.no{node.lab(u, Gh.te(es), hu), {==}}
    case Gh.G.par{k, _, xs, _, _}:
      LV.no{{\{Nil: {==}; \{Con: \{El.Arg: _ => _ => _ => {==}; \{}}; \{}}} : @xs2: List<&2, El.Arg> -> Ki.No(isL(Gh.rt(xs2, k)))}(Gh.xa(xs)), {==}}
    case Gh.G.thk{u, es}:
      (hu, _) = h
      LV.no{runs.lab(u, Gh.te(es), hu), {==}}
    case Gh.G.rfl{}:
      LV.no{{==}, {==}}
    case Gh.G.tup{_, _, _}:
      LV.no{{==}, {==}}
    case Gh.G.bad{_}:
      LV.no{{==}, {==}}
    case Gh.G.ref{_, _}:
      LV.no{{==}, {==}}
    case Gh.G.nil{}:
      LV.no{{==}, {==}}
    case Gh.G.con{_, _, _}:
      LV.no{{==}, {==}}
    case Gh.G.arg{_, _, _}:
      LV.no{{==}, {==}}

# Spines of a def
# ---------------

# the live arguments are values
def vargs(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{q, x}, rest}:
      vargs(ds, rest) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))

def rt.args(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>) -> {vargs(ds, xs) == El.Eval.vals(ds, Gh.rt(xs, k), True{}) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{q, x}, rest}:
      %rt.args(rest, k, ds) : {vargs(ds, xs) == Bool.and(_, Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})) : Bool}
      {==}

def rt.head(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {El.Term.head(Gh.rt(xs, k)) == Bk.Term.Ref{k} : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, rest}:
      rt.head(rest, k)

def rt.argl(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>, +ys: List<&2, El.Arg>) -> {El.Term.args(Gh.rt(xs, k), ys) == Gh.rapp(xs, ys) : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, rest}:
      rt.argl(rest, k, Con{El.Arg{q, x}, ys})

def mt.is(m: Maybe<Bk.Term>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def cw.bod(m: Maybe<Bk.Def>, +v: Bk.Term, +xs: List<&2, El.Arg>, e: {Gh.bod(m) == Some{v} : Maybe<Bk.Term>}) -> {El.Eval.callWalk.def(m, xs) == El.Eval.walk(v, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case Some{Bk.Def{_, _, +w, _}}:
      %e : {El.Eval.walk(w, Nil{}, xs) == El.Eval.walk({\{Some: t => t; \{None: w; \{}}} : @m2: Maybe<Bk.Term> -> Bk.Term}(_), Nil{}, xs) : Maybe<Maybe<Bk.Term>>}
      {==}
    case None{}:
      Empty.absurd({m == El.Eval.walk(v, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}, (%Equal.sym(Maybe<Bk.Term>, None{}, Some{v}, e) : mt.is(_); Unit{} : Empty))

# the walk of a spine of the def k
def rt.walk(+xs: List<&2, El.Arg>, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.callWalk(ds, Gh.rt(xs, k)) == W.ev(W.WP(v, Nil{}, Gh.rapp(xs, Nil{}))) : Maybe<Maybe<Bk.Term>>}:
  +t1 = Gh.rapp(xs, Nil{})
  %Equal.sym(Bk.Term, El.Term.head(Gh.rt(xs, k)), Bk.Term.Ref{k}, rt.head(xs, k)) :
    {El.Eval.callWalk.head(ds, _, El.Term.args(Gh.rt(xs, k), Nil{})) == W.ev(W.WP(v, Nil{}, t1)) : Maybe<Maybe<Bk.Term>>}
  %Equal.sym(List<&2, El.Arg>, El.Term.args(Gh.rt(xs, k), Nil{}), t1, rt.argl(xs, k, Nil{})) :
    {El.Eval.callWalk.head(ds, Bk.Term.Ref{k}, _) == W.ev(W.WP(v, Nil{}, t1)) : Maybe<Maybe<Bk.Term>>}
  %W.wp.eval(v, Nil{}, t1) : {El.Eval.callWalk.def(El.Book.get(ds, k), t1) == _ : Maybe<Maybe<Bk.Term>>}
  cw.bod(El.Book.get(ds, k), v, t1, h)

# a spine whose walk waits is a value
def rt.vl(+xs: List<&2, El.Arg>, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, -u: Bk.Term, -e: List<&2, Bk.Term>, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>},
  hw: {W.WP(v, Nil{}, Gh.rapp(xs, Nil{})) == W.WR.waits{u, e} : W.WR}, hv: Ki.Yes(vargs(ds, xs))) -> E.Vl(ds, Gh.rt(xs, k)):
  -t1 = W.WP(v, Nil{}, Gh.rapp(xs, Nil{}))
  E.as_args(ds, Gh.rt(xs, k), (%rt.args(xs, k, ds) : Ki.Yes(_); hv : Ki.Yes(El.Eval.vals(ds, Gh.rt(xs, k), True{}))),
    (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Gh.rt(xs, k)), W.ev(t1), rt.walk(xs, k, v, ds, h)) : Ki.Yes(El.Eval.waits(_));
      (%Equal.sym(W.WR, t1, W.WR.waits{u, e}, hw) : Ki.Yes(El.Eval.waits(W.ev(_))); {==} : Ki.Yes(El.Eval.waits(W.ev(t1))))
      : Ki.Yes(El.Eval.waits(El.Eval.callWalk(ds, Gh.rt(xs, k))))))

# a live part is a value
def lv.or(q: Bk.Quan, fa: Bool, -ds: List<&2, Bk.Def>, -a: Bk.Term, h: Ki.Yes(Bool.or(Cd.Quan.is_dead(q), fa)), ha: Gh.Imp(fa, E.Vl(ds, a))) ->
  Ki.Yes(Te.or.vals(q, ds, a)):
  match q fa:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} True{}:
      ha
    case Bk.Quan.Q2{} True{}:
      ha
    case Bk.Quan.Q1{} False{}:
      Ki.ff(Ki.Yes(El.Eval.vals(ds, a, fa)), h)
    case Bk.Quan.Q2{} False{}:
      Ki.ff(Ki.Yes(El.Eval.vals(ds, a, fa)), h)

def VF(g: Gh.G, m: Gh.Md, -ds: List<&2, Bk.Def>) -> Data:
  match m:
    case Gh.Md.val{}:
      Gh.Imp(Gh.full(g), E.Vl(ds, Gh.tm(g)))
    case Gh.Md.env{}:
      Gh.Tt()
    case Gh.Md.args{}:
      Ki.Yes(vargs(ds, Gh.xa(g)))

def vf(g: Gh.G, m: Gh.Md, +ds: List<&2, Bk.Def>, h: Gh.wfm(g, m, ds)) -> VF(g, m, ds):
  match g m:
    case Gh.G.opq{t} Gh.Md.val{}:
      ty.vl(t, ds, h)
    case Gh.G.tup{+q, +a, +b} Gh.Md.val{}:
      (ha, hb) = h
      {\{Bk.Quan.Q0: \{True: \{True: ha2 => hb2 => hb2; \{False: ha2 => hb2 => {==}; \{}}}; \{False: \{True: ha2 => hb2 => hb2; \{False: ha2 => hb2 => {==}; \{}}}; \{}}}; \{Bk.Quan.Q1: \{True: \{True: ha2 => hb2 => (%Equal.sym(Bool, El.Eval.vals(ds, Gh.tm(a), False{}), True{}, ha2) : Ki.Yes(Bool.and(_, El.Eval.vals(ds, Gh.tm(b), False{}))); hb2); \{False: ha2 => hb2 => {==}; \{}}}; \{False: \{True: ha2 => hb2 => {==}; \{False: ha2 => hb2 => {==}; \{}}}; \{}}}; \{Bk.Quan.Q2: \{True: \{True: ha2 => hb2 => (%Equal.sym(Bool, El.Eval.vals(ds, Gh.tm(a), False{}), True{}, ha2) : Ki.Yes(Bool.and(_, El.Eval.vals(ds, Gh.tm(b), False{}))); hb2); \{False: ha2 => hb2 => {==}; \{}}}; \{False: \{True: ha2 => hb2 => {==}; \{False: ha2 => hb2 => {==}; \{}}}; \{}}}; \{}}}} : @q2: Bk.Quan -> @fa2: Bool -> @fb2: Bool -> @ha2: Gh.Imp(fa2, E.Vl(ds, Gh.tm(a))) -> @hb2: Gh.Imp(fb2, E.Vl(ds, Gh.tm(b))) -> Gh.Imp(Bool.or(Cd.Quan.is_dead(q2), fa2) && fb2, E.Vl(ds, Bk.Term.Tup{q2, Gh.tm(a), Gh.tm(b)}))}(q, Gh.full(a), Gh.full(b), vf(a, m, ds, ha), vf(b, m, ds, hb))
    case Gh.G.ref{+k, +v} Gh.Md.val{}:
      (hb, hu) = h
      {\{Tuple: u2 => \{Tuple: e2 => hw2 => rt.vl(Nil{}, k, v, ds, u2, e2, hb, hw2, {==}); \{}}; \{}} : @h2: Sigma<&2, &2, Bk.Term, u3 => Sigma<&2, &2, List<&2, Bk.Term>, e3 => {W.WP(v, Nil{}, Nil{}) == W.WR.waits{u3, e3} : W.WR}>> -> E.Vl(ds, Bk.Term.Ref{k})}(Kd.wr.wait(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hu)))
    case Gh.G.fun{u, es} Gh.Md.val{}:
      (hu, _) = h
      node.vl(u, ds, Gh.te(es), hu)
    case Gh.G.par{+k, +v, +xs, +u, +e} Gh.Md.val{}:
      ((hb, _), hu, hw, hx) = h
      rt.vl(Gh.xa(xs), k, v, ds, u, e, hb, hw, vf(xs, Gh.Md.args{}, ds, hx))
    case Gh.G.arg{+q, +a, +b} Gh.Md.args{}:
      (hf, ha, hb) = h
      Ki.and.i(vargs(ds, Gh.xa(b)), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, Gh.tm(a), False{})), vf(b, m, ds, hb), lv.or(q, Gh.full(a), ds, Gh.tm(a), hf, vf(a, Gh.Md.val{}, ds, ha)))
    case Gh.G.lab{_} Gh.Md.val{}:
      {==}
    case Gh.G.lab{_} Gh.Md.env{}:
      {==}
    case Gh.G.lab{_} Gh.Md.args{}:
      {==}
    case Gh.G.rfl{} Gh.Md.val{}:
      {==}
    case Gh.G.rfl{} Gh.Md.env{}:
      {==}
    case Gh.G.rfl{} Gh.Md.args{}:
      {==}
    case Gh.G.opq{_} Gh.Md.env{}:
      {==}
    case Gh.G.opq{_} Gh.Md.args{}:
      {==}
    case Gh.G.tup{_, _, _} Gh.Md.env{}:
      {==}
    case Gh.G.tup{_, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.bad{_} Gh.Md.val{}:
      {==}
    case Gh.G.bad{_} Gh.Md.env{}:
      {==}
    case Gh.G.bad{_} Gh.Md.args{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.fun{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.fun{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.par{_, _, _, _, _} Gh.Md.env{}:
      {==}
    case Gh.G.par{_, _, _, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.val{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.nil{} Gh.Md.val{}:
      {==}
    case Gh.G.nil{} Gh.Md.env{}:
      {==}
    case Gh.G.nil{} Gh.Md.args{}:
      {==}
    case Gh.G.con{_, _, _} Gh.Md.val{}:
      {==}
    case Gh.G.con{_, _, _} Gh.Md.env{}:
      {==}
    case Gh.G.con{_, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.arg{_, _, _} Gh.Md.val{}:
      {==}
    case Gh.G.arg{_, _, _} Gh.Md.env{}:
      {==}

def vl.full(+g: Gh.G, +ds: List<&2, Bk.Def>, h: Gh.wf(g, ds), e: Ki.Yes(Gh.full(g))) -> E.Vl(ds, Gh.tm(g)):
  By.bool(Gh.full(g), b => @h2: Gh.Imp(b, E.Vl(ds, Gh.tm(g))) -> @e2: Ki.Yes(b) -> E.Vl(ds, Gh.tm(g)), h2 => e2 => h2, h2 => e2 => Ki.ff(E.Vl(ds, Gh.tm(g)), e2))(vf(g, Gh.Md.val{}, ds, h))(e)

def args.full(+R: Gh.G, +ds: List<&2, Bk.Def>, h: Gh.wa(R, ds)) -> Ki.Yes(vargs(ds, Gh.xa(R))):
  vf(R, Gh.Md.args{}, ds, h)

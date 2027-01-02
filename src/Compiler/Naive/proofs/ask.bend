# Naive: what is no request
# =========================
#
# A value that is no Do{req, k} asks for nothing, and Session.unstep.as_do says the
# same of its term. One def for each place where the shape can differ.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Session/impl.bend as Sn
import ../../Code/impl.bend as Cd
import ../turns.bend as Nu
import ./nodes2.bend as M
import ./ghost2.bend as G2
import ../../../Shared/proofs/kit.bend as Ki
import ../../Select/proofs/terms.bend as Te
import ../../Drive/proofs/terms.bend as Te2

def ask.no1(v: Cd.Val, h: Ki.No(M.is_tup(v))) -> {Nu.Val.ask(v) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      Ki.ft({Nu.Val.ask(v) == Nu.Turn.none{} : Nu.Turn}, h)
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def ask.no2(v: Cd.Val, -b: Cd.Val, h: Ki.No(M.is_lab(v))) -> {Nu.Val.ask(Te2.tup.Q1(v, b)) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      Ki.ft({Nu.Val.ask(Te2.tup.Q1(v, b)) == Nu.Turn.none{} : Nu.Turn}, h)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def ask.no3(v: Cd.Val, -j: List<&2, Word(8n)>, h: Ki.No(M.is_tup(v))) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, v}) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      Ki.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, v}) == Nu.Turn.none{} : Nu.Turn}, h)
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def ask.no4(v: Cd.Val, -j: List<&2, Word(8n)>, -c: Cd.Val, h: Ki.No(M.is_tup(v))) -> {Te2.ask.tup(j, c, v) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      Ki.ft({Te2.ask.tup(j, c, v) == Nu.Turn.none{} : Nu.Turn}, h)
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def ask.no5(v: Cd.Val, -j: List<&2, Word(8n)>, -c: Cd.Val, -k: Cd.Val, h: Ki.No(M.is_lab(v))) -> {Te2.ask.Q1(j, c, k, v) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      Ki.ft({Te2.ask.Q1(j, c, k, v) == Nu.Turn.none{} : Nu.Turn}, h)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def do.no1(v: Bk.Term, h: Ki.No(G2.isT(v))) -> {Sn.Session.unstep.as_do(v) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  match v:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      Ki.ft({Sn.Session.unstep.as_do(v) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def do.no2(v: Bk.Term, -b: Bk.Term, h: Ki.No(G2.isL(v))) -> {Sn.Session.unstep.as_do(Te.Tup.Q12(v, b)) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  match v:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      Ki.ft({Sn.Session.unstep.as_do(Te.Tup.Q12(v, b)) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def do.no3(v: Bk.Term, -j: List<&2, Word(8n)>, h: Ki.No(G2.isT(v))) -> {Sn.Session.unstep.as_do(Te.Tup.Q1(j, v)) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  match v:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      Ki.ft({Sn.Session.unstep.as_do(Te.Tup.Q1(j, v)) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def do.no4(v: Bk.Term, -j: List<&2, Word(8n)>, -c: Bk.Term, h: Ki.No(G2.isT(v))) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Te.Tup.Q12(c, v)}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  match v:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      Ki.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Te.Tup.Q12(c, v)}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def do.no5(v: Bk.Term, -j: List<&2, Word(8n)>, -c: Bk.Term, -k: Bk.Term, h: Ki.No(G2.isL(v))) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Te.Tup.Q12(k, v)}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  match v:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      Ki.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Te.Tup.Q12(k, v)}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

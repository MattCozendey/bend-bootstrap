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
import ./kit.bend as K
import ./nodes2.bend as M
import ./ghost2.bend as G2

def ask.no1(v: Cd.Val, h: {M.is_tup(v) == False{} : Bool}) -> {Nu.Val.ask(v) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{+x0, +x1, +x2}:
      K.ft({Nu.Val.ask(Cd.Val.tup{x0, x1, x2}) == Nu.Turn.none{} : Nu.Turn}, h)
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

def ask.no2(v: Cd.Val, -b: Cd.Val, h: {M.is_lab(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, v, b}) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{+x0}:
      K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{x0}, b}) == Nu.Turn.none{} : Nu.Turn}, h)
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

def ask.no3(v: Cd.Val, -j: List<&2, Word(8n)>, h: {M.is_tup(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, v}) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{+x0, +x1, +x2}:
      K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{x0, x1, x2}}) == Nu.Turn.none{} : Nu.Turn}, h)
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

def ask.no4(v: Cd.Val, -j: List<&2, Word(8n)>, -c: Cd.Val, h: {M.is_tup(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, v}}) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{+x0, +x1, +x2}:
      K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, Cd.Val.tup{x0, x1, x2}}}) == Nu.Turn.none{} : Nu.Turn}, h)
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

def ask.no5(v: Cd.Val, -j: List<&2, Word(8n)>, -c: Cd.Val, -k: Cd.Val, h: {M.is_lab(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, Cd.Val.tup{Bk.Quan.Q1{}, k, v}}}) == Nu.Turn.none{} : Nu.Turn}:
  match v:
    case Cd.Val.lab{+x0}:
      K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, Cd.Val.tup{Bk.Quan.Q1{}, k, Cd.Val.lab{x0}}}}) == Nu.Turn.none{} : Nu.Turn}, h)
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

def do.no1(v: Bk.Term, h: {G2.isT(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(v) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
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
    case Bk.Term.Tup{+x0, +x1, +x2}:
      K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{x0, x1, x2}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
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

def do.no2(v: Bk.Term, -b: Bk.Term, h: {G2.isL(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, v, b}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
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
    case Bk.Term.Lab{+x0}:
      K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x0}, b}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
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

def do.no3(v: Bk.Term, -j: List<&2, Word(8n)>, h: {G2.isT(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, v}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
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
    case Bk.Term.Tup{+x0, +x1, +x2}:
      K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{x0, x1, x2}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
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

def do.no4(v: Bk.Term, -j: List<&2, Word(8n)>, -c: Bk.Term, h: {G2.isT(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, v}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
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
    case Bk.Term.Tup{+x0, +x1, +x2}:
      K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Tup{x0, x1, x2}}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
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

def do.no5(v: Bk.Term, -j: List<&2, Word(8n)>, -c: Bk.Term, -k: Bk.Term, h: {G2.isL(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Tup{Bk.Quan.Q1{}, k, v}}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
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
    case Bk.Term.Lab{+x0}:
      K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{x0}}}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h)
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

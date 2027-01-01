# Naive: what is no request
# =========================
#
# A value that is no Do{req, k} asks for nothing, and Session.unstep.as_do says the
# same of its term. One def for each place where the shape can differ.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Session/impl.bend as Sn
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Vc
import ../turns.bend as Nu
import ./kit.bend as K
import ./nodes2.bend as M
import ./ghost2.bend as G2

def ask.no1(v: Cd.Val, h: {M.is_tup(v) == False{} : Bool}) -> {Nu.Val.ask(v) == Nu.Turn.none{} : Nu.Turn}:
  Vc.val.at.f(3n, Nu.Turn, v, Nu.Val.ask, _ => Nu.Turn.none{},
    u => r => {M.is_tup(u) == False{} : Bool} -> {r == Nu.Turn.none{} : Nu.Turn},
    _ => _ => {==}, {==}, +x0 => +x1 => +x2 => h0 => K.ft({Nu.Val.ask(Cd.Val.tup{x0, x1, x2}) == Nu.Turn.none{} : Nu.Turn}, h0))(h)

def ask.no2(v: Cd.Val, -b: Cd.Val, h: {M.is_lab(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, v, b}) == Nu.Turn.none{} : Nu.Turn}:
  Vc.val.at.f(0n, Nu.Turn, v, u => Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, u, b}), _ => Nu.Turn.none{},
    u => r => {M.is_lab(u) == False{} : Bool} -> {r == Nu.Turn.none{} : Nu.Turn},
    _ => _ => {==}, {==}, +x0 => h0 => K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{x0}, b}) == Nu.Turn.none{} : Nu.Turn}, h0))(h)

def ask.no3(v: Cd.Val, -j: List<&2, Word(8n)>, h: {M.is_tup(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, v}) == Nu.Turn.none{} : Nu.Turn}:
  Vc.val.at.f(3n, Nu.Turn, v, u => Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, u}), _ => Nu.Turn.none{},
    u => r => {M.is_tup(u) == False{} : Bool} -> {r == Nu.Turn.none{} : Nu.Turn},
    _ => _ => {==}, {==}, +x0 => +x1 => +x2 => h0 => K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{x0, x1, x2}}) == Nu.Turn.none{} : Nu.Turn}, h0))(h)

def ask.no4(v: Cd.Val, -j: List<&2, Word(8n)>, -c: Cd.Val, h: {M.is_tup(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, v}}) == Nu.Turn.none{} : Nu.Turn}:
  Vc.val.at.f(3n, Nu.Turn, v, u => Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, u}}), _ => Nu.Turn.none{},
    u => r => {M.is_tup(u) == False{} : Bool} -> {r == Nu.Turn.none{} : Nu.Turn},
    _ => _ => {==}, {==}, +x0 => +x1 => +x2 => h0 => K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, Cd.Val.tup{x0, x1, x2}}}) == Nu.Turn.none{} : Nu.Turn}, h0))(h)

def ask.no5(v: Cd.Val, -j: List<&2, Word(8n)>, -c: Cd.Val, -k: Cd.Val, h: {M.is_lab(v) == False{} : Bool}) -> {Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, Cd.Val.tup{Bk.Quan.Q1{}, k, v}}}) == Nu.Turn.none{} : Nu.Turn}:
  Vc.val.at.f(0n, Nu.Turn, v, u => Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, Cd.Val.tup{Bk.Quan.Q1{}, k, u}}}), _ => Nu.Turn.none{},
    u => r => {M.is_lab(u) == False{} : Bool} -> {r == Nu.Turn.none{} : Nu.Turn},
    _ => _ => {==}, {==}, +x0 => h0 => K.ft({Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c, Cd.Val.tup{Bk.Quan.Q1{}, k, Cd.Val.lab{x0}}}}) == Nu.Turn.none{} : Nu.Turn}, h0))(h)

def do.no1(v: Bk.Term, h: {G2.isT(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(v) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  Vt.term.at.f(10n, Maybe<&2, Sn.Session.DoPayload>, v, Sn.Session.unstep.as_do, _ => None{},
    u => r => {G2.isT(u) == False{} : Bool} -> {r == None{} : Maybe<&2, Sn.Session.DoPayload>},
    _ => _ => {==}, {==}, +x0 => +x1 => +x2 => h0 => K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{x0, x1, x2}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h0))(h)

def do.no2(v: Bk.Term, -b: Bk.Term, h: {G2.isL(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, v, b}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  Vt.term.at.f(13n, Maybe<&2, Sn.Session.DoPayload>, v, u => Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, u, b}), _ => None{},
    u => r => {G2.isL(u) == False{} : Bool} -> {r == None{} : Maybe<&2, Sn.Session.DoPayload>},
    _ => _ => {==}, {==}, +x0 => h0 => K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x0}, b}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h0))(h)

def do.no3(v: Bk.Term, -j: List<&2, Word(8n)>, h: {G2.isT(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, v}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  Vt.term.at.f(10n, Maybe<&2, Sn.Session.DoPayload>, v, u => Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, u}), _ => None{},
    u => r => {G2.isT(u) == False{} : Bool} -> {r == None{} : Maybe<&2, Sn.Session.DoPayload>},
    _ => _ => {==}, {==}, +x0 => +x1 => +x2 => h0 => K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{x0, x1, x2}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h0))(h)

def do.no4(v: Bk.Term, -j: List<&2, Word(8n)>, -c: Bk.Term, h: {G2.isT(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, v}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  Vt.term.at.f(10n, Maybe<&2, Sn.Session.DoPayload>, v, u => Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, u}}), _ => None{},
    u => r => {G2.isT(u) == False{} : Bool} -> {r == None{} : Maybe<&2, Sn.Session.DoPayload>},
    _ => _ => {==}, {==}, +x0 => +x1 => +x2 => h0 => K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Tup{x0, x1, x2}}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h0))(h)

def do.no5(v: Bk.Term, -j: List<&2, Word(8n)>, -c: Bk.Term, -k: Bk.Term, h: {G2.isL(v) == False{} : Bool}) -> {Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Tup{Bk.Quan.Q1{}, k, v}}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}:
  Vt.term.at.f(13n, Maybe<&2, Sn.Session.DoPayload>, v, u => Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Tup{Bk.Quan.Q1{}, k, u}}}), _ => None{},
    u => r => {G2.isL(u) == False{} : Bool} -> {r == None{} : Maybe<&2, Sn.Session.DoPayload>},
    _ => _ => {==}, {==}, +x0 => h0 => K.ft({Sn.Session.unstep.as_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{x0}}}}) == None{} : Maybe<&2, Sn.Session.DoPayload>}, h0))(h)

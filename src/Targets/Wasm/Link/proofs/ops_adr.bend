# Link: operations on addresses and numbers
# =========================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ./ops_case.bend as Oc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_op2.bend as Tw
import ./good.bend as Go
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/nums.bend as Nu

# Addresses and numbers
# ---------------------

def plus(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.plus{}, x, y):
  Oc.left(15n, Nt.Op.plus{}, x, y, {==}, +a =>
    Oc.right(Nu.n16(), Nt.Op.plus{}, Nt.Wd.adr{a}, y, {==}, +c =>
      +v = {Nt.Wd.adr{Nat.add(c, a)} : Nt.Wd}
      Oc.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{c}, True{}, v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => +fv =>
          ((fv, Unit{}), Op.plus(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.add(c, a), Fit.cond(Nt.Nat.fits(Nat.add(c, a)), v, v, fv)), st, h, l, r)))))

def add(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.add{}, x, y):
  Oc.left(Nu.n16(), Nt.Op.add{}, x, y, {==}, +a =>
    Oc.right(Nu.n16(), Nt.Op.add{}, Nt.Wd.num{a}, y, {==}, +c =>
      +v = {Nt.Wd.num{Nat.add(c, a)} : Nt.Wd}
      Oc.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{c}, True{}, v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => +fv =>
          ((fv, Unit{}), Op.add(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.add(c, a), Fit.cond(Nt.Nat.fits(Nat.add(c, a)), v, v, fv)), st, h, l, r)))))

def minus(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.minus{}, x, y):
  Oc.left(15n, Nt.Op.minus{}, x, y, {==}, +a =>
    Oc.right(Nu.n16(), Nt.Op.minus{}, Nt.Wd.adr{a}, y, {==}, +c =>
      +v = {Nt.Wd.adr{Nat.sub(a, c)} : Nt.Wd}
      Oc.run(Nt.Op.minus{}, Nt.Wd.adr{a}, Nt.Wd.num{c}, Nat.is_le(c, a), v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => ok => +fv =>
          ((fv, Unit{}), Op.minus(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), ok, Lm.fits(Nat.sub(a, c), Fit.cond(Nt.Nat.fits(Nat.sub(a, c)), v, v, fv)), st, h, l, r)))))

def span(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.span{}, x, y):
  Oc.left(15n, Nt.Op.span{}, x, y, {==}, +a =>
    Oc.right(15n, Nt.Op.span{}, Nt.Wd.adr{a}, y, {==}, +c =>
      +v = {Nt.Wd.num{Nat.sub(a, c)} : Nt.Wd}
      Oc.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{c}, Nat.is_le(c, a), v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => ok => +fv =>
          ((fv, Unit{}), Op.span(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.adr.fits(c, Pc.Pl.n(p), oy), ok, Lm.fits(Nat.sub(a, c), Fit.cond(Nt.Nat.fits(Nat.sub(a, c)), v, v, fv)), st, h, l, r)))))

def sub(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.sub{}, x, y):
  Oc.left(Nu.n16(), Nt.Op.sub{}, x, y, {==}, +a =>
    Oc.right(Nu.n16(), Nt.Op.sub{}, Nt.Wd.num{a}, y, {==}, +c =>
      +v = {Nt.Wd.num{Nat.sub(a, c)} : Nt.Wd}
      Oc.run(Nt.Op.sub{}, Nt.Wd.num{a}, Nt.Wd.num{c}, Nat.is_le(c, a), v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => ok => +fv =>
          ((fv, Unit{}), Op.sub(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), ok, Lm.fits(Nat.sub(a, c), Fit.cond(Nt.Nat.fits(Nat.sub(a, c)), v, v, fv)), st, h, l, r)))))

def place.adr(p: Nt.Place) -> {Nt.Place.adr(p) == Nt.Wd.adr{Op.Place.word(p)} : Nt.Wd}:
  match p:
    case Nt.Place{_, _}: {==}

def at(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.at{}, x, y):
  Oc.left(15n, Nt.Op.at{}, x, y, {==}, +a =>
    Oc.right(Nu.n16(), Nt.Op.at{}, Nt.Wd.adr{a}, y, {==}, +c =>
      +v = {Nt.Wd.adr{Op.Place.word(Nt.Place.of(c, a))} : Nt.Wd}
      Oc.run(Nt.Op.at{}, Nt.Wd.adr{a}, Nt.Wd.num{c}, True{}, v, {==}, _ => _ => Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, q => Some{q}, Nt.Place.adr(Nt.Place.of(c, a)), v, place.adr(Nt.Place.of(c, a))),
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => +fv =>
          ((fv, Unit{}), Op.at(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Op.Place.word(Nt.Place.of(c, a)), Fit.cond(Nt.Nat.fits(Op.Place.word(Nt.Place.of(c, a))), v, v, fv)), st, h, l, r)))))

def slot(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.slot{}, x, y):
  Oc.left(15n, Nt.Op.slot{}, x, y, {==}, +a =>
    Oc.right(Nu.n16(), Nt.Op.slot{}, Nt.Wd.adr{a}, y, {==}, +c =>
      +v = {Nt.Wd.slot{a, c} : Nt.Wd}
      Oc.run(Nt.Op.slot{}, Nt.Wd.adr{a}, Nt.Wd.num{c}, True{}, v, {==}, _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => +fv =>
          ((fv, Unit{}), Tw.slot(p, ps, a, c, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Nat.fits(c), Fit.cond(Nt.Nat.fits8(a) && Nt.Nat.fits(c), v, v, fv))), st, h, l, r)))))

def half(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.half{}, x, y):
  Oc.left(Nu.n16(), Nt.Op.half{}, x, y, {==}, +a =>
    +v = {Nt.Wd.num{Nt.Nat.half(a)} : Nt.Wd}
    Oc.run(Nt.Op.half{}, Nt.Wd.num{a}, y, True{}, v, {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => +fv =>
        ((fv, Unit{}), Op.half(p, ps, a, Cm.num.fits(a, Pc.Pl.n(p), ox), Lm.fits(Nt.Nat.half(a), Fit.cond(Nt.Nat.fits(Nt.Nat.half(a)), v, v, fv)), st, h, l, r))))

def words(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.words{}, x, y):
  Oc.left(Nu.n16(), Nt.Op.words{}, x, y, {==}, +a =>
    +v = {Nt.Wd.num{Nt.Byte.words(a)} : Nt.Wd}
    Oc.run(Nt.Op.words{}, Nt.Wd.num{a}, y, True{}, v, {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => +fv =>
        ((fv, Unit{}), Op.words(p, ps, a, Cm.num.fits(a, Pc.Pl.n(p), ox), Lm.fits(Nt.Byte.words(a), Fit.cond(Nt.Nat.fits(Nt.Byte.words(a)), v, v, fv)), st, h, l, r))))

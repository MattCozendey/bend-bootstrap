# Link: each test
# ===============
#
# mid and fin: the two parts of the code of any test, when Native gives a result.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ./sim_test.bend as St
import ./sim_test2.bend as Su
import ./sim_ctor.bend as Sc
import ./uses.bend as Us

# Constructors
# ------------

def ctor.of(s: Nt.Special, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), says: Sp.Says(s, k), g: Us.Knows(Em.Is.ctor(s, k, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      (uk, _) = g
      Sc.ctor.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)
    case Nt.Special.succ{}:
      (uk, _) = g
      Sc.ctor.succ(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)
    case Nt.Special.wnil{}:
      (uk, _) = g
      Sc.ctor.wnil(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)
    case Nt.Special.wcon{}:
      (uk, _) = g
      Sc.ctor.wcon(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)
    case Nt.Special.u32{}:
      (uk, _) = g
      Sc.ctor.u32(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)
    case Nt.Special.none{}:
      (uk, _) = g
      Sc.ctor.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)

# How many fields
# ---------------

def count.none.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count.if(few, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      Sc.count.none.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e)
    case False{}:
      Sc.count.none.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e)

def count.none(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      Sc.count.none.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e)
    case 1n++q:
      count.none.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, e)

def count.zero.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      Sc.count.zero.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)
    case False{}:
      Sc.count.zero.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def count.zero.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(False{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      Sc.count.zero.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)
    case 1n++q:
      count.zero.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, d, e)

def count.zero(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(0n, i, d)
      %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      Sc.count.zero.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 0n, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      count.zero.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)

def count.succ.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      Sc.count.succ.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)
    case False{}:
      Sc.count.succ.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def count.succ.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(False{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      Sc.count.succ.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)
    case 1n++q:
      count.succ.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, d, e)

def count.succ(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(1n, i, d)
      %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      Sc.count.succ.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 1n, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      count.succ.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)

def count.wnil.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      Sc.count.wnil.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)
    case False{}:
      Sc.count.wnil.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def count.wnil.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(False{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      Sc.count.wnil.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)
    case 1n++q:
      count.wnil.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, d, e)

def count.wnil(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(0n, i, d)
      %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      Sc.count.wnil.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 0n, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      count.wnil.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)

def count.wcon.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      Sc.count.wcon.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)
    case False{}:
      Sc.count.wcon.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def count.wcon.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(False{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      Sc.count.wcon.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)
    case 1n++q:
      count.wcon.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, d, e)

def count.wcon(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(2n, i, d)
      %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      Sc.count.wcon.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 2n, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      count.wcon.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)

def count.u32.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      Sc.count.u32.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)
    case False{}:
      Sc.count.u32.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def count.u32.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(False{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      Sc.count.u32.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)
    case 1n++q:
      count.u32.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, d, e)

def count.u32(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(1n, i, d)
      %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      Sc.count.u32.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 1n, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      count.u32.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d, e)

def count.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields(s, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      count.zero(Nat.is_eq(0n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, {==}, e)
    case Nt.Special.succ{}:
      count.succ(Nat.is_eq(1n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, {==}, e)
    case Nt.Special.wnil{}:
      count.wnil(Nat.is_eq(0n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, {==}, e)
    case Nt.Special.wcon{}:
      count.wcon(Nat.is_eq(2n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, {==}, e)
    case Nt.Special.u32{}:
      count.u32(Nat.is_eq(1n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, {==}, e)
    case Nt.Special.none{}:
      count.none(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e)

# Both
# ----

def exact.none.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: Sp.Other(k), g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      (uk, _) = g
      Sc.exact.none.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, e)
    case False{}:
      Sc.exact.none.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e)

def exact.none(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Other(k), g: Us.Knows(Em.Is.cell(i, k, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(i, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      (uk, _) = g
      Sc.exact.none.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)
    case 1n++q:
      exact.none.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, g, e)

def exact.zero.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Nt.Name.zero() : Tb.Key()}, g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      (uk, _) = g
      Sc.exact.zero.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, d, e)
    case False{}:
      Sc.exact.zero.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def exact.zero.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.zero() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.zero{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(0n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.zero{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      (uk, _) = g
      Sc.exact.zero.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d, e)
    case 1n++q:
      exact.zero.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, g, d, e)

def exact.zero.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.zero() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  (uk, _) = g
  Sc.exact.zero.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)

def exact.zero(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.zero() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(same, Nt.Special.zero{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(0n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(same, Nt.Special.zero{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(0n, i, d)
      %c : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      exact.zero.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 0n, i, c) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.zero{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, 0, Nil{}), Pc.Pl.n(p))), (%Equal.sym(Nat, 0n, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      exact.zero.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, d, e)

def exact.succ.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Nt.Name.succ() : Tb.Key()}, g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      (uk, _) = g
      Sc.exact.succ.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, d, e)
    case False{}:
      Sc.exact.succ.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def exact.succ.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.succ() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.succ{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(1n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.succ{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      (uk, _) = g
      Sc.exact.succ.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d, e)
    case 1n++q:
      exact.succ.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, g, d, e)

def exact.succ.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.succ() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  (uk, _) = g
  Sc.exact.succ.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)

def exact.succ(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.succ() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(same, Nt.Special.succ{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(1n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(same, Nt.Special.succ{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(1n, i, d)
      %c : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      exact.succ.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 1n, i, c) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.succ{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, 0, Nil{}), Pc.Pl.n(p))), (%Equal.sym(Nat, 1n, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      exact.succ.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, d, e)

def exact.wnil.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Pg.Program.name.wnil() : Tb.Key()}, g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      (uk, _) = g
      Sc.exact.wnil.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, d, e)
    case False{}:
      Sc.exact.wnil.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def exact.wnil.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.wnil{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(0n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.wnil{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      (uk, _) = g
      Sc.exact.wnil.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d, e)
    case 1n++q:
      exact.wnil.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, g, d, e)

def exact.wnil.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  (uk, _) = g
  Sc.exact.wnil.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)

def exact.wnil(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(same, Nt.Special.wnil{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(0n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(same, Nt.Special.wnil{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(0n, i, d)
      %c : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      exact.wnil.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 0n, i, c) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, 0, Nil{}), Pc.Pl.n(p))), (%Equal.sym(Nat, 0n, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      exact.wnil.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, d, e)

def exact.wcon.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Pg.Program.name.wcon() : Tb.Key()}, g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(2n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      (uk, _) = g
      Sc.exact.wcon.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, d, e)
    case False{}:
      Sc.exact.wcon.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def exact.wcon.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.wcon{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(2n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.wcon{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      (uk, _) = g
      Sc.exact.wcon.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d, e)
    case 1n++q:
      exact.wcon.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, g, d, e)

def exact.wcon.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  (uk, _) = g
  Sc.exact.wcon.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)

def exact.wcon(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(same, Nt.Special.wcon{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(2n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(same, Nt.Special.wcon{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(2n, i, d)
      %c : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      exact.wcon.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 2n, i, c) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, 0, Nil{}), Pc.Pl.n(p))), (%Equal.sym(Nat, 2n, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      exact.wcon.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, d, e)

def exact.u32.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: {k == Nt.Name.u32() : Tb.Key()}, g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}:
      (uk, _) = g
      Sc.exact.u32.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, d, e)
    case False{}:
      Sc.exact.u32.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, d, e)

def exact.u32.other(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.u32() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.u32{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(1n, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.u32{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n:
      (uk, _) = g
      Sc.exact.u32.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d, e)
    case 1n++q:
      exact.u32.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, g, d, e)

def exact.u32.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.u32() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  (uk, _) = g
  Sc.exact.u32.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)

def exact.u32(same: Bool, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.u32() : Tb.Key()}, g: Us.Knows(Em.Is.exact.if(same, Nt.Special.u32{}, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(1n, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(same, Nt.Special.u32{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(1n, i, d)
      %c : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      exact.u32.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 1n, i, c) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.u32{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, 0, Nil{}), Pc.Pl.n(p))), (%Equal.sym(Nat, 1n, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      exact.u32.other(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, d, e)

def exact.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), g: Us.Knows(Em.Is.exact(s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact(s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      exact.zero(Nat.is_eq(0n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, {==}, e)
    case Nt.Special.succ{}:
      exact.succ(Nat.is_eq(1n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, {==}, e)
    case Nt.Special.wnil{}:
      exact.wnil(Nat.is_eq(0n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, {==}, e)
    case Nt.Special.wcon{}:
      exact.wcon(Nat.is_eq(2n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, {==}, e)
    case Nt.Special.u32{}:
      exact.u32(Nat.is_eq(1n, i), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, {==}, e)
    case Nt.Special.none{}:
      exact.none(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, e)

# All tests
# ---------

# what mid leaves of the word x
def Mid(o: Nt.Test, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Test.bits{}:
      Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}
    case _:
      Fg.El.w{hx, lx}

# the operands of fin: the second word is there when the test looks at it
def Opnds(is_two: Bool, hy: U32, ly: U32, a: Fg.El, st: Pc.Els()) -> Pc.Els():
  match is_two:
    case True{}:
      Con{Fg.El.w{hy, ly}, Con{a, st}}
    case False{}:
      Con{a, st}

def Second(is_two: Bool, +n: Nu.Nums, y: Nt.Wd, +hy: U32, +ly: U32) -> Data:
  match is_two:
    case True{}:
      Re.Is(n, y, hy, ly)
    case False{}:
      Unit

def mid(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Test.mid(o, 0, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Pc.Runs(p, Em.Test.mid(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(o, x, hx, lx), st}):
  match o:
    case Nt.Test.bits{}:
      (ut, g2) = g
      (uf, _) = g2
      Su.bits.mid(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, ut, uf)
    case Nt.Test.eq{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.lt{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_ctor{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.ctor{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.count{_, _}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.exact{_, _}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_pair{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.pair{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.live{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.fun{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.exp{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_lab{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.lab{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.same{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.rfl{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.nil{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.con{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.none{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.small{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.num{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.rel{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.ptr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.data{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.fwd{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.arr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.unique{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def fin(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Second(Em.Test.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +v: {Nt.Test.is_valid(o) == True{} : Bool}, g: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Opnds(Em.Test.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, b, st):
  match o:
    case Nt.Test.is_ctor{}:
      St.is_ctor(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_pair{}:
      St.is_pair(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.live{}:
      St.live(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fun{}:
      St.fun(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.exp{}:
      St.exp(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_lab{}:
      St.is_lab(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.con{}:
      St.con(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.ptr{}:
      St.ptr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.unique{}:
      St.unique(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.data{}:
      St.data(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fwd{}:
      St.fwd(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q0{}}:
      St.pair.q0(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q1{}}:
      St.pair.q1(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q2{}}:
      St.pair.q2(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.nat{}}:
      St.nat(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.u32{}}:
      St.u32(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.word{+j}}:
      St.word(p, ps, x, y, hx, lx, st, h, l, b, j, v, r, m, rx, e)
    case Nt.Test.rfl{}:
      Su.rfl(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.nil{}:
      Su.nil(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.none{}:
      Su.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.small{}:
      Su.small(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.lab{+k}:
      (uk, _) = g
      Su.lab(p, ps, x, y, hx, lx, st, h, l, b, k, uk, r, m, rx, e)
    case Nt.Test.eq{}:
      Su.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.lt{}:
      Su.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.same{}:
      Su.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.eq{}}:
      Su.rel.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.lt{}}:
      Su.rel.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.bit{}}:
      Su.rel.bit(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.bits{}:
      Su.bits.fin(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.ctor{+k}:
      ctor.of(Nt.Special.of(k), p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.ctor{k}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.ctor(x, k, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.count{+k, +i}:
      count.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.count{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.count(x, k, i, y, b, e), k, Sp.says(k), e)
    case Nt.Test.exact{+k, +i}:
      exact.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.exact{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.exact(x, k, i, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.arr{}:
      St.arr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)

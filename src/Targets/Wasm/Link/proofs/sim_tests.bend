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

def ctor.uk(s: Nt.Special, -k: Tb.Key(), -t: U32, -ps: Pc.Is(), -n: Nu.Nums, g: Us.Knows(Em.Is.ctor(s, k, t, ps), n)) -> Nu.Used(n, k):
  match s:
    case Nt.Special.zero{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.succ{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.wnil{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.wcon{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.u32{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.none{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)

def ctor.of(s: Nt.Special, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), says: Sp.Says(s, k), g: Us.Knows(Em.Is.ctor(s, k, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}: Sc.ctor.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, ctor.uk(Nt.Special.zero{}, k, 0, Nil{}, Pc.Pl.n(p), g), says, e)
    case Nt.Special.succ{}: Sc.ctor.succ(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, ctor.uk(Nt.Special.succ{}, k, 0, Nil{}, Pc.Pl.n(p), g), says, e)
    case Nt.Special.wnil{}: Sc.ctor.wnil(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, ctor.uk(Nt.Special.wnil{}, k, 0, Nil{}, Pc.Pl.n(p), g), says, e)
    case Nt.Special.wcon{}: Sc.ctor.wcon(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, ctor.uk(Nt.Special.wcon{}, k, 0, Nil{}, Pc.Pl.n(p), g), says, e)
    case Nt.Special.u32{}: Sc.ctor.u32(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, ctor.uk(Nt.Special.u32{}, k, 0, Nil{}, Pc.Pl.n(p), g), says, e)
    case Nt.Special.none{}: Sc.ctor.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, ctor.uk(Nt.Special.none{}, k, 0, Nil{}, Pc.Pl.n(p), g), says, e)

# How many fields
# ---------------

def count.none.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count.if(few, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}: Sc.count.none.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e)
    case False{}: Sc.count.none.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e)

def count.none(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n: Sc.count.none.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e)
    case 1n++q: count.none.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, e)

def count.sp.q(few: Bool, +c0: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +d: {Nat.is_eq(c0, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_some: @+hq1: {Nat.is_lt(q, 15n) == True{} : Bool} -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_many: @+hq1: {Nat.is_lt(q, 15n) == False{} : Bool} -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}: on_some(hq)
    case False{}: on_many(hq)

def count.sp.other(i: Nat, +c0: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +k: Tb.Key(), +d: {Nat.is_eq(c0, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_zero: @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(False{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_some: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_many: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)) -> Sh.Fin(p, Em.Is.fields.if(False{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n: on_zero(d, e)
    case 1n++q: count.sp.q(Nat.is_lt(q, 15n), c0, p, ps, x, y, hx, lx, st, h, l, b, k, q, {==}, d, e, hq => on_some(q, hq, d, e), hq => on_many(q, hq, d, e))

def count.sp(same: Bool, +c0: Nat, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +k: Tb.Key(), +d: {Nat.is_eq(c0, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_same: @+e0: {Nt.Test.run(Nt.Test.count{k, c0}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(True{}, c0, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_zero: @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(False{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_some: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_many: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)) -> Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(c0, i, d)
      %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      on_same((%Equal.sym(Nat, c0, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, c0}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      count.sp.other(i, c0, p, ps, x, y, hx, lx, st, h, l, b, k, d, e, on_zero, on_some, on_many)

def count.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields(s, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      count.sp(Nat.is_eq(0n, i), 0n, i, p, ps, x, y, hx, lx, st, h, l, b, k, {==}, e, e0 => Sc.count.zero.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e0), d0 => e0 => Sc.count.zero.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d0, e0), q => hq => dq => eq => Sc.count.zero.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq), q => hq => dq => eq => Sc.count.zero.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.succ{}:
      count.sp(Nat.is_eq(1n, i), 1n, i, p, ps, x, y, hx, lx, st, h, l, b, k, {==}, e, e0 => Sc.count.succ.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e0), d0 => e0 => Sc.count.succ.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d0, e0), q => hq => dq => eq => Sc.count.succ.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq), q => hq => dq => eq => Sc.count.succ.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.wnil{}:
      count.sp(Nat.is_eq(0n, i), 0n, i, p, ps, x, y, hx, lx, st, h, l, b, k, {==}, e, e0 => Sc.count.wnil.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e0), d0 => e0 => Sc.count.wnil.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d0, e0), q => hq => dq => eq => Sc.count.wnil.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq), q => hq => dq => eq => Sc.count.wnil.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.wcon{}:
      count.sp(Nat.is_eq(2n, i), 2n, i, p, ps, x, y, hx, lx, st, h, l, b, k, {==}, e, e0 => Sc.count.wcon.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e0), d0 => e0 => Sc.count.wcon.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d0, e0), q => hq => dq => eq => Sc.count.wcon.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq), q => hq => dq => eq => Sc.count.wcon.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.u32{}:
      count.sp(Nat.is_eq(1n, i), 1n, i, p, ps, x, y, hx, lx, st, h, l, b, k, {==}, e, e0 => Sc.count.u32.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e0), d0 => e0 => Sc.count.u32.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d0, e0), q => hq => dq => eq => Sc.count.u32.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq), q => hq => dq => eq => Sc.count.u32.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.none{}:
      count.none(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e)

# Both
# ----

def exact.none.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: Sp.Other(k), g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}: Sc.exact.none.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), Unit, g), q, hq, says, e)
    case False{}: Sc.exact.none.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e)

def exact.none(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Other(k), g: Us.Knows(Em.Is.cell(i, k, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(i, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n: Sc.exact.none.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), Unit, g), says, e)
    case 1n++q: exact.none.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, g, e)

def exact.sp.q(few: Bool, +c0: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(c0, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_some: Nu.Used(Pc.Pl.n(p), k) -> @+hq1: {Nat.is_lt(q, 15n) == True{} : Bool} -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_many: @+hq1: {Nat.is_lt(q, 15n) == False{} : Bool} -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few:
    case True{}: on_some(K.p2.fst(Nu.Used(Pc.Pl.n(p), k), Unit, g), hq)
    case False{}: on_many(hq)

def exact.sp.other(i: Nat, +s0: Nt.Special, +c0: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +k: Tb.Key(), g: Us.Knows(Em.Is.exact.if(False{}, s0, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(c0, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_zero: Nu.Used(Pc.Pl.n(p), k) -> @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(False{}, s0, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_some: @+q: Nat -> Nu.Used(Pc.Pl.n(p), k) -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_many: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)) -> Sh.Fin(p, Em.Is.exact.if(False{}, s0, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i:
    case 0n: on_zero(K.p2.fst(Nu.Used(Pc.Pl.n(p), k), Unit, g), d, e)
    case 1n++q: exact.sp.q(Nat.is_lt(q, 15n), c0, p, ps, x, y, hx, lx, st, h, l, b, k, q, {==}, g, d, e, uk => hq => on_some(q, uk, hq, d, e), hq => on_many(q, hq, d, e))

def exact.sp(same: Bool, +s0: Nt.Special, +c0: Nat, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +k: Tb.Key(), g: Us.Knows(Em.Is.exact.if(same, s0, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(c0, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_same: Nu.Used(Pc.Pl.n(p), k) -> @+e0: {Nt.Test.run(Nt.Test.exact{k, c0}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(True{}, s0, k, c0, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_zero: Nu.Used(Pc.Pl.n(p), k) -> @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(False{}, s0, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_some: @+q: Nat -> Nu.Used(Pc.Pl.n(p), k) -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  on_many: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)) -> Sh.Fin(p, Em.Is.exact.if(same, s0, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same:
    case True{}:
      +c = K.eq.nat(c0, i, d)
      %c : Sh.Fin(p, Em.Is.exact.if(True{}, s0, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      on_same(ctor.uk(s0, k, 0, Em.Put.get(0, Em.Is.packed(Em.Put.get(0, Em.Is.cell(c0, k, Em.Put.either(Em.Put.both(Nil{})))))), Pc.Pl.n(p), (%Equal.sym(Nat, c0, i, c) : Us.Knows(Em.Is.exact.if(True{}, s0, k, _, 0, Nil{}), Pc.Pl.n(p)); g : Us.Knows(Em.Is.exact.if(True{}, s0, k, c0, 0, Nil{}), Pc.Pl.n(p)))), (%Equal.sym(Nat, c0, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, c0}, x, y) == Some{b} : Maybe<&2, Bool>}))
    case False{}:
      exact.sp.other(i, s0, c0, p, ps, x, y, hx, lx, st, h, l, b, k, g, d, e, on_zero, on_some, on_many)

def exact.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), g: Us.Knows(Em.Is.exact(s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact(s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      exact.sp(Nat.is_eq(0n, i), Nt.Special.zero{}, 0n, i, p, ps, x, y, hx, lx, st, h, l, b, k, g, {==}, e, uk => e0 => Sc.exact.zero.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e0), uk => d0 => e0 => Sc.exact.zero.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d0, e0), q => uk => hq => dq => eq => Sc.exact.zero.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, dq, eq), q => hq => dq => eq => Sc.exact.zero.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.succ{}:
      exact.sp(Nat.is_eq(1n, i), Nt.Special.succ{}, 1n, i, p, ps, x, y, hx, lx, st, h, l, b, k, g, {==}, e, uk => e0 => Sc.exact.succ.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e0), uk => d0 => e0 => Sc.exact.succ.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d0, e0), q => uk => hq => dq => eq => Sc.exact.succ.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, dq, eq), q => hq => dq => eq => Sc.exact.succ.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.wnil{}:
      exact.sp(Nat.is_eq(0n, i), Nt.Special.wnil{}, 0n, i, p, ps, x, y, hx, lx, st, h, l, b, k, g, {==}, e, uk => e0 => Sc.exact.wnil.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e0), uk => d0 => e0 => Sc.exact.wnil.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d0, e0), q => uk => hq => dq => eq => Sc.exact.wnil.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, dq, eq), q => hq => dq => eq => Sc.exact.wnil.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.wcon{}:
      exact.sp(Nat.is_eq(2n, i), Nt.Special.wcon{}, 2n, i, p, ps, x, y, hx, lx, st, h, l, b, k, g, {==}, e, uk => e0 => Sc.exact.wcon.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e0), uk => d0 => e0 => Sc.exact.wcon.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d0, e0), q => uk => hq => dq => eq => Sc.exact.wcon.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, dq, eq), q => hq => dq => eq => Sc.exact.wcon.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.u32{}:
      exact.sp(Nat.is_eq(1n, i), Nt.Special.u32{}, 1n, i, p, ps, x, y, hx, lx, st, h, l, b, k, g, {==}, e, uk => e0 => Sc.exact.u32.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e0), uk => d0 => e0 => Sc.exact.u32.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, d0, e0), q => uk => hq => dq => eq => Sc.exact.u32.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, q, hq, says, dq, eq), q => hq => dq => eq => Sc.exact.u32.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, dq, eq))
    case Nt.Special.none{}:
      exact.none(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, g, e)

# All tests
# ---------

# what mid leaves of the word x
def Mid(o: Nt.Test, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Test.bits{}: Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}
    case _: Fg.El.w{hx, lx}

# the operands of fin: the second word is there when the test looks at it
def Opnds(is_two: Bool, hy: U32, ly: U32, a: Fg.El, st: Pc.Els()) -> Pc.Els():
  match is_two:
    case True{}: Con{Fg.El.w{hy, ly}, Con{a, st}}
    case False{}: Con{a, st}

def Second(is_two: Bool, +n: Nu.Nums, y: Nt.Wd, +hy: U32, +ly: U32) -> Data:
  match is_two:
    case True{}: Re.Is(n, y, hy, ly)
    case False{}: Unit

def mid(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Test.mid(o, 0, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Pc.Runs(p, Em.Test.mid(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(o, x, hx, lx), st}):
  match o:
    case Nt.Test.bits{}:
      (ut, g2) = g
      (uf, _) = g2
      Su.bits.mid(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, ut, uf)
    case Nt.Test.eq{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.lt{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_ctor{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.ctor{_}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.count{_, _}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.exact{_, _}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_pair{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.pair{_}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.live{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.fun{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.exp{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_lab{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.lab{_}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.same{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.rfl{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.nil{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.con{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.none{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.small{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.num{_}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.rel{_}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.ptr{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.data{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.fwd{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.arr{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.unique{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def fin(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Second(Em.Test.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +v: {Nt.Test.is_valid(o) == True{} : Bool}, g: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Opnds(Em.Test.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, b, st):
  match o:
    case Nt.Test.is_ctor{}: St.is_ctor(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_pair{}: St.is_pair(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.live{}: St.live(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fun{}: St.fun(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.exp{}: St.exp(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_lab{}: St.is_lab(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.con{}: St.con(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.ptr{}: St.ptr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.unique{}: St.unique(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.data{}: St.data(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fwd{}: St.fwd(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q0{}}: St.pair.q0(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q1{}}: St.pair.q1(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q2{}}: St.pair.q2(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.nat{}}: St.nat(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.u32{}}: St.u32(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.word{+j}}: St.word(p, ps, x, y, hx, lx, st, h, l, b, j, v, r, m, rx, e)
    case Nt.Test.rfl{}: Su.rfl(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.nil{}: Su.nil(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.none{}: Su.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.small{}: Su.small(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.lab{+k}: Su.lab(p, ps, x, y, hx, lx, st, h, l, b, k, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), Unit, g), r, m, rx, e)
    case Nt.Test.eq{}: Su.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.lt{}: Su.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.same{}: Su.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.eq{}}: Su.rel.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.lt{}}: Su.rel.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.bit{}}: Su.rel.bit(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.bits{}: Su.bits.fin(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.ctor{+k}: ctor.of(Nt.Special.of(k), p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.ctor{k}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.ctor(x, k, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.count{+k, +i}: count.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.count{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.count(x, k, i, y, b, e), k, Sp.says(k), e)
    case Nt.Test.exact{+k, +i}: exact.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.exact{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.exact(x, k, i, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.arr{}: St.arr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)

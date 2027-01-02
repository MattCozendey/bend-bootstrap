# Link: each test
# ===============
#
# mid and fin: the two parts of the code of any test, when Native gives a result.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/proofs/split.bend as By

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

def count.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields(s, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      By.bool.of(Nat.is_eq(0n, i), same => Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d => (+c = K.eq.nat(0n, i, d); %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); Sc.count.zero.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 0n, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}))), +d => By.nat(i, i22 => @+d2: {Nat.is_eq(0n, i22) == False{} : Bool} -> @+e22: {Nt.Test.run(Nt.Test.count{k, i22}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(False{}, i22, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d2 => +e22 => Sc.count.zero.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d2, e22), +q2 => +d2 => +e22 => By.bool.of(Nat.is_lt(q2, 15n), few2 => Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few2, 1n+q2, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +hq2 => Sc.count.zero.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q2, hq2, says, d2, e22), +hq2 => Sc.count.zero.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q2, hq2, says, d2, e22)))(d)(e))
    case Nt.Special.succ{}:
      By.bool.of(Nat.is_eq(1n, i), same2 => Sh.Fin(p, Em.Is.fields.if(same2, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d3 => (+c2 = K.eq.nat(1n, i, d3); %c2 : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); Sc.count.succ.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 1n, i, c2) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}))), +d3 => By.nat(i, i23 => @+d22: {Nat.is_eq(1n, i23) == False{} : Bool} -> @+e23: {Nt.Test.run(Nt.Test.count{k, i23}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(False{}, i23, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d22 => +e23 => Sc.count.succ.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d22, e23), +q3 => +d22 => +e23 => By.bool.of(Nat.is_lt(q3, 15n), few3 => Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few3, 1n+q3, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +hq3 => Sc.count.succ.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q3, hq3, says, d22, e23), +hq3 => Sc.count.succ.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q3, hq3, says, d22, e23)))(d3)(e))
    case Nt.Special.wnil{}:
      By.bool.of(Nat.is_eq(0n, i), same3 => Sh.Fin(p, Em.Is.fields.if(same3, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d4 => (+c3 = K.eq.nat(0n, i, d4); %c3 : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); Sc.count.wnil.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 0n, i, c3) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}))), +d4 => By.nat(i, i24 => @+d23: {Nat.is_eq(0n, i24) == False{} : Bool} -> @+e24: {Nt.Test.run(Nt.Test.count{k, i24}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(False{}, i24, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d23 => +e24 => Sc.count.wnil.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d23, e24), +q4 => +d23 => +e24 => By.bool.of(Nat.is_lt(q4, 15n), few4 => Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few4, 1n+q4, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +hq4 => Sc.count.wnil.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q4, hq4, says, d23, e24), +hq4 => Sc.count.wnil.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q4, hq4, says, d23, e24)))(d4)(e))
    case Nt.Special.wcon{}:
      By.bool.of(Nat.is_eq(2n, i), same4 => Sh.Fin(p, Em.Is.fields.if(same4, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d5 => (+c4 = K.eq.nat(2n, i, d5); %c4 : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); Sc.count.wcon.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 2n, i, c4) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}))), +d5 => By.nat(i, i25 => @+d24: {Nat.is_eq(2n, i25) == False{} : Bool} -> @+e25: {Nt.Test.run(Nt.Test.count{k, i25}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(False{}, i25, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d24 => +e25 => Sc.count.wcon.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d24, e25), +q5 => +d24 => +e25 => By.bool.of(Nat.is_lt(q5, 15n), few5 => Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few5, 1n+q5, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +hq5 => Sc.count.wcon.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q5, hq5, says, d24, e25), +hq5 => Sc.count.wcon.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q5, hq5, says, d24, e25)))(d5)(e))
    case Nt.Special.u32{}:
      By.bool.of(Nat.is_eq(1n, i), same5 => Sh.Fin(p, Em.Is.fields.if(same5, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d6 => (+c5 = K.eq.nat(1n, i, d6); %c5 : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); Sc.count.u32.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, (%Equal.sym(Nat, 1n, i, c5) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}))), +d6 => By.nat(i, i26 => @+d25: {Nat.is_eq(1n, i26) == False{} : Bool} -> @+e26: {Nt.Test.run(Nt.Test.count{k, i26}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(False{}, i26, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d25 => +e26 => Sc.count.u32.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, d25, e26), +q6 => +d25 => +e26 => By.bool.of(Nat.is_lt(q6, 15n), few6 => Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few6, 1n+q6, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +hq6 => Sc.count.u32.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q6, hq6, says, d25, e26), +hq6 => Sc.count.u32.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q6, hq6, says, d25, e26)))(d6)(e))
    case Nt.Special.none{}:
      By.nat(i, i2 => @+e2: {Nt.Test.run(Nt.Test.count{k, i2}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.count(i2, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +e2 => Sc.count.none.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, says, e2), +q => +e2 => By.bool.of(Nat.is_lt(q, 15n), few => Sh.Fin(p, Em.Is.count.if(few, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +hq => Sc.count.none.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e2), +hq => Sc.count.none.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq, says, e2)))(e)

def exact.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), g: Us.Knows(Em.Is.exact(s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact(s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      By.bool.of(Nat.is_eq(0n, i), same => @g2: Us.Knows(Em.Is.exact.if(same, Nt.Special.zero{}, k, i, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(same, Nt.Special.zero{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d => g2 => (+c = K.eq.nat(0n, i, d); %c : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); {\{Tuple: uk4 => _ => Sc.exact.zero.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk4, says, (%Equal.sym(Nat, 0n, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>})); \{}} : @g8: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}((%Equal.sym(Nat, 0n, i, c) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.zero{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g2 : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, 0, Nil{}), Pc.Pl.n(p))))), +d => g2 => {\{Zero: \{Tuple: uk3 => _ => +d6 => +e2 => Sc.exact.zero.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk3, says, d6, e2); \{}}; \{Succ: +q2 => g7 => +d6 => +e2 => {\{True: +hq22 => \{Tuple: uk22 => _ => Sc.exact.zero.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk22, q2, hq22, says, d6, e2); \{}}; \{False: +hq22 => g23 => Sc.exact.zero.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q2, hq22, says, d6, e2); \{}}} : @few22: Bool -> @+hq22: {Nat.is_lt(q2, 15n) == few22 : Bool} -> @g23: Us.Knows(Em.Is.cell.if(few22, 1n+q2, k, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.cell.if(few22, 1n+q2, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(Nat.is_lt(q2, 15n), {==}, g7); \{}}} : @i2: Nat -> @g7: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.zero{}, k, i2, 0, Nil{}), Pc.Pl.n(p)) -> @+d6: {Nat.is_eq(0n, i2) == False{} : Bool} -> @+e2: {Nt.Test.run(Nt.Test.exact{k, i2}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.zero{}, k, i2, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(i, g2, d, e))(g)
    case Nt.Special.succ{}:
      By.bool.of(Nat.is_eq(1n, i), same2 => @g3: Us.Knows(Em.Is.exact.if(same2, Nt.Special.succ{}, k, i, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(same2, Nt.Special.succ{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d2 => g3 => (+c2 = K.eq.nat(1n, i, d2); %c2 : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); {\{Tuple: uk6 => _ => Sc.exact.succ.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk6, says, (%Equal.sym(Nat, 1n, i, c2) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>})); \{}} : @g10: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}((%Equal.sym(Nat, 1n, i, c2) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.succ{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g3 : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, 0, Nil{}), Pc.Pl.n(p))))), +d2 => g3 => {\{Zero: \{Tuple: uk5 => _ => +d7 => +e3 => Sc.exact.succ.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk5, says, d7, e3); \{}}; \{Succ: +q3 => g9 => +d7 => +e3 => {\{True: +hq23 => \{Tuple: uk23 => _ => Sc.exact.succ.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk23, q3, hq23, says, d7, e3); \{}}; \{False: +hq23 => g24 => Sc.exact.succ.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q3, hq23, says, d7, e3); \{}}} : @few23: Bool -> @+hq23: {Nat.is_lt(q3, 15n) == few23 : Bool} -> @g24: Us.Knows(Em.Is.cell.if(few23, 1n+q3, k, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.cell.if(few23, 1n+q3, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(Nat.is_lt(q3, 15n), {==}, g9); \{}}} : @i3: Nat -> @g9: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.succ{}, k, i3, 0, Nil{}), Pc.Pl.n(p)) -> @+d7: {Nat.is_eq(1n, i3) == False{} : Bool} -> @+e3: {Nt.Test.run(Nt.Test.exact{k, i3}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.succ{}, k, i3, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(i, g3, d2, e))(g)
    case Nt.Special.wnil{}:
      By.bool.of(Nat.is_eq(0n, i), same3 => @g4: Us.Knows(Em.Is.exact.if(same3, Nt.Special.wnil{}, k, i, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(same3, Nt.Special.wnil{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d3 => g4 => (+c3 = K.eq.nat(0n, i, d3); %c3 : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); {\{Tuple: uk8 => _ => Sc.exact.wnil.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk8, says, (%Equal.sym(Nat, 0n, i, c3) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>})); \{}} : @g12: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}((%Equal.sym(Nat, 0n, i, c3) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g4 : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, 0, Nil{}), Pc.Pl.n(p))))), +d3 => g4 => {\{Zero: \{Tuple: uk7 => _ => +d8 => +e4 => Sc.exact.wnil.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk7, says, d8, e4); \{}}; \{Succ: +q4 => g11 => +d8 => +e4 => {\{True: +hq24 => \{Tuple: uk24 => _ => Sc.exact.wnil.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk24, q4, hq24, says, d8, e4); \{}}; \{False: +hq24 => g25 => Sc.exact.wnil.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q4, hq24, says, d8, e4); \{}}} : @few24: Bool -> @+hq24: {Nat.is_lt(q4, 15n) == few24 : Bool} -> @g25: Us.Knows(Em.Is.cell.if(few24, 1n+q4, k, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.cell.if(few24, 1n+q4, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(Nat.is_lt(q4, 15n), {==}, g11); \{}}} : @i4: Nat -> @g11: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.wnil{}, k, i4, 0, Nil{}), Pc.Pl.n(p)) -> @+d8: {Nat.is_eq(0n, i4) == False{} : Bool} -> @+e4: {Nt.Test.run(Nt.Test.exact{k, i4}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.wnil{}, k, i4, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(i, g4, d3, e))(g)
    case Nt.Special.wcon{}:
      By.bool.of(Nat.is_eq(2n, i), same4 => @g5: Us.Knows(Em.Is.exact.if(same4, Nt.Special.wcon{}, k, i, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(same4, Nt.Special.wcon{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d4 => g5 => (+c4 = K.eq.nat(2n, i, d4); %c4 : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); {\{Tuple: uk10 => _ => Sc.exact.wcon.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk10, says, (%Equal.sym(Nat, 2n, i, c4) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 2n}, x, y) == Some{b} : Maybe<&2, Bool>})); \{}} : @g14: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}((%Equal.sym(Nat, 2n, i, c4) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g5 : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, 0, Nil{}), Pc.Pl.n(p))))), +d4 => g5 => {\{Zero: \{Tuple: uk9 => _ => +d9 => +e5 => Sc.exact.wcon.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk9, says, d9, e5); \{}}; \{Succ: +q5 => g13 => +d9 => +e5 => {\{True: +hq25 => \{Tuple: uk25 => _ => Sc.exact.wcon.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk25, q5, hq25, says, d9, e5); \{}}; \{False: +hq25 => g26 => Sc.exact.wcon.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q5, hq25, says, d9, e5); \{}}} : @few25: Bool -> @+hq25: {Nat.is_lt(q5, 15n) == few25 : Bool} -> @g26: Us.Knows(Em.Is.cell.if(few25, 1n+q5, k, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.cell.if(few25, 1n+q5, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(Nat.is_lt(q5, 15n), {==}, g13); \{}}} : @i5: Nat -> @g13: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.wcon{}, k, i5, 0, Nil{}), Pc.Pl.n(p)) -> @+d9: {Nat.is_eq(2n, i5) == False{} : Bool} -> @+e5: {Nt.Test.run(Nt.Test.exact{k, i5}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.wcon{}, k, i5, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(i, g5, d4, e))(g)
    case Nt.Special.u32{}:
      By.bool.of(Nat.is_eq(1n, i), same5 => @g6: Us.Knows(Em.Is.exact.if(same5, Nt.Special.u32{}, k, i, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(same5, Nt.Special.u32{}, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st), +d5 => g6 => (+c5 = K.eq.nat(1n, i, d5); %c5 : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); {\{Tuple: uk12 => _ => Sc.exact.u32.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk12, says, (%Equal.sym(Nat, 1n, i, c5) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>})); \{}} : @g16: Us.Knows(Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}((%Equal.sym(Nat, 1n, i, c5) : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.u32{}, k, _, 0, Nil{}), Pc.Pl.n(p)); g6 : Us.Knows(Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, 0, Nil{}), Pc.Pl.n(p))))), +d5 => g6 => {\{Zero: \{Tuple: uk11 => _ => +d10 => +e6 => Sc.exact.u32.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk11, says, d10, e6); \{}}; \{Succ: +q6 => g15 => +d10 => +e6 => {\{True: +hq26 => \{Tuple: uk26 => _ => Sc.exact.u32.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk26, q6, hq26, says, d10, e6); \{}}; \{False: +hq26 => g27 => Sc.exact.u32.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q6, hq26, says, d10, e6); \{}}} : @few26: Bool -> @+hq26: {Nat.is_lt(q6, 15n) == few26 : Bool} -> @g27: Us.Knows(Em.Is.cell.if(few26, 1n+q6, k, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.cell.if(few26, 1n+q6, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(Nat.is_lt(q6, 15n), {==}, g15); \{}}} : @i6: Nat -> @g15: Us.Knows(Em.Is.exact.if(False{}, Nt.Special.u32{}, k, i6, 0, Nil{}), Pc.Pl.n(p)) -> @+d10: {Nat.is_eq(1n, i6) == False{} : Bool} -> @+e6: {Nt.Test.run(Nt.Test.exact{k, i6}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(False{}, Nt.Special.u32{}, k, i6, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(i, g6, d5, e))(g)
    case Nt.Special.none{}:
      match i:
        case 0n:
          (uk, _) = g
          Sc.exact.none.zero(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)
        case 1n++q:
          {\{True: +hq2 => \{Tuple: uk2 => _ => Sc.exact.none.some(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk2, q, hq2, says, e); \{}}; \{False: +hq2 => g22 => Sc.exact.none.many(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, hq2, says, e); \{}}} : @few2: Bool -> @+hq2: {Nat.is_lt(q, 15n) == few2 : Bool} -> @g22: Us.Knows(Em.Is.cell.if(few2, 1n+q, k, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.cell.if(few2, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)}(Nat.is_lt(q, 15n), {==}, g)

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
      ctor.of(Nt.Special.of(k), p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.ctor(x, k, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.count{+k, +i}:
      count.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.count(x, k, i, y, b, e), k, Sp.says(k), e)
    case Nt.Test.exact{+k, +i}:
      exact.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.exact(x, k, i, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.arr{}:
      St.arr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)

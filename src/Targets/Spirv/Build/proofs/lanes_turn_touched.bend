# What a turn of the first lane writes
# ====================================
#
# LEMMA turn: the head of a turn writes nothing, and behind it each word of control that the turn writes is of the first lane (Puts of ./lanes_turn_puts.bend). Known is how the lane stands, that its frames are before the links, and of
# the same turn in ../../Machine/impl.bend, which goes over a mark, that it ends and touches only what it may; at a mark of a slide or a scan nothing is asked of that one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/first_zones.bend as Fz
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_control.bend as Kc
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touches_seq.bend as Sq
import ../../Machine/proofs/turn_gives.bend as Gi
import ../../Machine/proofs/turn_must.bend as Mr
import ../../Machine/proofs/turn_ops.bend as To
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/turn_state.bend as St
import ../../Machine/proofs/turn_zones.bend as Tz
import ../../Machine/proofs/width.bend as Wd
import ./lanes_turn_puts.bend as P
import ./lanes_turn_reads.bend as Tr2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

def fars(+two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +k: Nat, +w: U32, +x: U32, h: P.Numbers(two, k, fp, alt)) -> Kn.Fars.hold(Fk.Fars(), St.Syms(two, fp, alt, pd, pe, w, x)):
  match h:
    case Tuple{+f, _}:
      Fz.fars(two, f)

# The special operations
# ----------------------

def plain.zones(+o: Ma.Op, +w: P.More, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, o), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(o)} : Mu()}, +q: {To.Found(Ma.Ops.all(), 0, Ma.Op.number(o)) == Some{o} : To.Mo()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()},
  +ok: Tz.Fair(o, G.Group.op(o), b, m, Kn.Fact.none{}, Tz.Plain.side(), Tz.Zones(b, P.More.zones(w))), +h: P.More.may(w, two, fp, alt, pd, pe)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  +ss = {St.Syms(two, fp, alt, pd, pe, 0, 0) : Vs()}
  P.zones(Sq.Of(Tz.Rest(), 0, 0, xs, u), w, two, b, k, fp, alt, pd, pe, 0, 0, nu, h, St.special(Ma.Op.number(o), o, b, Tz.Code.of(m, o), Kn.Fact.none{}, Tz.Plain.side(), Tz.Zones(b, P.More.zones(w)), xs, u, s, ss, ok, e, q, run,
    (St.vars(b, two, fp, alt, pd, pe, Tz.Code.of(m, o), 0, 0, Kn.Fact.none{}, xs, r, st, Ip.free(xs, ss, Ma.XL(), r, {==})), Unit{}), fars(two, fp, alt, pd, pe, k, 0, 0, nu), St.plain.side(two, fp, alt, pd, pe, 0, 0, u, g)))

def of.jump_one(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.jump_one{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.jump_one{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.jump_one{}, P.More.there{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.jump_one(b, m), Gi.jump_one(b, m, two, fp, alt, pd, pe, xs, u, t, r, st, g, fars(two, fp, alt, pd, pe, k, 0, 0, nu), e, h))

def of.jump_two(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.jump_two{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.jump_two{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.jump_two{}, P.More.both{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.jump_two(b, m), Gi.jump_two(b, m, two, fp, alt, pd, pe, xs, u, t, r, st, g, fars(two, fp, alt, pd, pe, k, 0, 0, nu), e, h))

def of.new(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.new{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.new{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.new{}, P.More.here{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.new(b, m), Gi.new(b, m, two, fp, alt, pd, pe, xs, u, t, r, st, g, fars(two, fp, alt, pd, pe, k, 0, 0, nu), e, h))

def of.go(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.go{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.go{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.go{}, P.More.none{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.go(b, m), Unit{})

def of.store(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.store{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.store{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.store{}, P.More.none{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.store(b, m), Unit{})

def of.put(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.put{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.put{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.put{}, P.More.none{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.put(b, m), Unit{})

def of.flat_get(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.flat_get{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.flat_get{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.flat_get{}, P.More.here{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.flat_get(b, m), Gi.flat_get(b, m, two, fp, alt, pd, pe, xs, u, t, r, st, g, fars(two, fp, alt, pd, pe, k, 0, 0, nu), e, h))

def of.flat_set(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.flat_set{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.flat_set{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.flat_set{}, P.More.none{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.flat_set(b, m), Unit{})

def of.host(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.host{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.host{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  plain.zones(Ma.Op.host{}, P.More.none{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, Tz.at.host(b, m), Unit{})

# A goto: to a function that takes one word, or not
# --------------------------------------------------

def wrong(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, 66, xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{66} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +x: U32, +w: U32, +hx: {Me.At(U32, xs, Ma.XL(), 0) == Some{x} : Mu()}, +hw: {Me.Read(u, 3, x) == Some{w} : Mu()}, +n: {U32.is_eq(w, pd) == False{} : Bool}) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  +ss = {St.Syms(two, fp, alt, pd, pe, w, x) : Vs()}
  P.zones(Sq.Of(Tz.Rest(), 0, 0, xs, u), P.More.none{}, two, b, k, fp, alt, pd, pe, w, x, nu, Unit{}, St.special(66, Ma.Op.goto_one{}, b, 66, Ik.Sym(16), Tz.Wrong.side(), Tz.Zones(b, Nil{}), xs, u, s, ss, Tz.at.wrong(b), e, {==}, run,
    (St.vars(b, two, fp, alt, pd, pe, 66, w, x, Ik.Sym(16), xs, r, st, Ip.sym(xs, ss, Ma.XL(), 16, x, hx, {==})), Unit{}), fars(two, fp, alt, pd, pe, k, w, x, nu), St.wrong.side(two, fp, alt, pd, pe, w, x, u, g, hw, n)))

def test.is(+xs: Vs(), +u: Mm.Buffers, +x: U32, +w: U32, +pd: U32, +hx: {Me.At(U32, xs, Ma.XL(), 0) == Some{x} : Mu()}, +hw: {Me.Read(u, 3, x) == Some{w} : Mu()}, +hd: {Me.At(U32, xs, Ma.PD(), 0) == Some{pd} : Mu()}) -> {Me.Exp.eval(Gi.Test(), 0, xs, u) == Some{Me.Bit(U32.is_eq(w, pd))} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, xs, Ma.XL(), 0), Some{x}, hx) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, j => Me.Read(u, 3, j)), +x => Maybe.bind(&2, U32, U32, Me.At(U32, xs, Ma.PD(), 0), y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{Me.Bit(U32.is_eq(w, pd))} : Mu()}
  %Equal.sym(Mu(), Me.Read(u, 3, x), Some{w}, hw) : {Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, Me.At(U32, xs, Ma.PD(), 0), y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{Me.Bit(U32.is_eq(w, pd))} : Mu()}
  %Equal.sym(Mu(), Me.At(U32, xs, Ma.PD(), 0), Some{pd}, hd) : {Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.eq{}, w, y)) == Some{Me.Bit(U32.is_eq(w, pd))} : Mu()}
  {==}

def has.pd(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +xs: Vs(), h: St.Stands(b, two, fp, alt, pd, pe, c, xs)) -> {Me.At(U32, xs, Ma.PD(), 0) == Some{pd} : Mu()}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}}}}}}}:
      a

def goto.by(z: Bool, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.goto_one{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{66} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +em: {m == False{} : Bool}, +x: U32, +w: U32, +hx: {Me.At(U32, xs, Ma.XL(), 0) == Some{x} : Mu()}, +hw: {Me.Read(u, 3, x) == Some{w} : Mu()}, +q: {U32.is_eq(w, pd) == z : Bool}, +h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match z:
    case True{}:
      +ok = {Tz.at.goto_one(b) : Tz.Fair(Ma.Op.goto_one{}, G.Group.op(Ma.Op.goto_one{}), b, False{}, Kn.Fact.none{}, Tz.Plain.side(), Tz.Zones(b, P.More.zones(P.More.there{})))}
      plain.zones(Ma.Op.goto_one{}, P.More.there{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, {==}, run, (%Equal.sym(Bool, m, False{}, em) : Tz.Fair(Ma.Op.goto_one{}, G.Group.op(Ma.Op.goto_one{}), b, _, Kn.Fact.none{}, Tz.Plain.side(), Tz.Zones(b, P.More.zones(P.More.there{}))); ok),
        Gi.goto_one(b, m, two, fp, alt, pd, pe, xs, u, t, r, st, g, fars(two, fp, alt, pd, pe, k, 0, 0, nu), e, (%q : {Me.Exp.eval(Gi.Test(), 0, xs, u) == Some{Me.Bit(_)} : Mu()}; test.is(xs, u, x, w, pd, hx, hw, has.pd(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.goto_one{}), xs, st))), h))
    case False{}:
      wrong(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, (%em : St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(_, Ma.Op.goto_one{}), xs); st), e, run, x, w, hx, hw, q)

def unmarked(m: Bool, +h: {U32.is_eq(Tz.Code.of(m, Ma.Op.goto_one{}), 194) == False{} : Bool}) -> {m == False{} : Bool}:
  match m:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def read.by(mr: Mu(), +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.goto_one{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{66} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +em: {m == False{} : Bool}, +x: U32, +hx: {Me.At(U32, xs, Ma.XL(), 0) == Some{x} : Mu()}, +em2: {Me.Read(u, 3, x) == mr : Mu()}, +v: U32, +hv: {Me.Exp.eval(Gi.Test(), 0, xs, u) == Some{v} : Mu()}, +h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match mr:
    case Some{+w}:
      goto.by(U32.is_eq(w, pd), b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, em, x, w, hx, em2, {==}, h)
    case None{}:
      K.none.some(U32, P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), v, (%em2 : {Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, Me.At(U32, xs, Ma.PD(), 0), y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{v} : Mu()};
        (%hx : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, j => Me.Read(u, 3, j)), +x => Maybe.bind(&2, U32, U32, Me.At(U32, xs, Ma.PD(), 0), y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{v} : Mu()}; hv)))

def test.some(+n: U32, +xs: Vs(), +u: Mm.Buffers, +t: U32, h: Gi.Cut(Ma.Op.code(Ma.Op.goto_one{}), n, xs, u, t)) -> Sigma<&2, &2, U32, v => {Me.Exp.eval(Gi.Test(), 0, xs, u) == Some{v} : Mu()}>:
  match h:
    case Tuple{+us, Tuple{+w, Tuple{_, Tuple{+r1, _}}}}:
      X.given(U32, Me.St, Sigma<&2, &2, U32, v => {Me.Exp.eval(Gi.Test(), 0, xs, u) == Some{v} : Mu()}>, Me.Exp.eval(Gi.Test(), 0, xs, u), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(Gi.Jumping(), 0, n, n, xs, u), Me.Code.run(Ma.Stop(Ma.K(6)), 0, n, n, xs, u)), ws => cs => Some{Me.St{ws, cs}}), Me.St{us, w}, r1,
        +v => +p => _q => (v, p))

def goto.at(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.goto_one{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{66} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +em: {m == False{} : Bool}, hx: Sigma<&2, &2, U32, +x => K.P2({Me.At(U32, xs, Ma.XL(), 0) == Some{x} : Mu()}, Unit)>, hv: Sigma<&2, &2, U32, v => {Me.Exp.eval(Gi.Test(), 0, xs, u) == Some{v} : Mu()}>, +h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match hx hv:
    case Tuple{+x, Tuple{+a, _}} Tuple{+v, +q}:
      read.by(Me.Read(u, 3, x), b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, em, x, a, {==}, v, q, h)

def of.goto_one(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.goto_one{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{66} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.goto_one{}), 194) == False{} : Bool}, +h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  goto.at(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, unmarked(m, um), Ip.free(xs, Nil{}, Ma.XL(), r, {==}), test.some(66, xs, u, Gr.U(two), Gi.cut(xs, u, 66, Ma.Op.goto_one{}, t, Gr.U(two), e, {==}, h)), h)

# A return: with forks, or as in the machine
# ------------------------------------------

def Lends() -> Sh.Exp:
  Ma.And(G.Safe(), Ma.Ne(G.Lent(), G.K(0)))

def Gives() -> Sh.Code:
  G.Hold(G.K(G.At.full()), Ma.Ne(G.V(G.Me()), G.K(0)), G.GiveUp())

def Base.code() -> Sh.Code:
  Ma.Op.code(Ma.Op.return{})

def Ran(+c: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers) -> End():
  Me.Code.run(c, 0, n, n, xs, u)

# the run and the touches of G.Return(c), when its test gives x
def Arm(+c: Sh.Code, +a: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers) -> Data:
  K.P2({Ran(G.Return(c), n, xs, u) == Ran(a, n, xs, u) : End()}, {Sq.Of(G.Return(c), n, n, xs, u) == T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(a, n, n, xs, u), T.After(Ran(a, n, xs, u), ws => v => Nil{}))) : T.Touches()})

def arm(z: Bool, +c: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers, +x: U32, +e: {Me.Exp.eval(Lends(), 0, xs, u) == Some{x} : Mu()}, +q: {U32.is_ne(x, 0) == z : Bool}) -> Arm(c, Bool.pick(Sh.Code, z, Gives(), c), n, xs, u):
  match z:
    case True{}:
      (Equal.trans(End(), Ran(G.Return(c), n, xs, u), Me.St.then(Ran(Gives(), n, xs, u), ws => cs => Some{Me.St{ws, cs}}), Ran(Gives(), n, xs, u),
        (%Equal.sym(Mu(), Me.Exp.eval(Lends(), 0, xs, u), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => cs => Some{Me.St{ws, cs}})) == Me.St.then(Ran(Gives(), n, xs, u), ws => cs => Some{Me.St{ws, cs}}) : End()};
          %Equal.sym(Bool, U32.is_ne(x, 0), True{}, q) : {Me.St.then(Bool.pick(End(), _, Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => cs => Some{Me.St{ws, cs}}) == Me.St.then(Ran(Gives(), n, xs, u), ws => cs => Some{Me.St{ws, cs}}) : End()}; {==}), Wd.end(Ran(Gives(), n, xs, u))),
        (%Equal.sym(Mu(), Me.Exp.eval(Lends(), 0, xs, u), Some{x}, e) : {T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Next(_, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Sq.Of(Gives(), n, n, xs, u), Sq.Of(c, n, n, xs, u)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => v => Nil{})))) == T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(Gives(), n, n, xs, u), T.After(Ran(Gives(), n, xs, u), ws => v => Nil{}))) : T.Touches()};
          %Equal.sym(Bool, U32.is_ne(x, 0), True{}, q) : {T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Bool.pick(T.Touches(), _, Sq.Of(Gives(), n, n, xs, u), Sq.Of(c, n, n, xs, u)), T.After(Bool.pick(End(), _, Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => v => Nil{}))) == T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(Gives(), n, n, xs, u), T.After(Ran(Gives(), n, xs, u), ws => v => Nil{}))) : T.Touches()}; {==}))
    case False{}:
      (Equal.trans(End(), Ran(G.Return(c), n, xs, u), Me.St.then(Ran(c, n, xs, u), ws => cs => Some{Me.St{ws, cs}}), Ran(c, n, xs, u),
        (%Equal.sym(Mu(), Me.Exp.eval(Lends(), 0, xs, u), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => cs => Some{Me.St{ws, cs}})) == Me.St.then(Ran(c, n, xs, u), ws => cs => Some{Me.St{ws, cs}}) : End()};
          %Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {Me.St.then(Bool.pick(End(), _, Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => cs => Some{Me.St{ws, cs}}) == Me.St.then(Ran(c, n, xs, u), ws => cs => Some{Me.St{ws, cs}}) : End()}; {==}), Wd.end(Ran(c, n, xs, u))),
        (%Equal.sym(Mu(), Me.Exp.eval(Lends(), 0, xs, u), Some{x}, e) : {T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Next(_, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Sq.Of(Gives(), n, n, xs, u), Sq.Of(c, n, n, xs, u)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => v => Nil{})))) == T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(c, n, n, xs, u), T.After(Ran(c, n, xs, u), ws => v => Nil{}))) : T.Touches()};
          %Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Bool.pick(T.Touches(), _, Sq.Of(Gives(), n, n, xs, u), Sq.Of(c, n, n, xs, u)), T.After(Bool.pick(End(), _, Ran(Gives(), n, xs, u), Ran(c, n, xs, u)), ws => v => Nil{}))) == T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(c, n, n, xs, u), T.After(Ran(c, n, xs, u), ws => v => Nil{}))) : T.Touches()}; {==}))

def Tails(+m: End()) -> T.Touches():
  T.After(m, ws => w => Sq.Of(Tz.Tail(), 0, 0, ws, w))

# the test holds: then the return is the one of ../../Machine/proofs/turn_zones.bend
def then.same(+c: Sh.Code, +d: Sh.Code, +a: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers, h: Arm(c, a, n, xs, u), g: Arm(d, a, n, xs, u)) -> {St.Then(G.Return(c), n, xs, u) == St.Then(G.Return(d), n, xs, u) : T.Touches()}:
  match h g:
    case Tuple{+r1, +t1} Tuple{+r2, +t2}:
      +E = T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(a, n, n, xs, u), T.After(Ran(a, n, xs, u), ws => v => Nil{})))
      %Equal.sym(End(), Ran(G.Return(c), n, xs, u), Ran(a, n, xs, u), r1) : {T.Both(Sq.Of(G.Return(c), n, n, xs, u), Tails(_)) == St.Then(G.Return(d), n, xs, u) : T.Touches()}
      %Equal.sym(End(), Ran(G.Return(d), n, xs, u), Ran(a, n, xs, u), r2) : {T.Both(Sq.Of(G.Return(c), n, n, xs, u), Tails(Ran(a, n, xs, u))) == T.Both(Sq.Of(G.Return(d), n, n, xs, u), Tails(_)) : T.Touches()}
      %Equal.sym(T.Touches(), Sq.Of(G.Return(c), n, n, xs, u), E, t1) : {T.Both(_, Tails(Ran(a, n, xs, u))) == T.Both(Sq.Of(G.Return(d), n, n, xs, u), Tails(Ran(a, n, xs, u))) : T.Touches()}
      %Equal.sym(T.Touches(), Sq.Of(G.Return(d), n, n, xs, u), E, t2) : {T.Both(E, Tails(Ran(a, n, xs, u))) == T.Both(_, Tails(Ran(a, n, xs, u))) : T.Touches()}
      {==}

def run.same(+c: Sh.Code, +d: Sh.Code, +a: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers, h: Arm(c, a, n, xs, u), g: Arm(d, a, n, xs, u)) -> {Ran(G.Return(c), n, xs, u) == Ran(G.Return(d), n, xs, u) : End()}:
  match h g:
    case Tuple{+r1, _} Tuple{+r2, _}:
      Equal.trans(End(), Ran(G.Return(c), n, xs, u), Ran(a, n, xs, u), Ran(G.Return(d), n, xs, u), r1, Equal.sym(End(), Ran(G.Return(d), n, xs, u), Ran(a, n, xs, u), r2))

def Rn() -> U32:
  Ma.Op.number(Ma.Op.return{})

def lent(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Rn()} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +a1: Arm(Base.code(), Gives(), Rn(), xs, u), +a2: Arm(Ma.End(), Gives(), Rn(), xs, u)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  +ss = {St.Syms(two, fp, alt, pd, pe, 0, 0) : Vs()}
  %Equal.sym(T.Touches(), Sq.Of(Tz.Rest(), 0, 0, xs, u), St.Then(G.Group.op(Ma.Op.return{}), Rn(), xs, u), St.turn(xs, u, Rn(), Ma.Op.return{}, e, {==})) : P.Puts(_, two, b, k)
  %Equal.sym(T.Touches(), St.Then(G.Return(Base.code()), Rn(), xs, u), St.Then(Tz.Return(), Rn(), xs, u), then.same(Base.code(), Ma.End(), Gives(), Rn(), xs, u, a1, a2)) : P.Puts(_, two, b, k)
  P.zones(St.Then(Tz.Return(), Rn(), xs, u), P.More.none{}, two, b, k, fp, alt, pd, pe, 0, 0, nu, Unit{}, St.done(Tz.Return(), Rn(), b, Tz.Code.of(m, Ma.Op.return{}), Kn.Fact.none{}, Tz.Side(Nil{}, Nil{}), Tz.Zones(b, Nil{}), xs, u, s, ss, Tz.at.return(b, m),
    (%run.same(Base.code(), Ma.End(), Gives(), Rn(), xs, u, a1, a2) : {Me.St.then(_, ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w)) == Some{s} : End()}; St.ran(xs, u, Rn(), Ma.Op.return{}, s, e, {==}, run)),
    (St.vars(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), 0, 0, Kn.Fact.none{}, xs, r, st, Ip.free(xs, ss, Ma.XL(), r, {==})), Unit{}), fars(two, fp, alt, pd, pe, k, 0, 0, nu), St.none.side(two, fp, alt, pd, pe, 0, 0, u, g)))

def nothing(m: End(), +two: Nat, +b: Bool, +k: Nat) -> P.Puts(T.After(m, ws => v => Nil{}), two, b, k):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{_, _}}:
      Unit{}

def has.goes(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +xs: Vs(), h: St.Stands(b, two, fp, alt, pd, pe, c, xs)) -> K.P2(To.Var(xs, G.Goes(), 0), To.Var(xs, G.Again(), 0)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, Tuple{+c, _}}}}}}}}}:
      (a, c)

def own.tail(+n: U32, +two: Nat, +b: Bool, +k: Nat, +xs: Vs(), +u: Mm.Buffers, +us: Vs(), +w: Mm.Buffers, +f: Tr2.Fits(two), +r1: {Ran(Base.code(), n, xs, u) == Some{Me.St{us, w}} : End()}, +m2: Mr.May(Gr.U(two), Sq.Of(To.Tested(), 0, 0, us, w)), h: K.P2(To.Var(xs, G.Goes(), 0), To.Var(xs, G.Again(), 0))) -> P.Puts(Tails(Ran(Base.code(), n, xs, u)), two, b, k):
  match h:
    case Tuple{+go, +ag}:
      %Equal.sym(End(), Ran(Base.code(), n, xs, u), Some{Me.St{us, w}}, r1) : P.Puts(Tails(_), two, b, k)
      %Equal.sym(T.Touches(), Sq.Of(Tz.Tail(), 0, 0, us, w), Sq.Of(To.Tested(), 0, 0, us, w), To.tail(us, w, Equal.trans(Mu(), Me.At(U32, us, G.Goes(), 0), Me.At(U32, xs, G.Goes(), 0), Some{0}, Ts.stays(Base.code(), n, n, G.Goes(), xs, u, Me.St{us, w}, {==}, r1), go),
        Equal.trans(Mu(), Me.At(U32, us, G.Again(), 0), Me.At(U32, xs, G.Again(), 0), Some{0}, Ts.stays(Base.code(), n, n, G.Again(), xs, u, Me.St{us, w}, {==}, r1), ag))) : P.Puts(_, two, b, k)
      P.loose(Sq.Of(To.Tested(), 0, 0, us, w), two, b, k, f, m2)

# the test does not hold
def own(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Rn()} : Mu()}, a1: Arm(Base.code(), Base.code(), Rn(), xs, u), +m1: Mr.May(Gr.U(two), Sq.Of(Base.code(), Rn(), Rn(), xs, u)), h: Gi.Cut(Base.code(), Rn(), xs, u, Gr.U(two))) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match a1 h:
    case Tuple{+r1, +t1} Tuple{+us, Tuple{+w, Tuple{_, Tuple{+r2, Tuple{_, +m2}}}}}:
      +c = Base.code()
      +n = Rn()
      +f = P.small(two, k, fp, alt, nu)
      %Equal.sym(T.Touches(), Sq.Of(Tz.Rest(), 0, 0, xs, u), St.Then(G.Group.op(Ma.Op.return{}), Rn(), xs, u), St.turn(xs, u, Rn(), Ma.Op.return{}, e, {==})) : P.Puts(_, two, b, k)
      %Equal.sym(End(), Ran(G.Return(c), n, xs, u), Ran(c, n, xs, u), r1) : P.Puts(T.Both(Sq.Of(G.Return(c), n, n, xs, u), Tails(_)), two, b, k)
      %Equal.sym(T.Touches(), Sq.Of(G.Return(c), n, n, xs, u), T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(c, n, n, xs, u), T.After(Ran(c, n, xs, u), ws => v => Nil{}))), t1) : P.Puts(T.Both(_, Tails(Ran(c, n, xs, u))), two, b, k)
      P.puts.both(T.Both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(c, n, n, xs, u), T.After(Ran(c, n, xs, u), ws => v => Nil{}))), Tails(Ran(c, n, xs, u)), two, b, k,
        P.puts.both(T.Exp.touches(Lends(), 0, xs, u), T.Both(Sq.Of(c, n, n, xs, u), T.After(Ran(c, n, xs, u), ws => v => Nil{})), two, b, k, P.none(T.Exp.touches(Lends(), 0, xs, u), two, b, k, Kc.exp(Lends(), 0, xs, u, Nil{}, Nil{})),
          P.puts.both(Sq.Of(c, n, n, xs, u), T.After(Ran(c, n, xs, u), ws => v => Nil{}), two, b, k, P.loose(Sq.Of(c, n, n, xs, u), two, b, k, f, m1), nothing(Ran(c, n, xs, u), two, b, k))),
        own.tail(n, two, b, k, xs, u, us, w, f, r2, m2, has.goes(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), xs, st)))

def own.may(+xs: Vs(), +u: Mm.Buffers, +t: U32, +s: Me.St, +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Rn()} : Mu()}, h: Mr.Next(Ks.Turn.sw(), t, xs, u, s)) -> Mr.May(t, Sq.Of(Base.code(), Rn(), Rn(), xs, u)):
  match h:
    case Tuple{_, +m}:
      Mr.may.l(Sq.Of(Base.code(), Rn(), Rn(), xs, u), T.After(Ran(Base.code(), Rn(), xs, u), ws => v => Sq.Of(To.Tested(), 0, 0, ws, v)), t, (%Gi.turn(xs, u, Rn(), Ma.Op.return{}, e, {==}) : Mr.May(t, _); m))

def return.by(z: Bool, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Rn()} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t), +x: U32, +p: {Me.Exp.eval(Lends(), 0, xs, u) == Some{x} : Mu()}, +q: {U32.is_ne(x, 0) == z : Bool}) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match z:
    case True{}:
      lent(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, run, arm(True{}, Base.code(), Rn(), xs, u, x, p, q), arm(True{}, Ma.End(), Rn(), xs, u, x, p, q))
    case False{}:
      own(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, arm(False{}, Base.code(), Rn(), xs, u, x, p, q), own.may(xs, u, Gr.U(two), t, e, h), Gi.cut(xs, u, Rn(), Ma.Op.return{}, t, Gr.U(two), e, {==}, h))

def lends.some(+xs: Vs(), +u: Mm.Buffers, +s: Me.St, h: {Me.St.then(Ran(G.Return(Base.code()), Rn(), xs, u), ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w)) == Some{s} : End()}) -> Sigma<&2, &2, U32, x => {Me.Exp.eval(Lends(), 0, xs, u) == Some{x} : Mu()}>:
  C.ran(Sigma<&2, &2, U32, x => {Me.Exp.eval(Lends(), 0, xs, u) == Some{x} : Mu()}>, Ran(G.Return(Base.code()), Rn(), xs, u), ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w), s, h,
    +us => +w => +r1 => _r => X.given(U32, Me.St, Sigma<&2, &2, U32, x => {Me.Exp.eval(Lends(), 0, xs, u) == Some{x} : Mu()}>, Me.Exp.eval(Lends(), 0, xs, u), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Ran(Gives(), Rn(), xs, u), Ran(Base.code(), Rn(), xs, u)), ws => cs => Some{Me.St{ws, cs}}), Me.St{us, w}, r1, +v => +p => _q => (v, p)))

def return.at(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Rn()} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t), x: Sigma<&2, &2, U32, x => {Me.Exp.eval(Lends(), 0, xs, u) == Some{x} : Mu()}>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match x:
    case Tuple{+x, +p}:
      return.by(U32.is_ne(x, 0), b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, h, x, p, {==})

def of.return(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Rn()} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  return.at(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, h, lends.some(xs, u, s, St.ran(xs, u, Rn(), Ma.Op.return{}, s, e, {==}, run)))

# Each operation
# --------------

# at a mark the operation is the one that goes on
def never(+n: U32, -G: Data, e: {n == 61 : U32}, q: {U32.is_eq(n, 61) == False{} : Bool}) -> G:
  K.ft(G, (%e : {U32.is_eq(_, 61) == False{} : Bool}; q))

def special.jump_one(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.jump_one{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.jump_one{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.jump_one{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.jump_one{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.jump_one{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{n}:
      of.jump_one(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, n)

def special.jump_two(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.jump_two{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.jump_two{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.jump_two{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.jump_two{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.jump_two{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{n}:
      of.jump_two(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, n)

def special.new(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.new{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.new{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.new{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.new{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.new{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{n}:
      of.new(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, n)

def special.store(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.store{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.store{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.store{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.store{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.store{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{_}:
      of.store(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, run)

def special.put(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.put{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.put{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.put{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.put{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.put{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{_}:
      of.put(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, run)

def special.flat_get(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.flat_get{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.flat_get{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.flat_get{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.flat_get{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.flat_get{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{n}:
      of.flat_get(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, n)

def special.flat_set(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.flat_set{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.flat_set{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.flat_set{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.flat_set{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.flat_set{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{_}:
      of.flat_set(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, run)

def special.host(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.host{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.host{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.host{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.host{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.host{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{_}:
      of.host(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, run)

def special.goto_one(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.goto_one{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.goto_one{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.goto_one{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.goto_one{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.goto_one{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{n}:
      of.goto_one(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, n)

def special.return(+b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.return{}), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.return{})} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, Ma.Op.return{}), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(Ma.Op.return{}) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Inl{no}:
      never(Ma.Op.number(Ma.Op.return{}), P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), no, {==})
    case Inr{n}:
      of.return(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, n)

def special(o: Ma.Op, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +z: Yes(To.Special(o)), +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, o), xs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(o)} : Mu()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +um: {U32.is_eq(Tz.Code.of(m, o), 194) == False{} : Bool}, h: Either<&2, &2, {Ma.Op.number(o) == 61 : U32}, Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t)>) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match o z st e um h:
    case Ma.Op.flo{+p} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.eq{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.lt{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.kind{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.high{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.low{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.near{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.no{+p} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.move{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.add{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.sub{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.mul{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.div{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.mod{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.and{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.or{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.xor{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.shl{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.shr{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.ones{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.zeros{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.log{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.nat_add{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.nat_mul{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.nat_sub{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.tag{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.half{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.with_low{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.slot{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.plus{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.minus{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.span{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.at{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.words{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.keep{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.own{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.cons{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.snoc{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.bool{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.label{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.build{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.odd{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.size{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.load{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.byte{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.flat_get{} _ +st +e +um h:
      special.flat_get(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.left{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.right{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.from{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.count{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.arr{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.new{} _ +st +e +um h:
      special.new(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.move_two{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.arg{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.arg_two{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.call_arg{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.call_arg_two{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.store{} _ +st +e +um h:
      special.store(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.put{} _ +st +e +um h:
      special.put(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.flat_set{} _ +st +e +um h:
      special.flat_set(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.set{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.cell{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.cell_two{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.go{} _ +st +e _ _:
      of.go(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, st, e, run)
    case Ma.Op.jump{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.jump_one{} _ +st +e +um h:
      special.jump_one(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.jump_two{} _ +st +e +um h:
      special.jump_two(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.goto{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.goto_one{} _ +st +e +um h:
      special.goto_one(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.call{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.call_one{} z _ _ _ _:
      K.ff(P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k), z)
    case Ma.Op.return{} _ +st +e +um h:
      special.return(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)
    case Ma.Op.host{} _ +st +e +um h:
      special.host(b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, e, run, um, h)

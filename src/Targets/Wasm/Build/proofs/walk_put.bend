# Build: Emit writes each name
# ============================
#
# Each function of Emit puts some code before a code ps. What ps names is still named
# (..keep), and so is what its own words name (..has).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_names.bend as N
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../../Shared/proofs/bools.bend as Boo

# Words
# -----

def ref.keep(+hi: U32, f: Nt.Fn, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Ref.put(hi, f, ps), s, k):
  match f:
    case Nt.Fn.def{+t, +j, +u}:
      Boo.or.r(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), N.Code.has(ps, s, k), h)
    case Nt.Fn.rt{_}:
      h

def ref.has(+hi: U32, f: Nt.Fn, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Fn.is(f, s, k))) -> N.Has(Em.Ref.put(hi, f, ps), s, k):
  match f:
    case Nt.Fn.def{+t, +j, +u}:
      Boo.or.l(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), N.Code.has(ps, s, k), g)
    case Nt.Fn.rt{+u}:
      K.ff(N.Has(Em.Ref.put(hi, Nt.Fn.rt{u}, ps), s, k), g)

def ptr.keep(t: Nt.Cell, +d: Bool, u: Bool, +a: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Ptr.put(t, d, u, a, ps), s, k):
  match t:
    case Nt.Cell.ctor{_, _}:
      match u:
        case False{}:
          h
        case True{}:
          h
    case Nt.Cell.pair{_}:
      match u:
        case False{}:
          h
        case True{}:
          h
    case Nt.Cell.con{}:
      match u:
        case False{}:
          h
        case True{}:
          h
    case Nt.Cell.fun{}:
      match u:
        case False{}:
          h
        case True{}:
          h
    case Nt.Cell.exp{}:
      match u:
        case False{}:
          h
        case True{}:
          h
    case Nt.Cell.frame{}:
      match u:
        case False{}:
          h
        case True{}:
          h

def wd.keep(w: Nt.Wd, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Wd.put(w, ps), s, k):
  match w:
    case Nt.Wd.ptr{+c, +d, +a, +uw1}:
      ptr.keep(c, d, uw1, Em.Eight(a), ps, s, k, h)
    case Nt.Wd.ctor{+c}:
      h
    case Nt.Wd.odd{+c}:
      h
    case Nt.Wd.lab{+c}:
      h
    case Nt.Wd.rfl{}:
      h
    case Nt.Wd.opq{}:
      h
    case Nt.Wd.nil{}:
      h
    case Nt.Wd.nat{+c}:
      h
    case Nt.Wd.word{+c, +d}:
      h
    case Nt.Wd.u32{+c}:
      h
    case Nt.Wd.fun{+f}:
      ref.keep(Em.Hi(Em.Kind.fun(), 0), f, ps, s, k, h)
    case Nt.Wd.exp{+f}:
      ref.keep(Em.Hi(Em.Kind.exp(), 0), f, ps, s, k, h)
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{+c, +f}:
      ref.keep(Em.Hi(Em.Kind.hdr(c), 0), f, ps, s, k, h)
    case Nt.Wd.fwd{+c}:
      h
    case Nt.Wd.adr{+c}:
      h
    case Nt.Wd.num{+c}:
      h
    case Nt.Wd.slot{+c, +d}:
      h
    case Nt.Wd.raw{+c}:
      h
    case Nt.Wd.arr{+c, +d, +a, uw2}:
      match uw2:
        case False{}:
          h
        case True{}:
          h
    case Nt.Wd.flat{+c, +d}:
      h

def wd.has(w: Nt.Wd, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Wd.has(w, s, k))) -> N.Has(Em.Wd.put(w, ps), s, k):
  match w:
    case Nt.Wd.ptr{+c, +d, +a, +uw3}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.ptr{c, d, a, uw3}, ps), s, k), g)
    case Nt.Wd.ctor{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.ctor{c}, ps), s, k), g)
    case Nt.Wd.odd{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.odd{c}, ps), s, k), g)
    case Nt.Wd.lab{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.lab{c}, ps), s, k), g)
    case Nt.Wd.rfl{}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.rfl{}, ps), s, k), g)
    case Nt.Wd.opq{}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.opq{}, ps), s, k), g)
    case Nt.Wd.nil{}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.nil{}, ps), s, k), g)
    case Nt.Wd.nat{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.nat{c}, ps), s, k), g)
    case Nt.Wd.word{+c, +d}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.word{c, d}, ps), s, k), g)
    case Nt.Wd.u32{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.u32{c}, ps), s, k), g)
    case Nt.Wd.fun{+f}:
      ref.has(Em.Hi(Em.Kind.fun(), 0), f, ps, s, k, g)
    case Nt.Wd.exp{+f}:
      ref.has(Em.Hi(Em.Kind.exp(), 0), f, ps, s, k, g)
    case Nt.Wd.none{}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.none{}, ps), s, k), g)
    case Nt.Wd.hdr{+c, +f}:
      ref.has(Em.Hi(Em.Kind.hdr(c), 0), f, ps, s, k, g)
    case Nt.Wd.fwd{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.fwd{c}, ps), s, k), g)
    case Nt.Wd.adr{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.adr{c}, ps), s, k), g)
    case Nt.Wd.num{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.num{c}, ps), s, k), g)
    case Nt.Wd.slot{+c, +d}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.slot{c, d}, ps), s, k), g)
    case Nt.Wd.raw{+c}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.raw{c}, ps), s, k), g)
    case Nt.Wd.arr{+c, +d, +a, +uw4}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.arr{c, d, a, uw4}, ps), s, k), g)
    case Nt.Wd.flat{+c, +d}:
      K.ff(N.Has(Em.Wd.put(Nt.Wd.flat{c, d}, ps), s, k), g)

# Tests
# -----

def count.if.keep(few: Bool, +n: Nat, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.count.if(few, n, ps), s, k):
  match few:
    case True{}:
      h
    case False{}:
      h

def count.keep(n: Nat, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.count(n, ps), s, k):
  match n:
    case 0n:
      h
    case 1n+(+p):
      count.if.keep(Nat.is_lt(p, 15n), 1n+p, ps, s, k, h)

def ctor.keep(sp: Nt.Special, +j: Fun.Name(), +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.ctor(sp, j, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}:
      h
    case Nt.Special.succ{}:
      h
    case Nt.Special.wnil{}:
      h
    case Nt.Special.wcon{}:
      h
    case Nt.Special.u32{}:
      h
    case Nt.Special.none{}:
      h

def fields.if.keep(same: Bool, +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.fields.if(same, n, t, ps), s, k):
  match same:
    case True{}:
      count.keep(n, Em.Put.either(ps), s, k, h)
    case False{}:
      count.keep(n, Em.Put.both(ps), s, k, h)

def fields.keep(sp: Nt.Special, +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.fields(sp, n, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}:
      fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), n, t, ps, s, k, h)
    case Nt.Special.succ{}:
      fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), n, t, ps, s, k, h)
    case Nt.Special.wnil{}:
      fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), n, t, ps, s, k, h)
    case Nt.Special.wcon{}:
      fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), n, t, ps, s, k, h)
    case Nt.Special.u32{}:
      fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), n, t, ps, s, k, h)
    case Nt.Special.none{}:
      count.keep(n, ps, s, k, h)

def cell.if.keep(few: Bool, +n: Nat, +j: Fun.Name(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.cell.if(few, n, j, ps), s, k):
  match few:
    case True{}:
      h
    case False{}:
      h

def is_cell.keep(n: Nat, +j: Fun.Name(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.cell(n, j, ps), s, k):
  match n:
    case 0n:
      h
    case 1n+(+p):
      cell.if.keep(Nat.is_lt(p, 15n), 1n+p, j, ps, s, k, h)

def exact.if.keep(same: Bool, +sp: Nt.Special, +j: Fun.Name(), +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.exact.if(same, sp, j, n, t, ps), s, k):
  match same:
    case True{}:
      ctor.keep(sp, j, t, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, j, Em.Put.either(Em.Put.both(ps)))))), s, k, is_cell.keep(n, j, Em.Put.either(Em.Put.both(ps)), s, k, h))
    case False{}:
      is_cell.keep(n, j, ps, s, k, h)

def exact.keep(sp: Nt.Special, +j: Fun.Name(), +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.exact(sp, j, n, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}:
      exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), Nt.Special.zero{}, j, n, t, ps, s, k, h)
    case Nt.Special.succ{}:
      exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), Nt.Special.succ{}, j, n, t, ps, s, k, h)
    case Nt.Special.wnil{}:
      exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), Nt.Special.wnil{}, j, n, t, ps, s, k, h)
    case Nt.Special.wcon{}:
      exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), Nt.Special.wcon{}, j, n, t, ps, s, k, h)
    case Nt.Special.u32{}:
      exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), Nt.Special.u32{}, j, n, t, ps, s, k, h)
    case Nt.Special.none{}:
      is_cell.keep(n, j, ps, s, k, h)

def field.keep(sp: Nt.Special, +i: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Field.put(sp, i, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}:
      Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.zero{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.succ{}:
      Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.succ{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.wnil{}:
      Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.wnil{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.wcon{}:
      Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.wcon{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.u32{}:
      Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.u32{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.none{}:
      h

def mid.keep(o: Nt.Test, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Test.mid(o, t, ps), s, k):
  match o:
    case Nt.Test.eq{}:
      h
    case Nt.Test.lt{}:
      h
    case Nt.Test.is_ctor{}:
      h
    case Nt.Test.ctor{_}:
      h
    case Nt.Test.count{_, _}:
      h
    case Nt.Test.exact{_, _}:
      h
    case Nt.Test.is_pair{}:
      h
    case Nt.Test.pair{_}:
      h
    case Nt.Test.live{}:
      h
    case Nt.Test.fun{}:
      h
    case Nt.Test.exp{}:
      h
    case Nt.Test.is_lab{}:
      h
    case Nt.Test.lab{_}:
      h
    case Nt.Test.same{}:
      h
    case Nt.Test.rfl{}:
      h
    case Nt.Test.nil{}:
      h
    case Nt.Test.con{}:
      h
    case Nt.Test.none{}:
      h
    case Nt.Test.small{}:
      h
    case Nt.Test.bits{}:
      h
    case Nt.Test.num{_}:
      h
    case Nt.Test.rel{_}:
      h
    case Nt.Test.ptr{}:
      h
    case Nt.Test.data{}:
      h
    case Nt.Test.fwd{}:
      h
    case Nt.Test.arr{}:
      h
    case Nt.Test.unique{}:
      h

def rel.keep(r: Nt.Rel, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Rel.fin(r, ps), s, k):
  match r:
    case Nt.Rel.eq{}:
      h
    case Nt.Rel.lt{}:
      h
    case Nt.Rel.bit{}:
      h

def fin.keep(o: Nt.Test, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Test.fin(o, t, ps), s, k):
  match o:
    case Nt.Test.eq{}:
      h
    case Nt.Test.lt{}:
      h
    case Nt.Test.is_ctor{}:
      h
    case Nt.Test.ctor{+j}:
      ctor.keep(Nt.Special.of(j), j, t, ps, s, k, h)
    case Nt.Test.count{+j, +n}:
      fields.keep(Nt.Special.of(j), n, t, ps, s, k, h)
    case Nt.Test.exact{+j, +n}:
      exact.keep(Nt.Special.of(j), j, n, t, ps, s, k, h)
    case Nt.Test.is_pair{}:
      h
    case Nt.Test.pair{_}:
      h
    case Nt.Test.live{}:
      h
    case Nt.Test.fun{}:
      h
    case Nt.Test.exp{}:
      h
    case Nt.Test.is_lab{}:
      h
    case Nt.Test.lab{_}:
      h
    case Nt.Test.same{}:
      h
    case Nt.Test.rfl{}:
      h
    case Nt.Test.nil{}:
      h
    case Nt.Test.con{}:
      h
    case Nt.Test.none{}:
      h
    case Nt.Test.small{}:
      h
    case Nt.Test.bits{}:
      h
    case Nt.Test.num{_}:
      h
    case Nt.Test.rel{+r}:
      rel.keep(r, ps, s, k, h)
    case Nt.Test.ptr{}:
      h
    case Nt.Test.data{}:
      h
    case Nt.Test.fwd{}:
      h
    case Nt.Test.arr{}:
      h
    case Nt.Test.unique{}:
      h

# Operations
# ----------

def prim_mid.keep(p: Nt.Prim, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Prim.mid(p, ps), s, k):
  match p:
    case Nt.Prim.nat_add{}:
      h
    case Nt.Prim.nat_sub{}:
      h
    case Nt.Prim.nat_mul{}:
      h
    case Nt.Prim.nat_div{}:
      h
    case Nt.Prim.nat_mod{}:
      h
    case Nt.Prim.u32_div{}:
      h
    case Nt.Prim.u32_mod{}:
      h
    case Nt.Prim.nat_double{}:
      h
    case Nt.Prim.nat_pred{}:
      h
    case Nt.Prim.u32_add{}:
      h
    case Nt.Prim.u32_sub{}:
      h
    case Nt.Prim.u32_mul{}:
      h
    case Nt.Prim.u32_and{}:
      h
    case Nt.Prim.u32_or{}:
      h
    case Nt.Prim.u32_xor{}:
      h
    case Nt.Prim.u32_not{}:
      h
    case Nt.Prim.u32_inc{}:
      h
    case Nt.Prim.u32_shl{}:
      h
    case Nt.Prim.u32_shr{}:
      h
    case Nt.Prim.u32_shln{}:
      h
    case Nt.Prim.u32_shrn{}:
      h
    case Nt.Prim.u32_to_nat{}:
      h
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      h
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      h
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      h
    case Nt.Prim.u32_from_nat{}:
      h
    case Nt.Prim.u32_fit{_}:
      h
    case Nt.Prim.word_u32{_}:
      h
    case Nt.Prim.word_nat{_}:
      h
    case Nt.Prim.f32{_}:
      h
    case Nt.Prim.u32_word{}:
      h
    case Nt.Prim.word_tail{_}:
      h

def prim_fin.keep(p: Nt.Prim, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Prim.fin(p, t, ps), s, k):
  match p:
    case Nt.Prim.nat_add{}:
      h
    case Nt.Prim.nat_sub{}:
      h
    case Nt.Prim.nat_mul{}:
      h
    case Nt.Prim.nat_div{}:
      h
    case Nt.Prim.nat_mod{}:
      h
    case Nt.Prim.u32_div{}:
      h
    case Nt.Prim.u32_mod{}:
      h
    case Nt.Prim.nat_double{}:
      h
    case Nt.Prim.nat_pred{}:
      h
    case Nt.Prim.u32_add{}:
      h
    case Nt.Prim.u32_sub{}:
      h
    case Nt.Prim.u32_mul{}:
      h
    case Nt.Prim.u32_and{}:
      h
    case Nt.Prim.u32_or{}:
      h
    case Nt.Prim.u32_xor{}:
      h
    case Nt.Prim.u32_not{}:
      h
    case Nt.Prim.u32_inc{}:
      h
    case Nt.Prim.u32_shl{}:
      h
    case Nt.Prim.u32_shr{}:
      h
    case Nt.Prim.u32_shln{}:
      h
    case Nt.Prim.u32_shrn{}:
      h
    case Nt.Prim.u32_to_nat{}:
      h
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      h
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      h
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      h
    case Nt.Prim.u32_from_nat{}:
      h
    case Nt.Prim.u32_fit{_}:
      h
    case Nt.Prim.word_u32{_}:
      h
    case Nt.Prim.word_nat{_}:
      h
    case Nt.Prim.f32{_}:
      h
    case Nt.Prim.u32_word{}:
      h
    case Nt.Prim.word_tail{_}:
      h

def op_mid.keep(o: Nt.Op, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Op.mid(o, ps), s, k):
  match o:
    case Nt.Op.q1{}:
      h
    case Nt.Op.succ{}:
      h
    case Nt.Op.cons{}:
      h
    case Nt.Op.snoc{}:
      h
    case Nt.Op.to_u32{}:
      h
    case Nt.Op.label{}:
      h
    case Nt.Op.build{}:
      h
    case Nt.Op.odd{}:
      h
    case Nt.Op.data{}:
      h
    case Nt.Op.move{}:
      h
    case Nt.Op.adr{}:
      h
    case Nt.Op.fwd{}:
      h
    case Nt.Op.u32_of_num{}:
      h
    case Nt.Op.size{}:
      h
    case Nt.Op.plus{}:
      h
    case Nt.Op.minus{}:
      h
    case Nt.Op.at{}:
      h
    case Nt.Op.span{}:
      h
    case Nt.Op.add{}:
      h
    case Nt.Op.sub{}:
      h
    case Nt.Op.half{}:
      h
    case Nt.Op.words{}:
      h
    case Nt.Op.slot{}:
      h
    case Nt.Op.prim{p}:
      prim_mid.keep(p, ps, s, k, h)
    case Nt.Op.left{}:
      h
    case Nt.Op.right{}:
      h
    case Nt.Op.from{}:
      h
    case Nt.Op.count{}:
      h
    case Nt.Op.arr{}:
      h
    case Nt.Op.num{}:
      h
    case Nt.Op.mul{}:
      h
    case Nt.Op.share{}:
      h
    case Nt.Op.keep{}:
      h
    case Nt.Op.own{}:
      h
    case Nt.Op.fresh{}:
      h

def op_fin.keep(o: Nt.Op, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Op.fin(o, t, ps), s, k):
  match o:
    case Nt.Op.q1{}:
      h
    case Nt.Op.succ{}:
      h
    case Nt.Op.cons{}:
      h
    case Nt.Op.snoc{}:
      h
    case Nt.Op.to_u32{}:
      h
    case Nt.Op.label{}:
      h
    case Nt.Op.build{}:
      h
    case Nt.Op.odd{}:
      h
    case Nt.Op.data{}:
      h
    case Nt.Op.move{}:
      h
    case Nt.Op.adr{}:
      h
    case Nt.Op.fwd{}:
      h
    case Nt.Op.u32_of_num{}:
      h
    case Nt.Op.size{}:
      h
    case Nt.Op.plus{}:
      h
    case Nt.Op.minus{}:
      h
    case Nt.Op.at{}:
      h
    case Nt.Op.span{}:
      h
    case Nt.Op.add{}:
      h
    case Nt.Op.sub{}:
      h
    case Nt.Op.half{}:
      h
    case Nt.Op.words{}:
      h
    case Nt.Op.slot{}:
      h
    case Nt.Op.prim{p}:
      prim_fin.keep(p, t, ps, s, k, h)
    case Nt.Op.left{}:
      h
    case Nt.Op.right{}:
      h
    case Nt.Op.from{}:
      h
    case Nt.Op.count{}:
      h
    case Nt.Op.arr{}:
      h
    case Nt.Op.num{}:
      h
    case Nt.Op.mul{}:
      h
    case Nt.Op.share{}:
      h
    case Nt.Op.keep{}:
      h
    case Nt.Op.own{}:
      h
    case Nt.Op.fresh{}:
      h

def shift.keep(ok: Bool, +o: Em.Opcode, +n: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Shift.by(ok, o, n, ps), s, k):
  match ok:
    case True{}:
      h
    case False{}:
      h

def second.keep(two: Bool, -y: N.Is() -> N.Is(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k), f: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(y(qs), s, k)) -> N.Has(Em.Second.put(two, y, ps), s, k):
  match two:
    case True{}:
      f(ps, h)
    case False{}:
      h

# Expressions
# -----------

def more.if.keep(zero: Bool, +n: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Put.more.if(zero, n, ps), s, k):
  match zero:
    case True{}:
      h
    case False{}:
      h

def more.keep(+n: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Put.more(n, ps), s, k):
  more.if.keep(U32.is_zero(n), n, ps, s, k, h)

def hp.keep(hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.get(hp, ps), s, k):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{_, +n}:
      more.keep(n, ps, s, k, h)

def reg.keep(i: Nat, +hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Reg.put(i, hp, ps), s, k):
  match i:
    case 0n:
      hp.keep(hp, ps, s, k, h)
    case 1n+_:
      h

# what comes after the first word of an operation, and of a test
def Op.after(+o: Nt.Op, +y: Nt.Exp, +at: Em.At, +ps: N.Is()) -> N.Is():
  Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

def Test.after(+o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: N.Is()) -> N.Is():
  Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))

def op.after(+o: Nt.Op, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k), f: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Op.after(o, y, at, ps), s, k):
  op_mid.keep(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)), s, k, second.keep(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps), s, k, op_fin.keep(o, Em.At.tmp(at), ps, s, k, h), f))

def test.after(+o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k), f: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Test.after(o, y, at, ps), s, k):
  mid.keep(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)), s, k, second.keep(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps), s, k, fin.keep(o, Em.At.tmp(at), ps, s, k, h), f))

def exp.keep(e: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Exp.put(e, at, ps), s, k):
  match e:
    case Nt.Exp.loc{_}:
      h
    case Nt.Exp.imm{+w}:
      wd.keep(w, ps, s, k, h)
    case Nt.Exp.reg{+i}:
      reg.keep(i, Em.At.hp(at), ps, s, k, h)
    case Nt.Exp.load{+x, +i}:
      exp.keep(x, at, Em.Put.load(i, ps), s, k, h)
    case Nt.Exp.field{+j, +x, +i}:
      exp.keep(x, at, Em.Field.put(Nt.Special.of(j), i, Em.At.tmp(at), ps), s, k, field.keep(Nt.Special.of(j), i, Em.At.tmp(at), ps, s, k, h))
    case Nt.Exp.byte{+x, +y}:
      exp.keep(x, at, Em.Exp.put(y, at, Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))), s, k, exp.keep(y, at, Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))})), s, k, h))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      exp.keep(x, at, Test.after(o, y, at, Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)), s, k, test.after(o, y, at, Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), s, k, Boo.or.r(N.Code.has(Em.Exp.put(a, at, Nil{}), s, k), Bool.or(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k)), Boo.or.r(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k), h)), +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.q1{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.q1{}, y, at, ps), s, k, op.after(Nt.Op.q1{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.succ{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.succ{}, y, at, ps), s, k, op.after(Nt.Op.succ{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.cons{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.cons{}, y, at, ps), s, k, op.after(Nt.Op.cons{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.snoc{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.snoc{}, y, at, ps), s, k, op.after(Nt.Op.snoc{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.to_u32{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.to_u32{}, y, at, ps), s, k, op.after(Nt.Op.to_u32{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.label{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.label{}, y, at, ps), s, k, op.after(Nt.Op.label{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.build{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.build{}, y, at, ps), s, k, op.after(Nt.Op.build{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.odd{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.odd{}, y, at, ps), s, k, op.after(Nt.Op.odd{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.data{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.data{}, y, at, ps), s, k, op.after(Nt.Op.data{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.move{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.move{}, y, at, ps), s, k, op.after(Nt.Op.move{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.adr{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.adr{}, y, at, ps), s, k, op.after(Nt.Op.adr{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.fwd{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.fwd{}, y, at, ps), s, k, op.after(Nt.Op.fwd{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.u32_of_num{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.u32_of_num{}, y, at, ps), s, k, op.after(Nt.Op.u32_of_num{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.size{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.size{}, y, at, ps), s, k, op.after(Nt.Op.size{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.at{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.at{}, y, at, ps), s, k, op.after(Nt.Op.at{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.span{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.span{}, y, at, ps), s, k, op.after(Nt.Op.span{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.left{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.left{}, y, at, ps), s, k, op.after(Nt.Op.left{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.right{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.right{}, y, at, ps), s, k, op.after(Nt.Op.right{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.from{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.from{}, y, at, ps), s, k, op.after(Nt.Op.from{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.count{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.count{}, y, at, ps), s, k, op.after(Nt.Op.count{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.arr{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.arr{}, y, at, ps), s, k, op.after(Nt.Op.arr{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.num{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.num{}, y, at, ps), s, k, op.after(Nt.Op.num{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.mul{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.mul{}, y, at, ps), s, k, op.after(Nt.Op.mul{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.share{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.share{}, y, at, ps), s, k, op.after(Nt.Op.share{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.keep{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.keep{}, y, at, ps), s, k, op.after(Nt.Op.keep{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.own{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.own{}, y, at, ps), s, k, op.after(Nt.Op.own{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.fresh{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.fresh{}, y, at, ps), s, k, op.after(Nt.Op.fresh{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.add{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.add{}, y, at, ps), s, k, op.after(Nt.Op.add{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.sub{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.sub{}, y, at, ps), s, k, op.after(Nt.Op.sub{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.half{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.half{}, y, at, ps), s, k, op.after(Nt.Op.half{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.words{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.words{}, y, at, ps), s, k, op.after(Nt.Op.words{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.slot{}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.slot{}, y, at, ps), s, k, op.after(Nt.Op.slot{}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_add{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.nat_add{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.nat_add{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_sub{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.nat_sub{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.nat_sub{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mul{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.nat_mul{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.nat_mul{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_div{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.nat_div{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.nat_div{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mod{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.nat_mod{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.nat_mod{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_div{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_div{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_div{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mod{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_mod{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_mod{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_double{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.nat_double{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.nat_double{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_pred{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.nat_pred{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.nat_pred{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_add{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_add{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_add{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_sub{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_sub{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_sub{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mul{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_mul{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_mul{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_and{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_and{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_and{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_or{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_or{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_or{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_xor{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_xor{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_xor{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_not{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_not{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_not{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_inc{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_inc{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_inc{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shl{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shl{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shl{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shr{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shr{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shr{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_to_nat{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_count{+c0}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_count{c0}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_count{c0}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_from_nat{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_fit{+q8}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_u32{+q8}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.word_u32{q8}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.word_u32{q8}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_nat{+n}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.word_nat{n}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.word_nat{n}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_word{}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_word{}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_word{}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_tail{+n}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.word_tail{n}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.word_tail{n}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.f32{+n}}, +x, +y}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.f32{n}}, y, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.f32{n}}, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.num{+n}}}:
      exp.keep(x, at, Em.Eight.put(n, Em.Put.add(ps)), s, k, h)
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.ptr{+c, +d, +a, +uw5}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw5}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw5}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw5}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.ctor{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ctor{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.odd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.odd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.lab{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.lab{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.nat{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nat{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nat{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.nat{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.word{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.word{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.u32{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.u32{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.fun{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fun{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.exp{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.exp{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.none{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.hdr{+c, +f}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.fwd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fwd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.adr{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.adr{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.slot{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.arr{+c, +d, +a, +uw6}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw6}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw6}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw6}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.flat{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.raw{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.raw{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.loc{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.loc{y0}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.loc{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.loc{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.reg{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.reg{y0}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.reg{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.reg{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.load{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.load{y0, y1}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.load{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.load{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.field{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.field{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.field{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.field{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.byte{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.byte{y0, y1}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.byte{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.byte{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.op{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.op{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.op{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.op{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.if{+y0, +y1, +y2, +y3, +y4}}:
      exp.keep(x, at, Op.after(Nt.Op.plus{}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps), s, k, op.after(Nt.Op.plus{}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.if{y0, y1, y2, y3, y4}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.num{+n}}}:
      exp.keep(x, at, Em.Eight.put(n, Em.Put.sub(ps)), s, k, h)
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.ptr{+c, +d, +a, +uw7}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw7}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw7}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw7}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.ctor{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ctor{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.odd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.odd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.lab{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.lab{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.nat{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nat{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nat{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.nat{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.word{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.word{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.u32{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.u32{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.fun{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fun{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.exp{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.exp{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.none{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.hdr{+c, +f}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.fwd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fwd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.adr{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.adr{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.slot{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.arr{+c, +d, +a, +uw8}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw8}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw8}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw8}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.flat{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.raw{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.raw{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.loc{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.loc{y0}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.loc{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.loc{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.reg{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.reg{y0}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.reg{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.reg{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.load{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.load{y0, y1}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.load{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.load{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.field{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.field{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.field{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.field{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.byte{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.byte{y0, y1}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.byte{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.byte{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.op{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.op{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.op{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.op{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.if{+y0, +y1, +y2, +y3, +y4}}:
      exp.keep(x, at, Op.after(Nt.Op.minus{}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps), s, k, op.after(Nt.Op.minus{}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.if{y0, y1, y2, y3, y4}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.nat{+n}}}:
      exp.keep(x, at, Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shl32{}, U32.from_nat(n), ps), s, k, shift.keep(Nat.is_lt(n, 32n), Em.Opcode.shl32{}, U32.from_nat(n), ps, s, k, h))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.ptr{+c, +d, +a, +uw9}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw9}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw9}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw9}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.ctor{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ctor{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.odd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.odd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.lab{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.lab{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.word{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.word{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.u32{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.u32{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.fun{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fun{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.exp{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.exp{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.none{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.hdr{+c, +f}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.fwd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fwd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.adr{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.adr{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.num{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.num{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.num{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.num{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.slot{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.arr{+c, +d, +a, +uw10}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw10}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw10}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw10}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.flat{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.raw{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.raw{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.loc{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.loc{y0}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.loc{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.loc{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.reg{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.reg{y0}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.reg{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.reg{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.load{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.load{y0, y1}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.load{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.load{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.field{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.field{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.field{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.field{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.byte{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.byte{y0, y1}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.byte{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.byte{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.op{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.op{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.op{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.op{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.if{+y0, +y1, +y2, +y3, +y4}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.if{y0, y1, y2, y3, y4}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.nat{+n}}}:
      exp.keep(x, at, Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shr32{}, U32.from_nat(n), ps), s, k, shift.keep(Nat.is_lt(n, 32n), Em.Opcode.shr32{}, U32.from_nat(n), ps, s, k, h))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.ptr{+c, +d, +a, +uw11}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw11}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw11}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ptr{c, d, a, uw11}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.ctor{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.ctor{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.odd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.odd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.lab{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.lab{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.word{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.word{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.u32{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.u32{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.fun{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fun{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.exp{+f}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.exp{f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.none{}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.hdr{+c, +f}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.fwd{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.fwd{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.adr{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.adr{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.num{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.num{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.num{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.num{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.slot{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.arr{+c, +d, +a, +uw12}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw12}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw12}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.arr{c, d, a, uw12}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.flat{+c, +d}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.raw{+c}}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.imm{Nt.Wd.raw{c}}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.loc{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.loc{y0}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.loc{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.loc{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.reg{+y0}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.reg{y0}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.reg{y0}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.reg{y0}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.load{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.load{y0, y1}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.load{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.load{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.field{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.field{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.field{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.field{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.byte{+y0, +y1}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.byte{y0, y1}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.byte{y0, y1}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.byte{y0, y1}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.op{+y0, +y1, +y2}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.op{y0, y1, y2}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.op{y0, y1, y2}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.op{y0, y1, y2}, at, qs, s, k, q)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.if{+y0, +y1, +y2, +y3, +y4}}:
      exp.keep(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps), s, k, op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps, s, k, h, +qs => q => exp.keep(Nt.Exp.if{y0, y1, y2, y3, y4}, at, qs, s, k, q)))

def exp.has(e: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exp.has(e, s, k))) -> N.Has(Em.Exp.put(e, at, ps), s, k):
  match e:
    case Nt.Exp.imm{+w}:
      wd.has(w, ps, s, k, g)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      exp.keep(x, at, Test.after(o, y, at, Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)), s, k, test.after(o, y, at, Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), s, k, Boo.or.map(Fun.Exp.has(a, s, k), Fun.Exp.has(b, s, k), N.Code.has(Em.Exp.put(a, at, Nil{}), s, k), Bool.or(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k)), g, q => exp.has(a, at, Nil{}, s, k, q), q => Boo.or.l(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k), exp.has(b, at, Nil{}, s, k, q))), +qs => q => exp.keep(y, at, qs, s, k, q)))
    case Nt.Exp.loc{+y0}:
      K.ff(N.Has(Em.Exp.put(Nt.Exp.loc{y0}, at, ps), s, k), g)
    case Nt.Exp.reg{+y0}:
      K.ff(N.Has(Em.Exp.put(Nt.Exp.reg{y0}, at, ps), s, k), g)
    case Nt.Exp.load{+y0, +y1}:
      K.ff(N.Has(Em.Exp.put(Nt.Exp.load{y0, y1}, at, ps), s, k), g)
    case Nt.Exp.field{+y0, +y1, +y2}:
      K.ff(N.Has(Em.Exp.put(Nt.Exp.field{y0, y1, y2}, at, ps), s, k), g)
    case Nt.Exp.byte{+y0, +y1}:
      K.ff(N.Has(Em.Exp.put(Nt.Exp.byte{y0, y1}, at, ps), s, k), g)
    case Nt.Exp.op{+y0, +y1, +y2}:
      K.ff(N.Has(Em.Exp.put(Nt.Exp.op{y0, y1, y2}, at, ps), s, k), g)

def puts.keep(es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Exp.puts(es, at, ps), s, k):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      exp.keep(e, at, Em.Exp.puts(rest, at, ps), s, k, puts.keep(rest, at, ps, s, k, h))

def puts.has(es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Exp.puts(es, at, ps), s, k):
  match es:
    case Nil{}:
      K.ff(N.Has(ps, s, k), g)
    case Con{+e, +rest}:
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), N.Has(Em.Exp.put(e, at, Em.Exp.puts(rest, at, ps)), s, k), g, q => exp.has(e, at, Em.Exp.puts(rest, at, ps), s, k, q), q => exp.keep(e, at, Em.Exp.puts(rest, at, ps), s, k, puts.has(rest, at, ps, s, k, q)))

def test.keep(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Test.put(o, x, y, at, ps), s, k):
  exp.keep(x, at, Test.after(o, y, at, ps), s, k, test.after(o, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))

def test.has(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exp.has(x, s, k))) -> N.Has(Em.Test.put(o, x, y, at, ps), s, k):
  exp.has(x, at, Test.after(o, y, at, ps), s, k, g)

# Cells
# -----

def flags.keep(es: List<&2, Nt.Exp>, +a: U32, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Flags.put(es, a, i, ps), s, k):
  match es:
    case Nil{}:
      h
    case Con{Nt.Exp.imm{_}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Con{Nt.Exp.loc{_}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Con{Nt.Exp.reg{_}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Con{Nt.Exp.load{_, _}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Con{Nt.Exp.field{_, _, _}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Con{Nt.Exp.byte{_, _}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Con{Nt.Exp.op{_, _, _}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Con{Nt.Exp.if{_, _, _, _, _}, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)

def flags_of.keep(t: Nt.Cell, es: List<&2, Nt.Exp>, +a: U32, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Flags.of(t, es, a, i, ps), s, k):
  match t es:
    case Nt.Cell.ctor{_, _} +es0:
      flags.keep(es0, a, i, ps, s, k, h)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}:
      h
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, +rest}:
      flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Nt.Cell.pair{Bk.Quan.Q1{}} +es0:
      flags.keep(es0, a, i, ps, s, k, h)
    case Nt.Cell.pair{Bk.Quan.Q2{}} +es0:
      flags.keep(es0, a, i, ps, s, k, h)
    case Nt.Cell.con{} +es0:
      flags.keep(es0, a, i, ps, s, k, h)
    case Nt.Cell.fun{} +es0:
      flags.keep(es0, a, i, ps, s, k, h)
    case Nt.Cell.exp{} +es0:
      flags.keep(es0, a, i, ps, s, k, h)
    case Nt.Cell.frame{} +es0:
      flags.keep(es0, a, i, ps, s, k, h)

def new.keep(kn: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +a: U32, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.New.put(kn, t, es, a, i, ps), s, k):
  match kn:
    case Em.Known.no{}:
      ptr.keep(t, False{}, True{}, i, Em.Put.add(ps), s, k, h)
    case Em.Known.yes{}:
      ptr.keep(t, True{}, True{}, i, Em.Put.add(ps), s, k, h)
    case Em.Known.part{}:
      ptr.keep(t, False{}, True{}, i, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, a, i, Em.Put.or(ps)))), s, k, flags_of.keep(t, es, a, i, Em.Put.or(ps), s, k, h))

def args.keep(es: List<&2, Nt.Exp>, +a: U32, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Args.put(es, a, at, ps), s, k):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      exp.keep(e, at, Em.Args.put(rest, a, at, ps), s, k, args.keep(rest, a, at, ps, s, k, h))

def args.has(es: List<&2, Nt.Exp>, +a: U32, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Args.put(es, a, at, ps), s, k):
  match es:
    case Nil{}:
      K.ff(N.Has(ps, s, k), g)
    case Con{+e, +rest}:
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), N.Has(Em.Args.put(Con{e, rest}, a, at, ps), s, k), g, q => exp.has(e, at, Em.Args.put(rest, a, at, ps), s, k, q), q => exp.keep(e, at, Em.Args.put(rest, a, at, ps), s, k, args.has(rest, a, at, ps, s, k, q)))

def stores.keep(es: List<&2, Nt.Exp>, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Stores.put(es, i, ps), s, k):
  match es:
    case Nil{}:
      h
    case Con{_, +rest}:
      stores.keep(rest, U32.add(i, 8), Con{Em.Instr.store{i}, ps}, s, k, h)

# the code makes cells: it keeps the register hp in a local
def Hp.is_local(hp: Em.Hp) -> Bool:
  match hp:
    case Em.Hp.local{_, _}:
      True{}
    case Em.Hp.global{}:
      False{}

def cell.keep(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Cell.put.of(hp, t, es, at, ps), s, k):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{+a, +i}:
      args.keep(es, a, at, Em.Stores.put(es, i, Em.New.put(Em.Cell.seen(t, es), t, es, a, i, ps)), s, k, stores.keep(es, i, Em.New.put(Em.Cell.seen(t, es), t, es, a, i, ps), s, k, new.keep(Em.Cell.seen(t, es), t, es, a, i, ps, s, k, h)))

def cell.has(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), l: Boo.True(Hp.is_local(hp)), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Cell.put.of(hp, t, es, at, ps), s, k):
  match hp:
    case Em.Hp.global{}:
      K.ff(N.Has(Em.Cell.put.of(Em.Hp.global{}, t, es, at, ps), s, k), l)
    case Em.Hp.local{+a, +i}:
      args.has(es, a, at, Em.Stores.put(es, i, Em.New.put(Em.Cell.seen(t, es), t, es, a, i, ps)), s, k, g)

# Calls
# -----

def save.if.keep(zero: Bool, +j: U32, +n: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.save.if(zero, j, n, ps), s, k):
  match zero:
    case True{}:
      h
    case False{}:
      h

def save.keep(hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.save(hp, ps), s, k):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{+j, +n}:
      save.if.keep(U32.is_zero(n), j, n, ps, s, k, h)

def load.keep(hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.load(hp, ps), s, k):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{_, _}:
      h

def call.keep(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Call.put(u, es, at, ps), s, k):
  save.keep(Em.At.hp(at), Em.Exp.puts(es, at, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), ps)}), s, k, puts.keep(es, at, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), ps)}, s, k, load.keep(Em.At.hp(at), ps, s, k, h)))

def call.has(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Call.put(u, es, at, ps), s, k):
  save.keep(Em.At.hp(at), Em.Exp.puts(es, at, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), ps)}), s, k, puts.has(es, at, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), ps)}, s, k, g))

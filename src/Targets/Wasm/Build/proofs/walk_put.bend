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

def has.eq(-a: N.Is(), -b: N.Is(), +s: Nt.Side, +k: Fun.Name(), e: {a == b : N.Is()}, h: N.Has(b, s, k)) -> N.Has(a, s, k):
  (%Equal.sym(N.Is(), a, b, e) : N.Has(_, s, k); h)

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

def u.keep(u: Bool, -f: Bool -> N.Is(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), e0: {N.Code.has(f(False{}), s, k) == N.Code.has(ps, s, k) : Bool}, e1: {N.Code.has(f(True{}), s, k) == N.Code.has(ps, s, k) : Bool}, h: N.Has(ps, s, k)) -> N.Has(f(u), s, k):
  match u:
    case False{}:
      Equal.trans(Bool, N.Code.has(f(False{}), s, k), N.Code.has(ps, s, k), True{}, e0, h)
    case True{}:
      Equal.trans(Bool, N.Code.has(f(True{}), s, k), N.Code.has(ps, s, k), True{}, e1, h)

def ptr.keep(t: Nt.Cell, +d: Bool, u: Bool, +a: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Ptr.put(t, d, u, a, ps), s, k):
  match t:
    case Nt.Cell.ctor{+x, +y}:
      u.keep(u, b => Em.Ptr.put(Nt.Cell.ctor{x, y}, d, b, a, ps), ps, s, k, {==}, {==}, h)
    case Nt.Cell.pair{+q}:
      u.keep(u, b => Em.Ptr.put(Nt.Cell.pair{q}, d, b, a, ps), ps, s, k, {==}, {==}, h)
    case Nt.Cell.con{}:
      u.keep(u, b => Em.Ptr.put(Nt.Cell.con{}, d, b, a, ps), ps, s, k, {==}, {==}, h)
    case Nt.Cell.fun{}:
      u.keep(u, b => Em.Ptr.put(Nt.Cell.fun{}, d, b, a, ps), ps, s, k, {==}, {==}, h)
    case Nt.Cell.exp{}:
      u.keep(u, b => Em.Ptr.put(Nt.Cell.exp{}, d, b, a, ps), ps, s, k, {==}, {==}, h)
    case Nt.Cell.frame{}:
      u.keep(u, b => Em.Ptr.put(Nt.Cell.frame{}, d, b, a, ps), ps, s, k, {==}, {==}, h)

def wd.keep(w: Nt.Wd, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Wd.put(w, ps), s, k):
  match w:
    case Nt.Wd.ptr{+c, +d, +a, +uw1}:
      ptr.keep(c, d, uw1, Em.Eight(a), ps, s, k, h)
    case Nt.Wd.ctor{_}:
      h
    case Nt.Wd.odd{_}:
      h
    case Nt.Wd.lab{_}:
      h
    case Nt.Wd.rfl{}:
      h
    case Nt.Wd.opq{}:
      h
    case Nt.Wd.nil{}:
      h
    case Nt.Wd.nat{_}:
      h
    case Nt.Wd.word{_, _}:
      h
    case Nt.Wd.u32{_}:
      h
    case Nt.Wd.fun{+f}:
      ref.keep(Em.Hi(Em.Kind.fun(), 0), f, ps, s, k, h)
    case Nt.Wd.exp{+f}:
      ref.keep(Em.Hi(Em.Kind.exp(), 0), f, ps, s, k, h)
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{+c, +f}:
      ref.keep(Em.Hi(Em.Kind.hdr(c), 0), f, ps, s, k, h)
    case Nt.Wd.fwd{_}:
      h
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h
    case Nt.Wd.arr{_, _, _, uw2}:
      match uw2:
        case False{}:
          h
        case True{}:
          h
    case Nt.Wd.flat{_, _}:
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

def rel.keep(r: Nt.Rel, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Rel.fin(r, ps), s, k):
  match r:
    case Nt.Rel.eq{}:
      h
    case Nt.Rel.lt{}:
      h
    case Nt.Rel.bit{}:
      h

def second.keep(two: Bool, -y: N.Is() -> N.Is(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k), f: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(y(qs), s, k)) -> N.Has(Em.Second.put(two, y, ps), s, k):
  match two:
    case True{}:
      f(ps, h)
    case False{}:
      h

def Test.after(+o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: N.Is()) -> N.Is():
  Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))

def test.after(o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k), f: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Test.after(o, y, at, ps), s, k):
  match o:
    case Nt.Test.eq{}:
      f(Em.Test.fin(Nt.Test.eq{}, Em.At.tmp(at), ps), h)
    case Nt.Test.lt{}:
      f(Em.Test.fin(Nt.Test.lt{}, Em.At.tmp(at), ps), h)
    case Nt.Test.is_ctor{}:
      h
    case Nt.Test.ctor{+j}:
      ctor.keep(Nt.Special.of(j), j, Em.At.tmp(at), ps, s, k, h)
    case Nt.Test.count{+j, +n}:
      fields.keep(Nt.Special.of(j), n, Em.At.tmp(at), ps, s, k, h)
    case Nt.Test.exact{+j, +n}:
      exact.keep(Nt.Special.of(j), j, n, Em.At.tmp(at), ps, s, k, h)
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
      f(Em.Test.fin(Nt.Test.same{}, Em.At.tmp(at), ps), h)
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
      f(Em.Test.fin(Nt.Test.bits{}, Em.At.tmp(at), ps), h)
    case Nt.Test.num{_}:
      h
    case Nt.Test.rel{+r}:
      second.keep(Em.Test.is_two(Nt.Test.rel{r}), qs => Em.Exp.put(y, at, qs), Em.Test.fin(Nt.Test.rel{r}, Em.At.tmp(at), ps), s, k, rel.keep(r, ps, s, k, h), f)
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

def Op.after(+o: Nt.Op, +y: Nt.Exp, +at: Em.At, +ps: N.Is()) -> N.Is():
  Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

def shift.keep(ok: Bool, +o: Em.Opcode, +n: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Shift.by(ok, o, n, ps), s, k):
  match ok:
    case True{}:
      h
    case False{}:
      h

type Op4 is Data:
  Op4.plus{}
  Op4.minus{}
  Op4.shl{}
  Op4.shr{}

def Op4.op(o: Op4) -> Nt.Op:
  match o:
    case Op4.plus{}:
      Nt.Op.plus{}
    case Op4.minus{}:
      Nt.Op.minus{}
    case Op4.shl{}:
      Nt.Op.prim{Nt.Prim.u32_shln{}}
    case Op4.shr{}:
      Nt.Op.prim{Nt.Prim.u32_shrn{}}

def op4.other(o: Op4, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(),
  e1: {Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, y}, at, ps) == Em.Exp.put(x, at, Op.after(Nt.Op.plus{}, y, at, ps)) : N.Is()},
  e2: {Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, y}, at, ps) == Em.Exp.put(x, at, Op.after(Nt.Op.minus{}, y, at, ps)) : N.Is()},
  e3: {Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y}, at, ps) == Em.Exp.put(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, y, at, ps)) : N.Is()},
  e4: {Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y}, at, ps) == Em.Exp.put(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, y, at, ps)) : N.Is()},
  h: N.Has(ps, s, k),
  fx: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(x, at, qs), s, k),
  fy: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Em.Exp.put(Nt.Exp.op{Op4.op(o), x, y}, at, ps), s, k):
  match o:
    case Op4.plus{}:
      has.eq(Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, y}, at, ps), Em.Exp.put(x, at, Op.after(Nt.Op.plus{}, y, at, ps)), s, k, e1, fx(Op.after(Nt.Op.plus{}, y, at, ps), fy(Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), h)))
    case Op4.minus{}:
      has.eq(Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, y}, at, ps), Em.Exp.put(x, at, Op.after(Nt.Op.minus{}, y, at, ps)), s, k, e2, fx(Op.after(Nt.Op.minus{}, y, at, ps), fy(Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), h)))
    case Op4.shl{}:
      has.eq(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y}, at, ps), Em.Exp.put(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, y, at, ps)), s, k, e3, fx(Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), h)))
    case Op4.shr{}:
      has.eq(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y}, at, ps), Em.Exp.put(x, at, Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, y, at, ps)), s, k, e4, fx(Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), h)))

def op4.keep(y: Nt.Exp, o: Op4, +x: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k),
  fx: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(x, at, qs), s, k),
  fy: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Em.Exp.put(Nt.Exp.op{Op4.op(o), x, y}, at, ps), s, k):
  match y:
    case Nt.Exp.imm{Nt.Wd.num{+n}}:
      match o:
        case Op4.plus{}:
          fx(Em.Eight.put(n, Em.Put.add(ps)), h)
        case Op4.minus{}:
          fx(Em.Eight.put(n, Em.Put.sub(ps)), h)
        case Op4.shl{}:
          fx(Op.after(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.num{n}}, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), h))
        case Op4.shr{}:
          fx(Op.after(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.num{n}}, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), h))
    case Nt.Exp.imm{Nt.Wd.nat{+n}}:
      match o:
        case Op4.plus{}:
          fx(Op.after(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nat{n}}, at, ps), fy(Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), h))
        case Op4.minus{}:
          fx(Op.after(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nat{n}}, at, ps), fy(Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), h))
        case Op4.shl{}:
          fx(Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shl32{}, U32.from_nat(n), ps), shift.keep(Nat.is_lt(n, 32n), Em.Opcode.shl32{}, U32.from_nat(n), ps, s, k, h))
        case Op4.shr{}:
          fx(Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shr32{}, U32.from_nat(n), ps), shift.keep(Nat.is_lt(n, 32n), Em.Opcode.shr32{}, U32.from_nat(n), ps, s, k, h))
    case Nt.Exp.imm{Nt.Wd.ptr{+c, +d, +a, +u}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.ptr{c, d, a, u}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.ctor{+c}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.ctor{c}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.odd{+c}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.odd{c}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.lab{+c}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.lab{c}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.word{+c, +d}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.word{c, d}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.u32{+c}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.u32{c}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.fun{+f}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.fun{f}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.exp{+f}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.exp{f}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.none{}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.hdr{+c, +f}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.hdr{c, f}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.fwd{+c}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.fwd{c}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.adr{+c}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.adr{c}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.slot{+c, +d}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.slot{c, d}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.arr{+c, +d, +a, +u}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.arr{c, d, a, u}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.flat{+c, +d}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.flat{c, d}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.imm{Nt.Wd.raw{+c}}:
      op4.other(o, x, Nt.Exp.imm{Nt.Wd.raw{c}}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.loc{+y0}:
      op4.other(o, x, Nt.Exp.loc{y0}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.reg{+y0}:
      op4.other(o, x, Nt.Exp.reg{y0}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.load{+y0, +y1}:
      op4.other(o, x, Nt.Exp.load{y0, y1}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.field{+y0, +y1, +y2}:
      op4.other(o, x, Nt.Exp.field{y0, y1, y2}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.byte{+y0, +y1}:
      op4.other(o, x, Nt.Exp.byte{y0, y1}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.op{+y0, +y1, +y2}:
      op4.other(o, x, Nt.Exp.op{y0, y1, y2}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)
    case Nt.Exp.if{+y0, +y1, +y2, +y3, +y4}:
      op4.other(o, x, Nt.Exp.if{y0, y1, y2, y3, y4}, at, ps, s, k, {==}, {==}, {==}, {==}, h, fx, fy)

def prim.step(p: Nt.Prim, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k),
  fx: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(x, at, qs), s, k),
  fy: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{p}, x, y}, at, ps), s, k):
  match p:
    case Nt.Prim.nat_add{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.nat_add{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.nat_sub{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.nat_sub{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.nat_mul{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.nat_mul{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.nat_div{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.nat_div{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.nat_mod{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.nat_mod{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_div{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_div{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_mod{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_mod{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.nat_double{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.nat_double{}}, y, at, ps), h)
    case Nt.Prim.nat_pred{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.nat_pred{}}, y, at, ps), h)
    case Nt.Prim.u32_add{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_add{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_sub{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_sub{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_mul{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_mul{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_and{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_and{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_or{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_or{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_xor{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_xor{}}, y, at, ps), fy(Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Em.At.tmp(at), ps), h))
    case Nt.Prim.u32_not{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_not{}}, y, at, ps), h)
    case Nt.Prim.u32_inc{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_inc{}}, y, at, ps), h)
    case Nt.Prim.u32_shl{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_shl{}}, y, at, ps), h)
    case Nt.Prim.u32_shr{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_shr{}}, y, at, ps), h)
    case Nt.Prim.u32_shln{}:
      op4.keep(y, Op4.shl{}, x, at, ps, s, k, h, fx, fy)
    case Nt.Prim.u32_shrn{}:
      op4.keep(y, Op4.shr{}, x, at, ps, s, k, h, fx, fy)
    case Nt.Prim.u32_to_nat{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, y, at, ps), h)
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}, y, at, ps), h)
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}, y, at, ps), h)
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.log{}}}, y, at, ps), h)
    case Nt.Prim.u32_from_nat{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, y, at, ps), h)
    case Nt.Prim.u32_fit{+q8}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, y, at, ps), h)
    case Nt.Prim.word_u32{+q8}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.word_u32{q8}}, y, at, ps), h)
    case Nt.Prim.word_nat{+n}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.word_nat{n}}, y, at, ps), h)
    case Nt.Prim.f32{+n}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.f32{n}}, y, at, ps), second.keep(Em.Op.is_two(Nt.Op.prim{Nt.Prim.f32{n}}), qs => Em.Exp.put(y, at, qs), Em.Op.fin(Nt.Op.prim{Nt.Prim.f32{n}}, Em.At.tmp(at), ps), s, k, h, fy))
    case Nt.Prim.u32_word{}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.u32_word{}}, y, at, ps), h)
    case Nt.Prim.word_tail{+n}:
      fx(Op.after(Nt.Op.prim{Nt.Prim.word_tail{n}}, y, at, ps), h)

def op.step(o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k),
  fx: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(x, at, qs), s, k),
  fy: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), s, k):
  match o:
    case Nt.Op.q1{}:
      fx(Op.after(Nt.Op.q1{}, y, at, ps), h)
    case Nt.Op.succ{}:
      fx(Op.after(Nt.Op.succ{}, y, at, ps), h)
    case Nt.Op.cons{}:
      fx(Op.after(Nt.Op.cons{}, y, at, ps), fy(Em.Op.fin(Nt.Op.cons{}, Em.At.tmp(at), ps), h))
    case Nt.Op.snoc{}:
      fx(Op.after(Nt.Op.snoc{}, y, at, ps), fy(Em.Op.fin(Nt.Op.snoc{}, Em.At.tmp(at), ps), h))
    case Nt.Op.to_u32{}:
      fx(Op.after(Nt.Op.to_u32{}, y, at, ps), h)
    case Nt.Op.label{}:
      fx(Op.after(Nt.Op.label{}, y, at, ps), h)
    case Nt.Op.build{}:
      fx(Op.after(Nt.Op.build{}, y, at, ps), fy(Em.Op.fin(Nt.Op.build{}, Em.At.tmp(at), ps), h))
    case Nt.Op.odd{}:
      fx(Op.after(Nt.Op.odd{}, y, at, ps), h)
    case Nt.Op.data{}:
      fx(Op.after(Nt.Op.data{}, y, at, ps), h)
    case Nt.Op.move{}:
      fx(Op.after(Nt.Op.move{}, y, at, ps), fy(Em.Op.fin(Nt.Op.move{}, Em.At.tmp(at), ps), h))
    case Nt.Op.adr{}:
      fx(Op.after(Nt.Op.adr{}, y, at, ps), h)
    case Nt.Op.fwd{}:
      fx(Op.after(Nt.Op.fwd{}, y, at, ps), h)
    case Nt.Op.u32_of_num{}:
      fx(Op.after(Nt.Op.u32_of_num{}, y, at, ps), h)
    case Nt.Op.size{}:
      fx(Op.after(Nt.Op.size{}, y, at, ps), fy(Em.Op.fin(Nt.Op.size{}, Em.At.tmp(at), ps), h))
    case Nt.Op.plus{}:
      op4.keep(y, Op4.plus{}, x, at, ps, s, k, h, fx, fy)
    case Nt.Op.minus{}:
      op4.keep(y, Op4.minus{}, x, at, ps, s, k, h, fx, fy)
    case Nt.Op.at{}:
      fx(Op.after(Nt.Op.at{}, y, at, ps), fy(Em.Op.fin(Nt.Op.at{}, Em.At.tmp(at), ps), h))
    case Nt.Op.span{}:
      fx(Op.after(Nt.Op.span{}, y, at, ps), fy(Em.Op.fin(Nt.Op.span{}, Em.At.tmp(at), ps), h))
    case Nt.Op.add{}:
      fx(Op.after(Nt.Op.add{}, y, at, ps), fy(Em.Op.fin(Nt.Op.add{}, Em.At.tmp(at), ps), h))
    case Nt.Op.sub{}:
      fx(Op.after(Nt.Op.sub{}, y, at, ps), fy(Em.Op.fin(Nt.Op.sub{}, Em.At.tmp(at), ps), h))
    case Nt.Op.half{}:
      fx(Op.after(Nt.Op.half{}, y, at, ps), h)
    case Nt.Op.words{}:
      fx(Op.after(Nt.Op.words{}, y, at, ps), h)
    case Nt.Op.slot{}:
      fx(Op.after(Nt.Op.slot{}, y, at, ps), fy(Em.Op.fin(Nt.Op.slot{}, Em.At.tmp(at), ps), h))
    case Nt.Op.prim{p}:
      prim.step(p, x, y, at, ps, s, k, h, fx, fy)
    case Nt.Op.left{}:
      fx(Op.after(Nt.Op.left{}, y, at, ps), h)
    case Nt.Op.right{}:
      fx(Op.after(Nt.Op.right{}, y, at, ps), h)
    case Nt.Op.from{}:
      fx(Op.after(Nt.Op.from{}, y, at, ps), h)
    case Nt.Op.count{}:
      fx(Op.after(Nt.Op.count{}, y, at, ps), h)
    case Nt.Op.arr{}:
      fx(Op.after(Nt.Op.arr{}, y, at, ps), fy(Em.Op.fin(Nt.Op.arr{}, Em.At.tmp(at), ps), h))
    case Nt.Op.num{}:
      fx(Op.after(Nt.Op.num{}, y, at, ps), h)
    case Nt.Op.mul{}:
      fx(Op.after(Nt.Op.mul{}, y, at, ps), fy(Em.Op.fin(Nt.Op.mul{}, Em.At.tmp(at), ps), h))
    case Nt.Op.share{}:
      fx(Op.after(Nt.Op.share{}, y, at, ps), h)
    case Nt.Op.keep{}:
      fx(Op.after(Nt.Op.keep{}, y, at, ps), fy(Em.Op.fin(Nt.Op.keep{}, Em.At.tmp(at), ps), h))
    case Nt.Op.own{}:
      fx(Op.after(Nt.Op.own{}, y, at, ps), fy(Em.Op.fin(Nt.Op.own{}, Em.At.tmp(at), ps), h))
    case Nt.Op.fresh{}:
      fx(Op.after(Nt.Op.fresh{}, y, at, ps), h)

# Expressions
# -----------

def more.if.keep(zero: Bool, +n: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Put.more.if(zero, n, ps), s, k):
  match zero:
    case True{}:
      h
    case False{}:
      h

def hp.keep(hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.get(hp, ps), s, k):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{_, +n}:
      more.if.keep(U32.is_zero(n), n, ps, s, k, h)

def reg.keep(i: Nat, +hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Reg.put(i, hp, ps), s, k):
  match i:
    case 0n:
      hp.keep(hp, ps, s, k, h)
    case 1n+_:
      h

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
    case Nt.Exp.op{+o, +x, +y}:
      op.step(o, x, y, at, ps, s, k, h, +qs => q => exp.keep(x, at, qs, s, k, q), +qs => q => exp.keep(y, at, qs, s, k, q))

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

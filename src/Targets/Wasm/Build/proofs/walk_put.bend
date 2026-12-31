# Build: Emit writes each name
# ============================
#
# Each function of Emit puts some code before a code ps. What ps names is still named
# (..keep), and so is what its own words name (..has).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../Link/proofs/op_put.bend as OpPut
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_names.bend as N
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/nums.bend as Nu

def has.eq(-a: N.Is(), -b: N.Is(), +s: Nt.Side, +k: Fun.Name(), e: {a == b : N.Is()}, h: N.Has(b, s, k)) -> N.Has(a, s, k):
  (%Equal.sym(N.Is(), a, b, e) : N.Has(_, s, k); h)

def bool.keep(b: Bool, -f: Bool -> N.Is(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(),
  e0: {N.Code.has(f(False{}), s, k) == N.Code.has(ps, s, k) : Bool},
  e1: {N.Code.has(f(True{}), s, k) == N.Code.has(ps, s, k) : Bool}, h: N.Has(ps, s, k)) -> N.Has(f(b), s, k):
  match b:
    case False{}: Equal.trans(Bool, N.Code.has(f(False{}), s, k), N.Code.has(ps, s, k), True{}, e0, h)
    case True{}: Equal.trans(Bool, N.Code.has(f(True{}), s, k), N.Code.has(ps, s, k), True{}, e1, h)

# Words
# -----

def ref.keep(+hi: U32, f: Nt.Fn, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Ref.put(hi, f, ps), s, k):
  match f:
    case Nt.Fn.def{+t, +j, +u}: Boo.or.r(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), N.Code.has(ps, s, k), h)
    case Nt.Fn.rt{_}: h

def ref.has(+hi: U32, f: Nt.Fn, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Fn.is(f, s, k))) -> N.Has(Em.Ref.put(hi, f, ps), s, k):
  match f:
    case Nt.Fn.def{+t, +j, +u}: Boo.or.l(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), N.Code.has(ps, s, k), g)
    case Nt.Fn.rt{+u}: K.ff(N.Has(Em.Ref.put(hi, Nt.Fn.rt{u}, ps), s, k), g)

def ptr.keep(+t: Nt.Cell, +d: Bool, +u: Bool, +a: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Ptr.put(t, d, u, a, ps), s, k):
  bool.keep(u, b => Em.Ptr.put(t, d, b, a, ps), ps, s, k,
    Nv.cell.at.f(Nu.n99(), Bool, t, c => N.Code.has(Em.Ptr.put(c, d, False{}, a, ps), s, k), _ => N.Code.has(ps, s, k), _ => r => {r == N.Code.has(ps, s, k) : Bool}, _ => {==}, {==}, Unit{}),
    Nv.cell.at.f(Nu.n99(), Bool, t, c => N.Code.has(Em.Ptr.put(c, d, True{}, a, ps), s, k), _ => N.Code.has(ps, s, k), _ => r => {r == N.Code.has(ps, s, k) : Bool}, _ => {==}, {==}, Unit{}), h)

type KeepK is Data:
  KeepK.ptr{c: Nt.Cell, d: Bool, a: Nat, u: Bool}
  KeepK.ref{hi: U32, f: Nt.Fn}
  KeepK.arr{a: Nat, sz: Nat, kk: Nat, u: Bool}
  KeepK.plain{}

def KeepK.of(w: Nt.Wd) -> KeepK:
  match w:
    case Nt.Wd.ptr{c, d, a, u}: KeepK.ptr{c, d, a, u}
    case Nt.Wd.fun{f}: KeepK.ref{Em.Hi(Em.Kind.fun(), 0), f}
    case Nt.Wd.exp{f}: KeepK.ref{Em.Hi(Em.Kind.exp(), 0), f}
    case Nt.Wd.hdr{c, f}: KeepK.ref{Em.Hi(Em.Kind.hdr(c), 0), f}
    case Nt.Wd.arr{a, sz, kk, u}: KeepK.arr{a, sz, kk, u}
    case _: KeepK.plain{}

def KeepK.d(kk: KeepK, ps: N.Is(), s: Nt.Side, k: Fun.Name()) -> Bool:
  match kk:
    case KeepK.ptr{c, d, a, u}: N.Code.has(Em.Ptr.put(c, d, u, Em.Eight(a), ps), s, k)
    case KeepK.ref{hi, f}: N.Code.has(Em.Ref.put(hi, f, ps), s, k)
    case KeepK.arr{a, sz, k0, u}: N.Code.has(Em.Wd.put(Nt.Wd.arr{a, sz, k0, u}, ps), s, k)
    case KeepK.plain{}: N.Code.has(ps, s, k)

def wd.keep.by(kk: KeepK, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> {KeepK.d(kk, ps, s, k) == True{} : Bool}:
  match kk:
    case KeepK.ptr{+c, +d, +a, +u}: ptr.keep(c, d, u, Em.Eight(a), ps, s, k, h)
    case KeepK.ref{+hi, +f}: ref.keep(hi, f, ps, s, k, h)
    case KeepK.arr{+a, +sz, +k0, +u}: bool.keep(u, b => Em.Wd.put(Nt.Wd.arr{a, sz, k0, b}, ps), ps, s, k, {==}, {==}, h)
    case KeepK.plain{}: h

def wd.keep(w: Nt.Wd, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Wd.put(w, ps), s, k):
  Nv.wd.at.f(Nu.n99(), Bool, w, z => N.Code.has(Em.Wd.put(z, ps), s, k), z => KeepK.d(KeepK.of(z), ps, s, k), _ => r => {r == True{} : Bool}, z => wd.keep.by(KeepK.of(z), ps, s, k, h), {==}, Unit{})

type HasK is Data:
  HasK.ref{hi: U32, f: Nt.Fn}
  HasK.no{w: Nt.Wd}

def HasK.of(w: Nt.Wd) -> HasK:
  match w:
    case Nt.Wd.fun{f}: HasK.ref{Em.Hi(Em.Kind.fun(), 0), f}
    case Nt.Wd.exp{f}: HasK.ref{Em.Hi(Em.Kind.exp(), 0), f}
    case Nt.Wd.hdr{c, f}: HasK.ref{Em.Hi(Em.Kind.hdr(c), 0), f}
    case w0: HasK.no{w0}

def HasK.d(hk: HasK, ps: N.Is(), s: Nt.Side, k: Fun.Name()) -> Type:
  match hk:
    case HasK.ref{hi, f}: Boo.True(Fun.Fn.is(f, s, k)) -> N.Has(Em.Ref.put(hi, f, ps), s, k)
    case HasK.no{w}: Boo.True(False{}) -> N.Has(Em.Wd.put(w, ps), s, k)

def wd.has.by(hk: HasK, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name()) -> HasK.d(hk, ps, s, k):
  match hk:
    case HasK.ref{+hi, +f}: g0 => ref.has(hi, f, ps, s, k, g0)
    case HasK.no{+w}: g0 => K.ff(N.Has(Em.Wd.put(w, ps), s, k), g0)

def wd.has(w: Nt.Wd, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Wd.has(w, s, k))) -> N.Has(Em.Wd.put(w, ps), s, k):
  Nv.wd.at.f(Nu.n99(), Type, w, z => Boo.True(Fun.Wd.has(z, s, k)) -> N.Has(Em.Wd.put(z, ps), s, k), z => HasK.d(HasK.of(z), ps, s, k), _ => T => T, z => wd.has.by(HasK.of(z), ps, s, k), {==}, Unit{})(g)

# Tests
# -----

def count.keep(n: Nat, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.count(n, ps), s, k):
  match n:
    case 0n: h
    case 1n+(+p): bool.keep(Nat.is_lt(p, 15n), b => Em.Is.count.if(b, 1n+p, ps), ps, s, k, {==}, {==}, h)

def ctor.keep(sp: Nt.Special, +j: Fun.Name(), +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.ctor(sp, j, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}: h
    case Nt.Special.succ{}: h
    case Nt.Special.wnil{}: h
    case Nt.Special.wcon{}: h
    case Nt.Special.u32{}: h
    case Nt.Special.none{}: h

def fields.if.keep(same: Bool, +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.fields.if(same, n, t, ps), s, k):
  match same:
    case True{}: count.keep(n, Em.Put.either(ps), s, k, h)
    case False{}: count.keep(n, Em.Put.both(ps), s, k, h)

def fields.keep(sp: Nt.Special, +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.fields(sp, n, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}: fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), n, t, ps, s, k, h)
    case Nt.Special.succ{}: fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), n, t, ps, s, k, h)
    case Nt.Special.wnil{}: fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), n, t, ps, s, k, h)
    case Nt.Special.wcon{}: fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), n, t, ps, s, k, h)
    case Nt.Special.u32{}: fields.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), n, t, ps, s, k, h)
    case Nt.Special.none{}: count.keep(n, ps, s, k, h)

def is_cell.keep(n: Nat, +j: Fun.Name(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.cell(n, j, ps), s, k):
  match n:
    case 0n: h
    case 1n+(+p): bool.keep(Nat.is_lt(p, 15n), b => Em.Is.cell.if(b, 1n+p, j, ps), ps, s, k, {==}, {==}, h)

def exact.if.keep(same: Bool, +sp: Nt.Special, +j: Fun.Name(), +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.exact.if(same, sp, j, n, t, ps), s, k):
  match same:
    case True{}: ctor.keep(sp, j, t, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, j, Em.Put.either(Em.Put.both(ps)))))), s, k, is_cell.keep(n, j, Em.Put.either(Em.Put.both(ps)), s, k, h))
    case False{}: is_cell.keep(n, j, ps, s, k, h)

def exact.keep(sp: Nt.Special, +j: Fun.Name(), +n: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Is.exact(sp, j, n, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}: exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), Nt.Special.zero{}, j, n, t, ps, s, k, h)
    case Nt.Special.succ{}: exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), Nt.Special.succ{}, j, n, t, ps, s, k, h)
    case Nt.Special.wnil{}: exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), Nt.Special.wnil{}, j, n, t, ps, s, k, h)
    case Nt.Special.wcon{}: exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), Nt.Special.wcon{}, j, n, t, ps, s, k, h)
    case Nt.Special.u32{}: exact.if.keep(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), Nt.Special.u32{}, j, n, t, ps, s, k, h)
    case Nt.Special.none{}: is_cell.keep(n, j, ps, s, k, h)

def field.keep(sp: Nt.Special, +i: Nat, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Field.put(sp, i, t, ps), s, k):
  match sp:
    case Nt.Special.zero{}: Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.zero{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.succ{}: Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.succ{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.wnil{}: Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.wnil{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.wcon{}: Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.wcon{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.u32{}: Boo.or.r(N.Code.has(Em.Special.field(Nt.Special.u32{}, i, t, Nil{}), s, k), N.Code.has(ps, s, k), h)
    case Nt.Special.none{}: h

def rel.keep(r: Nt.Rel, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Rel.fin(r, ps), s, k):
  match r:
    case Nt.Rel.eq{}: h
    case Nt.Rel.lt{}: h
    case Nt.Rel.bit{}: h

def second.keep(two: Bool, -y: N.Is() -> N.Is(), +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k), f: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(y(qs), s, k)) -> N.Has(Em.Second.put(two, y, ps), s, k):
  match two:
    case True{}: f(ps, h)
    case False{}: h

def Test.after(+o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: N.Is()) -> N.Is():
  Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))

def test.mid.keep(o: Nt.Test, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Test.mid(o, t, ps), s, k):
  Nv.test.at.f(Nu.n99(), Bool, o, q => N.Code.has(Em.Test.mid(q, t, ps), s, k), _ => N.Code.has(ps, s, k), _ => r => {r == True{} : Bool}, _ => h, {==}, Unit{})

type TFinK is Data:
  TFinK.ctor{j: Fun.Name()}
  TFinK.count{j: Fun.Name(), n: Nat}
  TFinK.exact{j: Fun.Name(), n: Nat}
  TFinK.rel{r: Nt.Rel}
  TFinK.plain{}

def TFinK.of(o: Nt.Test) -> TFinK:
  match o:
    case Nt.Test.ctor{j}: TFinK.ctor{j}
    case Nt.Test.count{j, n}: TFinK.count{j, n}
    case Nt.Test.exact{j, n}: TFinK.exact{j, n}
    case Nt.Test.rel{r}: TFinK.rel{r}
    case _: TFinK.plain{}

def TFinK.d(tk: TFinK, t: U32, ps: N.Is(), s: Nt.Side, k: Fun.Name()) -> Bool:
  match tk:
    case TFinK.ctor{+j}: N.Code.has(Em.Is.ctor(Nt.Special.of(j), j, t, ps), s, k)
    case TFinK.count{j, n}: N.Code.has(Em.Is.fields(Nt.Special.of(j), n, t, ps), s, k)
    case TFinK.exact{+j, n}: N.Code.has(Em.Is.exact(Nt.Special.of(j), j, n, t, ps), s, k)
    case TFinK.rel{r}: N.Code.has(Em.Rel.fin(r, ps), s, k)
    case TFinK.plain{}: N.Code.has(ps, s, k)

def test.fin.by(tk: TFinK, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> {TFinK.d(tk, t, ps, s, k) == True{} : Bool}:
  match tk:
    case TFinK.ctor{+j}: ctor.keep(Nt.Special.of(j), j, t, ps, s, k, h)
    case TFinK.count{+j, +n}: fields.keep(Nt.Special.of(j), n, t, ps, s, k, h)
    case TFinK.exact{+j, +n}: exact.keep(Nt.Special.of(j), j, n, t, ps, s, k, h)
    case TFinK.rel{r}: rel.keep(r, ps, s, k, h)
    case TFinK.plain{}: h

def test.fin.keep(o: Nt.Test, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Test.fin(o, t, ps), s, k):
  Nv.test.at.f(Nu.n99(), Bool, o, q => N.Code.has(Em.Test.fin(q, t, ps), s, k), q => TFinK.d(TFinK.of(q), t, ps, s, k), _ => r => {r == True{} : Bool}, q => test.fin.by(TFinK.of(q), t, ps, s, k, h), {==}, Unit{})

def test.after(+o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k), f: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Test.after(o, y, at, ps), s, k):
  +t = Em.At.tmp(at)
  +q = Em.Test.fin(o, t, ps)
  test.mid.keep(o, t, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), q), s, k, second.keep(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), q, s, k, test.fin.keep(o, t, ps, s, k, h), f))

# Operations
# ----------

def prim.mid.keep(p: Nt.Prim, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Prim.mid(p, ps), s, k):
  Nv.prim.at.f(Nu.n99(), Bool, p, q => N.Code.has(Em.Prim.mid(q, ps), s, k), _ => N.Code.has(ps, s, k), _ => r => {r == True{} : Bool}, _ => h, {==}, Unit{})

def op.mid.keep(o: Nt.Op, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), +h: N.Has(ps, s, k)) -> N.Has(Em.Op.mid(o, ps), s, k):
  Nv.op.at.f(9n, Bool, o, q => N.Code.has(Em.Op.mid(q, ps), s, k), _ => N.Code.has(ps, s, k), _ => r => {r == True{} : Bool}, _ => h, {==}, +p => prim.mid.keep(p, ps, s, k, h))

def count.fin.keep(c0: Nt.Count, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Prim.fin(Nt.Prim.u32_count{c0}, t, ps), s, k):
  match c0:
    case Nt.Count.ones{}: h
    case Nt.Count.zeros{}: h
    case Nt.Count.log{}: h

def prim.fin.keep(p: Nt.Prim, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), +h: N.Has(ps, s, k)) -> N.Has(Em.Prim.fin(p, t, ps), s, k):
  Nv.prim.at.f(Nu.n22(), Bool, p, q => N.Code.has(Em.Prim.fin(q, t, ps), s, k), _ => N.Code.has(ps, s, k), _ => r => {r == True{} : Bool}, _ => h, {==}, +c0 => count.fin.keep(c0, t, ps, s, k, h))

def op.fin.keep(o: Nt.Op, +t: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), +h: N.Has(ps, s, k)) -> N.Has(Em.Op.fin(o, t, ps), s, k):
  Nv.op.at.f(9n, Bool, o, q => N.Code.has(Em.Op.fin(q, t, ps), s, k), _ => N.Code.has(ps, s, k), _ => r => {r == True{} : Bool}, _ => h, {==}, +p => prim.fin.keep(p, t, ps, s, k, h))

def op.step.go(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), v: OpPut.Put<o, x, y, at, ps>, h: N.Has(ps, s, k),
  fx: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(x, at, qs), s, k),
  fy: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), s, k):
  match v:
    case OpPut.Put.shln{+j, _, _, ep}:
      has.eq(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(j, Nu.n32()), Em.Opcode.shl32{}, U32.from_nat(j), ps)), s, k, ep, fx(Em.Shift.by(Nat.is_lt(j, Nu.n32()), Em.Opcode.shl32{}, U32.from_nat(j), ps), bool.keep(Nat.is_lt(j, Nu.n32()), b => Em.Shift.by(b, Em.Opcode.shl32{}, U32.from_nat(j), ps), ps, s, k, {==}, {==}, h)))
    case OpPut.Put.shrn{+j, _, _, ep}:
      has.eq(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(j, Nu.n32()), Em.Opcode.shr32{}, U32.from_nat(j), ps)), s, k, ep, fx(Em.Shift.by(Nat.is_lt(j, Nu.n32()), Em.Opcode.shr32{}, U32.from_nat(j), ps), bool.keep(Nat.is_lt(j, Nu.n32()), b => Em.Shift.by(b, Em.Opcode.shr32{}, U32.from_nat(j), ps), ps, s, k, {==}, {==}, h)))
    case OpPut.Put.plus{+j, _, _, ep}:
      has.eq(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, Em.Eight.put(j, Em.Put.add(ps))), s, k, ep, fx(Em.Eight.put(j, Em.Put.add(ps)), h))
    case OpPut.Put.minus{+j, _, _, ep}:
      has.eq(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, Em.Eight.put(j, Em.Put.sub(ps))), s, k, ep, fx(Em.Eight.put(j, Em.Put.sub(ps)), h))
    case OpPut.Put.plain{ep}:
      +t = Em.At.tmp(at)
      +q = Em.Op.fin(o, t, ps)
      has.eq(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, OpPut.After(o, y, at, ps)), s, k, ep, fx(OpPut.After(o, y, at, ps), op.mid.keep(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), q), s, k, second.keep(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), q, s, k, op.fin.keep(o, t, ps, s, k, h), fy))))

def op.step(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k),
  fx: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(x, at, qs), s, k),
  fy: @+qs: N.Is() -> N.Has(qs, s, k) -> N.Has(Em.Exp.put(y, at, qs), s, k)) -> N.Has(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), s, k):
  op.step.go(o, x, y, at, ps, s, k, OpPut.put(o, y, x, at, ps), h, fx, fy)

# Expressions
# -----------

def hp.keep(hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.get(hp, ps), s, k):
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{_, +n}: bool.keep(U32.is_zero(n), b => Em.Put.more.if(b, n, ps), ps, s, k, {==}, {==}, h)

def reg.keep(i: Nat, +hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Reg.put(i, hp, ps), s, k):
  match i:
    case 0n: hp.keep(hp, ps, s, k, h)
    case 1n+_: h

def exp.keep(e: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Exp.put(e, at, ps), s, k):
  match e:
    case Nt.Exp.loc{_}: h
    case Nt.Exp.imm{+w}: wd.keep(w, ps, s, k, h)
    case Nt.Exp.reg{+i}: reg.keep(i, Em.At.hp(at), ps, s, k, h)
    case Nt.Exp.load{+x, +i}: exp.keep(x, at, Em.Put.load(i, ps), s, k, h)
    case Nt.Exp.field{+j, +x, +i}: exp.keep(x, at, Em.Field.put(Nt.Special.of(j), i, Em.At.tmp(at), ps), s, k, field.keep(Nt.Special.of(j), i, Em.At.tmp(at), ps, s, k, h))
    case Nt.Exp.byte{+x, +y}:
      +p = Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))
      exp.keep(x, at, Em.Exp.put(y, at, p), s, k, exp.keep(y, at, p, s, k, h))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +q = Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)
      exp.keep(x, at, Test.after(o, y, at, q), s, k, test.after(o, y, at, q, s, k, Boo.or.r(N.Code.has(Em.Exp.put(a, at, Nil{}), s, k), Bool.or(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k)), Boo.or.r(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k), h)), +qs => q0 => exp.keep(y, at, qs, s, k, q0)))
    case Nt.Exp.op{+o, +x, +y}: op.step(o, x, y, at, ps, s, k, h, +qs => q0 => exp.keep(x, at, qs, s, k, q0), +qs => q0 => exp.keep(y, at, qs, s, k, q0))

def exp.has(e: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exp.has(e, s, k))) -> N.Has(Em.Exp.put(e, at, ps), s, k):
  match e:
    case Nt.Exp.imm{+w}: wd.has(w, ps, s, k, g)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +q = Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)
      exp.keep(x, at, Test.after(o, y, at, q), s, k, test.after(o, y, at, q, s, k, Boo.or.map(Fun.Exp.has(a, s, k), Fun.Exp.has(b, s, k), N.Code.has(Em.Exp.put(a, at, Nil{}), s, k), Bool.or(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k)), g, q0 => exp.has(a, at, Nil{}, s, k, q0), q0 => Boo.or.l(N.Code.has(Em.Exp.put(b, at, Nil{}), s, k), N.Code.has(ps, s, k), exp.has(b, at, Nil{}, s, k, q0))), +qs => q0 => exp.keep(y, at, qs, s, k, q0)))
    case Nt.Exp.loc{+y0}: K.ff(N.Has(Em.Exp.put(Nt.Exp.loc{y0}, at, ps), s, k), g)
    case Nt.Exp.reg{+y0}: K.ff(N.Has(Em.Exp.put(Nt.Exp.reg{y0}, at, ps), s, k), g)
    case Nt.Exp.load{+y0, +y1}: K.ff(N.Has(Em.Exp.put(Nt.Exp.load{y0, y1}, at, ps), s, k), g)
    case Nt.Exp.field{+y0, +y1, +y2}: K.ff(N.Has(Em.Exp.put(Nt.Exp.field{y0, y1, y2}, at, ps), s, k), g)
    case Nt.Exp.byte{+y0, +y1}: K.ff(N.Has(Em.Exp.put(Nt.Exp.byte{y0, y1}, at, ps), s, k), g)
    case Nt.Exp.op{+y0, +y1, +y2}: K.ff(N.Has(Em.Exp.put(Nt.Exp.op{y0, y1, y2}, at, ps), s, k), g)

def puts.keep(es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Exp.puts(es, at, ps), s, k):
  match es:
    case Nil{}: h
    case Con{+e, +rest}: exp.keep(e, at, Em.Exp.puts(rest, at, ps), s, k, puts.keep(rest, at, ps, s, k, h))

def puts.has(es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Exp.puts(es, at, ps), s, k):
  match es:
    case Nil{}: K.ff(N.Has(ps, s, k), g)
    case Con{+e, +rest}: Boo.or.case(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), N.Has(Em.Exp.put(e, at, Em.Exp.puts(rest, at, ps)), s, k), g, q => exp.has(e, at, Em.Exp.puts(rest, at, ps), s, k, q), q => exp.keep(e, at, Em.Exp.puts(rest, at, ps), s, k, puts.has(rest, at, ps, s, k, q)))

def test.keep(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Test.put(o, x, y, at, ps), s, k):
  exp.keep(x, at, Test.after(o, y, at, ps), s, k, test.after(o, y, at, ps, s, k, h, +qs => q => exp.keep(y, at, qs, s, k, q)))

def test.has(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exp.has(x, s, k))) -> N.Has(Em.Test.put(o, x, y, at, ps), s, k):
  exp.has(x, at, Test.after(o, y, at, ps), s, k, g)

# Cells
# -----

def flags.keep(es: List<&2, Nt.Exp>, +a: U32, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Flags.put(es, a, i, ps), s, k):
  match es:
    case Nil{}: h
    case Con{+e, +rest}:
      Nv.exp.at.f(Nu.n99(), Bool, e, e0 => N.Code.has(Em.Flags.put(Con{e0, rest}, a, i, ps), s, k), _ => N.Code.has(Em.Flags.put(rest, a, U32.add(i, 8), ps), s, k), _ => r => {r == True{} : Bool}, _ => flags.keep(rest, a, U32.add(i, 8), ps, s, k, h), {==}, Unit{})

def flags_of.pair(q: Bk.Quan, es: List<&2, Nt.Exp>, +a: U32, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Flags.of(Nt.Cell.pair{q}, es, a, i, ps), s, k):
  match q es:
    case Bk.Quan.Q0{} Nil{}: h
    case Bk.Quan.Q0{} Con{_, +rest}: flags.keep(rest, a, U32.add(i, 8), ps, s, k, h)
    case Bk.Quan.Q1{} +es0: flags.keep(es0, a, i, ps, s, k, h)
    case Bk.Quan.Q2{} +es0: flags.keep(es0, a, i, ps, s, k, h)

def flags_of.keep(t: Nt.Cell, +es: List<&2, Nt.Exp>, +a: U32, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), +h: N.Has(ps, s, k)) -> N.Has(Em.Flags.of(t, es, a, i, ps), s, k):
  Nv.cell.at.f(1n, Bool, t, c => N.Code.has(Em.Flags.of(c, es, a, i, ps), s, k), _ => N.Code.has(Em.Flags.put(es, a, i, ps), s, k), _ => r => {r == True{} : Bool}, _ => flags.keep(es, a, i, ps, s, k, h), {==}, +q => flags_of.pair(q, es, a, i, ps, s, k, h))

def new.keep(kn: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +a: U32, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.New.put(kn, t, es, a, i, ps), s, k):
  match kn:
    case Em.Known.no{}: ptr.keep(t, False{}, True{}, i, Em.Put.add(ps), s, k, h)
    case Em.Known.yes{}: ptr.keep(t, True{}, True{}, i, Em.Put.add(ps), s, k, h)
    case Em.Known.part{}: ptr.keep(t, False{}, True{}, i, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, a, i, Em.Put.or(ps)))), s, k, flags_of.keep(t, es, a, i, Em.Put.or(ps), s, k, h))

def args.keep(es: List<&2, Nt.Exp>, +a: U32, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Args.put(es, a, at, ps), s, k):
  match es:
    case Nil{}: h
    case Con{+e, +rest}: exp.keep(e, at, Em.Args.put(rest, a, at, ps), s, k, args.keep(rest, a, at, ps, s, k, h))

def args.has(es: List<&2, Nt.Exp>, +a: U32, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Args.put(es, a, at, ps), s, k):
  match es:
    case Nil{}: K.ff(N.Has(ps, s, k), g)
    case Con{+e, +rest}: Boo.or.case(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), N.Has(Em.Args.put(Con{e, rest}, a, at, ps), s, k), g, q => exp.has(e, at, Em.Args.put(rest, a, at, ps), s, k, q), q => exp.keep(e, at, Em.Args.put(rest, a, at, ps), s, k, args.has(rest, a, at, ps, s, k, q)))

def stores.keep(es: List<&2, Nt.Exp>, +i: U32, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Stores.put(es, i, ps), s, k):
  match es:
    case Nil{}: h
    case Con{_, +rest}: stores.keep(rest, U32.add(i, 8), Con{Em.Instr.store{i}, ps}, s, k, h)

# the code makes cells: it keeps the register hp in a local
def Hp.is_local(hp: Em.Hp) -> Bool:
  match hp:
    case Em.Hp.local{_, _}: True{}
    case Em.Hp.global{}: False{}

def cell.keep(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Cell.put.of(hp, t, es, at, ps), s, k):
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{+a, +i}: args.keep(es, a, at, Em.Stores.put(es, i, Em.New.put(Em.Cell.seen(t, es), t, es, a, i, ps)), s, k, stores.keep(es, i, Em.New.put(Em.Cell.seen(t, es), t, es, a, i, ps), s, k, new.keep(Em.Cell.seen(t, es), t, es, a, i, ps, s, k, h)))

def cell.has(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), l: Boo.True(Hp.is_local(hp)), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Cell.put.of(hp, t, es, at, ps), s, k):
  match hp:
    case Em.Hp.global{}: K.ff(N.Has(Em.Cell.put.of(Em.Hp.global{}, t, es, at, ps), s, k), l)
    case Em.Hp.local{+a, +i}: args.has(es, a, at, Em.Stores.put(es, i, Em.New.put(Em.Cell.seen(t, es), t, es, a, i, ps)), s, k, g)

# Calls
# -----

def save.keep(hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.save(hp, ps), s, k):
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{+j, +n}: bool.keep(U32.is_zero(n), b => Em.Hp.save.if(b, j, n, ps), ps, s, k, {==}, {==}, h)

def load.keep(hp: Em.Hp, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Hp.load(hp, ps), s, k):
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{_, _}: h

def call.keep(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.Call.put(u, es, at, ps), s, k):
  +p = {Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), ps)} : N.Is()}
  save.keep(Em.At.hp(at), Em.Exp.puts(es, at, p), s, k, puts.keep(es, at, p, s, k, load.keep(Em.At.hp(at), ps, s, k, h)))

def call.has(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.Call.put(u, es, at, ps), s, k):
  +p = {Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), ps)} : N.Is()}
  save.keep(Em.At.hp(at), Em.Exp.puts(es, at, p), s, k, puts.has(es, at, p, s, k, g))

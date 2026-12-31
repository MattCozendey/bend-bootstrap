# How many labels the plain code asks for: the words of its functions
# ===================================================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ./few_object.bend as O
import ../../../../Compiler/Flat/proofs/few_emit.bend as Few
import ../../../../Shared/proofs/nums.bend as Nu

def Is() -> Data:
  List<&2, Em.Instr>

def bool.only(b: Bool, -f: Bool -> Is(), -ps: Is(), -xs: N.Keys(),
  e0: {O.Only(f(False{}), xs) == O.Only(ps, xs) : Type},
  e1: {O.Only(f(True{}), xs) == O.Only(ps, xs) : Type}, g: O.Only(ps, xs)) -> O.Only(f(b), xs):
  match b:
    case False{}: (%Equal.sym(Type, O.Only(f(False{}), xs), O.Only(ps, xs), e0) : _; g)
    case True{}: (%Equal.sym(Type, O.Only(f(True{}), xs), O.Only(ps, xs), e1) : _; g)

# Words
# -----

def ref(f: Nt.Fn, -hi: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Ref.put(hi, f, ps), xs):
  match f:
    case Nt.Fn.def{_, _, _}: g
    case Nt.Fn.rt{_}: g

def ptr.ctor(u: Bool, -k: N.Key(), -n: Nat, -d: Bool, -a: U32, -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Ptr.put(Nt.Cell.ctor{k, n}, d, u, a, ps), xs):
  match u:
    case False{}: (h, g)
    case True{}: (h, g)

def ptr.u(u: Bool, t: Nt.Cell, -d: Bool, -a: U32, -ps: Is(), -xs: N.Keys(), h: Few.Cell.only(t, xs), +g: O.Only(ps, xs)) -> O.Only(Em.Ptr.put(t, d, u, a, ps), xs):
  match u:
    case False{}:
      Nv.cell.at.f(0n, Type, t, c => O.Only(Em.Ptr.put(c, d, False{}, a, ps), xs), _ => O.Only(ps, xs), c => T => Few.Cell.only(c, xs) -> T, _ => _ => g, {==}, +k => +n => h0 => ptr.ctor(False{}, k, n, d, a, ps, xs, h0, g))(h)
    case True{}:
      Nv.cell.at.f(0n, Type, t, c => O.Only(Em.Ptr.put(c, d, True{}, a, ps), xs), _ => O.Only(ps, xs), c => T => Few.Cell.only(c, xs) -> T, _ => _ => g, {==}, +k => +n => h0 => ptr.ctor(True{}, k, n, d, a, ps, xs, h0, g))(h)

def ptr(t: Nt.Cell, -d: Bool, u: Bool, -a: U32, -ps: Is(), -xs: N.Keys(), h: Few.Cell.only(t, xs), g: O.Only(ps, xs)) -> O.Only(Em.Ptr.put(t, d, u, a, ps), xs):
  ptr.u(u, t, d, a, ps, xs, h, g)

type WdK is Data:
  WdK.ptr{t: Nt.Cell, d: Bool, a: Nat, u: Bool}
  WdK.lab{k: N.Key()}
  WdK.ref{hi: U32, f: Nt.Fn}
  WdK.arr{a: Nat, s: Nat, k: Nat, u: Bool}
  WdK.plain{}

def WdK.of(w: Nt.Wd) -> WdK:
  match w:
    case Nt.Wd.ptr{t, d, a, u}: WdK.ptr{t, d, a, u}
    case Nt.Wd.ctor{k}: WdK.lab{k}
    case Nt.Wd.odd{k}: WdK.lab{k}
    case Nt.Wd.lab{k}: WdK.lab{k}
    case Nt.Wd.fun{f}: WdK.ref{Em.Hi(Em.Kind.fun(), 0), f}
    case Nt.Wd.exp{f}: WdK.ref{Em.Hi(Em.Kind.exp(), 0), f}
    case Nt.Wd.hdr{n, f}: WdK.ref{Em.Hi(Em.Kind.hdr(n), 0), f}
    case Nt.Wd.arr{a, s, k, u}: WdK.arr{a, s, k, u}
    case _: WdK.plain{}

def WdK.d(wk: WdK, ps: Is(), xs: N.Keys()) -> Type:
  match wk:
    case WdK.ptr{t, d, a, u}: Few.Cell.only(t, xs) -> O.Only(Em.Ptr.put(t, d, u, Em.Eight(a), ps), xs)
    case WdK.lab{k}: N.In(xs, k) -> K.P2(N.In(xs, k), O.Only(ps, xs))
    case WdK.ref{hi, f}: Unit -> O.Only(Em.Ref.put(hi, f, ps), xs)
    case WdK.arr{a, s, k, u}: Unit -> O.Only(Em.Wd.put(Nt.Wd.arr{a, s, k, u}, ps), xs)
    case WdK.plain{}: Unit -> O.Only(ps, xs)

def wd.by(wk: WdK, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> WdK.d(wk, ps, xs):
  match wk:
    case WdK.ptr{t, d, a, u}: h => ptr(t, d, u, Em.Eight(a), ps, xs, h, g)
    case WdK.lab{_}: h => (h, g)
    case WdK.ref{hi, f}: _ => ref(f, hi, ps, xs, g)
    case WdK.arr{a, s, k, u}: _ => bool.only(u, b => Em.Wd.put(Nt.Wd.arr{a, s, k, b}, ps), ps, xs, {==}, {==}, g)
    case WdK.plain{}: _ => g

def wd(w: Nt.Wd, -ps: Is(), -xs: N.Keys(), h: Few.Wd.only(w, xs), g: O.Only(ps, xs)) -> O.Only(Em.Wd.put(w, ps), xs):
  Nv.wd.at.f(Nu.n99(), Type, w, z => Few.Wd.only(z, xs) -> O.Only(Em.Wd.put(z, ps), xs), z => WdK.d(WdK.of(z), ps, xs), _ => T => T, z => wd.by(WdK.of(z), ps, xs, g), {==}, Unit{})(h)

# Constructors
# ------------

def count(n: Nat, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Is.count(n, ps), xs):
  match n:
    case 0n: g
    case 1n+(+p): bool.only(Nat.is_lt(p, 15n), b => Em.Is.count.if(b, 1n+p, ps), ps, xs, {==}, {==}, g)

def ctor(s: Nt.Special, -k: N.Key(), -t: U32, -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.ctor(s, k, t, ps), xs):
  match s:
    case Nt.Special.zero{}: (h, g)
    case Nt.Special.succ{}: (h, g)
    case Nt.Special.wnil{}: (h, g)
    case Nt.Special.wcon{}: (h, g)
    case Nt.Special.u32{}: (h, g)
    case Nt.Special.none{}: (h, g)

def fields.if(same: Bool, +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Is.fields.if(same, n, t, ps), xs):
  match same:
    case True{}: count(n, Em.Put.either(ps), xs, g)
    case False{}: count(n, Em.Put.both(ps), xs, g)

def fields(s: Nt.Special, +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Is.fields(s, n, t, ps), xs):
  match s:
    case Nt.Special.zero{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), n, t, ps, xs, g)
    case Nt.Special.succ{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), n, t, ps, xs, g)
    case Nt.Special.wnil{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), n, t, ps, xs, g)
    case Nt.Special.wcon{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), n, t, ps, xs, g)
    case Nt.Special.u32{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), n, t, ps, xs, g)
    case Nt.Special.none{}: count(n, ps, xs, g)

def cell.if(few: Bool, -n: Nat, -k: N.Key(), -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.cell.if(few, n, k, ps), xs):
  match few:
    case True{}: (h, g)
    case False{}: g

def cell(n: Nat, -k: N.Key(), -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.cell(n, k, ps), xs):
  match n:
    case 0n: (h, g)
    case 1n+(+p): cell.if(Nat.is_lt(p, 15n), 1n+p, k, ps, xs, h, g)

def exact.if(same: Bool, s: Nt.Special, -k: N.Key(), +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), +h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.exact.if(same, s, k, n, t, ps), xs):
  match same:
    case True{}: ctor(s, k, t, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps)))))), xs, h, cell(n, k, Em.Put.either(Em.Put.both(ps)), xs, h, g))
    case False{}: cell(n, k, ps, xs, h, g)

def exact(s: Nt.Special, -k: N.Key(), +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.exact(s, k, n, t, ps), xs):
  match s:
    case Nt.Special.zero{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), Nt.Special.zero{}, k, n, t, ps, xs, h, g)
    case Nt.Special.succ{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), Nt.Special.succ{}, k, n, t, ps, xs, h, g)
    case Nt.Special.wnil{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), Nt.Special.wnil{}, k, n, t, ps, xs, h, g)
    case Nt.Special.wcon{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), Nt.Special.wcon{}, k, n, t, ps, xs, h, g)
    case Nt.Special.u32{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), Nt.Special.u32{}, k, n, t, ps, xs, h, g)
    case Nt.Special.none{}: cell(n, k, ps, xs, h, g)

def special(s: Nt.Special, i: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), h: Few.Field.only(s, xs), g: O.Only(ps, xs)) -> O.Only(Em.Special.field(s, i, t, ps), xs):
  match s i:
    case Nt.Special.wcon{} 0n:
      (a, b) = h
      (a, (b, g))
    case Nt.Special.wcon{} 1n+_: g
    case Nt.Special.zero{} _: g
    case Nt.Special.succ{} _: g
    case Nt.Special.wnil{} _: g
    case Nt.Special.u32{} _: g
    case Nt.Special.none{} _: g

def field(s: Nt.Special, +i: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), h: Few.Field.only(s, xs), g: O.Only(ps, xs)) -> O.Only(Em.Field.put(s, i, t, ps), xs):
  match s:
    case Nt.Special.zero{}: (special(Nt.Special.zero{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.succ{}: (special(Nt.Special.succ{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.wnil{}: (special(Nt.Special.wnil{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.wcon{}: (special(Nt.Special.wcon{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.u32{}: (special(Nt.Special.u32{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.none{}: g

# Tests
# -----

def mid(o: Nt.Test, -t: U32, -ps: Is(), -xs: N.Keys(), h: Few.Test.only(o, xs), g: O.Only(ps, xs)) -> O.Only(Em.Test.mid(o, t, ps), xs):
  Nv.test.at.f(Nu.n19(), Type, o, q => O.Only(Em.Test.mid(q, t, ps), xs), _ => O.Only(ps, xs), q => T => Few.Test.only(q, xs) -> T, _ => _ => g, {==}, h0 => K.ff(O.Only(Em.Test.mid(Nt.Test.bits{}, t, ps), xs), h0))(h)

type TFinK is Data:
  TFinK.ctor{k: N.Key()}
  TFinK.count{k: N.Key(), n: Nat}
  TFinK.exact{k: N.Key(), n: Nat}
  TFinK.lab{k: N.Key()}
  TFinK.bits{}
  TFinK.rel{r: Nt.Rel}
  TFinK.plain{}

def TFinK.of(o: Nt.Test) -> TFinK:
  match o:
    case Nt.Test.ctor{k}: TFinK.ctor{k}
    case Nt.Test.count{k, n}: TFinK.count{k, n}
    case Nt.Test.exact{k, n}: TFinK.exact{k, n}
    case Nt.Test.lab{k}: TFinK.lab{k}
    case Nt.Test.bits{}: TFinK.bits{}
    case Nt.Test.rel{r}: TFinK.rel{r}
    case _: TFinK.plain{}

def TFinK.d(tk: TFinK, t: U32, ps: Is(), xs: N.Keys()) -> Type:
  match tk:
    case TFinK.ctor{+k}: N.In(xs, k) -> O.Only(Em.Is.ctor(Nt.Special.of(k), k, t, ps), xs)
    case TFinK.count{k, n}: N.In(xs, k) -> O.Only(Em.Is.fields(Nt.Special.of(k), n, t, ps), xs)
    case TFinK.exact{+k, n}: N.In(xs, k) -> O.Only(Em.Is.exact(Nt.Special.of(k), k, n, t, ps), xs)
    case TFinK.lab{k}: N.In(xs, k) -> K.P2(N.In(xs, k), O.Only(ps, xs))
    case TFinK.bits{}: {False{} == True{} : Bool} -> O.Only(Em.Test.fin(Nt.Test.bits{}, t, ps), xs)
    case TFinK.rel{+r}: Few.Test.only(Nt.Test.rel{r}, xs) -> O.Only(Em.Test.fin(Nt.Test.rel{r}, t, ps), xs)
    case TFinK.plain{}: Unit -> O.Only(ps, xs)

def fin.rel(r: Nt.Rel, -t: U32, -ps: Is(), -xs: N.Keys(), h: Few.Test.only(Nt.Test.rel{r}, xs), g: O.Only(ps, xs)) -> O.Only(Em.Test.fin(Nt.Test.rel{r}, t, ps), xs):
  match r h:
    case Nt.Rel.eq{} _: g
    case Nt.Rel.lt{} h0: K.ff(O.Only(Em.Test.fin(Nt.Test.rel{Nt.Rel.lt{}}, t, ps), xs), h0)
    case Nt.Rel.bit{} h0: K.ff(O.Only(Em.Test.fin(Nt.Test.rel{Nt.Rel.bit{}}, t, ps), xs), h0)

def fin.by(tk: TFinK, -t: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> TFinK.d(tk, t, ps, xs):
  match tk:
    case TFinK.ctor{+k}: h => ctor(Nt.Special.of(k), k, t, ps, xs, h, g)
    case TFinK.count{+k, +n}: _ => fields(Nt.Special.of(k), n, t, ps, xs, g)
    case TFinK.exact{+k, +n}: h => exact(Nt.Special.of(k), k, n, t, ps, xs, h, g)
    case TFinK.lab{_}: h => (h, g)
    case TFinK.bits{}: h => K.ff(O.Only(Em.Test.fin(Nt.Test.bits{}, t, ps), xs), h)
    case TFinK.rel{r}: h => fin.rel(r, t, ps, xs, h, g)
    case TFinK.plain{}: _ => g

def fin(o: Nt.Test, -t: U32, -ps: Is(), -xs: N.Keys(), h: Few.Test.only(o, xs), g: O.Only(ps, xs)) -> O.Only(Em.Test.fin(o, t, ps), xs):
  Nv.test.at.f(Nu.n99(), Type, o, q => Few.Test.only(q, xs) -> O.Only(Em.Test.fin(q, t, ps), xs), q => TFinK.d(TFinK.of(q), t, ps, xs), _ => T => T, q => fin.by(TFinK.of(q), t, ps, xs, g), {==}, Unit{})(h)

def second(two: Bool, -y: Is() -> Is(), -ps: Is(), -xs: N.Keys(), h: O.Only(ps, xs) -> O.Only(y(ps), xs), g: O.Only(ps, xs)) -> O.Only(Em.Second.put(two, y, ps), xs):
  match two:
    case True{}: h(g)
    case False{}: g

# Registers
# ---------

def hp.get(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.get(hp, ps), xs):
  match hp:
    case Em.Hp.global{}: g
    case Em.Hp.local{_, +n}: bool.only(U32.is_zero(n), b => Em.Put.more.if(b, n, ps), ps, xs, {==}, {==}, g)

def reg(i: Nat, hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Reg.put(i, hp, ps), xs):
  match i:
    case 0n: hp.get(hp, ps, xs, g)
    case 1n+_: g

def save(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.save(hp, ps), xs):
  match hp:
    case Em.Hp.global{}: g
    case Em.Hp.local{+h, +n}: bool.only(U32.is_zero(n), b => Em.Hp.save.if(b, h, n, ps), ps, xs, {==}, {==}, g)

def load(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.load(hp, ps), xs):
  match hp:
    case Em.Hp.global{}: g
    case Em.Hp.local{_, _}: g

def fill(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.fill(hp, ps), xs):
  match hp:
    case Em.Hp.global{}: g
    case Em.Hp.local{+h, +n}: bool.only(U32.is_zero(n), b => Em.Hp.fill.if(b, h, n, ps), ps, xs, {==}, {==}, g)

# Expressions
# -----------

# the test o of the words x and y
def ask(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), +h: Few.Test.only(o, xs), g: O.Only(ps, xs), hx: @+qs: Is() -> O.Only(qs, xs) -> O.Only(Em.Exp.put(x, at, qs), xs), hy: @+qs: Is() -> O.Only(qs, xs) -> O.Only(Em.Exp.put(y, at, qs), xs)) ->
  O.Only(Em.Test.put(o, x, y, at, ps), xs):
  +t = Em.At.tmp(at)
  +f = Em.Test.fin(o, t, ps)
  +s = Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), f)
  hx(Em.Test.mid(o, t, s), mid(o, t, s, xs, h, second(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), f, xs, i => hy(f, i), fin(o, t, ps, xs, h, g))))

type OpK is Data:
  OpK.left{}
  OpK.right{}
  OpK.count{}
  OpK.other{o: Nt.Op}

def OpK.of(o: Nt.Op) -> OpK:
  match o:
    case Nt.Op.left{}: OpK.left{}
    case Nt.Op.right{}: OpK.right{}
    case Nt.Op.count{}: OpK.count{}
    case +q: OpK.other{q}

def OpK.d(ok: OpK, x: Nt.Exp, y: Nt.Exp, +at: Em.At, ps: Is(), xs: N.Keys()) -> Type:
  match ok:
    case OpK.left{}: K.P2(Few.Exp.only(x, xs), Few.Exp.only(y, xs)) -> O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.left{}, x, y}, at, ps), xs)
    case OpK.right{}: K.P2(Few.Exp.only(x, xs), Few.Exp.only(y, xs)) -> O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.right{}, x, y}, at, ps), xs)
    case OpK.count{}: K.P2(Few.Exp.only(x, xs), Few.Exp.only(y, xs)) -> O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.count{}, x, y}, at, ps), xs)
    case OpK.other{o}: {False{} == True{} : Bool} -> O.Only(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), xs)

def op.fst(-x: Nt.Exp, -y: Nt.Exp, -at: Em.At, +qs: Is(), -xs: N.Keys(), h: K.P2(Few.Exp.only(x, xs), Few.Exp.only(y, xs)),
  fx: @+rs: Is() -> Few.Exp.only(x, xs) -> O.Only(rs, xs) -> O.Only(Em.Exp.put(x, at, rs), xs),
  g: O.Only(qs, xs)) -> O.Only(Em.Exp.put(x, at, qs), xs):
  (hx, _) = h
  fx(qs, hx, g)

def op.by(ok: OpK, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(),
  fx: @+qs: Is() -> Few.Exp.only(x, xs) -> O.Only(qs, xs) -> O.Only(Em.Exp.put(x, at, qs), xs),
  g: O.Only(ps, xs)) -> OpK.d(ok, x, y, at, ps, xs):
  match ok:
    case OpK.left{}: h0 => op.fst(x, y, at, Em.Op.fin(Nt.Op.left{}, Em.At.tmp(at), ps), xs, h0, fx, g)
    case OpK.right{}: h0 => op.fst(x, y, at, Em.Op.fin(Nt.Op.right{}, Em.At.tmp(at), ps), xs, h0, fx, g)
    case OpK.count{}: h0 => op.fst(x, y, at, Em.Op.fin(Nt.Op.count{}, Em.At.tmp(at), ps), xs, h0, fx, g)
    case OpK.other{o}: h0 => K.ff(O.Only(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), xs), h0)

def exp(e: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), +h: Few.Exp.only(e, xs), g: O.Only(ps, xs)) -> O.Only(Em.Exp.put(e, at, ps), xs):
  match e:
    case Nt.Exp.loc{_}: g
    case Nt.Exp.imm{w}: wd(w, ps, xs, h, g)
    case Nt.Exp.reg{i}: reg(i, Em.At.hp(at), ps, xs, g)
    case Nt.Exp.load{+x, +i}: exp(x, at, Em.Put.load(i, ps), xs, h, g)
    case Nt.Exp.field{+k, +x, +i}:
      (a, b) = h
      +t = Em.At.tmp(at)
      exp(x, at, Em.Field.put(Nt.Special.of(k), i, t, ps), xs, b, field(Nt.Special.of(k), i, t, ps, xs, a, g))
    case Nt.Exp.byte{+x, +y}: K.ff(O.Only(Em.Exp.put(Nt.Exp.byte{x, y}, at, ps), xs), h)
    case Nt.Exp.op{+o, +x, +y}:
      Nv.op.at.f(Nu.n99(), Type, o,
        q => Few.Exp.only(Nt.Exp.op{q, x, y}, xs) -> O.Only(Em.Exp.put(Nt.Exp.op{q, x, y}, at, ps), xs),
        q => OpK.d(OpK.of(q), x, y, at, ps, xs),
        _ => T => T,
        q => op.by(OpK.of(q), x, y, at, ps, xs, +qs => hx => g0 => exp(x, at, qs, xs, hx, g0), g), {==}, Unit{})(h)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      (ho, h2) = h
      (hx, h3) = h2
      (hy, h4) = h3
      (ha, hb) = h4
      ask(o, x, y, at, Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), xs, ho, (exp(a, at, Nil{}, xs, ha, Unit{}), (exp(b, at, Nil{}, xs, hb, Unit{}), g)), +p => i => exp(x, at, p, xs, hx, i), +p => i => exp(y, at, p, xs, hy, i))

def exps(es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Few.Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Exp.puts(es, at, ps), xs):
  match es:
    case Nil{}: g
    case Con{+e, +rest}:
      (i, j) = h
      exp(e, at, Em.Exp.puts(rest, at, ps), xs, i, exps(rest, at, ps, xs, j, g))

def test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Few.Test.only(o, xs), hx: Few.Exp.only(x, xs), hy: Few.Exp.only(y, xs), g: O.Only(ps, xs)) -> O.Only(Em.Test.put(o, x, y, at, ps), xs):
  ask(o, x, y, at, ps, xs, h, g, +p => i => exp(x, at, p, xs, hx, i), +p => i => exp(y, at, p, xs, hy, i))

# Cells
# -----

def flags(es: List<&2, Nt.Exp>, +h: U32, +i: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Flags.put(es, h, i, ps), xs):
  match es:
    case Nil{}: g
    case Con{+e, +rest}:
      Nv.exp.at.f(Nu.n99(), Type, e, e0 => O.Only(Em.Flags.put(Con{e0, rest}, h, i, ps), xs), _ => O.Only(Em.Flags.put(rest, h, U32.add(i, 8), ps), xs), _ => T => T, _ => flags(rest, h, U32.add(i, 8), ps, xs, g), {==}, Unit{})

def flags.pair(q: Bk.Quan, es: List<&2, Nt.Exp>, +h: U32, +i: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Flags.of(Nt.Cell.pair{q}, es, h, i, ps), xs):
  match q es:
    case Bk.Quan.Q0{} Con{_, +rest}: flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Bk.Quan.Q0{} Nil{}: g
    case Bk.Quan.Q1{} +es0: flags(es0, h, i, ps, xs, g)
    case Bk.Quan.Q2{} +es0: flags(es0, h, i, ps, xs, g)

def flags.of(t: Nt.Cell, +es: List<&2, Nt.Exp>, +h: U32, +i: U32, -ps: Is(), -xs: N.Keys(), +g: O.Only(ps, xs)) -> O.Only(Em.Flags.of(t, es, h, i, ps), xs):
  Nv.cell.at.f(1n, Type, t, c => O.Only(Em.Flags.of(c, es, h, i, ps), xs), _ => O.Only(Em.Flags.put(es, h, i, ps), xs), _ => T => T, _ => flags(es, h, i, ps, xs, g), {==}, +q => flags.pair(q, es, h, i, ps, xs, g))

def new(k: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +h: U32, +i: U32, -ps: Is(), -xs: N.Keys(), c: Few.Cell.only(t, xs), g: O.Only(ps, xs)) -> O.Only(Em.New.put(k, t, es, h, i, ps), xs):
  match k:
    case Em.Known.no{}: ptr(t, False{}, True{}, i, Em.Put.add(ps), xs, c, g)
    case Em.Known.yes{}: ptr(t, True{}, True{}, i, Em.Put.add(ps), xs, c, g)
    case Em.Known.part{}: ptr(t, False{}, True{}, i, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, h, i, Em.Put.or(ps)))), xs, c, flags.of(t, es, h, i, Em.Put.or(ps), xs, g))

def args(es: List<&2, Nt.Exp>, +h: U32, +at: Em.At, +ps: Is(), +xs: N.Keys(), a: Few.Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Args.put(es, h, at, ps), xs):
  match es:
    case Nil{}: g
    case Con{+e, +rest}:
      (i, j) = a
      exp(e, at, Em.Args.put(rest, h, at, ps), xs, i, args(rest, h, at, ps, xs, j, g))

def stores(es: List<&2, Nt.Exp>, +i: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Stores.put(es, i, ps), xs):
  match es:
    case Nil{}: g
    case Con{_, +rest}: stores(rest, U32.add(i, 8), Con{Em.Instr.store{i}, ps}, xs, g)

def cell.of(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +xs: N.Keys(), c: Few.Cell.only(t, xs), a: Few.Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Cell.put.of(hp, t, es, at, ps), xs):
  match hp:
    case Em.Hp.global{}: g
    case Em.Hp.local{+h, +i}:
      +p = Em.New.put(Em.Cell.seen(t, es), t, es, h, i, ps)
      args(es, h, at, Em.Stores.put(es, i, p), xs, a, stores(es, i, p, xs, new(Em.Cell.seen(t, es), t, es, h, i, ps, xs, c, g)))

# Instructions
# ------------

def call(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +xs: N.Keys(), a: Few.Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Call.put(u, es, at, ps), xs):
  +hp = Em.At.hp(at)
  +p = {Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)} : Is()}
  save(hp, Em.Exp.puts(es, at, p), xs, exps(es, at, p, xs, a, load(hp, ps, xs, g)))

def new.push(b: Bool, +e: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Few.Exp.only(e, xs), g: O.Only(ps, xs)) -> O.Only(Em.New.push(b, e, at, ps), xs):
  match b:
    case True{}: g
    case False{}: exp(e, at, ps, xs, h, g)

def news.push(es: List<&2, Nt.Exp>, +i: Nat, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Few.Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.News.push(es, i, at, ps), xs):
  match es:
    case Nil{}: g
    case Con{+e, +rest}:
      (a, b) = h
      new.push(Em.Loc.is(e, i), e, at, Em.News.push(rest, 1n+i, at, ps), xs, a, news.push(rest, 1n+i, at, ps, xs, b, g))

def news.set(es: List<&2, Nt.Exp>, +i: Nat, +ps: Is(), +xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.News.set(es, i, ps), xs):
  match es:
    case Nil{}: g
    case Con{+e, +rest}:
      news.set(rest, 1n+i, Em.New.set(Em.Loc.is(e, i), i, ps), xs, bool.only(Em.Loc.is(e, i), b => Em.New.set(b, i, ps), ps, xs, {==}, {==}, g))

def jump.if(b: Bool, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +d: Nat, +at: Em.At, +xs: N.Keys(), h: Few.Exps.only(es, xs)) -> O.Only(Em.Jump.if(b, f, es, d, at), xs):
  match b:
    case True{}:
      +p = {Con{Em.Instr.br{U32.from_nat(d)}, Nil{}} : Is()}
      news.push(es, 0n, at, Em.News.set(es, 0n, p), xs, h, news.set(es, 0n, p, xs, Unit{}))
    case False{}: exps(es, at, Con{Em.Instr.jump{f}, Nil{}}, xs, h, Unit{})

def jump(me: Em.Self, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +xs: N.Keys(), h: Few.Exps.only(es, xs)) -> O.Only(Em.Jump.put(me, f, es, at), xs):
  match me:
    case Em.Self.none{}: exps(es, at, Con{Em.Instr.jump{f}, Nil{}}, xs, h, Unit{})
    case Em.Self.loop{+g, +k, +d}: jump.if(Em.Self.is(g, k, f, List.length(&2, Nt.Exp, es)), f, es, d, at, xs, h)

def ins(c: Nt.Ins, +n: U32, +at: Em.At, +me: Em.Self, +xs: N.Keys(), h: Few.Ins.only(c, xs)) -> O.Only(Em.Ins.code(c, n, at, me), xs):
  match c:
    case Nt.Ins.let{+e, +d}:
      (i, j) = h
      exp(e, at, Em.Put.set(n, Em.Ins.code(d, U32.inc(n), at, me)), xs, i, ins(d, U32.inc(n), at, me, xs, j))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      (ho, h2) = h
      (hx, h3) = h2
      (hy, h4) = h3
      (ha, hb) = h4
      test(o, x, y, at, Em.Put.if(Em.Ins.code(a, n, at, Em.Self.in(me)), Em.Ins.code(b, n, at, Em.Self.in(me)), Nil{}), xs, ho, hx, hy, (ins(a, n, at, Em.Self.in(me), xs, ha), (ins(b, n, at, Em.Self.in(me), xs, hb), Unit{})))
    case Nt.Ins.cell{+t, +es, +d}:
      (i, h2) = h
      (j, k) = h2
      +at2 = Em.At.past(at, List.length(&2, Nt.Exp, es))
      cell.of(Em.At.hp(at), t, es, at, Em.Put.set(n, Em.Ins.code(d, U32.inc(n), at2, me)), xs, i, j, ins(d, U32.inc(n), at2, me, xs, k))
    case Nt.Ins.call{+u, +es, +d}:
      (i, j) = h
      call(u, es, at, Em.Put.set(n, Em.Ins.code(d, U32.inc(n), Em.At.whole(at), me)), xs, i, ins(d, U32.inc(n), Em.At.whole(at), me, xs, j))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      (ho, h2) = h
      (hx, h3) = h2
      (hy, h4) = h3
      (ha, h5) = h4
      (he, hd) = h5
      +f = Em.Hp.fill(Em.At.hp(at), Nil{})
      +w = Em.Need.put(Em.At.tmp(at), Nil{})
      test(o, x, y, at, Em.Put.if(Em.Exp.put(a, at, f), Em.Call.put(u, es, at, w), Em.Put.set(n, Em.Ins.code(d, U32.inc(n), Em.At.whole(at), me))), xs, ho, hx, hy,
        (exp(a, at, f, xs, ha, fill(Em.At.hp(at), Nil{}, xs, Unit{})), (call(u, es, at, w, xs, he, (Unit{}, Unit{})), ins(d, U32.inc(n), Em.At.whole(at), me, xs, hd))))
    case Nt.Ins.jump{+f, +es}:
      (_, h2) = h
      save(Em.At.hp(at), Em.Jump.put(me, f, es, at), xs, jump(me, f, es, at, xs, h2))
    case Nt.Ins.goto{+e, +es}:
      (i, j) = h
      +p = Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})
      +q = Em.Exp.put(e, at, p)
      save(Em.At.hp(at), Em.Exp.puts(es, at, q), xs, exps(es, at, q, xs, j, exp(e, at, p, xs, i, Unit{})))
    case Nt.Ins.ret{+e}: save(Em.At.hp(at), Em.Exp.put(e, at, Nil{}), xs, exp(e, at, Nil{}, xs, h, Unit{}))
    case Nt.Ins.trap{}: Unit{}
    case Nt.Ins.store{+a, +i, +e, +d}: K.ff(O.Only(Em.Ins.code(Nt.Ins.store{a, i, e, d}, n, at, me), xs), h)
    case Nt.Ins.set{+i, +e, +d}: K.ff(O.Only(Em.Ins.code(Nt.Ins.set{i, e, d}, n, at, me), xs), h)
    case Nt.Ins.put{+a, +x, +e, +d}: K.ff(O.Only(Em.Ins.code(Nt.Ins.put{a, x, e, d}, n, at, me), xs), h)
    case Nt.Ins.grow{+e, +d}: K.ff(O.Only(Em.Ins.code(Nt.Ins.grow{e, d}, n, at, me), xs), h)
    case Nt.Ins.flat_grow{+e, +d}: K.ff(O.Only(Em.Ins.code(Nt.Ins.flat_grow{e, d}, n, at, me), xs), h)
    case Nt.Ins.flat_set{+a, +e, +d}: K.ff(O.Only(Em.Ins.code(Nt.Ins.flat_set{a, e, d}, n, at, me), xs), h)
    case Nt.Ins.flat_get{+e, +d}: K.ff(O.Only(Em.Ins.code(Nt.Ins.flat_get{e, d}, n, at, me), xs), h)

def ins.room(+r: Nat, +q: Nat, +m: Nat, +a: Nt.Ins, +c: Nt.Ins, +n: U32, +at: Em.At, +me: Em.Self, +xs: N.Keys(), h: Few.Ins.only(a, xs), g: Few.Ins.only(c, xs)) -> O.Only(Em.Ins.code(Few.Room(r, q, m, a, c), n, at, me), xs):
  +hp = Em.At.hp(at)
  +p = Em.Eight.put(m, Em.Put.add(Em.Put.lt(Em.Put.if(Em.Ins.code(a, n, at, Em.Self.in(me)), Em.Ins.code(c, n, at, Em.Self.in(me)), Nil{}))))
  reg(r, hp, Em.Reg.put(q, hp, p), xs, reg(q, hp, p, xs, (ins(a, n, at, Em.Self.in(me), xs, h), (ins(c, n, at, Em.Self.in(me), xs, g), Unit{}))))

# Functions
# ---------

def body(r: Em.Seen, -t: U32, +n: U32, +c: Nt.Ins, -xs: N.Keys(), h: @+at: Em.At -> O.Only(Em.Ins.put(c, n, at), xs)) -> O.Bodies.only([Em.Fun.body(r, t, n, c)], xs):
  match r:
    case Em.Seen{+m, False{}}: (h(Em.At{m, Em.Hp.global{}}), Unit{})
    case Em.Seen{+m, True{}}: (h(Em.At{m, Em.Hp.local{U32.inc(m), 0}}), Unit{})

def loop(r: Em.Seen, -t: U32, +n: U32, +c: Nt.Ins, +me: Em.Self, -xs: N.Keys(), h: @+at: Em.At -> O.Only(Em.Ins.code(c, n, at, me), xs)) -> O.Bodies.only([Em.Loop.body(r, t, n, c, me)], xs):
  match r:
    case Em.Seen{+m, False{}}: ((h(Em.At{m, Em.Hp.global{}}), Unit{}), Unit{})
    case Em.Seen{+m, True{}}: ((h(Em.At{m, Em.Hp.local{U32.inc(m), 0}}), Unit{}), Unit{})

def of(b: Bool, +f: Nt.Fn, +k: Nat, +n: U32, +c: Nt.Ins, -xs: N.Keys(), h: @+at: Em.At -> @+me: Em.Self -> O.Only(Em.Ins.code(c, n, at, me), xs)) -> O.Bodies.only([Em.Fun.of(b, f, k, n, c)], xs):
  match b:
    case True{}:
      +me = {Em.Self.loop{f, k, 0n} : Em.Self}
      loop(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c, me, xs, +at => h(at, me))
    case False{}:
      body(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c, xs, +at => h(at, Em.Self.none{}))

# FACT: the code of a function names only labels of xs when its instructions do
def fun(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +xs: N.Keys(), +h: Few.Ins.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Nt.Fun{f, n, c})], xs):
  +w = U32.from_nat(n)
  of(Em.Fn.loops(f, n) && Em.Ins.again(c, f, n), f, n, w, c, xs, +at => +me => ins(c, w, at, me, xs, h))

def fun.room(+f: Nt.Fn, +n: Nat, +r: Nat, +q: Nat, +m: Nat, +a: Nt.Ins, +c: Nt.Ins, +xs: N.Keys(), +h: Few.Ins.only(a, xs), +g: Few.Ins.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Nt.Fun{f, n, Few.Room(r, q, m, a, c)})], xs):
  +w = U32.from_nat(n)
  +d = Few.Room(r, q, m, a, c)
  of(Em.Fn.loops(f, n) && Em.Ins.again(d, f, n), f, n, w, d, xs, +at => +me => ins.room(r, q, m, a, c, w, at, me, xs, h, g))

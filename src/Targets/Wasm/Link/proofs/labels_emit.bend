# Link: a code names the labels of its expressions
# ================================================
#
# When the program uses each label that the code of an expression names (Us.Knows), it uses
# those of the expression (La.Labs), and those of the code that comes after it (exp).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./nums.bend as Nu
import ./table.bend as Tb
import ./uses.bend as Us
import ./labs.bend as La
import ./op_put.bend as OpPut
import ../../../../Shared/proofs/nums.bend as Nms

def Is() -> Data:
  List<&2, Em.Instr>

# One thing after another
# -----------------------

def join.of(-A: Data, -C: Data, -D: Data, a: A, s: K.P2(C, D)) -> K.P2(K.P2(A, C), D):
  (c, d) = s
  ((a, c), d)

# A and what comes after it, from which one gets C and D
def join(-A: Data, -B: Data, -C: Data, -D: Data, r: K.P2(A, B), f: B -> K.P2(C, D)) -> K.P2(K.P2(A, C), D):
  (a, b) = r
  join.of(A, C, D, a, f(b))

def then(-A: Data, -B: Data, -D: Data, r: K.P2(A, B), f: B -> D) -> K.P2(A, D):
  (a, b) = r
  (a, f(b))

def bool.id(b: Bool, -f: Bool -> Data, -A: Data, e0: {f(False{}) == A : Data}, e1: {f(True{}) == A : Data}, x: f(b)) -> A:
  match b:
    case False{}: (%e0 : _; x)
    case True{}: (%e1 : _; x)

def bool.to(b: Bool, -f: Bool -> Data, -A: Data, e0: {f(False{}) == A : Data}, e1: {f(True{}) == A : Data}, x: A) -> f(b):
  match b:
    case False{}: (%Equal.sym(Data, f(False{}), A, e0) : _; x)
    case True{}: (%Equal.sym(Data, f(True{}), A, e1) : _; x)

# Constants
# ---------

def ref(f: Nt.Fn, -hi: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Ref.put(hi, f, ps), n)) -> Us.Knows(ps, n):
  match f:
    case Nt.Fn.def{_, _, _}: h
    case Nt.Fn.rt{_}: h

def ptr.ctor(u: Bool, -k: Tb.Key(), -c: Nat, -d: Bool, -a: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Ptr.put(Nt.Cell.ctor{k, c}, d, u, a, ps), n)) -> K.P2(Nu.Used(n, k), Us.Knows(ps, n)):
  match u:
    case False{}: h
    case True{}: h

def ptr.other(u: Bool, t: Nt.Cell, -d: Bool, -a: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Ptr.put(t, d, u, a, ps), n)) -> K.P2(La.Cell.labs(n, t), Us.Knows(ps, n)):
  match u:
    case False{}:
      Nv.cell.at.f(0n, Type, t, c => Us.Knows(Em.Ptr.put(c, d, False{}, a, ps), n) -> K.P2(La.Cell.labs(n, c), Us.Knows(ps, n)), _ => Us.Knows(ps, n) -> K.P2(Unit, Us.Knows(ps, n)), _ => T => T, _ => h0 => (Unit{}, h0), {==}, +k => +c => h0 => ptr.ctor(False{}, k, c, d, a, ps, n, h0))(h)
    case True{}:
      Nv.cell.at.f(0n, Type, t, c => Us.Knows(Em.Ptr.put(c, d, True{}, a, ps), n) -> K.P2(La.Cell.labs(n, c), Us.Knows(ps, n)), _ => Us.Knows(ps, n) -> K.P2(Unit, Us.Knows(ps, n)), _ => T => T, _ => h0 => (Unit{}, h0), {==}, +k => +c => h0 => ptr.ctor(True{}, k, c, d, a, ps, n, h0))(h)

def ptr(t: Nt.Cell, -d: Bool, u: Bool, -a: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Ptr.put(t, d, u, a, ps), n)) -> K.P2(La.Cell.labs(n, t), Us.Knows(ps, n)):
  ptr.other(u, t, d, a, ps, n, h)

def lift.p2(-A: Data, -B: Data, h: K.P2(A, B)) -> K.P2(K.P2(A, Unit), B):
  (a, b) = h
  ((a, Unit{}), b)

type WdK is Data:
  WdK.ptr{t: Nt.Cell, d: Bool, a: Nat, u: Bool}
  WdK.lab{k: Tb.Key()}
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
    case Nt.Wd.hdr{c, f}: WdK.ref{Em.Hi(Em.Kind.hdr(c), 0), f}
    case Nt.Wd.arr{a, s, k, u}: WdK.arr{a, s, k, u}
    case _: WdK.plain{}

def WdK.d(wk: WdK, ps: Is(), n: Nu.Nums) -> Type:
  match wk:
    case WdK.ptr{t, d, a, u}: Us.Knows(Em.Ptr.put(t, d, u, Em.Eight(a), ps), n) -> K.P2(La.Cell.labs(n, t), Us.Knows(ps, n))
    case WdK.lab{k}: K.P2(Nu.Used(n, k), Us.Knows(ps, n)) -> K.P2(Nu.Used(n, k), Us.Knows(ps, n))
    case WdK.ref{hi, f}: Us.Knows(Em.Ref.put(hi, f, ps), n) -> K.P2(Unit, Us.Knows(ps, n))
    case WdK.arr{a, s, k, u}: Us.Knows(Em.Wd.put(Nt.Wd.arr{a, s, k, u}, ps), n) -> K.P2(Unit, Us.Knows(ps, n))
    case WdK.plain{}: Us.Knows(ps, n) -> K.P2(Unit, Us.Knows(ps, n))

def word.by(wk: WdK, +ps: Is(), +n: Nu.Nums) -> WdK.d(wk, ps, n):
  match wk:
    case WdK.ptr{t, +d, +a, +u}: h => ptr(t, d, u, Em.Eight(a), ps, n, h)
    case WdK.lab{_}: h => h
    case WdK.ref{+hi, +f}: h => (Unit{}, ref(f, hi, ps, n, h))
    case WdK.arr{+a, +s, +k, +u}: h => (Unit{}, bool.id(u, b => Us.Knows(Em.Wd.put(Nt.Wd.arr{a, s, k, b}, ps), n), Us.Knows(ps, n), {==}, {==}, h))
    case WdK.plain{}: h => (Unit{}, h)

def word(w: Nt.Wd, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Wd.put(w, ps), n)) -> K.P2(La.Wd.labs(n, w), Us.Knows(ps, n)):
  Nv.wd.at.f(Nms.n99(), Type, w, z => Us.Knows(Em.Wd.put(z, ps), n) -> K.P2(La.Wd.labs(n, z), Us.Knows(ps, n)), z => WdK.d(WdK.of(z), ps, n), _ => T => T, z => word.by(WdK.of(z), ps, n), {==}, Unit{})(h)

# Fields
# ------

def pair2(-A: Data, -B: Data, -C: Data, h: K.P2(A, K.P2(B, C))) -> K.P2(K.P2(A, K.P2(B, Unit)), C):
  (a, b) = h
  (c, d) = b
  ((a, (c, Unit{})), d)

def field(s: Nt.Special, i: Nat, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Field.put(s, i, t, ps), n)) -> K.P2(Us.Knows(Em.Field.put(s, i, 0, Nil{}), n), Us.Knows(ps, n)):
  match s i:
    case Nt.Special.none{} _: (Unit{}, h)
    case Nt.Special.zero{} _: pair2(Unit, Unit, Us.Knows(ps, n), h)
    case Nt.Special.succ{} _: pair2(Unit, Unit, Us.Knows(ps, n), h)
    case Nt.Special.wnil{} _: pair2(Unit, Unit, Us.Knows(ps, n), h)
    case Nt.Special.wcon{} 0n: pair2(Us.Knows(Em.Special.field(Nt.Special.wcon{}, 0n, 0, Nil{}), n), Unit, Us.Knows(ps, n), h)
    case Nt.Special.wcon{} 1n+_: pair2(Unit, Unit, Us.Knows(ps, n), h)
    case Nt.Special.u32{} _: pair2(Unit, Unit, Us.Knows(ps, n), h)

# Tests
# -----

def count.tail(c: Nat, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.count(c, ps), n)) -> Us.Knows(ps, n):
  match c:
    case 0n: h
    case 1n++p: bool.id(Nat.is_lt(p, 15n), b => Us.Knows(Em.Is.count.if(b, 1n+p, ps), n), Us.Knows(ps, n), {==}, {==}, h)

def count.swap(c: Nat, -qs: Is(), -n: Nu.Nums, g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.count(c, qs), n):
  match c:
    case 0n: g
    case 1n++p: bool.to(Nat.is_lt(p, 15n), b => Us.Knows(Em.Is.count.if(b, 1n+p, qs), n), Us.Knows(qs, n), {==}, {==}, g)

def ctor.tail(s: Nt.Special, -k: Tb.Key(), -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.ctor(s, k, t, ps), n)) -> Us.Knows(ps, n):
  match s:
    case Nt.Special.zero{}: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)
    case Nt.Special.succ{}: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)
    case Nt.Special.wnil{}: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)
    case Nt.Special.wcon{}: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)
    case Nt.Special.u32{}: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)
    case Nt.Special.none{}: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)

def ctor.swap(s: Nt.Special, -k: Tb.Key(), -t: U32, -u: U32, -ps: Is(), -qs: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.ctor(s, k, t, ps), n), g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.ctor(s, k, u, qs), n):
  match s:
    case Nt.Special.zero{}: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)
    case Nt.Special.succ{}: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)
    case Nt.Special.wnil{}: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)
    case Nt.Special.wcon{}: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)
    case Nt.Special.u32{}: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)
    case Nt.Special.none{}: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)

def cell.if.tail(b: Bool, -c: Nat, -k: Tb.Key(), -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell.if(b, c, k, ps), n)) -> Us.Knows(ps, n):
  match b:
    case True{}: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)
    case False{}: h

def cell.if.swap(b: Bool, -c: Nat, -k: Tb.Key(), -ps: Is(), -qs: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell.if(b, c, k, ps), n), g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.cell.if(b, c, k, qs), n):
  match b:
    case True{}: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)
    case False{}: g

def cell.tail(c: Nat, -k: Tb.Key(), -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell(c, k, ps), n)) -> Us.Knows(ps, n):
  match c:
    case 0n: K.p2.snd(Nu.Used(n, k), Us.Knows(ps, n), h)
    case 1n++p: cell.if.tail(Nat.is_lt(p, 15n), 1n+p, k, ps, n, h)

def cell.swap(c: Nat, -k: Tb.Key(), -ps: Is(), -qs: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell(c, k, ps), n), g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.cell(c, k, qs), n):
  match c:
    case 0n: (K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), h), g)
    case 1n++p: cell.if.swap(Nat.is_lt(p, 15n), 1n+p, k, ps, qs, n, h, g)

def fields.if(same: Bool, +c: Nat, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.fields.if(same, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.fields.if(same, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match same:
    case True{}: (count.swap(c, Em.Put.either(Nil{}), n, Unit{}), count.tail(c, Em.Put.either(ps), n, h))
    case False{}: (count.swap(c, Em.Put.both(Nil{}), n, Unit{}), count.tail(c, Em.Put.both(ps), n, h))

def fields(s: Nt.Special, +c: Nat, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.fields(s, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.fields(s, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match s:
    case Nt.Special.none{}: (count.swap(c, Nil{}, n, Unit{}), count.tail(c, ps, n, h))
    case Nt.Special.zero{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), c), c, t, ps, n, h)
    case Nt.Special.succ{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), c), c, t, ps, n, h)
    case Nt.Special.wnil{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), c), c, t, ps, n, h)
    case Nt.Special.wcon{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), c), c, t, ps, n, h)
    case Nt.Special.u32{}: fields.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), c), c, t, ps, n, h)

# the code after the first question of Is.exact
def Exact.more(+c: Nat, +k: Tb.Key(), +t: U32, ps: Is()) -> Is():
  Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(c, k, Em.Put.either(Em.Put.both(ps))))))

def exact.if(same: Bool, +s: Nt.Special, +k: Tb.Key(), +c: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Is.exact.if(same, s, k, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.exact.if(same, s, k, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match same:
    case True{}:
      +r = {ctor.tail(s, k, t, Exact.more(c, k, t, ps), n, h) : Us.Knows(Em.Is.cell(c, k, Em.Put.either(Em.Put.both(ps))), n)}
      (ctor.swap(s, k, t, 0, Exact.more(c, k, t, ps), Exact.more(c, k, 0, Nil{}), n, h, cell.swap(c, k, Em.Put.either(Em.Put.both(ps)), Em.Put.either(Em.Put.both(Nil{})), n, r, Unit{})), cell.tail(c, k, Em.Put.either(Em.Put.both(ps)), n, r))
    case False{}:
      (cell.swap(c, k, ps, Nil{}, n, h, Unit{}), cell.tail(c, k, ps, n, h))

def exact(s: Nt.Special, +k: Tb.Key(), +c: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Is.exact(s, k, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.exact(s, k, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match s:
    case Nt.Special.none{}: (cell.swap(c, k, ps, Nil{}, n, h, Unit{}), cell.tail(c, k, ps, n, h))
    case Nt.Special.zero{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), c), Nt.Special.zero{}, k, c, t, ps, n, h)
    case Nt.Special.succ{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), c), Nt.Special.succ{}, k, c, t, ps, n, h)
    case Nt.Special.wnil{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), c), Nt.Special.wnil{}, k, c, t, ps, n, h)
    case Nt.Special.wcon{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), c), Nt.Special.wcon{}, k, c, t, ps, n, h)
    case Nt.Special.u32{}: exact.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), c), Nt.Special.u32{}, k, c, t, ps, n, h)

def test.mid(o: Nt.Test, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Test.mid(o, t, ps), n)) -> K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), Us.Knows(ps, n)):
  Nv.test.at.f(Nms.n19(), Type, o,
    q => Us.Knows(Em.Test.mid(q, t, ps), n) -> K.P2(Us.Knows(Em.Test.mid(q, 0, Nil{}), n), Us.Knows(ps, n)),
    _ => Us.Knows(ps, n) -> K.P2(Unit, Us.Knows(ps, n)),
    _ => T => T, _ => h0 => (Unit{}, h0), {==},
    h0 => pair2(Nu.Used(n, Nt.Name.bool(True{})), Nu.Used(n, Nt.Name.bool(False{})), Us.Knows(ps, n), h0))(h)

type TFinK is Data:
  TFinK.ctor{k: Tb.Key()}
  TFinK.count{k: Tb.Key(), c: Nat}
  TFinK.exact{k: Tb.Key(), c: Nat}
  TFinK.lab{k: Tb.Key()}
  TFinK.rel{r: Nt.Rel}
  TFinK.plain{}

def TFinK.of(o: Nt.Test) -> TFinK:
  match o:
    case Nt.Test.ctor{k}: TFinK.ctor{k}
    case Nt.Test.count{k, c}: TFinK.count{k, c}
    case Nt.Test.exact{k, c}: TFinK.exact{k, c}
    case Nt.Test.lab{k}: TFinK.lab{k}
    case Nt.Test.rel{r}: TFinK.rel{r}
    case _: TFinK.plain{}

def TFinK.d(tk: TFinK, t: U32, ps: Is(), n: Nu.Nums) -> Type:
  match tk:
    case TFinK.ctor{+k}: Us.Knows(Em.Is.ctor(Nt.Special.of(k), k, t, ps), n) -> K.P2(Us.Knows(Em.Is.ctor(Nt.Special.of(k), k, 0, Nil{}), n), Us.Knows(ps, n))
    case TFinK.count{k, c}: Us.Knows(Em.Is.fields(Nt.Special.of(k), c, t, ps), n) -> K.P2(Us.Knows(Em.Is.fields(Nt.Special.of(k), c, 0, Nil{}), n), Us.Knows(ps, n))
    case TFinK.exact{+k, c}: Us.Knows(Em.Is.exact(Nt.Special.of(k), k, c, t, ps), n) -> K.P2(Us.Knows(Em.Is.exact(Nt.Special.of(k), k, c, 0, Nil{}), n), Us.Knows(ps, n))
    case TFinK.lab{k}: K.P2(Nu.Used(n, k), Us.Knows(ps, n)) -> K.P2(K.P2(Nu.Used(n, k), Unit), Us.Knows(ps, n))
    case TFinK.rel{r}: Us.Knows(Em.Rel.fin(r, ps), n) -> K.P2(Us.Knows(Em.Rel.fin(r, Nil{}), n), Us.Knows(ps, n))
    case TFinK.plain{}: Us.Knows(ps, n) -> K.P2(Unit, Us.Knows(ps, n))

def test.fin.rel(r: Nt.Rel, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Rel.fin(r, ps), n)) -> K.P2(Us.Knows(Em.Rel.fin(r, Nil{}), n), Us.Knows(ps, n)):
  match r:
    case Nt.Rel.eq{}: (Unit{}, h)
    case Nt.Rel.lt{}: (Unit{}, h)
    case Nt.Rel.bit{}: (Unit{}, h)

def test.fin.by(tk: TFinK, +t: U32, +ps: Is(), +n: Nu.Nums) -> TFinK.d(tk, t, ps, n):
  match tk:
    case TFinK.ctor{+k}: +h => (ctor.swap(Nt.Special.of(k), k, t, 0, ps, Nil{}, n, h, Unit{}), ctor.tail(Nt.Special.of(k), k, t, ps, n, h))
    case TFinK.count{+k, +c}: h => fields(Nt.Special.of(k), c, t, ps, n, h)
    case TFinK.exact{+k, +c}: +h => exact(Nt.Special.of(k), k, c, t, ps, n, h)
    case TFinK.lab{k}: h => lift.p2(Nu.Used(n, k), Us.Knows(ps, n), h)
    case TFinK.rel{r}: h => test.fin.rel(r, ps, n, h)
    case TFinK.plain{}: h => (Unit{}, h)

def test.fin(o: Nt.Test, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Test.fin(o, t, ps), n)) -> K.P2(Us.Knows(Em.Test.fin(o, 0, Nil{}), n), Us.Knows(ps, n)):
  Nv.test.at.f(Nms.n99(), Type, o,
    q => Us.Knows(Em.Test.fin(q, t, ps), n) -> K.P2(Us.Knows(Em.Test.fin(q, 0, Nil{}), n), Us.Knows(ps, n)),
    q => TFinK.d(TFinK.of(q), t, ps, n), _ => T => T, q => test.fin.by(TFinK.of(q), t, ps, n), {==}, Unit{})(h)

# Operations
# ----------

def prim.mid(p: Nt.Prim, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Prim.mid(p, ps), n)) -> K.P2(Us.Knows(Em.Prim.mid(p, Nil{}), n), Us.Knows(ps, n)):
  Nv.prim.at.f(Nms.n99(), Type, p,
    q => Us.Knows(Em.Prim.mid(q, ps), n) -> K.P2(Us.Knows(Em.Prim.mid(q, Nil{}), n), Us.Knows(ps, n)),
    _ => Us.Knows(ps, n) -> K.P2(Unit, Us.Knows(ps, n)), _ => T => T, _ => h0 => (Unit{}, h0), {==}, Unit{})(h)

type OpMidK is Data:
  OpMidK.prim{p: Nt.Prim}
  OpMidK.one{}
  OpMidK.plain{}

def OpMidK.of(o: Nt.Op) -> OpMidK:
  match o:
    case Nt.Op.prim{p}: OpMidK.prim{p}
    case Nt.Op.cons{}: OpMidK.one{}
    case Nt.Op.snoc{}: OpMidK.one{}
    case _: OpMidK.plain{}

def OpMidK.d(ok: OpMidK, ps: Is(), n: Nu.Nums) -> Type:
  match ok:
    case OpMidK.prim{p}: Us.Knows(Em.Prim.mid(p, ps), n) -> K.P2(Us.Knows(Em.Prim.mid(p, Nil{}), n), Us.Knows(ps, n))
    case OpMidK.one{}: K.P2(Nu.Used(n, Nt.Name.bool(True{})), Us.Knows(ps, n)) -> K.P2(K.P2(Nu.Used(n, Nt.Name.bool(True{})), Unit), Us.Knows(ps, n))
    case OpMidK.plain{}: Us.Knows(ps, n) -> K.P2(Unit, Us.Knows(ps, n))

def op.mid.by(ok: OpMidK, -ps: Is(), -n: Nu.Nums) -> OpMidK.d(ok, ps, n):
  match ok:
    case OpMidK.prim{p}: h => prim.mid(p, ps, n, h)
    case OpMidK.one{}: h => lift.p2(Nu.Used(n, Nt.Name.bool(True{})), Us.Knows(ps, n), h)
    case OpMidK.plain{}: h => (Unit{}, h)

def op.mid(o: Nt.Op, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Op.mid(o, ps), n)) -> K.P2(Us.Knows(Em.Op.mid(o, Nil{}), n), Us.Knows(ps, n)):
  Nv.op.at.f(Nms.n99(), Type, o,
    q => Us.Knows(Em.Op.mid(q, ps), n) -> K.P2(Us.Knows(Em.Op.mid(q, Nil{}), n), Us.Knows(ps, n)),
    q => OpMidK.d(OpMidK.of(q), ps, n), _ => T => T, q => op.mid.by(OpMidK.of(q), ps, n), {==}, Unit{})(h)

def prim.fin.count(c0: Nt.Count, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Prim.fin(Nt.Prim.u32_count{c0}, t, ps), n)) -> Us.Knows(ps, n):
  match c0:
    case Nt.Count.ones{}: h
    case Nt.Count.zeros{}: h
    case Nt.Count.log{}: h

def prim.fin(p: Nt.Prim, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Prim.fin(p, t, ps), n)) -> Us.Knows(ps, n):
  Nv.prim.at.f(Nms.n22(), Data, p,
    q => Us.Knows(Em.Prim.fin(q, t, ps), n), _ => Us.Knows(ps, n),
    _ => T => T -> Us.Knows(ps, n), _ => h0 => h0, {==},
    +c0 => h0 => prim.fin.count(c0, t, ps, n, h0))(h)

def op.fin(o: Nt.Op, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Op.fin(o, t, ps), n)) -> Us.Knows(ps, n):
  Nv.op.at.f(9n, Data, o,
    q => Us.Knows(Em.Op.fin(q, t, ps), n), _ => Us.Knows(ps, n),
    _ => T => T -> Us.Knows(ps, n), _ => h0 => h0, {==},
    +p => h0 => prim.fin(p, t, ps, n, h0))(h)

# Registers
# ---------

def hp.get(hp: Em.Hp, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Hp.get(hp, ps), n)) -> Us.Knows(ps, n):
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{_, +c}: bool.id(U32.is_zero(c), b => Us.Knows(Em.Put.more.if(b, c, ps), n), Us.Knows(ps, n), {==}, {==}, h)

def reg(i: Nat, +hp: Em.Hp, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Reg.put(i, hp, ps), n)) -> Us.Knows(ps, n):
  match i:
    case 0n: hp.get(hp, ps, n, h)
    case 1n+_: h

# Expressions
# -----------

# what the walk over an expression gives
def Has(+e: Nt.Exp, -ps: Is(), +n: Nu.Nums) -> Data:
  K.P2(La.Labs(e, n), Us.Knows(ps, n))

# the second word of a test or an operation, if it has one
def second(two: Bool, -y: Is() -> Is(), -qs: Is(), -G: Data, -n: Nu.Nums, h: Us.Knows(Em.Second.put(two, y, qs), n), iy: Us.Knows(y(qs), n) -> K.P2(G, Us.Knows(qs, n))) -> K.P2(La.Opt(two, G), Us.Knows(qs, n)):
  match two:
    case True{}: iy(h)
    case False{}: (Unit{}, h)

# the code of an operation after that of its first word
def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  OpPut.After(o, y, at, ps)

# the labels of an operation, but for those of its first word
def Rest(+o: Nt.Op, y: Nt.Exp, +n: Nu.Nums) -> Data:
  K.P2(Us.Knows(Em.Op.mid(o, Nil{}), n), La.Opt(Em.Op.is_two(o), La.Labs(y, n)))

def after(+o: Nt.Op, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(After(o, y, at, ps), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> K.P2(Rest(o, y, n), Us.Knows(ps, n)):
  +qs = Em.Op.fin(o, Em.At.tmp(at), ps)
  +zs = Em.Second.put(Em.Op.is_two(o), rs => Em.Exp.put(y, at, rs), qs)
  join(Us.Knows(Em.Op.mid(o, Nil{}), n), Us.Knows(zs, n), La.Opt(Em.Op.is_two(o), La.Labs(y, n)), Us.Knows(ps, n), op.mid(o, zs, n, h), a =>
    then(La.Opt(Em.Op.is_two(o), La.Labs(y, n)), Us.Knows(qs, n), Us.Knows(ps, n), second(Em.Op.is_two(o), rs => Em.Exp.put(y, at, rs), qs, La.Labs(y, n), n, a, b => iy(qs, b)), c => op.fin(o, Em.At.tmp(at), ps, n, c)))

def plain(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, r: Has(x, After(o, y, at, ps), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> Has(Nt.Exp.op{o, x, y}, ps, n):
  join(La.Labs(x, n), Us.Knows(After(o, y, at, ps), n), Rest(o, y, n), Us.Knows(ps, n), r, a => after(o, y, at, ps, n, a, iy))

# qs: a shorter code after that of the first word, which names no label
def short(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, -ps: Is(), +n: Nu.Nums, -qs: Is(), r: Has(x, qs, n), g: Rest(o, y, n), f: Us.Knows(qs, n) -> Us.Knows(ps, n)) -> Has(Nt.Exp.op{o, x, y}, ps, n):
  (lx, a) = r
  ((lx, g), f(a))

def op.go(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, v: OpPut.Put<o, x, y, at, ps>, h: Us.Knows(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), n), ix: @+qs: Is() -> Us.Knows(Em.Exp.put(x, at, qs), n) -> Has(x, qs, n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> Has(Nt.Exp.op{o, x, y}, ps, n):
  match v:
    case OpPut.Put.plain{ep}:
      plain(o, x, y, at, ps, n, ix(After(o, y, at, ps), (%ep : Us.Knows(_, n); h)), iy)
    case OpPut.Put.shln{+j, eo, ey, ep}:
      +qs = Em.Shift.by(Nat.is_lt(j, Nms.n32()), Em.Opcode.shl32{}, U32.from_nat(j), ps)
      %Equal.sym(Nt.Op, o, Nt.Op.prim{Nt.Prim.u32_shln{}}, eo) : Has(Nt.Exp.op{_, x, y}, ps, n)
      %Equal.sym(Nt.Exp, y, Nt.Exp.imm{Nt.Wd.nat{j}}, ey) : Has(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, _}, ps, n)
      short(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nat{j}}, ps, n, qs, ix(qs, (%ep : Us.Knows(_, n); h)), (Unit{}, Unit{}), a => bool.id(Nat.is_lt(j, Nms.n32()), b => Us.Knows(Em.Shift.by(b, Em.Opcode.shl32{}, U32.from_nat(j), ps), n), Us.Knows(ps, n), {==}, {==}, a))
    case OpPut.Put.shrn{+j, eo, ey, ep}:
      +qs = Em.Shift.by(Nat.is_lt(j, Nms.n32()), Em.Opcode.shr32{}, U32.from_nat(j), ps)
      %Equal.sym(Nt.Op, o, Nt.Op.prim{Nt.Prim.u32_shrn{}}, eo) : Has(Nt.Exp.op{_, x, y}, ps, n)
      %Equal.sym(Nt.Exp, y, Nt.Exp.imm{Nt.Wd.nat{j}}, ey) : Has(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, _}, ps, n)
      short(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nat{j}}, ps, n, qs, ix(qs, (%ep : Us.Knows(_, n); h)), (Unit{}, Unit{}), a => bool.id(Nat.is_lt(j, Nms.n32()), b => Us.Knows(Em.Shift.by(b, Em.Opcode.shr32{}, U32.from_nat(j), ps), n), Us.Knows(ps, n), {==}, {==}, a))
    case OpPut.Put.plus{+j, eo, ey, ep}:
      +qs = Em.Eight.put(j, Em.Put.add(ps))
      %Equal.sym(Nt.Op, o, Nt.Op.plus{}, eo) : Has(Nt.Exp.op{_, x, y}, ps, n)
      %Equal.sym(Nt.Exp, y, Nt.Exp.imm{Nt.Wd.num{j}}, ey) : Has(Nt.Exp.op{Nt.Op.plus{}, x, _}, ps, n)
      short(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.num{j}}, ps, n, qs, ix(qs, (%ep : Us.Knows(_, n); h)), (Unit{}, Unit{}), a => a)
    case OpPut.Put.minus{+j, eo, ey, ep}:
      +qs = Em.Eight.put(j, Em.Put.sub(ps))
      %Equal.sym(Nt.Op, o, Nt.Op.minus{}, eo) : Has(Nt.Exp.op{_, x, y}, ps, n)
      %Equal.sym(Nt.Exp, y, Nt.Exp.imm{Nt.Wd.num{j}}, ey) : Has(Nt.Exp.op{Nt.Op.minus{}, x, _}, ps, n)
      short(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.num{j}}, ps, n, qs, ix(qs, (%ep : Us.Knows(_, n); h)), (Unit{}, Unit{}), a => a)

# Exp.put has a shorter code for some operations of a constant
def op(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), n), ix: @+qs: Is() -> Us.Knows(Em.Exp.put(x, at, qs), n) -> Has(x, qs, n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) ->
  Has(Nt.Exp.op{o, x, y}, ps, n):
  op.go(o, y, x, at, ps, n, OpPut.put(o, y, x, at, ps), h, ix, iy)

# the labels of a test
def Asks(+o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +n: Nu.Nums) -> Data:
  K.P2(La.Labs(x, n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n))))

# the code of a test after that of its first word
def Test.after(+o: Nt.Test, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))

def test.last(+o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) ->
  K.P2(K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n)), Us.Knows(ps, n)):
  +qs = Em.Test.fin(o, Em.At.tmp(at), ps)
  join(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(qs, n), Us.Knows(Em.Test.fin(o, 0, Nil{}), n), Us.Knows(ps, n), second(Em.Test.is_two(o), rs => Em.Exp.put(y, at, rs), qs, La.Labs(y, n), n, h, c => iy(qs, c)), d => test.fin(o, Em.At.tmp(at), ps, n, d))

def asks(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, r: Has(x, Test.after(o, y, at, ps), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> K.P2(Asks(o, x, y, n), Us.Knows(ps, n)):
  +zs = Em.Second.put(Em.Test.is_two(o), rs => Em.Exp.put(y, at, rs), Em.Test.fin(o, Em.At.tmp(at), ps))
  join(La.Labs(x, n), Us.Knows(Test.after(o, y, at, ps), n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n))), Us.Knows(ps, n), r, a =>
    join(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), Us.Knows(zs, n), K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n)), Us.Knows(ps, n), test.mid(o, Em.At.tmp(at), zs, n, a), b => test.last(o, y, at, ps, n, b, iy)))

def branches(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, r: K.P2(Asks(o, x, y, n), Us.Knows(Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), n)),
  ia: Us.Knows(Em.Exp.put(a, at, Nil{}), n) -> Has(a, Nil{}, n), ib: Us.Knows(Em.Exp.put(b, at, Nil{}), n) -> Has(b, Nil{}, n)) -> Has(Nt.Exp.if{o, x, y, a, b}, ps, n):
  (t, k) = r
  (lx, t1) = t
  (m, t2) = t1
  (two, f) = t2
  (ka, k1) = k
  (kb, kp) = k1
  ((lx, (m, (two, (f, (K.p2.fst(La.Labs(a, n), Unit, ia(ka)), K.p2.fst(La.Labs(b, n), Unit, ib(kb))))))), kp)

# FACT: the program uses the labels of an expression, and of the code after it
def exp(e: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Exp.put(e, at, ps), n)) -> Has(e, ps, n):
  match e:
    case Nt.Exp.loc{_}: (Unit{}, h)
    case Nt.Exp.imm{w}: word(w, ps, n, h)
    case Nt.Exp.reg{i}: (Unit{}, reg(i, Em.At.hp(at), ps, n, h))
    case Nt.Exp.load{+x, +i}: exp(x, at, Em.Put.load(i, ps), n, h)
    case Nt.Exp.field{+k, +x, +i}:
      +s = Nt.Special.of(k)
      +qs = Em.Field.put(s, i, Em.At.tmp(at), ps)
      join(La.Labs(x, n), Us.Knows(qs, n), Us.Knows(Em.Field.put(s, i, 0, Nil{}), n), Us.Knows(ps, n), exp(x, at, qs, n, h), a => field(s, i, Em.At.tmp(at), ps, n, a))
    case Nt.Exp.byte{+x, +y}:
      +qs = Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))
      join(La.Labs(x, n), Us.Knows(Em.Exp.put(y, at, qs), n), La.Labs(y, n), Us.Knows(ps, n), exp(x, at, Em.Exp.put(y, at, qs), n, h), a => exp(y, at, qs, n, a))
    case Nt.Exp.op{+o, +x, +y}:
      op(o, y, x, at, ps, n, h, qs => a => exp(x, at, qs, n, a), qs => a => exp(y, at, qs, n, a))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +qs = Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)
      branches(o, x, y, a, b, at, ps, n, asks(o, x, y, at, qs, n, exp(x, at, Test.after(o, y, at, qs), n, h), rs => c => exp(y, at, rs, n, c)), c => exp(a, at, Nil{}, n, c), c => exp(b, at, Nil{}, n, c))

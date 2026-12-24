# flat: WASM size measure and its 128x bound over x86-64 code size
# ================================================================
#
# The Flat/proofs/bytes_* and weight_* libraries prove an upper bound on a WASM-like
# instruction-size measure (Code.size / Fun.size). Since every x86-64 instruction emitted
# by Object/impl.bend has a constant byte bound <= 128x its WASM measure (and 16 + 36 + 109
# <= 128 * 9 for each function's header + free-slot share + prologue/epilogue), the x86-64
# load of any function is at most 128 times its WASM load.

import Base
import ../../shared/leb.bend as Lb
import ../../shared/wasm/kit.bend as Kt
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Build/proofs/status_code.bend as Sc

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def swap(+n: Nat, +m: Nat, +a: Nat) -> {Nat.add(m, Nat.add(n, a)) == Nat.add(Nat.add(n, m), a) : Nat}:
  Sc.swap(n, m, a)

def le.mono.l(+a: Nat, +b: Nat, +c: Nat, h: Le(a, b)) -> Le(Nat.add(a, c), Nat.add(b, c)):
  Sc.le.mono.l(a, b, c, h)

# Numbers
# -------

def Sleb.room(n: Nat, +hi: U32, +lo: U32) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Lk.Room.if(U32.is_zero(hi) && U32.is_lt(lo, 64), u => Sleb.room(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)))

def High.size(hi: U32) -> Nat:
  1n+Sleb.room(5n, 0, U32.shrn(hi, 3n))

def Mask.size(m: Em.Mask) -> Nat:
  match m:
    case Em.Mask.none{}:
      1n
    case Em.Mask.aligned{}:
      1n
    case Em.Mask.high{}:
      5n
    case Em.Mask.no_data{}:
      6n

def Fn.size(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.def{_, _, _}:
      4n
    case Nt.Fn.rt{u}:
      Lk.Uleb.room(U32.from_nat(u))

def room.if(last: Bool, +m: Nat, +n: Nat, h: Le(m, n)) -> Le(Lk.Room.if(last, u => m), 1n+n):
  match last:
    case True{}:
      Kt.le.of_zero(n)
    case False{}:
      h

def sleb.le(n: Nat, +hi: U32, +lo: U32) -> Le(Sleb.room(n, hi, lo), n):
  match n:
    case 0n:
      {==}
    case 1n++p:
      room.if(U32.is_zero(hi) && U32.is_lt(lo, 64), Sleb.room(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)), p, sleb.le(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)))

def room.pos.if(last: Bool, +m: Nat) -> Le(1n, Lk.Room.if(last, u => m)):
  match last:
    case True{}:
      {==}
    case False{}:
      Kt.le.of_zero(m)

def uleb.pos(+x: U32) -> Le(1n, Lk.Uleb.room(x)):
  room.pos.if(U32.is_lt(x, 128), Lk.Uleb.room.go(4n, U32.shrn(x, 7n)))

def fn.pos(f: Nt.Fn) -> Le(1n, Fn.size(f)):
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      uleb.pos(U32.from_nat(u))

# Code & Function sizes (WASM measure)
# ------------------------------------

def Code.size(xs: List<&2, Em.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.get{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Code.size(rest))
    case Con{Em.Instr.op{_}, rest}:
      1n+Code.size(rest)
    case Con{Em.Instr.i64{hi, lo}, rest}:
      1n+Nat.add(Sleb.room(10n, hi, lo), Code.size(rest))
    case Con{Em.Instr.load{a}, rest}:
      2n+Nat.add(Lk.Uleb.room(a), Code.size(rest))
    case Con{Em.Instr.set{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Code.size(rest))
    case Con{Em.Instr.tee{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Code.size(rest))
    case Con{Em.Instr.store{a}, rest}:
      2n+Nat.add(Lk.Uleb.room(a), Code.size(rest))
    case Con{Em.Instr.if{a, b}, rest}:
      2n+Nat.add(Code.size(a), 1n+Nat.add(Code.size(b), 1n+Code.size(rest)))
    case Con{Em.Instr.ctor{_, _, _}, rest}:
      11n+Code.size(rest)
    case Con{Em.Instr.kind{_}, rest}:
      5n+Code.size(rest)
    case Con{Em.Instr.reg{_}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.reg_set{_}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.ref{hi, _, _, _}, rest}:
      5n+Nat.add(High.size(hi), Code.size(rest))
    case Con{Em.Instr.call{u, _}, rest}:
      1n+Nat.add(Lk.Uleb.room(u), Code.size(rest))
    case Con{Em.Instr.jump{f, _}, rest}:
      1n+Nat.add(Fn.size(f), Code.size(rest))
    case Con{Em.Instr.goto{y}, rest}:
      1n+Nat.add(Lk.Uleb.room(y), 1n+Code.size(rest))
    case Con{Em.Instr.mask{m}, rest}:
      1n+Nat.add(Mask.size(m), Code.size(rest))
    case Con{Em.Instr.i32{_}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.lab{_}, rest}:
      5n+Nat.add(High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Code.size(rest))
    case Con{Em.Instr.when{a}, rest}:
      2n+Nat.add(Code.size(a), 1n+Code.size(rest))
    case Con{Em.Instr.load8{}, rest}:
      3n+Code.size(rest)
    case Con{Em.Instr.store8{}, rest}:
      3n+Code.size(rest)
    case Con{Em.Instr.grow{}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.flat_load{}, rest}:
      4n+Code.size(rest)
    case Con{Em.Instr.flat_store{}, rest}:
      4n+Code.size(rest)
    case Con{Em.Instr.flat_grow{}, rest}:
      2n+Code.size(rest)

def Locals.size(ls: Maybe<&2, U32>) -> Nat:
  match ls:
    case None{}:
      1n
    case Some{n}:
      1n+Nat.add(Lk.Uleb.room(n), 1n)

def Fun.size(b: Em.Body) -> Nat:
  match b:
    case Em.Body{_, ls, xs}:
      Nat.add(Locals.size(ls), Nat.add(Code.size(xs), 1n))

# 128x bound: x86-64 size <= 128 * WASM size
# ------------------------------------------

def mul.add(+a: Nat, +b: Nat) -> {Nat.mul(128n, Nat.add(a, b)) == Nat.add(Nat.mul(128n, a), Nat.mul(128n, b)) : Nat}:
  Li.lineq([a, b], Li.Ex.mul{128n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{128n, Li.Ex.v{0n}}, Li.Ex.mul{128n, Li.Ex.v{1n}}}, {==})

def step1(+k: Nat, +m: Nat, +x: Nat, +y: Nat, hk: Le(k, Nat.mul(128n, m)), hr: Le(x, Nat.mul(128n, y))) -> Le(Nat.add(k, x), Nat.mul(128n, Nat.add(m, y))):
  Li.lin([k, m, x, y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{128n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.mul{128n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (hk, (hr, {==})))

def step2(+k: Nat, +a: Nat, +b: Nat, +x: Nat, +y: Nat, hk: Le(k, Nat.mul(128n, a)), hr: Le(x, Nat.mul(128n, y))) -> Le(Nat.add(k, x), Nat.mul(128n, Nat.add(a, Nat.add(b, y)))):
  Li.lin([k, a, b, x, y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.mul{128n, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.mul{128n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, {==}, (hk, (hr, {==})))

def step.call(+k: Nat, +b: Nat, +x: Nat, +y: Nat, hk: Le(k, 256n), hb: Le(1n, b), hr: Le(x, Nat.mul(128n, y))) -> Le(Nat.add(k, x), Nat.mul(128n, 1n+Nat.add(b, y))):
  Li.lin([k, b, x, y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{256n}}, Li.Hy{128n, Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{128n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, {==}, (hk, (hb, (hr, {==}))))

def code.le(xs: List<&2, Em.Instr>) -> Le(Sc.Code.size(xs), Nat.mul(128n, Code.size(xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.op{_}, +rest}:
      step1(68n, 1n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      step2(17n, 1n, Sleb.room(10n, hi, lo), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.mask{+m}, +rest}:
      step2(17n, 1n, Mask.size(m), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.i32{_}, +rest}:
      step1(13n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      step1(17n, 11n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.kind{_}, +rest}:
      step1(13n, 5n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.lab{_}, +rest}:
      step2(17n, 5n, High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.ref{+hi, _, _, _}, +rest}:
      step2(17n, 5n, High.size(hi), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.get{+i}, +rest}:
      step2(14n, 1n, Lk.Uleb.room(i), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.set{+i}, +rest}:
      step2(14n, 1n, Lk.Uleb.room(i), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.tee{+i}, +rest}:
      step2(14n, 1n, Lk.Uleb.room(i), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.reg{_}, +rest}:
      step1(14n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.reg_set{_}, +rest}:
      step1(14n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.load{+a}, +rest}:
      step2(25n, 2n, Lk.Uleb.room(a), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.store{+a}, +rest}:
      step2(25n, 2n, Lk.Uleb.room(a), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.load8{}, +rest}:
      step1(22n, 3n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.store8{}, +rest}:
      step1(21n, 3n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.grow{}, +rest}:
      step1(18n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.flat_load{}, +rest}:
      step1(25n, 4n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.flat_store{}, +rest}:
      step1(25n, 4n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.flat_grow{}, +rest}:
      step1(18n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.call{+u, _}, +rest}:
      step.call(164n, Lk.Uleb.room(u), Sc.Code.size(rest), Code.size(rest), {==}, uleb.pos(u), code.le(rest))
    case Con{Em.Instr.jump{+f, _}, +rest}:
      step.call(118n, Fn.size(f), Sc.Code.size(rest), Code.size(rest), {==}, fn.pos(f), code.le(rest))
    case Con{Em.Instr.goto{+y}, +rest}:
      Li.lin([Lk.Uleb.room(y), Sc.Code.size(rest), Code.size(rest)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{128n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{143n}, Li.Ex.v{1n}}, Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}}, {==}, (code.le(rest), {==}))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      Li.lin([Sc.Code.size(a), Code.size(a), Sc.Code.size(b), Code.size(b), Sc.Code.size(rest), Code.size(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{128n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.mul{128n, Li.Ex.v{5n}}}],
        Li.Ex.add{Li.Ex.k{21n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}},
        Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}}}}}},
        {==}, (code.le(a), (code.le(b), (code.le(rest), {==}))))
    case Con{Em.Instr.when{+a}, +rest}:
      Li.lin([Sc.Code.size(a), Code.size(a), Sc.Code.size(rest), Code.size(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{128n, Li.Ex.v{3n}}}],
        Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}},
        Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}},
        {==}, (code.le(a), (code.le(rest), {==})))

# FACT: every function's x86-64 load (52 + x86 code size) is <= 128 * its WASM load (7 + WASM code size)
def x86.le.wasm(b: Em.Body) -> Le(52n+Sc.Fun.size(b), Nat.mul(128n, 7n+Fun.size(b))):
  match b:
    case Em.Body{_, +ls, +xs}:
      Li.lin([Sc.Code.size(xs), Code.size(xs), Locals.size(ls)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}],
        Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{104n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5n}}}},
        Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1n}}}}},
        {==}, (code.le(xs), {==}))

def Fun.load(f: Nt.Fun) -> Nat:
  7n+Fun.size(Em.Fun.put(f))

def Sum(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Fun.load(Sl.Block.fun(b)), Sum(rest))

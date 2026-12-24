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
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/num_nat.bend as T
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
      step1(72n, 1n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      step2(25n, 1n, Sleb.room(10n, hi, lo), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.mask{+m}, +rest}:
      step2(25n, 1n, Mask.size(m), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.i32{_}, +rest}:
      step1(21n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      step1(25n, 11n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.kind{_}, +rest}:
      step1(21n, 5n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.lab{_}, +rest}:
      step2(25n, 5n, High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.ref{+hi, _, _, _}, +rest}:
      step2(25n, 5n, High.size(hi), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.get{+i}, +rest}:
      step2(30n, 1n, Lk.Uleb.room(i), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.set{+i}, +rest}:
      step2(30n, 1n, Lk.Uleb.room(i), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.tee{+i}, +rest}:
      step2(30n, 1n, Lk.Uleb.room(i), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.reg{_}, +rest}:
      step1(22n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.reg_set{_}, +rest}:
      step1(22n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.load{+a}, +rest}:
      step2(41n, 2n, Lk.Uleb.room(a), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.store{+a}, +rest}:
      step2(41n, 2n, Lk.Uleb.room(a), Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.load8{}, +rest}:
      step1(38n, 3n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.store8{}, +rest}:
      step1(37n, 3n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.grow{}, +rest}:
      step1(34n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.flat_load{}, +rest}:
      step1(41n, 4n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.flat_store{}, +rest}:
      step1(41n, 4n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.flat_grow{}, +rest}:
      step1(34n, 2n, Sc.Code.size(rest), Code.size(rest), {==}, code.le(rest))
    case Con{Em.Instr.call{+u, _}, +rest}:
      step.call(245n, Lk.Uleb.room(u), Sc.Code.size(rest), Code.size(rest), {==}, uleb.pos(u), code.le(rest))
    case Con{Em.Instr.jump{+f, _}, +rest}:
      step.call(191n, Fn.size(f), Sc.Code.size(rest), Code.size(rest), {==}, fn.pos(f), code.le(rest))
    case Con{Em.Instr.goto{+y}, +rest}:
      Li.lin([Lk.Uleb.room(y), Sc.Code.size(rest), Code.size(rest)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{128n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{224n}, Li.Ex.v{1n}}, Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}}, {==}, (code.le(rest), {==}))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      Li.lin([Sc.Code.size(a), Code.size(a), Sc.Code.size(b), Code.size(b), Sc.Code.size(rest), Code.size(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{128n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.mul{128n, Li.Ex.v{5n}}}],
        Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}},
        Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}}}}}},
        {==}, (code.le(a), (code.le(b), (code.le(rest), {==}))))
    case Con{Em.Instr.when{+a}, +rest}:
      Li.lin([Sc.Code.size(a), Code.size(a), Sc.Code.size(rest), Code.size(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{128n, Li.Ex.v{3n}}}],
        Li.Ex.add{Li.Ex.k{43n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}},
        Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}},
        {==}, (code.le(a), (code.le(rest), {==})))

# FACT: every function's x86-64 load (52 + x86 code size) is <= 128 * its WASM load (7 + WASM code size)
def x86.le.wasm(b: Em.Body) -> Le(52n+Sc.Fun.size(b), Nat.mul(128n, 7n+Fun.size(b))):
  match b:
    case Em.Body{_, +ls, +xs}:
      Li.lin([Sc.Code.size(xs), Code.size(xs), Locals.size(ls)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{128n, Li.Ex.v{1n}}}],
        Li.Ex.add{Li.Ex.k{52n}, Li.Ex.add{Li.Ex.k{110n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5n}}}},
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

# Push/set counter bound: 2 * Ob.Depth.ps <= WASM Code.size
# ---------------------------------------------------------

def sleb.pos(+hi: U32, +lo: U32) -> Le(1n, Sleb.room(10n, hi, lo)):
  room.pos.if(U32.is_zero(hi) && U32.is_lt(lo, 64), Sleb.room(9n, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)))

def mask.pos(m: Em.Mask) -> Le(1n, Mask.size(m)):
  match m:
    case Em.Mask.none{}:
      {==}
    case Em.Mask.aligned{}:
      {==}
    case Em.Mask.high{}:
      {==}
    case Em.Mask.no_data{}:
      {==}

def ps.inc.if(b: Bool, +ps: U32, h: {U32.is_lt(ps, 2147483648) == b : Bool}) -> Le(U32.to_nat(Ob.If.u32(b, u => U32.inc(ps), u => ps)), 1n+U32.to_nat(ps)):
  match b:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(U32.inc(ps)), 1n+U32.to_nat(ps), T.inc.to(ps, 2147483648, h)) : Le(_, 1n+U32.to_nat(ps))
      Kt.le.refl(1n+U32.to_nat(ps))
    case False{}:
      Kt.le.succ(U32.to_nat(ps), U32.to_nat(ps), Kt.le.refl(U32.to_nat(ps)))

def ps.inc.le(+ps: U32) -> Le(U32.to_nat(Ob.Ps.inc(ps)), 1n+U32.to_nat(ps)):
  ps.inc.if(U32.is_lt(ps, 2147483648), ps, {==})

def opcode.ps(op: Em.Opcode, +d: U32, +p: U32, +ps: U32) -> {Ob.Depth.ps(Ob.Opcode.depth(op, d, p, ps)) == ps : U32}:
  match op:
    case Em.Opcode.unreachable{}:
      {==}
    case Em.Opcode.return{}:
      {==}
    case Em.Opcode.select{}:
      {==}
    case Em.Opcode.eqz{}:
      {==}
    case Em.Opcode.eqz32{}:
      {==}
    case Em.Opcode.wrap{}:
      {==}
    case Em.Opcode.extend{}:
      {==}
    case Em.Opcode.extend_s{}:
      {==}
    case Em.Opcode.add{}:
      {==}
    case Em.Opcode.sub{}:
      {==}
    case Em.Opcode.mul{}:
      {==}
    case Em.Opcode.div{}:
      {==}
    case Em.Opcode.rem{}:
      {==}
    case Em.Opcode.and{}:
      {==}
    case Em.Opcode.or{}:
      {==}
    case Em.Opcode.xor{}:
      {==}
    case Em.Opcode.shl{}:
      {==}
    case Em.Opcode.shr{}:
      {==}
    case Em.Opcode.eq{}:
      {==}
    case Em.Opcode.lt{}:
      {==}
    case Em.Opcode.ge{}:
      {==}
    case Em.Opcode.ge_s{}:
      {==}
    case Em.Opcode.add32{}:
      {==}
    case Em.Opcode.sub32{}:
      {==}
    case Em.Opcode.mul32{}:
      {==}
    case Em.Opcode.and32{}:
      {==}
    case Em.Opcode.or32{}:
      {==}
    case Em.Opcode.shl32{}:
      {==}
    case Em.Opcode.shr32{}:
      {==}

def ps.step(+a: Nat, +b: Nat, +c: Nat, +k: Nat, +r: Nat, ha: Le(Nat.mul(2n, a), Nat.add(Nat.mul(2n, b), r)), hb: Le(b, 1n+c), hk: Le(2n, k)) -> Le(Nat.mul(2n, a), Nat.add(Nat.mul(2n, c), Nat.add(k, r))):
  Li.lin([a, b, c, k, r],
    [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{4n}}},
     Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.k{2n}, Li.Ex.v{3n}}],
    Li.Ex.mul{2n, Li.Ex.v{0n}},
    Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}},
    {==}, (ha, (hb, (hk, {==}))))

def ps.step2(+a: Nat, +b: Nat, +c: Nat, +k: Nat, +r: Nat, ha: Le(Nat.mul(2n, a), Nat.add(Nat.mul(2n, b), r)), hb: Le(b, 1n+c), hk: Le(1n, k)) -> Le(Nat.mul(2n, a), Nat.add(Nat.mul(2n, c), 1n+Nat.add(k, r))):
  Li.lin([a, b, c, k, r],
    [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{4n}}},
     Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.k{1n}, Li.Ex.v{3n}}],
    Li.Ex.mul{2n, Li.Ex.v{0n}},
    Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}},
    {==}, (ha, (hb, (hk, {==}))))

def ps.skip(+a: Nat, +c: Nat, +k: Nat, +r: Nat, ha: Le(Nat.mul(2n, a), Nat.add(Nat.mul(2n, c), r))) -> Le(Nat.mul(2n, a), Nat.add(Nat.mul(2n, c), Nat.add(k, r))):
  Li.lin([a, c, k, r],
    [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{3n}}}],
    Li.Ex.mul{2n, Li.Ex.v{0n}},
    Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}},
    {==}, (ha, {==}))

def ps.le.code(xs: List<&2, Em.Instr>, st: Ob.Depth) -> Le(Nat.mul(2n, U32.to_nat(Ob.Depth.ps(Ob.Code.depth(xs, st)))), Nat.add(Nat.mul(2n, U32.to_nat(Ob.Depth.ps(st))), Code.size(xs))):
  match xs st:
    case Nil{} Ob.Depth{_, _, +ps}:
      Li.lin([U32.to_nat(ps)], Nil{}, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, {==}, {==})
    case Con{Em.Instr.op{+op}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Opcode.depth(op, d, p, ps)
      +ih = ps.le.code(rest, s1)
      +ih2 = {(%opcode.ps(op, d, p, ps) : Le(Nat.mul(2n, U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1)))), Nat.add(Nat.mul(2n, U32.to_nat(_)), Code.size(rest))); ih) : Le(Nat.mul(2n, U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1)))), Nat.add(Nat.mul(2n, U32.to_nat(ps)), Code.size(rest)))}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 1n, Code.size(rest), ih2)
    case Con{Em.Instr.i64{+hi, +lo}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step2(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), Sleb.room(10n, hi, lo), Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), sleb.pos(hi, lo))
    case Con{Em.Instr.mask{+m}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step2(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), Mask.size(m), Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), mask.pos(m))
    case Con{Em.Instr.ctor{_, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), 11n, Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), {==})
    case Con{Em.Instr.kind{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), 5n, Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), {==})
    case Con{Em.Instr.lab{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), 5n, Nat.add(High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Code.size(rest)),
        ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Code.size(rest), ps.le.code(rest, s1)), ps.inc.le(ps), {==})
    case Con{Em.Instr.ref{+hi, _, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), 5n, Nat.add(High.size(hi), Code.size(rest)),
        ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), High.size(hi), Code.size(rest), ps.le.code(rest, s1)), ps.inc.le(ps), {==})
    case Con{Em.Instr.i32{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), 2n, Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), {==})
    case Con{Em.Instr.get{+i}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step2(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), Lk.Uleb.room(i), Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), uleb.pos(i))
    case Con{Em.Instr.set{+i}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)} : Ob.Depth}
      ps.step2(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), Lk.Uleb.room(i), Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), uleb.pos(i))
    case Con{Em.Instr.tee{+i}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{d, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 1n, Nat.add(Lk.Uleb.room(i), Code.size(rest)), ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), Lk.Uleb.room(i), Code.size(rest), ps.le.code(rest, s1)))
    case Con{Em.Instr.reg{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      ps.step(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), 2n, Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), {==})
    case Con{Em.Instr.reg_set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{U32.sub(d, 1), p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 2n, Code.size(rest), ps.le.code(rest, s1))
    case Con{Em.Instr.load{+a}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{d, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 2n, Nat.add(Lk.Uleb.room(a), Code.size(rest)), ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), Lk.Uleb.room(a), Code.size(rest), ps.le.code(rest, s1)))
    case Con{Em.Instr.store{+a}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{U32.sub(d, 2), p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 2n, Nat.add(Lk.Uleb.room(a), Code.size(rest)), ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), Lk.Uleb.room(a), Code.size(rest), ps.le.code(rest, s1)))
    case Con{Em.Instr.load8{}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{d, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 3n, Code.size(rest), ps.le.code(rest, s1))
    case Con{Em.Instr.store8{}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{U32.sub(d, 2), p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 3n, Code.size(rest), ps.le.code(rest, s1))
    case Con{Em.Instr.grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{d, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 2n, Code.size(rest), ps.le.code(rest, s1))
    case Con{Em.Instr.flat_load{}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{d, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 4n, Code.size(rest), ps.le.code(rest, s1))
    case Con{Em.Instr.flat_store{}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{U32.sub(d, 2), p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 4n, Code.size(rest), ps.le.code(rest, s1))
    case Con{Em.Instr.flat_grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{d, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 2n, Code.size(rest), ps.le.code(rest, s1))
    case Con{Em.Instr.call{+u, +k}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))
      ps.step2(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(ps), Lk.Uleb.room(u), Code.size(rest), ps.le.code(rest, s1), ps.inc.le(ps), uleb.pos(u))
    case Con{Em.Instr.jump{+f, _}, +rest} Ob.Depth{_, +p, +ps}:
      +s1 = {Ob.Depth{0, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 1n, Nat.add(Fn.size(f), Code.size(rest)), ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), Fn.size(f), Code.size(rest), ps.le.code(rest, s1)))
    case Con{Em.Instr.goto{+y}, +rest} Ob.Depth{_, +p, +ps}:
      +s1 = {Ob.Depth{0, p, ps} : Ob.Depth}
      ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 1n, Nat.add(Lk.Uleb.room(y), 1n+Code.size(rest)), ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), Lk.Uleb.room(y), 1n+Code.size(rest), ps.skip(U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))), U32.to_nat(ps), 1n, Code.size(rest), ps.le.code(rest, s1))))
    case Con{Em.Instr.if{+a, +b}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +s3 = Ob.Code.depth(rest, Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2)))
      Li.lin([U32.to_nat(Ob.Depth.ps(s3)), U32.to_nat(Ob.Depth.ps(s2)), U32.to_nat(Ob.Depth.ps(s1)), U32.to_nat(ps), Code.size(a), Code.size(b), Code.size(rest)],
        [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{6n}}},
         Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{5n}}},
         Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}],
        Li.Ex.mul{2n, Li.Ex.v{0n}},
        Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{6n}}}}}}},
        {==}, (ps.le.code(rest, Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2))), (ps.le.code(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), (ps.le.code(a, Ob.Depth{d0, p, ps}), {==}))))
    case Con{Em.Instr.when{+a}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      Li.lin([U32.to_nat(Ob.Depth.ps(s2)), U32.to_nat(Ob.Depth.ps(s1)), U32.to_nat(ps), Code.size(a), Code.size(rest)],
        [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{4n}}},
         Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.mul{2n, Li.Ex.v{0n}},
        Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}},
        {==}, (ps.le.code(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), (ps.le.code(a, Ob.Depth{d0, p, ps}), {==})))

def ps.le.xs(+xs: List<&2, Em.Instr>) -> Le(Nat.mul(2n, U32.to_nat(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})))), Code.size(xs)):
  ps.le.code(xs, Ob.Depth{0, 0, 0})

def Body.xs(b: Em.Body) -> List<&2, Em.Instr>:
  match b:
    case Em.Body{_, _, xs}:
      xs

def ps.le.body(b: Em.Body) -> Le(Nat.mul(2n, U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Body.xs(b), Ob.Depth{0, 0, 0})))), 7n+Fun.size(b)):
  match b:
    case Em.Body{_, +ls, +xs}:
      Li.lin([U32.to_nat(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0}))), Code.size(xs), Locals.size(ls)],
        [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}],
        Li.Ex.mul{2n, Li.Ex.v{0n}},
        Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1n}}}},
        {==}, (ps.le.xs(xs), {==}))

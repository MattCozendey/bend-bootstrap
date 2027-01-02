# Object: at most how many bytes a code is
# =========================================
#
# Code.size (status_code.bend) goes through the bits of each number. Code.most has a constant
# for each instruction instead: Bend evaluates it fast on all the code of the runtime.

import Base
import ../../shared/leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Link/impl.bend as Lk
import ./status_code.bend as Sc
import ../../../../Shared/proofs/split.bend as By
import ../../Flat/proofs/bytes_num.bend as Sbytes_

# Numbers
# -------

def room.le(n: Nat, +x: U32) -> Kt.Yes(Nat.is_le(Lk.Uleb.room.go(n, x), n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      Sbytes_.room.if(U32.is_lt(x, 128), Lk.Uleb.room.go(p, U32.shrn(x, 7n)), p, room.le(p, U32.shrn(x, 7n)))

def sleb.le(n: Nat, +hi: U32, +lo: U32) -> Kt.Yes(Nat.is_le(Sc.Sleb.room(n, hi, lo), n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Sc.sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo) : Kt.Yes(Nat.is_le(_, 1n+p))
      Sbytes_.room.if(U32.is_zero(hi) && U32.is_lt(lo, 64), Sc.Sleb.room(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)), p, sleb.le(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)))

# Codes
# -----

# an operation on floats
def Flo.most(js: List<&2, Fo.Is>) -> Nat:
  match js:
    case Nil{}:
      0n
    case Con{Fo.Is.op{_}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.wrap{}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.from{}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.bits{}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.wide{}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.and{}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.less{}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.pick{}, rest}:
      1n+Flo.most(rest)
    case Con{Fo.Is.set{}, rest}:
      6n+Flo.most(rest)
    case Con{Fo.Is.tee{}, rest}:
      6n+Flo.most(rest)
    case Con{Fo.Is.get{}, rest}:
      6n+Flo.most(rest)
    case Con{Fo.Is.num{_, _}, rest}:
      11n+Flo.most(rest)

def flo.le(js: List<&2, Fo.Is>, +t: U32) -> Kt.Yes(Nat.is_le(Sc.Flo.size(js, t), Flo.most(js))):
  match js:
    case Nil{}:
      {==}
    case Con{Fo.Is.op{_}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.wrap{}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.from{}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.bits{}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.wide{}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.and{}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.less{}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.pick{}, +rest}:
      flo.le(rest, t)
    case Con{Fo.Is.set{}, +rest}:
      Kt.both.le(Lk.Uleb.room(t), Sc.Flo.size(rest, t), 5n, Flo.most(rest), room.le(5n, t), flo.le(rest, t))
    case Con{Fo.Is.tee{}, +rest}:
      Kt.both.le(Lk.Uleb.room(t), Sc.Flo.size(rest, t), 5n, Flo.most(rest), room.le(5n, t), flo.le(rest, t))
    case Con{Fo.Is.get{}, +rest}:
      Kt.both.le(Lk.Uleb.room(t), Sc.Flo.size(rest, t), 5n, Flo.most(rest), room.le(5n, t), flo.le(rest, t))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      Kt.both.le(Sc.Sleb.room(10n, hi, lo), Sc.Flo.size(rest, t), 10n, Flo.most(rest), sleb.le(10n, hi, lo), flo.le(rest, t))

# at most how many bytes the code xs is
def Code.most(xs: List<&2, Em.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.get{_}, rest}:
      6n+Code.most(rest)
    case Con{Em.Instr.op{_}, rest}:
      1n+Code.most(rest)
    case Con{Em.Instr.i64{_, _}, rest}:
      11n+Code.most(rest)
    case Con{Em.Instr.load{_}, rest}:
      7n+Code.most(rest)
    case Con{Em.Instr.set{_}, rest}:
      6n+Code.most(rest)
    case Con{Em.Instr.tee{_}, rest}:
      6n+Code.most(rest)
    case Con{Em.Instr.store{_}, rest}:
      7n+Code.most(rest)
    case Con{Em.Instr.if{a, b}, rest}:
      2n+Nat.add(Code.most(a), 1n+Nat.add(Code.most(b), 1n+Code.most(rest)))
    case Con{Em.Instr.ctor{_, _, _}, rest}:
      11n+Code.most(rest)
    case Con{Em.Instr.kind{_}, rest}:
      5n+Code.most(rest)
    case Con{Em.Instr.reg{_}, rest}:
      2n+Code.most(rest)
    case Con{Em.Instr.reg_set{_}, rest}:
      2n+Code.most(rest)
    case Con{Em.Instr.ref{_, _, _, _}, rest}:
      11n+Code.most(rest)
    case Con{Em.Instr.call{_}, rest}:
      6n+Code.most(rest)
    case Con{Em.Instr.br{_}, rest}:
      6n+Code.most(rest)
    case Con{Em.Instr.jump{_}, rest}:
      6n+Code.most(rest)
    case Con{Em.Instr.goto{_}, rest}:
      7n+Code.most(rest)
    case Con{Em.Instr.mask{_}, rest}:
      7n+Code.most(rest)
    case Con{Em.Instr.i32{_}, rest}:
      2n+Code.most(rest)
    case Con{Em.Instr.lab{_}, rest}:
      11n+Code.most(rest)
    case Con{Em.Instr.when{a}, rest}:
      2n+Nat.add(Code.most(a), 1n+Code.most(rest))
    case Con{Em.Instr.loop{a}, rest}:
      2n+Nat.add(Code.most(a), 1n+Code.most(rest))
    case Con{Em.Instr.load8{}, rest}:
      3n+Code.most(rest)
    case Con{Em.Instr.store8{}, rest}:
      3n+Code.most(rest)
    case Con{Em.Instr.grow{}, rest}:
      2n+Code.most(rest)
    case Con{Em.Instr.flat_load{}, rest}:
      4n+Code.most(rest)
    case Con{Em.Instr.flat_store{}, rest}:
      4n+Code.most(rest)
    case Con{Em.Instr.flo{o, _}, rest}:
      Nat.add(Flo.most(Fo.Flo.code(o)), Code.most(rest))
    case Con{Em.Instr.flat_grow{}, rest}:
      2n+Code.most(rest)

# FACT
def code.le(xs: List<&2, Em.Instr>) -> Kt.Yes(Nat.is_le(Sc.Code.size(xs), Code.most(xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.get{+i}, +rest}:
      Kt.both.le(Lk.Uleb.room(i), Sc.Code.size(rest), 5n, Code.most(rest), room.le(5n, i), code.le(rest))
    case Con{Em.Instr.op{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      Kt.both.le(Sc.Sleb.room(10n, hi, lo), Sc.Code.size(rest), 10n, Code.most(rest), sleb.le(10n, hi, lo), code.le(rest))
    case Con{Em.Instr.load{+a}, +rest}:
      Kt.both.le(Lk.Uleb.room(a), Sc.Code.size(rest), 5n, Code.most(rest), room.le(5n, a), code.le(rest))
    case Con{Em.Instr.set{+i}, +rest}:
      Kt.both.le(Lk.Uleb.room(i), Sc.Code.size(rest), 5n, Code.most(rest), room.le(5n, i), code.le(rest))
    case Con{Em.Instr.tee{+i}, +rest}:
      Kt.both.le(Lk.Uleb.room(i), Sc.Code.size(rest), 5n, Code.most(rest), room.le(5n, i), code.le(rest))
    case Con{Em.Instr.store{+a}, +rest}:
      Kt.both.le(Lk.Uleb.room(a), Sc.Code.size(rest), 5n, Code.most(rest), room.le(5n, a), code.le(rest))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      Kt.both.le(Sc.Code.size(a), 1n+Nat.add(Sc.Code.size(b), 1n+Sc.Code.size(rest)), Code.most(a), 1n+Nat.add(Code.most(b), 1n+Code.most(rest)), code.le(a), Kt.both.le(Sc.Code.size(b), 1n+Sc.Code.size(rest), Code.most(b), 1n+Code.most(rest), code.le(b), code.le(rest)))
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      code.le(rest)
    case Con{Em.Instr.kind{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.reg{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.reg_set{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.ref{+hi, _, _, _}, +rest}:
      Kt.both.le(Sc.High.size(hi), Sc.Code.size(rest), 6n, Code.most(rest), sleb.le(5n, 0, U32.shrn(hi, 3n)), code.le(rest))
    case Con{Em.Instr.call{+u}, +rest}:
      Kt.both.le(Lk.Uleb.room(u), Sc.Code.size(rest), 5n, Code.most(rest), room.le(5n, u), code.le(rest))
    case Con{Em.Instr.br{+u}, +rest}:
      Kt.both.le(Lk.Uleb.room(u), Sc.Code.size(rest), 5n, Code.most(rest), room.le(5n, u), code.le(rest))
    case Con{Em.Instr.jump{+f}, +rest}:
      Kt.both.le(Sc.Fn.size(f), Sc.Code.size(rest), 5n, Code.most(rest), {\{Nt.Fn.def: _ => _ => _ => {==}; \{Nt.Fn.rt: u2 => room.le(5n, U32.from_nat(u2)); \{}}} : @f2: Nt.Fn -> Kt.Yes(Nat.is_le(Sc.Fn.size(f2), 5n))}(f), code.le(rest))
    case Con{Em.Instr.goto{+y}, +rest}:
      Kt.both.le(Lk.Uleb.room(y), 1n+Sc.Code.size(rest), 5n, 1n+Code.most(rest), room.le(5n, y), code.le(rest))
    case Con{Em.Instr.mask{+m}, +rest}:
      Kt.both.le(Sc.Mask.size(m), Sc.Code.size(rest), 6n, Code.most(rest), {\{Em.Mask.none: {==}; \{Em.Mask.aligned: {==}; \{Em.Mask.high: {==}; \{Em.Mask.no_data: {==}; \{Em.Mask.no_u: {==}; \{}}}}}} : @m2: Em.Mask -> Kt.Yes(Nat.is_le(Sc.Mask.size(m2), 6n))}(m), code.le(rest))
    case Con{Em.Instr.i32{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.lab{_}, +rest}:
      Kt.both.le(Sc.size.Hi(), Sc.Code.size(rest), 6n, Code.most(rest), sleb.le(5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n)), code.le(rest))
    case Con{Em.Instr.when{+a}, +rest}:
      Kt.both.le(Sc.Code.size(a), 1n+Sc.Code.size(rest), Code.most(a), 1n+Code.most(rest), code.le(a), code.le(rest))
    case Con{Em.Instr.loop{+a}, +rest}:
      Kt.both.le(Sc.Code.size(a), 1n+Sc.Code.size(rest), Code.most(a), 1n+Code.most(rest), code.le(a), code.le(rest))
    case Con{Em.Instr.load8{}, +rest}:
      code.le(rest)
    case Con{Em.Instr.store8{}, +rest}:
      code.le(rest)
    case Con{Em.Instr.grow{}, +rest}:
      code.le(rest)
    case Con{Em.Instr.flat_load{}, +rest}:
      code.le(rest)
    case Con{Em.Instr.flat_store{}, +rest}:
      code.le(rest)
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      Kt.both.le(Sc.Flo.size(Fo.Flo.code(o), t), Sc.Code.size(rest), Flo.most(Fo.Flo.code(o)), Code.most(rest), flo.le(Fo.Flo.code(o), t), code.le(rest))
    case Con{Em.Instr.flat_grow{}, +rest}:
      code.le(rest)

# at most how many bytes the function b is, with its size before it
def Fun.most(b: Em.Body) -> Nat:
  match b:
    case Em.Body{_, _, xs}:
      13n+Code.most(xs)

def Funs.most(fs: List<&2, Em.Body>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(Fun.most(f), Funs.most(rest))

def sized.le(+n: Nat, +m: Nat, h: Kt.Yes(Nat.is_le(n, m))) -> Kt.Yes(Nat.is_le(Lk.Sized.room(n), 5n+m)):
  Kt.both.le(Lk.Uleb.room(U32.from_nat(n)), n, 5n, m, room.le(5n, U32.from_nat(n)), h)

def fun.le(b: Em.Body) -> Kt.Yes(Nat.is_le(Lk.Sized.room(Sc.Fun.size(b)), Fun.most(b))):
  match b:
    case Em.Body{_, +ls, +xs}:
      +c = Nat.add(Sc.Code.size(xs), 1n)
      sized.le(Nat.add(Sc.Locals.size(ls), c), 8n+Code.most(xs), Kt.both.le(Sc.Locals.size(ls), c, 7n, 1n+Code.most(xs), By.maybe(U32, ls, ls2 => Kt.Yes(Nat.is_le(Sc.Locals.size(ls2), 7n)), {==}, +n => Kt.both.le(Lk.Uleb.room(n), 1n, 5n, 1n, room.le(5n, n), {==})), (%Kt.add.comm(1n, Sc.Code.size(xs)) : Kt.Yes(Nat.is_le(_, 1n+Code.most(xs))); code.le(xs))))

# Object: at most how many bytes a code is
# =========================================
#
# Code.size (status_code.bend) goes through the bits of each number. Code.most has a constant
# for each instruction instead: Bend evaluates it fast on all the code of the runtime.

import Base
import ../../shared/leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Link/impl.bend as Lk
import ./status_code.bend as Sc

def le.two(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  Kt.le.trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), Sc.le.mono.l(a, b, c, h), Kt.le.mono(b, c, d, g))

# Numbers
# -------

def room.if(last: Bool, +m: Nat, +n: Nat, h: {Nat.is_le(m, n) == True{} : Bool}) -> {Nat.is_le(Lk.Room.if(last, u => m), 1n+n) == True{} : Bool}:
  match last:
    case True{}:
      Kt.le.of_zero(n)
    case False{}:
      h

def room.le(n: Nat, +x: U32) -> {Nat.is_le(Lk.Uleb.room.go(n, x), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      room.if(U32.is_lt(x, 128), Lk.Uleb.room.go(p, U32.shrn(x, 7n)), p, room.le(p, U32.shrn(x, 7n)))

def sleb.le(n: Nat, +hi: U32, +lo: U32) -> {Nat.is_le(Sc.Sleb.room(n, hi, lo), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Sc.sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo) : {Nat.is_le(_, 1n+p) == True{} : Bool}
      room.if(U32.is_zero(hi) && U32.is_lt(lo, 64), Sc.Sleb.room(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)), p, sleb.le(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)))

def fn.le(f: Nt.Fn) -> {Nat.is_le(Sc.Fn.size(f), 5n) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      room.le(5n, U32.from_nat(u))

def mask.le(m: Em.Mask) -> {Nat.is_le(Sc.Mask.size(m), 6n) == True{} : Bool}:
  match m:
    case Em.Mask.none{}:
      {==}
    case Em.Mask.aligned{}:
      {==}
    case Em.Mask.high{}:
      {==}
    case Em.Mask.no_data{}:
      {==}
    case Em.Mask.no_u{}:
      {==}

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

def flo.le(js: List<&2, Fo.Is>, +t: U32) -> {Nat.is_le(Sc.Flo.size(js, t), Flo.most(js)) == True{} : Bool}:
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
      le.two(Lk.Uleb.room(t), 5n, Sc.Flo.size(rest, t), Flo.most(rest), room.le(5n, t), flo.le(rest, t))
    case Con{Fo.Is.tee{}, +rest}:
      le.two(Lk.Uleb.room(t), 5n, Sc.Flo.size(rest, t), Flo.most(rest), room.le(5n, t), flo.le(rest, t))
    case Con{Fo.Is.get{}, +rest}:
      le.two(Lk.Uleb.room(t), 5n, Sc.Flo.size(rest, t), Flo.most(rest), room.le(5n, t), flo.le(rest, t))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      le.two(Sc.Sleb.room(10n, hi, lo), 10n, Sc.Flo.size(rest, t), Flo.most(rest), sleb.le(10n, hi, lo), flo.le(rest, t))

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
def code.le(xs: List<&2, Em.Instr>) -> {Nat.is_le(Sc.Code.size(xs), Code.most(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.get{+i}, +rest}:
      le.two(Lk.Uleb.room(i), 5n, Sc.Code.size(rest), Code.most(rest), room.le(5n, i), code.le(rest))
    case Con{Em.Instr.op{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      le.two(Sc.Sleb.room(10n, hi, lo), 10n, Sc.Code.size(rest), Code.most(rest), sleb.le(10n, hi, lo), code.le(rest))
    case Con{Em.Instr.load{+a}, +rest}:
      le.two(Lk.Uleb.room(a), 5n, Sc.Code.size(rest), Code.most(rest), room.le(5n, a), code.le(rest))
    case Con{Em.Instr.set{+i}, +rest}:
      le.two(Lk.Uleb.room(i), 5n, Sc.Code.size(rest), Code.most(rest), room.le(5n, i), code.le(rest))
    case Con{Em.Instr.tee{+i}, +rest}:
      le.two(Lk.Uleb.room(i), 5n, Sc.Code.size(rest), Code.most(rest), room.le(5n, i), code.le(rest))
    case Con{Em.Instr.store{+a}, +rest}:
      le.two(Lk.Uleb.room(a), 5n, Sc.Code.size(rest), Code.most(rest), room.le(5n, a), code.le(rest))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      le.two(Sc.Code.size(a), Code.most(a), 1n+Nat.add(Sc.Code.size(b), 1n+Sc.Code.size(rest)), 1n+Nat.add(Code.most(b), 1n+Code.most(rest)), code.le(a), le.two(Sc.Code.size(b), Code.most(b), 1n+Sc.Code.size(rest), 1n+Code.most(rest), code.le(b), code.le(rest)))
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      code.le(rest)
    case Con{Em.Instr.kind{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.reg{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.reg_set{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.ref{+hi, _, _, _}, +rest}:
      le.two(Sc.High.size(hi), 6n, Sc.Code.size(rest), Code.most(rest), sleb.le(5n, 0, U32.shrn(hi, 3n)), code.le(rest))
    case Con{Em.Instr.call{+u}, +rest}:
      le.two(Lk.Uleb.room(u), 5n, Sc.Code.size(rest), Code.most(rest), room.le(5n, u), code.le(rest))
    case Con{Em.Instr.br{+u}, +rest}:
      le.two(Lk.Uleb.room(u), 5n, Sc.Code.size(rest), Code.most(rest), room.le(5n, u), code.le(rest))
    case Con{Em.Instr.jump{+f}, +rest}:
      le.two(Sc.Fn.size(f), 5n, Sc.Code.size(rest), Code.most(rest), fn.le(f), code.le(rest))
    case Con{Em.Instr.goto{+y}, +rest}:
      le.two(Lk.Uleb.room(y), 5n, 1n+Sc.Code.size(rest), 1n+Code.most(rest), room.le(5n, y), code.le(rest))
    case Con{Em.Instr.mask{+m}, +rest}:
      le.two(Sc.Mask.size(m), 6n, Sc.Code.size(rest), Code.most(rest), mask.le(m), code.le(rest))
    case Con{Em.Instr.i32{_}, +rest}:
      code.le(rest)
    case Con{Em.Instr.lab{_}, +rest}:
      le.two(Sc.High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), 6n, Sc.Code.size(rest), Code.most(rest), sleb.le(5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n)), code.le(rest))
    case Con{Em.Instr.when{+a}, +rest}:
      le.two(Sc.Code.size(a), Code.most(a), 1n+Sc.Code.size(rest), 1n+Code.most(rest), code.le(a), code.le(rest))
    case Con{Em.Instr.loop{+a}, +rest}:
      le.two(Sc.Code.size(a), Code.most(a), 1n+Sc.Code.size(rest), 1n+Code.most(rest), code.le(a), code.le(rest))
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
      le.two(Sc.Flo.size(Fo.Flo.code(o), t), Flo.most(Fo.Flo.code(o)), Sc.Code.size(rest), Code.most(rest), flo.le(Fo.Flo.code(o), t), code.le(rest))
    case Con{Em.Instr.flat_grow{}, +rest}:
      code.le(rest)

# Functions
# ---------

def locals.le(ls: Maybe<&2, U32>) -> {Nat.is_le(Sc.Locals.size(ls), 7n) == True{} : Bool}:
  match ls:
    case None{}:
      {==}
    case Some{+n}:
      le.two(Lk.Uleb.room(n), 5n, 1n, 1n, room.le(5n, n), {==})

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

def sized.le(+n: Nat, +m: Nat, h: {Nat.is_le(n, m) == True{} : Bool}) -> {Nat.is_le(Lk.Sized.room(n), 5n+m) == True{} : Bool}:
  le.two(Lk.Uleb.room(U32.from_nat(n)), 5n, n, m, room.le(5n, U32.from_nat(n)), h)

def fun.le(b: Em.Body) -> {Nat.is_le(Lk.Sized.room(Sc.Fun.size(b)), Fun.most(b)) == True{} : Bool}:
  match b:
    case Em.Body{_, +ls, +xs}:
      +c = Nat.add(Sc.Code.size(xs), 1n)
      sized.le(Nat.add(Sc.Locals.size(ls), c), 8n+Code.most(xs), le.two(Sc.Locals.size(ls), 7n, c, 1n+Code.most(xs), locals.le(ls),
        (%Kt.add.comm(1n, Sc.Code.size(xs)) : {Nat.is_le(_, 1n+Code.most(xs)) == True{} : Bool}; code.le(xs))))

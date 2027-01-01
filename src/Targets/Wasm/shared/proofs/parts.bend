# Facts about Wasm: bytes in two parts
# ====================================
#
# The bytes of code or of a number, written before the bytes s and then r, are
# those written before s, then r.

import Base
import ../bytes.bend as By
import ../../../../Shared/shared.bend as Sd
import ../leb.bend as Lb
import ./leb.bend as L
import ./fixed.bend as Fx
import ../flo.bend as Fo
import ./code.bend as C
import ../../../../Shared/proofs/u32.bend as U321

def app(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), xs, ys)

def con.eq(-b: Word(8n), -s: List<&2, Word(8n)>, -t: List<&2, Word(8n)>, h: {s == t : List<&2, Word(8n)>}) -> {Con{b, s} == Con{b, t} : List<&2, Word(8n)>}:
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, l => Con{b, l}, s, t, h)

def leb.if(z: Bool, -b: U32, -s: List<&2, Word(8n)>, -r: List<&2, Word(8n)>, -more: List<&2, Word(8n)> -> List<&2, Word(8n)>, h: {more(app(s, r)) == app(more(s), r) : List<&2, Word(8n)>}) ->
  {Lb.Leb.if(~Word(8n), ~By.Put, z, b, app(s, r), more) == app(Lb.Leb.if(~Word(8n), ~By.Put, z, b, s, more), r) : List<&2, Word(8n)>}:
  match z:
    case True{}:
      {==}
    case False{}:
      con.eq(Sd.Byte.from_u32(U32.or(b, 128)), more(app(s, r)), app(more(s), r), h)

def uleb.go(n: Nat, +x: U32, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) ->
  {Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, app(s, r)) == app(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, s), r) : List<&2, Word(8n)>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %L.unsigned.if(p, U32.is_lt(x, 128), x, app(s, r)) : {_ == app(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+p, x, s), r) : List<&2, Word(8n)>}
      %L.unsigned.if(p, U32.is_lt(x, 128), x, s) : {Lb.Leb.if(~Word(8n), ~By.Put, U32.is_lt(x, 128), U32.and(x, 127), app(s, r), m => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), m)) == app(_, r) : List<&2, Word(8n)>}
      leb.if(U32.is_lt(x, 128), U32.and(x, 127), s, r, m => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), m), uleb.go(p, U32.shrn(x, 7n), s, r))

def uleb(+x: U32, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {L.Uleb(x, app(s, r)) == app(L.Uleb(x, s), r) : List<&2, Word(8n)>}:
  uleb.go(5n, x, s, r)

def sleb.go(n: Nat, +hi: U32, +lo: U32, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) ->
  {Lb.Leb.signed.go(~Word(8n), ~By.Put, n, hi, lo, app(s, r)) == app(Lb.Leb.signed.go(~Word(8n), ~By.Put, n, hi, lo, s), r) : List<&2, Word(8n)>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %L.signed.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, app(s, r)) : {_ == app(Lb.Leb.signed.go(~Word(8n), ~By.Put, 1n+p, hi, lo, s), r) : List<&2, Word(8n)>}
      %L.signed.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, s) : {Lb.Leb.if(~Word(8n), ~By.Put, U32.is_zero(hi) && U32.is_lt(lo, 64), U32.and(lo, 127), app(s, r), m => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), m)) == app(_, r) : List<&2, Word(8n)>}
      leb.if(U32.is_zero(hi) && U32.is_lt(lo, 64), U32.and(lo, 127), s, r, m => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), m),
        sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s, r))

def sleb(+hi: U32, +lo: U32, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {L.Sleb(hi, lo, app(s, r)) == app(L.Sleb(hi, lo, s), r) : List<&2, Word(8n)>}:
  sleb.go(10n, hi, lo, s, r)

def ten(n: Nat, +hi: U32, +lo: U32, +g: Bool, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Fx.Ten(n, hi, lo, g, app(s, r)) == app(Fx.Ten(n, hi, lo, g, s), r) : List<&2, Word(8n)>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      con.eq(Sd.Byte.from_u32(Lb.Leb.more(lo)), Fx.Ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), g, app(s, r)), app(Fx.Ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), g, s), r),
        ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), g, s, r))

def low(+hi: U32, +x: U32, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Fx.Low(hi, x, app(s, r)) == app(Fx.Low(hi, x, s), r) : List<&2, Word(8n)>}:
  %Equal.sym(List<&2, Word(8n)>, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), app(s, r)), app(Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), s), r), sleb.go(5n, 0, U32.shrn(hi, 3n), s, r)) :
    {Fx.Low4(x, U321.Put(128, _)) == app(Fx.Low(hi, x, s), r) : List<&2, Word(8n)>}
  {==}

def mask(k: C.Mask, -s: List<&2, Word(8n)>, -r: List<&2, Word(8n)>) -> {C.Mask.bytes(k, app(s, r)) == app(C.Mask.bytes(k, s), r) : List<&2, Word(8n)>}:
  match k:
    case C.Mask.ones{}:
      {==}
    case C.Mask.aligned{}:
      {==}
    case C.Mask.high{}:
      {==}
    case C.Mask.no_data{}:
      {==}
    case C.Mask.no_u{}:
      {==}

def op(b: Maybe<&2, U32>, -s: List<&2, Word(8n)>, -r: List<&2, Word(8n)>) -> {C.Op.put(b, app(s, r)) == app(C.Op.put(b, s), r) : List<&2, Word(8n)>}:
  match b:
    case Some{_}:
      {==}
    case None{}:
      {==}

def num(long: Bool, +f: U32, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {C.Num.put(long, f, app(s, r)) == app(C.Num.put(long, f, s), r) : List<&2, Word(8n)>}:
  match long:
    case True{}:
      {==}
    case False{}:
      uleb(f, s, r)

# the code js of an operation on floats, with the local t
def flo(js: List<&2, Fo.Is>, +t: U32, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {C.Is.bytes(js, t, app(s, r)) == app(C.Is.bytes(js, t, s), r) : List<&2, Word(8n)>}:
  match js:
    case Nil{}:
      {==}
    case Con{Fo.Is.op{+o}, +rest}:
      con.eq(Sd.Byte.from_u32(Fo.Flo.byte(o)), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.wrap{}, +rest}:
      con.eq(Sd.Byte.from_u32(167), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.from{}, +rest}:
      con.eq(Sd.Byte.from_u32(190), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.bits{}, +rest}:
      con.eq(Sd.Byte.from_u32(188), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.wide{}, +rest}:
      con.eq(Sd.Byte.from_u32(173), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.and{}, +rest}:
      con.eq(Sd.Byte.from_u32(131), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.less{}, +rest}:
      con.eq(Sd.Byte.from_u32(84), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.pick{}, +rest}:
      con.eq(Sd.Byte.from_u32(27), C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r))
    case Con{Fo.Is.set{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r)) : {U321.Put(33, L.Uleb(t, _)) == app(U321.Put(33, L.Uleb(t, C.Is.bytes(rest, t, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(33), L.Uleb(t, app(C.Is.bytes(rest, t, s), r)), app(L.Uleb(t, C.Is.bytes(rest, t, s)), r), uleb(t, C.Is.bytes(rest, t, s), r))
    case Con{Fo.Is.tee{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r)) : {U321.Put(34, L.Uleb(t, _)) == app(U321.Put(34, L.Uleb(t, C.Is.bytes(rest, t, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(34), L.Uleb(t, app(C.Is.bytes(rest, t, s), r)), app(L.Uleb(t, C.Is.bytes(rest, t, s)), r), uleb(t, C.Is.bytes(rest, t, s), r))
    case Con{Fo.Is.get{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r)) : {U321.Put(32, L.Uleb(t, _)) == app(U321.Put(32, L.Uleb(t, C.Is.bytes(rest, t, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(32), L.Uleb(t, app(C.Is.bytes(rest, t, s), r)), app(L.Uleb(t, C.Is.bytes(rest, t, s)), r), uleb(t, C.Is.bytes(rest, t, s), r))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(C.Is.bytes(rest, t, s), r), flo(rest, t, s, r)) : {U321.Put(66, L.Sleb(hi, lo, _)) == app(U321.Put(66, L.Sleb(hi, lo, C.Is.bytes(rest, t, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), L.Sleb(hi, lo, app(C.Is.bytes(rest, t, s), r)), app(L.Sleb(hi, lo, C.Is.bytes(rest, t, s)), r), sleb(hi, lo, C.Is.bytes(rest, t, s), r))

def code(xs: List<&2, C.As>, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {C.As.bytes(xs, app(s, r)) == app(C.As.bytes(xs, s), r) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.As.op{+o}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {C.Op.put(C.Op.byte(o), _) == app(C.Op.put(C.Op.byte(o), C.As.bytes(rest, s)), r) : List<&2, Word(8n)>}
      op(C.Op.byte(o), C.As.bytes(rest, s), r)
    case Con{C.As.i32{+x}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(65, U321.Put(x, _)) == app(U321.Put(65, U321.Put(x, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.i64{+hi, +lo}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(66, L.Sleb(hi, lo, _)) == app(U321.Put(66, L.Sleb(hi, lo, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), L.Sleb(hi, lo, app(C.As.bytes(rest, s), r)), app(L.Sleb(hi, lo, C.As.bytes(rest, s)), r), sleb(hi, lo, C.As.bytes(rest, s), r))
    case Con{C.As.ten{+hi, +lo}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(66, Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), _)) == app(U321.Put(66, Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), app(C.As.bytes(rest, s), r)), app(Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), C.As.bytes(rest, s)), r), ten(9n, hi, lo, U32.is_ge(hi, 2147483648), C.As.bytes(rest, s), r))
    case Con{C.As.low{+hi, +lo}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(66, Fx.Low(hi, lo, _)) == app(U321.Put(66, Fx.Low(hi, lo, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), Fx.Low(hi, lo, app(C.As.bytes(rest, s), r)), app(Fx.Low(hi, lo, C.As.bytes(rest, s)), r), low(hi, lo, C.As.bytes(rest, s), r))
    case Con{C.As.four{+x}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(66, Fx.Four(x, _)) == app(U321.Put(66, Fx.Four(x, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.mask{+k}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(66, C.Mask.bytes(k, _)) == app(U321.Put(66, C.Mask.bytes(k, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), C.Mask.bytes(k, app(C.As.bytes(rest, s), r)), app(C.Mask.bytes(k, C.As.bytes(rest, s)), r), mask(k, C.As.bytes(rest, s), r))
    case Con{C.As.get{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(32, L.Uleb(i, _)) == app(U321.Put(32, L.Uleb(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(32), L.Uleb(i, app(C.As.bytes(rest, s), r)), app(L.Uleb(i, C.As.bytes(rest, s)), r), uleb(i, C.As.bytes(rest, s), r))
    case Con{C.As.set{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(33, L.Uleb(i, _)) == app(U321.Put(33, L.Uleb(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(33), L.Uleb(i, app(C.As.bytes(rest, s), r)), app(L.Uleb(i, C.As.bytes(rest, s)), r), uleb(i, C.As.bytes(rest, s), r))
    case Con{C.As.tee{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(34, L.Uleb(i, _)) == app(U321.Put(34, L.Uleb(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(34), L.Uleb(i, app(C.As.bytes(rest, s), r)), app(L.Uleb(i, C.As.bytes(rest, s)), r), uleb(i, C.As.bytes(rest, s), r))
    case Con{C.As.reg{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(35, U321.Put(i, _)) == app(U321.Put(35, U321.Put(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.reg_set{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(36, U321.Put(i, _)) == app(U321.Put(36, U321.Put(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.load{+o}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(41, U321.Put(3, L.Uleb(o, _))) == app(U321.Put(41, U321.Put(3, L.Uleb(o, C.As.bytes(rest, s)))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(41), U321.Put(3, L.Uleb(o, app(C.As.bytes(rest, s), r))), app(U321.Put(3, L.Uleb(o, C.As.bytes(rest, s))), r), con.eq(Sd.Byte.from_u32(3), L.Uleb(o, app(C.As.bytes(rest, s), r)), app(L.Uleb(o, C.As.bytes(rest, s)), r), uleb(o, C.As.bytes(rest, s), r)))
    case Con{C.As.store{+o}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(55, U321.Put(3, L.Uleb(o, _))) == app(U321.Put(55, U321.Put(3, L.Uleb(o, C.As.bytes(rest, s)))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(55), U321.Put(3, L.Uleb(o, app(C.As.bytes(rest, s), r))), app(U321.Put(3, L.Uleb(o, C.As.bytes(rest, s))), r), con.eq(Sd.Byte.from_u32(3), L.Uleb(o, app(C.As.bytes(rest, s), r)), app(L.Uleb(o, C.As.bytes(rest, s)), r), uleb(o, C.As.bytes(rest, s), r)))
    case Con{C.As.load8{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(49, U321.Put(0, U321.Put(0, _))) == app(U321.Put(49, U321.Put(0, U321.Put(0, C.As.bytes(rest, s)))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.store8{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(60, U321.Put(0, U321.Put(0, _))) == app(U321.Put(60, U321.Put(0, U321.Put(0, C.As.bytes(rest, s)))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.grow{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(64, U321.Put(0, _)) == app(U321.Put(64, U321.Put(0, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.far_load{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(41, U321.Put(67, U321.Put(1, U321.Put(0, _)))) == app(U321.Put(41, U321.Put(67, U321.Put(1, U321.Put(0, C.As.bytes(rest, s))))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.far_store{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(55, U321.Put(67, U321.Put(1, U321.Put(0, _)))) == app(U321.Put(55, U321.Put(67, U321.Put(1, U321.Put(0, C.As.bytes(rest, s))))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.far_grow{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(64, U321.Put(1, _)) == app(U321.Put(64, U321.Put(1, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.call{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(16, L.Uleb(i, _)) == app(U321.Put(16, L.Uleb(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(16), L.Uleb(i, app(C.As.bytes(rest, s), r)), app(L.Uleb(i, C.As.bytes(rest, s)), r), uleb(i, C.As.bytes(rest, s), r))
    case Con{C.As.tail{+y, +i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(18, C.Num.put(y, i, _)) == app(U321.Put(18, C.Num.put(y, i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(18), C.Num.put(y, i, app(C.As.bytes(rest, s), r)), app(C.Num.put(y, i, C.As.bytes(rest, s)), r), num(y, i, C.As.bytes(rest, s), r))
    case Con{C.As.goto{+t}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(19, L.Uleb(t, U321.Put(0, _))) == app(U321.Put(19, L.Uleb(t, U321.Put(0, C.As.bytes(rest, s)))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(19), L.Uleb(t, U321.Put(0, app(C.As.bytes(rest, s), r))), app(L.Uleb(t, U321.Put(0, C.As.bytes(rest, s))), r), uleb(t, U321.Put(0, C.As.bytes(rest, s)), r))
    case Con{C.As.if{+a, +b}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) :
        {U321.Put(4, U321.Put(126, C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, _)))))) == app(U321.Put(4, U321.Put(126, C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, s))))))), r) : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(b, app(U321.Put(11, C.As.bytes(rest, s)), r)), app(C.As.bytes(b, U321.Put(11, C.As.bytes(rest, s))), r), code(b, U321.Put(11, C.As.bytes(rest, s)), r)) :
        {U321.Put(4, U321.Put(126, C.As.bytes(a, U321.Put(5, _)))) == app(U321.Put(4, U321.Put(126, C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, s))))))), r) : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(a, app(U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, s)))), r)), app(C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, s))))), r), code(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, s)))), r)) :
        {U321.Put(4, U321.Put(126, _)) == app(U321.Put(4, U321.Put(126, C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, s))))))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.when{+a}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) :
        {U321.Put(4, U321.Put(64, C.As.bytes(a, U321.Put(11, _)))) == app(U321.Put(4, U321.Put(64, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, s))))), r) : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(a, app(U321.Put(11, C.As.bytes(rest, s)), r)), app(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, s))), r), code(a, U321.Put(11, C.As.bytes(rest, s)), r)) :
        {U321.Put(4, U321.Put(64, _)) == app(U321.Put(4, U321.Put(64, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, s))))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.loop{+a}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) :
        {U321.Put(3, U321.Put(126, C.As.bytes(a, U321.Put(11, _)))) == app(U321.Put(3, U321.Put(126, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, s))))), r) : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(a, app(U321.Put(11, C.As.bytes(rest, s)), r)), app(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, s))), r), code(a, U321.Put(11, C.As.bytes(rest, s)), r)) :
        {U321.Put(3, U321.Put(126, _)) == app(U321.Put(3, U321.Put(126, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, s))))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.br{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {U321.Put(12, L.Uleb(i, _)) == app(U321.Put(12, L.Uleb(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(12), L.Uleb(i, app(C.As.bytes(rest, s), r)), app(L.Uleb(i, C.As.bytes(rest, s)), r), uleb(i, C.As.bytes(rest, s), r))
    case Con{C.As.flo{+o, +t}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {C.Is.bytes(Fo.Flo.code(o), t, _) == app(C.Is.bytes(Fo.Flo.code(o), t, C.As.bytes(rest, s)), r) : List<&2, Word(8n)>}
      flo(Fo.Flo.code(o), t, C.As.bytes(rest, s), r)

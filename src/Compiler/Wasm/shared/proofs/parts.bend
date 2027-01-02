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
import ../../../../Shared/proofs/split.bend as Sz

def app(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), xs, ys)

def con.eq(-b: Word(8n), -s: List<&2, Word(8n)>, -t: List<&2, Word(8n)>, h: {s == t : List<&2, Word(8n)>}) -> {Con{b, s} == Con{b, t} : List<&2, Word(8n)>}:
  %h : {Con{b, s} == Con{b, _} : List<&2, Word(8n)>}
  {==}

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
      +t1 = C.Is.bytes(rest, t, s)
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(t1, r), flo(rest, t, s, r)) : {Sd.Byte.put(33, L.Uleb(t, _)) == app(Sd.Byte.put(33, L.Uleb(t, t1)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(33), L.Uleb(t, app(t1, r)), app(L.Uleb(t, t1), r), uleb(t, t1, r))
    case Con{Fo.Is.tee{}, +rest}:
      +t2 = C.Is.bytes(rest, t, s)
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(t2, r), flo(rest, t, s, r)) : {Sd.Byte.put(34, L.Uleb(t, _)) == app(Sd.Byte.put(34, L.Uleb(t, t2)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(34), L.Uleb(t, app(t2, r)), app(L.Uleb(t, t2), r), uleb(t, t2, r))
    case Con{Fo.Is.get{}, +rest}:
      +t3 = C.Is.bytes(rest, t, s)
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(t3, r), flo(rest, t, s, r)) : {Sd.Byte.put(32, L.Uleb(t, _)) == app(Sd.Byte.put(32, L.Uleb(t, t3)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(32), L.Uleb(t, app(t3, r)), app(L.Uleb(t, t3), r), uleb(t, t3, r))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      +t4 = C.Is.bytes(rest, t, s)
      %Equal.sym(List<&2, Word(8n)>, C.Is.bytes(rest, t, app(s, r)), app(t4, r), flo(rest, t, s, r)) : {Sd.Byte.put(66, L.Sleb(hi, lo, _)) == app(Sd.Byte.put(66, L.Sleb(hi, lo, t4)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), L.Sleb(hi, lo, app(t4, r)), app(L.Sleb(hi, lo, t4), r), sleb(hi, lo, t4, r))

def code(xs: List<&2, C.As>, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {C.As.bytes(xs, app(s, r)) == app(C.As.bytes(xs, s), r) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.As.op{+o}, +rest}:
      -t1 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t1, r), code(rest, s, r)) : {C.Op.put(C.Op.byte(o), _) == app(C.Op.put(C.Op.byte(o), t1), r) : List<&2, Word(8n)>}
      Sz.maybe(U32, C.Op.byte(o), b2 => {C.Op.put(b2, app(t1, r)) == app(C.Op.put(b2, t1), r) : List<&2, Word(8n)>}, {==}, _ => {==})
    case Con{C.As.i32{+x}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(65, Sd.Byte.put(x, _)) == app(Sd.Byte.put(65, Sd.Byte.put(x, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.i64{+hi, +lo}, +rest}:
      +t2 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t2, r), code(rest, s, r)) : {Sd.Byte.put(66, L.Sleb(hi, lo, _)) == app(Sd.Byte.put(66, L.Sleb(hi, lo, t2)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), L.Sleb(hi, lo, app(t2, r)), app(L.Sleb(hi, lo, t2), r), sleb(hi, lo, t2, r))
    case Con{C.As.ten{+hi, +lo}, +rest}:
      +t3 = C.As.bytes(rest, s)
      -t4 = Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), t3)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t3, r), code(rest, s, r)) : {Sd.Byte.put(66, Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), _)) == app(Sd.Byte.put(66, t4), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), app(t3, r)), app(t4, r), ten(9n, hi, lo, U32.is_ge(hi, 2147483648), t3, r))
    case Con{C.As.low{+hi, +lo}, +rest}:
      +t5 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t5, r), code(rest, s, r)) : {Sd.Byte.put(66, Fx.Low(hi, lo, _)) == app(Sd.Byte.put(66, Fx.Low(hi, lo, t5)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), Fx.Low(hi, lo, app(t5, r)), app(Fx.Low(hi, lo, t5), r), (%Equal.sym(List<&2, Word(8n)>, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), app(t5, r)), app(Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), t5), r), sleb.go(5n, 0, U32.shrn(hi, 3n), t5, r)) : {Fx.Low4(lo, Sd.Byte.put(128, _)) == app(Fx.Low(hi, lo, t5), r) : List<&2, Word(8n)>}; {==}))
    case Con{C.As.four{+x}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(66, Fx.Four(x, _)) == app(Sd.Byte.put(66, Fx.Four(x, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.mask{+k}, +rest}:
      -t6 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t6, r), code(rest, s, r)) : {Sd.Byte.put(66, C.Mask.bytes(k, _)) == app(Sd.Byte.put(66, C.Mask.bytes(k, t6)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(66), C.Mask.bytes(k, app(t6, r)), app(C.Mask.bytes(k, t6), r), {\{C.Mask.ones: {==}; \{C.Mask.aligned: {==}; \{C.Mask.high: {==}; \{C.Mask.no_data: {==}; \{C.Mask.no_u: {==}; \{}}}}}} : @k2: C.Mask -> {C.Mask.bytes(k2, app(t6, r)) == app(C.Mask.bytes(k2, t6), r) : List<&2, Word(8n)>}}(k))
    case Con{C.As.get{+i}, +rest}:
      +t7 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t7, r), code(rest, s, r)) : {Sd.Byte.put(32, L.Uleb(i, _)) == app(Sd.Byte.put(32, L.Uleb(i, t7)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(32), L.Uleb(i, app(t7, r)), app(L.Uleb(i, t7), r), uleb(i, t7, r))
    case Con{C.As.set{+i}, +rest}:
      +t8 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t8, r), code(rest, s, r)) : {Sd.Byte.put(33, L.Uleb(i, _)) == app(Sd.Byte.put(33, L.Uleb(i, t8)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(33), L.Uleb(i, app(t8, r)), app(L.Uleb(i, t8), r), uleb(i, t8, r))
    case Con{C.As.tee{+i}, +rest}:
      +t9 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t9, r), code(rest, s, r)) : {Sd.Byte.put(34, L.Uleb(i, _)) == app(Sd.Byte.put(34, L.Uleb(i, t9)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(34), L.Uleb(i, app(t9, r)), app(L.Uleb(i, t9), r), uleb(i, t9, r))
    case Con{C.As.reg{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(35, Sd.Byte.put(i, _)) == app(Sd.Byte.put(35, Sd.Byte.put(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.reg_set{+i}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(36, Sd.Byte.put(i, _)) == app(Sd.Byte.put(36, Sd.Byte.put(i, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.load{+o}, +rest}:
      +t10 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t10, r), code(rest, s, r)) : {Sd.Byte.put(41, Sd.Byte.put(3, L.Uleb(o, _))) == app(Sd.Byte.put(41, Sd.Byte.put(3, L.Uleb(o, t10))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(41), Sd.Byte.put(3, L.Uleb(o, app(t10, r))), app(Sd.Byte.put(3, L.Uleb(o, t10)), r), con.eq(Sd.Byte.from_u32(3), L.Uleb(o, app(t10, r)), app(L.Uleb(o, t10), r), uleb(o, t10, r)))
    case Con{C.As.store{+o}, +rest}:
      +t11 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t11, r), code(rest, s, r)) : {Sd.Byte.put(55, Sd.Byte.put(3, L.Uleb(o, _))) == app(Sd.Byte.put(55, Sd.Byte.put(3, L.Uleb(o, t11))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(55), Sd.Byte.put(3, L.Uleb(o, app(t11, r))), app(Sd.Byte.put(3, L.Uleb(o, t11)), r), con.eq(Sd.Byte.from_u32(3), L.Uleb(o, app(t11, r)), app(L.Uleb(o, t11), r), uleb(o, t11, r)))
    case Con{C.As.load8{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(49, Sd.Byte.put(0, Sd.Byte.put(0, _))) == app(Sd.Byte.put(49, Sd.Byte.put(0, C.put.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.store8{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(60, Sd.Byte.put(0, Sd.Byte.put(0, _))) == app(Sd.Byte.put(60, Sd.Byte.put(0, C.put.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.grow{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(64, Sd.Byte.put(0, _)) == app(Sd.Byte.put(64, C.put.bytes(rest, s)), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.far_load{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(41, Sd.Byte.put(67, Sd.Byte.put(1, Sd.Byte.put(0, _)))) == app(Sd.Byte.put(41, Sd.Byte.put(67, Sd.Byte.put(1, C.put.bytes(rest, s)))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.far_store{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(55, Sd.Byte.put(67, Sd.Byte.put(1, Sd.Byte.put(0, _)))) == app(Sd.Byte.put(55, Sd.Byte.put(67, Sd.Byte.put(1, C.put.bytes(rest, s)))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.far_grow{}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(64, Sd.Byte.put(1, _)) == app(Sd.Byte.put(64, Sd.Byte.put(1, C.As.bytes(rest, s))), r) : List<&2, Word(8n)>}
      {==}
    case Con{C.As.call{+i}, +rest}:
      +t12 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t12, r), code(rest, s, r)) : {Sd.Byte.put(16, L.Uleb(i, _)) == app(Sd.Byte.put(16, L.Uleb(i, t12)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(16), L.Uleb(i, app(t12, r)), app(L.Uleb(i, t12), r), uleb(i, t12, r))
    case Con{C.As.tail{+y, +i}, +rest}:
      +t13 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t13, r), code(rest, s, r)) : {Sd.Byte.put(18, C.Num.put(y, i, _)) == app(Sd.Byte.put(18, C.Num.put(y, i, t13)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(18), C.Num.put(y, i, app(t13, r)), app(C.Num.put(y, i, t13), r), Sz.bool(y, long => {C.Num.put(long, i, app(t13, r)) == app(C.Num.put(long, i, t13), r) : List<&2, Word(8n)>}, {==}, uleb(i, t13, r)))
    case Con{C.As.goto{+t}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {Sd.Byte.put(19, L.Uleb(t, Sd.Byte.put(0, _))) == app(Sd.Byte.put(19, L.Uleb(t, C.put.bytes(rest, s))), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(19), L.Uleb(t, Sd.Byte.put(0, app(C.As.bytes(rest, s), r))), app(L.Uleb(t, C.put.bytes(rest, s)), r), uleb(t, C.put.bytes(rest, s), r))
    case Con{C.As.if{+a, +b}, +rest}:
      +t15 = Sd.Byte.put(5, C.bytes.put(b, rest, s))
      -t14 = app(Sd.Byte.put(4, Sd.Byte.put(126, C.As.bytes(a, t15))), r)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) :
        {Sd.Byte.put(4, Sd.Byte.put(126, C.As.bytes(a, Sd.Byte.put(5, C.As.bytes(b, Sd.Byte.put(11, _)))))) == t14 : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(b, app(Sd.Byte.put(11, C.As.bytes(rest, s)), r)), app(C.bytes.put(b, rest, s), r), code(b, Sd.Byte.put(11, C.As.bytes(rest, s)), r)) :
        {Sd.Byte.put(4, Sd.Byte.put(126, C.As.bytes(a, Sd.Byte.put(5, _)))) == t14 : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(a, app(t15, r)), app(C.As.bytes(a, t15), r), code(a, t15, r)) :
        {Sd.Byte.put(4, Sd.Byte.put(126, _)) == t14 : List<&2, Word(8n)>}
      {==}
    case Con{C.As.when{+a}, +rest}:
      -t16 = app(Sd.Byte.put(4, Sd.Byte.put(64, C.bytes.put(a, rest, s))), r)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) :
        {Sd.Byte.put(4, Sd.Byte.put(64, C.As.bytes(a, Sd.Byte.put(11, _)))) == t16 : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(a, app(Sd.Byte.put(11, C.As.bytes(rest, s)), r)), app(C.bytes.put(a, rest, s), r), code(a, Sd.Byte.put(11, C.As.bytes(rest, s)), r)) :
        {Sd.Byte.put(4, Sd.Byte.put(64, _)) == t16 : List<&2, Word(8n)>}
      {==}
    case Con{C.As.loop{+a}, +rest}:
      -t17 = app(Sd.Byte.put(3, Sd.Byte.put(126, C.bytes.put(a, rest, s))), r)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) :
        {Sd.Byte.put(3, Sd.Byte.put(126, C.As.bytes(a, Sd.Byte.put(11, _)))) == t17 : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(a, app(Sd.Byte.put(11, C.As.bytes(rest, s)), r)), app(C.bytes.put(a, rest, s), r), code(a, Sd.Byte.put(11, C.As.bytes(rest, s)), r)) :
        {Sd.Byte.put(3, Sd.Byte.put(126, _)) == t17 : List<&2, Word(8n)>}
      {==}
    case Con{C.As.br{+i}, +rest}:
      +t18 = C.As.bytes(rest, s)
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(t18, r), code(rest, s, r)) : {Sd.Byte.put(12, L.Uleb(i, _)) == app(Sd.Byte.put(12, L.Uleb(i, t18)), r) : List<&2, Word(8n)>}
      con.eq(Sd.Byte.from_u32(12), L.Uleb(i, app(t18, r)), app(L.Uleb(i, t18), r), uleb(i, t18, r))
    case Con{C.As.flo{+o, +t}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(rest, app(s, r)), app(C.As.bytes(rest, s), r), code(rest, s, r)) : {C.Is.bytes(Fo.Flo.code(o), t, _) == app(C.Is.bytes(Fo.Flo.code(o), t, C.As.bytes(rest, s)), r) : List<&2, Word(8n)>}
      flo(Fo.Flo.code(o), t, C.As.bytes(rest, s), r)

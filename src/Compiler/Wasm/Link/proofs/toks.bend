# Link: the bytes of a function in an object
# ===========================================
#
# Object writes a code as tokens: bytes, numbers in LEB128 and parts that have a name
# (toks). With the numbers of a module, the linker writes for each part of an object
# what the token says (link), which are the bytes of the code with these numbers
# (code), and as many as the object counts (size).

import Base
import ../../shared/bytes.bend as By
import ../../shared/leb.bend as Lb
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Object/impl.bend as Ob
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ./table.bend as Tb
import ./nums.bend as Nu
import ./low.bend as Lo
import ../../../../Shared/shared.bend as Sd

def Bs() -> Data:
  List<&2, Word(8n)>

# Tokens
# ------

type Tok is Data:
  Tok.byte{b: U32}
  Tok.uleb{x: U32}
  Tok.sleb{hi: U32, lo: U32}
  # the bytes after the first 4 of a number with the high half hi
  Tok.high{hi: U32}
  Tok.fn{s: Nt.Side, k: Tb.Key(), u: Nat}
  Tok.kind{k: Tb.Key()}
  Tok.fn_low{s: Nt.Side, k: Tb.Key(), u: Nat}
  Tok.kind_low{k: Tb.Key()}
  Tok.ctor{k: Tb.Key(), flags: U32, lo: U32}

# its bytes, then r
def Tok.bytes(t: Tok, +n: Nu.Nums, r: Bs()) -> Bs():
  match t:
    case Tok.byte{b}:
      Sd.Byte.put(b, r)
    case Tok.uleb{x}:
      L.Uleb(x, r)
    case Tok.sleb{hi, lo}:
      L.Sleb(hi, lo, r)
    case Tok.high{hi}:
      Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r))
    case Tok.fn{s, k, u}:
      Fx.Four(Nu.Fun(n, s, k, u), r)
    case Tok.kind{k}:
      Fx.Four(Nu.Lab(n, k), r)
    case Tok.fn_low{s, k, u}:
      Fx.Low4(Nu.Fun(n, s, k, u), r)
    case Tok.kind_low{k}:
      Fx.Low4(Nu.Lab(n, k), r)
    case Tok.ctor{k, flags, lo}:
      +hi = Em.Hi(Nu.Lab(n, k), flags)
      Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), r)

def Toks.bytes(ts: List<&2, Tok>, +n: Nu.Nums, r: Bs()) -> Bs():
  match ts:
    case Nil{}:
      r
    case Con{t, rest}:
      Tok.bytes(t, n, Toks.bytes(rest, n, r))

def bytes.code(xs: List<&2, Em.Instr>, +n: Nu.Nums, ts: List<&2, Tok>, r: Bs()) -> List<&2, Word(8n)>:
  C.As.bytes(Lo.Low.code(xs, n), Toks.bytes(ts, n, r))


# Tokens of a code
# ----------------

def B(b: U32, ts: List<&2, Tok>) -> List<&2, Tok>:
  Con{Tok.byte{b}, ts}

def toks.mask(m: Em.Mask, ts: List<&2, Tok>) -> List<&2, Tok>:
  match m:
    case Em.Mask.none{}:
      B(127, ts)
    case Em.Mask.aligned{}:
      B(120, ts)
    case Em.Mask.high{}:
      B(128, B(128, B(128, B(128, B(112, ts)))))
    case Em.Mask.no_data{}:
      B(128, B(128, B(128, B(128, B(240, B(117, ts))))))
    case Em.Mask.no_u{}:
      B(255, B(255, B(255, B(255, B(255, B(119, ts))))))

def toks.fn(f: Nt.Fn, ts: List<&2, Tok>) -> List<&2, Tok>:
  match f:
    case Nt.Fn.def{s, k, u}:
      Con{Tok.fn{s, k, u}, ts}
    case Nt.Fn.rt{u}:
      Con{Tok.uleb{U32.from_nat(u)}, ts}

# an operation on floats, with the local t
def toks.flo(js: List<&2, Fo.Is>, +t: U32, ts: List<&2, Tok>) -> List<&2, Tok>:
  match js:
    case Nil{}:
      ts
    case Con{Fo.Is.op{o}, rest}:
      B(Fo.Flo.byte(o), toks.flo(rest, t, ts))
    case Con{Fo.Is.wrap{}, rest}:
      B(167, toks.flo(rest, t, ts))
    case Con{Fo.Is.from{}, rest}:
      B(190, toks.flo(rest, t, ts))
    case Con{Fo.Is.bits{}, rest}:
      B(188, toks.flo(rest, t, ts))
    case Con{Fo.Is.wide{}, rest}:
      B(173, toks.flo(rest, t, ts))
    case Con{Fo.Is.and{}, rest}:
      B(131, toks.flo(rest, t, ts))
    case Con{Fo.Is.less{}, rest}:
      B(84, toks.flo(rest, t, ts))
    case Con{Fo.Is.pick{}, rest}:
      B(27, toks.flo(rest, t, ts))
    case Con{Fo.Is.set{}, rest}:
      B(33, Con{Tok.uleb{t}, toks.flo(rest, t, ts)})
    case Con{Fo.Is.tee{}, rest}:
      B(34, Con{Tok.uleb{t}, toks.flo(rest, t, ts)})
    case Con{Fo.Is.get{}, rest}:
      B(32, Con{Tok.uleb{t}, toks.flo(rest, t, ts)})
    case Con{Fo.Is.num{hi, lo}, rest}:
      B(66, Con{Tok.sleb{hi, lo}, toks.flo(rest, t, ts)})

# the tokens of the code xs, then ts
def toks(xs: List<&2, Em.Instr>, ts: List<&2, Tok>) -> List<&2, Tok>:
  match xs:
    case Nil{}:
      ts
    case Con{Em.Instr.op{o}, rest}:
      B(Ob.Opcode.byte(o), toks(rest, ts))
    case Con{Em.Instr.i64{hi, lo}, rest}:
      B(66, Con{Tok.sleb{hi, lo}, toks(rest, ts)})
    case Con{Em.Instr.mask{m}, rest}:
      B(66, toks.mask(m, toks(rest, ts)))
    case Con{Em.Instr.ctor{k, flags, lo}, rest}:
      B(66, Con{Tok.ctor{k, flags, lo}, toks(rest, ts)})
    case Con{Em.Instr.kind{k}, rest}:
      B(66, Con{Tok.kind{k}, toks(rest, ts)})
    case Con{Em.Instr.lab{k}, rest}:
      B(66, Con{Tok.kind_low{k}, Con{Tok.high{Em.Hi(Em.Kind.lab(), Em.Flag.data())}, toks(rest, ts)}})
    case Con{Em.Instr.ref{hi, s, k, u}, rest}:
      B(66, Con{Tok.fn_low{s, k, u}, Con{Tok.high{hi}, toks(rest, ts)}})
    case Con{Em.Instr.i32{x}, rest}:
      B(65, B(x, toks(rest, ts)))
    case Con{Em.Instr.get{i}, rest}:
      B(32, Con{Tok.uleb{i}, toks(rest, ts)})
    case Con{Em.Instr.set{i}, rest}:
      B(33, Con{Tok.uleb{i}, toks(rest, ts)})
    case Con{Em.Instr.tee{i}, rest}:
      B(34, Con{Tok.uleb{i}, toks(rest, ts)})
    case Con{Em.Instr.reg{i}, rest}:
      B(35, B(i, toks(rest, ts)))
    case Con{Em.Instr.reg_set{i}, rest}:
      B(36, B(i, toks(rest, ts)))
    case Con{Em.Instr.load{a}, rest}:
      B(41, B(3, Con{Tok.uleb{a}, toks(rest, ts)}))
    case Con{Em.Instr.store{a}, rest}:
      B(55, B(3, Con{Tok.uleb{a}, toks(rest, ts)}))
    case Con{Em.Instr.load8{}, rest}:
      B(49, B(0, B(0, toks(rest, ts))))
    case Con{Em.Instr.store8{}, rest}:
      B(60, B(0, B(0, toks(rest, ts))))
    case Con{Em.Instr.grow{}, rest}:
      B(64, B(0, toks(rest, ts)))
    case Con{Em.Instr.call{u}, rest}:
      B(16, Con{Tok.uleb{u}, toks(rest, ts)})
    case Con{Em.Instr.br{u}, rest}:
      B(12, Con{Tok.uleb{u}, toks(rest, ts)})
    case Con{Em.Instr.jump{f}, rest}:
      B(18, toks.fn(f, toks(rest, ts)))
    case Con{Em.Instr.goto{t}, rest}:
      B(19, Con{Tok.uleb{t}, B(0, toks(rest, ts))})
    case Con{Em.Instr.if{a, b}, rest}:
      B(4, B(126, toks(a, B(5, toks(b, B(11, toks(rest, ts)))))))
    case Con{Em.Instr.when{a}, rest}:
      B(4, B(64, toks(a, B(11, toks(rest, ts)))))
    case Con{Em.Instr.loop{a}, rest}:
      B(3, B(126, toks(a, B(11, toks(rest, ts)))))
    case Con{Em.Instr.flo{o, t}, rest}:
      toks.flo(Fo.Flo.code(o), t, toks(rest, ts))
    case Con{Em.Instr.flat_grow{}, rest}:
      B(64, B(1, toks(rest, ts)))
    case Con{Em.Instr.flat_store{}, rest}:
      B(55, B(67, B(1, B(0, toks(rest, ts)))))
    case Con{Em.Instr.flat_load{}, rest}:
      B(41, B(67, B(1, B(0, toks(rest, ts)))))

def bytes.flo(js: List<&2, Fo.Is>, +t: U32, +n: Nu.Nums, +ts: List<&2, Tok>, +r: Bs()) -> {C.Is.bytes(js, t, Toks.bytes(ts, n, r)) == Toks.bytes(toks.flo(js, t, ts), n, r) : Bs()}:
  match js:
    case Nil{}:
      {==}
    case Con{Fo.Is.op{+o}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(Fo.Flo.byte(o), C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(Fo.Flo.byte(o), _) : Bs()}
      {==}
    case Con{Fo.Is.wrap{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(167, C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(167, _) : Bs()}
      {==}
    case Con{Fo.Is.from{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(190, C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(190, _) : Bs()}
      {==}
    case Con{Fo.Is.bits{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(188, C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(188, _) : Bs()}
      {==}
    case Con{Fo.Is.wide{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(173, C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(173, _) : Bs()}
      {==}
    case Con{Fo.Is.and{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(131, C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(131, _) : Bs()}
      {==}
    case Con{Fo.Is.less{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(84, C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(84, _) : Bs()}
      {==}
    case Con{Fo.Is.pick{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(27, C.Is.bytes(rest, t, Toks.bytes(ts, n, r))) == Sd.Byte.put(27, _) : Bs()}
      {==}
    case Con{Fo.Is.set{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(33, L.Uleb(t, C.Is.bytes(rest, t, Toks.bytes(ts, n, r)))) == Sd.Byte.put(33, L.Uleb(t, _)) : Bs()}
      {==}
    case Con{Fo.Is.tee{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(34, L.Uleb(t, C.Is.bytes(rest, t, Toks.bytes(ts, n, r)))) == Sd.Byte.put(34, L.Uleb(t, _)) : Bs()}
      {==}
    case Con{Fo.Is.get{}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(32, L.Uleb(t, C.Is.bytes(rest, t, Toks.bytes(ts, n, r)))) == Sd.Byte.put(32, L.Uleb(t, _)) : Bs()}
      {==}
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      %bytes.flo(rest, t, n, ts, r) : {Sd.Byte.put(66, L.Sleb(hi, lo, C.Is.bytes(rest, t, Toks.bytes(ts, n, r)))) == Sd.Byte.put(66, L.Sleb(hi, lo, _)) : Bs()}
      {==}

def bytes(xs: List<&2, Em.Instr>, +ts: List<&2, Tok>, +n: Nu.Nums, +r: Bs()) -> {bytes.code(xs, n, ts, r) == Toks.bytes(toks(xs, ts), n, r) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.op{+o}, +rest}:
      -t1 = bytes.code(rest, n, ts, r)
      %bytes(rest, ts, n, r) : {C.Op.put(C.Op.byte(Lo.Low.op(o)), t1) == Sd.Byte.put(Ob.Opcode.byte(o), _) : Bs()}
      {\{Em.Opcode.unreachable: {==}; \{Em.Opcode.return: {==}; \{Em.Opcode.select: {==}; \{Em.Opcode.add: {==}; \{Em.Opcode.sub: {==}; \{Em.Opcode.mul: {==}; \{Em.Opcode.div: {==}; \{Em.Opcode.rem: {==}; \{Em.Opcode.and: {==}; \{Em.Opcode.or: {==}; \{Em.Opcode.xor: {==}; \{Em.Opcode.shl: {==}; \{Em.Opcode.shr: {==}; \{Em.Opcode.popcnt: {==}; \{Em.Opcode.ctz: {==}; \{Em.Opcode.clz: {==}; \{Em.Opcode.eq: {==}; \{Em.Opcode.lt: {==}; \{Em.Opcode.ge: {==}; \{Em.Opcode.ge_s: {==}; \{Em.Opcode.eqz: {==}; \{Em.Opcode.add32: {==}; \{Em.Opcode.sub32: {==}; \{Em.Opcode.mul32: {==}; \{Em.Opcode.and32: {==}; \{Em.Opcode.or32: {==}; \{Em.Opcode.shl32: {==}; \{Em.Opcode.shr32: {==}; \{Em.Opcode.eqz32: {==}; \{Em.Opcode.wrap: {==}; \{Em.Opcode.extend: {==}; \{Em.Opcode.extend_s: {==}; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @o2: Em.Opcode -> {C.Op.put(C.Op.byte(Lo.Low.op(o2)), t1) == Sd.Byte.put(Ob.Opcode.byte(o2), t1) : Bs()}}(o)
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(66, L.Sleb(hi, lo, bytes.code(rest, n, ts, r))) == Sd.Byte.put(66, L.Sleb(hi, lo, _)) : Bs()}
      {==}
    case Con{Em.Instr.mask{+m}, +rest}:
      -t2 = Toks.bytes(toks(rest, ts), n, r)
      %Equal.cong(Bs(), Bs(), x => Sd.Byte.put(66, x), C.Mask.bytes(Lo.Low.mask(m), t2), Toks.bytes(toks.mask(m, toks(rest, ts)), n, r), {\{Em.Mask.none: {==}; \{Em.Mask.aligned: {==}; \{Em.Mask.high: {==}; \{Em.Mask.no_data: {==}; \{Em.Mask.no_u: {==}; \{}}}}}} : @m2: Em.Mask -> {C.Mask.bytes(Lo.Low.mask(m2), t2) == Toks.bytes(toks.mask(m2, toks(rest, ts)), n, r) : Bs()}}(m)) : {Sd.Byte.put(66, C.Mask.bytes(Lo.Low.mask(m), bytes.code(rest, n, ts, r))) == _ : Bs()}
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(66, C.Mask.bytes(Lo.Low.mask(m), x)), bytes.code(rest, n, ts, r), t2, bytes(rest, ts, n, r))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(66, Fx.Ten(9n, Em.Hi(Nu.Lab(n, k), flags), lo, U32.is_ge(Em.Hi(Nu.Lab(n, k), flags), 2147483648), x)), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.kind{+k}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(66, Fx.Four(Nu.Lab(n, k), x)), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.lab{+k}, +rest}:
      +t6 = Toks.bytes(toks(rest, ts), n, r)
      +t5 = Em.Hi(Em.Kind.lab(), Em.Flag.data())
      -t4 = Fx.Low4(Nu.Lab(n, k), Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(t5, 3n), t6)))
      -t3 = Fx.Low4(Fx.Cut(Nu.Lab(n, k)), Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(t5, 3n), t6)))
      %Equal.sym(Bs(), bytes.code(rest, n, ts, r), t6, bytes(rest, ts, n, r)) : {Sd.Byte.put(66, Fx.Low(t5, Fx.Cut(Nu.Lab(n, k)), _)) == Sd.Byte.put(66, t4) : Bs()}
      %Equal.sym(Bs(), t4, t3, Fx.low4.cut(Nu.Lab(n, k), Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(t5, 3n), t6)))) : {Sd.Byte.put(66, t3) == Sd.Byte.put(66, _) : Bs()}
      {==}
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}:
      +t10 = Nu.Fun(n, s, k, u)
      +t7 = Toks.bytes(toks(rest, ts), n, r)
      -t9 = Fx.Low4(t10, Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), t7)))
      -t8 = Fx.Low4(Fx.Cut(t10), Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), t7)))
      %Equal.sym(Bs(), bytes.code(rest, n, ts, r), t7, bytes(rest, ts, n, r)) : {Sd.Byte.put(66, Fx.Low(hi, Fx.Cut(t10), _)) == Sd.Byte.put(66, t9) : Bs()}
      %Equal.sym(Bs(), t9, t8, Fx.low4.cut(t10, Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), t7)))) : {Sd.Byte.put(66, t8) == Sd.Byte.put(66, _) : Bs()}
      {==}
    case Con{Em.Instr.i32{+x0}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(65, Sd.Byte.put(x0, bytes.code(rest, n, ts, r))) == Sd.Byte.put(65, Sd.Byte.put(x0, _)) : Bs()}
      {==}
    case Con{Em.Instr.get{+i}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(32, L.Uleb(i, bytes.code(rest, n, ts, r))) == Sd.Byte.put(32, L.Uleb(i, _)) : Bs()}
      {==}
    case Con{Em.Instr.set{+i}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(33, L.Uleb(i, bytes.code(rest, n, ts, r))) == Sd.Byte.put(33, L.Uleb(i, _)) : Bs()}
      {==}
    case Con{Em.Instr.tee{+i}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(34, L.Uleb(i, bytes.code(rest, n, ts, r))) == Sd.Byte.put(34, L.Uleb(i, _)) : Bs()}
      {==}
    case Con{Em.Instr.reg{+i}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(35, Sd.Byte.put(i, bytes.code(rest, n, ts, r))) == Sd.Byte.put(35, Sd.Byte.put(i, _)) : Bs()}
      {==}
    case Con{Em.Instr.reg_set{+i}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(36, Sd.Byte.put(i, bytes.code(rest, n, ts, r))) == Sd.Byte.put(36, Sd.Byte.put(i, _)) : Bs()}
      {==}
    case Con{Em.Instr.load{+a}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(41, Sd.Byte.put(3, L.Uleb(a, x))), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.store{+a}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(55, Sd.Byte.put(3, L.Uleb(a, x))), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.load8{}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(49, Sd.Byte.put(0, Sd.Byte.put(0, x))), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.store8{}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(60, Sd.Byte.put(0, Sd.Byte.put(0, x))), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.grow{}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(64, Sd.Byte.put(0, bytes.code(rest, n, ts, r))) == Sd.Byte.put(64, Sd.Byte.put(0, _)) : Bs()}
      {==}
    case Con{Em.Instr.call{+u}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(16, L.Uleb(u, bytes.code(rest, n, ts, r))) == Sd.Byte.put(16, L.Uleb(u, _)) : Bs()}
      {==}
    case Con{Em.Instr.br{+u}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(12, L.Uleb(u, bytes.code(rest, n, ts, r))) == Sd.Byte.put(12, L.Uleb(u, _)) : Bs()}
      {==}
    case Con{Em.Instr.jump{+f}, +rest}:
      match f:
        case Nt.Fn.def{+s1, +k2, +u2}:
          Equal.cong(Bs(), Bs(), x2 => Sd.Byte.put(18, Fx.Four(Nu.Fun(n, s1, k2, u2), x2)), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
        case Nt.Fn.rt{+u2}:
          Equal.cong(Bs(), Bs(), x2 => Sd.Byte.put(18, L.Uleb(U32.from_nat(u2), x2)), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.goto{+t}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(19, L.Uleb(t, Sd.Byte.put(0, x))), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +t11 = B(11, toks(rest, ts))
      %Equal.sym(Bs(), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {Sd.Byte.put(4, Sd.Byte.put(126, C.As.bytes(Lo.Low.code(a, n), Sd.Byte.put(5, C.As.bytes(Lo.Low.code(b, n), Sd.Byte.put(11, _)))))) == Toks.bytes(toks(xs, ts), n, r) : Bs()}
      %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(b, n), Toks.bytes(t11, n, r)), Toks.bytes(toks(b, t11), n, r), bytes(b, t11, n, r)) : {Sd.Byte.put(4, Sd.Byte.put(126, C.As.bytes(Lo.Low.code(a, n), Sd.Byte.put(5, _)))) == Toks.bytes(toks(xs, ts), n, r) : Bs()}
      %bytes(a, B(5, toks(b, t11)), n, r) : {Sd.Byte.put(4, Sd.Byte.put(126, C.As.bytes(Lo.Low.code(a, n), Toks.bytes(B(5, toks(b, t11)), n, r)))) == Sd.Byte.put(4, Sd.Byte.put(126, _)) : Bs()}
      {==}
    case Con{Em.Instr.when{+a}, +rest}:
      %Equal.sym(Bs(), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {Sd.Byte.put(4, Sd.Byte.put(64, C.As.bytes(Lo.Low.code(a, n), Sd.Byte.put(11, _)))) == Toks.bytes(toks(xs, ts), n, r) : Bs()}
      %bytes(a, B(11, toks(rest, ts)), n, r) : {Sd.Byte.put(4, Sd.Byte.put(64, C.As.bytes(Lo.Low.code(a, n), Toks.bytes(B(11, toks(rest, ts)), n, r)))) == Sd.Byte.put(4, Sd.Byte.put(64, _)) : Bs()}
      {==}
    case Con{Em.Instr.loop{+a}, +rest}:
      %Equal.sym(Bs(), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {Sd.Byte.put(3, Sd.Byte.put(126, C.As.bytes(Lo.Low.code(a, n), Sd.Byte.put(11, _)))) == Toks.bytes(toks(xs, ts), n, r) : Bs()}
      %bytes(a, B(11, toks(rest, ts)), n, r) : {Sd.Byte.put(3, Sd.Byte.put(126, C.As.bytes(Lo.Low.code(a, n), Toks.bytes(B(11, toks(rest, ts)), n, r)))) == Sd.Byte.put(3, Sd.Byte.put(126, _)) : Bs()}
      {==}
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      -t12 = C.Is.bytes(Fo.Flo.code(o), t, bytes.code(rest, n, ts, r))
      %bytes.flo(Fo.Flo.code(o), t, n, toks(rest, ts), r) : {t12 == _ : Bs()}
      %bytes(rest, ts, n, r) : {t12 == C.Is.bytes(Fo.Flo.code(o), t, _) : Bs()}
      {==}
    case Con{Em.Instr.flat_grow{}, +rest}:
      %bytes(rest, ts, n, r) : {Sd.Byte.put(64, Sd.Byte.put(1, bytes.code(rest, n, ts, r))) == Sd.Byte.put(64, Sd.Byte.put(1, _)) : Bs()}
      {==}
    case Con{Em.Instr.flat_store{}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(55, Sd.Byte.put(67, Sd.Byte.put(1, Sd.Byte.put(0, x)))), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.flat_load{}, +rest}:
      Equal.cong(Bs(), Bs(), x => Sd.Byte.put(41, Sd.Byte.put(67, Sd.Byte.put(1, Sd.Byte.put(0, x)))), bytes.code(rest, n, ts, r), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))

# what Object does with t
def Tok.out(t: Tok, o: Ob.Out) -> Ob.Out:
  match t:
    case Tok.byte{b}:
      Ob.Out.byte(b, o)
    case Tok.uleb{x}:
      Ob.Out.uleb(x, o)
    case Tok.sleb{hi, lo}:
      Ob.Out.sleb(hi, lo, o)
    case Tok.high{hi}:
      Ob.Out.high(hi, o)
    case Tok.fn{+s, k, u}:
      Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o)
    case Tok.kind{k}:
      Ob.Out.label(k, p => Ob.Part.kind{p}, o)
    case Tok.fn_low{+s, k, u}:
      Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o)
    case Tok.kind_low{k}:
      Ob.Out.label(k, p => Ob.Part.kind_low{p}, o)
    case Tok.ctor{k, flags, lo}:
      Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, o)

def Toks.out(ts: List<&2, Tok>, o: Ob.Out) -> Ob.Out:
  match ts:
    case Nil{}:
      o
    case Con{t, rest}:
      Toks.out(rest, Tok.out(t, o))

def out.flo(js: List<&2, Fo.Is>, +t: U32, +ts: List<&2, Tok>, +o: Ob.Out) -> {Toks.out(toks.flo(js, t, ts), o) == Toks.out(ts, Ob.Out.flo(js, t, o)) : Ob.Out}:
  match js:
    case Nil{}:
      {==}
    case Con{Fo.Is.op{+x}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(Fo.Flo.byte(x), o))
    case Con{Fo.Is.wrap{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(167, o))
    case Con{Fo.Is.from{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(190, o))
    case Con{Fo.Is.bits{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(188, o))
    case Con{Fo.Is.wide{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(173, o))
    case Con{Fo.Is.and{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(131, o))
    case Con{Fo.Is.less{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(84, o))
    case Con{Fo.Is.pick{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.byte(27, o))
    case Con{Fo.Is.set{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.uleb(t, Ob.Out.byte(33, o)))
    case Con{Fo.Is.tee{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.uleb(t, Ob.Out.byte(34, o)))
    case Con{Fo.Is.get{}, +rest}:
      out.flo(rest, t, ts, Ob.Out.uleb(t, Ob.Out.byte(32, o)))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      out.flo(rest, t, ts, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o)))

def out(xs: List<&2, Em.Instr>, +ts: List<&2, Tok>, +o: Ob.Out) -> {Toks.out(toks(xs, ts), o) == Toks.out(ts, Ob.Out.code(xs, o)) : Ob.Out}:
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.op{+x}, +rest}:
      out(rest, ts, Ob.Out.byte(Ob.Opcode.byte(x), o))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      out(rest, ts, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o)))
    case Con{Em.Instr.mask{+m}, +rest}:
      +t1 = Ob.Out.byte(66, o)
      %out(rest, ts, Ob.Out.mask(m, t1)) : {Toks.out(toks.mask(m, toks(rest, ts)), t1) == _ : Ob.Out}
      {\{Em.Mask.none: {==}; \{Em.Mask.aligned: {==}; \{Em.Mask.high: {==}; \{Em.Mask.no_data: {==}; \{Em.Mask.no_u: {==}; \{}}}}}} : @m2: Em.Mask -> {Toks.out(toks.mask(m2, toks(rest, ts)), t1) == Toks.out(toks(rest, ts), Ob.Out.mask(m2, t1)) : Ob.Out}}(m)
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      out(rest, ts, Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(66, o)))
    case Con{Em.Instr.kind{+k}, +rest}:
      out(rest, ts, Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(66, o)))
    case Con{Em.Instr.lab{+k}, +rest}:
      out(rest, ts, Ob.Out.high(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(k, p => Ob.Part.kind_low{p}, Ob.Out.byte(66, o))))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}:
      out(rest, ts, Ob.Out.high(hi, Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, Ob.Out.byte(66, o))))
    case Con{Em.Instr.i32{+x}, +rest}:
      out(rest, ts, Ob.Out.byte(x, Ob.Out.byte(65, o)))
    case Con{Em.Instr.get{+i}, +rest}:
      out(rest, ts, Ob.Out.uleb(i, Ob.Out.byte(32, o)))
    case Con{Em.Instr.set{+i}, +rest}:
      out(rest, ts, Ob.Out.uleb(i, Ob.Out.byte(33, o)))
    case Con{Em.Instr.tee{+i}, +rest}:
      out(rest, ts, Ob.Out.uleb(i, Ob.Out.byte(34, o)))
    case Con{Em.Instr.reg{+i}, +rest}:
      out(rest, ts, Ob.Out.byte(i, Ob.Out.byte(35, o)))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      out(rest, ts, Ob.Out.byte(i, Ob.Out.byte(36, o)))
    case Con{Em.Instr.load{+a}, +rest}:
      out(rest, ts, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(41, o))))
    case Con{Em.Instr.store{+a}, +rest}:
      out(rest, ts, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(55, o))))
    case Con{Em.Instr.load8{}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(49, o))))
    case Con{Em.Instr.store8{}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(60, o))))
    case Con{Em.Instr.grow{}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(64, o)))
    case Con{Em.Instr.call{+u}, +rest}:
      out(rest, ts, Ob.Out.uleb(u, Ob.Out.byte(16, o)))
    case Con{Em.Instr.br{+u}, +rest}:
      out(rest, ts, Ob.Out.uleb(u, Ob.Out.byte(12, o)))
    case Con{Em.Instr.jump{+f}, +rest}:
      +t2 = Ob.Out.byte(18, o)
      %out(rest, ts, Ob.Out.fn(f, t2)) : {Toks.out(toks.fn(f, toks(rest, ts)), t2) == _ : Ob.Out}
      {\{Nt.Fn.def: _ => _ => _ => {==}; \{Nt.Fn.rt: _ => {==}; \{}}} : @f2: Nt.Fn -> {Toks.out(toks.fn(f2, toks(rest, ts)), t2) == Toks.out(toks(rest, ts), Ob.Out.fn(f2, t2)) : Ob.Out}}(f)
    case Con{Em.Instr.goto{+y}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.uleb(y, Ob.Out.byte(19, o))))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +t4 = B(5, toks(b, B(11, toks(rest, ts))))
      +t3 = Ob.Out.byte(126, Ob.Out.byte(4, o))
      %out(rest, ts, Ob.Out.byte(11, Ob.Out.code(b, Ob.Out.byte(5, Ob.Out.code(a, t3))))) : {Toks.out(toks(a, t4), t3) == _ : Ob.Out}
      %out(b, B(11, toks(rest, ts)), Ob.Out.byte(5, Ob.Out.code(a, t3))) : {Toks.out(toks(a, t4), t3) == _ : Ob.Out}
      out(a, t4, t3)
    case Con{Em.Instr.when{+a}, +rest}:
      +t5 = Ob.Out.byte(64, Ob.Out.byte(4, o))
      %out(rest, ts, Ob.Out.byte(11, Ob.Out.code(a, t5))) : {Toks.out(toks(a, B(11, toks(rest, ts))), t5) == _ : Ob.Out}
      out(a, B(11, toks(rest, ts)), t5)
    case Con{Em.Instr.loop{+a}, +rest}:
      +t6 = Ob.Out.byte(126, Ob.Out.byte(3, o))
      %out(rest, ts, Ob.Out.byte(11, Ob.Out.code(a, t6))) : {Toks.out(toks(a, B(11, toks(rest, ts))), t6) == _ : Ob.Out}
      out(a, B(11, toks(rest, ts)), t6)
    case Con{Em.Instr.flo{+x, +t}, +rest}:
      %out(rest, ts, Ob.Out.flo(Fo.Flo.code(x), t, o)) : {Toks.out(toks.flo(Fo.Flo.code(x), t, toks(rest, ts)), o) == _ : Ob.Out}
      out.flo(Fo.Flo.code(x), t, toks(rest, ts), o)
    case Con{Em.Instr.flat_grow{}, +rest}:
      out(rest, ts, Ob.Out.byte(1, Ob.Out.byte(64, o)))
    case Con{Em.Instr.flat_store{}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(55, o)))))
    case Con{Em.Instr.flat_load{}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(41, o)))))

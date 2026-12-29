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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Object/impl.bend as Ob
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ./table.bend as Tb
import ./nums.bend as Nu
import ./low.bend as Lo
import ../../../../Shared/proofs/u32.bend as U321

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

# its bytes, then r
def Tok.bytes(t: Tok, +n: Nu.Nums, r: Bs()) -> Bs():
  match t:
    case Tok.byte{b}:
      U321.Put(b, r)
    case Tok.uleb{x}:
      L.Uleb(x, r)
    case Tok.sleb{hi, lo}:
      L.Sleb(hi, lo, r)
    case Tok.high{hi}:
      U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r))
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

# they are what Object writes
def out.mask(m: Em.Mask, -ts: List<&2, Tok>, -o: Ob.Out) -> {Toks.out(toks.mask(m, ts), o) == Toks.out(ts, Ob.Out.mask(m, o)) : Ob.Out}:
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

def out.fn(f: Nt.Fn, -ts: List<&2, Tok>, -o: Ob.Out) -> {Toks.out(toks.fn(f, ts), o) == Toks.out(ts, Ob.Out.fn(f, o)) : Ob.Out}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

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
      Equal.trans(Ob.Out, Toks.out(toks.mask(m, toks(rest, ts)), Ob.Out.byte(66, o)), Toks.out(toks(rest, ts), Ob.Out.mask(m, Ob.Out.byte(66, o))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.mask(m, Ob.Out.byte(66, o)))), out.mask(m, toks(rest, ts), Ob.Out.byte(66, o)), out(rest, ts, Ob.Out.mask(m, Ob.Out.byte(66, o))))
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
      Equal.trans(Ob.Out, Toks.out(toks.fn(f, toks(rest, ts)), Ob.Out.byte(18, o)), Toks.out(toks(rest, ts), Ob.Out.fn(f, Ob.Out.byte(18, o))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.fn(f, Ob.Out.byte(18, o)))), out.fn(f, toks(rest, ts), Ob.Out.byte(18, o)), out(rest, ts, Ob.Out.fn(f, Ob.Out.byte(18, o))))
    case Con{Em.Instr.goto{+y}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.uleb(y, Ob.Out.byte(19, o))))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      Equal.trans(Ob.Out, Toks.out(toks(a, B(5, toks(b, B(11, toks(rest, ts))))), Ob.Out.byte(126, Ob.Out.byte(4, o))), Toks.out(toks(b, B(11, toks(rest, ts))), Ob.Out.byte(5, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(4, o))))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.byte(11, Ob.Out.code(b, Ob.Out.byte(5, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(4, o)))))))), out(a, B(5, toks(b, B(11, toks(rest, ts)))), Ob.Out.byte(126, Ob.Out.byte(4, o))),
        Equal.trans(Ob.Out, Toks.out(toks(b, B(11, toks(rest, ts))), Ob.Out.byte(5, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(4, o))))), Toks.out(toks(rest, ts), Ob.Out.byte(11, Ob.Out.code(b, Ob.Out.byte(5, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(4, o))))))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.byte(11, Ob.Out.code(b, Ob.Out.byte(5, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(4, o)))))))), out(b, B(11, toks(rest, ts)), Ob.Out.byte(5, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(4, o))))), out(rest, ts, Ob.Out.byte(11, Ob.Out.code(b, Ob.Out.byte(5, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(4, o)))))))))
    case Con{Em.Instr.when{+a}, +rest}:
      Equal.trans(Ob.Out, Toks.out(toks(a, B(11, toks(rest, ts))), Ob.Out.byte(64, Ob.Out.byte(4, o))), Toks.out(toks(rest, ts), Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(64, Ob.Out.byte(4, o))))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(64, Ob.Out.byte(4, o)))))), out(a, B(11, toks(rest, ts)), Ob.Out.byte(64, Ob.Out.byte(4, o))), out(rest, ts, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(64, Ob.Out.byte(4, o))))))
    case Con{Em.Instr.loop{+a}, +rest}:
      Equal.trans(Ob.Out, Toks.out(toks(a, B(11, toks(rest, ts))), Ob.Out.byte(126, Ob.Out.byte(3, o))), Toks.out(toks(rest, ts), Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(3, o))))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(3, o)))))), out(a, B(11, toks(rest, ts)), Ob.Out.byte(126, Ob.Out.byte(3, o))), out(rest, ts, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(3, o))))))
    case Con{Em.Instr.flo{+x, +t}, +rest}:
      Equal.trans(Ob.Out, Toks.out(toks.flo(Fo.Flo.code(x), t, toks(rest, ts)), o), Toks.out(toks(rest, ts), Ob.Out.flo(Fo.Flo.code(x), t, o)), Toks.out(ts, Ob.Out.code(rest, Ob.Out.flo(Fo.Flo.code(x), t, o))),
        out.flo(Fo.Flo.code(x), t, toks(rest, ts), o), out(rest, ts, Ob.Out.flo(Fo.Flo.code(x), t, o)))
    case Con{Em.Instr.flat_grow{}, +rest}:
      out(rest, ts, Ob.Out.byte(1, Ob.Out.byte(64, o)))
    case Con{Em.Instr.flat_store{}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(55, o)))))
    case Con{Em.Instr.flat_load{}, +rest}:
      out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(41, o)))))

# and what the bytes of the code with numbers are
def bytes.op(o: Em.Opcode, -r: Bs()) -> {C.Op.put(C.Op.byte(Lo.Low.op(o)), r) == U321.Put(Ob.Opcode.byte(o), r) : Bs()}:
  match o:
    case Em.Opcode.unreachable{}:
      {==}
    case Em.Opcode.return{}:
      {==}
    case Em.Opcode.select{}:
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
    case Em.Opcode.popcnt{}:
      {==}
    case Em.Opcode.ctz{}:
      {==}
    case Em.Opcode.clz{}:
      {==}
    case Em.Opcode.eq{}:
      {==}
    case Em.Opcode.lt{}:
      {==}
    case Em.Opcode.ge{}:
      {==}
    case Em.Opcode.ge_s{}:
      {==}
    case Em.Opcode.eqz{}:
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
    case Em.Opcode.eqz32{}:
      {==}
    case Em.Opcode.wrap{}:
      {==}
    case Em.Opcode.extend{}:
      {==}
    case Em.Opcode.extend_s{}:
      {==}

def bytes.mask(m: Em.Mask, -n: Nu.Nums, -ts: List<&2, Tok>, -r: Bs()) -> {C.Mask.bytes(Lo.Low.mask(m), Toks.bytes(ts, n, r)) == Toks.bytes(toks.mask(m, ts), n, r) : Bs()}:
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

def bytes.fn(f: Nt.Fn, -rest: List<&2, C.As>, -n: Nu.Nums, -ts: List<&2, Tok>, -r: Bs(), -s: Bs(), h: {C.As.bytes(rest, s) == Toks.bytes(ts, n, r) : Bs()}) -> {C.As.bytes(Con{Lo.Low.jump(f, n), rest}, s) == Toks.bytes(B(18, toks.fn(f, ts)), n, r) : Bs()}:
  match f:
    case Nt.Fn.def{+s1, +k, +u}:
      Equal.cong(Bs(), Bs(), x => U321.Put(18, Fx.Four(Nu.Fun(n, s1, k, u), x)), C.As.bytes(rest, s), Toks.bytes(ts, n, r), h)
    case Nt.Fn.rt{+u}:
      Equal.cong(Bs(), Bs(), x => U321.Put(18, L.Uleb(U32.from_nat(u), x)), C.As.bytes(rest, s), Toks.bytes(ts, n, r), h)

def bytes.flo(js: List<&2, Fo.Is>, +t: U32, +n: Nu.Nums, +ts: List<&2, Tok>, +r: Bs()) -> {C.Is.bytes(js, t, Toks.bytes(ts, n, r)) == Toks.bytes(toks.flo(js, t, ts), n, r) : Bs()}:
  match js:
    case Nil{}:
      {==}
    case Con{Fo.Is.op{+o}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(Fo.Flo.byte(o), x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.wrap{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(167, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.from{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(190, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.bits{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(188, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.wide{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(173, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.and{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(131, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.less{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(84, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.pick{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(27, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.set{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(33, L.Uleb(t, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.tee{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(34, L.Uleb(t, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.get{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(32, L.Uleb(t, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(66, L.Sleb(hi, lo, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))

def bytes(xs: List<&2, Em.Instr>, +ts: List<&2, Tok>, +n: Nu.Nums, +r: Bs()) -> {C.As.bytes(Lo.Low.code(xs, n), Toks.bytes(ts, n, r)) == Toks.bytes(toks(xs, ts), n, r) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.op{+o}, +rest}:
      Equal.trans(Bs(), C.Op.put(C.Op.byte(Lo.Low.op(o)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r))), U321.Put(Ob.Opcode.byte(o), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r))), U321.Put(Ob.Opcode.byte(o), Toks.bytes(toks(rest, ts), n, r)), bytes.op(o, C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r))), Equal.cong(Bs(), Bs(), x => U321.Put(Ob.Opcode.byte(o), x), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(66, L.Sleb(hi, lo, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.mask{+m}, +rest}:
      Equal.trans(Bs(), U321.Put(66, C.Mask.bytes(Lo.Low.mask(m), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)))), U321.Put(66, C.Mask.bytes(Lo.Low.mask(m), Toks.bytes(toks(rest, ts), n, r))), U321.Put(66, Toks.bytes(toks.mask(m, toks(rest, ts)), n, r)), Equal.cong(Bs(), Bs(), x => U321.Put(66, C.Mask.bytes(Lo.Low.mask(m), x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)),
        Equal.cong(Bs(), Bs(), x => U321.Put(66, x), C.Mask.bytes(Lo.Low.mask(m), Toks.bytes(toks(rest, ts), n, r)), Toks.bytes(toks.mask(m, toks(rest, ts)), n, r), bytes.mask(m, n, toks(rest, ts), r)))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(66, Fx.Ten(9n, Em.Hi(Nu.Lab(n, k), flags), lo, U32.is_ge(Em.Hi(Nu.Lab(n, k), flags), 2147483648), x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.kind{+k}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(66, Fx.Four(Nu.Lab(n, k), x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.lab{+k}, +rest}:
      %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {U321.Put(66, Fx.Low(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Fx.Cut(Nu.Lab(n, k)), _)) == U321.Put(66, Fx.Low4(Nu.Lab(n, k), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n), Toks.bytes(toks(rest, ts), n, r))))) : Bs()}
      Equal.cong(Bs(), Bs(), x => U321.Put(66, x), Fx.Low4(Fx.Cut(Nu.Lab(n, k)), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n), Toks.bytes(toks(rest, ts), n, r)))), Fx.Low4(Nu.Lab(n, k), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n), Toks.bytes(toks(rest, ts), n, r)))), Equal.sym(Bs(), Fx.Low4(Nu.Lab(n, k), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n), Toks.bytes(toks(rest, ts), n, r)))), Fx.Low4(Fx.Cut(Nu.Lab(n, k)), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n), Toks.bytes(toks(rest, ts), n, r)))), Fx.low4.cut(Nu.Lab(n, k), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(Em.Hi(Em.Kind.lab(), Em.Flag.data()), 3n), Toks.bytes(toks(rest, ts), n, r))))))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}:
      %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {U321.Put(66, Fx.Low(hi, Fx.Cut(Nu.Fun(n, s, k, u)), _)) == U321.Put(66, Fx.Low4(Nu.Fun(n, s, k, u), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r))))) : Bs()}
      Equal.cong(Bs(), Bs(), x => U321.Put(66, x), Fx.Low4(Fx.Cut(Nu.Fun(n, s, k, u)), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r)))), Fx.Low4(Nu.Fun(n, s, k, u), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r)))), Equal.sym(Bs(), Fx.Low4(Nu.Fun(n, s, k, u), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r)))), Fx.Low4(Fx.Cut(Nu.Fun(n, s, k, u)), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r)))), Fx.low4.cut(Nu.Fun(n, s, k, u), U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r))))))
    case Con{Em.Instr.i32{+x0}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(65, U321.Put(x0, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.get{+i}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(32, L.Uleb(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.set{+i}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(33, L.Uleb(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.tee{+i}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(34, L.Uleb(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.reg{+i}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(35, U321.Put(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(36, U321.Put(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.load{+a}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(41, U321.Put(3, L.Uleb(a, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.store{+a}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(55, U321.Put(3, L.Uleb(a, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.load8{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(49, U321.Put(0, U321.Put(0, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.store8{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(60, U321.Put(0, U321.Put(0, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.grow{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(64, U321.Put(0, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.call{+u}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(16, L.Uleb(u, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.br{+u}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(12, L.Uleb(u, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.jump{+f}, +rest}:
      bytes.fn(f, Lo.Low.code(rest, n), n, toks(rest, ts), r, Toks.bytes(ts, n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.goto{+t}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(19, L.Uleb(t, U321.Put(0, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {U321.Put(4, U321.Put(126, C.As.bytes(Lo.Low.code(a, n), U321.Put(5, C.As.bytes(Lo.Low.code(b, n), U321.Put(11, _)))))) == Toks.bytes(toks(Con{Em.Instr.if{a, b}, rest}, ts), n, r) : Bs()}
      %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(b, n), Toks.bytes(B(11, toks(rest, ts)), n, r)), Toks.bytes(toks(b, B(11, toks(rest, ts))), n, r), bytes(b, B(11, toks(rest, ts)), n, r)) : {U321.Put(4, U321.Put(126, C.As.bytes(Lo.Low.code(a, n), U321.Put(5, _)))) == Toks.bytes(toks(Con{Em.Instr.if{a, b}, rest}, ts), n, r) : Bs()}
      Equal.cong(Bs(), Bs(), x => U321.Put(4, U321.Put(126, x)), C.As.bytes(Lo.Low.code(a, n), Toks.bytes(B(5, toks(b, B(11, toks(rest, ts)))), n, r)), Toks.bytes(toks(a, B(5, toks(b, B(11, toks(rest, ts))))), n, r), bytes(a, B(5, toks(b, B(11, toks(rest, ts)))), n, r))
    case Con{Em.Instr.when{+a}, +rest}:
      %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {U321.Put(4, U321.Put(64, C.As.bytes(Lo.Low.code(a, n), U321.Put(11, _)))) == Toks.bytes(toks(Con{Em.Instr.when{a}, rest}, ts), n, r) : Bs()}
      Equal.cong(Bs(), Bs(), x => U321.Put(4, U321.Put(64, x)), C.As.bytes(Lo.Low.code(a, n), Toks.bytes(B(11, toks(rest, ts)), n, r)), Toks.bytes(toks(a, B(11, toks(rest, ts))), n, r), bytes(a, B(11, toks(rest, ts)), n, r))
    case Con{Em.Instr.loop{+a}, +rest}:
      %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)) : {U321.Put(3, U321.Put(126, C.As.bytes(Lo.Low.code(a, n), U321.Put(11, _)))) == Toks.bytes(toks(Con{Em.Instr.loop{a}, rest}, ts), n, r) : Bs()}
      Equal.cong(Bs(), Bs(), x => U321.Put(3, U321.Put(126, x)), C.As.bytes(Lo.Low.code(a, n), Toks.bytes(B(11, toks(rest, ts)), n, r)), Toks.bytes(toks(a, B(11, toks(rest, ts))), n, r), bytes(a, B(11, toks(rest, ts)), n, r))
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      Equal.trans(Bs(), C.Is.bytes(Fo.Flo.code(o), t, C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r))), C.Is.bytes(Fo.Flo.code(o), t, Toks.bytes(toks(rest, ts), n, r)), Toks.bytes(toks.flo(Fo.Flo.code(o), t, toks(rest, ts)), n, r),
        Equal.cong(Bs(), Bs(), x => C.Is.bytes(Fo.Flo.code(o), t, x), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)), bytes.flo(Fo.Flo.code(o), t, n, toks(rest, ts), r))
    case Con{Em.Instr.flat_grow{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(64, U321.Put(1, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.flat_store{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(55, U321.Put(67, U321.Put(1, U321.Put(0, x)))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.flat_load{}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(41, U321.Put(67, U321.Put(1, U321.Put(0, x)))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))

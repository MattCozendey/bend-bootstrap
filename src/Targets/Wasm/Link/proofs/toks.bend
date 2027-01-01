# Link: the bytes of a function in an object
# ===========================================
#
# Object writes a code as tokens: bytes, numbers in LEB128 and parts that have a name
# (toks). With the numbers of a module, the linker writes for each part of an object
# what the token says (link), which are the bytes of the code with these numbers
# (code), and as many as the object counts (size).

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/view_pick.bend as Vp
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
    case Tok.byte{b}: Ob.Out.byte(b, o)
    case Tok.uleb{x}: Ob.Out.uleb(x, o)
    case Tok.sleb{hi, lo}: Ob.Out.sleb(hi, lo, o)
    case Tok.high{hi}: Ob.Out.high(hi, o)
    case Tok.fn{+s, k, u}: Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o)
    case Tok.kind{k}: Ob.Out.label(k, p => Ob.Part.kind{p}, o)
    case Tok.fn_low{+s, k, u}: Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o)
    case Tok.kind_low{k}: Ob.Out.label(k, p => Ob.Part.kind_low{p}, o)
    case Tok.ctor{k, flags, lo}: Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, o)

def Toks.out(ts: List<&2, Tok>, o: Ob.Out) -> Ob.Out:
  match ts:
    case Nil{}: o
    case Con{t, rest}: Toks.out(rest, Tok.out(t, o))

# its bytes, then r
def Tok.bytes(t: Tok, +n: Nu.Nums, r: Bs()) -> Bs():
  match t:
    case Tok.byte{b}: U321.Put(b, r)
    case Tok.uleb{x}: L.Uleb(x, r)
    case Tok.sleb{hi, lo}: L.Sleb(hi, lo, r)
    case Tok.high{hi}: U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r))
    case Tok.fn{s, k, u}: Fx.Four(Nu.Fun(n, s, k, u), r)
    case Tok.kind{k}: Fx.Four(Nu.Lab(n, k), r)
    case Tok.fn_low{s, k, u}: Fx.Low4(Nu.Fun(n, s, k, u), r)
    case Tok.kind_low{k}: Fx.Low4(Nu.Lab(n, k), r)
    case Tok.ctor{k, flags, lo}:
      +hi = Em.Hi(Nu.Lab(n, k), flags)
      Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), r)

def Toks.bytes(ts: List<&2, Tok>, +n: Nu.Nums, r: Bs()) -> Bs():
  match ts:
    case Nil{}: r
    case Con{t, rest}: Tok.bytes(t, n, Toks.bytes(rest, n, r))

# Tokens of a code
# ----------------

def B(b: U32, ts: List<&2, Tok>) -> List<&2, Tok>:
  Con{Tok.byte{b}, ts}

def toks.mask(m: Em.Mask, ts: List<&2, Tok>) -> List<&2, Tok>:
  match m:
    case Em.Mask.none{}: B(127, ts)
    case Em.Mask.aligned{}: B(120, ts)
    case Em.Mask.high{}: B(128, B(128, B(128, B(128, B(112, ts)))))
    case Em.Mask.no_data{}: B(128, B(128, B(128, B(128, B(240, B(117, ts))))))
    case Em.Mask.no_u{}: B(255, B(255, B(255, B(255, B(255, B(119, ts))))))

def toks.fn(f: Nt.Fn, ts: List<&2, Tok>) -> List<&2, Tok>:
  match f:
    case Nt.Fn.def{s, k, u}: Con{Tok.fn{s, k, u}, ts}
    case Nt.Fn.rt{u}: Con{Tok.uleb{U32.from_nat(u)}, ts}

# an operation on floats, with the local t
def toks.flo(js: List<&2, Fo.Is>, +t: U32, ts: List<&2, Tok>) -> List<&2, Tok>:
  match js:
    case Nil{}: ts
    case Con{Fo.Is.op{o}, rest}: B(Fo.Flo.byte(o), toks.flo(rest, t, ts))
    case Con{Fo.Is.wrap{}, rest}: B(167, toks.flo(rest, t, ts))
    case Con{Fo.Is.from{}, rest}: B(190, toks.flo(rest, t, ts))
    case Con{Fo.Is.bits{}, rest}: B(188, toks.flo(rest, t, ts))
    case Con{Fo.Is.wide{}, rest}: B(173, toks.flo(rest, t, ts))
    case Con{Fo.Is.and{}, rest}: B(131, toks.flo(rest, t, ts))
    case Con{Fo.Is.less{}, rest}: B(84, toks.flo(rest, t, ts))
    case Con{Fo.Is.pick{}, rest}: B(27, toks.flo(rest, t, ts))
    case Con{Fo.Is.set{}, rest}: B(33, Con{Tok.uleb{t}, toks.flo(rest, t, ts)})
    case Con{Fo.Is.tee{}, rest}: B(34, Con{Tok.uleb{t}, toks.flo(rest, t, ts)})
    case Con{Fo.Is.get{}, rest}: B(32, Con{Tok.uleb{t}, toks.flo(rest, t, ts)})
    case Con{Fo.Is.num{hi, lo}, rest}: B(66, Con{Tok.sleb{hi, lo}, toks.flo(rest, t, ts)})

# the tokens of the code xs, then ts
def toks(xs: List<&2, Em.Instr>, ts: List<&2, Tok>) -> List<&2, Tok>:
  match xs:
    case Nil{}: ts
    case Con{Em.Instr.op{o}, rest}: B(Ob.Opcode.byte(o), toks(rest, ts))
    case Con{Em.Instr.i64{hi, lo}, rest}: B(66, Con{Tok.sleb{hi, lo}, toks(rest, ts)})
    case Con{Em.Instr.mask{m}, rest}: B(66, toks.mask(m, toks(rest, ts)))
    case Con{Em.Instr.ctor{k, flags, lo}, rest}: B(66, Con{Tok.ctor{k, flags, lo}, toks(rest, ts)})
    case Con{Em.Instr.kind{k}, rest}: B(66, Con{Tok.kind{k}, toks(rest, ts)})
    case Con{Em.Instr.lab{k}, rest}: B(66, Con{Tok.kind_low{k}, Con{Tok.high{Em.Hi(Em.Kind.lab(), Em.Flag.data())}, toks(rest, ts)}})
    case Con{Em.Instr.ref{hi, s, k, u}, rest}: B(66, Con{Tok.fn_low{s, k, u}, Con{Tok.high{hi}, toks(rest, ts)}})
    case Con{Em.Instr.i32{x}, rest}: B(65, B(x, toks(rest, ts)))
    case Con{Em.Instr.get{i}, rest}: B(32, Con{Tok.uleb{i}, toks(rest, ts)})
    case Con{Em.Instr.set{i}, rest}: B(33, Con{Tok.uleb{i}, toks(rest, ts)})
    case Con{Em.Instr.tee{i}, rest}: B(34, Con{Tok.uleb{i}, toks(rest, ts)})
    case Con{Em.Instr.reg{i}, rest}: B(35, B(i, toks(rest, ts)))
    case Con{Em.Instr.reg_set{i}, rest}: B(36, B(i, toks(rest, ts)))
    case Con{Em.Instr.load{a}, rest}: B(41, B(3, Con{Tok.uleb{a}, toks(rest, ts)}))
    case Con{Em.Instr.store{a}, rest}: B(55, B(3, Con{Tok.uleb{a}, toks(rest, ts)}))
    case Con{Em.Instr.load8{}, rest}: B(49, B(0, B(0, toks(rest, ts))))
    case Con{Em.Instr.store8{}, rest}: B(60, B(0, B(0, toks(rest, ts))))
    case Con{Em.Instr.grow{}, rest}: B(64, B(0, toks(rest, ts)))
    case Con{Em.Instr.call{u}, rest}: B(16, Con{Tok.uleb{u}, toks(rest, ts)})
    case Con{Em.Instr.br{u}, rest}: B(12, Con{Tok.uleb{u}, toks(rest, ts)})
    case Con{Em.Instr.jump{f}, rest}: B(18, toks.fn(f, toks(rest, ts)))
    case Con{Em.Instr.goto{t}, rest}: B(19, Con{Tok.uleb{t}, B(0, toks(rest, ts))})
    case Con{Em.Instr.if{a, b}, rest}: B(4, B(126, toks(a, B(5, toks(b, B(11, toks(rest, ts)))))))
    case Con{Em.Instr.when{a}, rest}: B(4, B(64, toks(a, B(11, toks(rest, ts)))))
    case Con{Em.Instr.loop{a}, rest}: B(3, B(126, toks(a, B(11, toks(rest, ts)))))
    case Con{Em.Instr.flo{o, t}, rest}: toks.flo(Fo.Flo.code(o), t, toks(rest, ts))
    case Con{Em.Instr.flat_grow{}, rest}: B(64, B(1, toks(rest, ts)))
    case Con{Em.Instr.flat_store{}, rest}: B(55, B(67, B(1, B(0, toks(rest, ts)))))
    case Con{Em.Instr.flat_load{}, rest}: B(41, B(67, B(1, B(0, toks(rest, ts)))))

# they are what Object writes
def out.mask(m: Em.Mask, -ts: List<&2, Tok>, -o: Ob.Out) -> {Toks.out(toks.mask(m, ts), o) == Toks.out(ts, Ob.Out.mask(m, o)) : Ob.Out}:
  match m:
    case Em.Mask.none{}: {==}
    case Em.Mask.aligned{}: {==}
    case Em.Mask.high{}: {==}
    case Em.Mask.no_data{}: {==}
    case Em.Mask.no_u{}: {==}

def out.fn(f: Nt.Fn, -ts: List<&2, Tok>, -o: Ob.Out) -> {Toks.out(toks.fn(f, ts), o) == Toks.out(ts, Ob.Out.fn(f, o)) : Ob.Out}:
  match f:
    case Nt.Fn.def{_, _, _}: {==}
    case Nt.Fn.rt{_}: {==}

def out.flo(js: List<&2, Fo.Is>, +t: U32, +ts: List<&2, Tok>, +o: Ob.Out) -> {Toks.out(toks.flo(js, t, ts), o) == Toks.out(ts, Ob.Out.flo(js, t, o)) : Ob.Out}:
  match js:
    case Nil{}: {==}
    case Con{Fo.Is.op{+x}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(Fo.Flo.byte(x), o))
    case Con{Fo.Is.wrap{}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(167, o))
    case Con{Fo.Is.from{}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(190, o))
    case Con{Fo.Is.bits{}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(188, o))
    case Con{Fo.Is.wide{}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(173, o))
    case Con{Fo.Is.and{}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(131, o))
    case Con{Fo.Is.less{}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(84, o))
    case Con{Fo.Is.pick{}, +rest}: out.flo(rest, t, ts, Ob.Out.byte(27, o))
    case Con{Fo.Is.set{}, +rest}: out.flo(rest, t, ts, Ob.Out.uleb(t, Ob.Out.byte(33, o)))
    case Con{Fo.Is.tee{}, +rest}: out.flo(rest, t, ts, Ob.Out.uleb(t, Ob.Out.byte(34, o)))
    case Con{Fo.Is.get{}, +rest}: out.flo(rest, t, ts, Ob.Out.uleb(t, Ob.Out.byte(32, o)))
    case Con{Fo.Is.num{+hi, +lo}, +rest}: out.flo(rest, t, ts, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o)))

def out(xs: List<&2, Em.Instr>, +ts: List<&2, Tok>, +o: Ob.Out) -> {Toks.out(toks(xs, ts), o) == Toks.out(ts, Ob.Out.code(xs, o)) : Ob.Out}:
  match xs:
    case Nil{}: {==}
    case Con{Em.Instr.op{+x}, +rest}: out(rest, ts, Ob.Out.byte(Ob.Opcode.byte(x), o))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}: out(rest, ts, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o)))
    case Con{Em.Instr.mask{+m}, +rest}:
      Equal.trans(Ob.Out, Toks.out(toks.mask(m, toks(rest, ts)), Ob.Out.byte(66, o)), Toks.out(toks(rest, ts), Ob.Out.mask(m, Ob.Out.byte(66, o))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.mask(m, Ob.Out.byte(66, o)))), out.mask(m, toks(rest, ts), Ob.Out.byte(66, o)), out(rest, ts, Ob.Out.mask(m, Ob.Out.byte(66, o))))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}: out(rest, ts, Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(66, o)))
    case Con{Em.Instr.kind{+k}, +rest}: out(rest, ts, Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(66, o)))
    case Con{Em.Instr.lab{+k}, +rest}: out(rest, ts, Ob.Out.high(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(k, p => Ob.Part.kind_low{p}, Ob.Out.byte(66, o))))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}: out(rest, ts, Ob.Out.high(hi, Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, Ob.Out.byte(66, o))))
    case Con{Em.Instr.i32{+x}, +rest}: out(rest, ts, Ob.Out.byte(x, Ob.Out.byte(65, o)))
    case Con{Em.Instr.get{+i}, +rest}: out(rest, ts, Ob.Out.uleb(i, Ob.Out.byte(32, o)))
    case Con{Em.Instr.set{+i}, +rest}: out(rest, ts, Ob.Out.uleb(i, Ob.Out.byte(33, o)))
    case Con{Em.Instr.tee{+i}, +rest}: out(rest, ts, Ob.Out.uleb(i, Ob.Out.byte(34, o)))
    case Con{Em.Instr.reg{+i}, +rest}: out(rest, ts, Ob.Out.byte(i, Ob.Out.byte(35, o)))
    case Con{Em.Instr.reg_set{+i}, +rest}: out(rest, ts, Ob.Out.byte(i, Ob.Out.byte(36, o)))
    case Con{Em.Instr.load{+a}, +rest}: out(rest, ts, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(41, o))))
    case Con{Em.Instr.store{+a}, +rest}: out(rest, ts, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(55, o))))
    case Con{Em.Instr.load8{}, +rest}: out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(49, o))))
    case Con{Em.Instr.store8{}, +rest}: out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(60, o))))
    case Con{Em.Instr.grow{}, +rest}: out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(64, o)))
    case Con{Em.Instr.call{+u}, +rest}: out(rest, ts, Ob.Out.uleb(u, Ob.Out.byte(16, o)))
    case Con{Em.Instr.br{+u}, +rest}: out(rest, ts, Ob.Out.uleb(u, Ob.Out.byte(12, o)))
    case Con{Em.Instr.jump{+f}, +rest}:
      Equal.trans(Ob.Out, Toks.out(toks.fn(f, toks(rest, ts)), Ob.Out.byte(18, o)), Toks.out(toks(rest, ts), Ob.Out.fn(f, Ob.Out.byte(18, o))), Toks.out(ts, Ob.Out.code(rest, Ob.Out.fn(f, Ob.Out.byte(18, o)))), out.fn(f, toks(rest, ts), Ob.Out.byte(18, o)), out(rest, ts, Ob.Out.fn(f, Ob.Out.byte(18, o))))
    case Con{Em.Instr.goto{+y}, +rest}: out(rest, ts, Ob.Out.byte(0, Ob.Out.uleb(y, Ob.Out.byte(19, o))))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +o0 = Ob.Out.byte(126, Ob.Out.byte(4, o))
      +o1 = Ob.Out.byte(5, Ob.Out.code(a, o0))
      +o2 = Ob.Out.byte(11, Ob.Out.code(b, o1))
      Equal.trans(Ob.Out, Toks.out(toks(a, B(5, toks(b, B(11, toks(rest, ts))))), o0), Toks.out(toks(b, B(11, toks(rest, ts))), o1), Toks.out(ts, Ob.Out.code(rest, o2)), out(a, B(5, toks(b, B(11, toks(rest, ts)))), o0),
        Equal.trans(Ob.Out, Toks.out(toks(b, B(11, toks(rest, ts))), o1), Toks.out(toks(rest, ts), o2), Toks.out(ts, Ob.Out.code(rest, o2)), out(b, B(11, toks(rest, ts)), o1), out(rest, ts, o2)))
    case Con{Em.Instr.when{+a}, +rest}:
      +o0 = Ob.Out.byte(64, Ob.Out.byte(4, o))
      +o1 = Ob.Out.byte(11, Ob.Out.code(a, o0))
      Equal.trans(Ob.Out, Toks.out(toks(a, B(11, toks(rest, ts))), o0), Toks.out(toks(rest, ts), o1), Toks.out(ts, Ob.Out.code(rest, o1)), out(a, B(11, toks(rest, ts)), o0), out(rest, ts, o1))
    case Con{Em.Instr.loop{+a}, +rest}:
      +o0 = Ob.Out.byte(126, Ob.Out.byte(3, o))
      +o1 = Ob.Out.byte(11, Ob.Out.code(a, o0))
      Equal.trans(Ob.Out, Toks.out(toks(a, B(11, toks(rest, ts))), o0), Toks.out(toks(rest, ts), o1), Toks.out(ts, Ob.Out.code(rest, o1)), out(a, B(11, toks(rest, ts)), o0), out(rest, ts, o1))
    case Con{Em.Instr.flo{+x, +t}, +rest}:
      Equal.trans(Ob.Out, Toks.out(toks.flo(Fo.Flo.code(x), t, toks(rest, ts)), o), Toks.out(toks(rest, ts), Ob.Out.flo(Fo.Flo.code(x), t, o)), Toks.out(ts, Ob.Out.code(rest, Ob.Out.flo(Fo.Flo.code(x), t, o))),
        out.flo(Fo.Flo.code(x), t, toks(rest, ts), o), out(rest, ts, Ob.Out.flo(Fo.Flo.code(x), t, o)))
    case Con{Em.Instr.flat_grow{}, +rest}: out(rest, ts, Ob.Out.byte(1, Ob.Out.byte(64, o)))
    case Con{Em.Instr.flat_store{}, +rest}: out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(55, o)))))
    case Con{Em.Instr.flat_load{}, +rest}: out(rest, ts, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(41, o)))))

# and what the bytes of the code with numbers are
def bytes.op(o: Em.Opcode, -r: Bs()) -> {C.Op.put(C.Op.byte(Lo.Low.op(o)), r) == U321.Put(Ob.Opcode.byte(o), r) : Bs()}:
  match o:
    case Em.Opcode.unreachable{}: {==}
    case Em.Opcode.return{}: {==}
    case Em.Opcode.select{}: {==}
    case Em.Opcode.add{}: {==}
    case Em.Opcode.sub{}: {==}
    case Em.Opcode.mul{}: {==}
    case Em.Opcode.div{}: {==}
    case Em.Opcode.rem{}: {==}
    case Em.Opcode.and{}: {==}
    case Em.Opcode.or{}: {==}
    case Em.Opcode.xor{}: {==}
    case Em.Opcode.shl{}: {==}
    case Em.Opcode.shr{}: {==}
    case Em.Opcode.popcnt{}: {==}
    case Em.Opcode.ctz{}: {==}
    case Em.Opcode.clz{}: {==}
    case Em.Opcode.eq{}: {==}
    case Em.Opcode.lt{}: {==}
    case Em.Opcode.ge{}: {==}
    case Em.Opcode.ge_s{}: {==}
    case Em.Opcode.eqz{}: {==}
    case Em.Opcode.add32{}: {==}
    case Em.Opcode.sub32{}: {==}
    case Em.Opcode.mul32{}: {==}
    case Em.Opcode.and32{}: {==}
    case Em.Opcode.or32{}: {==}
    case Em.Opcode.shl32{}: {==}
    case Em.Opcode.shr32{}: {==}
    case Em.Opcode.eqz32{}: {==}
    case Em.Opcode.wrap{}: {==}
    case Em.Opcode.extend{}: {==}
    case Em.Opcode.extend_s{}: {==}

def bytes.mask(m: Em.Mask, -n: Nu.Nums, -ts: List<&2, Tok>, -r: Bs()) -> {C.Mask.bytes(Lo.Low.mask(m), Toks.bytes(ts, n, r)) == Toks.bytes(toks.mask(m, ts), n, r) : Bs()}:
  match m:
    case Em.Mask.none{}: {==}
    case Em.Mask.aligned{}: {==}
    case Em.Mask.high{}: {==}
    case Em.Mask.no_data{}: {==}
    case Em.Mask.no_u{}: {==}

def bytes.fn(f: Nt.Fn, -rest: List<&2, C.As>, -n: Nu.Nums, -ts: List<&2, Tok>, -r: Bs(), -s: Bs(), h: {C.As.bytes(rest, s) == Toks.bytes(ts, n, r) : Bs()}) -> {C.As.bytes(Con{Lo.Low.jump(f, n), rest}, s) == Toks.bytes(B(18, toks.fn(f, ts)), n, r) : Bs()}:
  match f:
    case Nt.Fn.def{+s1, +k, +u}: Equal.cong(Bs(), Bs(), x => U321.Put(18, Fx.Four(Nu.Fun(n, s1, k, u), x)), C.As.bytes(rest, s), Toks.bytes(ts, n, r), h)
    case Nt.Fn.rt{+u}: Equal.cong(Bs(), Bs(), x => U321.Put(18, L.Uleb(U32.from_nat(u), x)), C.As.bytes(rest, s), Toks.bytes(ts, n, r), h)

def bytes.flo(js: List<&2, Fo.Is>, +t: U32, +n: Nu.Nums, +ts: List<&2, Tok>, +r: Bs()) -> {C.Is.bytes(js, t, Toks.bytes(ts, n, r)) == Toks.bytes(toks.flo(js, t, ts), n, r) : Bs()}:
  match js:
    case Nil{}: {==}
    case Con{Fo.Is.op{+o}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(Fo.Flo.byte(o), x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.wrap{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(167, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.from{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(190, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.bits{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(188, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.wide{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(173, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.and{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(131, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.less{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(84, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.pick{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(27, x), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.set{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(33, L.Uleb(t, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.tee{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(34, L.Uleb(t, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.get{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(32, L.Uleb(t, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))
    case Con{Fo.Is.num{+hi, +lo}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(66, L.Sleb(hi, lo, x)), C.Is.bytes(rest, t, Toks.bytes(ts, n, r)), Toks.bytes(toks.flo(rest, t, ts), n, r), bytes.flo(rest, t, n, ts, r))

def bytes.cut(+hi: U32, +u: U32, +rest: List<&2, Em.Instr>, +ts: List<&2, Tok>, +n: Nu.Nums, +r: Bs(), h: {C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)) == Toks.bytes(toks(rest, ts), n, r) : Bs()}) ->
  {U321.Put(66, Fx.Low(hi, Fx.Cut(u), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)))) == U321.Put(66, Fx.Low4(u, U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r))))) : Bs()}:
  +s = U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Toks.bytes(toks(rest, ts), n, r)))
  %Equal.sym(Bs(), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), h) : {U321.Put(66, Fx.Low(hi, Fx.Cut(u), _)) == U321.Put(66, Fx.Low4(u, s)) : Bs()}
  Equal.cong(Bs(), Bs(), x => U321.Put(66, x), Fx.Low4(Fx.Cut(u), s), Fx.Low4(u, s), Equal.sym(Bs(), Fx.Low4(u, s), Fx.Low4(Fx.Cut(u), s), Fx.low4.cut(u, s)))

def bytes(xs: List<&2, Em.Instr>, +ts: List<&2, Tok>, +n: Nu.Nums, +r: Bs()) -> {C.As.bytes(Lo.Low.code(xs, n), Toks.bytes(ts, n, r)) == Toks.bytes(toks(xs, ts), n, r) : Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{Em.Instr.op{+o}, +rest}:
      Equal.trans(Bs(), C.Op.put(C.Op.byte(Lo.Low.op(o)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r))), U321.Put(Ob.Opcode.byte(o), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r))), U321.Put(Ob.Opcode.byte(o), Toks.bytes(toks(rest, ts), n, r)), bytes.op(o, C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r))), Equal.cong(Bs(), Bs(), x => U321.Put(Ob.Opcode.byte(o), x), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(66, L.Sleb(hi, lo, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.mask{+m}, +rest}:
      Equal.trans(Bs(), U321.Put(66, C.Mask.bytes(Lo.Low.mask(m), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)))), U321.Put(66, C.Mask.bytes(Lo.Low.mask(m), Toks.bytes(toks(rest, ts), n, r))), U321.Put(66, Toks.bytes(toks.mask(m, toks(rest, ts)), n, r)), Equal.cong(Bs(), Bs(), x => U321.Put(66, C.Mask.bytes(Lo.Low.mask(m), x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r)),
        Equal.cong(Bs(), Bs(), x => U321.Put(66, x), C.Mask.bytes(Lo.Low.mask(m), Toks.bytes(toks(rest, ts), n, r)), Toks.bytes(toks.mask(m, toks(rest, ts)), n, r), bytes.mask(m, n, toks(rest, ts), r)))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(66, Fx.Ten(9n, Em.Hi(Nu.Lab(n, k), flags), lo, U32.is_ge(Em.Hi(Nu.Lab(n, k), flags), 2147483648), x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.kind{+k}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(66, Fx.Four(Nu.Lab(n, k), x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.lab{+k}, +rest}: bytes.cut(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Nu.Lab(n, k), rest, ts, n, r, bytes(rest, ts, n, r))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}: bytes.cut(hi, Nu.Fun(n, s, k, u), rest, ts, n, r, bytes(rest, ts, n, r))
    case Con{Em.Instr.i32{+x0}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(65, U321.Put(x0, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.get{+i}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(32, L.Uleb(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.set{+i}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(33, L.Uleb(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.tee{+i}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(34, L.Uleb(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.reg{+i}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(35, U321.Put(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.reg_set{+i}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(36, U321.Put(i, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.load{+a}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(41, U321.Put(3, L.Uleb(a, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.store{+a}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(55, U321.Put(3, L.Uleb(a, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.load8{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(49, U321.Put(0, U321.Put(0, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.store8{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(60, U321.Put(0, U321.Put(0, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.grow{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(64, U321.Put(0, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.call{+u}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(16, L.Uleb(u, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.br{+u}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(12, L.Uleb(u, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.jump{+f}, +rest}: bytes.fn(f, Lo.Low.code(rest, n), n, toks(rest, ts), r, Toks.bytes(ts, n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.goto{+t}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(19, L.Uleb(t, U321.Put(0, x))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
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
    case Con{Em.Instr.flat_grow{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(64, U321.Put(1, x)), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.flat_store{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(55, U321.Put(67, U321.Put(1, U321.Put(0, x)))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))
    case Con{Em.Instr.flat_load{}, +rest}: Equal.cong(Bs(), Bs(), x => U321.Put(41, U321.Put(67, U321.Put(1, U321.Put(0, x)))), C.As.bytes(Lo.Low.code(rest, n), Toks.bytes(ts, n, r)), Toks.bytes(toks(rest, ts), n, r), bytes(rest, ts, n, r))

# Plain-token view of Em.Instr (collapses all 21 non-named, non-nested instructions)
# ----------------------------------------------------------------------------------

def Tok.is_plain(t: Tok) -> Bool:
  match t:
    case Tok.byte{_}: True{}
    case Tok.uleb{_}: True{}
    case Tok.sleb{_, _}: True{}
    case Tok.high{_}: True{}
    case _: False{}

def Toks.plain(ts: List<&2, Tok>) -> Bool:
  match ts:
    case Nil{}: True{}
    case Con{t, rest}: Bool.and(Tok.is_plain(t), Toks.plain(rest))

def plain.mask.eq(m: Em.Mask, +ts: List<&2, Tok>) -> {toks.mask(m, ts) == List.append(&2, Tok, toks.mask(m, Nil{}), ts) : List<&2, Tok>}:
  match m:
    case Em.Mask.none{}: {==}
    case Em.Mask.aligned{}: {==}
    case Em.Mask.high{}: {==}
    case Em.Mask.no_data{}: {==}
    case Em.Mask.no_u{}: {==}

def plain.mask.ok(m: Em.Mask) -> {Toks.plain(toks.mask(m, Nil{})) == True{} : Bool}:
  match m:
    case Em.Mask.none{}: {==}
    case Em.Mask.aligned{}: {==}
    case Em.Mask.high{}: {==}
    case Em.Mask.no_data{}: {==}
    case Em.Mask.no_u{}: {==}

def plain.flo.eq(js: List<&2, Fo.Is>, +t: U32, +ts: List<&2, Tok>) -> {toks.flo(js, t, ts) == List.append(&2, Tok, toks.flo(js, t, Nil{}), ts) : List<&2, Tok>}:
  match js:
    case Nil{}: {==}
    case Con{Fo.Is.op{+o}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(Fo.Flo.byte(o), q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.wrap{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(167, q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.from{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(190, q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.bits{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(188, q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.wide{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(173, q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.and{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(131, q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.less{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(84, q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.pick{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(27, q), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.set{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(33, Con{Tok.uleb{t}, q}), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.tee{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(34, Con{Tok.uleb{t}, q}), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.get{}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(32, Con{Tok.uleb{t}, q}), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))
    case Con{Fo.Is.num{+hi, +lo}, +rest}: Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(66, Con{Tok.sleb{hi, lo}, q}), toks.flo(rest, t, ts), List.append(&2, Tok, toks.flo(rest, t, Nil{}), ts), plain.flo.eq(rest, t, ts))

def plain.flo.ok(js: List<&2, Fo.Is>, +t: U32) -> {Toks.plain(toks.flo(js, t, Nil{})) == True{} : Bool}:
  match js:
    case Nil{}: {==}
    case Con{Fo.Is.op{_}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.wrap{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.from{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.bits{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.wide{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.and{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.less{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.pick{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.set{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.tee{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.get{}, +rest}: plain.flo.ok(rest, t)
    case Con{Fo.Is.num{_, _}, +rest}: plain.flo.ok(rest, t)

def Instr.sees(-R: Type, -view: Em.Instr -> R) -> Em.Instr -> R -> Type:
  Vp.cases(Em.Instr -> R -> Type,
    \{Em.Instr.op: o => Vp.Mark(R, view(Em.Instr.op{o}));
    \{Em.Instr.i64: hi => lo => Vp.Mark(R, view(Em.Instr.i64{hi, lo}));
    \{Em.Instr.mask: m => Vp.Mark(R, view(Em.Instr.mask{m}));
    \{Em.Instr.ctor: k => fl => lo => Vp.Mark(R, view(Em.Instr.ctor{k, fl, lo}));
    \{Em.Instr.kind: k => Vp.Mark(R, view(Em.Instr.kind{k}));
    \{Em.Instr.lab: k => Vp.Mark(R, view(Em.Instr.lab{k}));
    \{Em.Instr.ref: hi => s => k => u => Vp.Mark(R, view(Em.Instr.ref{hi, s, k, u}));
    \{Em.Instr.i32: x => Vp.Mark(R, view(Em.Instr.i32{x}));
    \{Em.Instr.get: i => Vp.Mark(R, view(Em.Instr.get{i}));
    \{Em.Instr.set: i => Vp.Mark(R, view(Em.Instr.set{i}));
    \{Em.Instr.tee: i => Vp.Mark(R, view(Em.Instr.tee{i}));
    \{Em.Instr.reg: i => Vp.Mark(R, view(Em.Instr.reg{i}));
    \{Em.Instr.reg_set: i => Vp.Mark(R, view(Em.Instr.reg_set{i}));
    \{Em.Instr.load: a => Vp.Mark(R, view(Em.Instr.load{a}));
    \{Em.Instr.store: a => Vp.Mark(R, view(Em.Instr.store{a}));
    \{Em.Instr.load8: Vp.Mark(R, view(Em.Instr.load8{}));
    \{Em.Instr.store8: Vp.Mark(R, view(Em.Instr.store8{}));
    \{Em.Instr.grow: Vp.Mark(R, view(Em.Instr.grow{}));
    \{Em.Instr.call: u => Vp.Mark(R, view(Em.Instr.call{u}));
    \{Em.Instr.br: u => Vp.Mark(R, view(Em.Instr.br{u}));
    \{Em.Instr.jump: fn => Vp.Mark(R, view(Em.Instr.jump{fn}));
    \{Em.Instr.goto: t => Vp.Mark(R, view(Em.Instr.goto{t}));
    \{Em.Instr.if: a => b => Vp.Mark(R, view(Em.Instr.if{a, b}));
    \{Em.Instr.when: a => Vp.Mark(R, view(Em.Instr.when{a}));
    \{Em.Instr.loop: a => Vp.Mark(R, view(Em.Instr.loop{a}));
    \{Em.Instr.flo: o => t => Vp.Mark(R, view(Em.Instr.flo{o, t}));
    \{Em.Instr.flat_grow: Vp.Mark(R, view(Em.Instr.flat_grow{}));
    \{Em.Instr.flat_store: Vp.Mark(R, view(Em.Instr.flat_store{}));
    \{Em.Instr.flat_load: Vp.Mark(R, view(Em.Instr.flat_load{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})

def Instr.def(-R: Type, d: Em.Instr -> R) -> Em.Instr -> R:
  \{Em.Instr.op: +o => d(Em.Instr.op{o});
  \{Em.Instr.i64: +hi => +lo => d(Em.Instr.i64{hi, lo});
  \{Em.Instr.mask: +m => d(Em.Instr.mask{m});
  \{Em.Instr.ctor: +k => +fl => +lo => d(Em.Instr.ctor{k, fl, lo});
  \{Em.Instr.kind: +k => d(Em.Instr.kind{k});
  \{Em.Instr.lab: +k => d(Em.Instr.lab{k});
  \{Em.Instr.ref: +hi => +s => +k => +u => d(Em.Instr.ref{hi, s, k, u});
  \{Em.Instr.i32: +x => d(Em.Instr.i32{x});
  \{Em.Instr.get: +i => d(Em.Instr.get{i});
  \{Em.Instr.set: +i => d(Em.Instr.set{i});
  \{Em.Instr.tee: +i => d(Em.Instr.tee{i});
  \{Em.Instr.reg: +i => d(Em.Instr.reg{i});
  \{Em.Instr.reg_set: +i => d(Em.Instr.reg_set{i});
  \{Em.Instr.load: +a => d(Em.Instr.load{a});
  \{Em.Instr.store: +a => d(Em.Instr.store{a});
  \{Em.Instr.load8: d(Em.Instr.load8{});
  \{Em.Instr.store8: d(Em.Instr.store8{});
  \{Em.Instr.grow: d(Em.Instr.grow{});
  \{Em.Instr.call: +u => d(Em.Instr.call{u});
  \{Em.Instr.br: +u => d(Em.Instr.br{u});
  \{Em.Instr.jump: +fn => d(Em.Instr.jump{fn});
  \{Em.Instr.goto: +t => d(Em.Instr.goto{t});
  \{Em.Instr.if: +a => +b => d(Em.Instr.if{a, b});
  \{Em.Instr.when: +a => d(Em.Instr.when{a});
  \{Em.Instr.loop: +a => d(Em.Instr.loop{a});
  \{Em.Instr.flo: +o => +t => d(Em.Instr.flo{o, t});
  \{Em.Instr.flat_grow: d(Em.Instr.flat_grow{});
  \{Em.Instr.flat_store: d(Em.Instr.flat_store{});
  \{Em.Instr.flat_load: d(Em.Instr.flat_load{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Instr.plain.mask(-R: Type, f: Em.Instr -> R, d: Em.Instr -> R) -> Em.Instr -> R:
  \{Em.Instr.op: +o => f(Em.Instr.op{o});
  \{Em.Instr.i64: +hi => +lo => f(Em.Instr.i64{hi, lo});
  \{Em.Instr.mask: +m => f(Em.Instr.mask{m});
  \{Em.Instr.ctor: +k => +fl => +lo => d(Em.Instr.ctor{k, fl, lo});
  \{Em.Instr.kind: +k => d(Em.Instr.kind{k});
  \{Em.Instr.lab: +k => d(Em.Instr.lab{k});
  \{Em.Instr.ref: +hi => +s => +k => +u => d(Em.Instr.ref{hi, s, k, u});
  \{Em.Instr.i32: +x => f(Em.Instr.i32{x});
  \{Em.Instr.get: +i => f(Em.Instr.get{i});
  \{Em.Instr.set: +i => f(Em.Instr.set{i});
  \{Em.Instr.tee: +i => f(Em.Instr.tee{i});
  \{Em.Instr.reg: +i => f(Em.Instr.reg{i});
  \{Em.Instr.reg_set: +i => f(Em.Instr.reg_set{i});
  \{Em.Instr.load: +a => f(Em.Instr.load{a});
  \{Em.Instr.store: +a => f(Em.Instr.store{a});
  \{Em.Instr.load8: f(Em.Instr.load8{});
  \{Em.Instr.store8: f(Em.Instr.store8{});
  \{Em.Instr.grow: f(Em.Instr.grow{});
  \{Em.Instr.call: +u => f(Em.Instr.call{u});
  \{Em.Instr.br: +u => f(Em.Instr.br{u});
  \{Em.Instr.jump: +fn => d(Em.Instr.jump{fn});
  \{Em.Instr.goto: +t => f(Em.Instr.goto{t});
  \{Em.Instr.if: +a => +b => d(Em.Instr.if{a, b});
  \{Em.Instr.when: +a => d(Em.Instr.when{a});
  \{Em.Instr.loop: +a => d(Em.Instr.loop{a});
  \{Em.Instr.flo: +o => +t => f(Em.Instr.flo{o, t});
  \{Em.Instr.flat_grow: f(Em.Instr.flat_grow{});
  \{Em.Instr.flat_store: f(Em.Instr.flat_store{});
  \{Em.Instr.flat_load: f(Em.Instr.flat_load{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Instr.plain.rw(+v: Em.Instr, +as: List<&2, Tok>, -R: Type, -f: Em.Instr -> R, -d: Em.Instr -> R, -G: Em.Instr -> R -> Type,
  hp: {Toks.plain(as) == True{} : Bool},
  eq: @+rest: List<&2, Em.Instr> -> @+ts: List<&2, Tok> -> {toks(Con{v, rest}, ts) == List.append(&2, Tok, as, toks(rest, ts)) : List<&2, Tok>},
  hd: @+z: Em.Instr -> @+as0: List<&2, Tok> -> {Toks.plain(as0) == True{} : Bool} -> (@+rest: List<&2, Em.Instr> -> @+ts: List<&2, Tok> -> {toks(Con{z, rest}, ts) == List.append(&2, Tok, as0, toks(rest, ts)) : List<&2, Tok>}) -> G(z, d(z)),
  e: {f(v) == d(v) : R}) -> G(v, f(v)):
  %Equal.sym(R, f(v), d(v), e) : G(v, _)
  hd(v, as, hp, eq)

def Instr.is_blk(v: Em.Instr) -> Bool:
  match v:
    case Em.Instr.if{_, _}: True{}
    case Em.Instr.when{_}: True{}
    case Em.Instr.loop{_}: True{}
    case _: False{}

def Instr.plain(v: Em.Instr, -R: Type, -f: Em.Instr -> R, -d: Em.Instr -> R, -G: Em.Instr -> R -> Type,
  hb: {Instr.is_blk(v) == False{} : Bool},
  hd: @+z: Em.Instr -> @+as: List<&2, Tok> -> {Toks.plain(as) == True{} : Bool} -> (@+rest: List<&2, Em.Instr> -> @+ts: List<&2, Tok> -> {toks(Con{z, rest}, ts) == List.append(&2, Tok, as, toks(rest, ts)) : List<&2, Tok>}) -> G(z, d(z)),
  e: {Instr.sees(R, Instr.plain.mask(R, f, d)) == Instr.sees(R, Instr.def(R, d)) : Em.Instr -> R -> Type},
  h_ctor: @+k: Tb.Key() -> @+fl: U32 -> @+lo: U32 -> G(Em.Instr.ctor{k, fl, lo}, f(Em.Instr.ctor{k, fl, lo})),
  h_kind: @+k: Tb.Key() -> G(Em.Instr.kind{k}, f(Em.Instr.kind{k})),
  h_lab: @+k: Tb.Key() -> G(Em.Instr.lab{k}, f(Em.Instr.lab{k})),
  h_ref: @+hi: U32 -> @+s: Nt.Side -> @+k: Tb.Key() -> @+u: Nat -> G(Em.Instr.ref{hi, s, k, u}, f(Em.Instr.ref{hi, s, k, u})),
  h_jump: @+fn: Nt.Fn -> G(Em.Instr.jump{fn}, f(Em.Instr.jump{fn}))) -> G(v, f(v)):
  match v:
    case Em.Instr.op{+o}: Instr.plain.rw(Em.Instr.op{o}, [Tok.byte{Ob.Opcode.byte(o)}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.op{o}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.op{o}), {==}))
    case Em.Instr.i64{+hi, +lo}: Instr.plain.rw(Em.Instr.i64{hi, lo}, [Tok.byte{66}, Tok.sleb{hi, lo}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.i64{hi, lo}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.i64{hi, lo}), {==}))
    case Em.Instr.mask{+m}: Instr.plain.rw(Em.Instr.mask{m}, B(66, toks.mask(m, Nil{})), R, f, d, G, plain.mask.ok(m), +rest => +ts => Equal.cong(List<&2, Tok>, List<&2, Tok>, q => B(66, q), toks.mask(m, toks(rest, ts)), List.append(&2, Tok, toks.mask(m, Nil{}), toks(rest, ts)), plain.mask.eq(m, toks(rest, ts))), hd, Vp.point(Em.Instr, R, Em.Instr.mask{m}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.mask{m}), {==}))
    case Em.Instr.ctor{+k, +fl, +lo}: h_ctor(k, fl, lo)
    case Em.Instr.kind{+k}: h_kind(k)
    case Em.Instr.lab{+k}: h_lab(k)
    case Em.Instr.ref{+hi, +s, +k, +u}: h_ref(hi, s, k, u)
    case Em.Instr.i32{+x}: Instr.plain.rw(Em.Instr.i32{x}, [Tok.byte{65}, Tok.byte{x}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.i32{x}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.i32{x}), {==}))
    case Em.Instr.get{+i}: Instr.plain.rw(Em.Instr.get{i}, [Tok.byte{32}, Tok.uleb{i}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.get{i}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.get{i}), {==}))
    case Em.Instr.set{+i}: Instr.plain.rw(Em.Instr.set{i}, [Tok.byte{33}, Tok.uleb{i}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.set{i}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.set{i}), {==}))
    case Em.Instr.tee{+i}: Instr.plain.rw(Em.Instr.tee{i}, [Tok.byte{34}, Tok.uleb{i}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.tee{i}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.tee{i}), {==}))
    case Em.Instr.reg{+i}: Instr.plain.rw(Em.Instr.reg{i}, [Tok.byte{35}, Tok.byte{i}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.reg{i}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.reg{i}), {==}))
    case Em.Instr.reg_set{+i}: Instr.plain.rw(Em.Instr.reg_set{i}, [Tok.byte{36}, Tok.byte{i}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.reg_set{i}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.reg_set{i}), {==}))
    case Em.Instr.load{+a}: Instr.plain.rw(Em.Instr.load{a}, [Tok.byte{41}, Tok.byte{3}, Tok.uleb{a}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.load{a}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.load{a}), {==}))
    case Em.Instr.store{+a}: Instr.plain.rw(Em.Instr.store{a}, [Tok.byte{55}, Tok.byte{3}, Tok.uleb{a}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.store{a}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.store{a}), {==}))
    case Em.Instr.load8{}: Instr.plain.rw(Em.Instr.load8{}, [Tok.byte{49}, Tok.byte{0}, Tok.byte{0}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.load8{}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.load8{}), {==}))
    case Em.Instr.store8{}: Instr.plain.rw(Em.Instr.store8{}, [Tok.byte{60}, Tok.byte{0}, Tok.byte{0}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.store8{}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.store8{}), {==}))
    case Em.Instr.grow{}: Instr.plain.rw(Em.Instr.grow{}, [Tok.byte{64}, Tok.byte{0}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.grow{}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.grow{}), {==}))
    case Em.Instr.call{+u}: Instr.plain.rw(Em.Instr.call{u}, [Tok.byte{16}, Tok.uleb{u}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.call{u}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.call{u}), {==}))
    case Em.Instr.br{+u}: Instr.plain.rw(Em.Instr.br{u}, [Tok.byte{12}, Tok.uleb{u}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.br{u}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.br{u}), {==}))
    case Em.Instr.jump{+fn}: h_jump(fn)
    case Em.Instr.goto{+t}: Instr.plain.rw(Em.Instr.goto{t}, [Tok.byte{19}, Tok.uleb{t}, Tok.byte{0}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.goto{t}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.goto{t}), {==}))
    case Em.Instr.if{+a, +b}: Kt.ft(G(Em.Instr.if{a, b}, f(Em.Instr.if{a, b})), hb)
    case Em.Instr.when{+a}: Kt.ft(G(Em.Instr.when{a}, f(Em.Instr.when{a})), hb)
    case Em.Instr.loop{+a}: Kt.ft(G(Em.Instr.loop{a}, f(Em.Instr.loop{a})), hb)
    case Em.Instr.flo{+o, +t}: Instr.plain.rw(Em.Instr.flo{o, t}, toks.flo(Fo.Flo.code(o), t, Nil{}), R, f, d, G, plain.flo.ok(Fo.Flo.code(o), t), +rest => +ts => plain.flo.eq(Fo.Flo.code(o), t, toks(rest, ts)), hd, Vp.point(Em.Instr, R, Em.Instr.flo{o, t}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.flo{o, t}), {==}))
    case Em.Instr.flat_grow{}: Instr.plain.rw(Em.Instr.flat_grow{}, [Tok.byte{64}, Tok.byte{1}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.flat_grow{}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.flat_grow{}), {==}))
    case Em.Instr.flat_store{}: Instr.plain.rw(Em.Instr.flat_store{}, [Tok.byte{55}, Tok.byte{67}, Tok.byte{1}, Tok.byte{0}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.flat_store{}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.flat_store{}), {==}))
    case Em.Instr.flat_load{}: Instr.plain.rw(Em.Instr.flat_load{}, [Tok.byte{41}, Tok.byte{67}, Tok.byte{1}, Tok.byte{0}], R, f, d, G, {==}, +_ => +_ => {==}, hd, Vp.point(Em.Instr, R, Em.Instr.flat_load{}, Instr.sees(R, Instr.plain.mask(R, f, d)), Instr.sees(R, Instr.def(R, d)), e, d(Em.Instr.flat_load{}), {==}))

def Code.ind(~C: Data, ~P: C -> List<&2, Em.Instr> -> Type,
  ~h_nil: @+c: C -> P(c, Nil{}),
  ~h_if: @+c: C -> @+a: List<&2, Em.Instr> -> @+b: List<&2, Em.Instr> -> @+rest: List<&2, Em.Instr> -> P(c, a) -> P(c, b) -> P(c, rest) -> P(c, Con{Em.Instr.if{a, b}, rest}),
  ~h_when: @+c: C -> @+a: List<&2, Em.Instr> -> @+rest: List<&2, Em.Instr> -> P(c, a) -> P(c, rest) -> P(c, Con{Em.Instr.when{a}, rest}),
  ~h_loop: @+c: C -> @+a: List<&2, Em.Instr> -> @+rest: List<&2, Em.Instr> -> P(c, a) -> P(c, rest) -> P(c, Con{Em.Instr.loop{a}, rest}),
  ~h_other: @+c: C -> @+x: Em.Instr -> @+rest: List<&2, Em.Instr> -> {Instr.is_blk(x) == False{} : Bool} -> P(c, rest) -> P(c, Con{x, rest}),
  +c: C, xs: List<&2, Em.Instr>) -> P(c, xs):
  match xs:
    case Nil{}: h_nil(c)
    case Con{Em.Instr.if{+a, +b}, +rest}: h_if(c, a, b, rest, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, a), Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, b), Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.when{+a}, +rest}: h_when(c, a, rest, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, a), Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.loop{+a}, +rest}: h_loop(c, a, rest, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, a), Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.op{+o}, +rest}: h_other(c, Em.Instr.op{o}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}: h_other(c, Em.Instr.i64{hi, lo}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.mask{+m}, +rest}: h_other(c, Em.Instr.mask{m}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.ctor{+k, +fl, +lo}, +rest}: h_other(c, Em.Instr.ctor{k, fl, lo}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.kind{+k}, +rest}: h_other(c, Em.Instr.kind{k}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.lab{+k}, +rest}: h_other(c, Em.Instr.lab{k}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}: h_other(c, Em.Instr.ref{hi, s, k, u}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.i32{+x}, +rest}: h_other(c, Em.Instr.i32{x}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.get{+i}, +rest}: h_other(c, Em.Instr.get{i}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.set{+i}, +rest}: h_other(c, Em.Instr.set{i}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.tee{+i}, +rest}: h_other(c, Em.Instr.tee{i}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.reg{+i}, +rest}: h_other(c, Em.Instr.reg{i}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.reg_set{+i}, +rest}: h_other(c, Em.Instr.reg_set{i}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.load{+a}, +rest}: h_other(c, Em.Instr.load{a}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.store{+a}, +rest}: h_other(c, Em.Instr.store{a}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.load8{}, +rest}: h_other(c, Em.Instr.load8{}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.store8{}, +rest}: h_other(c, Em.Instr.store8{}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.grow{}, +rest}: h_other(c, Em.Instr.grow{}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.call{+u}, +rest}: h_other(c, Em.Instr.call{u}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.br{+u}, +rest}: h_other(c, Em.Instr.br{u}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.jump{+fn}, +rest}: h_other(c, Em.Instr.jump{fn}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.goto{+t}, +rest}: h_other(c, Em.Instr.goto{t}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.flo{+o, +t}, +rest}: h_other(c, Em.Instr.flo{o, t}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.flat_grow{}, +rest}: h_other(c, Em.Instr.flat_grow{}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.flat_store{}, +rest}: h_other(c, Em.Instr.flat_store{}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))
    case Con{Em.Instr.flat_load{}, +rest}: h_other(c, Em.Instr.flat_load{}, rest, {==}, Code.ind(~C, ~P, ~h_nil, ~h_if, ~h_when, ~h_loop, ~h_other, c, rest))

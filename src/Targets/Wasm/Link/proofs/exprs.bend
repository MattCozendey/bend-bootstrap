# Link: the code of an expression pushes its word
# ===============================================
#
# put: when the expression is valid (Nt.Exp.is_valid) in a code that has bound n locals.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/valid.bend as V
import ../../shared/proofs/typed.bend as T
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te
import ./ops.bend as Op
import ./op_put.bend as OpPut
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

def Is() -> Data:
  Ad.Is()

def Vs() -> Data:
  Ad.Vs()

# Where a code is
# ---------------

# how many registers there are
def Cn.regs(n: V.Cn) -> Nat:
  match n:
    case V.Cn{_, _, _, _, _, g, _}:
      g

def Hp.at(hp: Em.Hp, +l: Ad.Lim) -> Data:
  match hp:
    case Em.Hp.global{}:
      Unit
    case Em.Hp.local{h, _}:
      {Ad.Lim.has(l, h) == True{} : Bool}

def Hp.ok(hp: Em.Hp, +c: Ad.Cx) -> Data:
  Hp.at(hp, Ad.Cx.l(c))

# the first n locals are there
def Locals(+n: Nat, l: Ad.Lim) -> Data:
  match l:
    case Ad.Lim.at{+k}:
      K.P2({Nat.is_le(n, k) == True{} : Bool}, {N.fits(Nu.n32(), k) == True{} : Bool})
    case Ad.Lim.none{}:
      Unit

# what the code of a function finds: 8 registers; its first n locals; the local for a word
# that is used twice, and the one for the register hp; and labels with small numbers
def Ok(at: Em.At, +c: Ad.Cx, +n: Nat) -> Data:
  K.P2(Te.Ok(Em.At.tmp(at), c), K.P2(Hp.ok(Em.At.hp(at), c), K.P2({Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}, Locals(n, Ad.Cx.l(c)))))

def ok.tmp(-at: Em.At, -c: Ad.Cx, -n: Nat, h: Ok(at, c, n)) -> Te.Ok(Em.At.tmp(at), c):
  (a, _) = h
  a

def ok.hp(-at: Em.At, -c: Ad.Cx, -n: Nat, h: Ok(at, c, n)) -> Hp.ok(Em.At.hp(at), c):
  (_, r) = h
  (a, _) = r
  a

def ok.regs(-at: Em.At, -c: Ad.Cx, -n: Nat, h: Ok(at, c, n)) -> {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}:
  (_, r) = h
  (_, s) = r
  (a, _) = s
  a

def ok.locals(-at: Em.At, -c: Ad.Cx, -n: Nat, h: Ok(at, c, n)) -> Locals(n, Ad.Cx.l(c)):
  (_, r) = h
  (_, s) = r
  (_, a) = s
  a

# the local i, as its number
def has.at(+i: Nat, +k: Nat, +h: {Nat.is_lt(i, k) == True{} : Bool}, f: {N.fits(Nu.n32(), k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.from_nat(i)), k) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, N.fits.le(Nu.n32(), i, k, K.lt.weak(i, k, h), f))) : {Nat.is_lt(_, k) == True{} : Bool}
  h

def has.lim(+i: Nat, +n: Nat, l: Ad.Lim, h: {Nat.is_lt(i, n) == True{} : Bool}, e: Locals(n, l)) -> {Ad.Lim.has(l, U32.from_nat(i)) == True{} : Bool}:
  match l:
    case Ad.Lim.at{+k}:
      (a, f) = e
      has.at(i, k, K.lt.le.lt(i, n, k, h, a), f)
    case Ad.Lim.none{}:
      {==}

def has(+i: Nat, +n: Nat, +c: Ad.Cx, h: {Nat.is_lt(i, n) == True{} : Bool}, e: Locals(n, Ad.Cx.l(c))) -> Ad.Has(U32.from_nat(i), c):
  has.lim(i, n, Ad.Cx.l(c), h, e)

# Registers
# ---------

def reg.seen(+i: U32, n: V.Cn, h: {Nat.is_lt(U32.to_nat(i), 8n) == True{} : Bool}, e: {Cn.regs(n) == 8n : Nat}) -> {T.Reg.seen(i, n) == True{} : Bool}:
  match n:
    case V.Cn{_, _, _, _, _, +g, _}:
      %Equal.sym(Nat, g, 8n, e) : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}
      h

def reg(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: {Nat.is_lt(U32.to_nat(i), 8n) == True{} : Bool}, f: {U32.is_lt(i, 128) == True{} : Bool}, e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) ->
  Ad.Adds(Con{Em.Instr.reg{i}, ps}, ps, us, Con{True{}, us}, c):
  ({==}, (Ad.and(T.Reg.seen(i, Ad.Cx.cn(c)), Ad.Seen(ps, c), Ad.Seen(ps, c), reg.seen(i, Ad.Cx.cn(c), h, e), {==}), (Ad.and(U32.is_lt(i, 128), Ad.Fits(ps, c), Ad.Fits(ps, c), f, {==}), (0n, {==}))))

def reg_set(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: {Nat.is_lt(U32.to_nat(i), 8n) == True{} : Bool}, f: {U32.is_lt(i, 128) == True{} : Bool}, e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) ->
  Ad.Adds(Con{Em.Instr.reg_set{i}, ps}, ps, Con{True{}, us}, us, c):
  ({==}, (Ad.and(T.Reg.seen(i, Ad.Cx.cn(c)), Ad.Seen(ps, c), Ad.Seen(ps, c), reg.seen(i, Ad.Cx.cn(c), h, e), {==}), (Ad.and(U32.is_lt(i, 128), Ad.Fits(ps, c), Ad.Fits(ps, c), f, {==}), (0n, {==}))))

def get(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: Ad.Has(i, c)) -> Ad.Adds(Em.Put.get(i, ps), ps, us, Con{True{}, us}, c):
  ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), i), Ad.Seen(ps, c), Ad.Seen(ps, c), h, {==}), ({==}, (0n, {==}))))

def set(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: Ad.Has(i, c)) -> Ad.Adds(Em.Put.set(i, ps), ps, Con{True{}, us}, us, c):
  ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), i), Ad.Seen(ps, c), Ad.Seen(ps, c), h, {==}), ({==}, (1n, {==}))))

# add a number
def more.if(zero: Bool, -n: U32, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Put.more.if(zero, n, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match zero:
    case True{}:
      Ad.none(ps, Con{True{}, us}, c)
    case False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def hp.get(hp: Em.Hp, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: Hp.ok(hp, c), e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.get(hp, ps), ps, us, Con{True{}, us}, c):
  match hp:
    case Em.Hp.global{}:
      reg(0, ps, us, c, {==}, {==}, e)
    case Em.Hp.local{+j, +n}:
      Ad.then(Em.Put.get(j, Em.Put.more(n, ps)), Em.Put.more(n, ps), ps, us, Con{True{}, us}, Con{True{}, us}, c, get(j, Em.Put.more(n, ps), us, c, h), more.if(U32.is_zero(n), n, ps, us, c))

def Reg.low(p: Nat) -> Bool:
  Nat.is_lt(U32.to_nat(U32.inc(U32.from_nat(p))), 8n)

def Reg.byte(p: Nat) -> Bool:
  U32.is_lt(U32.inc(U32.from_nat(p)), 128)

def reg.put(i: Nat, +hp: Em.Hp, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: Hp.ok(hp, c), +e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}, +v: {Nat.is_lt(i, 8n) == True{} : Bool}) -> Ad.Adds(Em.Reg.put(i, hp, ps), ps, us, Con{True{}, us}, c):
  match i:
    case 0n:
      hp.get(hp, ps, us, c, h, e)
    case 1n++p:
      +l = K.lt.le(p, 7n, v)
      reg(U32.inc(U32.from_nat(p)), ps, us, c, Wo.each(~Reg.low, 6n, p, {==}, l), Wo.each(~Reg.byte, 6n, p, {==}, l), e)

# Expressions
# -----------

def second(two: Bool, -y: Is() -> Is(), -ps: Is(), -v: Bool, -us: Vs(), -c: Ad.Cx, h: Ad.Adds(y(ps), ps, Con{v, us}, Con{True{}, Con{v, us}}, c)) -> Ad.Adds(Em.Second.put(two, y, ps), ps, Con{v, us}, Te.Two(two, v, us), c):
  match two:
    case True{}:
      h
    case False{}:
      Ad.none(ps, Con{v, us}, c)

# what Exp.put does with the operation o
def Exp.op(+o: Nt.Op, x: Nt.Exp, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Exp.put(x, at, Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps))))

def op(+o: Nt.Op, -x: Nt.Exp, -y: Nt.Exp, +at: Em.At, -ps: Is(), -us: Vs(), +c: Ad.Cx, +h: Te.Ok(Em.At.tmp(at), c), v: {Nt.Op.is_valid(o) == True{} : Bool},
  px: Ad.Adds(Em.Exp.put(x, at, Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))), Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps))), us, Con{True{}, us}, c),
  py: Ad.Adds(Em.Exp.put(y, at, Em.Op.fin(o, Em.At.tmp(at), ps)), Em.Op.fin(o, Em.At.tmp(at), ps), Con{Op.Op.wide(o), us}, Con{True{}, Con{Op.Op.wide(o), us}}, c)) ->
  Ad.Adds(Exp.op(o, x, y, at, ps), ps, us, Con{True{}, us}, c):
  +t = Em.At.tmp(at)
  Ad.then(Exp.op(o, x, y, at, ps), Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, t, ps))), ps, us, Con{True{}, us}, Con{True{}, us}, c, px,
    Ad.then(Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, t, ps))), Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, t, ps)), ps, Con{True{}, us}, Con{Op.Op.wide(o), us}, Con{True{}, us}, c,
      Op.op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, t, ps)), us, c),
      Ad.then(Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, t, ps)), Em.Op.fin(o, t, ps), ps, Con{Op.Op.wide(o), us}, Te.Two(Em.Op.is_two(o), Op.Op.wide(o), us), Con{True{}, us}, c,
        second(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, t, ps), Op.Op.wide(o), us, c, py), Op.op.fin(o, ps, us, t, c, h, v))))

# the code of a test: the words x and y, then the test
def Test.of(+o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Exp.put(x, at, Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps))))

def test(+o: Nt.Test, -x: Nt.Exp, -y: Nt.Exp, +at: Em.At, -ps: Is(), -us: Vs(), +c: Ad.Cx, +h: Te.Ok(Em.At.tmp(at), c),
  px: Ad.Adds(Em.Exp.put(x, at, Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))), Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps))), us, Con{True{}, us}, c),
  py: Ad.Adds(Em.Exp.put(y, at, Em.Test.fin(o, Em.At.tmp(at), ps)), Em.Test.fin(o, Em.At.tmp(at), ps), Con{Te.Test.wide(o), us}, Con{True{}, Con{Te.Test.wide(o), us}}, c)) ->
  Ad.Adds(Test.of(o, x, y, at, ps), ps, us, Con{False{}, us}, c):
  +t = Em.At.tmp(at)
  Ad.then(Test.of(o, x, y, at, ps), Em.Test.mid(o, t, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, t, ps))), ps, us, Con{True{}, us}, Con{False{}, us}, c, px,
    Ad.then(Em.Test.mid(o, t, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, t, ps))), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, t, ps)), ps, Con{True{}, us}, Con{Te.Test.wide(o), us}, Con{False{}, us}, c,
      Te.test.mid(o, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, t, ps)), us, t, c, h),
      Ad.then(Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, t, ps)), Em.Test.fin(o, t, ps), ps, Con{Te.Test.wide(o), us}, Te.Two(Em.Test.is_two(o), Te.Test.wide(o), us), Con{False{}, us}, c,
        second(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, t, ps), Te.Test.wide(o), us, c, py), Te.test.fin(o, ps, us, t, c, h))))

# the code of an operation after that of its first word
def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  OpPut.After(o, y, at, ps)

# the parts of a valid operation are valid. A case of Exp.put must not unfold the check
# of a word: Bend would count up to Nt.Cell.limit()
def op.vo(+o: Nt.Op, +x: Nt.Exp, -y: Nt.Exp, +n: Nat, v: {Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n) == True{} : Bool}) -> {Nt.Op.is_valid(o) == True{} : Bool}:
  K.and.l(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v))

def op.vx(+o: Nt.Op, +x: Nt.Exp, -y: Nt.Exp, +n: Nat, v: {Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n) == True{} : Bool}) -> {Nt.Exp.is_valid(x, n) == True{} : Bool}:
  K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v))

def op.vy(+o: Nt.Op, +x: Nt.Exp, -y: Nt.Exp, +n: Nat, v: {Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n) == True{} : Bool}) -> {Nt.Exp.is_valid(y, n) == True{} : Bool}:
  K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)

# z: the code of the operation o of x and y, when no other code is shorter
def op.at(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ok(at, c, n), -z: Is(), v: {Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n) == True{} : Bool},
  px: Ad.Adds(Em.Exp.put(x, at, After(o, y, at, ps)), After(o, y, at, ps), us, Con{True{}, us}, c),
  py: Ad.Adds(Em.Exp.put(y, at, Em.Op.fin(o, Em.At.tmp(at), ps)), Em.Op.fin(o, Em.At.tmp(at), ps), Con{Op.Op.wide(o), us}, Con{True{}, Con{Op.Op.wide(o), us}}, c),
  e: {Em.Exp.put(x, at, After(o, y, at, ps)) == z : Is()}) -> Ad.Adds(z, ps, us, Con{True{}, us}, c):
  %e : Ad.Adds(_, ps, us, Con{True{}, us}, c)
  op(o, x, y, at, ps, us, c, ok.tmp(at, c, n, h), op.vo(o, x, y, n, v), px, py)

def op.put(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ok(at, c, n), +v: {Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n) == True{} : Bool},
  w: OpPut.Put<o, x, y, at, ps>,
  ix: @+qs: Is() -> @+vx: {Nt.Exp.is_valid(x, n) == True{} : Bool} -> Ad.Adds(Em.Exp.put(x, at, qs), qs, us, Con{True{}, us}, c),
  iy: @+qs: Is() -> @+vy: {Nt.Exp.is_valid(y, n) == True{} : Bool} -> Ad.Adds(Em.Exp.put(y, at, qs), qs, Con{Op.Op.wide(o), us}, Con{True{}, Con{Op.Op.wide(o), us}}, c)) -> Ad.Adds(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), ps, us, Con{True{}, us}, c):
  match w:
    case OpPut.Put.plain{ep}:
      op.at(o, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), v, ix(After(o, y, at, ps), op.vx(o, x, y, n, v)), iy(Em.Op.fin(o, Em.At.tmp(at), ps), op.vy(o, x, y, n, v)), Equal.sym(Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, After(o, y, at, ps)), ep))
    case OpPut.Put.shln{+j, _, _, ep}:
      +q = Em.Shift.by(Nat.is_lt(j, Nu.n32()), Em.Opcode.shl32{}, U32.from_nat(j), ps)
      %Equal.sym(Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, q), ep) : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, ix(q, op.vx(o, x, y, n, v)), Op.by.shl(j, ps, us, c))
    case OpPut.Put.shrn{+j, _, _, ep}:
      +q = Em.Shift.by(Nat.is_lt(j, Nu.n32()), Em.Opcode.shr32{}, U32.from_nat(j), ps)
      %Equal.sym(Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, q), ep) : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, ix(q, op.vx(o, x, y, n, v)), Op.by.shr(j, ps, us, c))
    case OpPut.Put.plus{+j, _, _, ep}:
      +q = Em.Put.add(ps)
      %Equal.sym(Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, Em.Eight.put(j, q)), ep) : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      Ad.then(Em.Exp.put(x, at, Em.Eight.put(j, q)), Em.Eight.put(j, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, ix(Em.Eight.put(j, q), op.vx(o, x, y, n, v)),
        Ad.then(Em.Eight.put(j, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, q, Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))
    case OpPut.Put.minus{+j, _, _, ep}:
      +q = Em.Put.sub(ps)
      %Equal.sym(Is(), Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), Em.Exp.put(x, at, Em.Eight.put(j, q)), ep) : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      Ad.then(Em.Exp.put(x, at, Em.Eight.put(j, q)), Em.Eight.put(j, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, ix(Em.Eight.put(j, q), op.vx(o, x, y, n, v)),
        Ad.then(Em.Eight.put(j, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, q, Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))

# the code after the two words of Exp.byte
def Byte.put(ps: Is()) -> Is():
  Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))

def put(e: Nt.Exp, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ok(at, c, n), +v: {Nt.Exp.is_valid(e, n) == True{} : Bool}) -> Ad.Adds(Em.Exp.put(e, at, ps), ps, us, Con{True{}, us}, c):
  match e:
    case Nt.Exp.loc{+i}:
      get(U32.from_nat(i), ps, us, c, has(i, n, c, v, ok.locals(at, c, n, h)))
    case Nt.Exp.imm{+w}:
      Wo.put(w, ps, us, c, v)
    case Nt.Exp.reg{+i}:
      reg.put(i, Em.At.hp(at), ps, us, c, ok.hp(at, c, n, h), ok.regs(at, c, n, h), v)
    case Nt.Exp.load{+x, +i}:
      Ad.then(Em.Exp.put(x, at, Em.Put.load(i, ps)), Em.Put.load(i, ps), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Em.Put.load(i, ps), us, c, n, h, v), Te.loads(i, ps, us, c))
    case Nt.Exp.field{+k, +x, +i}:
      +q = Em.Field.put(Nt.Special.of(k), i, Em.At.tmp(at), ps)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, q, us, c, n, h, v), Te.field(Nt.Special.of(k), i, ps, us, Em.At.tmp(at), c, ok.tmp(at, c, n, h)))
    case Nt.Exp.byte{+x, +y}:
      +q = Byte.put(ps)
      Ad.then(Em.Exp.put(x, at, Em.Exp.put(y, at, q)), Em.Exp.put(y, at, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Em.Exp.put(y, at, q), us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)),
        Ad.then(Em.Exp.put(y, at, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, put(y, at, q, Con{True{}, us}, c, n, h, K.and.r(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)), ({==}, ({==}, ({==}, (0n, {==}))))))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +vo = Nt.Test.is_valid(o)
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +va = Nt.Exp.is_valid(a, n)
      +vb = Nt.Exp.is_valid(b, n)
      +v1 = K.and.l(vo && vx && vy && va, vb, v)
      +v2 = K.and.l(vo && vx && vy, va, v1)
      +v3 = K.and.l(vo && vx, vy, v2)
      +qa = Em.Exp.put(a, at, Nil{})
      +qb = Em.Exp.put(b, at, Nil{})
      +qi = Em.Put.if(qa, qb, ps)
      +t = Em.At.tmp(at)
      +fin = Em.Test.fin(o, t, qi)
      Ad.then(Test.of(o, x, y, at, qi), qi, ps, us, Con{False{}, us}, Con{True{}, us}, c,
        test(o, x, y, at, qi, us, c, ok.tmp(at, c, n, h), put(x, at, Em.Test.mid(o, t, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, v3)), put(y, at, fin, Con{Te.Test.wide(o), us}, c, n, h, K.and.r(vo && vx, vy, v2))),
        Ad.if(qa, qb, ps, us, c, 0n, 0n, Ad.whole.of(qa, Ad.Cx.in(c), put(a, at, Nil{}, Nil{}, Ad.Cx.in(c), n, h, K.and.r(vo && vx && vy, va, v1))), Ad.whole.of(qb, Ad.Cx.in(c), put(b, at, Nil{}, Nil{}, Ad.Cx.in(c), n, h, K.and.r(vo && vx && vy && va, vb, v)))))
    case Nt.Exp.op{+o, +x, +y}:
      op.put(o, x, y, at, ps, us, c, n, h, v, OpPut.put(o, y, x, at, ps), qs => vx => put(x, at, qs, us, c, n, h, vx), qs => vy => put(y, at, qs, Con{Op.Op.wide(o), us}, c, n, h, vy))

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
import ../../../../Shared/proofs/u32.bend as U321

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
      K.P2({Nat.is_le(n, k) == True{} : Bool}, {N.fits(32n, k) == True{} : Bool})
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
def has.at(+i: Nat, +k: Nat, +h: {Nat.is_lt(i, k) == True{} : Bool}, f: {N.fits(32n, k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.from_nat(i)), k) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, N.fits.le(32n, i, k, K.lt.weak(i, k, h), f))) : {Nat.is_lt(_, k) == True{} : Bool}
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
  Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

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
    case Nt.Exp.op{Nt.Op.q1{}, +x, +y}:
      op.at(Nt.Op.q1{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.q1{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.q1{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.q1{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.q1{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.q1{}), us}, c, n, h, op.vy(Nt.Op.q1{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.succ{}, +x, +y}:
      op.at(Nt.Op.succ{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.succ{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.succ{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.succ{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.succ{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.succ{}), us}, c, n, h, op.vy(Nt.Op.succ{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.cons{}, +x, +y}:
      op.at(Nt.Op.cons{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.cons{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.cons{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.cons{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.cons{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.cons{}), us}, c, n, h, op.vy(Nt.Op.cons{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.snoc{}, +x, +y}:
      op.at(Nt.Op.snoc{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.snoc{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.snoc{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.snoc{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.snoc{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.snoc{}), us}, c, n, h, op.vy(Nt.Op.snoc{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.to_u32{}, +x, +y}:
      op.at(Nt.Op.to_u32{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.to_u32{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.to_u32{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.to_u32{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.to_u32{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.to_u32{}), us}, c, n, h, op.vy(Nt.Op.to_u32{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.label{}, +x, +y}:
      op.at(Nt.Op.label{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.label{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.label{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.label{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.label{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.label{}), us}, c, n, h, op.vy(Nt.Op.label{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.build{}, +x, +y}:
      op.at(Nt.Op.build{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.build{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.build{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.build{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.build{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.build{}), us}, c, n, h, op.vy(Nt.Op.build{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.odd{}, +x, +y}:
      op.at(Nt.Op.odd{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.odd{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.odd{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.odd{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.odd{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.odd{}), us}, c, n, h, op.vy(Nt.Op.odd{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.data{}, +x, +y}:
      op.at(Nt.Op.data{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.data{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.data{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.data{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.data{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.data{}), us}, c, n, h, op.vy(Nt.Op.data{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_add{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_add{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.nat_add{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_add{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_sub{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.nat_sub{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_sub{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mul{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.nat_mul{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_mul{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_div{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.nat_div{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_div{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.nat_div{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.nat_div{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_div{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.nat_div{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mod{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.nat_mod{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_mod{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_div{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_div{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_div{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_div{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_div{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_div{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_div{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mod{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_mod{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_mod{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_double{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_double{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.nat_double{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_double{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_pred{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.nat_pred{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_pred{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_add{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_add{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_add{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_add{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_sub{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_sub{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_sub{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mul{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_mul{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_mul{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_and{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_and{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_and{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_and{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_or{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_or{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_or{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_or{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_xor{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_xor{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_xor{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_not{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_not{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_not{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_not{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_inc{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_inc{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_inc{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shl{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shl{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shl{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shr{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shr{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shr{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.nat{+j}}}:
      +q = Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, q, us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.nat{j}), v)), Op.by.shl(j, ps, us, c))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.loc{+i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.loc{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}, n, v)), put(Nt.Exp.loc{i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.reg{+i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.reg{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}, n, v)), put(Nt.Exp.reg{i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.load{+e2, +i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.load{e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}, n, v)), put(Nt.Exp.load{e2, i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.field{k2, e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}, n, v)), put(Nt.Exp.field{k2, e2, i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.byte{+e2, +x2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.byte{e2, x2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}, n, v)), put(Nt.Exp.byte{e2, x2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.op{o2, x2, y2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}, n, v)), put(Nt.Exp.op{o2, x2, y2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw646}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw646}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw646}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw646}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw646}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw646}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw646}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.opq{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.nil{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.none{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.num{+n2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.num{n2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.nat{+j}}}:
      +q = Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, q, us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.nat{j}), v)), Op.by.shr(j, ps, us, c))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.loc{+i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.loc{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}, n, v)), put(Nt.Exp.loc{i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.reg{+i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.reg{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}, n, v)), put(Nt.Exp.reg{i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.load{+e2, +i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.load{e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}, n, v)), put(Nt.Exp.load{e2, i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.field{k2, e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}, n, v)), put(Nt.Exp.field{k2, e2, i2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.byte{+e2, +x2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.byte{e2, x2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}, n, v)), put(Nt.Exp.byte{e2, x2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.op{o2, x2, y2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}, n, v)), put(Nt.Exp.op{o2, x2, y2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw647}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw647}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw647}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw647}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw647}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw647}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw647}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.opq{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.nil{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.none{}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.num{+n2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.num{n2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_to_nat{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_to_nat{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_count{+c0}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_count{c0}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_count{c0}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_count{c0}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_count{c0}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c0}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_count{c0}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_count{c0}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_from_nat{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_from_nat{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_fit{+q8}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_fit{q8}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_fit{q8}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_u32{+q8}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.word_u32{q8}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_u32{q8}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.word_u32{q8}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.word_u32{q8}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{q8}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.word_u32{q8}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.word_u32{q8}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_nat{+pn}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.word_nat{pn}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{pn}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.word_nat{pn}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_word{}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_word{}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_word{}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_word{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_tail{+pn}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.word_tail{pn}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{pn}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.word_tail{pn}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.f32{+pn}}, +x, +y}:
      op.at(Nt.Op.prim{Nt.Prim.f32{pn}}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.f32{pn}}, x, y}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.f32{pn}}, y, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.f32{pn}}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.f32{pn}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.f32{pn}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.f32{pn}}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.move{}, +x, +y}:
      op.at(Nt.Op.move{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.move{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.move{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.move{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.move{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.move{}), us}, c, n, h, op.vy(Nt.Op.move{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.adr{}, +x, +y}:
      op.at(Nt.Op.adr{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.adr{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.adr{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.adr{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.adr{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.adr{}), us}, c, n, h, op.vy(Nt.Op.adr{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.fwd{}, +x, +y}:
      op.at(Nt.Op.fwd{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.fwd{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.fwd{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.fwd{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.fwd{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.fwd{}), us}, c, n, h, op.vy(Nt.Op.fwd{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.u32_of_num{}, +x, +y}:
      op.at(Nt.Op.u32_of_num{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.u32_of_num{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.u32_of_num{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.u32_of_num{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.u32_of_num{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.u32_of_num{}), us}, c, n, h, op.vy(Nt.Op.u32_of_num{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.size{}, +x, +y}:
      op.at(Nt.Op.size{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.size{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.size{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.size{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.size{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.size{}), us}, c, n, h, op.vy(Nt.Op.size{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.num{+j}}}:
      +q = Em.Put.add(ps)
      Ad.then(Em.Exp.put(x, at, Em.Eight.put(j, q)), Em.Eight.put(j, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Em.Eight.put(j, q), us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.num{j}), v)),
        Ad.then(Em.Eight.put(j, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, q, Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.loc{+i2}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.loc{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.loc{i2}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.loc{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.loc{i2}, n, v)), put(Nt.Exp.loc{i2}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.loc{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.reg{+i2}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.reg{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.reg{i2}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.reg{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.reg{i2}, n, v)), put(Nt.Exp.reg{i2}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.reg{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.load{+e2, +i2}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.load{e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}, n, v)), put(Nt.Exp.load{e2, i2}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.field{k2, e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}, n, v)), put(Nt.Exp.field{k2, e2, i2}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.byte{+e2, +x2}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.byte{e2, x2}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}, n, v)), put(Nt.Exp.byte{e2, x2}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.op{o2, x2, y2}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}, n, v)), put(Nt.Exp.op{o2, x2, y2}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw648}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw648}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw648}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw648}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw648}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw648}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw648}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.opq{}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.nil{}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.nat{+n2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.nat{n2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.none{}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.num{+j}}}:
      +q = Em.Put.sub(ps)
      Ad.then(Em.Exp.put(x, at, Em.Eight.put(j, q)), Em.Eight.put(j, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Em.Eight.put(j, q), us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.num{j}), v)),
        Ad.then(Em.Eight.put(j, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, q, Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.loc{+i2}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.loc{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.loc{i2}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.loc{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.loc{i2}, n, v)), put(Nt.Exp.loc{i2}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.loc{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.reg{+i2}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.reg{i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.reg{i2}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.reg{i2}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.reg{i2}, n, v)), put(Nt.Exp.reg{i2}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.reg{i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.load{+e2, +i2}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.load{e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}, n, v)), put(Nt.Exp.load{e2, i2}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.field{k2, e2, i2}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}, n, v)), put(Nt.Exp.field{k2, e2, i2}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.byte{+e2, +x2}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.byte{e2, x2}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}, n, v)), put(Nt.Exp.byte{e2, x2}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.op{o2, x2, y2}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}, n, v)), put(Nt.Exp.op{o2, x2, y2}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw649}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw649}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw649}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw649}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw649}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw649}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw649}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.opq{}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.nil{}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.nat{+n2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.nat{n2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), put(Nt.Exp.imm{Nt.Wd.none{}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.at{}, +x, +y}:
      op.at(Nt.Op.at{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.at{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.at{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.at{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.at{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.at{}), us}, c, n, h, op.vy(Nt.Op.at{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.span{}, +x, +y}:
      op.at(Nt.Op.span{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.span{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.span{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.span{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.span{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.span{}), us}, c, n, h, op.vy(Nt.Op.span{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.add{}, +x, +y}:
      op.at(Nt.Op.add{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.add{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.add{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.add{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.add{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.add{}), us}, c, n, h, op.vy(Nt.Op.add{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.sub{}, +x, +y}:
      op.at(Nt.Op.sub{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.sub{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.sub{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.sub{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.sub{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.sub{}), us}, c, n, h, op.vy(Nt.Op.sub{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.half{}, +x, +y}:
      op.at(Nt.Op.half{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.half{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.half{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.half{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.half{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.half{}), us}, c, n, h, op.vy(Nt.Op.half{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.words{}, +x, +y}:
      op.at(Nt.Op.words{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.words{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.words{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.words{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.words{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.words{}), us}, c, n, h, op.vy(Nt.Op.words{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.slot{}, +x, +y}:
      op.at(Nt.Op.slot{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.slot{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.slot{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.slot{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.slot{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.slot{}), us}, c, n, h, op.vy(Nt.Op.slot{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), put(Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), put(Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), put(Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), put(Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw650}}}:
      op.at(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw650}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw650}}}, at, ps), v, put(x, at, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw650}}, at, ps), us, c, n, h, op.vx(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw650}}, n, v)), put(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw650}}, at, Em.Op.fin(Nt.Op.minus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, op.vy(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw650}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw651}}}:
      op.at(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw651}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw651}}}, at, ps), v, put(x, at, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw651}}, at, ps), us, c, n, h, op.vx(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw651}}, n, v)), put(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw651}}, at, Em.Op.fin(Nt.Op.plus{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, op.vy(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw651}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw652}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw652}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw652}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw652}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw652}}, n, v)), put(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw652}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw652}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw653}}}:
      op.at(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw653}}, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw653}}}, at, ps), v, put(x, at, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw653}}, at, ps), us, c, n, h, op.vx(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw653}}, n, v)), put(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw653}}, at, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, op.vy(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw653}}, n, v)), {==})
    case Nt.Exp.op{Nt.Op.mul{}, +x, +y}:
      op.at(Nt.Op.mul{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.mul{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.mul{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.mul{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.mul{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.mul{}), us}, c, n, h, op.vy(Nt.Op.mul{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.num{}, +x, +y}:
      op.at(Nt.Op.num{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.num{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.num{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.num{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.num{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.num{}), us}, c, n, h, op.vy(Nt.Op.num{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.arr{}, +x, +y}:
      op.at(Nt.Op.arr{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.arr{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.arr{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.arr{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.arr{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.arr{}), us}, c, n, h, op.vy(Nt.Op.arr{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.share{}, +x, +y}:
      op.at(Nt.Op.share{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.share{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.share{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.share{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.share{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.share{}), us}, c, n, h, op.vy(Nt.Op.share{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.keep{}, +x, +y}:
      op.at(Nt.Op.keep{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.keep{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.keep{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.keep{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.keep{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.keep{}), us}, c, n, h, op.vy(Nt.Op.keep{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.own{}, +x, +y}:
      op.at(Nt.Op.own{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.own{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.own{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.own{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.own{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.own{}), us}, c, n, h, op.vy(Nt.Op.own{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.fresh{}, +x, +y}:
      op.at(Nt.Op.fresh{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.fresh{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.fresh{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.fresh{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.fresh{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.fresh{}), us}, c, n, h, op.vy(Nt.Op.fresh{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.count{}, +x, +y}:
      op.at(Nt.Op.count{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.count{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.count{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.count{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.count{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.count{}), us}, c, n, h, op.vy(Nt.Op.count{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.from{}, +x, +y}:
      op.at(Nt.Op.from{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.from{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.from{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.from{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.from{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.from{}), us}, c, n, h, op.vy(Nt.Op.from{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.right{}, +x, +y}:
      op.at(Nt.Op.right{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.right{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.right{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.right{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.right{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.right{}), us}, c, n, h, op.vy(Nt.Op.right{}, x, y, n, v)), {==})
    case Nt.Exp.op{Nt.Op.left{}, +x, +y}:
      op.at(Nt.Op.left{}, x, y, at, ps, us, c, n, h, Em.Exp.put(Nt.Exp.op{Nt.Op.left{}, x, y}, at, ps), v, put(x, at, After(Nt.Op.left{}, y, at, ps), us, c, n, h, op.vx(Nt.Op.left{}, x, y, n, v)), put(y, at, Em.Op.fin(Nt.Op.left{}, Em.At.tmp(at), ps), Con{Op.Op.wide(Nt.Op.left{}), us}, c, n, h, op.vy(Nt.Op.left{}, x, y, n, v)), {==})

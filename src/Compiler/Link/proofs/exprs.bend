# Link: the code of an expression pushes its word
# ===============================================
#
# put: when the expression is valid (Nt.Exp.is_valid) in a code that has bound n locals.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ./nums.bend as Nu
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te
import ./ops.bend as Op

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

def Hp.ok(hp: Em.Hp, +c: Ad.Cx) -> Data:
  match hp:
    case Em.Hp.global{}:
      Unit
    case Em.Hp.local{h, _}:
      Ad.Has(h, c)

# what the code of a function finds: 8 registers; its first n locals; the local for a word
# that is used twice, and the one for the register hp; and labels with small numbers
def Ok(at: Em.At, +c: Ad.Cx, +n: Nat) -> Data:
  K.P2(Te.Ok(Em.At.tmp(at), c), K.P2(Hp.ok(Em.At.hp(at), c), K.P2({Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}, K.P2({Nat.is_le(n, Ad.Cx.k(c)) == True{} : Bool}, {N.fits(32n, Ad.Cx.k(c)) == True{} : Bool}))))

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

def ok.fits(-at: Em.At, -c: Ad.Cx, -n: Nat, h: Ok(at, c, n)) -> {N.fits(32n, Ad.Cx.k(c)) == True{} : Bool}:
  (_, r) = h
  (_, s) = r
  (_, t) = s
  (_, a) = t
  a

def ok.le(-at: Em.At, -c: Ad.Cx, -n: Nat, h: Ok(at, c, n)) -> {Nat.is_le(n, Ad.Cx.k(c)) == True{} : Bool}:
  (_, r) = h
  (_, s) = r
  (_, t) = s
  (a, _) = t
  a

# the local i, as its number
def has(+i: Nat, +c: Ad.Cx, +h: {Nat.is_lt(i, Ad.Cx.k(c)) == True{} : Bool}, +f: {N.fits(32n, Ad.Cx.k(c)) == True{} : Bool}) -> Ad.Has(U32.from_nat(i), c):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, I.to.from(i, N.fits.le(32n, i, Ad.Cx.k(c), K.lt.weak(i, Ad.Cx.k(c), h), f))) : {Nat.is_lt(_, Ad.Cx.k(c)) == True{} : Bool}
  h

# Registers
# ---------

def reg.seen(+i: U32, n: V.Cn, h: {Nat.is_lt(U32.to_nat(i), 8n) == True{} : Bool}, e: {Cn.regs(n) == 8n : Nat}) -> {T.Reg.seen(i, n) == True{} : Bool}:
  match n:
    case V.Cn{_, _, _, _, _, +g, _}:
      %Equal.sym(Nat, g, 8n, e) : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}
      h

def reg(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: {Nat.is_lt(U32.to_nat(i), 8n) == True{} : Bool}, f: {U32.is_lt(i, 128) == True{} : Bool}, e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) ->
  Ad.Adds(Con{Em.Instr.reg{i}, ps}, ps, us, Con{True{}, us}, c):
  ({==}, (Ad.and(T.Reg.seen(i, Ad.Cx.cn(c)), Ad.Seen(ps, c), Ad.Seen(ps, c), reg.seen(i, Ad.Cx.cn(c), h, e), {==}), Ad.and(U32.is_lt(i, 128), Ad.Fits(ps, c), Ad.Fits(ps, c), f, {==})))

def reg_set(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: {Nat.is_lt(U32.to_nat(i), 8n) == True{} : Bool}, f: {U32.is_lt(i, 128) == True{} : Bool}, e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) ->
  Ad.Adds(Con{Em.Instr.reg_set{i}, ps}, ps, Con{True{}, us}, us, c):
  ({==}, (Ad.and(T.Reg.seen(i, Ad.Cx.cn(c)), Ad.Seen(ps, c), Ad.Seen(ps, c), reg.seen(i, Ad.Cx.cn(c), h, e), {==}), Ad.and(U32.is_lt(i, 128), Ad.Fits(ps, c), Ad.Fits(ps, c), f, {==})))

def get(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: Ad.Has(i, c)) -> Ad.Adds(Em.Put.get(i, ps), ps, us, Con{True{}, us}, c):
  ({==}, (Ad.and(Nat.is_lt(U32.to_nat(i), Ad.Cx.k(c)), Ad.Seen(ps, c), Ad.Seen(ps, c), h, {==}), {==}))

def set(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: Ad.Has(i, c)) -> Ad.Adds(Em.Put.set(i, ps), ps, Con{True{}, us}, us, c):
  ({==}, (Ad.and(Nat.is_lt(U32.to_nat(i), Ad.Cx.k(c)), Ad.Seen(ps, c), Ad.Seen(ps, c), h, {==}), {==}))

# add a number
def more.if(zero: Bool, -n: U32, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Put.more.if(zero, n, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match zero:
    case True{}:
      Ad.none(ps, Con{True{}, us}, c)
    case False{}:
      ({==}, ({==}, {==}))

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

# x, then the constant n added or taken away
def Byte.put(ps: Is()) -> Is():
  Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))

def put(e: Nt.Exp, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ok(at, c, n), +v: {Nt.Exp.is_valid(e, n) == True{} : Bool}) -> Ad.Adds(Em.Exp.put(e, at, ps), ps, us, Con{True{}, us}, c):
  match e:
    case Nt.Exp.loc{+i}:
      get(U32.from_nat(i), ps, us, c, has(i, c, K.lt.le.lt(i, n, Ad.Cx.k(c), v, ok.le(at, c, n, h)), ok.fits(at, c, n, h)))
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
        Ad.then(Em.Exp.put(y, at, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, put(y, at, q, Con{True{}, us}, c, n, h, K.and.r(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)), ({==}, ({==}, {==}))))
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
        Ad.if(qa, qb, ps, us, c, Ad.whole.of(qa, c, put(a, at, Nil{}, Nil{}, c, n, h, K.and.r(vo && vx && vy, va, v1))), Ad.whole.of(qb, c, put(b, at, Nil{}, Nil{}, c, n, h, K.and.r(vo && vx && vy && va, vb, v)))))
    case Nt.Exp.op{Nt.Op.q1{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.q1{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.q1{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.q1{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.q1{}, t, ps)
      op(Nt.Op.q1{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.q1{}, Em.Second.put(Em.Op.is_two(Nt.Op.q1{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.q1{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.succ{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.succ{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.succ{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.succ{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.succ{}, t, ps)
      op(Nt.Op.succ{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.succ{}, Em.Second.put(Em.Op.is_two(Nt.Op.succ{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.succ{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.cons{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.cons{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.cons{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.cons{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.cons{}, t, ps)
      op(Nt.Op.cons{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.cons{}, Em.Second.put(Em.Op.is_two(Nt.Op.cons{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.cons{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.snoc{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.snoc{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.snoc{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.snoc{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.snoc{}, t, ps)
      op(Nt.Op.snoc{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.snoc{}, Em.Second.put(Em.Op.is_two(Nt.Op.snoc{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.snoc{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.to_u32{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.to_u32{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.to_u32{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.to_u32{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.to_u32{}, t, ps)
      op(Nt.Op.to_u32{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.to_u32{}, Em.Second.put(Em.Op.is_two(Nt.Op.to_u32{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.to_u32{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.label{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.label{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.label{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.label{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.label{}, t, ps)
      op(Nt.Op.label{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.label{}, Em.Second.put(Em.Op.is_two(Nt.Op.label{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.label{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.build{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.build{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.build{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.build{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.build{}, t, ps)
      op(Nt.Op.build{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.build{}, Em.Second.put(Em.Op.is_two(Nt.Op.build{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.build{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.odd{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.odd{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.odd{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.odd{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.odd{}, t, ps)
      op(Nt.Op.odd{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.odd{}, Em.Second.put(Em.Op.is_two(Nt.Op.odd{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.odd{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.data{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.data{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.data{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.data{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.data{}, t, ps)
      op(Nt.Op.data{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.data{}, Em.Second.put(Em.Op.is_two(Nt.Op.data{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.data{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_add{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_add{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.nat_add{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.nat_add{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.nat_add{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_add{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_sub{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.nat_sub{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.nat_sub{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.nat_sub{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_sub{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mul{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.nat_mul{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.nat_mul{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.nat_mul{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_mul{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_double{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_double{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.nat_double{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.nat_double{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.nat_double{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_double{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_pred{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.nat_pred{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.nat_pred{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.nat_pred{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.nat_pred{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_add{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_add{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_add{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_add{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_add{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_add{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_sub{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_sub{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_sub{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_sub{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_sub{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mul{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_mul{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_mul{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_mul{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_mul{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_and{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_and{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_and{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_and{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_and{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_and{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_or{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_or{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_or{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_or{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_or{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_or{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_xor{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_xor{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_xor{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_xor{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_xor{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_not{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_not{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_not{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_not{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_not{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_not{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_inc{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_inc{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_inc{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_inc{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_inc{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shl{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shl{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shl{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shl{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shl{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shr{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shr{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shr{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shr{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shr{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.nat{+j}}}:
      +q = Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, q, us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.nat{j}), v)), Op.by.shl(j, ps, us, c))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.loc{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.loc{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.loc{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.loc{i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.reg{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.reg{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.reg{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.reg{i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.load{+e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.load{e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.load{e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.load{e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.field{k2, e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.field{k2, e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.field{k2, e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.byte{+e2, +x2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.byte{e2, x2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.byte{e2, x2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.byte{e2, x2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.op{o2, x2, y2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.op{o2, x2, y2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.op{o2, x2, y2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.if{o2, x2, y2, a2, b2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ctor{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.odd{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.lab{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.rfl{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.opq{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.opq{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.nil{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.nil{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.u32{w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fun{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.exp{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.none{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.none{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.none{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fwd{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.adr{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.num{+n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.num{n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.num{n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.num{n2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shln{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.raw{bs2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shln{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shln{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shln{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.nat{+j}}}:
      +q = Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, q, us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.nat{j}), v)), Op.by.shr(j, ps, us, c))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.loc{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.loc{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.loc{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.loc{i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.reg{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.reg{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.reg{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.reg{i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.load{+e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.load{e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.load{e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.load{e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.field{k2, e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.field{k2, e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.field{k2, e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.byte{+e2, +x2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.byte{e2, x2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.byte{e2, x2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.byte{e2, x2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.op{o2, x2, y2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.op{o2, x2, y2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.op{o2, x2, y2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.if{o2, x2, y2, a2, b2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ctor{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.odd{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.lab{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.rfl{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.opq{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.opq{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.nil{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.nil{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.u32{w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fun{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.exp{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.none{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.none{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.none{}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fwd{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.adr{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.num{+n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.num{n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.num{n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.num{n2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_shrn{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.raw{bs2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_shrn{}}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_shrn{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_to_nat{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_to_nat{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_to_nat{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_to_nat{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_from_nat{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_from_nat{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_from_nat{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_from_nat{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_byte{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_byte{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_byte{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_byte{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_byte{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_byte{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_byte{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_byte{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_byte{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.byte_u32{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.byte_u32{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.byte_u32{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.byte_u32{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.byte_u32{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.byte_u32{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.byte_u32{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.byte_u32{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.byte_u32{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_nat{+pn}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.word_nat{pn}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{pn}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.word_nat{pn}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.word_nat{pn}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.word_nat{pn}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_word{}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_word{}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.u32_word{}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.u32_word{}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.u32_word{}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.u32_word{}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_tail{+pn}}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.prim{Nt.Prim.word_tail{pn}})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{pn}}, t, ps)
      op(Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.prim{Nt.Prim.word_tail{pn}}, Em.Second.put(Em.Op.is_two(Nt.Op.prim{Nt.Prim.word_tail{pn}}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.prim{Nt.Prim.word_tail{pn}}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.move{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.move{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.move{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.move{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.move{}, t, ps)
      op(Nt.Op.move{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.move{}, Em.Second.put(Em.Op.is_two(Nt.Op.move{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.move{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.adr{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.adr{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.adr{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.adr{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.adr{}, t, ps)
      op(Nt.Op.adr{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.adr{}, Em.Second.put(Em.Op.is_two(Nt.Op.adr{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.adr{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.fwd{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.fwd{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.fwd{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.fwd{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.fwd{}, t, ps)
      op(Nt.Op.fwd{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.fwd{}, Em.Second.put(Em.Op.is_two(Nt.Op.fwd{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.fwd{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.size{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.size{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.size{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.size{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.size{}, t, ps)
      op(Nt.Op.size{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.size{}, Em.Second.put(Em.Op.is_two(Nt.Op.size{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.size{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.num{+j}}}:
      +q = Em.Put.add(ps)
      Ad.then(Em.Exp.put(x, at, Em.Eight.put(j, q)), Em.Eight.put(j, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Em.Eight.put(j, q), us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.num{j}), v)),
        Ad.then(Em.Eight.put(j, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, q, Con{True{}, us}, c), ({==}, ({==}, {==}))))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.loc{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.loc{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.loc{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.loc{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.loc{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.loc{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.loc{i2}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.reg{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.reg{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.reg{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.reg{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.reg{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.reg{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.reg{i2}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.load{+e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.load{e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.load{e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.load{e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.field{k2, e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.field{k2, e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.field{k2, e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.byte{+e2, +x2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.byte{e2, x2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.byte{e2, x2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.byte{e2, x2}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.op{o2, x2, y2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.op{o2, x2, y2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.op{o2, x2, y2}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.if{o2, x2, y2, a2, b2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ctor{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.odd{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.lab{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.rfl{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.opq{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.opq{}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.nil{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.nil{}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.nat{+n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.nat{n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.nat{n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.nat{n2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.u32{w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fun{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.exp{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.none{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.none{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.none{}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fwd{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.adr{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.plus{}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.plus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.raw{bs2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.plus{}, t, ps)
      op(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.plus{}, Em.Second.put(Em.Op.is_two(Nt.Op.plus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, fin, Con{Op.Op.wide(Nt.Op.plus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.num{+j}}}:
      +q = Em.Put.sub(ps)
      Ad.then(Em.Exp.put(x, at, Em.Eight.put(j, q)), Em.Eight.put(j, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Em.Eight.put(j, q), us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Wd.is_const(Nt.Wd.num{j}), v)),
        Ad.then(Em.Eight.put(j, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, q, Con{True{}, us}, c), ({==}, ({==}, {==}))))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.loc{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.loc{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.loc{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.loc{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.loc{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.loc{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.loc{i2}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.reg{+i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.reg{i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.reg{i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.reg{i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.reg{i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.reg{i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.reg{i2}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.load{+e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.load{e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.load{e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.load{e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.field{+k2, +e2, +i2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.field{k2, e2, i2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.field{k2, e2, i2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.field{k2, e2, i2}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.byte{+e2, +x2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.byte{e2, x2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.byte{e2, x2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.byte{e2, x2}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.op{+o2, +x2, +y2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.op{o2, x2, y2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.op{o2, x2, y2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.op{o2, x2, y2}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.if{o2, x2, y2, a2, b2}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.if{o2, x2, y2, a2, b2}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.ctor{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.ctor{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.odd{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.odd{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.odd{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.lab{+k2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.lab{k2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.lab{k2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.rfl{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.rfl{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.rfl{}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.opq{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.opq{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.opq{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.opq{}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.nil{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.nil{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.nil{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.nil{}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.nat{+n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.nat{n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.nat{n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.nat{n2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.u32{+w2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.u32{w2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.u32{w2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.fun{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fun{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fun{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.exp{+f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.exp{f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.exp{f2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.none{}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.none{}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.none{}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.none{}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.fwd{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.fwd{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.adr{+a2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.adr{a2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.adr{a2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.minus{}, +x, Nt.Exp.imm{Nt.Wd.raw{+bs2}}}:
      +e0 = {{==} : {Exp.op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.minus{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(Nt.Exp.imm{Nt.Wd.raw{bs2}}, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.minus{}, t, ps)
      op(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.minus{}, Em.Second.put(Em.Op.is_two(Nt.Op.minus{}), qs => Em.Exp.put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, fin, Con{Op.Op.wide(Nt.Op.minus{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.at{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.at{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.at{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.at{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.at{}, t, ps)
      op(Nt.Op.at{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.at{}, Em.Second.put(Em.Op.is_two(Nt.Op.at{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.at{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.span{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.span{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.span{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.span{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.span{}, t, ps)
      op(Nt.Op.span{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.span{}, Em.Second.put(Em.Op.is_two(Nt.Op.span{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.span{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.add{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.add{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.add{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.add{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.add{}, t, ps)
      op(Nt.Op.add{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.add{}, Em.Second.put(Em.Op.is_two(Nt.Op.add{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.add{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.sub{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.sub{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.sub{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.sub{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.sub{}, t, ps)
      op(Nt.Op.sub{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.sub{}, Em.Second.put(Em.Op.is_two(Nt.Op.sub{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.sub{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.half{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.half{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.half{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.half{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.half{}, t, ps)
      op(Nt.Op.half{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.half{}, Em.Second.put(Em.Op.is_two(Nt.Op.half{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.half{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.words{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.words{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.words{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.words{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.words{}, t, ps)
      op(Nt.Op.words{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.words{}, Em.Second.put(Em.Op.is_two(Nt.Op.words{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.words{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))
    case Nt.Exp.op{Nt.Op.slot{}, +x, +y}:
      +e0 = {{==} : {Exp.op(Nt.Op.slot{}, x, y, at, ps) == Em.Exp.put(Nt.Exp.op{Nt.Op.slot{}, x, y}, at, ps) : Is()}}
      %e0 : Ad.Adds(_, ps, us, Con{True{}, us}, c)
      +vo = Nt.Op.is_valid(Nt.Op.slot{})
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +t = Em.At.tmp(at)
      +fin = Em.Op.fin(Nt.Op.slot{}, t, ps)
      op(Nt.Op.slot{}, x, y, at, ps, us, c, ok.tmp(at, c, n, h), K.and.l(vo, vx, K.and.l(vo && vx, vy, v)), put(x, at, Em.Op.mid(Nt.Op.slot{}, Em.Second.put(Em.Op.is_two(Nt.Op.slot{}), qs => Em.Exp.put(y, at, qs), fin)), us, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
        put(y, at, fin, Con{Op.Op.wide(Nt.Op.slot{}), us}, c, n, h, K.and.r(vo && vx, vy, v)))

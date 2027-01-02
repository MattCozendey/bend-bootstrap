# Link: the code of an expression pushes its word
# ===============================================
#
# put: when the expression is valid (Nt.Exp.is_valid) in a code that has bound n locals.

import Base
import ../../../Native/impl.bend as Nt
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
import ./near.bend as Ne
import ../../../../Shared/proofs/split.bend as Spl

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
      K.Yes(Ad.Lim.has(l, h))

def Hp.ok(hp: Em.Hp, +c: Ad.Cx) -> Data:
  Hp.at(hp, Ad.Cx.l(c))

# the first n locals are there
def Locals(+n: Nat, l: Ad.Lim) -> Data:
  match l:
    case Ad.Lim.at{+k}:
      K.P2(K.Yes(Nat.is_le(n, k)), K.Yes(N.fits(32n, k)))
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
def has.at(+i: Nat, +k: Nat, +h: K.Yes(Nat.is_lt(i, k)), f: K.Yes(N.fits(32n, k))) -> K.Yes(Nat.is_lt(U32.to_nat(U32.from_nat(i)), k)):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, N.fits.le(32n, i, k, K.lt.weak(i, k, h), f))) : K.Yes(Nat.is_lt(_, k))
  h

def has(+i: Nat, +n: Nat, +c: Ad.Cx, h: K.Yes(Nat.is_lt(i, n)), e: Locals(n, Ad.Cx.l(c))) -> Ad.Has(U32.from_nat(i), c):
  {\{Ad.Lim.at: +k => \{Tuple: a => f => has.at(i, k, K.lt.le.lt(i, n, k, h, a), f); \{}}; \{Ad.Lim.none: e2 => {==}; \{}}} : @l2: Ad.Lim -> @e2: Locals(n, l2) -> K.Yes(Ad.Lim.has(l2, U32.from_nat(i)))}(Ad.Cx.l(c), e)

# Registers
# ---------

def reg.seen(+i: U32, n: V.Cn, h: K.Yes(Nat.is_lt(U32.to_nat(i), 8n)), e: {Cn.regs(n) == 8n : Nat}) -> K.Yes(T.Reg.seen(i, n)):
  match n:
    case V.Cn{_, _, _, _, _, +g, _}:
      %Equal.sym(Nat, g, 8n, e) : K.Yes(Nat.is_lt(U32.to_nat(i), _))
      h

def reg(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: K.Yes(Nat.is_lt(U32.to_nat(i), 8n)), f: K.Yes(U32.is_lt(i, 128)), e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) ->
  Ad.Adds(Con{Em.Instr.reg{i}, ps}, ps, us, Con{True{}, us}, c):
  ({==}, (Ad.and(T.Reg.seen(i, Ad.Cx.cn(c)), Ad.Seen(ps, c), Ad.Seen(ps, c), reg.seen(i, Ad.Cx.cn(c), h, e), {==}), (Ad.and(U32.is_lt(i, 128), Ad.Fits(ps, c), Ad.Fits(ps, c), f, {==}), (0n, {==}))))

def reg_set(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: K.Yes(Nat.is_lt(U32.to_nat(i), 8n)), f: K.Yes(U32.is_lt(i, 128)), e: {Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) ->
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
      Ad.none(ps, Con{zero, us}, c)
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

# Expressions
# -----------

def second(two: Bool, -y: Is() -> Is(), -ps: Is(), -v: Bool, -us: Vs(), -c: Ad.Cx, h: Ad.Adds(y(ps), ps, Con{v, us}, Con{True{}, Con{v, us}}, c)) -> Ad.Adds(Em.Second.put(two, y, ps), ps, Con{v, us}, Te.Two(two, v, us), c):
  match two:
    case True{}:
      h
    case False{}:
      Ad.none(ps, Con{v, us}, c)

# the code of a test: the words x and y, then the test
def Test.of(+o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Exp.put(x, at, Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps))))

def test(+o: Nt.Test, -x: Nt.Exp, -y: Nt.Exp, +at: Em.At, -ps: Is(), -us: Vs(), +c: Ad.Cx, +h: Te.Ok(Em.At.tmp(at), c),
  px: Ad.Adds(Em.Exp.put(x, at, Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))), Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps))), us, Con{True{}, us}, c),
  py: Ad.Adds(Em.Exp.put(y, at, Em.Test.fin(o, Em.At.tmp(at), ps)), Em.Test.fin(o, Em.At.tmp(at), ps), Con{Te.Test.wide(o), us}, Con{True{}, Con{Te.Test.wide(o), us}}, c)) ->
  Ad.Adds(Test.of(o, x, y, at, ps), ps, us, Con{False{}, us}, c):
  -t2 = Te.Test.wide(o)
  +t = Em.At.tmp(at)
  -t3 = Em.Test.fin(o, t, ps)
  -t1 = Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), t3)
  Ad.then(Test.of(o, x, y, at, ps), Em.Test.mid(o, t, t1), ps, us, Con{True{}, us}, Con{False{}, us}, c, px,
    Ad.then(Em.Test.mid(o, t, t1), t1, ps, Con{True{}, us}, Con{t2, us}, Con{False{}, us}, c,
      Te.test.mid(o, t1, us, t, c, h),
      Ad.then(t1, t3, ps, Con{t2, us}, Te.Two(Em.Test.is_two(o), t2, us), Con{False{}, us}, c,
        second(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), t3, t2, us, c, py), Te.test.fin(o, ps, us, t, c, h))))

def op.vx(+o: Nt.Op, +x: Nt.Exp, -y: Nt.Exp, +n: Nat, v: K.Yes(Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n))) -> K.Yes(Nt.Exp.is_valid(x, n)):
  K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v))

# the short code of an operation with a constant
def near.at(s: Ne.Near, +ps: Is(), +us: Vs(), +c: Ad.Cx) -> Ad.Adds(Ne.Near.code(s, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match s:
    case Ne.Near.plus{+j}:
      Ad.then(Em.Eight.put(j, Em.Put.add(ps)), Em.Put.add(ps), ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, Em.Put.add(ps), Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==})))))
    case Ne.Near.minus{+j}:
      Ad.then(Em.Eight.put(j, Em.Put.sub(ps)), Em.Put.sub(ps), ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.eight(j, Em.Put.sub(ps), Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==})))))
    case Ne.Near.shln{+j}:
      Spl.bool.of(Nat.is_lt(j, 32n), ok => Ad.Adds(Em.Shift.by(ok, Em.Opcode.shl32{}, U32.from_nat(j), ps), ps, Con{True{}, us}, Con{True{}, us}, c), e => ({==}, ({==}, (Ad.and(U32.is_lt(U32.from_nat(j), 64), Ad.Fits(ps, c), Ad.Fits(ps, c), Op.shift.small(j, e), {==}), (0n, {==})))), e => ({==}, ({==}, ({==}, (0n, {==})))))
    case Ne.Near.shrn{+j}:
      Spl.bool.of(Nat.is_lt(j, 32n), ok => Ad.Adds(Em.Shift.by(ok, Em.Opcode.shr32{}, U32.from_nat(j), ps), ps, Con{True{}, us}, Con{True{}, us}, c), e => ({==}, ({==}, (Ad.and(U32.is_lt(U32.from_nat(j), 64), Ad.Fits(ps, c), Ad.Fits(ps, c), Op.shift.small(j, e), {==}), (0n, {==})))), e => ({==}, ({==}, ({==}, (0n, {==})))))

def put(e: Nt.Exp, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ok(at, c, n), +v: K.Yes(Nt.Exp.is_valid(e, n))) -> Ad.Adds(Em.Exp.put(e, at, ps), ps, us, Con{True{}, us}, c):
  match e:
    case Nt.Exp.loc{+i}:
      get(U32.from_nat(i), ps, us, c, has(i, n, c, v, ok.locals(at, c, n, h)))
    case Nt.Exp.imm{+w}:
      Wo.put(w, ps, us, c, v)
    case Nt.Exp.reg{+i}:
      match i:
        case 0n:
          hp.get(Em.At.hp(at), ps, us, c, ok.hp(at, c, n, h), ok.regs(at, c, n, h))
        case 1n++p:
          +l = K.lt.le(p, 7n, v)
          reg(U32.inc(U32.from_nat(p)), ps, us, c, K.each(~Reg.low, 6n, p, {==}, l), K.each(~Reg.byte, 6n, p, {==}, l), ok.regs(at, c, n, h))
    case Nt.Exp.load{+x, +i}:
      Ad.then(Em.Exp.put(x, at, Em.Put.load(i, ps)), Em.Put.load(i, ps), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Em.Put.load(i, ps), us, c, n, h, v), Te.loads(i, ps, us, c))
    case Nt.Exp.field{+k, +x, +i}:
      +q = Em.Field.put(Nt.Special.of(k), i, Em.At.tmp(at), ps)
      Ad.then(Em.Exp.put(x, at, q), q, ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, q, us, c, n, h, v), Te.field(Nt.Special.of(k), i, ps, us, Em.At.tmp(at), c, ok.tmp(at, c, n, h)))
    case Nt.Exp.byte{+x, +y}:
      +q = Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))
      +t1 = Em.Exp.put(y, at, q)
      Ad.then(Em.Exp.put(x, at, t1), t1, ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, t1, us, c, n, h, K.and.l(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)),
        Ad.then(t1, q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, put(y, at, q, Con{True{}, us}, c, n, h, K.and.r(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)), ({==}, ({==}, ({==}, (0n, {==}))))))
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
      Ne.ops(o2 => y2 => z => @v2: K.Yes(Nt.Exp.is_valid(Nt.Exp.op{o2, x, y2}, n)) -> @iy: (@+q: Is() -> @+vs: Vs() -> Ad.Adds(Em.Exp.put(y2, at, q), q, vs, Con{True{}, vs}, c)) -> Ad.Adds(z, ps, us, Con{True{}, us}, c), o, y, x, at, ps,
        +s => v2 => iy => Ad.then(Em.Exp.put(x, at, Ne.Near.code(s, ps)), Ne.Near.code(s, ps), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Ne.Near.code(s, ps), us, c, n, h, op.vx(Ne.Near.op(s), x, Nt.Exp.imm{Ne.Near.wd(s)}, n, v2)), near.at(s, ps, us, c)),
        +o2 => +y2 => +v2 => iy => (+t4 = Nt.Op.is_two(o2); (+t3 = Op.Op.wide(o2); (+t = Em.At.tmp(at); -t2 = Em.Second.put(t4, qs => Em.Exp.put(y2, at, qs), Em.Op.fin(o2, t, ps)); Ad.then(Em.Exp.put(x, at, Em.Op.mid(o2, Em.Second.put(t4, qs => Em.Exp.put(y2, at, qs), Em.Op.fin(o2, Em.At.tmp(at), ps)))), Em.Op.mid(o2, t2), ps, us, Con{True{}, us}, Con{True{}, us}, c, put(x, at, Ne.After(o2, y2, at, ps), us, c, n, h, op.vx(o2, x, y2, n, v2)), Ad.then(Em.Op.mid(o2, t2), t2, ps, Con{True{}, us}, Con{t3, us}, Con{True{}, us}, c, Op.op.mid(o2, t2, us, c), Ad.then(t2, Em.Op.fin(o2, t, ps), ps, Con{t3, us}, Te.Two(t4, t3, us), Con{True{}, us}, c, second(t4, qs => Em.Exp.put(y2, at, qs), Em.Op.fin(o2, t, ps), t3, us, c, iy(Em.Op.fin(o2, Em.At.tmp(at), ps), Con{t3, us})), Op.op.fin(o2, ps, us, t, c, ok.tmp(at, c, n, h), K.and.l(Nt.Op.is_valid(o2), Nt.Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o2) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y2, n), v2))))))))),
        v, q => vs => put(y, at, q, vs, c, n, h, K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)))

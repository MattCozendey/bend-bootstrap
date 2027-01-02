# Link: the codes of cells and calls fit
# ======================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/valid.bend as V
import ../../shared/proofs/typed.bend as T
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te
import ./exprs.bend as Ex
import ./fits.bend as Fi
import ../../../../Shared/proofs/split.bend as By
import ./terms.bend as Te2

def Is() -> Data:
  Ad.Is()

def Vs() -> Data:
  Ad.Vs()

# Operands
# --------

# n words on us
def Ones(n: Nat, us: Vs()) -> Vs():
  match n:
    case 0n:
      us
    case 1n+p:
      Ones(p, Con{True{}, us})

# n words, each one after an address, on us
def Pairs(n: Nat, us: Vs()) -> Vs():
  match n:
    case 0n:
      us
    case 1n+p:
      Pairs(p, Con{True{}, Con{False{}, us}})

def ones.top(n: Nat, +us: Vs()) -> {Ones(n, Con{True{}, us}) == Con{True{}, Ones(n, us)} : Vs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      ones.top(p, Con{True{}, us})

def ones.pops(n: Nat, +us: Vs()) -> {V.Pops(n, True{}, Ones(n, us)) == Some{us} : Maybe<&2, Vs()>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Vs(), Ones(p, Con{True{}, us}), Con{True{}, Ones(p, us)}, ones.top(p, us)) : {V.Pops(1n+p, True{}, _) == Some{us} : Maybe<&2, Vs()>}
      ones.pops(p, us)

# the words of the expressions es
def puts(es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +v: K.Yes(Nt.Exp.all_valid(es, n))) -> Ad.Adds(Em.Exp.puts(es, at, ps), ps, us, Ones(List.length(&2, Nt.Exp, es), us), c):
  match es:
    case Nil{}:
      Ad.none(ps, us, c)
    case Con{+e, +rest}:
      +q = Em.Exp.puts(rest, at, ps)
      Ad.then(Em.Exp.put(e, at, q), q, ps, us, Con{True{}, us}, Ones(List.length(&2, Nt.Exp, rest), Con{True{}, us}), c, Ex.put(e, at, q, us, c, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v)),
        puts(rest, at, ps, Con{True{}, us}, c, n, h, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v)))

def args(es: List<&2, Nt.Exp>, +j: U32, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +hj: Ad.Has(j, c), +v: K.Yes(Nt.Exp.all_valid(es, n))) ->
  Ad.Adds(Em.Args.put(es, j, at, ps), ps, us, Pairs(List.length(&2, Nt.Exp, es), us), c):
  match es:
    case Nil{}:
      Ad.none(ps, us, c)
    case Con{+e, +rest}:
      -t2 = Pairs(List.length(&2, Nt.Exp, rest), Con{True{}, Con{False{}, us}})
      +q = Em.Args.put(rest, j, at, ps)
      -t1 = Em.Exp.put(e, at, q)
      Ad.then(Em.Put.get(j, Em.Put.wrap(t1)), t1, ps, us, Con{False{}, us}, t2, c, ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), j), Ad.Seen(t1, c), Ad.Seen(t1, c), hj, {==}), ({==}, (0n, {==})))),
        Ad.then(t1, q, ps, Con{False{}, us}, Con{True{}, Con{False{}, us}}, t2, c,
          Ex.put(e, at, q, Con{False{}, us}, c, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v)), args(rest, j, at, ps, Con{True{}, Con{False{}, us}}, c, n, h, hj, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v))))

def stores(es: List<&2, Nt.Exp>, +i: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx) -> Ad.Adds(Em.Stores.put(es, i, ps), ps, Pairs(List.length(&2, Nt.Exp, es), us), us, c):
  match es:
    case Nil{}:
      Ad.none(ps, us, c)
    case Con{_, +rest}:
      +q = {Con{Em.Instr.store{i}, ps} : Is()}
      +vs = {Con{True{}, Con{False{}, us}} : Vs()}
      Ad.then(Em.Stores.put(rest, U32.add(i, 8), q), q, ps, Pairs(List.length(&2, Nt.Exp, rest), vs), vs, us, c, stores(rest, U32.add(i, 8), q, vs, c), ({==}, ({==}, ({==}, (0n, {==})))))

# the word of an address, and'ed to the flag
def flag(+j: U32, -i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, e: Ad.Has(j, c)) -> Ad.Adds(Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{i}, Em.Put.and(ps)})), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), j), Ad.Seen(ps, c), Ad.Seen(ps, c), e, {==}), ({==}, (0n, {==}))))

def flags(es: List<&2, Nt.Exp>, +j: U32, +i: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +hj: Ad.Has(j, c), +hl: Ex.Locals(n, Ad.Cx.l(c)), +v: K.Yes(Nt.Exp.all_valid(es, n))) ->
  Ad.Adds(Em.Flags.put(es, j, i, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match es:
    case Nil{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Con{Nt.Exp.imm{+w}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(Nt.Exp.imm{w}, n), Nt.Exp.all_valid(rest, n), v))
    case Con{Nt.Exp.loc{+x}, +rest}:
      +q = Em.Flags.put(rest, j, U32.add(i, 8), ps)
      +g = Ex.has(x, n, c, K.and.l(Nat.is_lt(x, n), Nt.Exp.all_valid(rest, n), v), hl)
      Ad.then(Em.Put.get(U32.from_nat(x), Em.Put.and(q)), q, ps, Con{True{}, us}, Con{True{}, us}, Con{True{}, us}, c, ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), U32.from_nat(x)), Ad.Seen(q, c), Ad.Seen(q, c), g, {==}), ({==}, (0n, {==})))),
        flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nat.is_lt(x, n), Nt.Exp.all_valid(rest, n), v)))
    case Con{Nt.Exp.reg{+x0}, +rest}:
      +q = Em.Flags.put(rest, j, U32.add(i, 8), ps)
      Ad.then(Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{i}, Em.Put.and(q)})), q, ps, Con{True{}, us}, Con{True{}, us}, Con{True{}, us}, c, flag(j, i, q, us, c, hj),
        flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(Nt.Exp.reg{x0}, n), Nt.Exp.all_valid(rest, n), v)))
    case Con{Nt.Exp.load{+x0, +x1}, +rest}:
      +q = Em.Flags.put(rest, j, U32.add(i, 8), ps)
      Ad.then(Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{i}, Em.Put.and(q)})), q, ps, Con{True{}, us}, Con{True{}, us}, Con{True{}, us}, c, flag(j, i, q, us, c, hj),
        flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(Nt.Exp.load{x0, x1}, n), Nt.Exp.all_valid(rest, n), v)))
    case Con{Nt.Exp.field{+x0, +x1, +x2}, +rest}:
      +q = Em.Flags.put(rest, j, U32.add(i, 8), ps)
      Ad.then(Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{i}, Em.Put.and(q)})), q, ps, Con{True{}, us}, Con{True{}, us}, Con{True{}, us}, c, flag(j, i, q, us, c, hj),
        flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(Nt.Exp.field{x0, x1, x2}, n), Nt.Exp.all_valid(rest, n), v)))
    case Con{Nt.Exp.byte{+x0, +x1}, +rest}:
      +q = Em.Flags.put(rest, j, U32.add(i, 8), ps)
      Ad.then(Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{i}, Em.Put.and(q)})), q, ps, Con{True{}, us}, Con{True{}, us}, Con{True{}, us}, c, flag(j, i, q, us, c, hj),
        flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(Nt.Exp.byte{x0, x1}, n), Nt.Exp.all_valid(rest, n), v)))
    case Con{Nt.Exp.op{+x0, +x1, +x2}, +rest}:
      +q = Em.Flags.put(rest, j, U32.add(i, 8), ps)
      Ad.then(Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{i}, Em.Put.and(q)})), q, ps, Con{True{}, us}, Con{True{}, us}, Con{True{}, us}, c, flag(j, i, q, us, c, hj),
        flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(Nt.Exp.op{x0, x1, x2}, n), Nt.Exp.all_valid(rest, n), v)))
    case Con{Nt.Exp.if{+x0, +x1, +x2, +x3, +x4}, +rest}:
      +q = Em.Flags.put(rest, j, U32.add(i, 8), ps)
      Ad.then(Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{i}, Em.Put.and(q)})), q, ps, Con{True{}, us}, Con{True{}, us}, Con{True{}, us}, c, flag(j, i, q, us, c, hj),
        flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(Nt.Exp.if{x0, x1, x2, x3, x4}, n), Nt.Exp.all_valid(rest, n), v)))

def flags.of(t: Nt.Cell, es: List<&2, Nt.Exp>, +j: U32, +i: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +hj: Ad.Has(j, c), +hl: Ex.Locals(n, Ad.Cx.l(c)), +v: K.Yes(Nt.Exp.all_valid(es, n))) ->
  Ad.Adds(Em.Flags.of(t, es, j, i, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+e, +rest}:
      flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v))
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}:
      flags(es, j, i, ps, us, c, n, hj, hl, v)
    case Nt.Cell.pair{Bk.Quan.Q1{}} +es0:
      flags(es0, j, i, ps, us, c, n, hj, hl, v)
    case Nt.Cell.pair{Bk.Quan.Q2{}} +es0:
      flags(es0, j, i, ps, us, c, n, hj, hl, v)
    case Nt.Cell.ctor{_, _} +es0:
      flags(es0, j, i, ps, us, c, n, hj, hl, v)
    case Nt.Cell.con{} +es0:
      flags(es0, j, i, ps, us, c, n, hj, hl, v)
    case Nt.Cell.fun{} +es0:
      flags(es0, j, i, ps, us, c, n, hj, hl, v)
    case Nt.Cell.exp{} +es0:
      flags(es0, j, i, ps, us, c, n, hj, hl, v)
    case Nt.Cell.frame{} +es0:
      flags(es0, j, i, ps, us, c, n, hj, hl, v)

# the pointer to a new cell, but for the flag that the words know
def pointer(+j: U32, +t: Nt.Cell, +d: Bool, +u: Bool, +i: U32, +ps: Is(), -us: Vs(), +c: Ad.Cx, e: Ad.Has(j, c)) -> Ad.Adds(Em.Put.get(j, Em.Ptr.put(t, d, u, i, Em.Put.add(ps))), ps, us, Con{True{}, us}, c):
  +q = Em.Put.add(ps)
  -t1 = Em.Ptr.put(t, d, u, i, q)
  Ad.then(Em.Put.get(j, t1), t1, ps, us, Con{True{}, us}, Con{True{}, us}, c, Ex.get(j, t1, us, c, e),
    Ad.then(t1, q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.ptr(t, d, u, i, q, Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))

# the code of cells needs the register hp in a local
def Hp.is_local(hp: Em.Hp) -> Bool:
  match hp:
    case Em.Hp.global{}:
      False{}
    case Em.Hp.local{_, _}:
      True{}

def save(hp: Em.Hp, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ex.Hp.ok(hp, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.save(hp, ps), ps, us, us, c):
  match hp:
    case Em.Hp.global{}:
      Ad.none(ps, us, c)
    case Em.Hp.local{+j, +n}:
      By.bool(U32.is_zero(n), zero => Ad.Adds(Em.Hp.save.if(zero, j, n, ps), ps, us, us, c), Ad.none(ps, us, c), (+q = {Con{Em.Instr.reg_set{0}, ps} : Is()}; +r = {Em.I64(0, n, Em.Put.add(q)) : Is()}; Ad.then(Em.Put.get(j, r), r, ps, us, Con{True{}, us}, us, c, Ex.get(j, r, us, c, h), Ad.then(r, q, ps, Con{True{}, us}, Con{True{}, us}, us, c, Ex.more.if(False{}, n, q, us, c), Ex.reg_set(0, ps, us, c, {==}, {==}, e)))))

# the word on the stack, in the local and in the global
def both(+j: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ad.Has(j, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Te2.tee.reg_set(j, ps), ps, Con{True{}, us}, us, c):
  -t1 = Ad.Seen(Con{Em.Instr.reg_set{0}, ps}, c)
  Ad.then(Te2.tee.reg_set(j, ps), Con{Em.Instr.reg_set{0}, ps}, ps, Con{True{}, us}, Con{True{}, us}, us, c, ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), j), t1, t1, h, {==}), ({==}, (0n, {==})))), Ex.reg_set(0, ps, us, c, {==}, {==}, e))

def hp.set(hp: Em.Hp, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ex.Hp.ok(hp, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.set(hp, ps), ps, Con{True{}, us}, us, c):
  match hp:
    case Em.Hp.global{}:
      Ex.reg_set(0, ps, us, c, {==}, {==}, e)
    case Em.Hp.local{+j, _}:
      both(j, ps, us, c, h, e)

def fill(hp: Em.Hp, +ps: Is(), +us: Vs(), +c: Ad.Cx, +h: Ex.Hp.ok(hp, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.fill(hp, ps), ps, us, us, c):
  match hp:
    case Em.Hp.global{}:
      Ad.none(ps, us, c)
    case Em.Hp.local{+j, +n}:
      By.bool(U32.is_zero(n), zero => Ad.Adds(Em.Hp.fill.if(zero, j, n, ps), ps, us, us, c), Ad.none(ps, us, c), (+q = {Te2.tee.reg_set(j, ps) : Is()}; Ad.then(Em.Put.get(j, Em.I64(0, n, Em.Put.add(q))), q, ps, us, Con{True{}, us}, us, c, ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), j), Ad.Seen(q, c), Ad.Seen(q, c), h, {==}), ({==}, (0n, {==})))), both(j, ps, us, c, h, e))))

# it pushes what the function u gives
def call(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +f: Fi.Typed(Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), c), +v: K.Yes(Nt.Exp.all_valid(es, n))) ->
  Ad.Adds(Em.Call.put(u, es, at, ps), ps, us, Con{True{}, us}, c):
  +hp = Em.At.hp(at)
  +q = Em.Hp.load(hp, ps)
  -t1 = Ad.Typed(q, c, Con{True{}, us})
  +r = {Con{Em.Instr.call{U32.from_nat(u)}, q} : Is()}
  +t2 = Em.Exp.puts(es, at, r)
  +j = List.length(&2, Nt.Exp, es)
  Ad.then(Em.Hp.save(hp, t2), t2, ps, us, us, Con{True{}, us}, c, save(hp, t2, us, c, Ex.ok.hp(at, c, n, h), Ex.ok.regs(at, c, n, h)),
    Ad.then(t2, r, ps, us, Ones(j, us), Con{True{}, us}, c, puts(es, at, r, us, c, n, h, v),
      Ad.then(r, q, ps, Ones(j, us), Con{True{}, us}, Con{True{}, us}, c, ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Ad.Cx.cn(c), U32.from_nat(u)), Some{It.Ty{j, True{}}}, f) : {T.Call.typed(_, Ones(j, us), r2 => Ad.Typed(q, c, r2)) == t1 : Maybe<&2, T.Out>}; (%Equal.sym(Maybe<&2, Vs()>, V.Pops(j, True{}, Ones(j, us)), Some{us}, ones.pops(j, us)) : {T.Call.after(_, True{}, r2 => Ad.Typed(q, c, r2)) == t1 : Maybe<&2, T.Out>}; {==} : {T.Call.typed(Some{It.Ty{j, True{}}}, Ones(j, us), r2 => Ad.Typed(q, c, r2)) == t1 : Maybe<&2, T.Out>}) : {Ad.Typed(Con{Em.Instr.call{U32.from_nat(u)}, q}, c, Ones(j, us)) == t1 : Maybe<&2, T.Out>}), ({==}, ({==}, (0n, {==})))), {\{Em.Hp.global: h2 => Ad.none(ps, Con{True{}, us}, c); \{Em.Hp.local: +j2 => _ => h2 => Ad.then(Con{Em.Instr.reg{0}, Em.Put.set(j2, ps)}, Em.Put.set(j2, ps), ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Ex.reg(0, Em.Put.set(j2, ps), Con{True{}, us}, c, {==}, {==}, Ex.ok.regs(at, c, n, h)), Ex.set(j2, ps, Con{True{}, us}, c, h2)); \{}}} : @hp2: Em.Hp -> @h2: Ex.Hp.ok(hp2, c) -> Ad.Adds(Em.Hp.load(hp2, ps), ps, Con{True{}, us}, Con{True{}, us}, c)}(hp, Ex.ok.hp(at, c, n, h)))))

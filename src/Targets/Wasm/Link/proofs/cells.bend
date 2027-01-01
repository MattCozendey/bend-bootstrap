# Link: the codes of cells and calls fit
# ======================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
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
def puts(es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) -> Ad.Adds(Em.Exp.puts(es, at, ps), ps, us, Ones(List.length(&2, Nt.Exp, es), us), c):
  match es:
    case Nil{}:
      Ad.none(ps, us, c)
    case Con{+e, +rest}:
      +q = Em.Exp.puts(rest, at, ps)
      Ad.then(Em.Exp.put(e, at, q), q, ps, us, Con{True{}, us}, Ones(List.length(&2, Nt.Exp, rest), Con{True{}, us}), c, Ex.put(e, at, q, us, c, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v)),
        puts(rest, at, ps, Con{True{}, us}, c, n, h, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v)))

# Cells
# -----

# the local h, as an address
def base(+h: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, e: Ad.Has(h, c)) -> Ad.Adds(Em.Put.get(h, Em.Put.wrap(ps)), ps, us, Con{False{}, us}, c):
  ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), h), Ad.Seen(ps, c), Ad.Seen(ps, c), e, {==}), ({==}, (0n, {==}))))

def args(es: List<&2, Nt.Exp>, +j: U32, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +hj: Ad.Has(j, c), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) ->
  Ad.Adds(Em.Args.put(es, j, at, ps), ps, us, Pairs(List.length(&2, Nt.Exp, es), us), c):
  match es:
    case Nil{}:
      Ad.none(ps, us, c)
    case Con{+e, +rest}:
      +q = Em.Args.put(rest, j, at, ps)
      Ad.then(Em.Put.get(j, Em.Put.wrap(Em.Exp.put(e, at, q))), Em.Exp.put(e, at, q), ps, us, Con{False{}, us}, Pairs(List.length(&2, Nt.Exp, rest), Con{True{}, Con{False{}, us}}), c, base(j, Em.Exp.put(e, at, q), us, c, hj),
        Ad.then(Em.Exp.put(e, at, q), q, ps, Con{False{}, us}, Con{True{}, Con{False{}, us}}, Pairs(List.length(&2, Nt.Exp, rest), Con{True{}, Con{False{}, us}}), c,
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

def flags(es: List<&2, Nt.Exp>, +j: U32, +i: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +hj: Ad.Has(j, c), +hl: Ex.Locals(n, Ad.Cx.l(c)), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) ->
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

def flags.of(t: Nt.Cell, es: List<&2, Nt.Exp>, +j: U32, +i: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +hj: Ad.Has(j, c), +hl: Ex.Locals(n, Ad.Cx.l(c)), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) ->
  Ad.Adds(Em.Flags.of(t, es, j, i, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+e, +rest}:
      flags(rest, j, U32.add(i, 8), ps, us, c, n, hj, hl, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v))
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}:
      flags(Nil{}, j, i, ps, us, c, n, hj, hl, v)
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
  Ad.then(Em.Put.get(j, Em.Ptr.put(t, d, u, i, q)), Em.Ptr.put(t, d, u, i, q), ps, us, Con{True{}, us}, Con{True{}, us}, c, Ex.get(j, Em.Ptr.put(t, d, u, i, q), us, c, e),
    Ad.then(Em.Ptr.put(t, d, u, i, q), q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, Wo.ptr(t, d, u, i, q, Con{True{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))

def new(k: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +j: U32, +i: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +hj: Ad.Has(j, c), +hl: Ex.Locals(n, Ad.Cx.l(c)), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) ->
  Ad.Adds(Em.New.put(k, t, es, j, i, ps), ps, us, Con{True{}, us}, c):
  match k:
    case Em.Known.no{}:
      pointer(j, t, False{}, True{}, i, ps, us, c, hj)
    case Em.Known.yes{}:
      pointer(j, t, True{}, True{}, i, ps, us, c, hj)
    case Em.Known.part{}:
      +q = Em.Flags.of(t, es, j, i, Em.Put.or(ps))
      +p = Em.I64(Em.Flag.data(), 0, q)
      Ad.then(Em.Put.get(j, Em.Ptr.put(t, False{}, True{}, i, Em.Put.add(p))), p, ps, us, Con{True{}, us}, Con{True{}, us}, c, pointer(j, t, False{}, True{}, i, p, us, c, hj),
        Ad.then(p, q, ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, ({==}, ({==}, ({==}, (0n, {==})))),
          Ad.then(q, Em.Put.or(ps), ps, Con{True{}, Con{True{}, us}}, Con{True{}, Con{True{}, us}}, Con{True{}, us}, c, flags.of(t, es, j, i, Em.Put.or(ps), Con{True{}, us}, c, n, hj, hl, v), ({==}, ({==}, ({==}, (0n, {==})))))))

# the code of cells needs the register hp in a local
def Hp.is_local(hp: Em.Hp) -> Bool:
  match hp:
    case Em.Hp.global{}:
      False{}
    case Em.Hp.local{_, _}:
      True{}

def cell.of(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +hp1: Ex.Hp.ok(hp, c), +l: {Hp.is_local(hp) == True{} : Bool}, +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) ->
  Ad.Adds(Em.Cell.put.of(hp, t, es, at, ps), ps, us, Con{True{}, us}, c):
  match hp:
    case Em.Hp.global{}:
      K.ff(Ad.Adds(Em.Cell.put.of(Em.Hp.global{}, t, es, at, ps), ps, us, Con{True{}, us}, c), l)
    case Em.Hp.local{+j, +i}:
      +q = Em.New.put(Em.Cell.seen(t, es), t, es, j, i, ps)
      +r = Em.Stores.put(es, i, q)
      +vs = Pairs(List.length(&2, Nt.Exp, es), us)
      Ad.then(Em.Args.put(es, j, at, r), r, ps, us, vs, Con{True{}, us}, c, args(es, j, at, r, us, c, n, h, hp1, v),
        Ad.then(r, q, ps, vs, us, Con{True{}, us}, c, stores(es, i, q, us, c), new(Em.Cell.seen(t, es), t, es, j, i, ps, us, c, n, hp1, Ex.ok.locals(at, c, n, h), v)))

def cell(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +l: {Hp.is_local(Em.At.hp(at)) == True{} : Bool}, +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) ->
  Ad.Adds(Em.Cell.put(t, es, at, ps), ps, us, Con{True{}, us}, c):
  cell.of(Em.At.hp(at), t, es, at, ps, us, c, n, h, Ex.ok.hp(at, c, n, h), l, v)

# Calls
# -----

def save.if(zero: Bool, +j: U32, +n: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ad.Has(j, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.save.if(zero, j, n, ps), ps, us, us, c):
  match zero:
    case True{}:
      Ad.none(ps, us, c)
    case False{}:
      +q = {Con{Em.Instr.reg_set{0}, ps} : Is()}
      +r = {Em.I64(0, n, Em.Put.add(q)) : Is()}
      Ad.then(Em.Put.get(j, r), r, ps, us, Con{True{}, us}, us, c, Ex.get(j, r, us, c, h),
        Ad.then(r, q, ps, Con{True{}, us}, Con{True{}, us}, us, c, Ex.more.if(False{}, n, q, us, c), Ex.reg_set(0, ps, us, c, {==}, {==}, e)))

def save(hp: Em.Hp, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ex.Hp.ok(hp, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.save(hp, ps), ps, us, us, c):
  match hp:
    case Em.Hp.global{}:
      Ad.none(ps, us, c)
    case Em.Hp.local{+j, +n}:
      save.if(U32.is_zero(n), j, n, ps, us, c, h, e)

def load(hp: Em.Hp, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ex.Hp.ok(hp, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.load(hp, ps), ps, us, us, c):
  match hp:
    case Em.Hp.global{}:
      Ad.none(ps, us, c)
    case Em.Hp.local{+j, +n}:
      Ad.then(Con{Em.Instr.reg{0}, Em.Put.set(j, ps)}, Em.Put.set(j, ps), ps, us, Con{True{}, us}, us, c, Ex.reg(0, Em.Put.set(j, ps), us, c, {==}, {==}, e), Ex.set(j, ps, us, c, h))

def tee(+i: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: Ad.Has(i, c)) -> Ad.Adds(Em.Put.tee(i, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), i), Ad.Seen(ps, c), Ad.Seen(ps, c), h, {==}), ({==}, (0n, {==}))))

# the word on the stack, in the local and in the global
def both(+j: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ad.Has(j, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ps}), ps, Con{True{}, us}, us, c):
  Ad.then(Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ps}), Con{Em.Instr.reg_set{0}, ps}, ps, Con{True{}, us}, Con{True{}, us}, us, c, tee(j, Con{Em.Instr.reg_set{0}, ps}, us, c, h), Ex.reg_set(0, ps, us, c, {==}, {==}, e))

def hp.set(hp: Em.Hp, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ex.Hp.ok(hp, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.set(hp, ps), ps, Con{True{}, us}, us, c):
  match hp:
    case Em.Hp.global{}:
      Ex.reg_set(0, ps, us, c, {==}, {==}, e)
    case Em.Hp.local{+j, _}:
      both(j, ps, us, c, h, e)

def fill.if(zero: Bool, +j: U32, -n: U32, +ps: Is(), +us: Vs(), +c: Ad.Cx, +h: Ad.Has(j, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.fill.if(zero, j, n, ps), ps, us, us, c):
  match zero:
    case True{}:
      Ad.none(ps, us, c)
    case False{}:
      +q = {Em.Put.tee(j, Con{Em.Instr.reg_set{0}, ps}) : Is()}
      Ad.then(Em.Put.get(j, Em.I64(0, n, Em.Put.add(q))), q, ps, us, Con{True{}, us}, us, c,
        ({==}, (Ad.and(Ad.Lim.has(Ad.Cx.l(c), j), Ad.Seen(q, c), Ad.Seen(q, c), h, {==}), ({==}, (0n, {==})))), both(j, ps, us, c, h, e))

def fill(hp: Em.Hp, +ps: Is(), +us: Vs(), +c: Ad.Cx, h: Ex.Hp.ok(hp, c), e: {Ex.Cn.regs(Ad.Cx.cn(c)) == 8n : Nat}) -> Ad.Adds(Em.Hp.fill(hp, ps), ps, us, us, c):
  match hp:
    case Em.Hp.global{}:
      Ad.none(ps, us, c)
    case Em.Hp.local{+j, +n}:
      fill.if(U32.is_zero(n), j, n, ps, us, c, h, e)

# the call of a function of n words
def called(+u: Nat, +n: Nat, -ps: Is(), +us: Vs(), +c: Ad.Cx, h: Fi.Typed(Nt.Fn.rt{u}, n, c)) -> Ad.Adds(Con{Em.Instr.call{U32.from_nat(u)}, ps}, ps, Ones(n, us), Con{True{}, us}, c):
  ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Ad.Cx.cn(c), U32.from_nat(u)), Some{It.Ty{n, True{}}}, h) :
      {T.Call.typed(_, Ones(n, us), r => Ad.Typed(ps, c, r)) == Ad.Typed(ps, c, Con{True{}, us}) : Maybe<&2, T.Out>};
      (%Equal.sym(Maybe<&2, Vs()>, V.Pops(n, True{}, Ones(n, us)), Some{us}, ones.pops(n, us)) : {T.Call.after(_, True{}, r => Ad.Typed(ps, c, r)) == Ad.Typed(ps, c, Con{True{}, us}) : Maybe<&2, T.Out>}; {==}
        : {T.Call.typed(Some{It.Ty{n, True{}}}, Ones(n, us), r => Ad.Typed(ps, c, r)) == Ad.Typed(ps, c, Con{True{}, us}) : Maybe<&2, T.Out>})
      : {Ad.Typed(Con{Em.Instr.call{U32.from_nat(u)}, ps}, c, Ones(n, us)) == Ad.Typed(ps, c, Con{True{}, us}) : Maybe<&2, T.Out>}),
    ({==}, ({==}, (0n, {==}))))

# it pushes what the function u gives
def call(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +us: Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +f: Fi.Typed(Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), c), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) ->
  Ad.Adds(Em.Call.put(u, es, at, ps), ps, us, Con{True{}, us}, c):
  +hp = Em.At.hp(at)
  +q = Em.Hp.load(hp, ps)
  +r = {Con{Em.Instr.call{U32.from_nat(u)}, q} : Is()}
  +j = List.length(&2, Nt.Exp, es)
  Ad.then(Em.Hp.save(hp, Em.Exp.puts(es, at, r)), Em.Exp.puts(es, at, r), ps, us, us, Con{True{}, us}, c, save(hp, Em.Exp.puts(es, at, r), us, c, Ex.ok.hp(at, c, n, h), Ex.ok.regs(at, c, n, h)),
    Ad.then(Em.Exp.puts(es, at, r), r, ps, us, Ones(j, us), Con{True{}, us}, c, puts(es, at, r, us, c, n, h, v),
      Ad.then(r, q, ps, Ones(j, us), Con{True{}, us}, Con{True{}, us}, c, called(u, j, q, us, c, f), load(hp, ps, Con{True{}, us}, c, Ex.ok.hp(at, c, n, h), Ex.ok.regs(at, c, n, h)))))

# with none, the function ends
def need(+t: U32, -ps: Is(), -us: Vs(), +c: Ad.Cx, +h: Te.Ok(t, c)) -> Ad.Adds(Em.Need.put(t, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))

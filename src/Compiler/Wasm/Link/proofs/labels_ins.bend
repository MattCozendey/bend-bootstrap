# Link: the code of a function names the labels of its instructions
# =================================================================
#
# As labels_emit.bend, for the instructions (ins) and for a whole function (fun). The code of
# a cell names its label when the register hp is in a local; Emit puts it there in each
# function that makes cells (Lc.Cells).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./nums.bend as Nu
import ./uses.bend as Us
import ./labs.bend as La
import ./codes.bend as Co
import ./bodies.bend as Bo
import ./locals.bend as Lc
import ./world.bend as Wl
import ./labels_emit.bend as Le
import ../../../../Shared/proofs/split.bend as By

def Is() -> Data:
  List<&2, Em.Instr>

# The register hp
# ---------------

def Hp.local(hp: Em.Hp) -> Bool:
  match hp:
    case Em.Hp.global{}:
      False{}
    case Em.Hp.local{_, _}:
      True{}

# whether the register hp is in a local
def Local(at: Em.At) -> Bool:
  Hp.local(Em.At.hp(at))

def local.whole(at: Em.At) -> {Local(Em.At.whole(at)) == Local(at) : Bool}:
  match at:
    case Em.At{_, Em.Hp.global{}}:
      {==}
    case Em.At{_, Em.Hp.local{_, _}}:
      {==}

def save(hp: Em.Hp, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Hp.save(hp, ps), n)) -> Us.Knows(ps, n):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{+j, +c}:
      By.bool(U32.is_zero(c), zero => @h2: Us.Knows(Em.Hp.save.if(zero, j, c, ps), n) -> Us.Knows(ps, n), h2 => h2, h2 => h2)(h)

# Words
# -----

def puts(es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Exp.puts(es, at, ps), n)) -> K.P2(Wl.Exps.labs(es, n), Us.Knows(ps, n)):
  match es:
    case Nil{}:
      (Unit{}, h)
    case Con{+e, +rest}:
      +qs = Em.Exp.puts(rest, at, ps)
      Le.join(La.Labs(e, n), Us.Knows(qs, n), Wl.Exps.labs(rest, n), Us.Knows(ps, n), Le.exp(e, at, qs, n, h), a => puts(rest, at, ps, n, a))

def args(es: List<&2, Nt.Exp>, +i: U32, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Args.put(es, i, at, ps), n)) -> K.P2(Wl.Exps.labs(es, n), Us.Knows(ps, n)):
  match es:
    case Nil{}:
      (Unit{}, h)
    case Con{+e, +rest}:
      +qs = Em.Args.put(rest, i, at, ps)
      Le.join(La.Labs(e, n), Us.Knows(qs, n), Wl.Exps.labs(rest, n), Us.Knows(ps, n), Le.exp(e, at, qs, n, h), a => args(rest, i, at, ps, n, a))

# Cells
# -----

def stores(es: List<&2, Nt.Exp>, +i: U32, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Stores.put(es, i, ps), n)) -> Us.Knows(ps, n):
  match es:
    case Nil{}:
      h
    case Con{_, +rest}:
      stores(rest, U32.add(i, 8), Con{Em.Instr.store{i}, ps}, n, h)

def flags(es: List<&2, Nt.Exp>, +j: U32, +i: U32, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Flags.put(es, j, i, ps), n)) -> Us.Knows(ps, n):
  match es:
    case Nil{}:
      h
    case Con{Nt.Exp.imm{_}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)
    case Con{Nt.Exp.loc{_}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)
    case Con{Nt.Exp.reg{_}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)
    case Con{Nt.Exp.load{_, _}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)
    case Con{Nt.Exp.field{_, _, _}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)
    case Con{Nt.Exp.byte{_, _}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)
    case Con{Nt.Exp.op{_, _, _}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)
    case Con{Nt.Exp.if{_, _, _, _, _}, +rest}:
      flags(rest, j, U32.add(i, 8), ps, n, h)

def cell(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +n: Nu.Nums, e: {Hp.local(hp) == True{} : Bool}, h: Us.Knows(Em.Cell.put.of(hp, t, es, at, ps), n)) -> K.P2(Wl.Exps.labs(es, n), K.P2(La.Cell.labs(n, t), Us.Knows(ps, n))):
  match hp:
    case Em.Hp.global{}:
      K.ff(K.P2(Wl.Exps.labs(es, n), K.P2(La.Cell.labs(n, t), Us.Knows(ps, n))), e)
    case Em.Hp.local{+j, +i}:
      +k = Em.Cell.seen(t, es)
      +qs = Em.New.put(k, t, es, j, i, ps)
      Le.then(Wl.Exps.labs(es, n), Us.Knows(Em.Stores.put(es, i, qs), n), K.P2(La.Cell.labs(n, t), Us.Knows(ps, n)), args(es, j, at, Em.Stores.put(es, i, qs), n, h), a => {\{Em.Known.no: h3 => Le.ptr(t, False{}, True{}, i, Em.Put.add(ps), n, h3); \{Em.Known.yes: h3 => Le.ptr(t, True{}, True{}, i, Em.Put.add(ps), n, h3); \{Em.Known.part: h3 => (+qs2 = Em.Flags.of(t, es, j, i, Em.Put.or(ps)); Le.then(La.Cell.labs(n, t), Us.Knows(qs2, n), Us.Knows(ps, n), Le.ptr(t, False{}, True{}, i, Em.Put.add(Em.I64(Em.Flag.data(), 0, qs2)), n, h3), a2 => {\{Nt.Cell.ctor: _ => _ => +es0 => h2 => flags(es0, j, i, Em.Put.or(ps), n, h2); \{Nt.Cell.pair: \{Bk.Quan.Q0: \{Nil: h2 => h2; \{Con: _ => +rest => h2 => flags(rest, j, U32.add(i, 8), Em.Put.or(ps), n, h2); \{}}}; \{Bk.Quan.Q1: +es0 => h2 => flags(es0, j, i, Em.Put.or(ps), n, h2); \{Bk.Quan.Q2: +es0 => h2 => flags(es0, j, i, Em.Put.or(ps), n, h2); \{}}}}; \{Nt.Cell.con: +es0 => h2 => flags(es0, j, i, Em.Put.or(ps), n, h2); \{Nt.Cell.fun: +es0 => h2 => flags(es0, j, i, Em.Put.or(ps), n, h2); \{Nt.Cell.exp: +es0 => h2 => flags(es0, j, i, Em.Put.or(ps), n, h2); \{Nt.Cell.frame: +es0 => h2 => flags(es0, j, i, Em.Put.or(ps), n, h2); \{}}}}}}} : @t2: Nt.Cell -> @es2: List<&2, Nt.Exp> -> @h2: Us.Knows(Em.Flags.of(t2, es2, j, i, Em.Put.or(ps)), n) -> Us.Knows(Em.Put.or(ps), n)}(t, es, a2))); \{}}}} : @k2: Em.Known -> @h3: Us.Knows(Em.New.put(k2, t, es, j, i, ps), n) -> K.P2(La.Cell.labs(n, t), Us.Knows(ps, n))}(k, stores(es, i, qs, n, a)))

# Calls and tests
# ---------------

def call(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Call.put(u, es, at, ps), n)) -> K.P2(Wl.Exps.labs(es, n), Us.Knows(ps, n)):
  +hp = Em.At.hp(at)
  +qs = {Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)} : Is()}
  Le.then(Wl.Exps.labs(es, n), Us.Knows(qs, n), Us.Knows(ps, n), puts(es, at, qs, n, save(hp, Em.Exp.puts(es, at, qs), n, h)), a => {\{Em.Hp.global: h2 => h2; \{Em.Hp.local: _ => _ => h2 => h2; \{}}} : @hp2: Em.Hp -> @h2: Us.Knows(Em.Hp.load(hp2, ps), n) -> Us.Knows(ps, n)}(hp, a))

def test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Test.put(o, x, y, at, ps), n)) -> K.P2(Wl.Test.labs(o, x, y, n), Us.Knows(ps, n)):
  Le.asks(o, x, y, at, ps, n, Le.exp(x, at, Le.Test.after(o, y, at, ps), n, h), qs => a => Le.exp(y, at, qs, n, a))

def news(es: List<&2, Nt.Exp>, +i: Nat, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.News.push(es, i, at, ps), n)) -> Wl.Exps.labs(es, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      +qs = Em.News.push(rest, 1n+i, at, ps)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Exps.labs(rest, n), By.bool.of(Em.Loc.is(e, i), b => @h2: Us.Knows(Em.New.push(b, e, at, qs), n) -> K.P2(La.Labs(e, n), Us.Knows(qs, n)), q => h2 => (%Equal.sym(Nt.Exp, e, Nt.Exp.loc{i}, Co.loc.is(e, i, q)) : K.P2(La.Labs(_, n), Us.Knows(qs, n)); (Unit{}, h2)), q => h2 => Le.exp(e, at, qs, n, h2))(h), a => news(rest, 1n+i, at, ps, n, a))

# Instructions
# ------------

# what two pieces of code give
def two(-A: Data, -B: Data, -C: Data, -D: Data, r: K.P2(A, B), f: A -> C, g: B -> D) -> K.P2(C, D):
  (a, b) = r
  (f(a), g(b))

def ins(c: Nt.Ins, +k: U32, +at: Em.At, +me: Em.Self, +n: Nu.Nums, +b: Bool, +g: {Lc.Imp(Lc.Cells(c, b), Local(at)) == True{} : Bool}, h: Us.Knows(Em.Ins.code(c, k, at, me), n)) -> Wl.Ins.labs(c, n):
  match c:
    case Nt.Ins.let{+e, +c2}:
      +qs = Em.Ins.code(c2, U32.inc(k), at, me)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, Em.Put.set(k, qs), n, h), a => ins(c2, U32.inc(k), at, me, n, b, g, a))
    case Nt.Ins.if{+o, +x, +y, +c1, +c2}:
      +p = Em.Ins.code(c1, k, at, Em.Self.in(me))
      +q = Em.Ins.code(c2, k, at, Em.Self.in(me))
      +qs = Em.Put.if(p, q, Nil{})
      Le.then(Wl.Test.labs(o, x, y, n), Us.Knows(qs, n), K.P2(Wl.Ins.labs(c1, n), Wl.Ins.labs(c2, n)), test(o, x, y, at, qs, n, h), a =>
        two(Us.Knows(p, n), K.P2(Us.Knows(q, n), Unit), Wl.Ins.labs(c1, n), Wl.Ins.labs(c2, n), a, d => ins(c1, k, at, Em.Self.in(me), n, b, Lc.imp.first(Lc.Cells(c1, b), c2, Local(at), g), d), d => ins(c2, k, at, Em.Self.in(me), n, Lc.Cells(c1, b), g, K.p2.fst(Us.Knows(q, n), Unit, d))))
    case Nt.Ins.cell{+t, +es, +c2}:
      +m = List.length(&2, Nt.Exp, es)
      +at2 = Em.At.past(at, m)
      +qs = Em.Ins.code(c2, U32.inc(k), at2, me)
      {\{Tuple: a2 => \{Tuple: b3 => c3 => (b3, (a2, ins(c2, U32.inc(k), at2, me, n, True{}, (%Equal.sym(Bool, Local(at2), Local(at), {\{Em.At: _ => \{Em.Hp.global: {==}; \{Em.Hp.local: _ => _ => {==}; \{}}}; \{}} : @at3: Em.At -> {Local(Em.At.past(at3, m)) == Local(at3) : Bool}}(at)) : {Lc.Imp(Lc.Cells(c2, True{}), _) == True{} : Bool}; g), c3))); \{}}; \{}} : @r2: K.P2(Wl.Exps.labs(es, n), K.P2(La.Cell.labs(n, t), Us.Knows(qs, n))) -> K.P2(La.Cell.labs(n, t), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(c2, n)))}(cell(Em.At.hp(at), t, es, at, Em.Put.set(k, qs), n, Lc.imp.t(c2, Local(at), g), h))
    case Nt.Ins.call{+u, +es, +c2}:
      +at2 = Em.At.whole(at)
      +qs = Em.Ins.code(c2, U32.inc(k), at2, me)
      Le.then(Wl.Exps.labs(es, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), call(u, es, at, Em.Put.set(k, qs), n, h), a =>
        ins(c2, U32.inc(k), at2, me, n, b, (%Equal.sym(Bool, Local(at2), Local(at), local.whole(at)) : {Lc.Imp(Lc.Cells(c2, b), _) == True{} : Bool}; g), a))
    case Nt.Ins.fix{+o, +x, +y, +a0, +u, +es, +c2}:
      +at2 = Em.At.whole(at)
      +qs = Em.Ins.code(c2, U32.inc(k), at2, me)
      +fs = Em.Hp.fill(Em.At.hp(at), Nil{})
      +rs = Em.Need.put(Em.At.tmp(at), Nil{})
      +p = Em.Exp.put(a0, at, fs)
      +q = Em.Call.put(u, es, at, rs)
      +zs = Em.Put.if(p, q, Em.Put.set(k, qs))
      Le.then(Wl.Test.labs(o, x, y, n), Us.Knows(zs, n), K.P2(La.Labs(a0, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(c2, n))), test(o, x, y, at, zs, n, h), a =>
        two(Us.Knows(p, n), K.P2(Us.Knows(q, n), Us.Knows(qs, n)), La.Labs(a0, n), K.P2(Wl.Exps.labs(es, n), Wl.Ins.labs(c2, n)), a, d => K.p2.fst(La.Labs(a0, n), Us.Knows(fs, n), Le.exp(a0, at, fs, n, d)), d =>
          two(Us.Knows(q, n), Us.Knows(qs, n), Wl.Exps.labs(es, n), Wl.Ins.labs(c2, n), d, e => K.p2.fst(Wl.Exps.labs(es, n), Us.Knows(rs, n), call(u, es, at, rs, n, e)), e =>
            ins(c2, U32.inc(k), at2, me, n, b, (%Equal.sym(Bool, Local(at2), Local(at), local.whole(at)) : {Lc.Imp(Lc.Cells(c2, b), _) == True{} : Bool}; g), e))))
    case Nt.Ins.store{+a0, +i, +e, +c2}:
      +qs = Em.Ins.code(c2, k, at, me)
      +rs = {Con{Em.Instr.store{Em.Eight(i)}, qs} : Is()}
      Le.then(La.Labs(a0, n), Us.Knows(Em.Exp.put(e, at, rs), n), K.P2(La.Labs(e, n), Wl.Ins.labs(c2, n)), Le.exp(a0, at, Em.Put.wrap(Em.Exp.put(e, at, rs)), n, h), a =>
        Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, rs, n, a), d => ins(c2, k, at, me, n, b, g, d)))
    case Nt.Ins.set{0n, +e, +c2}:
      +at2 = Em.At.whole(at)
      +hp = Em.At.hp(at)
      +qs = Em.Ins.code(c2, k, at2, me)
      Le.then(La.Labs(e, n), Us.Knows(Em.Hp.set(hp, qs), n), Wl.Ins.labs(c2, n), Le.exp(e, at, Em.Hp.set(hp, qs), n, h), a =>
        ins(c2, k, at2, me, n, b, (%Equal.sym(Bool, Local(at2), Local(at), local.whole(at)) : {Lc.Imp(Lc.Cells(c2, b), _) == True{} : Bool}; g), {\{Em.Hp.global: h2 => h2; \{Em.Hp.local: _ => _ => h2 => h2; \{}}} : @hp2: Em.Hp -> @h2: Us.Knows(Em.Hp.set(hp2, qs), n) -> Us.Knows(qs, n)}(hp, a)))
    case Nt.Ins.set{1n++i, +e, +c2}:
      +qs = Em.Ins.code(c2, k, at, me)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, Con{Em.Instr.reg_set{U32.from_nat(1n+i)}, qs}, n, h), a => ins(c2, k, at, me, n, b, g, a))
    case Nt.Ins.put{+a0, +x, +e, +c2}:
      +qs = Em.Ins.code(c2, k, at, me)
      +rs = {Con{Em.Instr.store8{}, qs} : Is()}
      +zs = Em.Put.add(Em.Put.wrap(Em.Exp.put(e, at, rs)))
      Le.then(La.Labs(a0, n), Us.Knows(Em.Exp.put(x, at, zs), n), K.P2(La.Labs(x, n), K.P2(La.Labs(e, n), Wl.Ins.labs(c2, n))), Le.exp(a0, at, Em.Exp.put(x, at, zs), n, h), a =>
        Le.then(La.Labs(x, n), Us.Knows(zs, n), K.P2(La.Labs(e, n), Wl.Ins.labs(c2, n)), Le.exp(x, at, zs, n, a), d =>
          Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, rs, n, d), f => ins(c2, k, at, me, n, b, g, f))))
    case Nt.Ins.grow{+e, +c2}:
      +qs = Em.Ins.code(c2, U32.inc(k), at, me)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(k, qs))}), n, h), a => ins(c2, U32.inc(k), at, me, n, b, g, a))
    case Nt.Ins.flat_get{+e, +c2}:
      +qs = Em.Ins.code(c2, U32.inc(k), at, me)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(k, qs)}), n, h), a => ins(c2, U32.inc(k), at, me, n, b, g, a))
    case Nt.Ins.flat_set{+a0, +e, +c2}:
      +qs = Em.Ins.code(c2, k, at, me)
      +rs = {Con{Em.Instr.flat_store{}, qs} : Is()}
      Le.then(La.Labs(a0, n), Us.Knows(Em.Exp.put(e, at, rs), n), K.P2(La.Labs(e, n), Wl.Ins.labs(c2, n)), Le.exp(a0, at, Em.Put.wrap(Em.Exp.put(e, at, rs)), n, h), a =>
        Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, rs, n, a), d => ins(c2, k, at, me, n, b, g, d)))
    case Nt.Ins.flat_grow{+e, +c2}:
      +qs = Em.Ins.code(c2, U32.inc(k), at, me)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(k, qs))}), n, h), a => ins(c2, U32.inc(k), at, me, n, b, g, a))
    case Nt.Ins.jump{+f, +es}:
      {\{Em.Self.none: h3 => K.p2.fst(Wl.Exps.labs(es, n), Unit, puts(es, at, [Em.Instr.jump{f}], n, h3)); \{Em.Self.loop: +g2 => +k2 => +d2 => h3 => By.bool(Em.Self.is(g2, k2, f, List.length(&2, Nt.Exp, es)), b2 => @h22: Us.Knows(Em.Jump.if(b2, f, es, d2, at), n) -> Wl.Exps.labs(es, n), h22 => news(es, 0n, at, Em.News.set(es, 0n, [Em.Instr.br{U32.from_nat(d2)}]), n, h22), h22 => K.p2.fst(Wl.Exps.labs(es, n), Unit, puts(es, at, [Em.Instr.jump{f}], n, h22)))(h3); \{}}} : @me2: Em.Self -> @h3: Us.Knows(Em.Jump.put(me2, f, es, at), n) -> Wl.Exps.labs(es, n)}(me, save(Em.At.hp(at), Em.Jump.put(me, f, es, at), n, h))
    case Nt.Ins.goto{+e, +es}:
      +rs = Em.Put.wrap([Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}])
      +qs = Em.Exp.put(e, at, rs)
      Le.then(Wl.Exps.labs(es, n), Us.Knows(qs, n), La.Labs(e, n), puts(es, at, qs, n, save(Em.At.hp(at), Em.Exp.puts(es, at, qs), n, h)), a => K.p2.fst(La.Labs(e, n), Us.Knows(rs, n), Le.exp(e, at, rs, n, a)))
    case Nt.Ins.ret{+e}:
      K.p2.fst(La.Labs(e, n), Unit, Le.exp(e, at, Nil{}, n, save(Em.At.hp(at), Em.Exp.put(e, at, Nil{}), n, h)))
    case Nt.Ins.trap{}:
      Unit{}
    case Nt.Ins.flat_grow{+e, +c2}:
      +qs = Em.Ins.code(c2, U32.inc(k), at, me)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(k, qs))}), n, h), a => ins(c2, U32.inc(k), at, me, n, b, g, a))
    case Nt.Ins.flat_set{+a0, +e, +c2}:
      +qs = Em.Ins.code(c2, k, at, me)
      +rs = {Con{Em.Instr.store{Em.Eight(i)}, qs} : Is()}
      Le.then(La.Labs(a0, n), Us.Knows(Em.Exp.put(e, at, rs), n), K.P2(La.Labs(e, n), Wl.Ins.labs(c2, n)), Le.exp(a0, at, Em.Put.wrap(Em.Exp.put(e, at, rs)), n, h), a =>
        Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, rs, n, a), d => ins(c2, k, at, me, n, b, g, d)))
    case Nt.Ins.flat_get{+e, +c2}:
      +qs = Em.Ins.code(c2, U32.inc(k), at, me)
      Le.then(La.Labs(e, n), Us.Knows(qs, n), Wl.Ins.labs(c2, n), Le.exp(e, at, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(k, qs))}), n, h), a => ins(c2, U32.inc(k), at, me, n, b, g, a))

def body(r: Em.Seen, +k: U32, +c: Nt.Ins, +me: Em.Self, +n: Nu.Nums, e: {Lc.Seen.cells(r) == Lc.Cells(c, False{}) : Bool}, h: Us.Knows(Bo.Inner(r, k, c, me), n)) -> Wl.Ins.labs(c, n):
  match r:
    case Em.Seen{+m, False{}}:
      ins(c, k, Em.At{m, Em.Hp.global{}}, me, n, False{}, (%e : {Lc.Imp(_, False{}) == True{} : Bool}; {==}), h)
    case Em.Seen{+m, True{}}:
      ins(c, k, Em.At{m, Em.Hp.local{U32.inc(m), 0}}, me, n, False{}, By.bool(Lc.Cells(c, False{}), a => {Lc.Imp(a, True{}) == True{} : Bool}, {==}, {==}), h)

# FACT: the program uses the labels of the instructions of a function
def fun(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +n: Nu.Nums, h: Us.Knows(Bo.Body.xs(Em.Fun.put(Nt.Fun{f, k, c})), n)) -> Wl.Ins.labs(c, n):
  +i = U32.from_nat(k)
  +r = Em.Ins.seen(c, i, Em.Seen{0, False{}})
  +b = Bo.IsLoop(f, k, c)
  +me = Bo.Me(b, f, k)
  body(r, i, c, me, n, Lc.seen.cells(c, i, Em.Seen{0, False{}}), By.bool(b, b2 => @h2: Us.Knows(Bo.Wrap(b2, Bo.Inner(r, i, c, me)), n) -> Us.Knows(Bo.Inner(r, i, c, me), n), h2 => K.p2.fst(Us.Knows(Bo.Inner(r, i, c, me), n), Unit, h2), h2 => h2)((%Bo.shape(f, k, c) : Us.Knows(Bo.Body.xs(_), n); h)))

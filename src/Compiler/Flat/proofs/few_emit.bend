# flat: Emit names the labels of the instructions
# ===============================================
#
# When a function has only labels of xs (Ins.only), so has the code that Emit makes of it.
# This is for the instructions of plain code: they calculate nothing, and test no numbers.
# A field of the constructor WCon can be a bit, and its code names True and False.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ./few_names.bend as N
import ./few_object.bend as O

def Is() -> Data:
  List<&2, Em.Instr>

def No() -> Data:
  {False{} == True{} : Bool}

# The labels of instructions
# --------------------------

def Cell.only(t: Nt.Cell, +xs: N.Keys()) -> Data:
  match t:
    case Nt.Cell.ctor{+k, _}:
      N.In(xs, k)
    case _:
      Unit

def Wd.only(w: Nt.Wd, +xs: N.Keys()) -> Data:
  match w:
    case Nt.Wd.ptr{t, _, _, uw17}:
      Cell.only(t, xs)
    case Nt.Wd.ctor{+k}:
      N.In(xs, k)
    case Nt.Wd.odd{+k}:
      N.In(xs, k)
    case Nt.Wd.lab{+k}:
      N.In(xs, k)
    case _:
      Unit

def Field.only(s: Nt.Special, +xs: N.Keys()) -> Data:
  match s:
    case Nt.Special.wcon{}:
      K.P2(N.In(xs, Nt.Name.bool(True{})), N.In(xs, Nt.Name.bool(False{})))
    case _:
      Unit

def Test.only(o: Nt.Test, +xs: N.Keys()) -> Data:
  match o:
    case Nt.Test.ctor{+k}:
      N.In(xs, k)
    case Nt.Test.count{+k, _}:
      N.In(xs, k)
    case Nt.Test.exact{+k, _}:
      N.In(xs, k)
    case Nt.Test.lab{+k}:
      N.In(xs, k)
    case Nt.Test.bits{}:
      No()
    case Nt.Test.rel{Nt.Rel.eq{}}:
      Unit
    case Nt.Test.rel{_}:
      No()
    case _:
      Unit

def Exp.only(e: Nt.Exp, +xs: N.Keys()) -> Data:
  match e:
    case Nt.Exp.loc{_}:
      Unit
    case Nt.Exp.imm{w}:
      Wd.only(w, xs)
    case Nt.Exp.reg{_}:
      Unit
    case Nt.Exp.load{x, _}:
      Exp.only(x, xs)
    case Nt.Exp.field{+k, x, _}:
      K.P2(Field.only(Nt.Special.of(k), xs), Exp.only(x, xs))
    case Nt.Exp.byte{_, _}:
      No()
    case Nt.Exp.op{Nt.Op.left{}, x, _}:
      Exp.only(x, xs)
    case Nt.Exp.op{Nt.Op.right{}, x, _}:
      Exp.only(x, xs)
    case Nt.Exp.op{Nt.Op.count{}, x, _}:
      Exp.only(x, xs)
    case Nt.Exp.op{_, _, _}:
      No()
    case Nt.Exp.if{o, x, y, a, b}:
      K.P2(Test.only(o, xs), K.P2(Exp.only(x, xs), K.P2(Exp.only(y, xs), K.P2(Exp.only(a, xs), Exp.only(b, xs)))))

def Exps.only(es: List<&2, Nt.Exp>, +xs: N.Keys()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(Exp.only(e, xs), Exps.only(rest, xs))

# plain code goes to no block of the call side but a first one: so it has no loop (bare.bend)
def Far(f: Nt.Fn) -> Data:
  match f:
    case Nt.Fn.def{Nt.Side.call{}, _, 1n+_}:
      No()
    case _:
      Unit

def Ins.only(c: Nt.Ins, +xs: N.Keys()) -> Data:
  match c:
    case Nt.Ins.let{e, d}:
      K.P2(Exp.only(e, xs), Ins.only(d, xs))
    case Nt.Ins.if{o, x, y, h, m}:
      K.P2(Test.only(o, xs), K.P2(Exp.only(x, xs), K.P2(Exp.only(y, xs), K.P2(Ins.only(h, xs), Ins.only(m, xs)))))
    case Nt.Ins.cell{t, es, d}:
      K.P2(Cell.only(t, xs), K.P2(Exps.only(es, xs), Ins.only(d, xs)))
    case Nt.Ins.call{_, es, d}:
      K.P2(Exps.only(es, xs), Ins.only(d, xs))
    case Nt.Ins.fix{o, x, y, a, _, es, d}:
      K.P2(Test.only(o, xs), K.P2(Exp.only(x, xs), K.P2(Exp.only(y, xs), K.P2(Exp.only(a, xs), K.P2(Exps.only(es, xs), Ins.only(d, xs))))))
    case Nt.Ins.jump{f, es}:
      K.P2(Far(f), Exps.only(es, xs))
    case Nt.Ins.goto{e, es}:
      K.P2(Exp.only(e, xs), Exps.only(es, xs))
    case Nt.Ins.ret{e}:
      Exp.only(e, xs)
    case Nt.Ins.trap{}:
      Unit
    case Nt.Ins.store{_, _, _, _}:
      No()
    case Nt.Ins.set{_, _, _}:
      No()
    case Nt.Ins.put{_, _, _, _}:
      No()
    case Nt.Ins.grow{_, _}:
      No()
    case Nt.Ins.flat_grow{_, _}:
      No()
    case Nt.Ins.flat_set{_, _, _}:
      No()
    case Nt.Ins.flat_get{_, _}:
      No()

# Words
# -----

def ref(f: Nt.Fn, -hi: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Ref.put(hi, f, ps), xs):
  match f:
    case Nt.Fn.def{_, _, _}:
      g
    case Nt.Fn.rt{_}:
      g

def ptr(t: Nt.Cell, -d: Bool, u: Bool, -a: U32, -ps: Is(), -xs: N.Keys(), h: Cell.only(t, xs), g: O.Only(ps, xs)) -> O.Only(Em.Ptr.put(t, d, u, a, ps), xs):
  match t:
    case Nt.Cell.ctor{_, _}:
      match u:
        case False{}:
          (h, g)
        case True{}:
          (h, g)
    case Nt.Cell.pair{_}:
      match u:
        case False{}:
          g
        case True{}:
          g
    case Nt.Cell.con{}:
      match u:
        case False{}:
          g
        case True{}:
          g
    case Nt.Cell.fun{}:
      match u:
        case False{}:
          g
        case True{}:
          g
    case Nt.Cell.exp{}:
      match u:
        case False{}:
          g
        case True{}:
          g
    case Nt.Cell.frame{}:
      match u:
        case False{}:
          g
        case True{}:
          g

def wd(w: Nt.Wd, -ps: Is(), -xs: N.Keys(), h: Wd.only(w, xs), g: O.Only(ps, xs)) -> O.Only(Em.Wd.put(w, ps), xs):
  match w:
    case Nt.Wd.ptr{t, d, a, uw18}:
      ptr(t, d, uw18, Em.Eight(a), ps, xs, h, g)
    case Nt.Wd.ctor{_}:
      (h, g)
    case Nt.Wd.odd{_}:
      (h, g)
    case Nt.Wd.lab{_}:
      (h, g)
    case Nt.Wd.rfl{}:
      g
    case Nt.Wd.opq{}:
      g
    case Nt.Wd.nil{}:
      g
    case Nt.Wd.nat{_}:
      g
    case Nt.Wd.word{_, _}:
      g
    case Nt.Wd.u32{_}:
      g
    case Nt.Wd.fun{f}:
      ref(f, Em.Hi(Em.Kind.fun(), 0), ps, xs, g)
    case Nt.Wd.exp{f}:
      ref(f, Em.Hi(Em.Kind.exp(), 0), ps, xs, g)
    case Nt.Wd.none{}:
      g
    case Nt.Wd.hdr{n, f}:
      ref(f, Em.Hi(Em.Kind.hdr(n), 0), ps, xs, g)
    case Nt.Wd.fwd{_}:
      g
    case Nt.Wd.adr{_}:
      g
    case Nt.Wd.num{_}:
      g
    case Nt.Wd.slot{_, _}:
      g
    case Nt.Wd.raw{_}:
      g
    case Nt.Wd.flat{_, _}:
      g
    case Nt.Wd.arr{_, _, _, ua}:
      match ua:
        case False{}:
          g
        case True{}:
          g

# Constructors
# ------------

def count.if(few: Bool, -n: Nat, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Is.count.if(few, n, ps), xs):
  match few:
    case True{}:
      g
    case False{}:
      g

def count(n: Nat, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Is.count(n, ps), xs):
  match n:
    case 0n:
      g
    case 1n+(+p):
      count.if(Nat.is_lt(p, 15n), 1n+p, ps, xs, g)

def ctor(s: Nt.Special, -k: N.Key(), -t: U32, -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.ctor(s, k, t, ps), xs):
  match s:
    case Nt.Special.zero{}:
      (h, g)
    case Nt.Special.succ{}:
      (h, g)
    case Nt.Special.wnil{}:
      (h, g)
    case Nt.Special.wcon{}:
      (h, g)
    case Nt.Special.u32{}:
      (h, g)
    case Nt.Special.none{}:
      (h, g)

def fields.if(same: Bool, +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Is.fields.if(same, n, t, ps), xs):
  match same:
    case True{}:
      count(n, Em.Put.either(ps), xs, g)
    case False{}:
      count(n, Em.Put.both(ps), xs, g)

def fields(s: Nt.Special, +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Is.fields(s, n, t, ps), xs):
  match s:
    case Nt.Special.zero{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), n, t, ps, xs, g)
    case Nt.Special.succ{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), n, t, ps, xs, g)
    case Nt.Special.wnil{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), n, t, ps, xs, g)
    case Nt.Special.wcon{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), n, t, ps, xs, g)
    case Nt.Special.u32{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), n, t, ps, xs, g)
    case Nt.Special.none{}:
      count(n, ps, xs, g)

def cell.if(few: Bool, -n: Nat, -k: N.Key(), -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.cell.if(few, n, k, ps), xs):
  match few:
    case True{}:
      (h, g)
    case False{}:
      g

def cell(n: Nat, -k: N.Key(), -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.cell(n, k, ps), xs):
  match n:
    case 0n:
      (h, g)
    case 1n+(+p):
      cell.if(Nat.is_lt(p, 15n), 1n+p, k, ps, xs, h, g)

def exact.if(same: Bool, s: Nt.Special, -k: N.Key(), +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), +h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.exact.if(same, s, k, n, t, ps), xs):
  match same:
    case True{}:
      ctor(s, k, t, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps)))))), xs, h, cell(n, k, Em.Put.either(Em.Put.both(ps)), xs, h, g))
    case False{}:
      cell(n, k, ps, xs, h, g)

def exact(s: Nt.Special, -k: N.Key(), +n: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), h: N.In(xs, k), g: O.Only(ps, xs)) -> O.Only(Em.Is.exact(s, k, n, t, ps), xs):
  match s:
    case Nt.Special.zero{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), Nt.Special.zero{}, k, n, t, ps, xs, h, g)
    case Nt.Special.succ{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), Nt.Special.succ{}, k, n, t, ps, xs, h, g)
    case Nt.Special.wnil{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), Nt.Special.wnil{}, k, n, t, ps, xs, h, g)
    case Nt.Special.wcon{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), Nt.Special.wcon{}, k, n, t, ps, xs, h, g)
    case Nt.Special.u32{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), Nt.Special.u32{}, k, n, t, ps, xs, h, g)
    case Nt.Special.none{}:
      cell(n, k, ps, xs, h, g)

def special(s: Nt.Special, i: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), h: Field.only(s, xs), g: O.Only(ps, xs)) -> O.Only(Em.Special.field(s, i, t, ps), xs):
  match s i:
    case Nt.Special.wcon{} 0n:
      (a, b) = h
      (a, (b, g))
    case Nt.Special.wcon{} 1n+_:
      g
    case Nt.Special.zero{} _:
      g
    case Nt.Special.succ{} _:
      g
    case Nt.Special.wnil{} _:
      g
    case Nt.Special.u32{} _:
      g
    case Nt.Special.none{} _:
      g

def field(s: Nt.Special, +i: Nat, -t: U32, -ps: Is(), -xs: N.Keys(), h: Field.only(s, xs), g: O.Only(ps, xs)) -> O.Only(Em.Field.put(s, i, t, ps), xs):
  match s:
    case Nt.Special.zero{}:
      (special(Nt.Special.zero{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.succ{}:
      (special(Nt.Special.succ{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.wnil{}:
      (special(Nt.Special.wnil{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.wcon{}:
      (special(Nt.Special.wcon{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.u32{}:
      (special(Nt.Special.u32{}, i, t, Nil{}, xs, h, Unit{}), (Unit{}, g))
    case Nt.Special.none{}:
      g

# Tests
# -----

def mid(o: Nt.Test, -t: U32, -ps: Is(), -xs: N.Keys(), h: Test.only(o, xs), g: O.Only(ps, xs)) -> O.Only(Em.Test.mid(o, t, ps), xs):
  match o:
    case Nt.Test.eq{}:
      g
    case Nt.Test.lt{}:
      g
    case Nt.Test.is_ctor{}:
      g
    case Nt.Test.ctor{_}:
      g
    case Nt.Test.count{_, _}:
      g
    case Nt.Test.exact{_, _}:
      g
    case Nt.Test.is_pair{}:
      g
    case Nt.Test.pair{_}:
      g
    case Nt.Test.live{}:
      g
    case Nt.Test.fun{}:
      g
    case Nt.Test.exp{}:
      g
    case Nt.Test.is_lab{}:
      g
    case Nt.Test.lab{_}:
      g
    case Nt.Test.same{}:
      g
    case Nt.Test.rfl{}:
      g
    case Nt.Test.nil{}:
      g
    case Nt.Test.con{}:
      g
    case Nt.Test.none{}:
      g
    case Nt.Test.small{}:
      g
    case Nt.Test.bits{}:
      K.ff(O.Only(Em.Test.mid(Nt.Test.bits{}, t, ps), xs), h)
    case Nt.Test.num{_}:
      g
    case Nt.Test.rel{_}:
      g
    case Nt.Test.ptr{}:
      g
    case Nt.Test.data{}:
      g
    case Nt.Test.fwd{}:
      g
    case Nt.Test.arr{}:
      g
    case Nt.Test.unique{}:
      g

def fin(o: Nt.Test, -t: U32, -ps: Is(), -xs: N.Keys(), h: Test.only(o, xs), g: O.Only(ps, xs)) -> O.Only(Em.Test.fin(o, t, ps), xs):
  match o:
    case Nt.Test.eq{}:
      g
    case Nt.Test.lt{}:
      g
    case Nt.Test.is_ctor{}:
      g
    case Nt.Test.ctor{+k}:
      ctor(Nt.Special.of(k), k, t, ps, xs, h, g)
    case Nt.Test.count{+k, +n}:
      fields(Nt.Special.of(k), n, t, ps, xs, g)
    case Nt.Test.exact{+k, +n}:
      exact(Nt.Special.of(k), k, n, t, ps, xs, h, g)
    case Nt.Test.is_pair{}:
      g
    case Nt.Test.pair{_}:
      g
    case Nt.Test.live{}:
      g
    case Nt.Test.fun{}:
      g
    case Nt.Test.exp{}:
      g
    case Nt.Test.is_lab{}:
      g
    case Nt.Test.lab{_}:
      (h, g)
    case Nt.Test.same{}:
      g
    case Nt.Test.rfl{}:
      g
    case Nt.Test.nil{}:
      g
    case Nt.Test.con{}:
      g
    case Nt.Test.none{}:
      g
    case Nt.Test.small{}:
      g
    case Nt.Test.bits{}:
      K.ff(O.Only(Em.Test.fin(Nt.Test.bits{}, t, ps), xs), h)
    case Nt.Test.num{_}:
      g
    case Nt.Test.rel{Nt.Rel.eq{}}:
      g
    case Nt.Test.rel{Nt.Rel.lt{}}:
      K.ff(O.Only(Em.Test.fin(Nt.Test.rel{Nt.Rel.lt{}}, t, ps), xs), h)
    case Nt.Test.rel{Nt.Rel.bit{}}:
      K.ff(O.Only(Em.Test.fin(Nt.Test.rel{Nt.Rel.bit{}}, t, ps), xs), h)
    case Nt.Test.ptr{}:
      g
    case Nt.Test.data{}:
      g
    case Nt.Test.fwd{}:
      g
    case Nt.Test.arr{}:
      g
    case Nt.Test.unique{}:
      g

def second(two: Bool, -y: Is() -> Is(), -ps: Is(), -xs: N.Keys(), h: O.Only(ps, xs) -> O.Only(y(ps), xs), g: O.Only(ps, xs)) -> O.Only(Em.Second.put(two, y, ps), xs):
  match two:
    case True{}:
      h(g)
    case False{}:
      g

# Registers
# ---------

def more(zero: Bool, -n: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Put.more.if(zero, n, ps), xs):
  match zero:
    case True{}:
      g
    case False{}:
      g

def hp.get(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.get(hp, ps), xs):
  match hp:
    case Em.Hp.global{}:
      g
    case Em.Hp.local{_, +n}:
      more(U32.is_zero(n), n, ps, xs, g)

def reg(i: Nat, hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Reg.put(i, hp, ps), xs):
  match i:
    case 0n:
      hp.get(hp, ps, xs, g)
    case 1n+_:
      g

def save.if(zero: Bool, -h: U32, -n: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.save.if(zero, h, n, ps), xs):
  match zero:
    case True{}:
      g
    case False{}:
      g

def save(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.save(hp, ps), xs):
  match hp:
    case Em.Hp.global{}:
      g
    case Em.Hp.local{+h, +n}:
      save.if(U32.is_zero(n), h, n, ps, xs, g)

def load(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.load(hp, ps), xs):
  match hp:
    case Em.Hp.global{}:
      g
    case Em.Hp.local{_, _}:
      g

def fill.if(zero: Bool, -h: U32, -n: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.fill.if(zero, h, n, ps), xs):
  match zero:
    case True{}:
      g
    case False{}:
      g

def fill(hp: Em.Hp, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Hp.fill(hp, ps), xs):
  match hp:
    case Em.Hp.global{}:
      g
    case Em.Hp.local{+h, +n}:
      fill.if(U32.is_zero(n), h, n, ps, xs, g)

# Expressions
# -----------

# the test o of the words x and y
def ask(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), +h: Test.only(o, xs), g: O.Only(ps, xs), hx: @+qs: Is() -> O.Only(qs, xs) -> O.Only(Em.Exp.put(x, at, qs), xs), hy: @+qs: Is() -> O.Only(qs, xs) -> O.Only(Em.Exp.put(y, at, qs), xs)) ->
  O.Only(Em.Test.put(o, x, y, at, ps), xs):
  +t = Em.At.tmp(at)
  +f = Em.Test.fin(o, t, ps)
  +s = Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), f)
  hx(Em.Test.mid(o, t, s), mid(o, t, s, xs, h, second(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), f, xs, i => hy(f, i), fin(o, t, ps, xs, h, g))))

def exp(e: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), +h: Exp.only(e, xs), g: O.Only(ps, xs)) -> O.Only(Em.Exp.put(e, at, ps), xs):
  match e:
    case Nt.Exp.loc{_}:
      g
    case Nt.Exp.imm{w}:
      wd(w, ps, xs, h, g)
    case Nt.Exp.reg{i}:
      reg(i, Em.At.hp(at), ps, xs, g)
    case Nt.Exp.load{+x, +i}:
      exp(x, at, Em.Put.load(i, ps), xs, h, g)
    case Nt.Exp.field{+k, +x, +i}:
      (a, b) = h
      +t = Em.At.tmp(at)
      exp(x, at, Em.Field.put(Nt.Special.of(k), i, t, ps), xs, b, field(Nt.Special.of(k), i, t, ps, xs, a, g))
    case Nt.Exp.byte{+x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.byte{x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.q1{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.q1{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.succ{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.succ{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.cons{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.cons{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.snoc{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.snoc{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.to_u32{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.to_u32{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.label{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.label{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.build{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.build{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.odd{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.odd{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.data{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.data{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.prim{+p9}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{p9}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.move{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.move{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.adr{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.adr{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.fwd{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.fwd{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.u32_of_num{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.u32_of_num{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.size{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.size{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.plus{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.minus{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.at{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.at{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.span{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.span{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.add{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.add{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.sub{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.sub{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.half{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.half{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.words{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.words{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.slot{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.slot{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.left{}, +x, +y}:
      exp(x, at, Em.Op.fin(Nt.Op.left{}, Em.At.tmp(at), ps), xs, h, g)
    case Nt.Exp.op{Nt.Op.right{}, +x, +y}:
      exp(x, at, Em.Op.fin(Nt.Op.right{}, Em.At.tmp(at), ps), xs, h, g)
    case Nt.Exp.op{Nt.Op.from{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.from{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.count{}, +x, +y}:
      exp(x, at, Em.Op.fin(Nt.Op.count{}, Em.At.tmp(at), ps), xs, h, g)
    case Nt.Exp.op{Nt.Op.arr{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.arr{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.num{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.num{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.mul{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.mul{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.share{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.share{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.keep{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.keep{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.own{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.own{}, x, y}, at, ps), xs), h)
    case Nt.Exp.op{Nt.Op.fresh{}, +x, +y}:
      K.ff(O.Only(Em.Exp.put(Nt.Exp.op{Nt.Op.fresh{}, x, y}, at, ps), xs), h)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      (ho, h2) = h
      (hx, h3) = h2
      (hy, h4) = h3
      (ha, hb) = h4
      ask(o, x, y, at, Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), xs, ho, (exp(a, at, Nil{}, xs, ha, Unit{}), (exp(b, at, Nil{}, xs, hb, Unit{}), g)), +p => i => exp(x, at, p, xs, hx, i), +p => i => exp(y, at, p, xs, hy, i))

def exps(es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Exp.puts(es, at, ps), xs):
  match es:
    case Nil{}:
      g
    case Con{+e, +rest}:
      (i, j) = h
      exp(e, at, Em.Exp.puts(rest, at, ps), xs, i, exps(rest, at, ps, xs, j, g))

def test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Test.only(o, xs), hx: Exp.only(x, xs), hy: Exp.only(y, xs), g: O.Only(ps, xs)) -> O.Only(Em.Test.put(o, x, y, at, ps), xs):
  ask(o, x, y, at, ps, xs, h, g, +p => i => exp(x, at, p, xs, hx, i), +p => i => exp(y, at, p, xs, hy, i))

# Cells
# -----

def flags(es: List<&2, Nt.Exp>, +h: U32, +i: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Flags.put(es, h, i, ps), xs):
  match es:
    case Nil{}:
      g
    case Con{Nt.Exp.loc{_}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Con{Nt.Exp.imm{_}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Con{Nt.Exp.reg{_}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Con{Nt.Exp.load{_, _}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Con{Nt.Exp.field{_, _, _}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Con{Nt.Exp.byte{_, _}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Con{Nt.Exp.op{_, _, _}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Con{Nt.Exp.if{_, _, _, _, _}, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)

def flags.of(t: Nt.Cell, es: List<&2, Nt.Exp>, +h: U32, +i: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Flags.of(t, es, h, i, ps), xs):
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, +rest}:
      flags(rest, h, U32.add(i, 8), ps, xs, g)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}:
      g
    case Nt.Cell.pair{Bk.Quan.Q1{}} +es0:
      flags(es0, h, i, ps, xs, g)
    case Nt.Cell.pair{Bk.Quan.Q2{}} +es0:
      flags(es0, h, i, ps, xs, g)
    case Nt.Cell.ctor{_, _} +es0:
      flags(es0, h, i, ps, xs, g)
    case Nt.Cell.con{} +es0:
      flags(es0, h, i, ps, xs, g)
    case Nt.Cell.fun{} +es0:
      flags(es0, h, i, ps, xs, g)
    case Nt.Cell.exp{} +es0:
      flags(es0, h, i, ps, xs, g)
    case Nt.Cell.frame{} +es0:
      flags(es0, h, i, ps, xs, g)

def new(k: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +h: U32, +i: U32, -ps: Is(), -xs: N.Keys(), c: Cell.only(t, xs), g: O.Only(ps, xs)) -> O.Only(Em.New.put(k, t, es, h, i, ps), xs):
  match k:
    case Em.Known.no{}:
      ptr(t, False{}, True{}, i, Em.Put.add(ps), xs, c, g)
    case Em.Known.yes{}:
      ptr(t, True{}, True{}, i, Em.Put.add(ps), xs, c, g)
    case Em.Known.part{}:
      ptr(t, False{}, True{}, i, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, h, i, Em.Put.or(ps)))), xs, c, flags.of(t, es, h, i, Em.Put.or(ps), xs, g))

def args(es: List<&2, Nt.Exp>, +h: U32, +at: Em.At, +ps: Is(), +xs: N.Keys(), a: Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Args.put(es, h, at, ps), xs):
  match es:
    case Nil{}:
      g
    case Con{+e, +rest}:
      (i, j) = a
      exp(e, at, Em.Args.put(rest, h, at, ps), xs, i, args(rest, h, at, ps, xs, j, g))

def stores(es: List<&2, Nt.Exp>, +i: U32, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.Stores.put(es, i, ps), xs):
  match es:
    case Nil{}:
      g
    case Con{_, +rest}:
      stores(rest, U32.add(i, 8), Con{Em.Instr.store{i}, ps}, xs, g)

def cell.of(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +xs: N.Keys(), c: Cell.only(t, xs), a: Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Cell.put.of(hp, t, es, at, ps), xs):
  match hp:
    case Em.Hp.global{}:
      g
    case Em.Hp.local{+h, +i}:
      +p = Em.New.put(Em.Cell.seen(t, es), t, es, h, i, ps)
      args(es, h, at, Em.Stores.put(es, i, p), xs, a, stores(es, i, p, xs, new(Em.Cell.seen(t, es), t, es, h, i, ps, xs, c, g)))

# Instructions
# ------------

def call(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +xs: N.Keys(), a: Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.Call.put(u, es, at, ps), xs):
  +hp = Em.At.hp(at)
  +p = {Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(hp, ps)} : Is()}
  save(hp, Em.Exp.puts(es, at, p), xs, exps(es, at, p, xs, a, load(hp, ps, xs, g)))

def new.push(b: Bool, +e: Nt.Exp, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Exp.only(e, xs), g: O.Only(ps, xs)) -> O.Only(Em.New.push(b, e, at, ps), xs):
  match b:
    case True{}:
      g
    case False{}:
      exp(e, at, ps, xs, h, g)

def news.push(es: List<&2, Nt.Exp>, +i: Nat, +at: Em.At, +ps: Is(), +xs: N.Keys(), h: Exps.only(es, xs), g: O.Only(ps, xs)) -> O.Only(Em.News.push(es, i, at, ps), xs):
  match es:
    case Nil{}:
      g
    case Con{+e, +rest}:
      (a, b) = h
      new.push(Em.Loc.is(e, i), e, at, Em.News.push(rest, 1n+i, at, ps), xs, a, news.push(rest, 1n+i, at, ps, xs, b, g))

def new.set(b: Bool, -i: Nat, -ps: Is(), -xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.New.set(b, i, ps), xs):
  match b:
    case True{}:
      g
    case False{}:
      g

def news.set(es: List<&2, Nt.Exp>, +i: Nat, +ps: Is(), +xs: N.Keys(), g: O.Only(ps, xs)) -> O.Only(Em.News.set(es, i, ps), xs):
  match es:
    case Nil{}:
      g
    case Con{+e, +rest}:
      news.set(rest, 1n+i, Em.New.set(Em.Loc.is(e, i), i, ps), xs, new.set(Em.Loc.is(e, i), i, ps, xs, g))

def jump.if(b: Bool, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +d: Nat, +at: Em.At, +xs: N.Keys(), h: Exps.only(es, xs)) -> O.Only(Em.Jump.if(b, f, es, d, at), xs):
  match b:
    case True{}:
      +p = {Con{Em.Instr.br{U32.from_nat(d)}, Nil{}} : Is()}
      news.push(es, 0n, at, Em.News.set(es, 0n, p), xs, h, news.set(es, 0n, p, xs, Unit{}))
    case False{}:
      exps(es, at, Con{Em.Instr.jump{f}, Nil{}}, xs, h, Unit{})

def jump(me: Em.Self, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +xs: N.Keys(), h: Exps.only(es, xs)) -> O.Only(Em.Jump.put(me, f, es, at), xs):
  match me:
    case Em.Self.none{}:
      exps(es, at, Con{Em.Instr.jump{f}, Nil{}}, xs, h, Unit{})
    case Em.Self.loop{+g, +k, +d}:
      jump.if(Em.Self.is(g, k, f, List.length(&2, Nt.Exp, es)), f, es, d, at, xs, h)

def ins(c: Nt.Ins, +n: U32, +at: Em.At, +me: Em.Self, +xs: N.Keys(), h: Ins.only(c, xs)) -> O.Only(Em.Ins.code(c, n, at, me), xs):
  match c:
    case Nt.Ins.let{+e, +d}:
      (i, j) = h
      exp(e, at, Em.Put.set(n, Em.Ins.code(d, U32.inc(n), at, me)), xs, i, ins(d, U32.inc(n), at, me, xs, j))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      (ho, h2) = h
      (hx, h3) = h2
      (hy, h4) = h3
      (ha, hb) = h4
      test(o, x, y, at, Em.Put.if(Em.Ins.code(a, n, at, Em.Self.in(me)), Em.Ins.code(b, n, at, Em.Self.in(me)), Nil{}), xs, ho, hx, hy, (ins(a, n, at, Em.Self.in(me), xs, ha), (ins(b, n, at, Em.Self.in(me), xs, hb), Unit{})))
    case Nt.Ins.cell{+t, +es, +d}:
      (i, h2) = h
      (j, k) = h2
      +at2 = Em.At.past(at, List.length(&2, Nt.Exp, es))
      cell.of(Em.At.hp(at), t, es, at, Em.Put.set(n, Em.Ins.code(d, U32.inc(n), at2, me)), xs, i, j, ins(d, U32.inc(n), at2, me, xs, k))
    case Nt.Ins.call{+u, +es, +d}:
      (i, j) = h
      call(u, es, at, Em.Put.set(n, Em.Ins.code(d, U32.inc(n), Em.At.whole(at), me)), xs, i, ins(d, U32.inc(n), Em.At.whole(at), me, xs, j))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      (ho, h2) = h
      (hx, h3) = h2
      (hy, h4) = h3
      (ha, h5) = h4
      (he, hd) = h5
      +f = Em.Hp.fill(Em.At.hp(at), Nil{})
      +w = Em.Need.put(Em.At.tmp(at), Nil{})
      test(o, x, y, at, Em.Put.if(Em.Exp.put(a, at, f), Em.Call.put(u, es, at, w), Em.Put.set(n, Em.Ins.code(d, U32.inc(n), Em.At.whole(at), me))), xs, ho, hx, hy,
        (exp(a, at, f, xs, ha, fill(Em.At.hp(at), Nil{}, xs, Unit{})), (call(u, es, at, w, xs, he, (Unit{}, Unit{})), ins(d, U32.inc(n), Em.At.whole(at), me, xs, hd))))
    case Nt.Ins.jump{+f, +es}:
      (_, h2) = h
      save(Em.At.hp(at), Em.Jump.put(me, f, es, at), xs, jump(me, f, es, at, xs, h2))
    case Nt.Ins.goto{+e, +es}:
      (i, j) = h
      +p = Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})
      +q = Em.Exp.put(e, at, p)
      save(Em.At.hp(at), Em.Exp.puts(es, at, q), xs, exps(es, at, q, xs, j, exp(e, at, p, xs, i, Unit{})))
    case Nt.Ins.ret{+e}:
      save(Em.At.hp(at), Em.Exp.put(e, at, Nil{}), xs, exp(e, at, Nil{}, xs, h, Unit{}))
    case Nt.Ins.trap{}:
      Unit{}
    case Nt.Ins.store{+a, +i, +e, +d}:
      K.ff(O.Only(Em.Ins.code(Nt.Ins.store{a, i, e, d}, n, at, me), xs), h)
    case Nt.Ins.set{+i, +e, +d}:
      K.ff(O.Only(Em.Ins.code(Nt.Ins.set{i, e, d}, n, at, me), xs), h)
    case Nt.Ins.put{+a, +x, +e, +d}:
      K.ff(O.Only(Em.Ins.code(Nt.Ins.put{a, x, e, d}, n, at, me), xs), h)
    case Nt.Ins.grow{+e, +d}:
      K.ff(O.Only(Em.Ins.code(Nt.Ins.grow{e, d}, n, at, me), xs), h)
    case Nt.Ins.flat_grow{+e, +d}:
      K.ff(O.Only(Em.Ins.code(Nt.Ins.flat_grow{e, d}, n, at, me), xs), h)
    case Nt.Ins.flat_set{+a, +e, +d}:
      K.ff(O.Only(Em.Ins.code(Nt.Ins.flat_set{a, e, d}, n, at, me), xs), h)
    case Nt.Ins.flat_get{+e, +d}:
      K.ff(O.Only(Em.Ins.code(Nt.Ins.flat_get{e, d}, n, at, me), xs), h)

# the test at the start of a function that makes cells: whether there is room for them
def Room(+r: Nat, +q: Nat, +m: Nat, +a: Nt.Ins, +c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{r}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{q}, Nt.Exp.imm{Nt.Wd.num{m}}}, a, c}

def ins.room(+r: Nat, +q: Nat, +m: Nat, +a: Nt.Ins, +c: Nt.Ins, +n: U32, +at: Em.At, +me: Em.Self, +xs: N.Keys(), h: Ins.only(a, xs), g: Ins.only(c, xs)) -> O.Only(Em.Ins.code(Room(r, q, m, a, c), n, at, me), xs):
  +hp = Em.At.hp(at)
  +p = Em.Eight.put(m, Em.Put.add(Em.Put.lt(Em.Put.if(Em.Ins.code(a, n, at, Em.Self.in(me)), Em.Ins.code(c, n, at, Em.Self.in(me)), Nil{}))))
  reg(r, hp, Em.Reg.put(q, hp, p), xs, reg(q, hp, p, xs, (ins(a, n, at, Em.Self.in(me), xs, h), (ins(c, n, at, Em.Self.in(me), xs, g), Unit{}))))

# Functions
# ---------

def body(r: Em.Seen, -t: U32, +n: U32, +c: Nt.Ins, -xs: N.Keys(), h: @+at: Em.At -> O.Only(Em.Ins.put(c, n, at), xs)) -> O.Bodies.only([Em.Fun.body(r, t, n, c)], xs):
  match r:
    case Em.Seen{+m, False{}}:
      (h(Em.At{m, Em.Hp.global{}}), Unit{})
    case Em.Seen{+m, True{}}:
      (h(Em.At{m, Em.Hp.local{U32.inc(m), 0}}), Unit{})

def loop(r: Em.Seen, -t: U32, +n: U32, +c: Nt.Ins, +me: Em.Self, -xs: N.Keys(), h: @+at: Em.At -> O.Only(Em.Ins.code(c, n, at, me), xs)) -> O.Bodies.only([Em.Loop.body(r, t, n, c, me)], xs):
  match r:
    case Em.Seen{+m, False{}}:
      ((h(Em.At{m, Em.Hp.global{}}), Unit{}), Unit{})
    case Em.Seen{+m, True{}}:
      ((h(Em.At{m, Em.Hp.local{U32.inc(m), 0}}), Unit{}), Unit{})

def of(b: Bool, +f: Nt.Fn, +k: Nat, +n: U32, +c: Nt.Ins, -xs: N.Keys(), h: @+at: Em.At -> @+me: Em.Self -> O.Only(Em.Ins.code(c, n, at, me), xs)) -> O.Bodies.only([Em.Fun.of(b, f, k, n, c)], xs):
  match b:
    case True{}:
      +me = {Em.Self.loop{f, k, 0n} : Em.Self}
      loop(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c, me, xs, +at => h(at, me))
    case False{}:
      body(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c, xs, +at => h(at, Em.Self.none{}))

# FACT: the code of a function names only labels of xs when its instructions do
def fun(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +xs: N.Keys(), +h: Ins.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Nt.Fun{f, n, c})], xs):
  +w = U32.from_nat(n)
  of(Em.Fn.loops(f, n) && Em.Ins.again(c, f, n), f, n, w, c, xs, +at => +me => ins(c, w, at, me, xs, h))

def fun.room(+f: Nt.Fn, +n: Nat, +r: Nat, +q: Nat, +m: Nat, +a: Nt.Ins, +c: Nt.Ins, +xs: N.Keys(), +h: Ins.only(a, xs), +g: Ins.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Nt.Fun{f, n, Room(r, q, m, a, c)})], xs):
  +w = U32.from_nat(n)
  +d = Room(r, q, m, a, c)
  of(Em.Fn.loops(f, n) && Em.Ins.again(d, f, n), f, n, w, d, xs, +at => +me => ins.room(r, q, m, a, c, w, at, me, xs, h, g))

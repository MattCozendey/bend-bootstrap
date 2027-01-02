# flat: Emit names the labels of the instructions
# ===============================================
#
# When a function has only labels of xs (Ins.only), so has the code that Emit makes of it.
# This is for the instructions of plain code: they calculate nothing, and test no numbers.
# A field of the constructor WCon can be a bit, and its code names True and False.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./few_names.bend as N

def No() -> Data:
  K.Yes(False{})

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
    case Nt.Wd.ptr{t, _, _, _}:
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

# plain code calculates only the parts of an array and the number of its elements
def Op.plain(o: Nt.Op) -> Data:
  match o:
    case Nt.Op.left{}:
      Unit
    case Nt.Op.right{}:
      Unit
    case Nt.Op.count{}:
      Unit
    case _:
      No()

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
    case Nt.Exp.op{o, x, y}:
      K.P2(Op.plain(o), K.P2(Exp.only(x, xs), Exp.only(y, xs)))
    case Nt.Exp.if{o, x, y, a, b}:
      K.P2(Test.only(o, xs), K.P2(Exp.only(x, xs), K.P2(Exp.only(y, xs), K.P2(Exp.only(a, xs), Exp.only(b, xs)))))

def p2.only(-x: Nt.Exp, -xs: N.Keys(), -y: Nt.Exp) -> Data:
  K.P2(Exp.only(x, xs), Exp.only(y, xs))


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

# the test at the start of a function that makes cells: whether there is room for them
def Room(+r: Nat, +q: Nat, +m: Nat, +a: Nt.Ins, +c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{r}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{q}, Nt.Exp.imm{Nt.Wd.num{m}}}, a, c}

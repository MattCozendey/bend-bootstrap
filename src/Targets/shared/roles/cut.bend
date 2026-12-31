import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/calls.bend as Nc
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Select/forks.bend as Fk
import ../../../Compiler/Runtime/impl.bend as Rt
import ./codec.bend as Cd

# Cut
# ===
#
# The code of a frame F takes the value of the call A, pushes the frame G and goes on with the
# call B. Here are its two parts as functions of their own, with one word more, after the value
# and the frame: one gives this word to G in place of B, and one runs B with this word as the
# frame below.

type End is Data:
  End.value{}
  End.frame{}

# e, where each local from 2 on is the next one
def Exp.shift(e: Nt.Exp) -> Nt.Exp:
  match e:
    case Nt.Exp.loc{2n+i}:
      Nt.Exp.loc{3n+i}
    case Nt.Exp.load{x, i}:
      Nt.Exp.load{Exp.shift(x), i}
    case Nt.Exp.field{k, x, i}:
      Nt.Exp.field{k, Exp.shift(x), i}
    case Nt.Exp.byte{x, y}:
      Nt.Exp.byte{Exp.shift(x), Exp.shift(y)}
    case Nt.Exp.op{o, x, y}:
      Nt.Exp.op{o, Exp.shift(x), Exp.shift(y)}
    case Nt.Exp.if{o, x, y, a, b}:
      Nt.Exp.if{o, Exp.shift(x), Exp.shift(y), Exp.shift(a), Exp.shift(b)}
    case e0:
      e0

def Exps.shift(es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{Exp.shift(e), Exps.shift(rest)}

def Maybe.both(a: Maybe<&2, Nt.Ins>, b: Maybe<&2, Nt.Ins>, f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> Maybe<&2, Nt.Ins>:
  match a b:
    case Some{x} Some{y}:
      Some{f(x, y)}
    case _ _:
      None{}

def Ins.map(c: Maybe<&2, Nt.Ins>, f: Nt.Ins -> Nt.Ins) -> Maybe<&2, Nt.Ins>:
  Maybe.map(&2, Nt.Ins, Nt.Ins, f, c)

# the frame that the words es are the cell of
def Frame.fn(t: Nt.Cell, es: List<&2, Nt.Exp>) -> Maybe<&2, Nt.Fn>:
  match t es:
    case Nt.Cell.frame{} Con{Nt.Exp.imm{Nt.Wd.hdr{_, f}}, _}:
      Some{f}
    case _ _:
      None{}

# the push of a frame, with the shifted words es and the shifted code c after it. n: its local
def Cut.push(ok: Bool, e: End, n: Nat, es: List<&2, Nt.Exp>, c: Nt.Ins) -> Maybe<&2, Nt.Ins>:
  match ok e:
    case True{} End.value{}:
      Some{Nt.Ins.cell{Nt.Cell.frame{}, es, Sl.Ins.give(Nt.Exp.loc{2n}, Nt.Exp.loc{n})}}
    case True{} End.frame{}:
      Some{Nt.Ins.let{Nt.Exp.loc{2n}, c}}
    case False{} _:
      None{}

# the same when the cell is of the frame function f; else more
def Cut.cell(f: Maybe<&2, Nt.Fn>, g: Nt.Fn, e: End, n: Nat, es: List<&2, Nt.Exp>, c: Nt.Ins, more: Unit -> Maybe<&2, Nt.Ins>) -> Maybe<&2, Nt.Ins>:
  match f:
    case Some{h}:
      Cut.push(Nt.Fn.is_eq(h, g), e, n, es, c)
    case None{}:
      more(Unit{})

# c with its locals shifted
def Ins.shift(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.let{e, d}:
      Nt.Ins.let{Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.if{o, x, y, h, m}:
      Nt.Ins.if{o, Exp.shift(x), Exp.shift(y), Ins.shift(h), Ins.shift(m)}
    case Nt.Ins.cell{t, es, d}:
      Nt.Ins.cell{t, Exps.shift(es), Ins.shift(d)}
    case Nt.Ins.call{u, es, d}:
      Nt.Ins.call{u, Exps.shift(es), Ins.shift(d)}
    case Nt.Ins.fix{o, x, y, a, u, es, d}:
      Nt.Ins.fix{o, Exp.shift(x), Exp.shift(y), Exp.shift(a), u, Exps.shift(es), Ins.shift(d)}
    case Nt.Ins.store{a, i, e, d}:
      Nt.Ins.store{Exp.shift(a), i, Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.set{i, e, d}:
      Nt.Ins.set{i, Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.put{a, x, e, d}:
      Nt.Ins.put{Exp.shift(a), Exp.shift(x), Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.grow{e, d}:
      Nt.Ins.grow{Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.flat_get{e, d}:
      Nt.Ins.flat_get{Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.flat_set{a, e, d}:
      Nt.Ins.flat_set{Exp.shift(a), Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.flat_grow{e, d}:
      Nt.Ins.flat_grow{Exp.shift(e), Ins.shift(d)}
    case Nt.Ins.jump{f, es}:
      Nt.Ins.jump{f, Exps.shift(es)}
    case Nt.Ins.goto{i, es}:
      Nt.Ins.goto{Exp.shift(i), Exps.shift(es)}
    case Nt.Ins.ret{e}:
      Nt.Ins.ret{Exp.shift(e)}
    case Nt.Ins.trap{}:
      Nt.Ins.trap{}

# the part of the code c of F up to its push of g, which must be the first frame on each way
# that does not end the program. n: how many locals the result has here
def Cut.ins(c: Nt.Ins, +g: Nt.Fn, +e: End, +n: Nat) -> Maybe<&2, Nt.Ins>:
  match c:
    case Nt.Ins.let{x, d}:
      Ins.map(Cut.ins(d, g, e, 1n+n), r => Nt.Ins.let{Exp.shift(x), r})
    case Nt.Ins.if{o, x, y, h, m}:
      Maybe.both(Cut.ins(h, g, e, n), Cut.ins(m, g, e, n), a => b => Nt.Ins.if{o, Exp.shift(x), Exp.shift(y), a, b})
    case Nt.Ins.cell{+t, +es, +d}:
      Cut.cell(Frame.fn(t, es), g, e, n, Exps.shift(es), Ins.shift(d), u => Ins.map(Cut.ins(d, g, e, 1n+n), r => Nt.Ins.cell{t, Exps.shift(es), r}))
    case Nt.Ins.call{u, es, d}:
      Ins.map(Cut.ins(d, g, e, 1n+n), r => Nt.Ins.call{u, Exps.shift(es), r})
    case Nt.Ins.fix{o, x, y, a, u, es, d}:
      Ins.map(Cut.ins(d, g, e, 1n+n), r => Nt.Ins.fix{o, Exp.shift(x), Exp.shift(y), Exp.shift(a), u, Exps.shift(es), r})
    case Nt.Ins.store{a, i, x, d}:
      Ins.map(Cut.ins(d, g, e, n), r => Nt.Ins.store{Exp.shift(a), i, Exp.shift(x), r})
    case Nt.Ins.set{i, x, d}:
      Ins.map(Cut.ins(d, g, e, n), r => Nt.Ins.set{i, Exp.shift(x), r})
    case Nt.Ins.ret{x}:
      Some{Nt.Ins.ret{Exp.shift(x)}}
    case Nt.Ins.trap{}:
      Some{Nt.Ins.trap{}}
    case _:
      None{}

# the code of a function after its test for room, and the words that this one asks for
type Body is Data:
  Body{m: Nat, c: Nt.Ins}

def Body.of(c: Nt.Ins) -> Body:
  match c:
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, Nt.Exp.op{Nt.Op.plus{}, _, Nt.Exp.imm{Nt.Wd.num{m}}}, _, d}:
      Body{m, d}
    case d:
      Body{0n, d}

def Cut.made(f: Nt.Fn, b: Body, g: Nt.Fn, e: End) -> Maybe<&2, Nt.Fun>:
  match b:
    case Body{m, c}:
      Maybe.map(&2, Nt.Ins, Nt.Fun, d => Sl.Fun.of(m, f, 3n, d), Cut.ins(c, g, e, 3n))

# the function f that the frame function x becomes, up to its push of g
def Fun.cut(x: Nt.Fun, f: Nt.Fn, g: Nt.Fn, e: End) -> Maybe<&2, Nt.Fun>:
  match x:
    case Nt.Fun{_, 2n, c}:
      Cut.made(f, Body.of(c), g, e)
    case _:
      None{}

# Which frames can wait for a call that is offered
# ------------------------------------------------

# a frame function f with the frame g of its push, and which of its words go over: the bit i for
# the value i, from 1 on
type Site is Data:
  Site{f: Nt.Fn, g: Nt.Fn, mask: U32}

def Offsets.mask(xs: List<&2, U32>, m: U32) -> U32:
  match xs:
    case Nil{}:
      m
    case Con{i, rest}:
      Offsets.mask(rest, U32.or(m, U32.shln(1, U32.to_nat(U32.sub(i, 1)))))

# no more than 30 values: the mask has 32 bits
def Arm.site(+f: Nt.Fn, n: Nat, a: Fk.Arm) -> Maybe<&2, Site>:
  match a:
    case Fk.Arm.push{_, Nc.Rejoin{g, _}, xs}:
      Bool.pick(Maybe<&2, Site>, Nat.is_le(n, 31n), Some{Site{f, g, Offsets.mask(xs, 0)}}, None{})
    case _:
      None{}

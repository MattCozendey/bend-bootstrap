import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ./slots.bend as Ss

# What a role keeps
# =================
#
# A role has cells that no frame of the program points to: those of its slots, and the one of
# Reg.next, in each step. The functions of the runtime that start a collection keep neither, so a
# role has its own.

# store Reg.next and the values of the slots from the address a on
def Roots.save(s: Ss.Slots, +a: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.store{a, 0n, Rt.Reg(Nt.Reg.next()), Nt.Ins.call{Rt.Rt.copy(), [Rt.A(Ss.Slots.values(s)), Rt.Plus(a, Rt.N(1n)), Ss.Exp.used()], c}}

# put them back
def Roots.load(s: Ss.Slots, +a: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.next(), Nt.Exp.load{a, 0n}, Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(a, Rt.N(1n)), Rt.A(Ss.Slots.values(s)), Ss.Exp.used()], c}}

# how many words those and n more are
def Roots.size(n: Nat) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, Ss.Exp.used(), Rt.N(1n+n)}

# go on after a collection for a function of n words, which are at a then
def Go.on(b: Nat, +n: Nat, a: Nt.Exp) -> Nt.Ins:
  Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, a, 0n)}

# m and more words
def More.room(more: Nat, m: Nt.Exp) -> Nt.Exp:
  match more:
    case 0n:
      m
    case 1n+p:
      Nt.Exp.op{Nt.Op.add{}, m, Rt.N(1n+p)}

# Rt.collect (Runtime/impl.bend) of n words. on: what goes on, with room for more words than that
# function asked for. It takes b, n and the address of the n words. first: what the role does before.
# The local 1 + n is the header of that function, and the next local is 6 + n
def Fun.collect(b: Nat, +s: Ss.Slots, more: Nat -> Nat, first: Nt.Ins -> Nt.Ins, on: Nat -> Nat -> Nt.Exp -> Nt.Ins, +n: Nat) -> Nt.Fun:
  +a = Rt.L(2n+n)
  +at = Rt.L(4n+n)
  Rt.Def(Sl.Rt.collect(n), 2n+n, first(Nt.Ins.call{Rt.Rt.reserve(), [Roots.size(n)], Rt.If1(Nt.Test.none{}, a, Rt.Ret(Nt.Status.memory()),
    Rt.Ins.save(n, a, 0n, Roots.save(s, Rt.Plus(a, Rt.N(n)), Nt.Ins.call{Rt.Rt.tidy(), [a, Roots.size(n), More.room(more(n), Rt.L(n)), Rt.Reg(Nt.Reg.full())],
      Rt.If1(Nt.Test.none{}, at, Rt.Ret(Nt.Status.memory()), Roots.load(s, Rt.Plus(at, Rt.N(n)), on(b, n, at)))})))}))

def Code.alloc(b: Nat) -> Nat:
  b

# how many functions there are
def Code.count() -> Nat:
  1n

# up to where a row goes to the nursery as it is, and past that it starts a collection. When a row comes
# few cells of the last call live, so a collection costs less there than later: then half of the nursery
# is enough. But when many young cells live, each one that comes early costs more
def Rows.half(y: Rt.Layout) -> Nat:
  match y:
    case Rt.Layout{start, nursery, spare, _, _, _, _, _}:
      Nat.add(U32.to_nat(start), U32.to_nat(U32.shrn(U32.sub(nursery, spare), 1n)))

# how many words few cells have
def Rows.few(y: Rt.Layout) -> Nat:
  match y:
    case Rt.Layout{_, nursery, _, _, _, _, _, _}:
      U32.to_nat(U32.shrn(nursery, 4n))

def Rows.end(+y: Rt.Layout) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, Rt.Span(Rt.Reg(Nt.Reg.from()), Rt.Reg(Nt.Reg.top())), Rt.N(Rows.few(y)), Rt.A(Rows.half(y)), Rt.A(Rt.Layout.lim(y))}

# n: Rt.alloc. The first cells of all go after the slots, none of which was used
def Fun.start(b: Nat, +y: Rt.Layout) -> Nt.Fun:
  +n = Rt.L(0n)
  +start = Rt.A(Rt.Layout.start(y))
  +add = {Nt.Op.add{} : Nt.Op}
  +go = Rt.Go(Code.alloc(b), [n])
  Rt.Def(Rt.Rt.alloc(), 1n, Rt.Lt(Rt.Reg(Nt.Reg.hp()), start, Nt.Ins.set{Nt.Reg.hp(), start, Nt.Ins.set{Nt.Reg.from(), Rt.A(Rt.Layout.old(y)), Nt.Ins.set{Nt.Reg.to(), Rt.A(0n), Nt.Ins.set{Nt.Reg.full(), Rt.A(0n), Nt.Ins.store{Rt.A(Ss.Used.at()), 0n, Rt.N(0n), go}}}}},
    Rt.Lt(Rt.N(Rt.Layout.input(y)), n, go, Nt.Ins.let{Rt.Op1(Nt.Op.words{}, n), Nt.Ins.let{Rt.Reg(Nt.Reg.hp()),
      Rt.Lt(Rt.Plus(Rt.L(2n), Nt.Exp.op{add, Nt.Exp.op{add, n, n}, Rt.L(1n)}), Rows.end(y), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.L(1n)), Nt.Ins.ret{Rt.L(2n)}}, go)}})))

# n: a collection as for a function of the program, then the row
def Fun.alloc(b: Nat, +s: Ss.Slots, +y: Rt.Layout) -> Nt.Fun:
  +n = Rt.L(0n)
  +none = Rt.Ret(Nt.Wd.none{})
  +add = {Nt.Op.add{} : Nt.Op}
  Rt.Def(Code.alloc(b), 1n, Rt.Lt(Rt.N(Rt.Layout.input(y)), n, none, Nt.Ins.let{Rt.Op1(Nt.Op.words{}, n),
    Nt.Ins.call{Rt.Rt.reserve(), [Roots.size(0n)], Rt.If1(Nt.Test.none{}, Rt.L(2n), none, Roots.save(s, Rt.L(2n),
      Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(2n), Roots.size(0n), Nt.Exp.op{add, Nt.Exp.op{add, n, n}, Rt.L(1n)}, Rt.Reg(Nt.Reg.full())],
        Rt.If1(Nt.Test.none{}, Rt.L(4n), none, Roots.load(s, Rt.L(4n),
          Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(6n), Rt.L(1n)), Nt.Ins.ret{Rt.L(6n)}}}))}))}}))

# whether f is Rt.collect of a number of words from i on, below i + n
def Collect.find(n: Nat, +i: Nat, +f: Nt.Fn) -> Maybe<&2, Nat>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      Bool.pick(Maybe<&2, Nat>, Nt.Fn.is_eq(f, Nt.Fn.rt{Sl.Rt.collect(i)}), Some{i}, Collect.find(p, 1n+i, f))

def Collect.or(n: Maybe<&2, Nat>, b: Nat, s: Ss.Slots, more: Nat -> Nat, first: Nt.Ins -> Nt.Ins, on: Nat -> Nat -> Nt.Exp -> Nt.Ins, f: Nt.Fun) -> Nt.Fun:
  match n:
    case Some{+m}:
      Fun.collect(b, s, more, first, on, m)
    case None{}:
      f

def Fun.keep(f: Nt.Fun, +b: Nat, +s: Ss.Slots, y: Rt.Layout, more: Nat -> Nat, first: Nt.Ins -> Nt.Ins, on: Nat -> Nat -> Nt.Exp -> Nt.Ins) -> Nt.Fun:
  match f:
    case Nt.Fun{+g, n, c}:
      Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.alloc()}), Fun.start(b, y), Collect.or(Collect.find(41n, 0n, g), b, s, more, first, on, Nt.Fun{g, n, c}))

def Funs.keep(~more: Nat -> Nat, ~first: Nt.Ins -> Nt.Ins, ~on: Nat -> Nat -> Nt.Exp -> Nt.Ins, fs: List<&2, Nt.Fun>, +b: Nat, +s: Ss.Slots, +y: Rt.Layout) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fun.keep(f, b, s, y, more, first, on), Funs.keep(~more, ~first, ~on, rest, b, s, y)}

# the runtime of a role, for the layout y of the target. more, first and on: see Fun.collect
def Runtime.funs(~more: Nat -> Nat, ~first: Nt.Ins -> Nt.Ins, ~on: Nat -> Nat -> Nt.Exp -> Nt.Ins, b: Nat, +y: Rt.Layout) -> List<&2, Nt.Fun>:
  +z = Ss.Layout.role(y)
  Funs.keep(~more, ~first, ~on, Rt.Runtime.funs.of(z), b, Ss.Slots.of(y), z)

def Collect.funs(b: Nat, +y: Rt.Layout) -> List<&2, Nt.Fun>:
  [Fun.alloc(b, Ss.Slots.of(y), Ss.Layout.role(y))]

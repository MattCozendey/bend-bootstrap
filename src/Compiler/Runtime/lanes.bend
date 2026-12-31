import Base
import ../Native/impl.bend as Nt
import ../Select/impl.bend as Sl
import ./impl.bend as Rt

# The collector of a lane
# =======================
#
# UNFINISHED: no proof yet.
#
# It is the one of ./impl.bend, with two of its places in registers: where the nursery starts, and where the
# old space starts. A lane that shows cells to another one first collects, and then moves the start of its old
# space to its end. So no later collection of its own moves them, or a cell of another lane. This holds for a sweep
# of the arrays and for the start of a turn too, which collect all of the old space.
#
# A lane shows cells only as long as there is no array at all (../../Targets/Spirv/Machine/group.bend). So no word of an
# array is before the start of the old space or in the memory of another lane, where a sweep would not see it.

def Reg.start() -> Nat:
  12n

def Reg.old() -> Nat:
  13n

# the words before the nursery that hold the frames that the machine watches: how many, then the pointers
def Watch.back() -> Nat:
  960n

def Watch.at(i: Nat) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.minus{}, Nt.Exp.reg{Reg.start()}, Nt.Exp.imm{Nt.Wd.num{Nat.sub(Watch.back(), i)}}}

# the address a as a place in the memory of the lane
def Place.if(is_start: Bool, is_lim: Bool, is_old: Bool, a: Nat, room: Nat) -> Nt.Exp:
  match is_start is_lim is_old:
    case True{} _ _:
      Nt.Exp.reg{Reg.start()}
    case _ True{} _:
      Rt.Plus(Nt.Exp.reg{Reg.start()}, Rt.N(room))
    case _ _ True{}:
      Nt.Exp.reg{Reg.old()}
    case _ _ _:
      Rt.A(a)

def Place.of(+y: Rt.Layout, +a: Nat) -> Nt.Exp:
  +s = Rt.Layout.start(y)
  +l = Rt.Layout.lim(y)
  Place.if(Nat.is_eq(a, s), Nat.is_eq(a, l), Nat.is_eq(a, Rt.Layout.old(y)), a, Nat.sub(l, s))

def Exp.at(e: Nt.Exp, +y: Rt.Layout) -> Nt.Exp:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{a}}:
      Place.of(y, a)
    case Nt.Exp.load{x, i}:
      Nt.Exp.load{Exp.at(x, y), i}
    case Nt.Exp.field{k, x, i}:
      Nt.Exp.field{k, Exp.at(x, y), i}
    case Nt.Exp.byte{x, z}:
      Nt.Exp.byte{Exp.at(x, y), Exp.at(z, y)}
    case Nt.Exp.op{o, x, z}:
      Nt.Exp.op{o, Exp.at(x, y), Exp.at(z, y)}
    case Nt.Exp.if{o, x, z, a, b}:
      Nt.Exp.if{o, Exp.at(x, y), Exp.at(z, y), Exp.at(a, y), Exp.at(b, y)}
    case Nt.Exp.loc{i}:
      Nt.Exp.loc{i}
    case Nt.Exp.imm{w}:
      Nt.Exp.imm{w}
    case Nt.Exp.reg{i}:
      Nt.Exp.reg{i}

def Exps.at(es: List<&2, Nt.Exp>, +y: Rt.Layout) -> List<&2, Nt.Exp>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{Exp.at(e, y), Exps.at(rest, y)}

# Each function of the runtime goes through here, so this is the one place that says where a collection may begin. It
# names each instruction: a new one that is not here does not check
def Ins.at(c: Nt.Ins, +y: Rt.Layout) -> Nt.Ins:
  match c:
    case Nt.Ins.let{e, d}:
      Nt.Ins.let{Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.if{o, x, z, h, m}:
      Nt.Ins.if{o, Exp.at(x, y), Exp.at(z, y), Ins.at(h, y), Ins.at(m, y)}
    case Nt.Ins.call{u, es, d}:
      Nt.Ins.call{u, Exps.at(es, y), Ins.at(d, y)}
    case Nt.Ins.store{a, i, e, d}:
      Nt.Ins.store{Exp.at(a, y), i, Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.set{i, e, d}:
      Nt.Ins.set{i, Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.flat_get{e, d}:
      Nt.Ins.flat_get{Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.flat_set{a, e, d}:
      Nt.Ins.flat_set{Exp.at(a, y), Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.jump{f, es}:
      Nt.Ins.jump{f, Exps.at(es, y)}
    case Nt.Ins.goto{e, es}:
      Nt.Ins.goto{Exp.at(e, y), Exps.at(es, y)}
    case Nt.Ins.ret{e}:
      Nt.Ins.ret{Exp.at(e, y)}
    case Nt.Ins.cell{t, es, d}:
      Nt.Ins.cell{t, Exps.at(es, y), Ins.at(d, y)}
    case Nt.Ins.fix{o, x, z, a, u, es, d}:
      Nt.Ins.fix{o, Exp.at(x, y), Exp.at(z, y), Exp.at(a, y), u, Exps.at(es, y), Ins.at(d, y)}
    case Nt.Ins.put{a, x, e, d}:
      Nt.Ins.put{Exp.at(a, y), Exp.at(x, y), Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.grow{e, d}:
      Nt.Ins.grow{Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.flat_grow{e, d}:
      Nt.Ins.flat_grow{Exp.at(e, y), Ins.at(d, y)}
    case Nt.Ins.trap{}:
      Nt.Ins.trap{}

# Rt.collect of n words, which also keeps the frames that the machine watches, and says where they are then
def Collect.code(+n: Nat) -> Nt.Ins:
  +t = Rt.L(2n+n)
  +m = Rt.L(3n+n)
  +r = Rt.L(4n+n)
  +q = Rt.L(6n+n)
  Nt.Ins.let{Watch.at(1n), Nt.Ins.let{Nt.Exp.load{Watch.at(0n), 0n}, Nt.Ins.call{Rt.Rt.reserve(), [Rt.Add(Rt.N(n), m)],
    Rt.If1(Nt.Test.none{}, r, Rt.Ret(Nt.Status.memory()), Rt.Ins.save(n, r, 0n, Nt.Ins.call{Rt.Rt.copy(), [t, Rt.Plus(r, Rt.N(n)), m],
      Nt.Ins.call{Rt.Rt.tidy(), [r, Rt.Add(Rt.N(n), m), Rt.L(n), Rt.Reg(Nt.Reg.full())], Rt.If1(Nt.Test.none{}, q, Rt.Ret(Nt.Status.memory()),
        Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(q, Rt.N(n)), t, m], Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, q, 0n)}})}}))}}}

# Rt.slide, for an old space with the memory of other lanes behind it: a pointer past its end stays as it is. x, y: move
# the words from x on to y, and each pointer to them by as much
def Slide.code() -> Nt.Ins:
  +w = Rt.L(2n)
  +a = Rt.Op1(Nt.Op.adr{}, w)
  +next = Rt.Go(Rt.Rt.slide(), [Rt.Plus(Rt.L(0n), Rt.N(1n)), Rt.Plus(Rt.L(1n), Rt.N(1n))])
  +same = {Nt.Ins.store{Rt.L(1n), 0n, w, next} : Nt.Ins}
  Rt.Lt(Rt.L(0n), Rt.Reg(Nt.Reg.top()),
    Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Rt.If1(Nt.Test.ptr{}, w, Rt.Lt(a, Rt.Reg(Nt.Reg.to()), same, Rt.Lt(a, Rt.Reg(Nt.Reg.top()),
      Nt.Ins.store{Rt.L(1n), 0n, Nt.Exp.op{Nt.Op.move{}, w, Nt.Exp.op{Nt.Op.minus{}, a, Rt.Span(Rt.L(1n), Rt.L(0n))}}, next}, same)), same)},
    Rt.Ret(Nt.Wd.num{0n}))

def Fun.slide(b: Bool, c: Nt.Ins) -> Nt.Ins:
  match b:
    case True{}:
      Slide.code()
    case False{}:
      c

def Fun.collect(b: Bool, n: Nat, c: Nt.Ins, f: Nt.Fn) -> Nt.Fun:
  match b n:
    case True{} 2n+(+p):
      Nt.Fun{f, 2n+p, Collect.code(p)}
    case _ m:
      Nt.Fun{f, m, c}

def Is.collect(+u: Nat, n: Nat) -> Bool:
  match n:
    case 2n+(+p):
      Nat.is_eq(u, Sl.Rt.collect(p))
    case _:
      False{}

def Fun.of(f: Nt.Fun, +y: Rt.Layout) -> Nt.Fun:
  match f:
    case Nt.Fun{Nt.Fn.rt{+u}, +n, c}:
      Fun.collect(Is.collect(u, n), n, Fun.slide(Nat.is_eq(u, Rt.Rt.slide()), Ins.at(c, y)), Nt.Fn.rt{u})
    case Nt.Fun{f0, n, c}:
      Nt.Fun{f0, n, Ins.at(c, y)}

def Funs.of(fs: List<&2, Nt.Fun>, +y: Rt.Layout) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fun.of(f, y), Funs.of(rest, y)}

def Runtime.funs(+y: Rt.Layout) -> List<&2, Nt.Fun>:
  Funs.of(Rt.Runtime.funs.of(y), y)

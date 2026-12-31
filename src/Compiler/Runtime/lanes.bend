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
# old space starts. A lane that shows cells to another one moves both behind them (../../Targets/Spirv/Machine/group.bend). So no
# later collection of its own moves them, or a cell of another lane. This holds for a sweep of the arrays and for the
# start of a turn too, which collect all of the old space.
#
# A lane shows cells only as long as there is no array at all. So no word of an
# array is before the start of the old space or in the memory of another lane, where a sweep would not see it.
#
# In a stop, no other lane has work, and the old space starts again where it does with one lane, so that a collection
# moves the cells of all lanes together. The memory of the other lanes is in the middle of it, mostly empty: a third
# register says how many words there hold no cell that is needed, and only a stop has another number there than 0.

def Reg.start() -> Nat:
  12n

def Reg.old() -> Nat:
  13n

def Reg.gaps() -> Nat:
  14n

# where the old space goes when all of it is collected: Reg.old, but in a stop
def Reg.slide() -> Nat:
  20n

# the end of the room for cells in the nursery
def Reg.lim() -> Nat:
  17n

# where the first nursery of the lane starts. The words before it stay when the lane has another nursery
def Reg.base() -> Nat:
  19n

# the words before the first nursery that hold the frames that the machine watches: how many, then the pointers. The last one of these words says how much
# fewer than 64 words a collection may keep, with those of the function: one lane alone keeps 40, as its proof counts
def Watch.back() -> Nat:
  960n

def Watch.at(i: Nat) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.minus{}, Nt.Exp.reg{Reg.base()}, Nt.Exp.imm{Nt.Wd.num{Nat.sub(Watch.back(), i)}}}

# the address a as a place in the memory of the lane
def Place.if(is_start: Bool, is_lim: Bool, is_old: Bool, a: Nat) -> Nt.Exp:
  match is_start is_lim is_old:
    case True{} _ _:
      Nt.Exp.reg{Reg.start()}
    case _ True{} _:
      Nt.Exp.reg{Reg.lim()}
    case _ _ True{}:
      Nt.Exp.reg{Reg.old()}
    case _ _ _:
      Rt.A(a)

def Place.of(+y: Rt.Layout, +a: Nat) -> Nt.Exp:
  Place.if(Nat.is_eq(a, Rt.Layout.start(y)), Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a)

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

# how many of the frames a collection of n words keeps: all, or the first ones, as many as may be
def Watch.most(+n: Nat) -> Nt.Exp:
  +all = {Nt.Exp.load{Watch.at(0n), 0n} : Nt.Exp}
  +most = {Rt.Sub(Rt.Sub(Rt.N(64n), Nt.Exp.load{Watch.at(959n), 0n}), Rt.N(n)) : Nt.Exp}
  Nt.Exp.if{Nt.Test.lt{}, most, all, most, all}

# Rt.collect of n words, which also keeps the frames that the machine watches, and says how many there are and where they are then
def Collect.code(+n: Nat) -> Nt.Ins:
  +t = Rt.L(2n+n)
  +m = Rt.L(3n+n)
  +r = Rt.L(4n+n)
  +q = Rt.L(6n+n)
  Nt.Ins.let{Watch.at(1n), Nt.Ins.let{Watch.most(n), Nt.Ins.store{Watch.at(0n), 0n, m, Nt.Ins.call{Rt.Rt.reserve(), [Rt.Add(Rt.N(n), m)],
    Rt.If1(Nt.Test.none{}, r, Rt.Ret(Nt.Status.memory()), Rt.Ins.save(n, r, 0n, Nt.Ins.call{Rt.Rt.copy(), [t, Rt.Plus(r, Rt.N(n)), m],
      Nt.Ins.call{Rt.Rt.tidy(), [r, Rt.Add(Rt.N(n), m), Rt.L(n), Rt.Reg(Nt.Reg.full())], Rt.If1(Nt.Test.none{}, q, Rt.Ret(Nt.Status.memory()),
        Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(q, Rt.N(n)), t, m], Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, q, 0n)}})}}))}}}}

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

# the words from x to the end of the old space, without the gaps
def Exp.held(x: Nt.Exp) -> Nt.Exp:
  Rt.Sub(Rt.Span(x, Rt.Reg(Nt.Reg.top())), Nt.Exp.reg{Reg.gaps()})

# Rt.gather, which asks for no room for the gaps
def Gather.code(+y: Rt.Layout) -> Nt.Ins:
  +top = {Rt.Reg(Nt.Reg.top()) : Nt.Exp}
  +old = {Nt.Exp.reg{Reg.old()} : Nt.Exp}
  +start = {Nt.Exp.reg{Reg.start()} : Nt.Exp}
  +room = {Rt.Go(Rt.Rt.room(), [Rt.L(0n), Rt.L(2n)]) : Nt.Ins}
  +major = Rt.Go(Rt.Rt.major(), [Rt.L(0n), Rt.L(1n), Rt.L(2n)])
  Nt.Ins.let{Rt.Reg(Nt.Reg.from()), Nt.Ins.let{Rt.Reg(Nt.Reg.to()),
    Nt.Ins.set{Nt.Reg.from(), start, Nt.Ins.set{Nt.Reg.to(), Rt.Reg(Nt.Reg.hp()),
      Nt.Ins.call{Rt.Rt.scan(), [Rt.L(0n)], Nt.Ins.set{Nt.Reg.hp(), start, Nt.Ins.set{Nt.Reg.from(), Rt.L(4n), Nt.Ins.set{Nt.Reg.to(), Rt.L(5n),
        Rt.Lt(top, Rt.L(3n), room,
          Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(top, Exp.held(old)), Rt.Add(Rt.Add(Rt.L(2n), Rt.L(2n)), Rt.N(Rt.Layout.again(y))))],
            Rt.If1(Nt.Test.none{}, Rt.L(7n), Nt.Ins.set{Nt.Reg.from(), old, major}, Rt.Lt(top, Rt.L(5n), room, major))})}}}}}}}}

# Rt.major, which asks for no room for the gaps, and leaves none. When only the young part of the old space moves, it goes back to where it was. When all of it moves, it goes to
# Reg.slide, which in a stop is another place than where it starts, as a nursery comes before it. Reg.from says where it went before Reg.old changes
def Major.code(+y: Rt.Layout) -> Nt.Ins:
  +top = {Rt.Reg(Nt.Reg.top()) : Nt.Exp}
  +old = {Nt.Exp.reg{Reg.old()} : Nt.Exp}
  +from = {Rt.Reg(Nt.Reg.from()) : Nt.Exp}
  +to = {Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), old, Nt.Exp.reg{Reg.slide()}, Rt.L(4n)} : Nt.Exp}
  +slack = Rt.N(Rt.Layout.slack(y))
  +u = Rt.L(9n)
  +h = {Rt.Op1(Nt.Op.half{}, Rt.Span(old, top)) : Nt.Exp}
  +wide = Rt.Plus(Rt.Plus(top, Rt.Add(u, u)), Nt.Exp.if{Nt.Test.lt{}, slack, h, h, slack})
  Nt.Ins.let{top, Nt.Ins.let{from,
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Exp.held(Rt.L(4n)))], Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Ret(Nt.Wd.none{}),
      Nt.Ins.call{Rt.Rt.copy(), [Rt.L(0n), Rt.L(3n), Rt.L(1n)], Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Rt.L(3n), Rt.L(1n)), Nt.Ins.set{Nt.Reg.to(), Rt.L(3n), Nt.Ins.set{Reg.gaps(), Rt.N(0n),
        Nt.Ins.call{Rt.Rt.scan(), [Rt.L(3n)], Nt.Ins.call{Rt.Rt.slide(), [Rt.L(3n), to],
          Nt.Ins.let{Rt.Span(Rt.L(3n), top), Nt.Ins.set{Nt.Reg.top(), Rt.Plus(to, u), Nt.Ins.set{Nt.Reg.from(), to,
            Nt.Ins.set{Nt.Reg.full(), Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), old, Rt.Plus(Rt.Plus(top, Rt.Op1(Nt.Op.half{}, u)), slack), Rt.Reg(Nt.Reg.full())},
              Nt.Ins.set{Reg.old(), Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), old, from, old}, Nt.Ins.set{Nt.Reg.to(), wide, Rt.Go(Rt.Rt.room(), [from, Rt.L(2n)])}}}}}}}}}}}})}}}

# Rt.room, for the nursery of this lane, which may start past its end, in the spare words
def Room.code(+y: Rt.Layout) -> Nt.Ins:
  Rt.Lt(Nt.Exp.reg{Reg.lim()}, Rt.Plus(Nt.Exp.reg{Reg.start()}, Rt.L(1n)),
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.L(1n)), Rt.N(Rt.Layout.spare(y)))], Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.none{}),
      Nt.Ins.set{Nt.Reg.hp(), Rt.Reg(Nt.Reg.top()), Nt.Ins.set{Nt.Reg.lim(), Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.L(1n)), Nt.Ins.ret{Rt.L(0n)}}})},
    Nt.Ins.ret{Rt.L(0n)})

# the function that goes on, from a checkpoint, in a function of n words
def Back.fn(n: Nat) -> Nat:
  Nat.add(4100n, n)

# q, f: go on with the function f of the n words that are at q
def Funs.back(n: Nat, +i: Nat) -> List<&2, Nt.Fun>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Nt.Fun{Nt.Fn.rt{Back.fn(i)}, 2n, Nt.Ins.goto{Rt.L(1n), Rt.Exp.loads(i, Rt.L(0n), 0n)}}, Funs.back(p, 1n+i)}

# the function u of the runtime, with its places in registers
def Code.of(u: Nat, c: Nt.Ins, +y: Rt.Layout) -> Nt.Ins:
  match u:
    case 12n:
      Slide.code()
    case 15n:
      Gather.code(y)
    case 16n:
      Room.code(y)
    case 17n:
      Major.code(y)
    case _:
      Ins.at(c, y)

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
      Fun.collect(Is.collect(u, n), n, Code.of(u, c, y), Nt.Fn.rt{u})
    case Nt.Fun{f0, n, c}:
      Nt.Fun{f0, n, Ins.at(c, y)}

def Funs.of(fs: List<&2, Nt.Fun>, +y: Rt.Layout) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fun.of(f, y), Funs.of(rest, y)}

def Runtime.funs(+y: Rt.Layout) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, Funs.of(Rt.Runtime.funs.of(y), y), Funs.back(41n, 0n))

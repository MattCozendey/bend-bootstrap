import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Select/impl.bend as Sl

# Runtime
# =======
#
# The functions that every program has: the collector, what the code of a
# program calls, and the two functions that the host calls. The comment above
# each one names its words, the local 0 first.
#
# The memory, in words: the result of a turn (the word 0), the bottom frame
# (2, 3), the fields that find gives (from 8 on); the nursery, where new cells
# go; the old space, which ends at top. A collection moves the cells of the
# nursery that the program still needs to the end of the old space. When the
# old space is full, it then moves the cells of the old space above it, and
# slides them down. A function that needs more room than the nursery has gets
# it at the end of the old space, which the room is a part of from then on.
#
# Past the room there are always Room.spare() words, for the pairs that
# Rt.split makes when find looks for the fields of a constructor.

# Places
# ------

def Nursery.start() -> Nat:
  U32.to_nat(1024)

def Nursery.words() -> Nat:
  U32.to_nat(131072)

def Room.spare() -> Nat:
  64n

# where find puts the fields of a constructor
def Case.fields() -> Nat:
  8n

def Old.start() -> Nat:
  Nat.add(Nursery.start(), Nursery.words())

def Nursery.lim() -> Nat:
  Nat.sub(Old.start(), Room.spare())

# how many words the old space may grow by, past half of what it holds, before
# a collection moves it
def Old.slack() -> Nat:
  U32.to_nat(262144)

# the pages that the memory grows by, and those that it starts with
def Grow.pages() -> Nat:
  16n

def Start.pages() -> Nat:
  17n

# Code
# ----

def L(i: Nat) -> Nt.Exp:
  Nt.Exp.loc{i}

def W(w: Nt.Wd) -> Nt.Exp:
  Nt.Exp.imm{w}

def N(n: Nat) -> Nt.Exp:
  Nt.Exp.imm{Nt.Wd.num{n}}

def A(a: Nat) -> Nt.Exp:
  Nt.Exp.imm{Nt.Wd.adr{a}}

def Lab(k: List<&2, Word(8n)>) -> Nt.Exp:
  Nt.Exp.imm{Nt.Wd.lab{k}}

def Op1(o: Nt.Op, x: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{o, x, Sl.Exp.any()}

def Plus(x: Nt.Exp, n: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.plus{}, x, n}

def Sub(x: Nt.Exp, n: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.sub{}, x, n}

# how many words there are from the address x to the address y
def Span(x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.span{}, y, x}

def Reg(i: Nat) -> Nt.Exp:
  Nt.Exp.reg{i}

# whether the word x passes the test o
def If1(o: Nt.Test, x: Nt.Exp, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{o, x, Sl.Exp.any(), h, m}

def Eq(x: Nt.Exp, y: Nt.Exp, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.eq{}, x, y, h, m}

def Lt(x: Nt.Exp, y: Nt.Exp, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.lt{}, x, y, h, m}

def Ret(w: Nt.Wd) -> Nt.Ins:
  Nt.Ins.ret{Nt.Exp.imm{w}}

def Go(u: Nat, es: List<&2, Nt.Exp>) -> Nt.Ins:
  Nt.Ins.jump{Nt.Fn.rt{u}, es}

# the function u of n words
def Def(u: Nat, n: Nat, c: Nt.Ins) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{u}, n, c}

# Numbers
# -------
#
# Those below 8 are in Select.

def Rt.ensure() -> Nat:
  8n

def Rt.copy() -> Nat:
  9n

def Rt.move() -> Nat:
  10n

def Rt.scan() -> Nat:
  11n

def Rt.slide() -> Nat:
  12n

def Rt.reserve() -> Nat:
  13n

def Rt.reserve.from() -> Nat:
  14n

def Rt.gather() -> Nat:
  15n

def Rt.room() -> Nat:
  16n

def Rt.major() -> Nat:
  17n

def Rt.find() -> Nat:
  18n

def Rt.fields() -> Nat:
  19n

def Rt.chain() -> Nat:
  20n

# call a function with an argument, whose label comes first; t: when it is
# live, it is unevaluated
def Rt.call(t: Bool) -> Nat:
  match t:
    case False{}:
      21n
    case True{}:
      22n

def Rt.alloc() -> Nat:
  23n

def Rt.run() -> Nat:
  24n

def Rt.input() -> Nat:
  25n

def Rt.turn() -> Nat:
  26n

def Rt.output() -> Nat:
  27n

def Rt.byte() -> Nat:
  28n

def Rt.bits() -> Nat:
  29n

def Rt.bit() -> Nat:
  30n

# Rt.case, but for pairs of the quantity Q1 only
def Rt.strict() -> Nat:
  31n

# Frame.codes, from here on
def Rt.frames() -> Nat:
  32n

# the frame that has evaluated nothing of a pair of the quantity Q1 or Q2, and
# the one that has the dead component of a pair
def Rt.pair(is_two: Bool) -> Nat:
  match is_two:
    case False{}:
      33n
    case True{}:
      35n

def Rt.pair.dead() -> Nat:
  36n

def Rt.apply.rest(t: Bool) -> Nat:
  match t:
    case False{}:
      37n
    case True{}:
      38n

def Rt.app() -> Nat:
  39n

# the last function of Rt.collect
def Rt.last() -> Nat:
  Sl.Rt.collect(24n)

# the function that starts the program
def Rt.start() -> Nat:
  2n+Rt.last()

# The collector
# -------------

# e: make the memory reach the address e
def Fun.ensure() -> Nt.Fun:
  Def(Rt.ensure(), 1n, Lt(Reg(Nt.Reg.end()), L(0n),
    Nt.Ins.grow{N(Grow.pages()), If1(Nt.Test.none{}, L(1n), Ret(Nt.Wd.none{}),
      Nt.Ins.set{Nt.Reg.end(), Plus(Reg(Nt.Reg.end()), N(Nat.mul(Grow.pages(), Nt.Page.words()))), Go(Rt.ensure(), [L(0n)])})},
    Ret(Nt.Wd.num{0n})))

# a, b, n: copy n words from a to b
def Fun.copy() -> Nt.Fun:
  Def(Rt.copy(), 3n, Eq(L(2n), N(0n), Ret(Nt.Wd.num{0n}),
    Nt.Ins.store{L(1n), 0n, Nt.Exp.load{L(0n), 0n}, Go(Rt.copy(), [Plus(L(0n), N(1n)), Plus(L(1n), N(1n)), Sub(L(2n), N(1n))])}))

# w: the pointer w, once its cell has moved to the end of the old space
def Fun.move() -> Nt.Fun:
  Def(Rt.move(), 1n, Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, If1(Nt.Test.fwd{}, L(1n),
    Nt.Ins.ret{Nt.Exp.op{Nt.Op.move{}, L(0n), Op1(Nt.Op.adr{}, L(1n))}},
    Nt.Ins.let{Nt.Exp.op{Nt.Op.size{}, L(1n), L(0n)}, Nt.Ins.let{Reg(Nt.Reg.top()),
      Nt.Ins.set{Nt.Reg.top(), Plus(L(3n), L(2n)), Nt.Ins.store{L(3n), 0n, L(1n),
        Nt.Ins.call{Rt.copy(), [Plus(Op1(Nt.Op.adr{}, L(0n)), N(1n)), Plus(L(3n), N(1n)), Sub(L(2n), N(1n))],
          Nt.Ins.store{L(0n), 0n, Op1(Nt.Op.fwd{}, L(3n)), Nt.Ins.ret{Nt.Exp.op{Nt.Op.move{}, L(0n), L(3n)}}}}}}}})})

# i: move the cells that the words from i to the end of the old space point to
def Fun.scan() -> Nt.Fun:
  +next = Go(Rt.scan(), [Plus(L(0n), N(1n))])
  Def(Rt.scan(), 1n, Lt(L(0n), Reg(Nt.Reg.top()),
    Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, If1(Nt.Test.ptr{}, L(1n),
      Nt.Ins.let{Op1(Nt.Op.adr{}, L(1n)), Lt(L(2n), Reg(Nt.Reg.from()), next, Lt(L(2n), Reg(Nt.Reg.to()),
        Nt.Ins.call{Rt.move(), [L(1n)], Nt.Ins.store{L(0n), 0n, L(3n), next}},
        next))},
      next)},
    Ret(Nt.Wd.num{0n})))

# i, j: move the words from i to the end of the old space down to j, with the
# pointers to them
def Fun.slide() -> Nt.Fun:
  +next = Go(Rt.slide(), [Plus(L(0n), N(1n)), Plus(L(1n), N(1n))])
  Def(Rt.slide(), 2n, Lt(L(0n), Reg(Nt.Reg.top()),
    Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, If1(Nt.Test.ptr{}, L(2n),
      Lt(Op1(Nt.Op.adr{}, L(2n)), Reg(Nt.Reg.to()), Nt.Ins.store{L(1n), 0n, L(2n), next},
        Nt.Ins.store{L(1n), 0n, Nt.Exp.op{Nt.Op.move{}, L(2n), Nt.Exp.op{Nt.Op.minus{}, Op1(Nt.Op.adr{}, L(2n)), Span(L(1n), L(0n))}}, next}),
      Nt.Ins.store{L(1n), 0n, L(2n), next})},
    Ret(Nt.Wd.num{0n})))

# n: start a collection; gives the address of n words at the end of the old
# space
def Fun.reserve() -> Nt.Fun:
  Def(Rt.reserve(), 1n, Eq(Reg(Nt.Reg.lim()), A(Nursery.lim()), Go(Rt.reserve.from(), [L(0n)]),
    Nt.Ins.set{Nt.Reg.top(), Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), A(Nursery.start()), Nt.Ins.set{Nt.Reg.lim(), A(Nursery.lim()),
      Go(Rt.reserve.from(), [L(0n)])}}}))

def Fun.reserve.from() -> Nt.Fun:
  Def(Rt.reserve.from(), 1n, Nt.Ins.let{Reg(Nt.Reg.top()), Nt.Ins.let{Plus(L(1n), L(0n)),
    Nt.Ins.call{Rt.ensure(), [Plus(L(2n), Span(A(Nursery.start()), Reg(Nt.Reg.hp())))],
      If1(Nt.Test.none{}, L(3n), Ret(Nt.Wd.none{}), Nt.Ins.set{Nt.Reg.top(), L(2n), Nt.Ins.ret{L(1n)}})}}})

# r, n, m: collect, with the n words from r on; then there is room for m words.
# Gives where the n words are
def Fun.gather() -> Nt.Fun:
  Def(Rt.gather(), 3n, Nt.Ins.set{Nt.Reg.from(), A(Nursery.start()), Nt.Ins.set{Nt.Reg.to(), Reg(Nt.Reg.hp()),
    Nt.Ins.call{Rt.scan(), [L(0n)], Nt.Ins.set{Nt.Reg.hp(), A(Nursery.start()),
      Lt(Reg(Nt.Reg.top()), Reg(Nt.Reg.full()), Go(Rt.room(), [L(0n), L(2n)]), Go(Rt.major(), [L(0n), L(1n), L(2n)]))}}}})

# r, m: make room for m words; gives r
def Fun.room() -> Nt.Fun:
  Def(Rt.room(), 2n, Lt(N(Nat.sub(Nursery.words(), Room.spare())), L(1n),
    Nt.Ins.call{Rt.ensure(), [Plus(Plus(Reg(Nt.Reg.top()), L(1n)), N(Room.spare()))], If1(Nt.Test.none{}, L(2n), Ret(Nt.Wd.none{}),
      Nt.Ins.set{Nt.Reg.hp(), Reg(Nt.Reg.top()), Nt.Ins.set{Nt.Reg.lim(), Plus(Reg(Nt.Reg.top()), L(1n)), Nt.Ins.ret{L(0n)}}})},
    Nt.Ins.ret{L(0n)}))

# r, n, m: the same as gather, for the cells of the old space
def Fun.major() -> Nt.Fun:
  Def(Rt.major(), 3n, Nt.Ins.let{Reg(Nt.Reg.top()),
    Nt.Ins.call{Rt.ensure(), [Plus(Plus(L(3n), L(1n)), Span(A(Old.start()), L(3n)))], If1(Nt.Test.none{}, L(4n), Ret(Nt.Wd.none{}),
      Nt.Ins.call{Rt.copy(), [L(0n), L(3n), L(1n)], Nt.Ins.set{Nt.Reg.top(), Plus(L(3n), L(1n)),
        Nt.Ins.set{Nt.Reg.from(), A(Old.start()), Nt.Ins.set{Nt.Reg.to(), L(3n),
          Nt.Ins.call{Rt.scan(), [L(3n)], Nt.Ins.call{Rt.slide(), [L(3n), A(Old.start())],
            Nt.Ins.let{Span(L(3n), Reg(Nt.Reg.top())), Nt.Ins.set{Nt.Reg.top(), Plus(A(Old.start()), L(8n)),
              Nt.Ins.set{Nt.Reg.full(), Plus(Plus(Plus(A(Old.start()), L(8n)), Op1(Nt.Op.half{}, L(8n))), N(Old.slack())),
                Go(Rt.room(), [A(Old.start()), L(2n)])}}}}}}}}})}})

# store the locals from i on, n of them, in the words of the cell a
def Ins.save(n: Nat, +a: Nt.Exp, +i: Nat, c: Nt.Ins) -> Nt.Ins:
  match n:
    case 0n:
      c
    case 1n+p:
      Nt.Ins.store{a, i, L(i), Ins.save(p, a, 1n+i, c)}

def Exp.loads(n: Nat, +a: Nt.Exp, +i: Nat) -> List<&2, Nt.Exp>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Nt.Exp.load{a, i}, Exp.loads(p, a, 1n+i)}

# n words, m, f: make room for m words, then go on with the function f of the n
# words
def Fun.collect(+n: Nat) -> Nt.Fun:
  Def(Sl.Rt.collect(n), 2n+n, Nt.Ins.call{Rt.reserve(), [N(n)], If1(Nt.Test.none{}, L(2n+n), Ret(Sl.Status.memory()),
    Ins.save(n, L(2n+n), 0n, Nt.Ins.call{Rt.gather(), [L(2n+n), N(n), L(n)], If1(Nt.Test.none{}, L(3n+n), Ret(Sl.Status.memory()),
      Nt.Ins.goto{L(1n+n), Exp.loads(n, L(3n+n), 0n)})}))})

def Funs.collect(n: Nat, +i: Nat) -> List<&2, Nt.Fun>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Fun.collect(i), Funs.collect(p, 1n+i)}

# Constructors and pairs
# ----------------------

# whether x is a pair of a live first component, which has the quantity Q1
# when the number s is not 0
def Live(+x: Nt.Exp, s: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  If1(Nt.Test.pair{Bk.Quan.Q1{}}, x, h, If1(Nt.Test.pair{Bk.Quan.Q2{}}, x, Eq(s, N(0n), h, m), m))

# the constructor of the label l with n fields, which are at Case.fields()
def Exp.ctor(l: Nt.Exp, n: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.build{}, l, n}

# w, l, n: the constructor that w is, a word that is none. When it has the
# label l and n fields, they are at Case.fields(); with other fields, or when w
# is no constructor at all: the constructor of l with another number of them;
# with another label: none
def Case.with(u: Nat, s: Nat) -> Nt.Fun:
  Def(u, 3n, Nt.Ins.let{Reg(Nt.Reg.hp()), Nt.Ins.call{Rt.find(), [L(0n), L(1n), L(2n), N(s)],
    Nt.Ins.set{Nt.Reg.hp(), L(3n), Nt.Ins.ret{L(4n)}}}})

# what find gives when w has no such fields
def Ret.odd(+l: Nt.Exp, n: Nt.Exp) -> Nt.Ins:
  Eq(n, N(0n), Nt.Ins.ret{Exp.ctor(l, N(1n))}, Nt.Ins.ret{Exp.ctor(l, N(0n))})

# w, l, n, s: the same; s as in Live
def Fun.find() -> Nt.Fun:
  Def(Rt.find(), 4n, Live(L(0n), L(3n),
    Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, If1(Nt.Test.is_lab{}, L(4n),
      Nt.Ins.if{Nt.Test.same{}, L(4n), L(1n),
        Go(Rt.fields(), [Nt.Exp.load{L(0n), 1n}, A(Case.fields()), L(2n), L(1n), L(2n), L(3n)]), Ret(Nt.Wd.none{})},
      Ret.odd(L(1n), L(2n)))},
    Ret.odd(L(1n), L(2n))))

# t, a, i, l, n, s: put the last i of the n fields, the list of pairs t, from a
# on; then as find
def Fun.fields() -> Nt.Fun:
  Def(Rt.fields(), 6n, Eq(L(2n), N(0n),
    If1(Nt.Test.lab{Pg.Program.name.unit()}, L(0n),
      Eq(L(4n), N(0n), Nt.Ins.ret{Exp.ctor(L(3n), N(0n))}, Nt.Ins.ret{Nt.Exp.op{Nt.Op.move{}, Exp.ctor(L(3n), L(4n)), A(Case.fields())}}),
      Ret.odd(L(3n), L(4n))),
    Live(L(0n), L(5n),
      Nt.Ins.store{L(1n), 0n, Nt.Exp.load{L(0n), 0n},
        Go(Rt.fields(), [Nt.Exp.load{L(0n), 1n}, Plus(L(1n), N(1n)), Sub(L(2n), N(1n)), L(3n), L(4n), L(5n)])},
      If1(Nt.Test.is_ctor{}, L(0n),
        Nt.Ins.call{Sl.Rt.split(), [L(0n)], Go(Rt.fields(), [L(6n), L(1n), L(2n), L(3n), L(4n), L(5n)])},
        Ret.odd(L(3n), L(4n))))))

def Two(a: Nt.Exp, b: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, [a, b], c}

# the constructor k with no fields, as a pair
def Two.label(k: List<&2, Word(8n)>) -> Nt.Ins:
  Two(Lab(k), Lab(Pg.Program.name.unit()), Nt.Ins.ret{L(1n)})

# w: the pair that the constructor w is; none when w is no constructor
def Fun.split() -> Nt.Fun:
  +unit = Lab(Pg.Program.name.unit())
  +succ = Nt.Name.succ()
  +wcon = Pg.Program.name.wcon()
  +u32 = Nt.Name.u32()
  Def(Sl.Rt.split(), 1n, If1(Nt.Test.is_ctor{}, L(0n),
    If1(Nt.Test.ptr{}, L(0n),
      Go(Rt.chain(), [Op1(Nt.Op.adr{}, L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{L(0n), 0n}, L(0n)}, L(0n), unit]),
      If1(Nt.Test.ctor{succ}, L(0n),
        Two(Nt.Exp.field{succ, L(0n), 0n}, unit, Two(Lab(succ), L(1n), Nt.Ins.ret{L(2n)})),
        If1(Nt.Test.ctor{wcon}, L(0n),
          Two(Nt.Exp.field{wcon, L(0n), 1n}, unit, Two(Nt.Exp.field{wcon, L(0n), 0n}, L(1n), Two(Lab(wcon), L(2n), Nt.Ins.ret{L(3n)}))),
          If1(Nt.Test.ctor{u32}, L(0n),
            Two(Nt.Exp.field{u32, L(0n), 0n}, unit, Two(Lab(u32), L(1n), Nt.Ins.ret{L(2n)})),
            If1(Nt.Test.ctor{Nt.Name.zero()}, L(0n), Two.label(Nt.Name.zero()),
              If1(Nt.Test.ctor{Pg.Program.name.wnil()}, L(0n), Two.label(Pg.Program.name.wnil()),
                Two(Op1(Nt.Op.label{}, L(0n)), unit, Nt.Ins.ret{L(1n)}))))))),
    Ret(Nt.Wd.none{})))

# a, i, w, t: the pairs of the label of w, of its first i fields, which are at
# a, and t
def Fun.chain() -> Nt.Fun:
  Def(Rt.chain(), 4n, Eq(L(1n), N(0n),
    Two(Op1(Nt.Op.label{}, L(2n)), L(3n), Nt.Ins.ret{L(4n)}),
    Nt.Ins.let{Sub(L(1n), N(1n)), Two(Nt.Exp.load{Plus(L(0n), L(4n)), 0n}, L(3n), Go(Rt.chain(), [L(0n), L(4n), L(2n), L(5n)]))}))

# Quantities
# ----------

def Quans() -> List<&2, Bk.Quan>:
  [Bk.Quan.Q0{}, Bk.Quan.Q1{}, Bk.Quan.Q2{}]

# the meet of the quantity p and the label at the local 1
def Min.with(+p: Bk.Quan, qs: List<&2, Bk.Quan>) -> Nt.Ins:
  match qs:
    case Nil{}:
      Ret(Nt.Wd.none{})
    case Con{+q, rest}:
      If1(Nt.Test.lab{El.Quan.name(q)}, L(1n), Ret(Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))}), Min.with(p, rest))

def Min.of(ps: List<&2, Bk.Quan>) -> Nt.Ins:
  match ps:
    case Nil{}:
      Ret(Nt.Wd.none{})
    case Con{+p, rest}:
      If1(Nt.Test.lab{El.Quan.name(p)}, L(0n), Min.with(p, Quans()), Min.of(rest))

# a, b: the label that a and b meet at, or none
def Fun.min() -> Nt.Fun:
  Def(Sl.Rt.min(), 2n, Min.of(Quans()))

# Calls
# -----

# the function u of n words, which takes m words for cells
def Main(u: Nat, n: Nat, m: Nat, c: Nt.Ins) -> Nt.Fun:
  Sl.Fun.of(m, Nt.Fn.rt{u}, n, c)

# a frame of the function u, which holds the word e
def Frame(u: Nat, k: Nt.Exp, e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.frame{}, [W(Nt.Wd.hdr{3n, Nt.Fn.rt{u}}), k, e], c}

# w, k: give the value of the unevaluated w to the frame k
def Fun.eval() -> Nt.Fun:
  +p = L(2n)
  Main(Sl.Rt.eval(), 2n, Nat.add(3n, Sl.Split.room()), If1(Nt.Test.data{}, L(0n), Sl.Ins.give(L(0n), L(1n)),
    If1(Nt.Test.exp{}, L(0n), Nt.Ins.goto{Sl.Exp.code(L(0n)), [L(0n), L(1n)]},
      Sl.Ins.pair(L(0n), If1(Nt.Test.pair{Bk.Quan.Q0{}}, p, Frame(Rt.pair.dead(), L(1n), Nt.Exp.load{p, 0n}, Go(Sl.Rt.eval(), [Nt.Exp.load{p, 1n}, L(3n)])),
        If1(Nt.Test.pair{Bk.Quan.Q1{}}, p, Frame(Rt.pair(False{}), L(1n), Nt.Exp.load{p, 1n}, Go(Sl.Rt.eval(), [Nt.Exp.load{p, 0n}, L(3n)])),
          If1(Nt.Test.pair{Bk.Quan.Q2{}}, p, Frame(Rt.pair(True{}), L(1n), Nt.Exp.load{p, 1n}, Go(Sl.Rt.eval(), [Nt.Exp.load{p, 0n}, L(3n)])),
            Sl.Ins.give(L(0n), L(1n)))))))))

# f, p, k: call f with the list p of its arguments, for the frame k
def Fun.apply(+t: Bool) -> Nt.Fun:
  Main(Sl.Rt.apply(t), 3n, 3n, If1(Nt.Test.nil{}, L(1n), Sl.Ins.give(L(0n), L(2n)),
    Nt.Ins.let{Nt.Exp.load{L(1n), 0n}, Nt.Ins.let{Nt.Exp.load{L(1n), 1n}, Nt.Ins.let{Nt.Exp.load{L(4n), 0n}, Nt.Ins.let{Nt.Exp.load{L(4n), 1n},
      If1(Nt.Test.nil{}, L(6n), Go(Rt.call(t), [L(3n), L(0n), L(5n), L(2n)]),
        Frame(Rt.apply.rest(t), L(2n), L(6n), Go(Rt.call(t), [L(3n), L(0n), L(5n), L(7n)])))}}}}))

def Call.live(t: Bool) -> Nt.Ins:
  match t:
    case False{}:
      Sl.Ins.app(False{}, L(1n), L(2n), L(3n))
    case True{}:
      Frame(Rt.app(), L(3n), L(1n), Sl.Ins.eval(L(2n), L(4n)))

# q, f, x, k: call f with x, which is dead when q is Q0
def Fun.call(+t: Bool) -> Nt.Fun:
  Main(Rt.call(t), 4n, 3n, If1(Nt.Test.lab{Cd.Name.quan(True{})}, L(0n), Sl.Ins.app(True{}, L(1n), L(2n), L(3n)), Call.live(t)))

def Fun.stuck() -> Nt.Fun:
  Def(Sl.Rt.stuck(), 2n, Sl.Ins.stuck())

# c with a frame of the code f, which holds one value
def Frame.code(f: Cd.Code, c: Cd.Code) -> Cd.Code:
  Cd.Code.push{f, [Cd.Atom.loc{0n}], c}

# the codes of the frames that the functions above make, as frames of one code
def Frame.codes() -> Cd.Code:
  Frame.code(Cd.Code.pair_a(Bk.Quan.Q1{}), Frame.code(Cd.Code.pair_a(Bk.Quan.Q2{}), Frame.code(Cd.Code.pair_b(Bk.Quan.Q0{}),
    Frame.code(Cd.Code.apply{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, Frame.code(Cd.Code.apply{True{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}},
      Frame.code(Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Code.stuck{}))))))

def Gen.funs(g: Sl.Gen) -> List<&2, Nt.Fun>:
  match g:
    case Sl.Gen{_, _, fs, _}:
      Sl.Funs.rev(fs, Nil{})

def Funs.frames() -> List<&2, Nt.Fun>:
  Gen.funs(Sl.Code.gen(Frame.codes(), Nm.Trie.empty{}, Sl.Home.rt{}, [L(0n)], L(1n), 2n, Nil{}, Rt.frames()))

# The host
# --------
#
# A turn: the host calls Rt.alloc, puts its bytes there and calls Rt.run,
# which gives the status, and the bytes of the program at the word 0.

def Bottom.frame() -> Nat:
  2n

# the most bytes that the host may give
def Input.limit() -> Nat:
  U32.to_nat(134217727)

# n: the address of room for n bytes, and past it for the list of them; none
# when there is no more memory
def Fun.alloc() -> Nt.Fun:
  Def(Rt.alloc(), 1n, Lt(N(Input.limit()), L(0n), Ret(Nt.Wd.none{}), Nt.Ins.let{Op1(Nt.Op.words{}, L(0n)),
    Nt.Ins.call{Rt.reserve(), [N(1n)], If1(Nt.Test.none{}, L(2n), Ret(Nt.Wd.none{}), Nt.Ins.store{L(2n), 0n, Reg(Nt.Reg.next()),
      Nt.Ins.call{Rt.gather(), [L(2n), N(1n), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, L(0n), L(0n)}, L(1n)}],
        If1(Nt.Test.none{}, L(3n), Ret(Nt.Wd.none{}), Nt.Ins.set{Nt.Reg.next(), Nt.Exp.load{L(3n), 0n},
          Nt.Ins.let{Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Plus(L(4n), L(1n)), Nt.Ins.ret{L(4n)}}}})}})}}))

# p, n: a turn with the n bytes at p
def Fun.run() -> Nt.Fun:
  +k = A(Bottom.frame())
  Def(Rt.run(), 2n, Nt.Ins.store{k, 0n, W(Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}), Nt.Ins.store{k, 1n, W(Nt.Wd.none{}),
    Go(Rt.input(), [L(0n), L(1n), W(Nt.Wd.ctor{Pg.Program.name.nil()})])}})

# p, n, xs: a turn with the n bytes at p, then the list xs
def Fun.input() -> Nt.Fun:
  Def(Rt.input(), 3n, Eq(L(1n), N(0n), Go(Rt.turn(), [L(2n)]),
    Nt.Ins.let{Sub(L(1n), N(1n)), Nt.Ins.cell{Nt.Cell.ctor{Pg.Program.name.con(), 2n}, [Nt.Exp.byte{L(0n), L(3n)}, L(2n)],
      Go(Rt.input(), [L(0n), L(3n), L(4n)])}}))

# xs: a turn with the list xs
def Fun.turn() -> Nt.Fun:
  +k = W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Bottom.frame()})
  Def(Rt.turn(), 1n, If1(Nt.Test.nil{}, Reg(Nt.Reg.next()), Go(Rt.start(), [L(0n), k]),
    Sl.Ins.app(False{}, Reg(Nt.Reg.next()), L(0n), k)))

# bind the constructor k with n fields that e is, with the quantity Q1 all along
def Ctor(+e: Nt.Exp, k: List<&2, Word(8n)>, n: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.strict(), [e, Lab(k), N(n)], c}

# whether e is the constructor k with n fields
def If.ctor(+k: List<&2, Word(8n)>, n: Nat, +e: Nt.Exp, h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  If1(Nt.Test.ctor{k}, e, If1(Nt.Test.count{k, n}, e, h, m), m)

# where the bytes of the program go
def Exp.free() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Reg(Nt.Reg.lim()), A(Nursery.lim()), Reg(Nt.Reg.top()), Reg(Nt.Reg.hp())}

# v, the bottom frame: end the turn with the value v
def Fun.done() -> Nt.Fun:
  +ask = Sn.Session.name.do()
  Def(Sl.Rt.done(), 2n, Ctor(L(0n), ask, 2n, If.ctor(ask, 2n, L(2n),
    Nt.Ins.let{Nt.Exp.field{ask, L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{ask, L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), L(4n),
      Go(Rt.output(), [L(3n), Exp.free(), N(0n), W(Sl.Status.more())])}}},
    Go(Rt.output(), [L(0n), Exp.free(), N(0n), W(Sl.Status.ok())]))))

# put the byte at the local 7, then go on with the list at the local 6
def Output.put() -> Nt.Ins:
  Nt.Ins.put{L(1n), L(2n), L(7n), Go(Rt.output(), [L(6n), L(1n), Nt.Exp.op{Nt.Op.add{}, L(2n), N(1n)}, L(3n)])}

# v, a, x, st: put the bytes of the list v at a, from the byte x on; then end
# with the status st
def Fun.output() -> Nt.Fun:
  +con = Pg.Program.name.con()
  +nil = Pg.Program.name.nil()
  Def(Rt.output(), 4n, Ctor(L(0n), con, 2n, If.ctor(con, 2n, L(4n),
    Nt.Ins.let{Nt.Exp.field{con, L(4n), 0n}, Nt.Ins.let{Nt.Exp.field{con, L(4n), 1n},
      Nt.Ins.fix{Nt.Test.byte{}, L(5n), Sl.Exp.any(), L(5n), Rt.byte(), [L(5n)], If1(Nt.Test.none{}, L(7n), Sl.Ins.stuck(),
        Nt.Ins.let{Nt.Exp.op{Nt.Op.at{}, L(1n), L(2n)}, Lt(L(8n), Reg(Nt.Reg.end()), Output.put(),
          Nt.Ins.call{Rt.ensure(), [Plus(L(8n), N(1n))], If1(Nt.Test.none{}, L(9n), Ret(Sl.Status.memory()), Output.put())})})}}},
    Ctor(L(0n), nil, 0n, If.ctor(nil, 0n, L(5n),
      Nt.Ins.store{A(0n), 0n, Nt.Exp.op{Nt.Op.slot{}, L(1n), L(2n)}, Nt.Ins.ret{L(3n)}},
      Sl.Ins.stuck())))))

# w: the Word of 8 bits that w is, or none
def Fun.byte() -> Nt.Fun:
  Def(Rt.byte(), 1n, Go(Rt.bits(), [L(0n), W(Nt.Wd.word{0n, WNil{}}), N(8n)]))

# w, b, n: the bits b, then the n bits of w
def Fun.bits() -> Nt.Fun:
  +wnil = Pg.Program.name.wnil()
  +wcon = Pg.Program.name.wcon()
  +no = Ret(Nt.Wd.none{})
  Def(Rt.bits(), 3n, Eq(L(2n), N(0n),
    Ctor(L(0n), wnil, 0n, If.ctor(wnil, 0n, L(3n), Nt.Ins.ret{L(1n)}, no)),
    Ctor(L(0n), wcon, 2n, If.ctor(wcon, 2n, L(3n),
      Nt.Ins.let{Nt.Exp.field{wcon, L(3n), 0n}, Nt.Ins.let{Nt.Exp.field{wcon, L(3n), 1n},
        Nt.Ins.call{Rt.bit(), [L(4n)], If1(Nt.Test.none{}, L(6n), no,
          Go(Rt.bits(), [L(5n), Nt.Exp.op{Nt.Op.snoc{}, L(6n), L(1n)}, Sub(L(2n), N(1n))]))}}},
      no))))

# w: the Bool that w is, or none
def Fun.bit() -> Nt.Fun:
  +yes = Nt.Name.bool(True{})
  +no = Nt.Name.bool(False{})
  Def(Rt.bit(), 1n, Ctor(L(0n), yes, 0n, If.ctor(yes, 0n, L(1n), Ret(Nt.Wd.ctor{yes}),
    Ctor(L(0n), no, 0n, If.ctor(no, 0n, L(2n), Ret(Nt.Wd.ctor{no}), Ret(Nt.Wd.none{}))))))

# All of them
# -----------

def Runtime.funs() -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, [
    Fun.done(), Case.with(Sl.Rt.case(), 0n), Fun.split(), Fun.min(), Fun.eval(), Fun.apply(False{}), Fun.apply(True{}), Fun.stuck(),
    Fun.ensure(), Fun.copy(), Fun.move(), Fun.scan(), Fun.slide(), Fun.reserve(), Fun.reserve.from(), Fun.gather(),
    Fun.room(), Fun.major(), Fun.find(), Fun.fields(), Fun.chain(), Fun.call(False{}), Fun.call(True{}), Fun.alloc(),
    Fun.run(), Fun.input(), Fun.turn(), Fun.output(), Fun.byte(), Fun.bits(), Fun.bit(), Case.with(Rt.strict(), 1n)],
    List.append(&2, Nt.Fun, Funs.frames(), Funs.collect(25n, 0n)))

# the function that starts a program with the code c, whose environment is the
# input; dd: which defs are functions of a dead argument
def Start.of(g: Sl.Gen) -> List<&2, Nt.Fun>:
  match g:
    case Sl.Gen{c, m, fs, u}:
      Sl.Funs.rev(fs, [Sl.Fun.of(m, Nt.Fn.rt{u}, 2n, c)])

def Start.funs(c: Cd.Code, dd: Nm.Trie<Bool>) -> List<&2, Nt.Fun>:
  Start.of(Sl.Code.gen(c, dd, Sl.Home.rt{}, [L(0n)], L(1n), 2n, Nil{}, 1n+Rt.last()))

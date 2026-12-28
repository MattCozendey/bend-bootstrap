import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Select/impl.bend as Sl

# Runtime
# =======
#
# The functions that every program has: the collector, what the code of a
# program calls, and the two functions that the host calls. The comment above
# each one names its words, the local 0 first.
#
# The memory, in words: the result of a turn (the word 0), the bottom frame
# (2, 3), the fields that Rt.strict gives (from 8 on, at most 15), and the last 8
# words before the nursery (1016 to 1023, the bytes 8128 to 8191), which no function
# here reads or writes: a host can save the registers there (Export.save in Module);
# the nursery, where new cells go; the old space, which ends at top. A collection
# moves the cells of the nursery that the program still needs to the end of the old
# space. When the old space is full, it then moves the cells of the old space above
# it, and slides them down. A function that needs more room than the nursery has gets
# it at the end of the old space, which the room is a part of from then on.
#
# Past the room there are always Layout.spare words, for the pairs that
# Rt.split makes when Rt.fields looks for the fields of a constructor.

# Places
# ------

# The numbers of a memory, which the functions below take as a parameter: a proof
# that has a large number in it counts up to it.
type Layout is Data:
  Layout{
    # the first word of the nursery, and how many words it has
    start: U32, nursery: U32,
    # how many words there are past the room for cells
    spare: U32,
    # how many words the old space may grow by, past half of what it holds, before
    # a collection moves it
    slack: U32,
    # the pages that the memory starts with, and the fewest that it grows by
    pages: U32, grow: U32,
    # the most bytes that the host may give
    input: U32}

# those of a module: a nursery of 2 MiB moves 15% fewer words than one of 1 MiB in our
# parser's run on src/main.bend, and a slack of 512 KiB costs no more than one of 8 MiB
def Layout.main() -> Layout:
  Layout{1024, 262144, 64, 65536, 33, 16, 134217727}

def Layout.start(y: Layout) -> Nat:
  match y:
    case Layout{start, _, _, _, _, _, _}:
      U32.to_nat(start)

def Layout.nursery(y: Layout) -> Nat:
  match y:
    case Layout{_, nursery, _, _, _, _, _}:
      U32.to_nat(nursery)

def Layout.spare(y: Layout) -> Nat:
  match y:
    case Layout{_, _, spare, _, _, _, _}:
      U32.to_nat(spare)

def Layout.slack(y: Layout) -> Nat:
  match y:
    case Layout{_, _, _, slack, _, _, _}:
      U32.to_nat(slack)

def Layout.pages(y: Layout) -> Nat:
  match y:
    case Layout{_, _, _, _, pages, _, _}:
      U32.to_nat(pages)

def Layout.grow(y: Layout) -> Nat:
  match y:
    case Layout{_, _, _, _, _, grow, _}:
      U32.to_nat(grow)

# how many pages the first try of a grow asks for. A grow takes the host the same time for any
# number of pages, and V8 also collects its own garbage at every fifth one or so
def Layout.leap(+y: Layout) -> Nat:
  Nat.mul(8n, Layout.grow(y))

def Layout.input(y: Layout) -> Nat:
  match y:
    case Layout{_, _, _, _, _, _, input}:
      U32.to_nat(input)

# the first word of the old space
def Layout.old(+y: Layout) -> Nat:
  Nat.add(Layout.start(y), Layout.nursery(y))

# the end of the room for cells in the nursery
def Layout.lim(+y: Layout) -> Nat:
  Nat.sub(Layout.old(y), Layout.spare(y))

# what a full collection takes besides two copies of the old space: twice the nursery
# and the spare words, and three times the most words of a function
def Layout.again(+y: Layout) -> Nat:
  Nat.add(Nat.mul(2n, Nat.add(Layout.nursery(y), Layout.spare(y))), 126n)

# where Rt.strict puts the fields of a constructor
def Strict.fields() -> Nat:
  8n

# the numbers of a module that the linker needs

def Nursery.start() -> Nat:
  Layout.start(Layout.main())

def Nursery.lim() -> Nat:
  Layout.lim(Layout.main())

def Old.start() -> Nat:
  Layout.old(Layout.main())

def Old.slack() -> Nat:
  Layout.slack(Layout.main())

def Start.pages() -> Nat:
  Layout.pages(Layout.main())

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
# Those below 8, 18, and from 40 on are in Select, and the frames, from 32 on,
# in Flow.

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
  Sl.Rt.output()

def Rt.byte() -> Nat:
  28n

def Rt.bits() -> Nat:
  29n

def Rt.bit() -> Nat:
  30n

# Rt.norm, but for pairs of the quantity Q1 only, and with a constructor that no
# test fits in place of none. Its cell is there until the next call
def Rt.strict() -> Nat:
  31n

# those of arrays, from 72 on; the others are in Select
def Rt.array.old() -> Nat:
  74n

def Rt.array.room() -> Nat:
  76n

def Rt.array.copy() -> Nat:
  77n

def Rt.array.all() -> Nat:
  78n

def Rt.array.seal() -> Nat:
  79n

def Rt.array.join() -> Nat:
  82n

def Rt.array.fill() -> Nat:
  83n

def Rt.array.find() -> Nat:
  84n

def Rt.array.cell() -> Nat:
  85n

def Rt.array.fine() -> Nat:
  86n

def Rt.array.put() -> Nat:
  87n

def Rt.array.move() -> Nat:
  88n

def Rt.array.shape() -> Nat:
  89n

def Rt.array.high() -> Nat:
  90n

def Rt.array.find.gap() -> Nat:
  91n

def Rt.tidy() -> Nat:
  92n

def Rt.tidy.sweep() -> Nat:
  93n

def Rt.tidy.clear() -> Nat:
  94n

def Rt.tidy.scan() -> Nat:
  95n

def Rt.tidy.next() -> Nat:
  96n

def Rt.tidy.live() -> Nat:
  97n

def Rt.tidy.walk() -> Nat:
  98n

def Rt.array.take() -> Nat:
  99n

def Rt.array.log() -> Nat:
  100n

def Rt.tidy.heal() -> Nat:
  101n

def Rt.array.chunk() -> Nat:
  102n

def Rt.follow() -> Nat:
  103n

# the function that starts the program: the first one after those of the runtime
def Rt.start() -> Nat:
  127n

# a, n, i, v, p: the array a with v in place of the element i, in the arrays of the path p
def Rt.tree.down() -> Nat:
  107n

# a, p: the array a in the arrays of the path p
def Rt.tree.up() -> Nat:
  108n

# The collector
# -------------

# n more pages for the memory, and Rt.ensure again; or the code no, when the engine refuses.
# i: the next local
def Grow.by(+n: Nat, +i: Nat, no: Nt.Ins) -> Nt.Ins:
  Nt.Ins.grow{N(n), If1(Nt.Test.none{}, L(i), no,
    Nt.Ins.set{Nt.Reg.end(), Plus(Reg(Nt.Reg.end()), N(Nat.mul(n, Nt.Page.words()))), Go(Rt.ensure(), [L(0n)])})}

# e: make the memory reach the address e
def Fun.ensure(+y: Layout) -> Nt.Fun:
  Def(Rt.ensure(), 1n, Lt(Reg(Nt.Reg.end()), L(0n),
    Grow.by(Layout.leap(y), 1n, Grow.by(Layout.grow(y), 2n, Ret(Nt.Wd.none{}))),
    Ret(Nt.Wd.num{0n})))

# copy the words from i on of the n words at a to b, at most m of them: then do e when there
# are no more, else c
def Copy.words(m: Nat, +i: Nat, +a: Nt.Exp, +b: Nt.Exp, +n: Nt.Exp, +e: Nt.Ins, c: Nt.Ins) -> Nt.Ins:
  match m:
    case 0n:
      c
    case 1n+p:
      Eq(n, N(i), e, Nt.Ins.store{b, i, Nt.Exp.load{a, i}, Copy.words(p, 1n+i, a, b, n, e, c)})

# a, b, n: copy n words from a to b
def Fun.copy() -> Nt.Fun:
  Def(Rt.copy(), 3n, Copy.words(4n, 0n, L(0n), L(1n), L(2n), Ret(Nt.Wd.num{0n}), Go(Rt.copy(), [Plus(L(0n), N(4n)), Plus(L(1n), N(4n)), Sub(L(2n), N(4n))])))

# w: the pointer w, once its cell has moved to the end of the old space. Nearly all cells
# have at most three words, and these move without a call
def Fun.move() -> Nt.Fun:
  +w = L(0n)
  +to = L(3n)
  Def(Rt.move(), 1n, Nt.Ins.let{Nt.Exp.load{w, 0n}, If1(Nt.Test.fwd{}, L(1n),
    Nt.Ins.ret{Nt.Exp.op{Nt.Op.move{}, w, Op1(Nt.Op.adr{}, L(1n))}},
    Nt.Ins.let{Nt.Exp.op{Nt.Op.size{}, L(1n), w}, Nt.Ins.let{Reg(Nt.Reg.top()),
      Nt.Ins.set{Nt.Reg.top(), Plus(to, L(2n)), Nt.Ins.store{to, 0n, L(1n), Nt.Ins.store{w, 0n, Op1(Nt.Op.fwd{}, to),
        Nt.Ins.let{Nt.Exp.op{Nt.Op.move{}, w, to}, Copy.words(3n, 1n, w, to, L(2n), Nt.Ins.ret{L(4n)},
          Nt.Ins.call{Rt.copy(), [Plus(Op1(Nt.Op.adr{}, w), N(4n)), Plus(to, N(4n)), Sub(L(2n), N(4n))], Nt.Ins.ret{L(4n)}})}}}}}})})

# the pointer L(1 + i) is the word i from the address L(0) on: move the cell that it points
# to. Then do more when this has made the old space longer, else next
def Scan.move(+i: Nat, +next: Nt.Ins, more: Nt.Ins) -> Nt.Ins:
  +old = Nt.Reg.top()
  Nt.Ins.let{Op1(Nt.Op.adr{}, L(1n+i)), Lt(L(2n+i), Reg(Nt.Reg.from()), next, Lt(L(2n+i), Reg(Nt.Reg.to()),
    Nt.Ins.let{Reg(old), Nt.Ins.call{Rt.move(), [L(1n+i)], Nt.Ins.store{L(0n), i, L(4n+i), Lt(L(3n+i), Reg(old), more, next)}}},
    next))}

# the address of the last word of the old space
def Scan.last() -> List<&2, Nt.Exp>:
  [Nt.Exp.op{Nt.Op.minus{}, Reg(Nt.Reg.top()), N(1n)}]

# a: move the cell that the word at a, the last one of the old space, points to; then go on
# with the last word of that cell. So the cells of a list come to lie one after the other,
# where a program that walks the list finds them in the cache
def Fun.follow() -> Nt.Fun:
  +end = {Ret(Nt.Wd.num{0n}) : Nt.Ins}
  Def(Rt.follow(), 1n, Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, If1(Nt.Test.ptr{}, L(1n), Scan.move(0n, end, Go(Rt.follow(), Scan.last())), end)})

# the word i from the address L(0) on, which x is the address of: move the cell that it
# points to, then go on at the next word; c: when it is no pointer
def Scan.word(x: Nt.Exp, +i: Nat, c: Nt.Ins) -> Nt.Ins:
  +next = Go(Rt.scan(), [Plus(L(0n), N(1n+i))])
  Lt(x, Reg(Nt.Reg.top()),
    Nt.Ins.let{Nt.Exp.load{L(0n), i}, If1(Nt.Test.ptr{}, L(1n+i), Scan.move(i, next, Nt.Ins.call{Rt.follow(), Scan.last(), next}), c)},
    Ret(Nt.Wd.num{0n}))

# i: move the cells that the words from i to the end of the old space point to. A word that
# is no pointer costs no call when another one comes after it
def Fun.scan() -> Nt.Fun:
  Def(Rt.scan(), 1n, Scan.word(L(0n), 0n, Scan.word(Plus(L(0n), N(1n)), 1n, Go(Rt.scan(), [Plus(L(0n), N(2n))]))))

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

# the slack, or half of what the old space holds when that is more: a young part that is
# small beside it can wait
def Exp.spread(+y: Layout) -> Nt.Exp:
  +h = {Op1(Nt.Op.half{}, Span(A(Layout.old(y)), Reg(Nt.Reg.top()))) : Nt.Exp}
  Nt.Exp.if{Nt.Test.lt{}, N(Layout.slack(y)), h, h, N(Layout.slack(y))}

# where the old space may end before its young part, which has u words now, moves again. A
# cell that lives costs more when it moves than the memory for a new one does
def Exp.wide(+y: Layout, +u: Nt.Exp) -> Nt.Exp:
  Plus(Plus(Reg(Nt.Reg.top()), Nt.Exp.op{Nt.Op.add{}, u, u}), Exp.spread(y))

# n: start a collection; gives the address of n words at the end of the old
# space
def Fun.reserve(+y: Layout) -> Nt.Fun:
  Def(Rt.reserve(), 1n, Eq(Reg(Nt.Reg.lim()), A(Layout.lim(y)), Go(Rt.reserve.from(), [L(0n)]),
    Nt.Ins.set{Nt.Reg.top(), Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), A(Layout.start(y)), Nt.Ins.set{Nt.Reg.lim(), A(Layout.lim(y)),
      Go(Rt.reserve.from(), [L(0n)])}}}))

def Fun.reserve.from(+y: Layout) -> Nt.Fun:
  Def(Rt.reserve.from(), 1n, Nt.Ins.let{Reg(Nt.Reg.top()), Nt.Ins.let{Plus(L(1n), L(0n)),
    Nt.Ins.call{Rt.ensure(), [Plus(L(2n), Span(A(Layout.start(y)), Reg(Nt.Reg.hp())))],
      If1(Nt.Test.none{}, L(3n), Ret(Nt.Wd.none{}), Nt.Ins.set{Nt.Reg.top(), L(2n), Nt.Ins.ret{L(1n)}})}}})

# r, n, m, u: collect, with the n words from r on; then there is room for m words.
# Gives where the n words are. An old space that ends past u, which is Reg.full or 0, moves
# too. If it has a part that is not young, only the young part moves, and not before it
# ends past Reg.to: but this needs the memory to move all of it later
def Fun.gather(+y: Layout) -> Nt.Fun:
  +top = Reg(Nt.Reg.top())
  +old = A(Layout.old(y))
  +room = Go(Rt.room(), [L(0n), L(2n)])
  +major = Go(Rt.major(), [L(0n), L(1n), L(2n)])
  Def(Rt.gather(), 4n, Nt.Ins.let{Reg(Nt.Reg.from()), Nt.Ins.let{Reg(Nt.Reg.to()),
    Nt.Ins.set{Nt.Reg.from(), A(Layout.start(y)), Nt.Ins.set{Nt.Reg.to(), Reg(Nt.Reg.hp()),
      Nt.Ins.call{Rt.scan(), [L(0n)], Nt.Ins.set{Nt.Reg.hp(), A(Layout.start(y)), Nt.Ins.set{Nt.Reg.from(), L(4n), Nt.Ins.set{Nt.Reg.to(), L(5n),
        Lt(top, L(3n), room,
          Nt.Ins.call{Rt.ensure(), [Plus(Plus(top, Span(old, top)), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, L(2n), L(2n)}, N(Layout.again(y))})],
            If1(Nt.Test.none{}, L(7n), Nt.Ins.set{Nt.Reg.from(), old, major}, Lt(top, L(5n), room, major))})}}}}}}}})

# r, m: make room for m words; gives r
def Fun.room(+y: Layout) -> Nt.Fun:
  Def(Rt.room(), 2n, Lt(N(Nat.sub(Layout.nursery(y), Layout.spare(y))), L(1n),
    Nt.Ins.call{Rt.ensure(), [Plus(Plus(Reg(Nt.Reg.top()), L(1n)), N(Layout.spare(y)))], If1(Nt.Test.none{}, L(2n), Ret(Nt.Wd.none{}),
      Nt.Ins.set{Nt.Reg.hp(), Reg(Nt.Reg.top()), Nt.Ins.set{Nt.Reg.lim(), Plus(Reg(Nt.Reg.top()), L(1n)), Nt.Ins.ret{L(0n)}}})},
    Nt.Ins.ret{L(0n)}))

# r, n, m: the same as gather, for the young part of the old space, or for all of it when
# Reg.from is its start. Then Reg.full is new too
def Fun.major(+y: Layout) -> Nt.Fun:
  Def(Rt.major(), 3n, Nt.Ins.let{Reg(Nt.Reg.top()), Nt.Ins.let{Reg(Nt.Reg.from()),
    Nt.Ins.call{Rt.ensure(), [Plus(Plus(L(3n), L(1n)), Span(L(4n), L(3n)))], If1(Nt.Test.none{}, L(5n), Ret(Nt.Wd.none{}),
      Nt.Ins.call{Rt.copy(), [L(0n), L(3n), L(1n)], Nt.Ins.set{Nt.Reg.top(), Plus(L(3n), L(1n)), Nt.Ins.set{Nt.Reg.to(), L(3n),
        Nt.Ins.call{Rt.scan(), [L(3n)], Nt.Ins.call{Rt.slide(), [L(3n), L(4n)],
          Nt.Ins.let{Span(L(3n), Reg(Nt.Reg.top())), Nt.Ins.set{Nt.Reg.top(), Plus(L(4n), L(9n)),
            Nt.Ins.set{Nt.Reg.to(), Exp.wide(y, L(9n)),
              Nt.Ins.set{Nt.Reg.full(), Nt.Exp.if{Nt.Test.eq{}, L(4n), A(Layout.old(y)), Plus(Plus(Reg(Nt.Reg.top()), Op1(Nt.Op.half{}, L(9n))), N(Layout.slack(y))), Reg(Nt.Reg.full())},
                Go(Rt.room(), [L(4n), L(2n)])}}}}}}}}})}}})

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
  Def(Sl.Rt.collect(n), 2n+n, Nt.Ins.call{Rt.reserve(), [N(n)], If1(Nt.Test.none{}, L(2n+n), Ret(Nt.Status.memory()),
    Ins.save(n, L(2n+n), 0n, Nt.Ins.call{Rt.tidy(), [L(2n+n), N(n), L(n), Reg(Nt.Reg.full())], If1(Nt.Test.none{}, L(3n+n), Ret(Nt.Status.memory()),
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

# the pair w as a constructor: its fields go to the cell at place, and the next
# cells go room words on; s as in Live
def Norm.of(u: Nat, +s: Nat, place: Nt.Exp, +room: Nat, no: Nt.Wd) -> Nt.Fun:
  +none = Ret(no)
  +next = Plus(L(2n), N(room))
  Def(u, 1n, Live(L(0n), N(s),
    Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, If1(Nt.Test.is_lab{}, L(1n),
      Nt.Ins.let{Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), next,
        Nt.Ins.call{Rt.fields(), [Nt.Exp.load{L(0n), 1n}, place, N(0n), L(1n), N(1n), N(s)], Nt.Ins.set{Nt.Reg.hp(), next, Nt.Ins.ret{L(3n)}}}}},
      none)},
    none))

def Ins.odd() -> Nt.Ins:
  Nt.Ins.ret{Op1(Nt.Op.odd{}, L(3n))}

def Two(a: Nt.Exp, b: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, [a, b], c}

# Rt.fields goes on with the pairs of the flat array t of one element, whose row comes before a
def Fields.leaf() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Nt.Exp.op{Nt.Op.minus{}, L(1n), N(Sl.Row.most())}, Nt.Ins.call{Sl.Rt.leaf(), [L(0n)],
    Nt.Ins.set{Nt.Reg.hp(), Plus(L(1n), N(16n)), Two(L(6n), Lab(Pg.Program.name.unit()), Two(Lab(Sl.Name.leaf()), L(7n),
      Go(Rt.fields(), [L(8n), L(1n), L(2n), L(3n), L(4n), L(5n)])))}}}

# t, a, i, l, d, s: the constructor of the label l whose first i fields are at a
# and the others in the pairs of the list t. d: whether those i fields are Data,
# 1 or 0; s as in Live. The 8 words before a are free when s is 0: there goes the row that a flat
# array of one element in place of the pairs holds. Such an array is no list when s is not 0
def Fun.fields() -> Nt.Fun:
  +odd = Ins.odd()
  +split = {Nt.Ins.call{Sl.Rt.split(), [L(0n)], Go(Rt.fields(), [L(6n), L(1n), L(2n), L(3n), L(4n), L(5n)])} : Nt.Ins}
  Def(Rt.fields(), 6n, If1(Nt.Test.lab{Pg.Program.name.unit()}, L(0n),
    Eq(L(2n), N(0n), Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, L(3n), N(0n)}},
      Nt.Ins.let{Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, L(3n), L(2n)}, L(1n)},
        Eq(L(4n), N(1n), Nt.Ins.ret{Op1(Nt.Op.data{}, L(6n))}, Nt.Ins.ret{L(6n)})}),
    Eq(L(2n), N(15n), odd,
      Live(L(0n), L(5n),
        Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, Nt.Ins.store{Plus(L(1n), L(2n)), 0n, L(6n),
          Go(Rt.fields(), [Nt.Exp.load{L(0n), 1n}, L(1n), Nt.Exp.op{Nt.Op.add{}, L(2n), N(1n)}, L(3n),
            Nt.Exp.if{Nt.Test.data{}, L(6n), Sl.Exp.any(), L(4n), N(0n)}, L(5n)])}},
        If1(Nt.Test.is_ctor{}, L(0n),
          If1(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(L(0n)),
            Eq(L(5n), N(0n), If1(Nt.Test.arr{}, L(0n), Fields.leaf(), split), odd),
            split),
          odd)))))

# the fields: a cell of the constructor s, which could be a number
def Fun.box(+s: Nt.Special, k: List<&2, Word(8n)>, +n: Nat) -> Nt.Fun:
  Def(Sl.Rt.box(s), n, Nt.Ins.cell{Nt.Cell.ctor{k, n}, Sl.Exp.locs(n, 0n, Nil{}), Nt.Ins.ret{L(n)}})

# the constructor k with no fields, as a pair
def Two.label(k: List<&2, Word(8n)>) -> Nt.Ins:
  Two(Lab(k), Lab(Pg.Program.name.unit()), Nt.Ins.ret{L(1n)})

# w: the pair that the constructor w is; none when w is no constructor
def Fun.split() -> Nt.Fun:
  +unit = Lab(Pg.Program.name.unit())
  +succ = Nt.Name.succ()
  +wcon = Pg.Program.name.wcon()
  +u32 = Nt.Name.u32()
  +node = Sl.Name.node()
  Def(Sl.Rt.split(), 1n, If1(Nt.Test.arr{}, L(0n),
    If1(Nt.Test.exact{node, 2n}, Sl.Exp.tree(L(0n)),
      Two(Op1(Nt.Op.right{}, L(0n)), unit, Two(Op1(Nt.Op.left{}, L(0n)), L(1n), Two(Lab(node), L(2n), Nt.Ins.ret{L(3n)}))),
      Nt.Ins.call{Sl.Rt.leaf(), [L(0n)], Two(L(1n), unit, Two(Lab(Sl.Name.leaf()), L(2n), Nt.Ins.ret{L(3n)}))}),
    If1(Nt.Test.is_ctor{}, L(0n),
    If1(Nt.Test.ptr{}, L(0n),
      Go(Rt.chain(), [Op1(Nt.Op.adr{}, L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{L(0n), 0n}, L(0n)}, L(0n), unit]),
      If1(Nt.Test.exact{succ, 1n}, L(0n),
        Two(Nt.Exp.field{succ, L(0n), 0n}, unit, Two(Lab(succ), L(1n), Nt.Ins.ret{L(2n)})),
        If1(Nt.Test.exact{wcon, 2n}, L(0n),
          Two(Nt.Exp.field{wcon, L(0n), 1n}, unit, Two(Nt.Exp.field{wcon, L(0n), 0n}, L(1n), Two(Lab(wcon), L(2n), Nt.Ins.ret{L(3n)}))),
          If1(Nt.Test.exact{u32, 1n}, L(0n),
            Two(Nt.Exp.field{u32, L(0n), 0n}, unit, Two(Lab(u32), L(1n), Nt.Ins.ret{L(2n)})),
            If1(Nt.Test.ctor{Nt.Name.zero()}, L(0n), Two.label(Nt.Name.zero()),
              If1(Nt.Test.ctor{Pg.Program.name.wnil()}, L(0n), Two.label(Pg.Program.name.wnil()),
                Two(Op1(Nt.Op.label{}, L(0n)), unit, Nt.Ins.ret{L(1n)}))))))),
    Ret(Nt.Wd.none{}))))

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

# a frame of the function f, which holds the word e
def Frame(f: Nt.Fn, k: Nt.Exp, e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.frame{}, [W(Nt.Wd.hdr{3n, f}), k, e], c}

# w, k: give the value of the unevaluated w to the frame k
def Fun.eval() -> Nt.Fun:
  +w = L(0n)
  +k = L(1n)
  Main(Sl.Rt.eval(), 2n, Nat.add(3n, Fl.Split.room()), If1(Nt.Test.data{}, w, Sl.Ins.give(w, k),
    If1(Nt.Test.exp{}, w, Nt.Ins.goto{Sl.Exp.code(w), [w, k]},
      If1(Nt.Test.is_ctor{}, w, Nt.Ins.call{Sl.Rt.split(), [w], Go(Sl.Rt.eval(), [L(2n), k])},
        If1(Nt.Test.pair{Bk.Quan.Q0{}}, w, Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), k, Nt.Exp.load{w, 0n}, Go(Sl.Rt.eval(), [Nt.Exp.load{w, 1n}, L(2n)])),
          If1(Nt.Test.pair{Bk.Quan.Q1{}}, w, Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), k, Nt.Exp.load{w, 1n}, Go(Sl.Rt.eval(), [Nt.Exp.load{w, 0n}, L(2n)])),
            If1(Nt.Test.pair{Bk.Quan.Q2{}}, w, Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), k, Nt.Exp.load{w, 1n}, Go(Sl.Rt.eval(), [Nt.Exp.load{w, 0n}, L(2n)])),
              Sl.Ins.give(w, k))))))))

# the head and the tail of the list e
def Head(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, 0n}, e}

def Tail(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, 1n}, W(Nt.Wd.nil{})}

# p: the head of the list p; its tail
def Fun.head() -> Nt.Fun:
  Def(Sl.Rt.head(), 1n, Nt.Ins.ret{Head(L(0n))})

def Fun.tail() -> Nt.Fun:
  Def(Sl.Rt.tail(), 1n, Nt.Ins.ret{Tail(L(0n))})

# x, p: the list of the value x and the list p. The caller has room for a cell
def Fun.cons() -> Nt.Fun:
  Def(Sl.Rt.cons(), 2n, If1(Nt.Test.nil{}, L(1n), Nt.Ins.ret{L(0n)}, Nt.Ins.cell{Nt.Cell.con{}, [L(0n), L(1n)], Nt.Ins.ret{L(2n)}}))

# f, p, k: call f with the list p of its arguments, for the frame k
def Fun.apply(+t: Bool) -> Nt.Fun:
  Main(Sl.Rt.apply(t), 3n, 3n, If1(Nt.Test.nil{}, L(1n), Sl.Ins.give(L(0n), L(2n)),
    Nt.Ins.let{Head(L(1n)), Nt.Ins.let{Tail(L(1n)), Nt.Ins.let{Head(L(4n)), Nt.Ins.let{Tail(L(4n)),
      If1(Nt.Test.nil{}, L(6n), Go(Rt.call(t), [L(3n), L(0n), L(5n), L(2n)]),
        Frame(Fl.Rt.apply(t), L(2n), L(6n), Go(Rt.call(t), [L(3n), L(0n), L(5n), L(7n)])))}}}}))

def Call.live(t: Bool) -> Nt.Ins:
  match t:
    case False{}:
      Sl.Ins.app(False{}, L(1n), L(2n), L(3n))
    case True{}:
      Frame(Fl.Rt.app(), L(3n), L(1n), Sl.Ins.eval(L(2n), L(4n)))

# q, f, x, k: call f with x, which is dead when q is Q0
def Fun.call(+t: Bool) -> Nt.Fun:
  Main(Rt.call(t), 4n, 3n, If1(Nt.Test.lab{Cd.Name.quan(True{})}, L(0n), Sl.Ins.app(True{}, L(1n), L(2n), L(3n)), Call.live(t)))

def Fun.stuck() -> Nt.Fun:
  Nt.Fun{Fl.Rt.stuck(), 2n, Sl.Ins.stuck()}

# Arrays
# ------
#
# The memory of arrays, in words: where its free room starts (the word 0) and its end (1), both
# 0 at first; and from 8 on the blocks. An element is a scalar, or a row: a constructor of r
# fields that are scalars. All elements of a block have one shape. The block of n elements starts
# with three words: the address of its newest version, n, and its first version. Then there are the
# elements as the newest version has them, r words each. A version is the shape; and each one but the
# first has, after it, the version before it, the number of the element that it replaced, and the
# fields that this one had. So the newest version finds an element at once, and an older one goes
# back from there. These versions are in the log: chunks of the memory of arrays, each with 1, its
# size and where its free room starts. The word 5 is the last chunk, or 0.
#
# The shape is a constructor whose address is the block: the one of the rows; or, for scalars,
# Shape.one, which is not Data, as no row is. So one word says where the block is and what its
# elements are.

def Block.first() -> Nat:
  8n

# the address that the number e is, and i words past it
def Adr(i: Nat, e: Nt.Exp) -> Nt.Exp:
  Plus(A(i), e)

def Num(e: Nt.Exp) -> Nt.Exp:
  Span(A(0n), e)

def Add(x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, x, y}

def Mul(x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.mul{}, x, y}

def Get(e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.flat_get{e, c}

def Put(a: Nt.Exp, e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.flat_set{a, e, c}

# the shape of scalars; how many fields the shape t has, and its block
def Shape.one() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, False{}, 0n, False{}}

def Shape.width(t: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.size{}, Sl.Exp.any(), t}

def Shape.block(t: Nt.Exp) -> Nt.Exp:
  Op1(Nt.Op.adr{}, t)

def Block.count(e: Nt.Exp) -> Nt.Exp:
  Op1(Nt.Op.num{}, Sl.Exp.count(e))

# the address of the element j of the block at the address b, whose elements have r fields
def Block.at(b: Nt.Exp, r: Nt.Exp, j: Nt.Exp) -> Nt.Exp:
  Plus(Plus(b, N(3n)), Mul(r, j))

def Block.size(r: Nt.Exp, n: Nt.Exp) -> Nt.Exp:
  Add(Mul(r, n), N(3n))

# w: its value; w has one element
def Fun.leaf() -> Nt.Fun:
  Def(Sl.Rt.leaf(), 1n, Go(Sl.Rt.array.get(), [L(0n), N(0n)]))

# the element of the shape t whose fields are at e. n: the next local
def Shape.read(+t: Nt.Exp, +e: Nt.Exp, n: Nat) -> Nt.Ins:
  If1(Nt.Test.data{}, t, Go(Rt.array.cell(), [t, e, N(0n), Shape.width(t)]), Get(e, Nt.Ins.ret{L(n)}))

# w, i: the element i of w. The caller has room for the cell of a row
def Fun.array.get() -> Nt.Fun:
  Def(Sl.Rt.array.get(), 2n, Nt.Ins.let{Op1(Nt.Op.adr{}, L(0n)), Get(L(2n), Nt.Ins.call{Rt.array.find(), [L(2n), L(3n), Add(Op1(Nt.Op.from{}, L(0n)), L(1n))],
    Shape.read(L(3n), L(4n), 5n)})})

# a, t, j: the address of the fields of the element j, as the version a of the shape t has them
def Fun.array.find() -> Nt.Fun:
  Def(Rt.array.find(), 3n, Nt.Ins.let{Block.at(Shape.block(L(1n)), Shape.width(L(1n)), L(2n)), Get(Shape.block(L(1n)),
    Eq(Adr(0n, L(4n)), L(0n), Nt.Ins.ret{L(3n)}, Go(Rt.array.old(), [L(0n), L(4n), L(2n), L(3n)])))})

# p, q, j, e: the address of the fields of the element j as the version p had them. The version q, not
# older, has them at e
def Fun.array.old() -> Nt.Fun:
  +q = L(1n)
  Def(Rt.array.old(), 4n, Eq(Adr(0n, q), L(0n), Nt.Ins.ret{L(3n)}, Get(Adr(1n, q), Get(Adr(2n, q),
    Go(Rt.array.old(), [L(0n), L(4n), L(2n), Nt.Exp.if{Nt.Test.eq{}, L(5n), L(2n), Adr(3n, q), L(3n)}])))))

# t, e, i, r: a cell of the shape t for the r fields at e, the first i of which it has
def Fun.array.cell() -> Nt.Fun:
  +hp = Reg(Nt.Reg.hp())
  Def(Rt.array.cell(), 4n, Eq(L(2n), L(3n), Nt.Ins.let{Nt.Exp.op{Nt.Op.fresh{}, Nt.Exp.op{Nt.Op.move{}, L(0n), hp}, L(0n)}, Nt.Ins.set{Nt.Reg.hp(), Plus(hp, L(3n)), Nt.Ins.ret{L(4n)}}},
    Get(Plus(L(1n), L(2n)), Nt.Ins.store{Plus(hp, L(2n)), 0n, L(4n), Go(Rt.array.cell(), [L(0n), L(1n), Add(L(2n), N(1n)), L(3n)])})))

# v: its shape when it can be an element, else none. v is Data, and no flat array
def Fun.array.shape() -> Nt.Fun:
  +v = L(0n)
  +none = Ret(Nt.Wd.none{})
  Def(Rt.array.shape(), 1n, If1(Nt.Test.ptr{}, v, If1(Nt.Test.is_ctor{}, v, Lt(N(Sl.Row.most()), Shape.width(v), none,
    Nt.Ins.call{Rt.array.fine(), [v, N(0n), Shape.width(v)], If1(Nt.Test.none{}, L(1n), none, Nt.Ins.ret{v})}), none), Ret(Shape.one())))

# v, i, r: a number when the fields of the cell v from i on are scalars, else none
def Fun.array.fine() -> Nt.Fun:
  Def(Rt.array.fine(), 3n, Eq(L(1n), L(2n), Ret(Nt.Wd.num{0n}), Nt.Ins.let{Nt.Exp.load{Plus(Op1(Nt.Op.adr{}, L(0n)), L(1n)), 0n},
    If1(Nt.Test.nil{}, Sl.Exp.scalar(L(3n), W(Nt.Wd.rfl{})), Ret(Nt.Wd.none{}), Go(Rt.array.fine(), [L(0n), Add(L(1n), N(1n)), L(2n)]))}))

# v, x, i, r: put the fields of the element v from i on at x
def Fun.array.put() -> Nt.Fun:
  +v = L(0n)
  Def(Rt.array.put(), 4n, Eq(L(2n), L(3n), Ret(Nt.Wd.num{0n}), Put(Plus(L(1n), L(2n)), Nt.Exp.if{Nt.Test.ptr{}, v, Sl.Exp.any(), Nt.Exp.load{Plus(Op1(Nt.Op.adr{}, v), L(2n)), 0n}, v},
    Go(Rt.array.put(), [v, L(1n), Add(L(2n), N(1n)), L(3n)]))))

# e, x, i, r: put the fields at e from i on at x
def Fun.array.move() -> Nt.Fun:
  Def(Rt.array.move(), 4n, Eq(L(2n), L(3n), Ret(Nt.Wd.num{0n}), Get(Plus(L(0n), L(2n)), Put(Plus(L(1n), L(2n)), L(4n),
    Go(Rt.array.move(), [L(0n), L(1n), Add(L(2n), N(1n)), L(3n)])))))

# 1 when x is Data, else 0
def Exp.flag(x: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.data{}, x, Sl.Exp.any(), N(1n), N(0n)}

# h when the shapes t and u are the same but for their blocks, else m
def If.alike(+t: Nt.Exp, +u: Nt.Exp, h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.same{}, Op1(Nt.Op.label{}, t), Op1(Nt.Op.label{}, u), Eq(Shape.width(t), Shape.width(u), Eq(Exp.flag(t), Exp.flag(u), h, m), m), m}

# the end of Fun.array.set: a version q after the newest one, p, of the block at b, whose rows have r
# fields. It keeps the element that was at e. no: the code when the log has no room
def Set.push(+b: Nt.Exp, +r: Nt.Exp, no: Nt.Ins) -> Nt.Ins:
  +c = L(9n)
  +q = Adr(0n, L(10n))
  +e = L(11n)
  Nt.Ins.call{Rt.array.log(), [Add(r, N(3n))], If1(Nt.Test.none{}, c, no, Get(Plus(c, N(2n)), Nt.Ins.let{Block.at(b, r, L(1n)),
    Put(q, L(4n), Put(Plus(q, N(1n)), Num(L(3n)), Put(Plus(q, N(2n)), L(1n), Nt.Ins.call{Rt.array.move(), [e, Plus(q, N(3n)), N(0n), r], Put(Plus(c, N(2n)), Add(L(10n), Add(r, N(3n))),
      Nt.Ins.call{Rt.array.put(), [L(2n), e, N(0n), r], Put(b, L(10n), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, q, Block.count(L(0n))}})})})))}))}

# the size of a chunk of the log
def Log.chunk() -> Nat:
  4096n

# n: the address of the chunk of the log that has room for n words; or none
def Fun.array.log() -> Nt.Fun:
  +c = Adr(0n, L(1n))
  Def(Rt.array.log(), 1n, Get(A(5n), Eq(L(1n), N(0n), Go(Rt.array.chunk(), []), Get(Plus(c, N(1n)), Get(Plus(c, N(2n)),
    Lt(Add(L(1n), L(2n)), Add(L(3n), L(0n)), Go(Rt.array.chunk(), []), Nt.Ins.ret{c}))))))

# the address of a new chunk of the log; or none
def Fun.array.chunk() -> Nt.Fun:
  +c = Adr(0n, L(0n))
  +size = N(Log.chunk())
  Def(Rt.array.chunk(), 0n, Nt.Ins.call{Rt.array.room(), [size], If1(Nt.Test.none{}, L(0n), Ret(Nt.Wd.none{}),
    Put(c, N(1n), Put(Plus(c, N(1n)), size, Put(Plus(c, N(2n)), Add(L(0n), N(3n)), Nt.Ins.call{Rt.array.take(), [c, size], Put(A(5n), L(0n), Nt.Ins.ret{c})}))))})

# Fun.array.set when its element v is a cell of k fields that are scalars. Its locals: w, i, v, the
# address p of w, the shape t of w and its width k; the address of the cell v, and its fields

# the fields of the cell at the local 6, the field j on, k of them, are scalars, in the locals 7+j on: then c
def Set.fine(+k: Nat, +j: Nat, c: Nt.Ins) -> Nt.Ins:
  match k:
    case 0n:
      c
    case 1n+n:
      Nt.Ins.let{Nt.Exp.load{Plus(L(6n), N(j)), 0n}, If1(Nt.Test.nil{}, Sl.Exp.scalar(L(7n+j), W(Nt.Wd.rfl{})), Ret(Nt.Wd.none{}), Set.fine(n, 1n+j, c))}

# the k words at e, the word j on, after the three words of the entry at q; the local i is the next
# one; then c
def Set.move(+k: Nat, +j: Nat, +i: Nat, +e: Nt.Exp, +q: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  match k:
    case 0n:
      c
    case 1n+n:
      Get(Plus(e, N(j)), Put(Plus(q, N(3n+j)), L(i), Set.move(n, 1n+j, 1n+i, e, q, c)))

# the k fields, from the local 7+j on, at e, the word j on; then c
def Set.put(+k: Nat, +j: Nat, +e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  match k:
    case 0n:
      c
    case 1n+n:
      Put(Plus(e, N(j)), L(7n+j), Set.put(n, 1n+j, e, c))

# the entry of the element i into the log, and then the k fields into the block at b. The chunk is
# at c, its free room starts at the local o
def Set.entry(+k: Nat, +b: Nt.Exp, +c: Nt.Exp, +o: Nat) -> Nt.Ins:
  +e = L(1n+o)
  +q = L(2n+o)
  Nt.Ins.let{Block.at(b, N(k), L(1n)), Nt.Ins.let{Adr(0n, L(o)),
    Put(q, L(4n), Put(Plus(q, N(1n)), Num(L(3n)), Put(Plus(q, N(2n)), L(1n), Set.move(k, 0n, 3n+o, e, q, Put(Plus(c, N(2n)), Add(L(o), N(3n+k)),
      Set.put(k, 0n, e, Put(b, L(o), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, q, Block.count(L(0n))}})))))))}}

# the same through Rt.array.log, whose answer is the local i. no: the code when the log has no room
def Set.log(+k: Nat, +b: Nt.Exp, +i: Nat, no: Nt.Ins) -> Nt.Ins:
  +c = L(i)
  Nt.Ins.call{Rt.array.log(), [N(3n+k)], If1(Nt.Test.none{}, c, no, Get(Plus(c, N(2n)), Set.entry(k, b, c, 1n+i)))}

# the same for one k
def Set.width(+k: Nat) -> Nt.Ins:
  +w = L(0n)
  +v = L(2n)
  +t = L(4n)
  +b = Shape.block(t)
  +none = Ret(Nt.Wd.none{})
  +copy = Lt(N(64n), Block.count(w), none, Go(Rt.array.copy(), [w, L(1n), v, t]))
  +test = Get(b, Eq(Adr(0n, L(7n+k)), L(3n), Get(Plus(b, N(1n)), Eq(Block.count(w), L(8n+k), Set.log(k, b, 9n+k, none), copy)), copy))
  If.alike(t, v, Nt.Ins.let{Op1(Nt.Op.adr{}, v), Set.fine(k, 0n, test)}, none)

# the same when k is one of ks, else m
def Set.widths(ks: List<&2, Nat>, +m: Nt.Ins) -> Nt.Ins:
  match ks:
    case Nil{}:
      m
    case Con{+k, rest}:
      Eq(L(5n), N(k), Set.width(k), Set.widths(rest, m))

# the widths that Fun.array.set has code of its own for, the most common first
def Set.ks() -> List<&2, Nat>:
  [5n, 2n, 4n, 3n, 1n, 6n, 7n, 8n]

# Fun.array.set after its first three locals, through Rt.array.shape
def Set.slow() -> Nt.Ins:
  +w = L(0n)
  +p = L(3n)
  +t = L(4n)
  +b = Shape.block(t)
  +r = L(5n)
  +none = Ret(Nt.Wd.none{})
  +copy = Lt(N(64n), Block.count(w), none, Go(Rt.array.copy(), [w, L(1n), L(2n), t]))
  +test = Get(b, Eq(Adr(0n, L(7n)), p, Get(Plus(b, N(1n)), Eq(Block.count(w), L(8n), Set.push(b, r, none), copy)), copy))
  Nt.Ins.call{Rt.array.shape(), [L(2n)], If1(Nt.Test.none{}, L(6n), none, If.alike(t, L(6n), test, none))}

# w, i, v: w with v in place of the element i. The newest version of a whole block gets one
# more. Else the elements of w move to a block of their own; but when they are many, a tree is better
def Fun.array.set() -> Nt.Fun:
  +v = L(2n)
  Def(Sl.Rt.array.set(), 3n, Nt.Ins.let{Op1(Nt.Op.adr{}, L(0n)), Get(L(3n), Nt.Ins.let{Shape.width(L(4n)),
    If1(Nt.Test.ptr{}, v, If1(Nt.Test.is_ctor{}, v, Set.widths(Set.ks(), Set.slow()), Set.slow()), Set.slow())})})

# there are n pages more: try again. The program multiplies: Bend would compare the words of the
# pages one by one, 12 s for 128 pages, each time that it compares this code
def Room.more(n: Nat) -> Nt.Ins:
  Put(A(1n), Add(L(4n), Mul(N(Nt.Page.words()), N(n))), Go(Rt.array.high(), [L(0n)]))

# after a grow of n pages, which gave the local i: the code no when there is no memory
def Room.then(n: Nat, i: Nat, no: Nt.Ins) -> Nt.Ins:
  If1(Nt.Test.none{}, L(i), no, Room.more(n))

def Room.no(+n: Nat) -> Nt.Ins:
  Nt.Ins.flat_grow{N(n), Room.then(n, 6n, Ret(Nt.Wd.none{}))}

def Room.test() -> Nt.Ins:
  Lt(L(4n), Add(L(2n), L(0n)), Nt.Ins.flat_grow{N(128n), Room.then(128n, 5n, Room.no(16n))}, Nt.Ins.ret{L(2n)})

# the number in the local i, or n when it is 0
def Room.or(i: Nat, n: Nat) -> Nt.Exp:
  +e = L(i)
  Nt.Exp.if{Nt.Test.eq{}, e, N(0n), N(n), e}

def Room.code(page: Nat, test: Nt.Ins) -> Nt.Ins:
  Get(A(0n), Nt.Ins.let{Room.or(1n, Block.first()), Get(A(1n), Nt.Ins.let{Room.or(3n, page), test})})

# n: the address of n words, a number; or none
def Fun.array.high() -> Nt.Fun:
  Def(Rt.array.high(), 1n, Room.code(Nt.Page.words(), Room.test()))

# the words that a gap needs for n words: a rest is always a gap too
def Gap.need(n: Nt.Exp) -> Nt.Exp:
  Add(n, N(2n))

# the same, but first in the gap that arrays use now, or in the next one with room
def Fun.array.room() -> Nt.Fun:
  Def(Rt.array.room(), 1n, Get(A(3n), Get(A(2n), Lt(L(1n), Add(L(2n), Gap.need(L(0n))), Eq(L(2n), N(0n), Go(Rt.array.high(), [L(0n)]),
    Get(A(6n), Lt(L(3n), Gap.need(L(0n)), Go(Rt.array.high(), [L(0n)]), Get(A(0n), Go(Rt.array.find.gap(), [Adr(0n, L(1n)), Adr(0n, L(4n)), L(0n)]))))), Nt.Ins.ret{L(2n)}))))

# i: the next local
def Find.next(i: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.tidy.next(), [L(0n)], Go(Rt.array.find.gap(), [L(i), L(1n), L(2n)])}

# b, e, n: the address of n words in a gap from b to e, or else past e
def Fun.array.find.gap() -> Nt.Fun:
  +b = L(0n)
  Def(Rt.array.find.gap(), 3n, Eq(b, L(1n), Put(A(2n), N(0n), Put(A(3n), N(0n), Go(Rt.array.high(), [L(2n)]))), Get(b, Eq(L(3n), N(0n), Get(Plus(b, N(1n)),
    Lt(L(4n), Gap.need(L(2n)), Find.next(5n), Put(A(2n), Num(b), Put(A(3n), Add(Num(b), L(4n)), Nt.Ins.ret{Num(b)})))), Find.next(4n)))))

# w, i, v, t: the elements of w, whose shape is t, in a block of their own, with v in place of the
# element i when v is a value; or none
def Fun.array.copy() -> Nt.Fun:
  +w = L(0n)
  +v = L(2n)
  +t = L(3n)
  +n = L(4n)
  +r = L(5n)
  +b = Adr(0n, L(6n))
  +seal = Go(Rt.array.seal(), [b, n, t])
  Def(Rt.array.copy(), 4n, Nt.Ins.let{Block.count(w), Nt.Ins.let{Shape.width(t), Nt.Ins.call{Rt.array.room(), [Block.size(r, n)], If1(Nt.Test.none{}, L(6n), Ret(Nt.Wd.none{}),
    Nt.Ins.call{Rt.array.all(), [w, N(0n), n, Block.at(b, r, N(0n)), t], If1(Nt.Test.none{}, v, seal, Nt.Ins.call{Rt.array.put(), [v, Block.at(b, r, L(1n)), N(0n), r], seal})})}}})

# w, i, n, a, t: put the elements of w, whose shape is t, from i to n at a
def Fun.array.all() -> Nt.Fun:
  +a = L(3n)
  +t = L(4n)
  Def(Rt.array.all(), 5n, Eq(L(1n), L(2n), Ret(Nt.Wd.num{0n}), Nt.Ins.call{Rt.array.find(), [Op1(Nt.Op.adr{}, L(0n)), t, Add(Op1(Nt.Op.from{}, L(0n)), L(1n))],
    Nt.Ins.call{Rt.array.move(), [L(5n), a, N(0n), Shape.width(t)], Go(Rt.array.all(), [L(0n), Add(L(1n), N(1n)), L(2n), Plus(a, Shape.width(t)), t])}}))

# the k fields of the row v at a, the field j on; then c
def Fill.row(+k: Nat, +j: Nat, +v: Nt.Exp, +a: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  match k:
    case 0n:
      c
    case 1n+p:
      Put(Plus(a, N(j)), Nt.Exp.load{Plus(Op1(Nt.Op.adr{}, v), N(j)), 0n}, Fill.row(p, 1n+j, v, a, c))

# the row v of r fields at a, then the rest, when r is one of ks; else m
def Fill.widths(ks: List<&2, Nat>, +v: Nt.Exp, +a: Nt.Exp, +e: Nt.Exp, +r: Nt.Exp, m: Nt.Ins) -> Nt.Ins:
  match ks:
    case Nil{}:
      m
    case Con{+k, rest}:
      Eq(r, N(k), Fill.row(k, 0n, v, a, Go(Rt.array.fill(), [v, Plus(a, N(k)), e, r])), Fill.widths(rest, v, a, e, r, m))

# the scalar v at the k words at a, the word j on; then c
def Fill.words(+k: Nat, +j: Nat, +v: Nt.Exp, +a: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  match k:
    case 0n:
      c
    case 1n+p:
      Put(Plus(a, N(j)), v, Fill.words(p, 1n+j, v, a, c))

# v, a, e, r: put the elements v, of r fields, from a to e: four scalars or one row at each step
def Fun.array.fill() -> Nt.Fun:
  +v = L(0n)
  +a = L(1n)
  +e = L(2n)
  +r = L(3n)
  +slow = {Nt.Ins.call{Rt.array.put(), [v, a, N(0n), r], Go(Rt.array.fill(), [v, Plus(a, r), e, r])} : Nt.Ins}
  +one = Fill.words(1n, 0n, v, a, Go(Rt.array.fill(), [v, Plus(a, N(1n)), e, r]))
  +four = Fill.words(4n, 0n, v, a, Go(Rt.array.fill(), [v, Plus(a, N(4n)), e, r]))
  Def(Rt.array.fill(), 4n, Eq(a, e, Ret(Nt.Wd.num{0n}), If1(Nt.Test.ptr{}, v, Fill.widths([5n, 2n, 4n, 3n, 1n, 6n, 7n, 8n], v, a, e, r, slow),
    Eq(r, N(1n), Lt(e, Plus(a, N(4n)), one, four), slow))))

# b, n, t: the block at b of n elements of the shape t, which it has without the bit u, as every element
# shares it
def Fun.array.seal() -> Nt.Fun:
  +b = L(0n)
  +n = L(1n)
  +t = L(2n)
  +p = Plus(b, N(2n))
  Def(Rt.array.seal(), 3n, Put(b, Num(p), Put(Plus(b, N(1n)), n, Put(p, Op1(Nt.Op.share{}, Nt.Exp.op{Nt.Op.move{}, t, b}),
    Nt.Ins.call{Rt.array.take(), [b, Block.size(Shape.width(t), n)], Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, p, n}}}))))

# b, size: the size words at b, which Rt.array.room gave, are no free room any more. What is left of
# their gap is a gap
def Fun.array.take() -> Nt.Fun:
  +b = L(0n)
  +size = L(1n)
  +end = Add(Num(b), size)
  +ret = Ret(Nt.Wd.num{0n})
  Def(Rt.array.take(), 2n, Get(A(4n), Put(A(4n), Nt.Exp.if{Nt.Test.lt{}, size, L(2n), Nt.Exp.op{Nt.Op.sub{}, L(2n), size}, N(0n)}, Get(A(0n), Lt(b, Adr(0n, L(3n)),
    Get(A(3n), Put(Adr(0n, end), N(0n), Put(Adr(1n, end), Nt.Exp.op{Nt.Op.sub{}, L(4n), end}, Put(A(2n), end, ret)))), Put(A(0n), end, ret))))))

# k, v: 2^k elements that are v; or none
def Fun.array.new() -> Nt.Fun:
  +t = L(2n)
  +n = L(3n)
  +r = L(4n)
  +b = Adr(0n, L(5n))
  +none = Ret(Nt.Wd.none{})
  Def(Sl.Rt.array.new(), 2n, Nt.Ins.call{Rt.array.shape(), [L(1n)], If1(Nt.Test.none{}, t, none, Nt.Ins.let{Op1(Nt.Op.num{}, Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, Sl.Exp.u32(1), L(0n)}),
    Nt.Ins.let{Shape.width(t), Nt.Ins.call{Rt.array.room(), [Block.size(r, n)], If1(Nt.Test.none{}, L(5n), none, Nt.Ins.call{Rt.array.fill(),
      [L(1n), Block.at(b, r, N(0n)), Block.at(b, r, n), r], Go(Rt.array.seal(), [b, n, t])})}}})})

# h when the array w is the newest version of a whole block, else m. i: the next local, which
# is then followed by three more: the shape is at 1 + i
def If.whole(+w: Nt.Exp, +i: Nat, h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  +b = Shape.block(L(1n+i))
  Nt.Ins.let{Op1(Nt.Op.adr{}, w), Get(L(i), Get(b, Get(Plus(b, N(1n)), Eq(Adr(0n, L(2n+i)), L(i), Eq(L(3n+i), Block.count(w), h, m),
    m))))}

def Ins.node(i: Nat) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, [L(0n), L(1n)], Nt.Ins.ret{L(i)}}

# x, y: the array whose halves are x and y. It is flat when they are, and can still grow
def Fun.node() -> Nt.Fun:
  +x = L(0n)
  +y = L(1n)
  Def(Sl.Rt.node(), 2n, If1(Nt.Test.arr{}, Sl.Exp.when(Nt.Test.arr{}, x, Sl.Exp.any(), Sl.Exp.when(Nt.Test.arr{}, y, Sl.Exp.any(),
    Sl.Exp.when(Nt.Test.rel{Nt.Rel.eq{}}, Sl.Exp.count(x), Sl.Exp.count(y), Sl.Exp.when(Sl.Test.less(), Sl.Exp.count(x), Sl.Exp.u32(8388608), x)))),
    Go(Rt.array.join(), [x, y]), Ins.node(2n)))

# x, y: the same for two flat arrays of the same size
def Fun.array.join() -> Nt.Fun:
  +x = L(0n)
  +y = L(1n)
  +t = L(3n)
  +n = L(5n)
  +u = L(7n)
  +r = Shape.width(t)
  +b = Adr(0n, L(10n))
  +two = Add(n, n)
  Def(Rt.array.join(), 2n, If.whole(x, 2n, If.whole(y, 6n, If.alike(t, u, Nt.Ins.call{Rt.array.room(), [Block.size(r, two)], If1(Nt.Test.none{}, L(10n), Ins.node(11n),
    Nt.Ins.call{Rt.array.all(), [x, N(0n), n, Block.at(b, r, N(0n)), t], Nt.Ins.call{Rt.array.all(), [y, N(0n), n, Block.at(b, r, n), u], Go(Rt.array.seal(), [b, two, t])}})}, Ins.node(10n)), Ins.node(10n)), Ins.node(6n)))

# Dead arrays
# -----------
#
# The words 2 and 3 of the memory of arrays say where the gap starts that new blocks use, and
# where it ends; both are 0 when there is none. A gap lies between two blocks: its first word is 0,
# and the second one is its size. The word 4 says how many words arrays may still take before the
# next sweep, and the word 6 how large a gap can be.

# the least number of pages that arrays take between two sweeps
def Sweep.pages() -> Nat:
  64n

# the words of z pages. The program multiplies, since the kernel would count so large a number
def Exp.pages(+z: Nat) -> Nt.Exp:
  Mul(N(Nt.Page.words()), N(z))

def Exp.most(+x: Nt.Exp, +y: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, x, y, y, x}

# the number of the 64 words that have the address x
def Exp.group(x: Nt.Exp) -> Nt.Exp:
  Op1(Nt.Op.half{}, Op1(Nt.Op.half{}, Op1(Nt.Op.half{}, Op1(Nt.Op.half{}, Op1(Nt.Op.half{}, Op1(Nt.Op.half{}, Num(x)))))))

# r, n, m, u: Rt.gather, and a sweep when arrays took their words. Then all cells move, so that the
# old space has only what is live
def Fun.tidy(+y: Layout, +z: Nat) -> Nt.Fun:
  +old = A(Layout.old(y))
  +only = Go(Rt.gather(), [L(0n), L(1n), L(2n), L(3n)])
  Def(Rt.tidy(), 4n, Get(A(4n), Eq(L(4n), N(0n), Get(A(0n), Lt(L(5n), Exp.pages(z), only, Nt.Ins.set{Nt.Reg.from(), old, Nt.Ins.set{Nt.Reg.to(), old,
    Nt.Ins.call{Rt.gather(), [L(0n), L(1n), L(2n), A(0n)], If1(Nt.Test.none{}, L(6n), Ret(Nt.Wd.none{}), Nt.Ins.call{Rt.tidy.sweep(), [], Nt.Ins.ret{L(6n)}})}}})), only)))

# each block that no word of the old space has is a gap, and so is the log: the words of the old space
# get blocks of their own when they have older versions, and first versions then. Past the blocks
# there is a mark for each 64 words
def Fun.tidy.sweep(+y: Layout, +z: Nat) -> Nt.Fun:
  +e = Adr(0n, L(1n))
  +marks = Add(Exp.group(e), N(1n))
  +old = A(Layout.old(y))
  +top = Reg(Nt.Reg.top())
  Def(Rt.tidy.sweep(), 0n, Put(A(4n), Exp.pages(z), Nt.Ins.call{Rt.tidy.heal(), [old, top], If1(Nt.Test.none{}, L(0n), Ret(Nt.Wd.num{0n}), Get(A(0n), Nt.Ins.call{Rt.array.high(), [marks],
    If1(Nt.Test.none{}, L(2n), Ret(Nt.Wd.num{0n}), Put(A(2n), N(0n), Put(A(3n), N(0n), Put(A(5n), N(0n), Nt.Ins.call{Rt.tidy.clear(), [e, Plus(e, marks)],
      Nt.Ins.call{Rt.tidy.scan(), [old, top, e], Go(Rt.tidy.walk(), [A(Block.first()), A(Block.first()), e, N(0n), N(0n)])}}))))}))}))

# x, e: a block of its own for each array of the words from x to e that is an older version; none when
# there is no room
def Fun.tidy.heal() -> Nt.Fun:
  +x = L(0n)
  +w = L(2n)
  +p = Op1(Nt.Op.adr{}, w)
  +next = Go(Rt.tidy.heal(), [Plus(x, N(1n)), L(1n)])
  Def(Rt.tidy.heal(), 2n, Eq(x, L(1n), Ret(Nt.Wd.num{0n}), Nt.Ins.let{Nt.Exp.load{x, 0n}, If1(Nt.Test.arr{}, w, Get(p, Get(Shape.block(L(3n)), Eq(Adr(0n, L(4n)), p, next,
    Nt.Ins.call{Rt.array.copy(), [w, N(0n), W(Nt.Wd.none{}), L(3n)], If1(Nt.Test.none{}, L(5n), Ret(Nt.Wd.none{}), Nt.Ins.store{x, 0n, L(5n), next})}))), next)}))

# x, e: put 0 from x to e
def Fun.tidy.clear() -> Nt.Fun:
  Def(Rt.tidy.clear(), 2n, Eq(L(0n), L(1n), Ret(Nt.Wd.num{0n}), Put(L(0n), N(0n), Go(Rt.tidy.clear(), [Plus(L(0n), N(1n)), L(1n)]))))

# x, e, m: mark the blocks of the arrays that the words from x to e have, which get their first
# versions. The marks are at m
def Fun.tidy.scan() -> Nt.Fun:
  +w = L(3n)
  +b = Shape.block(L(4n))
  +next = Go(Rt.tidy.scan(), [Plus(L(0n), N(1n)), L(1n), L(2n)])
  Def(Rt.tidy.scan(), 3n, Eq(L(0n), L(1n), Ret(Nt.Wd.num{0n}), Nt.Ins.let{Nt.Exp.load{L(0n), 0n}, If1(Nt.Test.arr{}, w, Get(Op1(Nt.Op.adr{}, w),
    Nt.Ins.store{L(0n), 0n, Nt.Exp.op{Nt.Op.move{}, w, Plus(b, N(2n))}, Put(Plus(L(2n), Exp.group(b)), N(1n), next)}), next)}))

# b: the block or gap after the one at b
def Fun.tidy.next() -> Nt.Fun:
  +b = L(0n)
  Def(Rt.tidy.next(), 1n, Get(b, Get(Plus(b, N(1n)), Lt(L(1n), N(2n), Nt.Ins.ret{Plus(b, L(2n))}, Get(Plus(b, N(2n)), Nt.Ins.ret{Plus(b, Block.size(Shape.width(L(3n)), L(2n)))})))))

# x, e: 1 when there is a mark from x to e, e too; else 0
def Fun.tidy.live() -> Nt.Fun:
  Def(Rt.tidy.live(), 2n, Get(L(0n), Eq(L(2n), N(0n), Eq(L(0n), L(1n), Ret(Nt.Wd.num{0n}), Go(Rt.tidy.live(), [Plus(L(0n), N(1n)), L(1n)])), Ret(Nt.Wd.num{1n}))))

# the end of Rt.tidy.walk
def Walk.end(+y: Layout, +z: Nat) -> Nt.Ins:
  +g = L(1n)
  +f = L(3n)
  Put(A(0n), Num(g), Put(A(2n), f, Get(Adr(1n, f), Put(A(3n), Nt.Exp.if{Nt.Test.eq{}, f, N(0n), N(0n), Add(f, L(5n))}, Put(A(6n), L(4n),
    Put(A(4n), Exp.most(Exp.pages(z), Exp.most(Span(A(Layout.old(y)), Reg(Nt.Reg.top())), Op1(Nt.Op.half{}, Num(g)))), Ret(Nt.Wd.num{0n})))))))

# b, g, e, f, k: make gaps of the dead blocks from b to e, where the words from g to b are dead.
# f: the first gap, or 0; k: the size of the largest one. The marks are at e
def Fun.tidy.walk(+y: Layout, +z: Nat) -> Nt.Fun:
  +b = L(0n)
  +g = L(1n)
  +e = L(2n)
  +f = L(3n)
  +k = L(4n)
  +c = L(5n)
  Def(Rt.tidy.walk(), 5n, Eq(b, e, Walk.end(y, z), Nt.Ins.call{Rt.tidy.next(), [b], Nt.Ins.call{Rt.tidy.live(), [Plus(e, Exp.group(b)), Plus(e, Exp.group(Nt.Exp.op{Nt.Op.minus{}, c, N(1n)}))],
    Eq(L(6n), N(0n), Go(Rt.tidy.walk(), [c, g, e, f, k]), Get(b, Put(b, Nt.Exp.if{Nt.Test.lt{}, L(7n), N(2n), L(7n), Num(Plus(b, N(2n)))}, Eq(g, b, Go(Rt.tidy.walk(), [c, c, e, f, k]),
      Put(g, N(0n), Put(Plus(g, N(1n)), Span(g, b), Go(Rt.tidy.walk(), [c, c, e, Nt.Exp.if{Nt.Test.eq{}, f, N(0n), Num(g), f}, Exp.most(k, Span(g, b))])))))))}}))

# Trees
# -----
#
# An array that is no flat one is a tree of cells, with a flat array wherever it can have one.

def One() -> Nt.Exp:
  W(Sl.Wd.of(Fl.Val.u32{1}))

def Op.u32(p: Nt.Prim, x: Nt.Exp, y: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.prim{p}, x, y}

def If.rel(r: Nt.Rel, x: Nt.Exp, y: Nt.Exp, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.rel{r}, x, y, h, m}

# a, n: n for each element of a; or none
def Fun.tree.size() -> Nt.Fun:
  +a = L(0n)
  +n = L(1n)
  +none = Ret(Nt.Wd.nil{})
  +half = Go(Sl.Rt.tree.size(), [Sl.Exp.half(0n, True{}), Op.u32(Nt.Prim.u32_shl{}, n, n)])
  +next = If.rel(Nt.Rel.lt{}, n, W(Sl.Wd.of(Fl.Val.u32{2147483648})), half, none)
  +prod = {Nt.Ins.let{Op.u32(Nt.Prim.u32_mul{}, n, Sl.Exp.count(a)), If.rel(Nt.Rel.eq{}, L(2n), W(Sl.Wd.of(Fl.Val.u32{0})), none, Nt.Ins.ret{L(2n)})} : Nt.Ins}
  Def(Sl.Rt.tree.size(), 2n, If1(Nt.Test.exact{Sl.Name.node(), 2n}, a, next, If1(Nt.Test.arr{}, a, If.rel(Nt.Rel.eq{}, n, One(), Nt.Ins.ret{Sl.Exp.count(a)}, prod),
    If1(Nt.Test.exact{Sl.Name.leaf(), 1n}, a, Nt.Ins.ret{n}, none))))

# h, with half of n in the local l, when n is even and not 0; else none
def Tree.half(+n: Nt.Exp, +l: Nat, h: Nt.Ins) -> Nt.Ins:
  +none = Ret(Nt.Wd.none{})
  Nt.Ins.let{Op.u32(Nt.Prim.u32_shr{}, n, n), If.rel(Nt.Rel.eq{}, L(l), W(Sl.Wd.of(Fl.Val.u32{0})), none, If.rel(Nt.Rel.eq{}, Op.u32(Nt.Prim.u32_shl{}, L(l), L(l)), n, h, none))}

# a cell of the shape t for the k fields at e, the field j on: the words of the fields before j are
# at hp already. The cell is new, so its word has the bit u. l: the next local
def Row.copy(+k: Nat, +j: Nat, +t: Nt.Exp, +e: Nt.Exp, +l: Nat) -> Nt.Ins:
  match k:
    case 0n:
      Nt.Ins.let{Nt.Exp.op{Nt.Op.fresh{}, Nt.Exp.op{Nt.Op.move{}, t, Reg(Nt.Reg.hp())}, t}, Nt.Ins.set{Nt.Reg.hp(), Plus(Reg(Nt.Reg.hp()), N(j)), Nt.Ins.ret{L(l)}}}
    case 1n+p:
      Get(Plus(e, N(j)), Nt.Ins.store{Plus(Reg(Nt.Reg.hp()), N(j)), 0n, L(l), Row.copy(p, 1n+j, t, e, 1n+l)})

# the same for the r fields at e, when r is k or less; else m
def Row.widths(+k: Nat, +r: Nt.Exp, +t: Nt.Exp, +e: Nt.Exp, +l: Nat, m: Nt.Ins) -> Nt.Ins:
  match k:
    case 0n:
      m
    case 1n+p:
      Eq(r, N(1n+p), Row.copy(1n+p, 0n, t, e, l), Row.widths(p, r, t, e, l, m))

# the element i of the flat array a. Most often a is the newest version of scalars; a row of the newest
# version is copied with no loop. l: the next local
def Tree.read(+a: Nt.Exp, +i: Nt.Exp, +l: Nat) -> Nt.Ins:
  +t = L(1n+l)
  +old = Go(Sl.Rt.array.get(), [a, Sl.Exp.num(i)])
  +e = Block.at(Shape.block(t), L(3n+l), Add(Op1(Nt.Op.from{}, a), Sl.Exp.num(i)))
  +row = {Nt.Ins.let{Shape.width(t), Nt.Ins.let{e, Row.widths(Sl.Row.most(), L(3n+l), t, L(4n+l), 5n+l, old)}} : Nt.Ins}
  Nt.Ins.let{Op1(Nt.Op.adr{}, a), Get(L(l), Get(Shape.block(t), Eq(Adr(0n, L(2n+l)), L(l),
    If1(Nt.Test.data{}, t, row, Get(Plus(Plus(Shape.block(t), N(3n)), Add(Op1(Nt.Op.from{}, a), Sl.Exp.num(i))), Nt.Ins.ret{L(3n+l)})), old)))}

# a, n, i: the element i of the array a of n elements; or none. The caller has room for a row
def Fun.tree.at() -> Nt.Fun:
  +a = L(0n)
  +n = L(1n)
  +i = L(2n)
  +none = Ret(Nt.Wd.none{})
  Def(Sl.Rt.tree.at(), 3n, If1(Nt.Test.arr{}, a, If.rel(Nt.Rel.eq{}, n, Sl.Exp.count(a), If.rel(Nt.Rel.lt{}, i, n, Tree.read(a, i, 3n), none), none),
    If1(Nt.Test.exact{Sl.Name.node(), 2n}, a, Tree.half(n, 3n, If.rel(Nt.Rel.lt{}, i, L(3n), Go(Sl.Rt.tree.at(), [Nt.Exp.load{a, 0n}, L(3n), i]), Go(Sl.Rt.tree.at(), [Nt.Exp.load{a, 1n}, L(3n), Op.u32(Nt.Prim.u32_sub{}, i, L(3n))]))),
      If1(Nt.Test.exact{Sl.Name.leaf(), 1n}, a, If.rel(Nt.Rel.eq{}, n, One(), If.rel(Nt.Rel.eq{}, i, W(Sl.Wd.of(Fl.Val.u32{0})), Nt.Ins.let{Nt.Exp.load{a, 0n}, If1(Nt.Test.data{}, L(3n), Nt.Ins.ret{L(3n)}, none)}, none), none), none))))

# The path from an array down to a part of it: a cell for each array on the way, with its other half
# and the rest of the path. It has the name of a tuple when the part is in the first half, and that
# of a leaf when it is in the second one. No function of the runtime can call itself, since the
# stack has few frames, so the way back needs this path.
def Tree.path(k: List<&2, Word(8n)>, a: Nt.Exp, p: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.ctor{k, 2n}, [a, p], c}

# go on in the half of the array of the halves x and y that has the element i. l: the local that has
# half of n
def Tree.push(+l: Nat, +x: Nt.Exp, +y: Nt.Exp) -> Nt.Ins:
  +i = L(2n)
  +v = L(3n)
  +p = L(4n)
  If.rel(Nt.Rel.lt{}, i, L(l), Tree.path(Sl.Name.tuple(), y, p, Go(Rt.tree.down(), [x, L(l), i, v, L(1n+l)])),
    Tree.path(Sl.Name.leaf(), x, p, Go(Rt.tree.down(), [y, L(l), Op.u32(Nt.Prim.u32_sub{}, i, L(l)), v, L(1n+l)])))

# the array of one element, v, in the path. l: the next local
def Tree.leaf(l: Nat) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, [L(3n)], Go(Rt.tree.up(), [L(l), L(4n)])}

# the flat array a in halves
def Tree.split(+l: Nat) -> Nt.Ins:
  +a = L(0n)
  +n = L(1n)
  If.rel(Nt.Rel.eq{}, n, One(), Tree.leaf(l), Tree.half(n, l, Tree.push(l, Op1(Nt.Op.left{}, a), Op1(Nt.Op.right{}, a))))

# the flat array a with v in place of the element i, in the same way: a is the newest version of a
# whole block of scalars, and the log has room. The next collection comes nearer by 8 words, as if
# the new version were a cell: else the log would grow. l: the next local; old: the code in all other cases
def Tree.write(+a: Nt.Exp, +i: Nt.Exp, +v: Nt.Exp, +l: Nat, +old: Nt.Ins) -> Nt.Ins:
  +p = L(l)
  +t = L(1n+l)
  +b = Shape.block(t)
  +c = Adr(0n, L(4n+l))
  +q = Adr(0n, L(6n+l))
  +e = L(7n+l)
  +whole = Get(Plus(b, N(1n)), Eq(Block.count(a), L(3n+l), Get(A(5n), Eq(L(4n+l), N(0n), old, Get(Plus(c, N(1n)), Get(Plus(c, N(2n)), Lt(Add(L(4n+l), L(5n+l)), Add(L(6n+l), N(4n)), old, Nt.Ins.let{Plus(Plus(b, N(3n)), Sl.Exp.num(i)), Get(e, Nt.Ins.let{q, Put(L(9n+l), t, Put(Plus(L(9n+l), N(1n)), Num(p), Put(Plus(L(9n+l), N(2n)), Sl.Exp.num(i), Put(Plus(L(9n+l), N(3n)), L(8n+l), Put(Plus(c, N(2n)), Add(L(6n+l), N(4n)), Put(e, v, Put(b, L(6n+l), Nt.Ins.set{Nt.Reg.hp(), Plus(Reg(Nt.Reg.hp()), N(8n)), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, L(9n+l), L(3n+l)}}})))))))})}))))), old))
  Nt.Ins.let{Op1(Nt.Op.adr{}, a), Get(p, Get(b, Eq(Adr(0n, L(2n+l)), p, If1(Nt.Test.data{}, t, old, whole), old)))}

# the flat array in the local 0 with the value of the local 2 in place of the element that the local 3
# has. The local 1 is of no use
def Tree.set() -> Nt.Ins:
  +a = L(0n)
  +v = L(2n)
  +i = L(3n)
  +down = Go(Rt.tree.down(), [a, Sl.Exp.count(a), i, v, W(Nt.Wd.nil{})])
  If1(Nt.Test.nil{}, Sl.Exp.scalar(v, W(Nt.Wd.rfl{})), down, Tree.write(a, i, v, 4n, down))

# a, n, v, i: a with v in place of the element i; or none. The caller has room for the cells
def Fun.tree.put() -> Nt.Fun:
  +a = L(0n)
  +n = L(1n)
  +none = Ret(Nt.Wd.none{})
  Def(Sl.Rt.tree.put(), 4n, If1(Nt.Test.arr{}, a, If.rel(Nt.Rel.eq{}, n, Sl.Exp.count(a), If.rel(Nt.Rel.lt{}, L(3n), n, Tree.set(), none), none),
    Go(Rt.tree.down(), [a, n, L(3n), L(2n), W(Nt.Wd.nil{})])))

# x & (n - 1)
def Exp.wrap(x: Nt.Exp, n: Nt.Exp) -> Nt.Exp:
  Op.u32(Nt.Prim.u32_and{}, x, Op.u32(Nt.Prim.u32_sub{}, n, One()))

# c, with the size of the array a in the local l; or none
def Tree.sized(+a: Nt.Exp, +l: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.tree.size(), [a, One()], If1(Nt.Test.nil{}, L(l), Ret(Nt.Wd.none{}), c)}

# a, x: the element x of the array a, wrapped to its size; or none. The caller has room for a row
def Fun.near.at() -> Nt.Fun:
  +a = L(0n)
  Def(Sl.Rt.near.at(), 2n, If1(Nt.Test.arr{}, a, Nt.Ins.let{Exp.wrap(L(1n), Sl.Exp.count(a)), Tree.read(a, L(2n), 3n)},
    Tree.sized(a, 2n, Go(Sl.Rt.tree.at(), [a, L(2n), Exp.wrap(L(1n), L(2n))]))))

# a, x, v: a with v in place of the same element; or none. The caller has room for the cells
def Fun.near.put() -> Nt.Fun:
  +a = L(0n)
  Def(Sl.Rt.near.put(), 3n, If1(Nt.Test.arr{}, a, Nt.Ins.let{Exp.wrap(L(1n), Sl.Exp.count(a)), Tree.set()},
    Tree.sized(a, 3n, Nt.Ins.call{Sl.Rt.tree.at(), [a, L(3n), Exp.wrap(L(1n), L(3n))], If1(Nt.Test.none{}, L(4n), Ret(Nt.Wd.none{}),
      Go(Rt.tree.down(), [a, L(3n), Exp.wrap(L(1n), L(3n)), L(2n), W(Nt.Wd.nil{})]))})))

# a flat array that has the element i gets one version more, when it can hold v
def Fun.tree.down() -> Nt.Fun:
  +a = L(0n)
  +n = L(1n)
  +i = L(2n)
  +v = L(3n)
  +none = Ret(Nt.Wd.none{})
  Def(Rt.tree.down(), 5n, If1(Nt.Test.arr{}, a, If.rel(Nt.Rel.eq{}, n, Sl.Exp.count(a), If.rel(Nt.Rel.lt{}, i, n,
      If1(Nt.Test.nil{}, Sl.Exp.kept(v, W(Nt.Wd.rfl{})), Tree.split(5n), Nt.Ins.call{Sl.Rt.array.set(), [a, Sl.Exp.num(i), v], If1(Nt.Test.none{}, L(5n), Tree.split(6n),
        Nt.Ins.set{Nt.Reg.hp(), Plus(Reg(Nt.Reg.hp()), N(8n)), Go(Rt.tree.up(), [L(5n), L(4n)])})}), none), none),
    If1(Nt.Test.exact{Sl.Name.leaf(), 1n}, a, If.rel(Nt.Rel.eq{}, n, One(), If.rel(Nt.Rel.eq{}, i, W(Sl.Wd.of(Fl.Val.u32{0})), Tree.leaf(5n), none), none),
      If1(Nt.Test.exact{Sl.Name.node(), 2n}, a, Tree.half(n, 5n, Tree.push(5n, Nt.Exp.load{a, 0n}, Nt.Exp.load{a, 1n})), none))))

def Fun.tree.up() -> Nt.Fun:
  +a = L(0n)
  +p = L(1n)
  +b = {Nt.Exp.load{p, 0n} : Nt.Exp}
  +next = Go(Rt.tree.up(), [L(2n), Nt.Exp.load{p, 1n}])
  Def(Rt.tree.up(), 2n, If1(Nt.Test.exact{Sl.Name.tuple(), 2n}, p, Nt.Ins.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, [a, b], next},
    If1(Nt.Test.exact{Sl.Name.leaf(), 2n}, p, Nt.Ins.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, [b, a], next}, Nt.Ins.ret{a})))

def Funs.array(+y: Layout, +z: Nat) -> List<&2, Nt.Fun>:
  [Fun.leaf(), Fun.array.get(), Fun.array.old(), Fun.array.set(), Fun.array.room(), Fun.array.copy(), Fun.array.all(), Fun.array.seal(), Fun.array.new(), Fun.node(),
    Fun.array.join(), Fun.array.fill(), Fun.array.find(), Fun.array.cell(), Fun.array.fine(), Fun.array.put(), Fun.array.move(), Fun.array.shape(),
    Fun.array.high(), Fun.array.find.gap(), Fun.tidy(y, z), Fun.tidy.sweep(y, z), Fun.tidy.clear(), Fun.tidy.scan(), Fun.tidy.next(), Fun.tidy.live(), Fun.tidy.walk(y, z), Fun.array.take(), Fun.array.log(), Fun.tidy.heal(), Fun.array.chunk(), Fun.follow(), Fun.tree.size(), Fun.tree.at(), Fun.tree.put(), Fun.tree.down(), Fun.tree.up(), Fun.near.at(), Fun.near.put()]

# The host
# --------
#
# A turn: the host calls Rt.alloc, puts its bytes there and calls Rt.run,
# which gives the status, and the bytes of the program at the word 0.

def Bottom.frame() -> Nat:
  2n

# where the old space ends, or its start when it is small
def Exp.settled(+y: Layout) -> Nt.Exp:
  +top = Reg(Nt.Reg.top())
  Nt.Exp.if{Nt.Test.lt{}, top, A(Nat.add(Layout.slack(y), Layout.old(y))), A(Layout.old(y)), top}

# where the next collection of the old space starts: where its young part does, or at the
# start of all when the other part has grown past Reg.full; twice as far for a turn with an
# input, since a host that has none can wait. n is the size of the input
def Exp.stale(+y: Layout, n: Nt.Exp) -> Nt.Exp:
  +from = Reg(Nt.Reg.from())
  +half = Op1(Nt.Op.half{}, Nt.Exp.op{Nt.Op.add{}, Span(A(0n), from), N(Layout.old(y))})
  Nt.Exp.if{Nt.Test.lt{}, Nt.Exp.if{Nt.Test.eq{}, n, N(0n), from, Plus(A(0n), half)}, Reg(Nt.Reg.full()), from, A(Layout.old(y))}

# n: the address of room for n bytes, and past it for the list of them; none when there is
# no more memory. What the last turn left in the old space moves together, and is not
# young from then on. The list counts as young cells that have moved already: nearly all of
# it lives at the first collection of the turn
def Fun.alloc(+y: Layout) -> Nt.Fun:
  Def(Rt.alloc(), 1n, Lt(N(Layout.input(y)), L(0n), Ret(Nt.Wd.none{}), Nt.Ins.let{Op1(Nt.Op.words{}, L(0n)),
    Nt.Ins.call{Rt.reserve(), [N(1n)], If1(Nt.Test.none{}, L(2n), Ret(Nt.Wd.none{}), Nt.Ins.store{L(2n), 0n, Reg(Nt.Reg.next()),
      Nt.Ins.set{Nt.Reg.from(), Exp.stale(y, L(0n)), Nt.Ins.set{Nt.Reg.to(), A(0n),
        Nt.Ins.call{Rt.tidy(), [L(2n), N(1n), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, L(0n), L(0n)}, L(1n)}, A(0n)],
          If1(Nt.Test.none{}, L(3n), Ret(Nt.Wd.none{}),
            Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Span(Reg(Nt.Reg.from()), Reg(Nt.Reg.top())), Nt.Exp.op{Nt.Op.add{}, L(0n), L(0n)}}, Nt.Ins.set{Nt.Reg.to(), Exp.wide(y, L(4n)),
              Nt.Ins.set{Nt.Reg.from(), Exp.settled(y), Nt.Ins.set{Nt.Reg.next(), Nt.Exp.load{L(3n), 0n},
                Nt.Ins.let{Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Plus(L(5n), L(1n)), Nt.Ins.ret{L(5n)}}}}}}})}}}})}}))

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
  +k = W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Bottom.frame(), False{}})
  Def(Rt.turn(), 1n, If1(Nt.Test.nil{}, Reg(Nt.Reg.next()), Go(Rt.start(), [L(0n), k]),
    Sl.Ins.app(False{}, Reg(Nt.Reg.next()), L(0n), k)))

# bind e as a constructor, with the quantity Q1 all along
def Ctor(+e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.strict(), [e], c}

# whether e is the constructor k with n fields
def If.ctor(k: List<&2, Word(8n)>, n: Nat, e: Nt.Exp, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  If1(Nt.Test.exact{k, n}, e, h, m)

# where the bytes of the program go: past the cells that Rt.strict makes
def Exp.free(+y: Layout) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Reg(Nt.Reg.lim()), A(Layout.lim(y)), Reg(Nt.Reg.top()), Plus(Reg(Nt.Reg.hp()), N(Layout.spare(y)))}

# v, the bottom frame: end the turn with the value v
def Fun.done(+y: Layout) -> Nt.Fun:
  +ask = Sn.Session.name.do()
  Def(Sl.Rt.done(), 2n, Ctor(L(0n), If.ctor(ask, 2n, L(2n),
    Nt.Ins.let{Nt.Exp.field{ask, L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{ask, L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), L(4n),
      Go(Rt.output(), [L(3n), Exp.free(y), N(0n), W(Nt.Status.more())])}}},
    Go(Rt.output(), [L(0n), Exp.free(y), N(0n), W(Nt.Status.ok())]))))

# put the byte at the local 7, then go on with the list at the local 6
def Output.put() -> Nt.Ins:
  Nt.Ins.put{L(1n), L(2n), L(7n), Go(Rt.output(), [L(6n), L(1n), Nt.Exp.op{Nt.Op.add{}, L(2n), N(1n)}, L(3n)])}

# v, a, x, st: put the bytes of the list v at a, from the byte x on; then end
# with the status st. An empty output is at the address 0, since a can be the end
# of the largest memory, which does not fit in a slot
def Fun.output() -> Nt.Fun:
  +con = Pg.Program.name.con()
  Def(Rt.output(), 4n, Ctor(L(0n), If.ctor(con, 2n, L(4n),
    Nt.Ins.let{Nt.Exp.field{con, L(4n), 0n}, Nt.Ins.let{Nt.Exp.field{con, L(4n), 1n},
      Nt.Ins.fix{Nt.Test.num{Nt.Num.word{8n}}, L(5n), Sl.Exp.any(), L(5n), Rt.byte(), [L(5n)],
        Nt.Ins.let{Nt.Exp.op{Nt.Op.at{}, L(1n), L(2n)}, Lt(L(8n), Reg(Nt.Reg.end()), Output.put(),
          Nt.Ins.call{Rt.ensure(), [Plus(L(8n), N(1n))], If1(Nt.Test.none{}, L(9n), Ret(Nt.Status.memory()), Output.put())})}}}},
    If.ctor(Pg.Program.name.nil(), 0n, L(4n),
      Nt.Ins.store{A(0n), 0n, Nt.Exp.op{Nt.Op.slot{}, Nt.Exp.if{Nt.Test.eq{}, L(2n), N(0n), A(0n), L(1n)}, L(2n)}, Nt.Ins.ret{L(3n)}},
      Sl.Ins.stuck()))))

# w: the Word of 8 bits that w is, or none
def Fun.byte() -> Nt.Fun:
  Def(Rt.byte(), 1n, Go(Rt.bits(), [L(0n), W(Nt.Wd.word{0n, WNil{}}), N(8n)]))

# w, b, n: the bits b, then the n bits of w
def Fun.bits() -> Nt.Fun:
  +wnil = Pg.Program.name.wnil()
  +wcon = Pg.Program.name.wcon()
  +no = Ret(Nt.Wd.none{})
  Def(Rt.bits(), 3n, Eq(L(2n), N(0n),
    Ctor(L(0n), If.ctor(wnil, 0n, L(3n), Nt.Ins.ret{L(1n)}, no)),
    Ctor(L(0n), If.ctor(wcon, 2n, L(3n),
      Nt.Ins.let{Nt.Exp.field{wcon, L(3n), 0n}, Nt.Ins.let{Nt.Exp.field{wcon, L(3n), 1n},
        Nt.Ins.call{Rt.bit(), [L(4n)], If1(Nt.Test.none{}, L(6n), no,
          Go(Rt.bits(), [L(5n), Nt.Exp.op{Nt.Op.snoc{}, L(6n), L(1n)}, Sub(L(2n), N(1n))]))}}},
      no))))

# w: the Bool that w is, or none
def Fun.bit() -> Nt.Fun:
  +yes = Nt.Name.bool(True{})
  +no = Nt.Name.bool(False{})
  Def(Rt.bit(), 1n, Ctor(L(0n), If.ctor(yes, 0n, L(1n), Ret(Nt.Wd.ctor{yes}),
    If.ctor(no, 0n, L(1n), Ret(Nt.Wd.ctor{no}), Ret(Nt.Wd.none{})))))

# All of them
# -----------

# z: the least number of words that arrays take between two sweeps
def Runtime.funs.with(+y: Layout, +z: Nat) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, [
    Fun.done(y), Norm.of(Sl.Rt.norm(), 0n, Plus(L(2n), N(Sl.Row.most())), Fl.Norm.room(), Nt.Wd.none{}), Fun.split(), Fun.min(), Fun.eval(), Fun.apply(False{}), Fun.apply(True{}), Fun.stuck(),
    Fun.ensure(y), Fun.copy(), Fun.move(), Fun.scan(), Fun.slide(), Fun.reserve(y), Fun.reserve.from(y), Fun.gather(y),
    Fun.room(y), Fun.major(y), Fun.box(Nt.Special.succ{}, Nt.Name.succ(), 1n), Fun.fields(), Fun.chain(), Fun.call(False{}), Fun.call(True{}), Fun.alloc(y),
    Fun.run(), Fun.input(), Fun.turn(), Fun.output(), Fun.byte(), Fun.bits(), Fun.bit(),
    Norm.of(Rt.strict(), 1n, A(Strict.fields()), 0n, Nt.Wd.odd{Pg.Program.name.unit()})],
    List.append(&2, Nt.Fun, Sl.Home.funs(Fl.Rt.blocks()),
      Con{Fun.box(Nt.Special.wcon{}, Pg.Program.name.wcon(), 2n), Con{Fun.box(Nt.Special.u32{}, Nt.Name.u32(), 1n),
        List.append(&2, Nt.Fun, Funs.collect(25n, 0n), List.append(&2, Nt.Fun, Sl.Home.funs(Fl.Rt.lists()), Con{Fun.head(), Con{Fun.tail(), Con{Fun.cons(), List.append(&2, Nt.Fun, Funs.array(y, z), Funs.collect(16n, 25n))}}}))}}))

def Runtime.funs.of(+y: Layout) -> List<&2, Nt.Fun>:
  Runtime.funs.with(y, Sweep.pages())

def Runtime.funs() -> List<&2, Nt.Fun>:
  Runtime.funs.of(Layout.main())

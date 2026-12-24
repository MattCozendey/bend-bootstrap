# collector: what a collection keeps, and how much memory it needs
# ================================================================
#
# Rt.collect and Rt.alloc of ../impl.bend, as Ins.run of Native runs them. A
# value is a tree here, without addresses: a collection moves its cells, and
# gives words that hold the same trees.
#
# A collection happens at two places:
#   Rt.collect  at the start of a function that asks for room (Select's Fun.of).
#               It keeps the words of this function, and the last one, a frame,
#               holds all that the run needs later. It forgets Reg.next, which
#               nothing reads between Rt.turn and Rt.done.
#   Rt.alloc    between two turns. It keeps Reg.next, the only word that the
#               next turn needs.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt

def And(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def Alt(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

# Trees
# -----

# what a word holds; a cell that two words point to is there twice
type Tree is Data:
  # a word that is no pointer
  Tree.leaf{w: Nt.Wd}
  # a pointer to a cell of the kind t with the words xs; d: the value is Data
  Tree.cell{t: Nt.Cell, d: Bool, xs: Tree}
  # a list of words
  Tree.nil{}
  Tree.con{x: Tree, xs: Tree}

# how many words the list xs has
def Tree.count(xs: Tree) -> Nat:
  match xs:
    case Tree.con{_, rest}:
      1n+Tree.count(rest)
    case _:
      0n

# the words of all cells of x
def Tree.words(x: Tree) -> Nat:
  match x:
    case Tree.cell{_, _, +xs}:
      Nat.add(Tree.count(xs), Tree.words(xs))
    case Tree.con{z, xs}:
      Nat.add(Tree.words(z), Tree.words(xs))
    case _:
      0n

# Cells
# -----

# n words at the address a. In the list of the cells of the old space, one with no words is
# a mark: the cells from its address on are young, and those below it are not. A cell that
# is not young points to no young one
type Spot is Data:
  Spot{a: Nat, n: Nat}

# the cells ps, the last one first, lie between the addresses lo and hi, and no
# two of them overlap
def Spots.fit(ps: List<&2, Spot>, +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Le(lo, hi)
    case Con{Spot{+a, +n}, rest}:
      And(Le(1n, n), And(Le(Nat.add(n, a), hi), Spots.fit(rest, lo, a)))

# the old space: the cells ps, the last one first, lie between lo and hi, and no two of
# them overlap. The young ones are those from the address b on: with no mark, all of them
def Spots.aged(ps: List<&2, Spot>, +lo: Nat, +hi: Nat, +b: Nat) -> Data:
  match ps:
    case Nil{}:
      And({b == lo : Nat}, Le(lo, hi))
    case Con{Spot{+a, 0n}, rest}:
      And({b == a : Nat}, And(Le(a, hi), Spots.fit(rest, lo, a)))
    case Con{Spot{+a, 1n+(+n)}, rest}:
      And(Le(Nat.add(1n+n, a), hi), Spots.aged(rest, lo, a, b))

# whether the address a lies below the mark of ps
def Spots.below(ps: List<&2, Spot>, +a: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Spot{b, 0n}, _}:
      Nat.is_lt(a, b)
    case Con{Spot{_, 1n+_}, rest}:
      Spots.below(rest, a)

# the cells of ps that are not young
def Spots.past(ps: List<&2, Spot>) -> List<&2, Spot>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Spot{_, 0n}, rest}:
      rest
    case Con{Spot{_, 1n+_}, rest}:
      Spots.past(rest)

# the cells of the old space ps that its cell at the address a may point to
def Spots.gen(+ps: List<&2, Spot>, +a: Nat) -> List<&2, Spot>:
  Bool.pick(List<&2, Spot>, Spots.below(ps, a), Spots.past(ps), ps)

# one of the cells ps has n words at the address a
def Spots.has(ps: List<&2, Spot>, +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Spot{b, m}, rest}:
      Alt(And({b == a : Nat}, {m == n : Nat}), Spots.has(rest, a, n))

# whether w is a value with no cell or the first word of a cell, which a
# collection copies as it is
def Wd.is_plain(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _}:
      False{}
    case Nt.Wd.none{}:
      False{}
    case Nt.Wd.fwd{_}:
      False{}
    case Nt.Wd.adr{_}:
      False{}
    case Nt.Wd.num{_}:
      False{}
    case Nt.Wd.slot{_, _}:
      False{}
    case Nt.Wd.raw{_}:
      False{}
    case Nt.Wd.flat{_, _}:
      False{}
    case _:
      True{}

# the words from the address a on are the leaves xs
def Holds.leaves(xs: Tree, +m: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match xs:
    case Tree.nil{}:
      Unit
    case Tree.con{Tree.leaf{w}, rest}:
      And({w == Nt.Mem.get(m, a) : Nt.Wd}, Holds.leaves(rest, m, 1n+a))
    case _:
      Empty

# where a tree is: in one word, or, for a list, in the words from an address on
type At is Data:
  At.word{w: Nt.Wd}
  At.list{a: Nat}

# the tree x is at p in the memory m, whose nursery has the cells new and whose old
# space has the cells old. A cell of the old space points to no cell of the nursery, one
# that is not young to no young one, and the bottom frame, a cell of two words that is in
# neither space, to none at all
def Holds.at(x: Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Spot>, +old: List<&2, Spot>, p: At) -> Data:
  match x p:
    case Tree.leaf{v} At.word{+u}:
      And({v == u : Nt.Wd}, {Wd.is_plain(u) == True{} : Bool})
    case Tree.cell{t, d, +xs} At.word{Nt.Wd.ptr{+u, e, +a}}:
      +n = Tree.count(xs)
      And({t == u : Nt.Cell}, And({d == e : Bool},
        And({Nt.Op.size.of(u, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, And(Le(1n, n),
          Alt(And(Spots.has(new, a, n), Holds.at(xs, m, new, old, At.list{a})),
            Alt(And(Spots.has(old, a, n), Holds.at(xs, m, Nil{}, Spots.gen(old, a), At.list{a})),
              And({u == Nt.Cell.frame{} : Nt.Cell}, And({a == Rt.Bottom.frame() : Nat}, And({n == 2n : Nat}, Holds.leaves(xs, m, a))))))))))
    case Tree.nil{} At.list{_}:
      Unit
    case Tree.con{z, xs} At.list{+a}:
      And(Holds.at(z, m, new, old, At.word{Nt.Mem.get(m, a)}), Holds.at(xs, m, new, old, At.list{1n+a}))
    case _ _:
      Empty

# the word w holds the tree x, which is no list
def Holds(x: Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Spot>, +old: List<&2, Spot>, w: Nt.Wd) -> Data:
  Holds.at(x, m, new, old, At.word{w})

# the words from the address a on hold the trees of the list xs
def Holds.list(xs: Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Spot>, +old: List<&2, Spot>, a: Nat) -> Data:
  Holds.at(xs, m, new, old, At.list{a})

# the words ws hold the trees of the list xs
def Holds.all(xs: Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Spot>, +old: List<&2, Spot>, ws: List<&2, Nt.Wd>) -> Data:
  match xs ws:
    case Tree.nil{} Nil{}:
      Unit
    case Tree.con{x, rest} Con{w, more}:
      And(Holds(x, m, new, old, w), Holds.all(rest, m, new, old, more))
    case _ _:
      Empty

# States
# ------

# the registers of a state (Nt.Reg)
type Regs is Data:
  Regs{hp: Nat, lim: Nat, from: Nt.Wd, to: Nt.Wd, top: Nat, full: Nat, end: Nat, next: Nt.Wd}

def Regs.words(r: Regs) -> List<&2, Nt.Wd>:
  match r:
    case Regs{hp, lim, from, to, top, full, end, next}:
      [Nt.Wd.adr{hp}, Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next]

def Regs.hp(r: Regs) -> Nat:
  match r:
    case Regs{hp, _, _, _, _, _, _, _}:
      hp

def Regs.end(r: Regs) -> Nat:
  match r:
    case Regs{_, _, _, _, _, _, end, _}:
      end

def Regs.next(r: Regs) -> Nt.Wd:
  match r:
    case Regs{_, _, _, _, _, _, _, next}:
      next

# the address in a register, which has one between collections
def Wd.place(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.adr{a}:
      a
    case _:
      0n

# the cells old lie between lo and hi. from: the address of the young ones; to: how far they
# may get before a collection moves them, which can be any address
def Regs.aged(+from: Nt.Wd, +to: Nt.Wd, old: List<&2, Spot>, +lo: Nat, +hi: Nat) -> Data:
  And({from == Nt.Wd.adr{Wd.place(from)} : Nt.Wd}, And({to == Nt.Wd.adr{Wd.place(to)} : Nt.Wd}, Spots.aged(old, lo, hi, Wd.place(from))))

# new cells go to the nursery
def Regs.in_nursery(+y: Rt.Layout, r: Regs, +new: List<&2, Spot>, +old: List<&2, Spot>) -> Data:
  match r:
    case Regs{+hp, lim, +from, +to, +top, _, end, _}:
      And({lim == Rt.Layout.lim(y) : Nat}, And(Spots.fit(new, Rt.Layout.start(y), hp), And(Le(hp, Rt.Layout.old(y)),
        And(Regs.aged(from, to, old, Rt.Layout.old(y), top), Le(top, end)))))

# new cells go to a room at the end of the old space, since a function asked for
# more than the nursery has. The room is a part of the old space, and the nursery
# is empty
def Regs.in_room(+y: Rt.Layout, r: Regs, new: List<&2, Spot>, +old: List<&2, Spot>) -> Data:
  match r:
    case Regs{+hp, +lim, +from, +to, _, _, end, _}:
      And(Le(Rt.Layout.old(y), lim), And({new == Nil{} : List<&2, Spot>}, And(Regs.aged(from, to, old, Rt.Layout.old(y), hp),
        And(Le(hp, Nat.add(Rt.Layout.spare(y), lim)), Le(Nat.add(Rt.Layout.spare(y), lim), end)))))

def Regs.fit(+y: Rt.Layout, +r: Regs, +new: List<&2, Spot>, +old: List<&2, Spot>) -> Data:
  Alt(Regs.in_nursery(y, r, new, old), Regs.in_room(y, r, new, old))

# the most pages of a memory: its addresses have 32 bits
def Pages.most() -> U32:
  65536

# the state s between two functions: its registers are r, and its heap has the
# cells new in the nursery and the cells old in the old space
def Heap(+y: Rt.Layout, s: Nt.State, +r: Regs, +new: List<&2, Spot>, +old: List<&2, Spot>) -> Data:
  match s:
    case Nt.State{_, gs, +pages, +max, _}:
      And({gs == Regs.words(r) : List<&2, Nt.Wd>}, And(Regs.fit(y, r, new, old),
        And({Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, And(Le(pages, max), Le(max, U32.to_nat(Pages.most()))))))

def State.mem(s: Nt.State) -> List<&2, Nt.Wd>:
  match s:
    case Nt.State{m, _, _, _, _}:
      m

def State.max(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, _, max, _}:
      max

# the registers that a module starts with (Link)
def Start.regs(+y: Rt.Layout) -> Regs:
  +full = Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))
  Regs{Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.old(y)}, Nt.Wd.adr{full}, Rt.Layout.old(y), full,
    Nat.mul(Rt.Layout.pages(y), Nt.Page.words()), Nt.Wd.nil{}}

# the state before the first turn, on an engine that gives a memory at most max
# pages and has the answers oks to grows
def Start.state(+y: Rt.Layout, max: Nat, oks: List<&2, Bool>) -> Nt.State:
  Nt.State{Nil{}, Regs.words(Start.regs(y)), Rt.Layout.pages(y), max, oks}

# Memory
# ------

# what is known of a run: nothing; or that each collection finds at most l words
# of cells and asks for at most m words of room, that the engine grants each
# grow, and that it has the memory for this
type Lim is Data:
  Lim.none{}
  Lim.most{l: Nat, m: Nat}

# the most words that a function takes, which are what a collection starts from
def Roots.most() -> Nat:
  24n

# the largest Reg.full
def Full.most(+y: Rt.Layout, l: Nat) -> Nat:
  +x = Nat.add(Roots.most(), l)
  Nat.add(Rt.Layout.old(y), Nat.add(x, Nat.add(Nt.Nat.half(x), Rt.Layout.slack(y))))

# the words of memory for such a run. Rt.major asks for room for a second copy
# of the old space, which can have 3/2 l words, before it knows what is garbage
def Need.fixed(+y: Rt.Layout) -> Nat:
  Nat.add(Rt.Layout.old(y), Nat.add(Nat.mul(2n, Nat.add(Rt.Layout.slack(y), Nat.add(Rt.Layout.nursery(y), Rt.Layout.spare(y)))),
    Nat.add(Nat.mul(6n, Roots.most()), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()))))

def Need.words(+y: Rt.Layout, +l: Nat, +m: Nat) -> Nat:
  Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, m), Need.fixed(y)))

# an engine of max pages with the answers oks is one of q
def Lim.grants(+y: Rt.Layout, q: Lim, max: Nat, oks: List<&2, Bool>) -> Data:
  match q:
    case Lim.none{}:
      Unit
    case Lim.most{l, m}:
      And({oks == Nil{} : List<&2, Bool>}, Le(Need.words(y, l, m), Nat.mul(max, Nt.Page.words())))

# the memory is there to collect an old space that ends at a: Rt.reserve and Rt.major
# need no grow then
def Regs.ready(+y: Rt.Layout, +a: Nat, +end: Nat) -> Data:
  Le(Nat.add(Nat.add(a, a), Rt.Layout.again(y)), Nat.add(Rt.Layout.old(y), end))

# the old space of r is as large as q allows: it ends at m + Reg.full at most, or the
# memory is there to collect it
def Lim.bounds(+y: Rt.Layout, q: Lim, r: Regs) -> Data:
  match q r:
    case Lim.none{} _:
      Unit
    case Lim.most{l, +m} Regs{_, +lim, _, _, +top, +full, +end, _}:
      And(Le(full, Full.most(y, l)), Alt(And(Le(top, Nat.add(m, full)), Le(lim, Nat.add(m, full))), And(Regs.ready(y, top, end), Regs.ready(y, lim, end))))

def Lim.fits(+y: Rt.Layout, +q: Lim, s: Nt.State, r: Regs) -> Data:
  match s:
    case Nt.State{_, _, _, max, oks}:
      And(Lim.grants(y, q, max, oks), Lim.bounds(y, q, r))

# a collection for the trees xs that asks for a words of room is one of q
def Lim.asks(q: Lim, xs: Tree, a: Nat) -> Data:
  match q:
    case Lim.none{}:
      Unit
    case Lim.most{l, m}:
      And(Le(Tree.words(xs), l), Le(a, m))

# whether the engine refuses a grow
def Answers.refuse(oks: List<&2, Bool>) -> Bool:
  match oks:
    case Nil{}:
      False{}
    case Con{ok, rest}:
      Bool.not(ok) || Answers.refuse(rest)

# why the run from the state s ended with the state t for want of memory: the
# engine refused to grow it, or its limit is reached. Lim.most excludes both
def Lim.passed(+y: Rt.Layout, q: Lim, s: Nt.State, t: Nt.State) -> Data:
  match q s t:
    case Lim.none{} Nt.State{_, _, _, _, oks} Nt.State{_, _, pages, max, _}:
      Alt({Answers.refuse(oks) == True{} : Bool}, Lt(max, Nat.add(Rt.Layout.grow(y), pages)))
    case Lim.most{_, _} _ _:
      Empty

# Runs
# ----

# fs has each of the functions ds under its name
def Funs.in(ds: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Nt.Fun{+f, n, c}, rest}:
      And({Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}, Funs.in(rest, fs))

# the function f of the program fs with the words ws, as Ins.jump, Ins.call and
# the host run it
def Fn.run(+p: Nat, f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(p, c, ws, s, fs))

# the function that the word x names, as Ins.goto runs it
def Wd.run(+p: Nat, x: Nt.Wd, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(p, c, ws, s, fs))

# enough steps for a collection in a memory of at most max pages, whatever the
# engine answers
def Steps(max: Nat) -> Nat:
  Nat.add(64n, Nat.double(Nat.mul(max, Nt.Page.words())))

# the run r, which had p steps, is e; or p was too small
def Runs(+p: Nat, max: Nat, +r: Nt.Res, e: Nt.Res) -> Data:
  Alt({r == e : Nt.Res}, And({r == Nt.Res.more{} : Nt.Res}, Lt(p, Steps(max))))

# the most words of room that a function may ask for: a sum of addresses and of
# these has 32 bits
def Ask.most() -> U32:
  1073741824

# how a collection ends
type End is Data:
  # with the words ws and the state s, as in Heap
  End.goes{ws: List<&2, Nt.Wd>, s: Nt.State, r: Regs, new: List<&2, Spot>, old: List<&2, Spot>}
  # with no more memory
  End.full{s: Nt.State}

# there is room for a words
def Regs.room(r: Regs, a: Nat) -> Data:
  match r:
    case Regs{hp, lim, _, _, _, _, _, _}:
      Le(Nat.add(a, hp), lim)

# e is an end of a collection from the state s, for the trees xs and a words of
# room: the words hold these trees, and there is the room. The memory of arrays stays
def End.is(+y: Rt.Layout, e: End, +xs: Tree, +a: Nat, +q: Lim, +s: Nt.State) -> Data:
  match e:
    case End.goes{ws, +t, +r, +new, +old}:
      And(Heap(y, t, r, new, old), And(Holds.all(xs, State.mem(t), new, old, ws), And(Regs.room(r, a),
        And({State.max(t) == State.max(s) : Nat}, And({Nt.Mem.get(State.mem(t), Nt.Flat.at()) == Nt.Mem.get(State.mem(s), Nt.Flat.at()) : Nt.Wd}, Lim.fits(y, q, t, r))))))
    case End.full{t}:
      Lim.passed(y, q, s, t)

# the run after Rt.collect, which goes on with the function f
def End.collected(e: End, +p: Nat, f: Nt.Fn, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case End.goes{ws, s, _, _, _}:
      Wd.run(p, Nt.Wd.hdr{0n, f}, ws, s, fs)
    case End.full{s}:
      Nt.Res.ret{Nt.Status.memory(), s}

# the run after Rt.alloc: the address of the room for b bytes, and hp is past it
def End.alloced(e: End, b: Nat) -> Nt.Res:
  match e:
    case End.goes{_, s, +r, _, _}:
      Nt.Res.ret{Nt.Wd.adr{Regs.hp(r)}, Nt.State.set(s, Nt.Reg.hp(), Nt.Wd.adr{Nat.add(Nt.Byte.words(b), Regs.hp(r))})}
    case End.full{s}:
      Nt.Res.ret{Nt.Wd.none{}, s}

# the word that Rt.alloc keeps is in Reg.next
def End.next(e: End) -> Data:
  match e:
    case End.goes{ws, _, r, _, _}:
      {ws == [Regs.next(r)] : List<&2, Nt.Wd>}
    case End.full{_}:
      Unit

# the room that Rt.alloc asks for: b bytes, and the cells of the list of them
def Alloc.words(+b: Nat) -> Nat:
  Nat.add(Nt.Byte.words(b), Nat.add(b, b))

# the most words that Layout.again may count: with them the sums of Rt.gather have 32
# bits
def Again.most() -> U32:
  536870912

# what the laws ask of a layout. The nursery lies past the bottom frame and past the fields
# that Rt.strict gives. Past the room for cells there are words for one run of Rt.split,
# which Rt.norm may call. The last facts: no memory has room for an input that is larger
# than the most that the host may give; and the nursery is not small compared to a grow,
# and not too large
def Layout.fine(+y: Rt.Layout) -> Data:
  And(Le(Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y)), And(Le(Fl.Split.room(), Rt.Layout.spare(y)), And(Le(Rt.Layout.spare(y), Rt.Layout.nursery(y)),
    And(Le(Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words())), And(Lt(0n, Rt.Layout.grow(y)),
      And(Le(Rt.Layout.slack(y), U32.to_nat(Ask.most())), And(Le(Alloc.words(Rt.Layout.input(y)), U32.to_nat(Ask.most())),
        And(Le(Nat.mul(U32.to_nat(Pages.most()), Nt.Page.words()), Nat.mul(4n, 1n+Rt.Layout.input(y))),
          And(Le(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(2n, Rt.Layout.nursery(y))), Le(Rt.Layout.again(y), U32.to_nat(Again.most())))))))))))

# Laws
# ----

# LAW: the layout of a module is fine, and its runs need 3 l + 2 m + 1050000
# words at most
law layout:
  And(Layout.fine(Rt.Layout.main()), Le(Need.fixed(Rt.Layout.main()), U32.to_nat(1050000)))

# LAW: before the first turn the heap is empty, and in the bounds of q
law start:
  for +y: Rt.Layout
  for +fine: Layout.fine(y)
  for +max: Nat
  for +oks: List<&2, Bool>
  for few: Le(Rt.Layout.pages(y), max)
  for most: Le(max, U32.to_nat(Pages.most()))
  for +q: Lim
  for grants: Lim.grants(y, q, max, oks)
  And(Heap(y, Start.state(y, max, oks), Start.regs(y), Nil{}, Nil{}), Lim.fits(y, q, Start.state(y, max, oks), Start.regs(y)))

# LAW: when a function f of n words asks for a words of room, it goes on with
# words that hold the same trees, and with the room; or the run ends with the
# status that says that there is no more memory, which the bounds of
# Lim.most exclude. The end is the same for each number of steps p that is
# large enough
law collect:
  for +y: Rt.Layout
  for +fine: Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Funs.in(Rt.Runtime.funs.of(y), fs)
  for +s: Nt.State
  for +r: Regs
  for +new: List<&2, Spot>
  for +old: List<&2, Spot>
  for +heap: Heap(y, s, r, new, old)
  for +n: Nat
  for few: Le(n, Roots.most())
  for +ws: List<&2, Nt.Wd>
  for all: {List.length(&2, Nt.Wd, ws) == n : Nat}
  for +xs: Tree
  for +holds: Holds.all(xs, State.mem(s), new, old, ws)
  for +a: Nat
  for small: Le(a, U32.to_nat(Ask.most()))
  for +f: Nt.Fn
  for +q: Lim
  for +fits: Lim.fits(y, q, s, r)
  for +asks: Lim.asks(q, xs, a)
  exs e: End
  End.is(y, e, xs, a, q, s) &
    (@+p: Nat -> Runs(p, State.max(s),
      Fn.run(1n+p, Nt.Fn.rt{Sl.Rt.collect(n)}, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}]), s, fs),
      End.collected(e, p, f, fs)))

# LAW: the host gets an address with room for its b bytes and, past them, for
# the cells of the list of them, and Reg.next holds the same tree; or it gets
# none, for want of memory, which the bounds of Lim.most exclude
law alloc:
  for +y: Rt.Layout
  for +fine: Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Funs.in(Rt.Runtime.funs.of(y), fs)
  for +s: Nt.State
  for +r: Regs
  for +new: List<&2, Spot>
  for +old: List<&2, Spot>
  for +heap: Heap(y, s, r, new, old)
  for +x: Tree
  for +holds: Holds(x, State.mem(s), new, old, Regs.next(r))
  for +b: Nat
  for small: Le(b, Rt.Layout.input(y))
  for +q: Lim
  for +fits: Lim.fits(y, q, s, r)
  for +asks: Lim.asks(q, x, Alloc.words(b))
  exs e: End
  End.is(y, e, Tree.con{x, Tree.nil{}}, Alloc.words(b), q, s) & End.next(e) &
    (@+p: Nat -> Runs(p, State.max(s), Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], s, fs), End.alloced(e, b)))

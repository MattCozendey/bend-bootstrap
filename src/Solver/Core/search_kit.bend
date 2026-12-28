import Base
import ./store.bend as S
import ./read.bend as R
import ./eval.bend as E
import ./conv.bend as C
import ./check.bend as Ch

# Search kit
# ==========
#
# The store of the core with a memory of the search beside it, and the steps on both. Nothing here is trusted:
# the core checks each body that the search proposes.
#
# The memory is one array of numbers. Its parts, each with the place where it begins:
#
#   0       registers (Reg.*)
#   1024    the nodes of the classes, 16 numbers each: at most 512
#   16384   the finder of the nodes, by their terms: 4096 places of 2 numbers
#   32768   the finder of calls with the same parts: 4096 places of 2 numbers
#   65536   the normal forms: 16384 places of 3 numbers
#   131072  values of closed types: 64 places of 16 numbers
#   262144  for each name of the book its first entry in the laws
#   524288  the laws by the head of a side: 16 numbers each (Entry of search_law.bend), in 2^21 numbers in all

type Q is Type:
  Q{s: S.St, m: Array<U32>}

# Steps
# -----

# goes on with the result of a step
def On(-R: Type, r: Q & U32, k: Q -> U32 -> R) -> R:
  (q, x) = r
  k(q, x)

def If(-R: Type, c: Bool, q: Q, t: Q -> R, f: Q -> R) -> R:
  match c:
    case True{}:
      t(q)
    case False{}:
      f(q)

def Q.of(r: S.St & U32, m: Array<U32>) -> Q & U32:
  (s, x) = r
  (Q{s, m}, x)

def Q.is(r: S.St & Bool, m: Array<U32>) -> Q & U32:
  (s, ok) = r
  (Q{s, m}, Bool.pick(U32, ok, 1, 0))

def Q.got(r: Array<U32> & U32, s: S.St) -> Q & U32:
  (m, x) = r
  (Q{s, m}, x)

def Q.get(q: Q, i: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.got(Array.get(U32, m, i), s)

def Q.set(q: Q, i: U32, x: U32) -> Q:
  match q:
    case Q{s, m}:
      Q{s, Array.set(U32, m, i, x)}

def Q.left(q: Q) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.St.left(s), m)

def Q.ticked(r: S.St & Bool, m: Array<U32>) -> Q:
  (s, _) = r
  Q{s, m}

# one step less: each piece of work of the search costs one too, so the steps bound the time
def Q.tick(q: Q) -> Q:
  match q:
    case Q{s, m}:
      Q.ticked(S.St.tick(s), m)

def Q.weak(q: Q, t: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(E.Weak.of(s, t), m)

def Q.inst(q: Q, t: U32, e: List<&2, U32>) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(E.Inst.of(s, t, e), m)

# t with the index 0 for the free variable v
def Q.pick(q: Q, t: U32, v: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(E.Pick.of(s, t, v, 0), m)

# t with u for the free variable v
def Q.swap(q: Q, t: U32, v: U32, u: U32) -> Q & U32:
  On(Q & U32, Q.pick(q, t, v), q => r => Q.inst(q, r, Con{u, Nil{}}))

# whether a and b convert; l: a level above those of their variables
def Q.conv(q: Q, l: U32, a: U32, b: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.is(C.Conv.of(s, l, a, b), m)

# whether the closed term t has the closed type y
def Q.check(q: Q, t: U32, y: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.is(Ch.Check(s, t, y), m)

def Q.app(q: Q, u: U32, f: U32, x: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.Mk.app(s, u, f, x), m)

def Q.tup(q: Q, u: U32, a: U32, b: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.Mk.tup(s, u, a, b), m)

def Q.suc(q: Q, n: U32, x: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.Mk.suc(s, n, x), m)

# a term of the kind k with the parts a and b; d: the binders around b
def Q.two(q: Q, k: U32, u: U32, a: U32, b: U32, d: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.Mk.two(s, k, u, a, b, d), m)

def Q.one(q: Q, k: U32, u: U32, a: U32, d: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.Mk.one(s, k, u, a, d), m)

def Q.three(q: Q, k: U32, a: U32, b: U32, c: U32, d: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.Mk.three(s, k, a, b, c, d), m)

# the λ-match on the label k
def Q.mat(q: Q, k: U32, h: U32, r: U32) -> Q & U32:
  match q:
    case Q{s, m}:
      Q.of(S.Mk.mat(s, k, h, r), m)

def Q.lam(q: Q, u: U32, f: U32) -> Q & U32:
  Q.one(q, S.K.LAM(), u, f, 1)

def Q.prj(q: Q, f: U32) -> Q & U32:
  Q.one(q, S.K.PRJ(), 0, f, 0)

def Q.eql(q: Q, a: U32, b: U32, t: U32) -> Q & U32:
  Q.three(q, S.K.EQL(), a, b, t, 0)

def Q.ann(q: Q, a: U32, t: U32) -> Q & U32:
  Q.two(q, S.K.ANN(), 0, a, t, 0)

# a rewrite by e. The motive p has two binders around it
def Q.rwt(q: Q, e: U32, p: U32, f: U32) -> Q & U32:
  Q.three(q, S.K.RWT(), e, p, f, 2)

# λ over the free variable v
def Q.abst(q: Q, u: U32, t: U32, v: U32) -> Q & U32:
  On(Q & U32, Q.pick(q, t, v), q => r => Q.lam(q, u, r))

def View.on(-R: Type, v: S.View, m: Array<U32>, k: Q -> U32 -> U32 -> U32 -> U32 -> R) -> R:
  match v:
    case S.View{s, u, a, b, c}:
      k(Q{s, m}, U32.and(u, 3), a, b, c)

# the quantity and the parts of t, whose kind has a row
def Row(-R: Type, q: Q, t: U32, k: Q -> U32 -> U32 -> U32 -> U32 -> R) -> R:
  match q:
    case Q{s, m}:
      View.on(R, S.Row.view(s, t), m, k)

def Parts.on(-R: Type, p: S.Parts, m: Array<U32>, k: Q -> U32 -> U32 -> U32 -> R) -> R:
  match p:
    case S.Parts{s, u, a, b}:
      k(Q{s, m}, u, a, b)

# the quantity and the parts of the pair t, also of a successor. The quantity is 3 when it is none
def Parts(-R: Type, q: Q, t: U32, k: Q -> U32 -> U32 -> U32 -> R) -> R:
  match q:
    case Q{s, m}:
      Parts.on(R, S.Parts.of(s, t), m, k)

def Got.on(-R: Type, g: E.Got, m: Array<U32>, k: Q -> U32 -> R) -> R:
  match g:
    case E.Got{s, x, _}:
      k(Q{s, m}, x)

# the body of the def k: 0 for none
def Body(-R: Type, q: Q, k: U32, f: Q -> U32 -> R) -> R:
  match q:
    case Q{s, m}:
      Got.on(R, E.Def.body(s, k), m, f)

# the type of the def k
def Type.of(-R: Type, q: Q, k: U32, f: Q -> U32 -> R) -> R:
  match q:
    case Q{s, m}:
      Got.on(R, E.Def.type(s, k), m, f)

# Kinds
# -----

def is_call(t: U32) -> Bool:
  U32.is_lt(U32.sub(S.Ref.kind(t), 1), 2)

def is_none(x: U32) -> Bool:
  U32.is_zero(x)

def is_some(x: U32) -> Bool:
  Bool.not(U32.is_zero(x))

# a constructor: a label, or a pair
def is_con(+t: U32) -> Bool:
  Bool.or(S.Ref.is_pair(t), S.Ref.is(t, S.K.LAB()))

# Registers
# ---------

# the stamp of this question, and that of these classes
def Reg.ask() -> U32:
  1

def Reg.stamp() -> U32:
  2

# how many nodes there are, whether two classes came together, and the stamp of the finder of calls
def Reg.nodes() -> U32:
  3

def Reg.dirty() -> U32:
  4

def Reg.calls() -> U32:
  5

# the hole: its name, and its place in the book
def Reg.root() -> U32:
  6

def Reg.place() -> U32:
  7

# whether the depth cut something off
def Reg.deep() -> U32:
  8

# how many entries of laws there are
def Reg.laws() -> U32:
  9

# The limits, which are set once: how many nodes the classes have at most, how many laws a node tries in a round,
# how many instances one round makes, and how many rounds a goal gets
def Reg.most() -> U32:
  16

def Reg.tries() -> U32:
  17

def Reg.uses() -> U32:
  18

def Reg.rounds() -> U32:
  19

# how many steps a normal form and a comparison may take
def Reg.norm() -> U32:
  21

def Reg.conv() -> U32:
  22

# how many instances this round may still make
def Reg.room() -> U32:
  20

# the first of the names that no def ever has: the holes of a program that is searched
def Reg.free() -> U32:
  24

# 1 in the first pass: the depth is small, and of the laws only the hole itself is used
def Reg.first() -> U32:
  25

# how many steps the first pass took, and how many it may take
def Reg.took() -> U32:
  26

def Reg.pass() -> U32:
  27

# how many variables a goal is split on in the first pass, one after the other
def Reg.wide() -> U32:
  28

# four registers: the equation of the hole, how many binders it is under, and its evaluated sides (Side.norm of
# search_law.bend)
def Reg.self() -> U32:
  32

# how many small cases hold: those that were counted, and those of the last program that had no hole left
def Reg.count() -> U32:
  29

def Reg.held() -> U32:
  30

# 1: a program that does nothing is passed over (Idle of search_prog.bend)
def Reg.busy() -> U32:
  31

# how many levels of depth a law takes that is not used as a rewrite, and the most of these for one goal
def Reg.price() -> U32:
  36

def Reg.ways() -> U32:
  37

# the steps to compare a goal with one variable of the context, in the first pass
def Reg.near() -> U32:
  38

# 1 when a hypothesis of the goal says that a variable that is below an argument of the goal is a constructor: then
# Known of search_close.bend goes below the arguments of a call
def Reg.subst() -> U32:
  41

# the mark of the last path in the classes
def Reg.marks() -> U32:
  50

def Limits(q: Q) -> Q:
  Q.set(Q.set(Q.set(Q.set(Q.set(Q.set(Q.set(Q.set(Q.set(Q.set(Q.set(q, Reg.wide(), 2), Reg.pass(), 5000), Reg.most(), 420), Reg.tries(), 30), Reg.uses(), 100000), Reg.rounds(), 3), Reg.norm(), 1500), Reg.conv(), 3000), Reg.price(), 1), Reg.ways(), 24), Reg.near(), 300)

# Budgets
# -------

# Finder.fill ends at n, so there must be a term to put back
def St.forget.at(some: Bool, w: S.World, mark: U32, rows: Array<S.Row>, heads: Array<S.Head>, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32) -> S.St & U32:
  match some:
    case True{}:
      S.Finder.grow.at((w, mark), rows, heads, weak, n, g, new, left, 0)
    case False{}:
      S.Finder.grown((rows, heads), weak, n, U32.inc(g), new, left, w, 0)

def St.forget(r: S.World & U32, rows: Array<S.Row>, heads: Array<S.Head>, weak: Array<S.Weak>, +n: U32, g: U32, new: U32, left: U32) -> S.St & U32:
  (w, +mark) = r
  St.forget.at(U32.is_lt(mark, n), w, mark, rows, heads, weak, n, g, new, left)

def Q.fuel(q: Q, left: U32) -> Q:
  match q:
    case Q{S.St{rows, _, S.Stay{heads, mask, weak, n, g, new, w}}, m}:
      Q{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, m}

# The core keeps weak heads and comparisons. When no step is left, what it keeps may be wrong, as it throws all away
# then. So before the search goes on, or checks a proposal, these are forgotten; the terms stay. ok: whether the
# normal forms here stay
def Q.forget(q: Q) -> Q:
  match q:
    case Q{S.St{rows, left, S.Stay{heads, _, weak, n, g, new, w}}, m}:
      On(Q, Q.of(St.forget(S.World.mark(w), rows, heads, weak, n, g, new, left), m), q => _ => On(Q, Q.get(q, 1), q => +ask => Q.set(q, 1, U32.inc(ask))))

# after f, which had the steps part of all the steps that there are. 0 when it did not end
def Within.end(r: Q & U32, +all: U32, +part: U32) -> Q & U32:
  On(Q & U32, r, q => +x => On(Q & U32, Q.left(q), q => +left =>
    If(Q & U32, U32.is_zero(left), q,
      q => If(Q & U32, U32.is_eq(all, part), q, q => (q, 0), q => (Q.forget(Q.fuel(q, U32.sub(all, part))), 0)),
      q => (Q.fuel(q, U32.sub(all, U32.sub(part, left))), x))))

# f with at most n steps
def Within(q: Q, +n: U32, f: Q -> Q & U32) -> Q & U32:
  On(Q & U32, Q.left(q), q => +all => Within.end(f(Q.fuel(q, U32.min(all, n))), all, U32.min(all, n)))

# Normal forms
# ------------

def Norm.slot(+t: U32) -> U32:
  U32.add(65536, U32.mul(U32.and(U32.xor(t, U32.add(U32.shrn(t, 14n), U32.shrn(t, 24n))), 16383), 3))

def Norm.keep(r: Q & U32, +i: U32, +ask: U32, +t: U32) -> Q & U32:
  On(Q & U32, r, q => +x => (Q.set(Q.set(Q.set(q, i, ask), U32.inc(i), t), U32.add(i, 2), x), x))

# calls and constructors evaluated, and stuck calls with their names. n: how far down
def Norm(n: Nat, q: Q, +t: U32) -> Q & U32:
  match n:
    case 0n:
      (q, t)
    case 1n++p:
      +i = Norm.slot(t)
      On(Q & U32, Q.get(q, Reg.ask()), q => +ask =>
      On(Q & U32, Q.get(q, i), q => +a =>
      On(Q & U32, Q.get(q, U32.inc(i)), q => +b =>
      If(Q & U32, Bool.and(U32.is_eq(a, ask), U32.is_eq(b, t)), q,
        q => Q.get(q, U32.add(i, 2)),
        q => On(Q & U32, Q.left(q), q => +left =>
        If(Q & U32, U32.is_zero(left), q,
          q => (q, t),
          q => On(Q & U32, Q.weak(Q.tick(q), t), q => +h =>
          If(Q & U32, is_call(h), q,
            q => Row(Q & U32, q, h, q => +u => +f => +x => _ =>
            On(Q & U32, Norm(p, q, x), q => +y =>
            On(Q & U32, Norm(p, q, f), q => +g =>
            Norm.keep(Q.app(q, u, g, y), i, ask, t)))),
            q => If(Q & U32, S.Ref.is(h, S.K.TUP()), q,
              q => Row(Q & U32, q, h, q => +u => +x => +y => _ =>
              On(Q & U32, Norm(p, q, x), q => +x2 =>
              On(Q & U32, Norm(p, q, y), q => +y2 =>
              Norm.keep(Q.tup(q, u, x2, y2), i, ask, t)))),
              q => If(Q & U32, S.Ref.is(h, S.K.SUC()), q,
                q => Row(Q & U32, q, h, q => _ => +k => +x => _ =>
                On(Q & U32, Norm(p, q, x), q => +y =>
                Norm.keep(Q.suc(q, k, y), i, ask, t))),
                q => Norm.keep((q, h), i, ask, t)))))))))))

# the normal form of t, or t when that takes too many steps
def Q.norm(q: Q, +t: U32) -> Q & U32:
  On(Q & U32, Q.get(q, Reg.norm()), q => +most =>
  On(Q & U32, Within(q, most, q => Norm(200n, q, t)), q => +r =>
  If(Q & U32, is_some(r), q,
    q => (q, r),
    q => On(Q & U32, Q.get(q, Reg.ask()), q => +ask =>
    Norm.keep((q, t), Norm.slot(t), ask, t)))))

# Terms that stay
# ---------------

# how many terms there are
def Q.used(q: Q) -> Q & U32:
  match q:
    case Q{S.St{rows, left, S.Stay{heads, mask, weak, +n, g, new, w}}, m}:
      (Q{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, m}, n)

def Q.back.ask(r: Q & U32) -> Q:
  (q, _) = r
  On(Q, Q.get(q, Reg.ask()), q => +ask =>
  Q.set(q, Reg.ask(), U32.inc(ask)))

# only the first n terms stay, and nothing that was known of them: a hole may have another body now
def Q.back(q: Q, n: U32) -> Q:
  match q:
    case Q{S.St{rows, left, S.Stay{heads, _, weak, _, g, new, w}}, m}:
      Q.back.ask(Q.of(St.forget(S.World.mark(w), rows, heads, weak, n, g, new, left), m))

# the terms that there are now stay for all checks that come
def Q.stay(q: Q) -> Q:
  match q:
    case Q{S.St{rows, left, S.Stay{heads, mask, weak, +n, g, new, S.World{book, bm, defs, same, seen, log, logged, turn, _, _, wera, open}}}, m}:
      Q{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, S.World{book, bm, defs, same, seen, log, logged, turn, n, n, 0, open}}}, m}

# a term outside of the store. old: one of the book, or a leaf
type Copy is Data:
  Copy.old{t: U32}
  Copy.two{k: U32, u: U32, a: Copy, b: Copy, d: U32}
  Copy.one{k: U32, u: U32, a: Copy, d: U32}
  Copy.suc{n: U32, a: Copy}
  Copy.mat{k: U32, a: Copy, b: Copy}
  Copy.three{a: Copy, b: Copy, c: Copy}

# room: how many more nodes there can be; 0 when the term had more, or has a part that is not copied
type Copied is Type:
  Copied{q: Q, x: Copy, room: U32}

def Copied.on(-R: Type, r: Copied, k: Q -> Copy -> U32 -> R) -> R:
  match r:
    case Copied{q, x, room}:
      k(q, x, room)

def Copy.of(n: Nat, q: Q, +t: U32, +room: U32) -> Copied:
  match n:
    case 0n:
      Copied{q, Copy.old{t}, 0}
    case 1n++p:
      If(Copied, U32.is_le(room, 1), q,
        q => Copied{q, Copy.old{t}, 0},
        q => +left = U32.sub(room, 1)
        +k = S.Ref.kind(t)
        If(Copied, Bool.or(U32.is_lt(t, 2147483648), Bool.or(S.Ref.is(t, S.K.LAB()), S.Ref.is(t, S.K.ENU()))), q,
          q => Copied{q, Copy.old{t}, left},
          q => If(Copied, Bool.or(is_call(t), S.Ref.is(t, S.K.TUP())), q,
            q => Row(Copied, q, t, q => +u => +a => +b => _ =>
            Copied.on(Copied, Copy.of(p, q, a, left), q => +x => +more =>
            Copied.on(Copied, Copy.of(p, q, b, more), q => +y => +more =>
            Copied{q, Copy.two{k, u, x, y, 0}, more}))),
            q => If(Copied, Bool.or(S.Ref.is(t, S.K.ALL()), S.Ref.is(t, S.K.SIG())), q,
              q => Row(Copied, q, t, q => +u => +a => +b => _ =>
              Copied.on(Copied, Copy.of(p, q, a, left), q => +x => +more =>
              Copied.on(Copied, Copy.of(p, q, b, more), q => +y => +more =>
              Copied{q, Copy.two{k, R.Bound.mask(u, b), x, y, 1}, more}))),
              q => If(Copied, Bool.or(S.Ref.is(t, S.K.LAM()), S.Ref.is(t, S.K.PRJ())), q,
                q => Row(Copied, q, t, q => +u => +a => _ => _ =>
                Copied.on(Copied, Copy.of(p, q, a, left), q => +x => +more =>
                Copied{q, Copy.one{k, u, x, Bool.pick(U32, S.Ref.is(t, S.K.LAM()), 1, 0)}, more})),
                q => If(Copied, S.Ref.is(t, S.K.SUC()), q,
                  q => Row(Copied, q, t, q => _ => +i => +a => _ =>
                  Copied.on(Copied, Copy.of(p, q, a, left), q => +x => +more =>
                  Copied{q, Copy.suc{i, x}, more})),
                  q => If(Copied, S.Ref.is(t, S.K.MAT()), q,
                    q => Row(Copied, q, t, q => _ => +l => +a => +b =>
                    Copied.on(Copied, Copy.of(p, q, a, left), q => +x => +more =>
                    Copied.on(Copied, Copy.of(p, q, b, more), q => +y => +more =>
                    Copied{q, Copy.mat{l, x, y}, more}))),
                    q => If(Copied, S.Ref.is(t, S.K.EQL()), q,
                      q => Row(Copied, q, t, q => _ => +a => +b => +c =>
                      Copied.on(Copied, Copy.of(p, q, a, left), q => +x => +more =>
                      Copied.on(Copied, Copy.of(p, q, b, more), q => +y => +more =>
                      Copied.on(Copied, Copy.of(p, q, c, more), q => +z => +more =>
                      Copied{q, Copy.three{x, y, z}, more})))),
                      q => Copied{q, Copy.old{t}, 0}))))))))

def Copy.put(x: Copy, q: Q) -> Q & U32:
  match x:
    case Copy.old{t}:
      (q, t)
    case Copy.two{+k, +u, a, b, +d}:
      On(Q & U32, Copy.put(a, q), q => +x =>
      On(Q & U32, Copy.put(b, q), q => +y =>
      If(Q & U32, U32.is_eq(k, S.K.TUP()), q,
        q => Q.tup(q, u, x, y),
        q => If(Q & U32, U32.is_le(k, 2), q,
          q => Q.app(q, u, x, y),
          q => Q.two(q, k, u, x, y, d)))))
    case Copy.one{k, u, a, d}:
      On(Q & U32, Copy.put(a, q), q => +x =>
      Q.one(q, k, u, x, d))
    case Copy.suc{n, a}:
      On(Q & U32, Copy.put(a, q), q => +x =>
      Q.suc(q, n, x))
    case Copy.mat{k, a, b}:
      On(Q & U32, Copy.put(a, q), q => +x =>
      On(Q & U32, Copy.put(b, q), q => +y =>
      Q.mat(q, k, x, y)))
    case Copy.three{a, b, c}:
      On(Q & U32, Copy.put(a, q), q => +x =>
      On(Q & U32, Copy.put(b, q), q => +y =>
      On(Q & U32, Copy.put(c, q), q => +z =>
      Q.eql(q, x, y, z))))

# the most nodes of a term that stays
def KEEP() -> U32:
  512

# of the terms from the n-th one on only those of t stay, which gets a new number. 0 when t is too large
def Q.keep(q: Q, +t: U32, +n: U32) -> Q & U32:
  If(Q & U32, U32.is_lt(t, 2147483648), q,
    q => (Q.back(q, n), t),
    q => Copied.on(Q & U32, Copy.of(4096n, q, t, KEEP()), q => +x => +room =>
    If(Q & U32, U32.is_zero(room), q,
      q => (Q.back(q, n), 0),
      q => Copy.put(x, Q.back(q, n)))))

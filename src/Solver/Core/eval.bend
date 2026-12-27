import Base
import ./store.bend as S

# Eval
# ====
#
# The values of the variables put into a term, and the weak head of a term (bendtt.lean,
# "Reduction"). A weak head is computed once in the check of a def, and only for a term with no
# index around it.

# Types
# -----

# what a map of a term puts in place of it, at d
type Sub is Data:
  # the index d and those after it get the values e, which need no index
  Sub.env{e: List<&2, U32>}
  # the free variable v gets the index d. No variable with a value has a level above top: then no value
  # that is met has a free variable of the level top
  Sub.pick{v: U32, top: U32}

# a term that a map looks at. shape: 0 it stays as a, 1 the index a gets a value, 2 parts a and b,
# 3 the same with b under a binder, 4 the part a under a binder, 5 the part a, 6 the part b, 7 the
# parts b and c, 8 the parts a, b and c, 9 the same with b under two binders. k: its kind
type Peek is Type:
  Peek{shape: Nat, k: U32, v: S.View}

# a look, and what the parts before it gave
type Kept is Type:
  Kept{look: Peek, y: U32, z: U32}

# the arguments of a call, the first one first, each one with its quantity
type Args is Data:
  Args.nil{}
  Args.arg{q: U32, x: U32, rest: Args}

# what the machine does next. t0: the term whose weak head it looks for. h on the arguments xs is
# where it stands
type Job is Type:
  # t is the weak head
  Job.done{s: S.St, t: U32}
  Job.at{s: S.St, t0: U32, h: U32, xs: Args}
  # a rewrite by e, or the smaller one of the quantities e and p
  Job.rwt{s: S.St, t0: U32, h: U32, xs: Args, e: U32, p: U32, f: U32}
  Job.min{s: S.St, t0: U32, h: U32, xs: Args, e: U32, p: U32}
  # a: the weak head of e
  Job.min2{s: S.St, t0: U32, xs: Args, a: U32, p: U32}
  # the walk of h's case tree is at t, whose variables have the values e, with the arguments ys
  Job.tree{s: S.St, t0: U32, h: U32, xs: Args, t: U32, e: List<&2, U32>, ys: Args}
  # a λ-match of the tree needs y. lab: 0 for one on a pair, or the name of its label. a, b: its arms
  Job.need{s: S.St, t0: U32, h: U32, xs: Args, lab: U32, a: U32, b: U32, e: List<&2, U32>, q: U32, y: U32, ys: Args, t: U32}
  # a fast rule of numbers needs its first argument, and then its second one n: k successors of r
  Job.fast{s: S.St, t0: U32, h: U32, xs: Args, f: Nat, body: U32}
  Job.fast2{s: S.St, t0: U32, h: U32, xs: Args, f: Nat, body: U32, k: U32, r: U32}
  # the rule of U32.from_nat: its argument is successors of r, as many as k is modulo 2^32, and r has to be a number too
  Job.count{s: S.St, t0: U32, h: U32, xs: Args, body: U32, k: U32, r: U32}
  # the rule of Word.from_nat of Shared: the width is w, and the number k successors of r
  Job.wcount{s: S.St, t0: U32, h: U32, xs: Args, body: U32, w: U32, k: U32, r: U32}
  # the rule of Nat.divmod by m on a number in rows: the quotient so far is a, the remainder r, and the rest x
  Job.dmc{s: S.St, t0: U32, h: U32, xs: Args, body: U32, m: U32, a: U32, r: U32, x: U32}
  # the rule of Nat.mul by k when the second argument is rows: those so far make a, and the rest is y
  Job.mulc{s: S.St, t0: U32, h: U32, xs: Args, body: U32, k: U32, a: U32, y: U32}

# Maps
# ----

def Shape.of(+k: U32) -> Nat:
  S.Kind.way(k, 2468348448, 102790466, 8409904, 0n)

def Peek.stay(s: S.St, t: U32) -> Peek:
  Peek{0n, 0, S.View{s, 0, t, 0, 0}}

def Peek.row(+k: U32, v: S.View) -> Peek:
  Peek{Shape.of(k), k, v}

# the index is below d: t stays. loose: how many indexes t needs
def Peek.env.if(stays: Bool, s: S.St, +t: U32, d: U32) -> Peek:
  match stays:
    case True{}:
      Peek.stay(s, t)
    case False{}:
      Peek.row(S.Ref.kind(t), S.Row.view(s, t))

def Peek.env.at(r: S.St & U32, t: U32, +d: U32) -> Peek:
  (s, loose) = r
  Peek.env.if(U32.is_le(loose, d), s, t, d)

# way: 0 t stays, 1 it is a variable, 2 it needs more than d if d is 0, 3 look how many it needs
def Peek.env(way: Nat, s: S.St, +t: U32, +d: U32) -> Peek:
  match way:
    case 0n:
      Peek.stay(s, t)
    case 1n:
      Peek{1n, 0, S.View{s, 0, U32.sub(S.Ref.at(t), d), 0, 0}}
    case 2n:
      Peek.row(S.Ref.kind(t), S.Row.view(s, t))
    case _:
      Peek.env.at(S.Loose.of(s, t), t, d)

def Peek.env.way(+t: U32, +d: U32) -> Nat:
  Bool.pick(
    Nat, S.Ref.is_closed(t), 0n,
    Bool.pick(
      Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), d), 0n, 1n),
      Bool.pick(Nat, U32.is_zero(d), 2n, 3n)))

# the index d takes the place of a free variable. fits: there is room for it
def Peek.index(fits: Bool, s: S.St, d: U32) -> Peek:
  match fits:
    case True{}:
      Peek.stay(s, S.Ref.var(d))
    case False{}:
      Peek.stay(S.St.halt(s), S.RFL())

def Peek.valued.if(fits: Bool, s: S.St, t: U32) -> Peek:
  match fits:
    case True{}:
      Peek.stay(s, t)
    case False{}:
      Peek.stay(S.St.halt(s), t)

# t is a variable with a value: it stays
def Peek.valued(v: S.View, t: U32, top: U32) -> Peek:
  match v:
    case S.View{s, _, l, _, _}:
      Peek.valued.if(U32.is_le(l, top), s, t)

# way: 0 t stays, 1 t is the variable, 2 it is one with a value, 3 look into it
def Peek.pick(way: Nat, s: S.St, +t: U32, +d: U32, top: U32) -> Peek:
  match way:
    case 0n:
      Peek.stay(s, t)
    case 1n:
      Peek.index(U32.is_lt(d, S.LEVELS()), s, d)
    case 2n:
      Peek.valued(S.Row.view(s, t), t, top)
    case _:
      Peek.row(S.Ref.kind(t), S.Row.view(s, t))

# the free variable is not in another one, a leaf, a term of the book or an enum
def Kind.stays(+k: U32) -> Bool:
  Bool.or(U32.is_eq(k, S.K.FVR()), U32.is_eq(k, S.K.ENU()))

def Peek.pick.way(+t: U32, v: U32) -> Nat:
  Bool.pick(
    Nat, U32.is_eq(t, v), 1n, Bool.pick(
      Nat, Bool.or(U32.is_lt(t, 2147483648), Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n)))

def Peek.sub(sub: Sub, s: S.St, +t: U32, +d: U32) -> Peek:
  match sub:
    case Sub.env{_}:
      Peek.env(Peek.env.way(t, d), s, t, d)
    case Sub.pick{v, top}:
      Peek.pick(Peek.pick.way(t, v), s, t, d, top)

def Peek.if(over: Bool, sub: Sub, s: S.St, t: U32, d: U32) -> Peek:
  match over:
    case True{}:
      Peek.stay(s, S.RFL())
    case False{}:
      Peek.sub(sub, s, t, d)

def Peek.of(sub: Sub, s: S.St, t: U32, d: U32) -> Peek:
  match s:
    case S.St{rows, +left, o}:
      Peek.if(U32.is_zero(left), sub, S.St{rows, left, o}, t, d)

def Env.get.go(e: List<&2, U32>, z: Bool, +i: U32) -> U32:
  match e z:
    case Nil{} _:
      S.RFL()
    case Con{x, _} True{}:
      x
    case Con{_, rest} False{}:
      +j = U32.sub(i, 1)
      Env.get.go(rest, U32.is_zero(j), j)

# the value of the index i
def Env.get(e: List<&2, U32>, +i: U32) -> U32:
  Env.get.go(e, U32.is_zero(i), i)

def Sub.get(sub: Sub, i: U32) -> U32:
  match sub:
    case Sub.env{e}:
      Env.get(e, i)
    case Sub.pick{_, _}:
      S.RFL()

# a pair, a call and a run of successors have a form of their own. way: 0 a call, 1 a pair, 2 others
def Two.go(way: Nat, s: S.St, k: U32, +m: U32, a: U32, b: U32) -> S.St & U32:
  match way:
    case 0n:
      S.Mk.app(s, S.Quan.of(m), a, b)
    case 1n:
      S.Mk.tup(s, S.Quan.of(m), a, b)
    case _:
      S.Mk.two(s, k, S.Mask.keep(m), a, b, 0)

def Two.of(s: S.St, +k: U32, m: U32, a: U32, b: U32) -> S.St & U32:
  Two.go(Bool.pick(Nat, U32.is_lt(k, 3), 0n, Bool.pick(Nat, U32.is_eq(k, 13), 1n, 2n)), s, k, m, a, b)

# x: the term that a map gave. y, z: what the parts before it gave
type Out is Type:
  Out{s: S.St, x: U32, y: U32, z: U32}

# the look at the next part t, which keeps what the part before it gave
def Peek.next(o: Out, sub: Sub, t: U32, d: U32) -> Kept:
  match o:
    case Out{s, x, y, _}:
      Kept{Peek.of(sub, s, t, d), x, y}

# the term of the parts, for the caller that keeps y and z
def Out.of(r: S.St & U32, y: U32, z: U32) -> Out:
  (s, x) = r
  Out{s, x, y, z}

def Join.two(o: Out, k: U32, m: U32, y: U32, z: U32) -> Out:
  match o:
    case Out{s, b, a, _}:
      Out.of(Two.of(s, k, m, a, b), y, z)

def Join.bind(o: Out, k: U32, m: U32, y: U32, z: U32) -> Out:
  match o:
    case Out{s, b, a, _}:
      Out.of(S.Mk.two(s, k, S.Mask.keep(m), a, b, 1), y, z)

def Join.one(o: Out, k: U32, q: U32, d: U32, y: U32, z: U32) -> Out:
  match o:
    case Out{s, a, _, _}:
      Out.of(S.Mk.one(s, k, q, a, d), y, z)

def Join.suc(o: Out, n: U32, y: U32, z: U32) -> Out:
  match o:
    case Out{s, x, _, _}:
      Out.of(S.Mk.suc(s, n, x), y, z)

def Join.mat(o: Out, k: U32, y: U32, z: U32) -> Out:
  match o:
    case Out{s, b, a, _}:
      Out.of(S.Mk.mat(s, k, a, b), y, z)

def Join.three(o: Out, k: U32, d: U32, y: U32, z: U32) -> Out:
  match o:
    case Out{s, c, b, a}:
      Out.of(S.Mk.three(s, k, a, b, c, d), y, z)

# the term with the map done on its parts, in at most n steps down
def Map.go(n: Nat, w: Kept, +d: U32, +sub: Sub) -> Out:
  match n w:
    case 0n Kept{Peek{_, _, S.View{s, _, _, _, _}}, y, z}:
      Out{S.St.halt(s), S.RFL(), y, z}
    case 1n+_ Kept{Peek{0n, _, S.View{s, _, a, _, _}}, y, z}:
      Out{s, a, y, z}
    case 1n+_ Kept{Peek{1n, _, S.View{s, _, i, _, _}}, y, z}:
      Out{s, Sub.get(sub, i), y, z}
    case 1n++p Kept{Peek{2n, k, S.View{s, m, a, b, _}}, y, z}:
      Join.two(Map.go(p, Peek.next(Map.go(p, Kept{Peek.of(sub, s, a, d), S.RFL(), S.RFL()}, d, sub), sub, b, d), d, sub), k, m, y, z)
    case 1n++p Kept{Peek{3n, k, S.View{s, m, a, b, _}}, y, z}:
      +d1 = U32.inc(d)
      Join.bind(Map.go(p, Peek.next(Map.go(p, Kept{Peek.of(sub, s, a, d), S.RFL(), S.RFL()}, d, sub), sub, b, d1), d1, sub), k, m, y, z)
    case 1n+p Kept{Peek{4n, k, S.View{s, m, a, _, _}}, y, z}:
      +d1 = U32.inc(d)
      Join.one(Map.go(p, Kept{Peek.of(sub, s, a, d1), S.RFL(), S.RFL()}, d1, sub), k, S.Mask.keep(m), 1, y, z)
    case 1n+p Kept{Peek{5n, k, S.View{s, _, a, _, _}}, y, z}:
      Join.one(Map.go(p, Kept{Peek.of(sub, s, a, d), S.RFL(), S.RFL()}, d, sub), k, 0, 0, y, z)
    case 1n+p Kept{Peek{6n, _, S.View{s, _, a, b, _}}, y, z}:
      Join.suc(Map.go(p, Kept{Peek.of(sub, s, b, d), S.RFL(), S.RFL()}, d, sub), a, y, z)
    case 1n++p Kept{Peek{7n, _, S.View{s, _, a, b, c}}, y, z}:
      Join.mat(Map.go(p, Peek.next(Map.go(p, Kept{Peek.of(sub, s, b, d), S.RFL(), S.RFL()}, d, sub), sub, c, d), d, sub), a, y, z)
    case 1n++p Kept{Peek{8n, k, S.View{s, _, a, b, c}}, y, z}:
      Join.three(
        Map.go(p, Peek.next(Map.go(p, Peek.next(Map.go(p, Kept{Peek.of(sub, s, a, d), S.RFL(), S.RFL()}, d, sub), sub, b, d), d, sub), sub, c, d), d, sub),
        k, 0, y, z)
    case 1n++p Kept{Peek{_, k, S.View{s, _, a, b, c}}, y, z}:
      +d2 = U32.add(d, 2)
      Join.three(
        Map.go(p, Peek.next(Map.go(p, Peek.next(Map.go(p, Kept{Peek.of(sub, s, a, d), S.RFL(), S.RFL()}, d, sub), sub, b, d2), d2, sub), sub, c, d), d, sub),
        k, 2, y, z)

def Out.term(o: Out) -> S.St & U32:
  match o:
    case Out{s, x, _, _}:
      (s, x)

# 2^31 - 1 steps, whatever t is: more than a term has levels, as each has a row, and two binders for each still
# are below 2^32. For a proof's check it is no number that it can count (S.Steps.of)
def Map.of(+sub: Sub, s: S.St, +t: U32) -> S.St & U32:
  Out.term(Map.go(U32.to_nat(U32.shr(U32.or(t, 4294967295))), Kept{Peek.of(sub, s, t, 0), S.RFL(), S.RFL()}, 0, sub))

def Inst.if(closed: Bool, s: S.St, t: U32, e: List<&2, U32>) -> S.St & U32:
  match closed:
    case True{}:
      (s, t)
    case False{}:
      Map.of(Sub.env{e}, s, t)

# t with the values e of its variables, the innermost first
def Inst.of(s: S.St, +t: U32, e: List<&2, U32>) -> S.St & U32:
  Inst.if(S.Ref.is_closed(t), s, t, e)

# Free indexes
# ------------

# a look for the index i at a term, and ok: it is not in the parts before. way: 0 it is not there, 1 it may be, 2 the
# part a of the row v, 3 its parts a and b, 4 its parts a, b and c. The part a (way 2) or b has i + dep
type Lacks is Type:
  Lacks{way: Nat, dep: Nat, v: S.View, ok: Bool}

# what the walk gave: ok, i is not in the parts so far
type Lacked is Type:
  Lacked{s: S.St, ok: Bool}

# the form of a kind: 1 a part a, 3 parts a and b, 5 parts a, b and c, else one that the walk does not open
def Lacks.form(+k: U32) -> Nat:
  S.Kind.way(k, 1395786551, 36716819, 5641008, 7n)

# how many binders are on the part a (form 1) or b (forms 3 and 5)
def Lacks.dep(+k: U32) -> Nat:
  S.Kind.way(k, 553648128, 16, 272, 0n)

# a row of the form f, as the meaning has it: 1 a part a, 3 parts a and b, 5 parts a, b and c. The walk opens no other
def Lacks.row(f: Nat, s: S.St, +t: U32, ok: Bool) -> Lacks:
  match f:
    case 1n:
      Lacks{2n, Lacks.dep(S.Ref.kind(t)), S.Row.view(s, t), ok}
    case 3n:
      Lacks{3n, Lacks.dep(S.Ref.kind(t)), S.Row.view(s, t), ok}
    case 5n:
      Lacks{4n, Lacks.dep(S.Ref.kind(t)), S.Row.view(s, t), ok}
    case _:
      Lacks{1n, 0n, S.View{s, 0, 0, 0, 0}, ok}

# way: 0 t is closed, 1 a variable, 2 a row
def Lacks.at(way: Nat, s: S.St, +t: U32, +i: Nat, ok: Bool) -> Lacks:
  match way:
    case 0n:
      Lacks{0n, 0n, S.View{s, 0, 0, 0, 0}, ok}
    case 1n:
      Lacks{Bool.pick(Nat, Nat.is_eq(U32.to_nat(S.Ref.at(t)), i), 1n, 0n), 0n, S.View{s, 0, 0, 0, 0}, ok}
    case _:
      Lacks.row(Lacks.form(S.Ref.kind(t)), s, t, ok)

def Lacks.look(s: S.St, +t: U32, +i: Nat, ok: Bool) -> Lacks:
  Lacks.at(Bool.pick(Nat, S.Ref.is_closed(t), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)), s, t, i, ok)

# the walk stops once i may be in a part
def Lacks.next(o: Lacked, +t: U32, +i: Nat) -> Lacks:
  match o:
    case Lacked{s, True{}}:
      Lacks.look(s, t, i, True{})
    case Lacked{s, False{}}:
      Lacks{1n, 0n, S.View{s, 0, 0, 0, 0}, False{}}

# whether the index i is surely not in the term of the look w, nor in the parts before it, in at most n steps down
def Lacks.go(n: Nat, w: Lacks, +i: Nat) -> Lacked:
  match n w:
    case _ Lacks{0n, _, S.View{s, _, _, _, _}, ok}:
      Lacked{s, ok}
    case 1n+p Lacks{2n, dep, S.View{s, _, a, _, _}, ok}:
      +j = Nat.add(dep, i)
      Lacks.go(p, Lacks.look(s, a, j, ok), j)
    case 1n++p Lacks{3n, dep, S.View{s, _, a, b, _}, ok}:
      +j = Nat.add(dep, i)
      Lacks.go(p, Lacks.next(Lacks.go(p, Lacks.look(s, a, i, ok), i), b, j), j)
    case 1n++p Lacks{4n, dep, S.View{s, _, a, b, c}, ok}:
      +j = Nat.add(dep, i)
      Lacks.go(p, Lacks.next(Lacks.go(p, Lacks.next(Lacks.go(p, Lacks.look(s, a, i, ok), i), b, j), j), c, i), i)
    case _ Lacks{_, _, S.View{s, _, _, _, _}, _}:
      Lacked{s, False{}}

def Lacked.of(o: Lacked) -> S.St & Bool:
  match o:
    case Lacked{s, ok}:
      (s, ok)

# the index 0 is surely not in t: as many steps as Map.of
def Lacks.of(s: S.St, +t: U32) -> S.St & Bool:
  Lacked.of(Lacks.go(U32.to_nat(U32.shr(U32.or(t, 4294967295))), Lacks.look(s, t, 0n, True{}), 0n))

# t, which needs no index, with the index 0 for the free variable v
def Pick.of(s: S.St, t: U32, v: U32, top: U32) -> S.St & U32:
  Map.of(Sub.pick{v, top}, s, t)

# Calls
# -----

# call: h is one
type Spine is Type:
  Spine{s: S.St, h: U32, xs: Args, call: Bool}

def Ref.is_call(t: U32) -> Bool:
  U32.is_lt(U32.sub(S.Ref.kind(t), 1), 2)

def Spine.of(s: S.St, +h: U32, xs: Args) -> Spine:
  Spine{s, h, xs, Ref.is_call(h)}

def Spine.next(v: S.View, xs: Args) -> Spine:
  match v:
    case S.View{s, m, f, x, _}:
      Spine.of(s, f, Args.arg{S.Quan.of(m), x, xs})

# the head of the call h on xs, and all its arguments
def Spine.open(n: Nat, sp: Spine) -> Spine:
  match n sp:
    case 0n sp:
      sp
    case 1n+_ Spine{s, h, xs, False{}}:
      Spine{s, h, xs, False{}}
    case 1n+p Spine{s, h, xs, True{}}:
      Spine.open(p, Spine.next(S.Row.view(s, h), xs))

# h on the arguments xs
def Spine.close(xs: Args, r: S.St & U32) -> S.St & U32:
  match xs:
    case Args.nil{}:
      r
    case Args.arg{q, x, rest}:
      (s, h) = r
      Spine.close(rest, S.Mk.app(s, q, h, x))

# Facts of all defs
# -----------------
#
# What holds for terms of the book or of its arena (store.bend), whatever def is checked: their weak heads, in the
# upper half of the table of weak heads, and the facts of the kinds below, in the upper half of the table of
# comparisons. A fact is kept only when no step was missing and no opaque def unfolded, and its stamp names its kind
# and the era of the World: a check of one def alone (impl.bend) starts a new era, so what it read is in its log

def FACT.weak() -> U32:
  3

# a and b convert
def FACT.same() -> U32:
  1

# a has the type b
def FACT.type() -> U32:
  2

# no index around it, and of the book or of its arena
def Fact.is_far(+t: U32) -> Bool:
  U32.is_zero(U32.and(t, 3758096384))

# the stamp of the facts of the kind k that this check may read and keep, or 0 when it unfolds opaque defs or the era
# is 0: the book of the search and of the parser can change, and there no fact is kept
def World.stamp(w: S.World, +k: U32) -> S.World & U32:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, +era, +open}:
      (S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, Bool.pick(U32, Bool.or(open, U32.is_zero(era)), 0, U32.add(U32.shln(era, 2n), k)))

def Fact.slot(+k: U32, a: U32, b: U32) -> U32:
  U32.or(U32.and(S.Hash.of(U32.add(9, k), a, b, 0), 524286), 524288)

def Fact.got(r: Array<S.Same> & S.Same, +stamp: U32, +a: U32, +b: U32, book: Array<S.Head>, bm: U32, defs: Array<S.Def>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, top: U32, era: U32, open: Bool) -> S.World & U32:
  (same, x) = r
  S.Same{g2, a2, b2, v} = x
  (S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open},
   Bool.pick(U32, U32.is_zero(U32.or(U32.xor(g2, stamp), U32.or(U32.xor(a, a2), U32.xor(b, b2)))), v, 0))

def Fact.world(r: S.World & U32, +k: U32, +a: U32, +b: U32) -> S.World & U32:
  (w, +stamp) = r
  S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open} = w
  Fact.got(Array.get(S.Same, same, Fact.slot(k, a, b)), stamp, a, b, book, bm, defs, seen, log, logged, turn, mark, top, era, open)

def Fact.seen(r: S.World & U32, rows: Array<S.Row>, left: U32, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32) -> S.St & U32:
  (w, v) = r
  (S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, v)

# the value of the fact of the kind k on a and b, 0 when none is known
def Fact.get(s: S.St, +k: U32, a: U32, b: U32) -> S.St & U32:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      Fact.seen(Fact.world(World.stamp(w, k), k, a, b), rows, left, heads, mask, weak, n, g, new)

def Fact.put.if(ok: Bool, same: Array<S.Same>, +k: U32, +stamp: U32, +a: U32, +b: U32, r: U32) -> Array<S.Same>:
  match ok:
    case True{}:
      Array.set(S.Same, same, Fact.slot(k, a, b), S.Same{stamp, a, b, r})
    case False{}:
      same

def Fact.kept(r: S.World & U32, +left: U32, +k: U32, +a: U32, +b: U32, v: U32) -> S.World:
  (w, +stamp) = r
  S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open} = w
  S.World{
    book, bm, defs, Fact.put.if(Bool.not(U32.is_zero(U32.mul(stamp, left))), same, k, stamp, a, b, v), seen, log, logged, turn,
    mark, top, era, open}

# the fact of the kind k on a and b has the value v, which is not 0
def Fact.put(s: S.St, +k: U32, a: U32, b: U32, v: U32) -> S.St:
  match s:
    case S.St{rows, +left, S.Stay{heads, mask, weak, n, g, new, w}}:
      S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, Fact.kept(World.stamp(w, k), left, k, a, b, v)}}

# Weak heads that are known
# -------------------------

def Weak.slot(t: U32) -> U32:
  U32.and(t, 1048575)

def Weak.far(+t: U32) -> U32:
  U32.or(Weak.slot(t), 1048576)

def Weak.keep.if(ok: Bool, weak: Array<S.Weak>, +stamp: U32, +t: U32, r: U32) -> Array<S.Weak>:
  match ok:
    case True{}:
      Array.set(S.Weak, weak, Weak.far(t), S.Weak{stamp, t, r})
    case False{}:
      weak

def Weak.keep.at(r: S.World & U32, rows: Array<S.Row>, +left: U32, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, +g: U32, new: U32, +t: U32, +x: U32) -> S.St:
  (w, +stamp) = r
  S.St{
    rows, left,
    S.Stay{
      heads, mask,
      Weak.keep.if(
        Bool.and(Bool.not(U32.is_zero(U32.mul(stamp, left))), Fact.is_far(U32.or(t, x))),
        Array.set(S.Weak, weak, Weak.slot(t), S.Weak{g, t, x}), stamp, t, x),
      n, g, new, w}}

# the weak head r of t, for this def, and for all defs when both are of the book or its arena
def Weak.keep(s: S.St, +t: U32, +r: U32) -> S.St:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      Weak.keep.at(World.stamp(w, FACT.weak()), rows, left, heads, mask, weak, n, g, new, t, r)

def Weak.hit(x: S.Weak, g: U32, t: U32) -> U32:
  match x:
    case S.Weak{g2, t2, r}:
      Bool.pick(U32, U32.is_zero(U32.or(U32.xor(g, g2), U32.xor(t, t2))), r, 0)

def Weak.all(r: Array<S.Weak> & S.Weak, stamp: U32, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, n: U32, g: U32, new: U32, left: U32, w: S.World, t: U32) -> S.St & U32:
  (weak, x) = r
  (S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, Weak.hit(x, stamp, t))

def Weak.of.all(r: S.World & U32, weak: Array<S.Weak>, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, n: U32, g: U32, new: U32, left: U32, +t: U32) -> S.St & U32:
  (w, stamp) = r
  Weak.all(Array.get(S.Weak, weak, Weak.far(t)), stamp, rows, heads, mask, n, g, new, left, w, t)

# none: this def does not know it
def Weak.near(none: Bool, hit: U32, weak: Array<S.Weak>, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, n: U32, g: U32, new: U32, left: U32, w: S.World, +t: U32) -> S.St & U32:
  match none:
    case True{}:
      Weak.of.all(World.stamp(w, FACT.weak()), weak, rows, heads, mask, n, g, new, left, t)
    case False{}:
      (S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, hit)

def Weak.got(r: Array<S.Weak> & S.Weak, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, n: U32, +g: U32, new: U32, left: U32, w: S.World, +t: U32) -> S.St & U32:
  (weak, x) = r
  +hit = Weak.hit(x, g, t)
  Weak.near(Bool.and(U32.is_zero(hit), Fact.is_far(t)), hit, weak, rows, heads, mask, n, g, new, left, w, t)

# the weak head of t, or 0 when it is not known
def Weak.get(s: S.St, +t: U32) -> S.St & U32:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      Weak.got(Array.get(S.Weak, weak, Weak.slot(t)), rows, heads, mask, n, g, new, left, w, t)

# Defs
# ----

# the number of a def's type is 0 when no def has the name
type Got is Type:
  Got{s: S.St, x: U32, f: U32}

def Log.if(
  old: Bool, seen: Array<U32>, log: Array<U32>, +logged: U32, +k: U32, +turn: U32,
  book: Array<S.Head>, bm: U32, defs: Array<S.Def>, same: Array<S.Same>, mark: U32, wtop: U32, wera: U32, open: Bool
) -> S.World:
  match old:
    case True{}:
      S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}
    case False{}:
      S.World{
        book, bm, defs, same, Array.set(U32, seen, k, turn), Array.set(U32, log, logged, k), U32.inc(logged), turn, mark, wtop, wera, open}

def Log.at(
  r: Array<U32> & U32, log: Array<U32>, logged: U32, k: U32, +turn: U32,
  book: Array<S.Head>, bm: U32, defs: Array<S.Def>, same: Array<S.Same>, mark: U32, wtop: U32, wera: U32, open: Bool
) -> S.World:
  (seen, x) = r
  Log.if(U32.is_eq(x, turn), seen, log, logged, k, turn, book, bm, defs, same, mark, wtop, wera, open)

# the def under the name k, and in the log that its type (part 0) or its body (part 1) was read
# what the book has for a part of a def, and the book after the read
type Seen is Type:
  Seen{w: S.World, x: U32, f: U32}

def Def.view(
  r: Array<S.Def> & S.Def, k: U32, part: U32, body: Bool,
  book: Array<S.Head>, bm: U32, same: Array<S.Same>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, wtop: U32, wera: U32, +open: Bool
) -> Seen:
  (defs, x) = r
  S.Def{_, ty, v, +f} = x
  +key = U32.add(U32.shl(k), part)
  Seen{
    Log.at(Array.get(U32, seen, key), log, logged, key, turn, book, bm, defs, same, mark, wtop, wera, open),
    Bool.pick(U32, body, Bool.pick(U32, Bool.and(Bool.not(open), U32.is_eq(U32.and(f, 1), 1)), 0, v), ty),
    U32.shr(f)}

def Def.world(w: S.World, +k: U32, part: U32, body: Bool) -> Seen:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      Def.view(Array.get(S.Def, defs, k), k, part, body, book, bm, same, seen, log, logged, turn, mark, wtop, wera, open)

def Def.seen(
  sn: Seen, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32
) -> Got:
  Seen{w, x, f} = sn
  Got{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, x, f}

# the body of the def of the name k: 0 when it does not unfold
def Def.body(s: S.St, k: U32) -> Got:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      Def.seen(Def.world(w, k, 1, True{}), rows, heads, mask, weak, n, g, new, left)

# its type: 0 when there is no such def
def Def.type(s: S.St, k: U32) -> Got:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      Def.seen(Def.world(w, k, 0, False{}), rows, heads, mask, weak, n, g, new, left)

# The machine
# -----------

def End.own(steps: Bool, s: S.St, +h: U32) -> Job:
  match steps:
    case True{}:
      Job.done{Weak.keep(s, h, h), h}
    case False{}:
      Job.done{s, h}

# h is the weak head of t0, and its own one
def End.of(r: S.St & U32, t0: U32) -> Job:
  (s, +h) = r
  End.own(S.Ref.can_step(h), Weak.keep(s, t0, h), h)

# the call does not go on: the def h stays on the arguments xs, and any other head as far as the walk
# of its tree came
def Stuck.if(is_ref: Bool, s: S.St, t0: U32, h: U32, xs: Args, t: U32, e: List<&2, U32>, ys: Args) -> Job:
  match is_ref:
    case True{}:
      End.of(Spine.close(xs, (s, h)), t0)
    case False{}:
      End.of(Spine.close(ys, Inst.of(s, t, e)), t0)

def Stuck.of(s: S.St, t0: U32, +h: U32, xs: Args, t: U32, e: List<&2, U32>, ys: Args) -> Job:
  Stuck.if(S.Ref.is(h, S.K.REF()), s, t0, h, xs, t, e, ys)

def Want.known(none: Bool, s: S.St, +t: U32, r: U32) -> Job:
  match none:
    case True{}:
      Job.at{s, t, t, Args.nil{}}
    case False{}:
      Job.done{s, r}

def Want.got(r: S.St & U32, t: U32) -> Job:
  (s, +r2) = r
  Want.known(U32.is_zero(r2), s, t, r2)

def Want.if(steps: Bool, s: S.St, +t: U32) -> Job:
  match steps:
    case True{}:
      Want.got(Weak.get(s, t), t)
    case False{}:
      Job.done{s, t}

# the weak head of t is asked
def Want.of(s: S.St, +t: U32) -> Job:
  Want.if(S.Ref.can_step(t), s, t)

# a def unfolds. some: it has a body. fast: it has a fast rule
def Unfold.if(some: Bool, fast: Bool, s: S.St, t0: U32, h: U32, +xs: Args, body: U32, f: U32) -> Job:
  match some fast:
    case False{} _:
      End.of(Spine.close(xs, (s, h)), t0)
    case True{} True{}:
      Job.fast{s, t0, h, xs, U32.to_nat(f), body}
    case True{} False{}:
      Job.tree{s, t0, h, xs, body, Nil{}, xs}

def Unfold.of(got: Got, t0: U32, h: U32, xs: Args) -> Job:
  Got{s, +body, +f} = got
  Unfold.if(Bool.not(U32.is_zero(body)), Bool.not(U32.is_zero(f)), s, t0, h, xs, body, f)

def At.ann(v: S.View, t0: U32, xs: Args) -> Job:
  match v:
    case S.View{s, _, a, _, _}:
      Job.at{s, t0, a, xs}

def At.flt(v: S.View, t0: U32, xs: Args) -> Job:
  match v:
    case S.View{s, _, _, b, _}:
      Job.at{s, t0, b, xs}

def At.let.of(r: S.St & U32, t0: U32, xs: Args) -> Job:
  (s, h) = r
  Job.at{s, t0, h, xs}

def At.let(v: S.View, t0: U32, xs: Args) -> Job:
  match v:
    case S.View{s, _, a, b, _}:
      At.let.of(Inst.of(s, b, [a]), t0, xs)

def At.rwt(v: S.View, t0: U32, h: U32, xs: Args) -> Job:
  match v:
    case S.View{s, _, a, b, c}:
      Job.rwt{s, t0, h, xs, a, b, c}

def At.min(v: S.View, t0: U32, h: U32, xs: Args) -> Job:
  match v:
    case S.View{s, _, a, b, _}:
      Job.min{s, t0, h, xs, a, b}

def Args.are_none(xs: Args) -> Bool:
  match xs:
    case Args.nil{}:
      True{}
    case Args.arg{_, _, _}:
      False{}

def At.tree(none: Bool, s: S.St, t0: U32, +h: U32, +xs: Args) -> Job:
  match none:
    case True{}:
      End.of((s, h), t0)
    case False{}:
      Job.tree{s, t0, h, xs, h, Nil{}, xs}

# the head h of the kind k on xs
# way: the kind of h, the most frequent first
def At.way(+k: U32) -> Nat:
  S.Kind.way(k, 1412564855, 2004291862, 2004318071, 7n)

def At.kind(way: Nat, s: S.St, t0: U32, +h: U32, +xs: Args) -> Job:
  match way:
    case 0n:
      Unfold.of(Def.body(s, S.Ref.at(h)), t0, h, xs)
    case 1n:
      At.tree(Args.are_none(xs), s, t0, h, xs)
    case 2n:
      At.flt(S.Row.view(s, h), t0, xs)
    case 3n:
      At.ann(S.Row.view(s, h), t0, xs)
    case 4n:
      At.let(S.Row.view(s, h), t0, xs)
    case 5n:
      At.rwt(S.Row.view(s, h), t0, h, xs)
    case 6n:
      At.min(S.Row.view(s, h), t0, h, xs)
    case _:
      End.of(Spine.close(xs, (s, h)), t0)

def At.spine(sp: Spine, t0: U32) -> Job:
  Spine{s, +h, xs, _} = sp
  At.kind(At.way(S.Ref.kind(h)), s, t0, h, xs)

def At.if(over: Bool, s: S.St, t0: U32, +h: U32, xs: Args) -> Job:
  match over:
    case True{}:
      Job.done{s, S.RFL()}
    case False{}:
      At.spine(Spine.open(S.Steps.of(h), Spine.of(s, h, xs)), t0)

# one step less
def At.tick(s: S.St, t0: U32, h: U32, xs: Args) -> Job:
  match s:
    case S.St{rows, +left, o}:
      +l = Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1))
      At.if(U32.is_zero(l), S.St{rows, l, o}, t0, h, xs)

# Numbers
# -------
#
# A run of successors is one term, and eight defs take a whole run in one step: Nat.add,
# Nat.double, Nat.cmp, Nat.sub, Nat.mul, U32.from_nat, Word.from_nat of Shared and Nat.divmod, with the numbers 1 to 8.

def Fast.sum.of(r: S.St & U32, t0: U32, k: U32, rest: Args) -> Job:
  (s, x) = r
  At.let.of(S.Mk.suc(s, k, x), t0, rest)

def Fast.call2(r: S.St & U32, q: U32, y: U32) -> S.St & U32:
  (s, f) = r
  S.Mk.app(s, q, f, y)

# n successors of h on x at 1 and y at q. The calls that a body leaves have the quantities of the body
def Fast.sum(s: S.St, t0: U32, h: U32, n: U32, x: U32, q: U32, y: U32, rest: Args) -> Job:
  Fast.sum.of(Fast.call2(S.Mk.app(s, 1, h, x), q, y), t0, n, rest)

# Nat.add on k successors of x: k successors of y when x is zero, for Nat.add(0n, y) is y
def Fast.add(zero: Bool, s: S.St, t0: U32, h: U32, k: U32, x: U32, y: U32, rest: Args) -> Job:
  match zero:
    case True{}:
      Fast.sum.of((s, y), t0, k, rest)
    case False{}:
      Fast.sum(s, t0, h, k, x, 1, y, rest)

# n successors of a product, of zero when x is zero, for Nat.mul(0n, w) is 0n: a number stays a literal
def Fast.mul.of(zero: Bool, s: S.St, t0: U32, h: U32, n: U32, x: U32, w: U32, rest: Args) -> Job:
  match zero:
    case True{}:
      Fast.sum.of((s, S.ZERO()), t0, n, rest)
    case False{}:
      Fast.sum(s, t0, h, n, x, 2, w, rest)

def Fast.double.big(r: S.St & U32, t0: U32, h: U32, rest: Args) -> Job:
  (s, x) = r
  Fast.sum.of(S.Mk.app(s, 1, h, x), t0, 2, rest)

def Fast.double(small: Bool, s: S.St, t0: U32, h: U32, +k: U32, x: U32, rest: Args) -> Job:
  match small:
    case True{}:
      Fast.sum.of(S.Mk.app(s, 1, h, x), t0, U32.shl(k), rest)
    case False{}:
      Fast.double.big(S.Mk.suc(s, U32.sub(k, 1), x), t0, h, rest)

# the def h with no fast rule
def Fast.none(s: S.St, t0: U32, h: U32, +xs: Args, body: U32) -> Job:
  Job.tree{s, t0, h, xs, body, Nil{}, xs}

# The word of a number: f and t are (.False, ()) and (.True, ()), the lowest bit is the first one

def Bits.con(r: S.St & U32) -> S.St & U32:
  (s, x) = r
  S.Mk.tup(s, 1, S.Lab.wcon(), x)

def Bits.pair(r: S.St & U32, b: U32) -> S.St & U32:
  (s, x) = r
  Bits.con(S.Mk.tup(s, 1, b, x))

def Bits.bit(r: S.St & U32, b: U32) -> S.St & U32:
  (s, x) = r
  Bits.pair(S.Mk.tup(s, 1, x, S.Lab.unit()), b)

# the n lowest bits of k
def Bits.of(n: Nat, s: S.St, +k: U32, +f: U32, +t: U32) -> S.St & U32:
  match n:
    case 0n:
      S.Mk.tup(s, 1, S.Lab.wnil(), S.Lab.unit())
    case 1n+p:
      Bits.bit(Bits.of(p, s, U32.shr(k), f, t), Bool.pick(U32, U32.is_eq(U32.and(k, 1), 1), t, f))

def Word.true(r: S.St & U32, k: U32, f: U32) -> S.St & U32:
  (s, t) = r
  Bits.of(32n, s, k, f, t)

def Word.false(r: S.St & U32, k: U32) -> S.St & U32:
  (s, f) = r
  Word.true(S.Mk.tup(s, 1, S.Lab.true(), S.Lab.unit()), k, f)

def Word.lab(r: S.St & U32) -> S.St & U32:
  (s, x) = r
  S.Mk.tup(s, 1, S.Lab.u32(), x)

def Word.end(r: S.St & U32) -> S.St & U32:
  (s, x) = r
  Word.lab(S.Mk.tup(s, 1, x, S.Lab.unit()))

# the literal k of the type U32
def Word.of(s: S.St, k: U32) -> S.St & U32:
  Word.end(Word.false(S.Mk.tup(s, 1, S.Lab.false(), S.Lab.unit()), k))

# The rule of U32.from_nat rests on the bodies of three more defs, and the check has to unfold them as well

def Asked.of(g: Got, ok: Bool) -> S.St & Bool:
  Got{s, x, _} = g
  (s, Bool.and(ok, Bool.not(U32.is_zero(x))))

def Asked.next(r: S.St & Bool, k: U32) -> S.St & Bool:
  (s, ok) = r
  Asked.of(Def.body(s, k), ok)

# U32.inc, Word.inc and the literal 0
def Asked.inc(s: S.St) -> S.St & Bool:
  Asked.next(Asked.next(Asked.of(Def.body(s, 13), True{}), 14), 15)

def Fast.word.of(ok: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, k: U32) -> Job:
  match ok xs:
    case True{} Args.arg{_, _, rest}:
      At.let.of(Word.of(s, k), t0, rest)
    case _ ys:
      Fast.none(s, t0, h, ys, body)

def Fast.word(r: S.St & Bool, t0: U32, h: U32, xs: Args, body: U32, k: U32) -> Job:
  (s, ok) = r
  Fast.word.of(ok, s, t0, h, xs, body, k)

# The rule of Word.from_nat: the word of w bits of k, the lowest bit first, as Bits.of gives it

def Wd.true(r: S.St & U32, w: Nat, k: U32, f: U32) -> S.St & U32:
  (s, t) = r
  Bits.of(w, s, k, f, t)

def Wd.false(r: S.St & U32, w: Nat, k: U32) -> S.St & U32:
  (s, f) = r
  Wd.true(S.Mk.tup(s, 1, S.Lab.true(), S.Lab.unit()), w, k, f)

def Wd.of(s: S.St, w: Nat, k: U32) -> S.St & U32:
  Wd.false(S.Mk.tup(s, 1, S.Lab.false(), S.Lab.unit()), w, k)

# Word.inc and Word.zero
def Asked.wnat(s: S.St) -> S.St & Bool:
  Asked.next(Asked.of(Def.body(s, 14), True{}), 21)

def Wd.end.of(ok: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, w: U32, k: U32) -> Job:
  match ok xs:
    case True{} Args.arg{_, _, Args.arg{_, _, rest}}:
      At.let.of(Wd.of(s, U32.to_nat(w), k), t0, rest)
    case _ ys:
      Fast.none(s, t0, h, ys, body)

def Wd.end(r: S.St & Bool, t0: U32, h: U32, xs: Args, body: U32, w: U32, k: U32) -> Job:
  (s, ok) = r
  Wd.end.of(ok, s, t0, h, xs, body, w, k)

def Wd.more(fits: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, w: U32, k: U32, r: U32) -> Job:
  match fits:
    case True{}:
      Job.wcount{s, t0, h, xs, body, w, k, r}
    case False{}:
      Fast.none(s, t0, h, xs, body)

def Wd.suc(v: S.View, t0: U32, h: U32, xs: Args, body: U32, w: U32, +k: U32) -> Job:
  match v:
    case S.View{s, _, +m, y, _}:
      Wd.more(U32.is_lt(U32.or(k, m), 536870912), s, t0, h, xs, body, w, U32.add(k, m), y)

# x: the weak head of the rest of the number. way: 0 it is zero, 1 more successors, 2 something else
def Wd.count(way: Nat, s: S.St, x: U32, t0: U32, h: U32, xs: Args, body: U32, w: U32, k: U32) -> Job:
  match way:
    case 0n:
      Wd.end(Asked.wnat(s), t0, h, xs, body, w, k)
    case 1n:
      Wd.suc(S.Row.view(s, x), t0, h, xs, body, w, k)
    case _:
      Fast.none(s, t0, h, xs, body)

# the width w is a literal, and not too wide; y the number
def Fast.wnat(ok: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, w: U32, y: U32) -> Job:
  match ok:
    case True{}:
      Job.wcount{s, t0, h, xs, body, w, 0, y}
    case False{}:
      Fast.none(s, t0, h, xs, body)

def Fast.count.suc(v: S.View, t0: U32, h: U32, xs: Args, body: U32, k: U32) -> Job:
  match v:
    case S.View{s, _, m, y, _}:
      Job.count{s, t0, h, xs, body, U32.add(k, m), y}

# x is the weak head of the rest of the number. way: 0 it is zero, 1 more successors, 2 something else
def Fast.count(way: Nat, s: S.St, x: U32, t0: U32, h: U32, xs: Args, body: U32, k: U32) -> Job:
  match way:
    case 0n:
      Fast.word(Asked.inc(s), t0, h, xs, body, k)
    case 1n:
      Fast.count.suc(S.Row.view(s, x), t0, h, xs, body, k)
    case _:
      Fast.none(s, t0, h, xs, body)

def Fast.count.way(+x: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(x, S.ZERO()), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.SUC()), 1n, 2n))

# the first argument is k successors of x
def Fast.one.suc(f: Nat, s: S.St, t0: U32, +h: U32, xs: Args, body: U32, +k: U32, +x: U32) -> Job:
  match f xs:
    case 1n Args.arg{_, _, Args.arg{_, y, rest}}:
      Fast.add(U32.is_eq(x, S.ZERO()), s, t0, h, k, x, y, rest)
    case 2n Args.arg{_, _, rest}:
      Fast.double(U32.is_lt(k, 1073741824), s, t0, h, k, x, rest)
    case 6n Args.arg{q, z, rest}:
      Job.count{s, t0, h, Args.arg{q, z, rest}, body, k, x}
    case 7n Args.arg{q, z, Args.arg{q2, +y, rest}}:
      Fast.wnat(Bool.and(U32.is_eq(x, S.ZERO()), U32.is_lt(k, 1025)), s, t0, h, Args.arg{q, z, Args.arg{q2, y, rest}}, body, k, y)
    case 1n ys:
      Fast.none(s, t0, h, ys, body)
    case 2n ys:
      Fast.none(s, t0, h, ys, body)
    case 6n ys:
      Fast.none(s, t0, h, ys, body)
    case 7n ys:
      Fast.none(s, t0, h, ys, body)
    case g Args.arg{q, z, Args.arg{q2, y, rest}}:
      Job.fast2{s, t0, h, Args.arg{q, z, Args.arg{q2, y, rest}}, g, body, k, x}
    case _ ys:
      Fast.none(s, t0, h, ys, body)

def Fast.one.view(v: S.View, f: Nat, t0: U32, h: U32, xs: Args, body: U32) -> Job:
  match v:
    case S.View{s, _, k, x, _}:
      Fast.one.suc(f, s, t0, h, xs, body, k, x)

def Fast.one(is_suc: Bool, s: S.St, x: U32, f: Nat, t0: U32, h: U32, xs: Args, body: U32) -> Job:
  match is_suc:
    case True{}:
      Fast.one.view(S.Row.view(s, x), f, t0, h, xs, body)
    case False{}:
      Fast.none(s, t0, h, xs, body)

def Fast.less.b(r: S.St & U32, t0: U32, h: U32, x: U32, rest: Args) -> Job:
  (s, y) = r
  Job.at{s, t0, h, Args.arg{1, x, Args.arg{1, y, rest}}}

def Fast.less.a(r: S.St & U32, t0: U32, h: U32, m: U32, y: U32, rest: Args) -> Job:
  (s, x) = r
  Fast.less.b(S.Mk.suc(s, m, y), t0, h, x, rest)

# m successors of y, the weak head w, are the second argument of a product
# k * m is less than 2^30, by the sizes of both
def Fast.fits(+k: U32, +m: U32) -> Bool:
  Bool.or(
    Bool.and(U32.is_lt(k, 32768), U32.is_lt(m, 32768)),
    Bool.or(Bool.and(U32.is_lt(k, 1024), U32.is_lt(m, 1048576)), Bool.or(Bool.and(U32.is_lt(k, 1048576), U32.is_lt(m, 1024)), Bool.and(U32.is_lt(k, 512), U32.is_lt(m, 2097152)))))

# a run of k * m is one row: it is below 2^30 by the sizes, or k is 0 or 1
def Prod.fits(+k: U32, +m: U32) -> Bool:
  Bool.or(U32.is_lt(k, 2), Fast.fits(k, m))

def Prod.suc(r: S.St & U32, +n: U32) -> S.St & U32:
  (s, x) = r
  S.Mk.suc(s, n, x)

# k * m successors of the term of r, in runs that each fit: n halves of k are left, and k is below 2^n. A run of
# k * m is k / 2 * m, k / 2 * m and m when k is odd
def Prod.of(n: Nat, fits: Bool, r: S.St & U32, +k: U32, +m: U32) -> S.St & U32:
  match n fits:
    case _ True{}:
      Prod.suc(r, U32.mul(k, m))
    case 0n False{}:
      Prod.suc(r, U32.mul(k, m))
    case 1n++p False{}:
      +h = U32.shr(k)
      +b = Prod.fits(h, m)
      Prod.of(p, b, Prod.of(p, b, Prod.suc(r, Bool.pick(U32, U32.is_eq(U32.and(k, 1), 1), m, 0)), h, m), h, m)

def Fast.mul.runs(zero: Bool, s: S.St, t0: U32, h: U32, +k: U32, x: U32, +m: U32, w: U32, rest: Args) -> Job:
  match zero:
    case True{}:
      At.let.of(Prod.of(31n, Prod.fits(k, m), (s, S.ZERO()), k, m), t0, rest)
    case False{}:
      At.let.of(Prod.of(31n, Prod.fits(k, m), Fast.call2(S.Mk.app(s, 1, h, x), 2, w), k, m), t0, rest)

# k times a row of m makes few runs: k is small, or both are
def Mulc.few(+k: U32, +m: U32) -> Bool:
  Bool.or(U32.is_lt(k, 1024), Bool.or(Bool.and(U32.is_lt(k, 2097152), U32.is_lt(m, 2097152)), U32.is_lt(m, 1024)))

# k * m does not fit: in runs, when they make few
def Fast.mul.big(small: Bool, s: S.St, t0: U32, h: U32, q: U32, z: U32, q2: U32, y0: U32, rest: Args, body: U32, +k: U32, +x: U32, +m: U32, w: U32) -> Job:
  match small:
    case True{}:
      Fast.mul.runs(U32.is_eq(x, S.ZERO()), s, t0, h, k, x, m, w, rest)
    case False{}:
      Fast.none(s, t0, h, Args.arg{q, z, Args.arg{q2, y0, rest}}, body)

def Fast.mul(fits: Bool, s: S.St, t0: U32, h: U32, q: U32, z: U32, q2: U32, y0: U32, rest: Args, body: U32, +k: U32, +x: U32, +m: U32, w: U32) -> Job:
  match fits:
    case True{}:
      Fast.mul.of(U32.is_eq(x, S.ZERO()), s, t0, h, U32.mul(k, m), x, w, rest)
    case False{}:
      Fast.mul.big(Mulc.few(k, m), s, t0, h, q, z, q2, y0, rest, body, k, x, m, w)

# the second argument of a product is m successors of y: a literal when y is zero
# A product by rows: k times each row of the second number w, on the product of the rest x of the first one

def Mulc.base(zero: Bool, s: S.St, h: U32, x: U32, w: U32) -> S.St & U32:
  match zero:
    case True{}:
      (s, S.ZERO())
    case False{}:
      Fast.call2(S.Mk.app(s, 1, h, x), 2, w)

# r: the state and the product of the rows so far
def Mulc.next(r: S.St & U32, t0: U32, h: U32, xs: Args, body: U32, k: U32, y: U32) -> Job:
  (s, a) = r
  Job.mulc{s, t0, h, xs, body, k, a, y}

def Mulc.end(s: S.St, t0: U32, h: U32, xs: Args, body: U32, a: U32) -> Job:
  match xs:
    case Args.arg{_, _, Args.arg{_, _, rest}}:
      At.let.of((s, a), t0, rest)
    case ys:
      Fast.none(s, t0, h, ys, body)

def Mulc.row(few: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, +k: U32, a: U32, +m: U32, y: U32) -> Job:
  match few:
    case True{}:
      Mulc.next(Prod.of(31n, Prod.fits(k, m), (s, a), k, m), t0, h, xs, body, k, y)
    case False{}:
      Fast.none(s, t0, h, xs, body)

def Mulc.view(v: S.View, t0: U32, h: U32, xs: Args, body: U32, +k: U32, a: U32) -> Job:
  match v:
    case S.View{s, _, +m, y, _}:
      Mulc.row(Mulc.few(k, m), s, t0, h, xs, body, k, a, m, y)

# x is the weak head of the rest. way: 0 it is zero, 1 more successors, 2 something else
def Mulc.of(way: Nat, s: S.St, x: U32, t0: U32, h: U32, xs: Args, body: U32, k: U32, a: U32) -> Job:
  match way:
    case 0n:
      Mulc.end(s, t0, h, xs, body, a)
    case 1n:
      Mulc.view(S.Row.view(s, x), t0, h, xs, body, k, a)
    case _:
      Fast.none(s, t0, h, xs, body)

# the first row of the second argument w is m, and its rest is y
def Fast.mul.rows(few: Bool, s: S.St, t0: U32, +h: U32, q: U32, z: U32, q2: U32, y0: U32, rest: Args, body: U32, +k: U32, +x: U32, +m: U32, w: U32, y: U32) -> Job:
  match few:
    case True{}:
      Mulc.next(Prod.of(31n, Prod.fits(k, m), Mulc.base(U32.is_eq(x, S.ZERO()), s, h, x, w), k, m), t0, h, Args.arg{q, z, Args.arg{q2, y0, rest}}, body, k, y)
    case False{}:
      Fast.none(s, t0, h, Args.arg{q, z, Args.arg{q2, y0, rest}}, body)

# the second argument w is m successors of y: a literal when y is zero, and else rows
def Fast.mul.lit(lit: Bool, s: S.St, t0: U32, +h: U32, q: U32, z: U32, q2: U32, y0: U32, rest: Args, body: U32, +k: U32, +x: U32, +m: U32, +w: U32, y: U32) -> Job:
  match lit:
    case True{}:
      Fast.mul(Fast.fits(k, m), s, t0, h, q, z, q2, y0, rest, body, k, x, m, w)
    case False{}:
      Fast.mul.rows(Mulc.few(k, m), s, t0, h, q, z, q2, y0, rest, body, k, x, m, w, y)

# The pair of the quotient and the remainder of two literals: (.Tuple, a, b, ())

def Dm.end(r: S.St & U32) -> S.St & U32:
  (s, x) = r
  S.Mk.tup(s, 1, S.Lab.tuple(), x)

def Dm.a(r: S.St & U32, t: U32) -> S.St & U32:
  (s, x) = r
  Dm.end(S.Mk.tup(s, 1, x, t))

# the pair of the quotient a and the remainder that r gives
def Dm.q(r: S.St & U32, a: U32) -> S.St & U32:
  (s, t) = r
  Dm.a((s, a), t)

def Dm.r(r: S.St & U32, a: U32) -> S.St & U32:
  (s, y) = r
  Dm.q(S.Mk.tup(s, 1, y, S.Lab.unit()), a)

# Nat.divmod rests on the body of Nat.divmod.go
def Asked.dm(s: S.St) -> S.St & Bool:
  Asked.of(Def.body(s, 24), True{})

def Fast.dm.of(ok: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, a: U32, r: U32) -> Job:
  match ok xs:
    case True{} Args.arg{_, _, Args.arg{_, _, rest}}:
      At.let.of(Dm.r(Prod.suc((s, S.ZERO()), r), a), t0, rest)
    case _ ys:
      Fast.none(s, t0, h, ys, body)

def Fast.dm.end(r: S.St & Bool, t0: U32, h: U32, xs: Args, body: U32, a: U32, rr: U32) -> Job:
  (s, ok) = r
  Fast.dm.of(ok, s, t0, h, xs, body, a, rr)

# r: the state and the quotient so far
def Dmc.next(r: S.St & U32, t0: U32, h: U32, xs: Args, body: U32, m: U32, rr: U32, y: U32) -> Job:
  (s, a) = r
  Job.dmc{s, t0, h, xs, body, m, a, rr, y}

# t is the remainder so far and the next row, before the rest y: a run of t / m more for the quotient, while it fits
def Dmc.row(fits: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, +m: U32, a: U32, +t: U32, y: U32) -> Job:
  match fits:
    case True{}:
      Dmc.next(Prod.suc((s, a), U32.div(t, m)), t0, h, xs, body, m, U32.mod(t, m), y)
    case False{}:
      Fast.none(s, t0, h, xs, body)

# the next row is n successors of y: t = r + n has no carry
def Dmc.step(s: S.St, t0: U32, h: U32, xs: Args, body: U32, +m: U32, a: U32, r: U32, +n: U32, y: U32) -> Job:
  +t = U32.add(r, n)
  Dmc.row(Bool.and(U32.is_ge(t, n), U32.is_lt(U32.div(t, m), 2147483648)), s, t0, h, xs, body, m, a, t, y)

def Dmc.view(v: S.View, t0: U32, h: U32, xs: Args, body: U32, m: U32, a: U32, r: U32) -> Job:
  match v:
    case S.View{s, _, n, y, _}:
      Dmc.step(s, t0, h, xs, body, m, a, r, n, y)

# x is the weak head of the rest. way: 0 it is zero, 1 more successors, 2 something else
def Dmc.of(way: Nat, s: S.St, x: U32, t0: U32, h: U32, xs: Args, body: U32, m: U32, a: U32, r: U32) -> Job:
  match way:
    case 0n:
      Fast.dm.end(Asked.dm(s), t0, h, xs, body, a, r)
    case 1n:
      Dmc.view(S.Row.view(s, x), t0, h, xs, body, m, a, r)
    case _:
      Fast.none(s, t0, h, xs, body)

# Nat.divmod of k successors of x by m successors of y: m is a literal when y is zero, and the first row is k
def Fast.dm(lit: Bool, s: S.St, t0: U32, h: U32, xs: Args, body: U32, k: U32, x: U32, m: U32) -> Job:
  match lit:
    case True{}:
      Dmc.step(s, t0, h, xs, body, m, S.ZERO(), 0, k, x)
    case False{}:
      Fast.none(s, t0, h, xs, body)

def Fast.two.suc(f: Nat, s: S.St, t0: U32, h: U32, xs: Args, body: U32, +k: U32, x: U32, +m: U32, +y: U32, w: U32) -> Job:
  match f xs:
    case 5n Args.arg{q, z, Args.arg{q2, y0, rest}}:
      Fast.mul.lit(U32.is_eq(y, S.ZERO()), s, t0, h, q, z, q2, y0, rest, body, k, x, m, w, y)
    case 8n ys:
      Fast.dm(U32.is_eq(y, S.ZERO()), s, t0, h, ys, body, k, x, m)
    case _ Args.arg{_, _, Args.arg{_, _, rest}}:
      +c = U32.min(k, m)
      Fast.less.a(S.Mk.suc(s, U32.sub(k, c), x), t0, h, U32.sub(m, c), y, rest)
    case _ ys:
      Fast.none(s, t0, h, ys, body)

def Fast.two.view(v: S.View, w: U32, f: Nat, t0: U32, h: U32, xs: Args, body: U32, k: U32, x: U32) -> Job:
  match v:
    case S.View{s, _, m, y, _}:
      Fast.two.suc(f, s, t0, h, xs, body, k, x, m, y, w)

# w: the weak head of the second argument
def Fast.two(is_suc: Bool, s: S.St, +w: U32, f: Nat, t0: U32, h: U32, xs: Args, body: U32, k: U32, x: U32) -> Job:
  match is_suc:
    case True{}:
      Fast.two.view(S.Row.view(s, w), w, f, t0, h, xs, body, k, x)
    case False{}:
      Fast.none(s, t0, h, xs, body)

# The walk of a case tree
# -----------------------

type Leaf is Type:
  Leaf{s: S.St, t: U32, ys: Args, call: Bool}

def Leaf.arg(r: S.St & U32, f: U32, q: U32, ys: Args) -> Leaf:
  (s, y) = r
  +g = f
  Leaf{s, g, Args.arg{q, y, ys}, Ref.is_call(g)}

def Leaf.next(v: S.View, e: List<&2, U32>, ys: Args) -> Leaf:
  match v:
    case S.View{s, m, f, x, _}:
      Leaf.arg(Inst.of(s, x, e), f, S.Quan.of(m), ys)

# the leaf t with its values, on the arguments ys: only its arguments become terms, not the call
def Leaf.open(n: Nat, l: Leaf, +e: List<&2, U32>, t0: U32) -> Job:
  match n l:
    case 0n Leaf{s, _, _, _}:
      Job.done{S.St.halt(s), S.RFL()}
    case 1n+_ Leaf{s, t, ys, False{}}:
      At.let.of(Inst.of(s, t, e), t0, ys)
    case 1n+p Leaf{s, t, ys, True{}}:
      Leaf.open(p, Leaf.next(S.Row.view(s, t), e, ys), e, t0)

def Leaf.of(s: S.St, +t: U32, e: List<&2, U32>, t0: U32, ys: Args) -> Job:
  Leaf.open(S.Steps.of(t), Leaf{s, t, ys, Ref.is_call(t)}, e, t0)

# A pattern of a number, such as 3n+p, is a chain of λ-matches: one on a pair, one on .Succ, and so
# on. It takes its successors at once. A round is over when the next tree is no such pair of matches

# way: 0 u may be a round, 1 its λ-match may be one on .Succ, 2 its arm may be a λ-match on a pair, 3 over.
# u0: the start of the round. c: the successors before it
type Run is Type:
  Run{way: Nat, s: S.St, u0: U32, u: U32, c: U32}

def Run.next(way: Nat, v: S.View, u0: U32, +c: U32, max: U32) -> Run:
  match way v:
    case 0n S.View{s, _, +a, _, _}:
      Run{Bool.pick(Nat, S.Ref.is(a, S.K.MAT()), 1n, 3n), s, u0, a, c}
    case 1n S.View{s, _, k, +a, _}:
      Run{Bool.pick(Nat, Bool.and(U32.is_eq(k, 5), S.Ref.is(a, S.K.PRJ())), 2n, 3n), s, u0, a, c}
    case _ S.View{s, _, +a, _, _}:
      +d = U32.inc(c)
      Run{Bool.pick(Nat, Bool.and(U32.is_lt(d, max), S.Ref.is(a, S.K.PRJ())), 0n, 3n), s, a, a, d}

def Run.go(n: Nat, r: Run, +max: U32) -> Run:
  match n r:
    case 0n r:
      r
    case 1n+p Run{0n, s, u0, u, c}:
      Run.go(p, Run.next(0n, S.Row.view(s, u), u0, c, max), max)
    case 1n+p Run{1n, s, u0, u, c}:
      Run.go(p, Run.next(1n, S.Row.view(s, u), u0, c, max), max)
    case 1n+p Run{2n, s, u0, u, c}:
      Run.go(p, Run.next(2n, S.Row.view(s, u), u0, c, max), max)
    case 1n+_ r:
      r

def Args.units(n: Nat, +q: U32, ys: Args) -> Args:
  match n:
    case 0n:
      ys
    case 1n+p:
      Args.arg{q, S.Lab.unit(), Args.units(p, q, ys)}

def Need.suc.rest(r: S.St & U32, t0: U32, h: U32, xs: Args, u: U32, e: List<&2, U32>, +q: U32, ys: Args, c: U32) -> Job:
  (s, x) = r
  Job.tree{s, t0, h, xs, u, e, Args.arg{q, x, Args.units(U32.to_nat(c), q, ys)}}

# a pair on arguments
def Need.pair(pr: S.Parts, t0: U32, h: U32, xs: Args, a: U32, e: List<&2, U32>, +q: U32, ys: Args) -> Job:
  S.Parts{s, r, x, y} = pr
  Job.tree{s, t0, h, xs, a, e, Args.arg{S.Quan.fld(r, q), x, Args.arg{q, y, ys}}}

def Need.suc.if(none: Bool, s: S.St, u: U32, +c: U32, max: U32, r: U32, x: U32, t0: U32, h: U32, xs: Args, a: U32, e: List<&2, U32>, q: U32, ys: Args) -> Job:
  match none:
    case True{}:
      Need.pair(S.Parts.of(s, x), t0, h, xs, a, e, q, ys)
    case False{}:
      Need.suc.rest(S.Mk.suc(s, U32.sub(max, c), r), t0, h, xs, u, e, q, ys, c)

def Need.suc.run(run: Run, max: U32, r: U32, x: U32, t0: U32, h: U32, xs: Args, a: U32, e: List<&2, U32>, q: U32, ys: Args) -> Job:
  Run{_, s, u, _, +c} = run
  Need.suc.if(U32.is_zero(c), s, u, c, max, r, x, t0, h, xs, a, e, q, ys)

# x: max successors of r. t: the λ-match, and a its arm
def Need.suc(v: S.View, x: U32, t0: U32, h: U32, xs: Args, a: U32, e: List<&2, U32>, q: U32, ys: Args, +t: U32) -> Job:
  match v:
    case S.View{s, _, +max, r, _}:
      Need.suc.run(Run.go(S.Steps.of(t), Run{0n, s, t, t, 0}, max), max, r, x, t0, h, xs, a, e, q, ys)

def Need.lab(same: Bool, s: S.St, t0: U32, h: U32, xs: Args, a: U32, b: U32, e: List<&2, U32>, q: U32, x: U32, ys: Args) -> Job:
  match same:
    case True{}:
      Job.tree{s, t0, h, xs, a, e, ys}
    case False{}:
      Job.tree{s, t0, h, xs, b, e, Args.arg{q, x, ys}}

# way: 0 a pair, 1 successors, 2 a label, 3 none of what the λ-match needs. x: the weak head of y
def Need.way(way: Nat, s: S.St, +x: U32, t0: U32, h: U32, xs: Args, lab: U32, a: U32, b: U32, e: List<&2, U32>, q: U32, y: U32, ys: Args, t: U32) -> Job:
  match way:
    case 0n:
      Need.pair(S.Parts.of(s, x), t0, h, xs, a, e, q, ys)
    case 1n:
      Need.suc(S.Row.view(s, x), x, t0, h, xs, a, e, q, ys, t)
    case 2n:
      Need.lab(U32.is_eq(S.Ref.at(x), lab), s, t0, h, xs, a, b, e, q, x, ys)
    case _:
      Stuck.of(s, t0, h, xs, t, e, Args.arg{q, y, ys})

def Need.kind(+x: U32, pair: Bool) -> Nat:
  match pair:
    case True{}:
      Bool.pick(Nat, S.Ref.is(x, S.K.TUP()), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.SUC()), 1n, 3n))
    case False{}:
      Bool.pick(Nat, S.Ref.is(x, S.K.LAB()), 2n, 3n)

# Rewrites and quantities
# -----------------------

def Rwt.made(r: S.St & U32, t0: U32, xs: Args) -> Job:
  End.of(Spine.close(xs, r), t0)

# way: 0 e is {==}, 1 it is the weak head already, 2 it is a new one
def Rwt.step(way: Nat, s: S.St, t0: U32, h: U32, xs: Args, e: U32, p: U32, f: U32) -> Job:
  match way:
    case 0n:
      Job.at{s, t0, f, xs}
    case 1n:
      Rwt.made((s, h), t0, xs)
    case _:
      Rwt.made(S.Mk.three(s, 7, e, p, f, 2), t0, xs)

def Rwt.way(+e0: U32, +e: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(e, S.RFL()), 0n, Bool.pick(Nat, U32.is_eq(e, e0), 1n, 2n))

# way: 0 a is the smaller one, 1 b is, 2 not known
def Min.step(way: Nat, s: S.St, t0: U32, xs: Args, a: U32, b: U32) -> Job:
  match way:
    case 0n:
      Rwt.made((s, a), t0, xs)
    case 1n:
      Rwt.made((s, b), t0, xs)
    case _:
      Rwt.made(S.Mk.two(s, 8, 0, a, b, 0), t0, xs)

def Min.way(+a: U32, +b: U32) -> Nat:
  Bool.pick(
    Nat, U32.is_eq(a, S.Q2()), 1n,
    Bool.pick(
      Nat, Bool.or(U32.is_eq(b, S.Q2()), U32.is_eq(a, S.Q0())), 0n,
      Bool.pick(
        Nat, U32.is_eq(b, S.Q0()), 1n,
        Bool.pick(Nat, Bool.and(U32.is_eq(a, S.Q1()), U32.is_eq(b, S.Q1())), 0n, 2n))))

# Weak heads
# ----------

def Args.first(xs: Args) -> U32:
  match xs:
    case Args.arg{_, x, _}:
      x
    case Args.nil{}:
      S.RFL()

def Args.second(xs: Args) -> U32:
  match xs:
    case Args.arg{_, _, Args.arg{_, x, _}}:
      x
    case _:
      S.RFL()

# What a job does with the weak head x that it asked for

def After.need(r: S.St & U32, t0: U32, h: U32, xs: Args, +lab: U32, a: U32, b: U32, e: List<&2, U32>, q: U32, y: U32, ys: Args, t: U32) -> Job:
  (s, +x) = r
  Need.way(Need.kind(x, U32.is_zero(lab)), s, x, t0, h, xs, lab, a, b, e, q, y, ys, t)

def After.rwt(r: S.St & U32, t0: U32, h: U32, xs: Args, e: U32, p: U32, f: U32) -> Job:
  (s, +x) = r
  Rwt.step(Rwt.way(e, x), s, t0, h, xs, x, p, f)

def After.min(r: S.St & U32, t0: U32, xs: Args, b: U32) -> Job:
  (s, x) = r
  Job.min2{s, t0, xs, x, b}

def After.min2(r: S.St & U32, t0: U32, xs: Args, +a: U32) -> Job:
  (s, +x) = r
  Min.step(Min.way(a, x), s, t0, xs, a, x)

def After.fast(r: S.St & U32, t0: U32, h: U32, xs: Args, f: Nat, body: U32) -> Job:
  (s, +x) = r
  Fast.one(S.Ref.is(x, S.K.SUC()), s, x, f, t0, h, xs, body)

def After.fast2(r: S.St & U32, t0: U32, h: U32, xs: Args, f: Nat, body: U32, k: U32, x: U32) -> Job:
  (s, +w) = r
  Fast.two(S.Ref.is(w, S.K.SUC()), s, w, f, t0, h, xs, body, k, x)

def After.wcount(r: S.St & U32, t0: U32, h: U32, xs: Args, body: U32, w: U32, k: U32) -> Job:
  (s, +x) = r
  Wd.count(Fast.count.way(x), s, x, t0, h, xs, body, w, k)

def After.mulc(r: S.St & U32, t0: U32, h: U32, xs: Args, body: U32, k: U32, a: U32) -> Job:
  (s, +x) = r
  Mulc.of(Fast.count.way(x), s, x, t0, h, xs, body, k, a)

def After.dmc(r: S.St & U32, t0: U32, h: U32, xs: Args, body: U32, m: U32, a: U32, rr: U32) -> Job:
  (s, +x) = r
  Dmc.of(Fast.count.way(x), s, x, t0, h, xs, body, m, a, rr)

def After.count(r: S.St & U32, t0: U32, h: U32, xs: Args, body: U32, k: U32) -> Job:
  (s, +x) = r
  Fast.count(Fast.count.way(x), s, x, t0, h, xs, body, k)

# a λ-match needs y. When y has no step, its weak head is y: the machine goes on with no job for it
def Need.of(steps: Bool, s: S.St, t0: U32, h: U32, xs: Args, lab: U32, a: U32, b: U32, e: List<&2, U32>, q: U32, +y: U32, ys: Args, t: U32) -> Job:
  match steps:
    case True{}:
      Job.need{s, t0, h, xs, lab, a, b, e, q, y, ys, t}
    case False{}:
      After.need((s, y), t0, h, xs, lab, a, b, e, q, y, ys, t)

def Tree.lam(v: S.View, t0: U32, h: U32, xs: Args, t: U32, e: List<&2, U32>, ys: Args) -> Job:
  match v ys:
    case S.View{s, _, a, _, _} Args.arg{_, x, rest}:
      Job.tree{s, t0, h, xs, a, Con{x, e}, rest}
    case S.View{s, _, _, _, _} Args.nil{}:
      Stuck.of(s, t0, h, xs, t, e, Args.nil{})

def Tree.prj(v: S.View, t0: U32, h: U32, xs: Args, t: U32, e: List<&2, U32>, ys: Args) -> Job:
  match v ys:
    case S.View{s, _, a, _, _} Args.arg{q, +y, rest}:
      Need.of(S.Ref.can_step(y), s, t0, h, xs, 0, a, 0, e, q, y, rest, t)
    case S.View{s, _, _, _, _} Args.nil{}:
      Stuck.of(s, t0, h, xs, t, e, Args.nil{})

def Tree.mat(v: S.View, t0: U32, h: U32, xs: Args, t: U32, e: List<&2, U32>, ys: Args) -> Job:
  match v ys:
    case S.View{s, _, k, a, b} Args.arg{q, +y, rest}:
      Need.of(S.Ref.can_step(y), s, t0, h, xs, k, a, b, e, q, y, rest, t)
    case S.View{s, _, _, _, _} Args.nil{}:
      Stuck.of(s, t0, h, xs, t, e, Args.nil{})

def Var.value(is_var: Bool, x: U32, e: List<&2, U32>) -> U32:
  match is_var:
    case True{}:
      Env.get(e, S.Ref.at(x))
    case False{}:
      x

def Tree.node(node: Bool, s: S.St, m: U32, f: U32, +x: U32, t0: U32, h: U32, xs: Args, t: U32, +e: List<&2, U32>, ys: Args) -> Job:
  match node:
    case True{}:
      Job.tree{s, t0, h, xs, f, e, Args.arg{S.Quan.of(m), Var.value(S.Ref.is(x, S.K.VAR()), x, e), ys}}
    case False{}:
      Leaf.of(s, t, e, t0, ys)

def Tree.apl(v: S.View, t0: U32, h: U32, xs: Args, +t: U32, e: List<&2, U32>, ys: Args) -> Job:
  match v:
    case S.View{s, m, f, +x, _}:
      Tree.node(S.Ref.is_node(t, x), s, m, f, x, t0, h, xs, t, e, ys)

# way: the kind of the tree at t, the most frequent first
def Tree.way(+k: U32) -> Nat:
  S.Kind.way(k, 1431654741, 1431569189, 1431655765, 5n)

def Tree.kind(way: Nat, s: S.St, t0: U32, h: U32, xs: Args, +t: U32, e: List<&2, U32>, ys: Args) -> Job:
  match way:
    case 0n:
      Tree.mat(S.Row.view(s, t), t0, h, xs, t, e, ys)
    case 1n:
      Tree.apl(S.Row.view(s, t), t0, h, xs, t, e, ys)
    case 2n:
      Tree.lam(S.Row.view(s, t), t0, h, xs, t, e, ys)
    case 3n:
      Tree.prj(S.Row.view(s, t), t0, h, xs, t, e, ys)
    case 4n:
      Stuck.of(s, t0, h, xs, t, e, ys)
    case _:
      Leaf.of(s, t, e, t0, ys)

# the job stops: no step is left
def Job.halt(j: Job) -> S.St & U32:
  match j:
    case Job.done{s, _}:
      (S.St.halt(s), S.RFL())
    case Job.at{s, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.rwt{s, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.min{s, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.min2{s, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.tree{s, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.need{s, _, _, _, _, _, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.fast{s, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.fast2{s, _, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.count{s, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.wcount{s, _, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.dmc{s, _, _, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case Job.mulc{s, _, _, _, _, _, _, _}:
      (S.St.halt(s), S.RFL())

# what the job gives, in at most n steps
def Eval.run(n: Nat, j: Job) -> S.St & U32:
  match n j:
    case 0n k:
      Job.halt(k)
    case 1n+_ Job.done{s, t}:
      (s, t)
    case 1n+p Job.at{s, t0, h, xs}:
      Eval.run(p, At.tick(s, t0, h, xs))
    case 1n+p Job.tree{s, t0, h, xs, +t, e, ys}:
      Eval.run(p, Tree.kind(Tree.way(S.Ref.kind(t)), s, t0, h, xs, t, e, ys))
    case 1n++p Job.need{s, t0, h, xs, lab, a, b, e, q, +y, ys, t}:
      Eval.run(p, After.need(Eval.run(p, Want.of(s, y)), t0, h, xs, lab, a, b, e, q, y, ys, t))
    case 1n++p Job.rwt{s, t0, h, xs, +e, pm, f}:
      Eval.run(p, After.rwt(Eval.run(p, Want.of(s, e)), t0, h, xs, e, pm, f))
    case 1n++p Job.min{s, t0, _, xs, a, b}:
      Eval.run(p, After.min(Eval.run(p, Want.of(s, a)), t0, xs, b))
    case 1n++p Job.min2{s, t0, xs, a, b}:
      Eval.run(p, After.min2(Eval.run(p, Want.of(s, b)), t0, xs, a))
    case 1n++p Job.fast{s, t0, h, +xs, f, body}:
      Eval.run(p, After.fast(Eval.run(p, Want.of(s, Args.first(xs))), t0, h, xs, f, body))
    case 1n++p Job.fast2{s, t0, h, +xs, f, body, k, r}:
      Eval.run(p, After.fast2(Eval.run(p, Want.of(s, Args.second(xs))), t0, h, xs, f, body, k, r))
    case 1n++p Job.count{s, t0, h, xs, body, k, r}:
      Eval.run(p, After.count(Eval.run(p, Want.of(s, r)), t0, h, xs, body, k))
    case 1n++p Job.wcount{s, t0, h, xs, body, w, k, r}:
      Eval.run(p, After.wcount(Eval.run(p, Want.of(s, r)), t0, h, xs, body, w, k))
    case 1n++p Job.dmc{s, t0, h, xs, body, m, a, r, x}:
      Eval.run(p, After.dmc(Eval.run(p, Want.of(s, x)), t0, h, xs, body, m, a, r))
    case 1n++p Job.mulc{s, t0, h, xs, body, k, a, y}:
      Eval.run(p, After.mulc(Eval.run(p, Want.of(s, y)), t0, h, xs, body, k, a))

# the weak head of t, which needs no index
def Weak.of(s: S.St, +t: U32) -> S.St & U32:
  Eval.run(S.Steps.of(t), Want.of(s, t))

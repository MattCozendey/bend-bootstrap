import Base
import ./store.bend as S
import ./eval.bend as E

# Conv
# ====
#
# Whether two terms convert, and whether a type fits another one (bendtt.lean, "Equality"). No term
# here needs an index: a binder is opened with the free variable of the level l, and no term has one
# of l or above.

# Types
# -----

# a and b must convert, and so must the rest
type Goals is Data:
  Goals.nil{}
  Goals.eq{a: U32, b: U32, rest: Goals}

type Ask is Type:
  Ask.done{s: S.St, ok: Bool}
  Ask.pair{s: S.St, l: U32, a: U32, b: U32}
  Ask.all{s: S.St, l: U32, gs: Goals}
  # the calls (f x) and (g y) of one def, which are parts of a and b. When their arguments do not
  # convert, a and b still may
  Ask.calls{s: S.St, l: U32, f: U32, x: U32, g: U32, y: U32, a: U32, b: U32}

type Two is Type:
  Two{s: S.St, a: U32, b: U32}

# Results that are known
# ----------------------

def Same.slot(a: U32, b: U32) -> U32:
  U32.shrn(S.Hash.of(9, a, b, 0), 16n)

def World.same(w: S.World, slot: U32, x: S.Same) -> S.World:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      S.World{book, bm, defs, Array.set(S.Same, same, slot, x), seen, log, logged, turn, mark, wtop, wera, open}

def Same.kept(s: S.St, +a: U32, +b: U32, r: U32) -> S.St:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, +g, new, w}}:
      S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, World.same(w, Same.slot(a, b), S.Same{g, a, b, r})}}

def Same.keep.if(all: Bool, s: S.St, +a: U32, +b: U32) -> S.St:
  match all:
    case True{}:
      E.Fact.put(s, E.FACT.same(), a, b, 1)
    case False{}:
      s

# a and b convert (r = 1) or not (0), in this def; and in all defs when they convert and are of the book or its arena
def Same.keep(s: S.St, +a: U32, +b: U32, +r: U32) -> S.St:
  Same.keep.if(Bool.and(U32.is_eq(r, 1), E.Fact.is_far(U32.or(a, b))), Same.kept(s, a, b, r), a, b)

# 0 unknown, 1 they do not convert, 2 they do
def Same.hit(x: S.Same, g: U32, a: U32, b: U32) -> Nat:
  match x:
    case S.Same{g2, a2, b2, r}:
      Bool.pick(
        Nat, U32.is_zero(U32.or(U32.xor(g, g2), U32.or(U32.xor(a, a2), U32.xor(b, b2)))),
        Bool.pick(Nat, U32.is_zero(r), 1n, 2n), 0n)

type Known is Type:
  Known{s: S.St, k: Nat}

# what the table of comparisons has, and the book after the read
type Sought is Type:
  Sought{w: S.World, k: Nat}

def Same.got(
  r: Array<S.Same> & S.Same, a: U32, b: U32, +g: U32,
  book: Array<S.Head>, bm: U32, defs: Array<S.Def>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, wtop: U32, wera: U32, open: Bool
) -> Sought:
  (same, x) = r
  Sought{S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, Same.hit(x, g, a, b)}

def Same.world(w: S.World, +a: U32, +b: U32, g: U32) -> Sought:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      Same.got(Array.get(S.Same, same, Same.slot(a, b)), a, b, g, book, bm, defs, seen, log, logged, turn, mark, wtop, wera, open)

def Same.sought(o: Sought, rows: Array<S.Row>, left: U32, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32) -> Known:
  Sought{w, k} = o
  Known{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, k}

def Same.all(r: S.St & U32) -> Known:
  (s, +v) = r
  Known{s, Bool.pick(Nat, U32.is_zero(v), 0n, 2n)}

def Same.far.if(far: Bool, s: S.St, +a: U32, +b: U32) -> Known:
  match far:
    case True{}:
      Same.all(E.Fact.get(s, E.FACT.same(), a, b))
    case False{}:
      Known{s, 0n}

def Same.near(k: Known, +a: U32, +b: U32) -> Known:
  match k:
    case Known{s, 0n}:
      Same.far.if(E.Fact.is_far(U32.or(a, b)), s, a, b)
    case k:
      k

def Same.get(s: S.St, +a: U32, +b: U32) -> Known:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, +g, new, w}}:
      Same.near(Same.sought(Same.world(w, a, b, g), rows, left, heads, mask, weak, n, g, new), a, b)

# Questions
# ---------

def Ask.known(k: Known, l: U32, a: U32, b: U32) -> Ask:
  match k:
    case Known{s, 0n}:
      Ask.pair{s, l, a, b}
    case Known{s, 1n}:
      Ask.done{s, False{}}
    case Known{s, _}:
      Ask.done{s, True{}}

def Ask.if(same: Bool, s: S.St, l: U32, +a: U32, +b: U32) -> Ask:
  match same:
    case True{}:
      Ask.done{s, True{}}
    case False{}:
      Ask.known(Same.get(s, a, b), l, a, b)

def Ask.of(s: S.St, l: U32, +a: U32, +b: U32) -> Ask:
  Ask.if(U32.is_eq(a, b), s, l, U32.min(a, b), U32.max(a, b))

def Ask.one(a: U32, b: U32) -> Goals:
  Goals.eq{a, b, Goals.nil{}}

def Ask.when(ok: Bool, s: S.St, l: U32, gs: Goals) -> Ask:
  match ok:
    case True{}:
      Ask.all{s, l, gs}
    case False{}:
      Ask.done{s, False{}}

def Quan.same(m: U32, n: U32) -> Bool:
  U32.is_eq(S.Quan.of(m), S.Quan.of(n))

# the parts under a binder, with its variables put in
def Bind.two.b(r: S.St & U32, b: U32) -> Two:
  (s, d) = r
  Two{s, b, d}

def Bind.two.a(r: S.St & U32, d: U32, e: List<&2, U32>) -> Two:
  (s, b) = r
  Bind.two.b(E.Inst.of(s, d, e), b)

def Bind.two(s: S.St, b: U32, d: U32, +e: List<&2, U32>) -> Two:
  Bind.two.a(E.Inst.of(s, b, e), d, e)

def Ask.bind(t: Two, l: U32, a: U32, c: U32, d: U32) -> Ask:
  match t:
    case Two{s, x, y}:
      Ask.all{s, U32.add(l, d), Goals.eq{a, c, Ask.one(x, y)}}

# two binders with the domains a and c and the parts b and d
def Ask.binder.if(ok: Bool, s: S.St, +l: U32, a: U32, b: U32, c: U32, d: U32) -> Ask:
  match ok:
    case True{}:
      Ask.bind(Bind.two(s, b, d, [S.Ref.free(l)]), l, a, c, 1)
    case False{}:
      Ask.done{s, False{}}

def Ask.binder(ok: Bool, s: S.St, +l: U32, a: U32, b: U32, c: U32, d: U32) -> Ask:
  Ask.binder.if(Bool.and(ok, U32.is_lt(l, S.LEVELS())), s, l, a, b, c, d)

def Ask.rwt(t: Two, l: U32, a: U32, f: U32, c: U32, g: U32) -> Ask:
  match t:
    case Two{s, x, y}:
      Ask.all{s, U32.add(l, 2), Goals.eq{a, c, Goals.eq{x, y, Ask.one(f, g)}}}

# two rewrites, of a and c by the motives b and d to f and g
def Ask.rwts(fits: Bool, s: S.St, +l: U32, a: U32, b: U32, f: U32, c: U32, d: U32, g: U32) -> Ask:
  match fits:
    case True{}:
      Ask.rwt(Bind.two(s, b, d, [S.Ref.free(U32.inc(l)), S.Ref.free(l)]), l, a, f, c, g)
    case False{}:
      Ask.done{s, False{}}

def Ask.sucs.b(r: S.St & U32, l: U32, a: U32) -> Ask:
  (s, b) = r
  Ask.of(s, l, a, b)

def Ask.sucs.a(r: S.St & U32, l: U32, n: U32, y: U32) -> Ask:
  (s, a) = r
  Ask.sucs.b(S.Mk.suc(s, n, y), l, a)

# k successors of x, and n of y
def Ask.sucs(s: S.St, l: U32, +k: U32, x: U32, +n: U32, y: U32) -> Ask:
  +c = U32.min(k, n)
  Ask.sucs.a(S.Mk.suc(s, U32.sub(k, c), x), l, U32.sub(n, c), y)

def Ask.parts(k: Nat, v: S.View, l: U32, m: U32, a: U32, b: U32, c: U32) -> Ask:
  match k v:
    # a call: K.APP and K.APL
    case 1n S.View{s, n, x, y, _}:
      Ask.when(Quan.same(m, n), s, l, Goals.eq{a, x, Ask.one(b, y)})
    case 2n S.View{s, n, x, y, _}:
      Ask.when(Quan.same(m, n), s, l, Goals.eq{a, x, Ask.one(b, y)})
    # K.RWT
    case 7n S.View{s, _, x, y, z}:
      +l2 = l
      Ask.rwts(U32.is_lt(l2, S.LEVELS()), s, l2, a, b, c, x, y, z)
    # K.MIN
    case 8n S.View{s, _, x, y, _}:
      Ask.all{s, l, Goals.eq{a, x, Ask.one(b, y)}}
    # K.LAM
    case 9n S.View{s, n, x, _, _}:
      Ask.binder(U32.is_eq(U32.min(S.Quan.of(m), 1), U32.min(S.Quan.of(n), 1)), s, l, 0, a, 0, x)
    # K.PRJ
    case 10n S.View{s, _, x, _, _}:
      Ask.of(s, l, a, x)
    # K.MAT
    case 11n S.View{s, _, x, y, z}:
      Ask.when(U32.is_eq(a, x), s, l, Goals.eq{b, y, Ask.one(c, z)})
    # K.TUP
    case 13n S.View{s, n, x, y, _}:
      Ask.when(Quan.same(m, n), s, l, Goals.eq{a, x, Ask.one(b, y)})
    # K.SUC
    case 14n S.View{s, _, x, y, _}:
      Ask.sucs(s, l, a, b, x, y)
    # K.ALL and K.SIG
    case 17n S.View{s, n, x, y, _}:
      Ask.binder(Quan.same(m, n), s, l, a, b, x, y)
    case 18n S.View{s, n, x, y, _}:
      Ask.binder(Quan.same(m, n), s, l, a, b, x, y)
    # K.TYP
    case 19n S.View{s, _, x, _, _}:
      Ask.of(s, l, a, x)
    # K.EQL
    case 21n S.View{s, _, x, y, z}:
      Ask.all{s, l, Goals.eq{a, x, Goals.eq{b, y, Ask.one(c, z)}}}
    case _ S.View{s, _, _, _, _}:
      Ask.done{s, False{}}

def Ask.rows(v: S.View, k: U32, l: U32, b: U32) -> Ask:
  match v:
    case S.View{s, m, x, y, z}:
      Ask.parts(U32.to_nat(k), S.Row.view(s, b), l, m, x, y, z)

def Ask.pairs.b(p: S.Parts, l: U32, +q: U32, a: U32, b: U32) -> Ask:
  match p:
    case S.Parts{s, r, x, y}:
      Ask.when(U32.is_eq(q, r), s, l, Goals.eq{a, x, Ask.one(b, y)})

def Ask.pairs(p: S.Parts, l: U32, b: U32) -> Ask:
  match p:
    case S.Parts{s, q, x, y}:
      Ask.pairs.b(S.Parts.of(s, b), l, q, x, y)

# way: 0 two rows of the kind k, 1 two pairs, 2 heads that differ
def Ask.shapes(way: Nat, s: S.St, l: U32, a: U32, b: U32, k: U32) -> Ask:
  match way:
    case 0n:
      Ask.rows(S.Row.view(s, a), k, l, b)
    case 1n:
      Ask.pairs(S.Parts.of(s, a), l, b)
    case _:
      Ask.done{s, False{}}

# whether terms of the kind k have parts to compare
def Kind.has_parts(+k: U32) -> Bool:
  Bool.and(
    Bool.not(Bool.or(U32.is_eq(k, S.K.LAB()), Bool.or(U32.is_eq(k, S.K.FVR()), U32.is_eq(k, S.K.REF())))),
    Bool.not(Bool.or(U32.is_eq(k, S.K.EFQ()), Bool.or(U32.is_eq(k, S.K.ENU()), U32.is_eq(k, S.K.RFL())))))

def Ask.way(+a: U32, +b: U32) -> Nat:
  +k = S.Ref.kind(a)
  Bool.pick(
    Nat, U32.is_eq(k, S.Ref.kind(b)), Bool.pick(Nat, Kind.has_parts(k), 0n, 2n),
    Bool.pick(Nat, Bool.and(S.Ref.is_pair(a), S.Ref.is_pair(b)), 1n, 2n))

# way: 0 a and b are one, 1 they are the weak heads of themselves, 2 they are new ones
def Ask.heads.go(way: Nat, s: S.St, l: U32, +a: U32, +b: U32) -> Ask:
  match way:
    case 0n:
      Ask.done{s, True{}}
    case 1n:
      Ask.shapes(Ask.way(a, b), s, l, a, b, S.Ref.kind(a))
    case _:
      Ask.of(s, l, a, b)

def Ask.heads.b(r: S.St & U32, l: U32, a: U32, b: U32, +x: U32) -> Ask:
  (s, +y) = r
  Ask.heads.go(
    Bool.pick(Nat, U32.is_eq(x, y), 0n, Bool.pick(Nat, Bool.and(U32.is_eq(a, x), U32.is_eq(b, y)), 1n, 2n)), s, l, x, y)

def Ask.heads.a(r: S.St & U32, l: U32, a: U32, +b: U32) -> Ask:
  (s, x) = r
  Ask.heads.b(E.Weak.of(s, b), l, a, b, x)

# by the weak heads of a and b
def Ask.heads(s: S.St, l: U32, +a: U32, b: U32) -> Ask:
  Ask.heads.a(E.Weak.of(s, a), l, a, b)

def Calls.if(same: Bool, s: S.St, l: U32, f: U32, x: U32, g: U32, y: U32, a: U32, b: U32) -> Ask:
  match same:
    case True{}:
      Ask.calls{s, l, f, x, g, y, a, b}
    case False{}:
      Ask.heads(s, l, a, b)

def Calls.b(v: S.View, l: U32, m: U32, f: U32, x: U32, a: U32, b: U32) -> Ask:
  match v:
    case S.View{s, n, g, y, _}:
      Calls.if(Quan.same(m, n), s, l, f, x, g, y, a, b)

def Calls.a(v: S.View, l: U32, d: U32, a: U32, b: U32) -> Ask:
  match v:
    case S.View{s, m, f, x, _}:
      Calls.b(S.Row.view(s, d), l, m, f, x, a, b)

# way: 0 the calls c and d are one, 1 both have an argument, 2 they differ
def Calls.go(way: Nat, s: S.St, l: U32, c: U32, d: U32, a: U32, b: U32) -> Ask:
  match way:
    case 0n:
      Ask.done{s, True{}}
    case 1n:
      Calls.a(S.Row.view(s, c), l, d, a, b)
    case _:
      Ask.heads(s, l, a, b)

def Calls.of(s: S.St, l: U32, +c: U32, +d: U32, a: U32, b: U32) -> Ask:
  Calls.go(
    Bool.pick(Nat, U32.is_eq(c, d), 0n, Bool.pick(Nat, Bool.and(S.Ref.is(c, S.K.APP()), S.Ref.is(d, S.K.APP())), 1n, 2n)),
    s, l, c, d, a, b)

def Ask.start.if(same: Bool, s: S.St, l: U32, +a: U32, +b: U32) -> Ask:
  match same:
    case True{}:
      Calls.of(s, l, a, b, a, b)
    case False{}:
      Ask.heads(s, l, a, b)

type Climb is Type:
  # t is a part of the call. call: it is a call too
  Climb{s: S.St, t: U32, call: Bool}

def Climb.of(s: S.St, +t: U32) -> Climb:
  Climb{s, t, E.Ref.is_call(t)}

def Climb.next(v: S.View) -> Climb:
  match v:
    case S.View{s, _, f, _, _}:
      Climb.of(s, f)

def Climb.go(n: Nat, c: Climb) -> S.St & U32:
  match n c:
    case 0n Climb{s, t, _}:
      (s, t)
    case 1n+_ Climb{s, t, False{}}:
      (s, t)
    case 1n+p Climb{s, t, True{}}:
      Climb.go(p, Climb.next(S.Row.view(s, t)))

# the head of the call t
def Call.head(s: S.St, +t: U32) -> S.St & U32:
  Climb.go(S.Steps.of(t), Climb.of(s, t))

def Ask.start.b(r: S.St & U32, l: U32, a: U32, b: U32, +ha: U32) -> Ask:
  (s, hb) = r
  Ask.start.if(Bool.and(S.Ref.is(ha, S.K.REF()), U32.is_eq(ha, hb)), s, l, a, b)

def Ask.start.a(r: S.St & U32, l: U32, a: U32, +b: U32) -> Ask:
  (s, ha) = r
  Ask.start.b(Call.head(s, b), l, a, b, ha)

def Ask.start(s: S.St, l: U32, +a: U32, b: U32) -> Ask:
  Ask.start.a(Call.head(s, a), l, a, b)

# Comparison
# ----------

def Ask.rest(r: S.St & Bool, l: U32, gs: Goals) -> Ask:
  (s, ok) = r
  Ask.when(ok, s, l, gs)

def Calls.next.if(ok: Bool, s: S.St, l: U32, f: U32, g: U32, a: U32, b: U32) -> Ask:
  match ok:
    case True{}:
      Calls.of(s, l, f, g, a, b)
    case False{}:
      Ask.heads(s, l, a, b)

def Calls.next(r: S.St & Bool, l: U32, f: U32, g: U32, a: U32, b: U32) -> Ask:
  (s, ok) = r
  Calls.next.if(ok, s, l, f, g, a, b)

def Ask.keep(r: S.St & Bool, a: U32, b: U32) -> S.St & Bool:
  (s, +ok) = r
  (Same.keep(s, a, b, Bool.pick(U32, ok, 1, 0)), ok)

def Ask.halt(c: Ask) -> S.St & Bool:
  match c:
    case Ask.done{s, _}:
      (S.St.halt(s), False{})
    case Ask.pair{s, _, _, _}:
      (S.St.halt(s), False{})
    case Ask.all{s, _, _}:
      (S.St.halt(s), False{})
    case Ask.calls{s, _, _, _, _, _, _, _}:
      (S.St.halt(s), False{})

def Ask.run(n: Nat, c: Ask) -> S.St & Bool:
  match n c:
    case 0n c:
      Ask.halt(c)
    case 1n+_ Ask.done{s, ok}:
      (s, ok)
    case 1n+p Ask.pair{s, l, +a, +b}:
      Ask.keep(Ask.run(p, Ask.start(s, l, a, b)), a, b)
    case 1n+_ Ask.all{s, _, Goals.nil{}}:
      (s, True{})
    case 1n++p Ask.all{s, +l, Goals.eq{a, b, rest}}:
      Ask.run(p, Ask.rest(Ask.run(p, Ask.of(s, l, a, b)), l, rest))
    case 1n++p Ask.calls{s, +l, f, x, g, y, a, b}:
      Ask.run(p, Calls.next(Ask.run(p, Ask.of(s, l, x, y)), l, f, g, a, b))

# whether a and b convert
def Conv.of(s: S.St, l: U32, +a: U32, b: U32) -> S.St & Bool:
  Ask.run(S.Steps.of(a), Ask.of(s, l, a, b))

# Quantities and types that fit
# -----------------------------

# whether the quantity g is at least h. all: g is the smaller one of g and g2, else h of h and h2
type Ge is Type:
  Ge.done{s: S.St, ok: Bool}
  Ge.ask{s: S.St, l: U32, g: U32, h: U32}
  Ge.two{s: S.St, l: U32, all: Bool, g: U32, h: U32, g2: U32, h2: U32}

def Ge.min(v: S.View, left: Bool, l: U32, +x: U32) -> Ge:
  match v left:
    case S.View{s, _, a, b, _} True{}:
      Ge.two{s, l, True{}, a, x, b, x}
    case S.View{s, _, a, b, _} False{}:
      Ge.two{s, l, False{}, x, a, x, b}

def Ge.is(r: S.St & Bool) -> Ge:
  (s, ok) = r
  Ge.done{s, ok}

# way: 0 g is a smaller one of two, 1 h is, 2 it holds, 3 they must convert
def Ge.go(way: Nat, s: S.St, l: U32, g: U32, h: U32) -> Ge:
  match way:
    case 0n:
      Ge.min(S.Row.view(s, g), True{}, l, h)
    case 1n:
      Ge.min(S.Row.view(s, h), False{}, l, g)
    case 2n:
      Ge.done{s, True{}}
    case _:
      Ge.is(Conv.of(s, l, g, h))

def Ge.b(r: S.St & U32, l: U32, +g: U32) -> Ge:
  (s, +h) = r
  Ge.go(
    Bool.pick(
      Nat, S.Ref.is(g, S.K.MIN()), 0n,
      Bool.pick(
        Nat, S.Ref.is(h, S.K.MIN()), 1n,
        Bool.pick(Nat, Bool.or(U32.is_eq(g, S.Q2()), Bool.or(U32.is_eq(h, S.Q0()), U32.is_eq(h, S.Q1()))), 2n, 3n))),
    s, l, g, h)

def Ge.a(r: S.St & U32, l: U32, h: U32) -> Ge:
  (s, g) = r
  Ge.b(E.Weak.of(s, h), l, g)

def Ge.next.if(all: Bool, ok: Bool, s: S.St, l: U32, g: U32, h: U32) -> Ge:
  match all ok:
    case True{} True{}:
      Ge.ask{s, l, g, h}
    case False{} False{}:
      Ge.ask{s, l, g, h}
    case True{} False{}:
      Ge.done{s, False{}}
    case False{} True{}:
      Ge.done{s, True{}}

def Ge.next(r: S.St & Bool, all: Bool, l: U32, g: U32, h: U32) -> Ge:
  (s, ok) = r
  Ge.next.if(all, ok, s, l, g, h)

def Ge.halt(c: Ge) -> S.St & Bool:
  match c:
    case Ge.done{s, _}:
      (S.St.halt(s), False{})
    case Ge.ask{s, _, _, _}:
      (S.St.halt(s), False{})
    case Ge.two{s, _, _, _, _, _, _}:
      (S.St.halt(s), False{})

def Ge.run(n: Nat, c: Ge) -> S.St & Bool:
  match n c:
    case 0n c:
      Ge.halt(c)
    case 1n+_ Ge.done{s, ok}:
      (s, ok)
    case 1n+p Ge.ask{s, l, g, h}:
      Ge.run(p, Ge.a(E.Weak.of(s, g), l, h))
    case 1n++p Ge.two{s, +l, all, g, h, g2, h2}:
      Ge.run(p, Ge.next(Ge.run(p, Ge.ask{s, l, g, h}), all, l, g2, h2))

type Fit is Type:
  Fit.done{s: S.St, ok: Bool}
  Fit.ask{s: S.St, l: U32, u: U32, t: U32}
  # u fits t, and then u2, which needs one index, fits t2 at the level l
  Fit.two{s: S.St, l: U32, u: U32, t: U32, u2: U32, t2: U32}

def Fit.is(r: S.St & Bool) -> Fit:
  (s, ok) = r
  Fit.done{s, ok}

type Sub is Type:
  # way: 0 look at the labels ks, 1 one of them is missing, 2 all are there. k: the first one, rest: the others
  Sub{way: Nat, s: S.St, k: U32, rest: U32}

def Sub.view(v: S.View) -> Sub:
  match v:
    case S.View{s, _, k, rest, _}:
      Sub{0n, s, k, rest}

def Sub.if(way: Nat, s: S.St, ks: U32) -> Sub:
  match way:
    case 0n:
      Sub.view(S.Row.view(s, ks))
    case way:
      Sub{way, s, 0, 0}

def Sub.next(r: S.St & Bool, +rest: U32) -> Sub:
  (s, ok) = r
  Sub.if(Bool.pick(Nat, ok, Bool.pick(Nat, U32.is_zero(S.Ref.at(rest)), 2n, 0n), 1n), s, rest)

def Sub.go(n: Nat, x: Sub, +js: U32) -> S.St & Bool:
  match n x:
    case 0n Sub{_, s, _, _}:
      (S.St.halt(s), False{})
    case 1n+p Sub{0n, s, k, rest}:
      Sub.go(p, Sub.next(S.Labels.has(s, js, k), rest), js)
    case 1n+_ Sub{1n, s, _, _}:
      (s, False{})
    case 1n+_ Sub{_, s, _, _}:
      (s, True{})

# whether each label of the enum ks is one of js
def Enum.fits(s: S.St, +ks: U32, js: U32) -> S.St & Bool:
  Sub.go(S.Steps.of(ks), Sub.if(Bool.pick(Nat, U32.is_zero(S.Ref.at(ks)), 2n, 0n), s, ks), js)

def Fit.all(ok: Bool, s: S.St, l: U32, a: U32, b: U32, c: U32, d: U32) -> Fit:
  match ok:
    case True{}:
      Fit.two{s, l, c, a, b, d}
    case False{}:
      Fit.done{s, False{}}

def Fit.rows.b(v: S.View, typ: Bool, l: U32, m: U32, +a: U32, b: U32) -> Fit:
  match v typ:
    case S.View{s, _, h, _, _} True{}:
      Fit.is(Ge.run(S.Steps.of(a), Ge.ask{s, l, a, h}))
    case S.View{s, n, c, d, _} False{}:
      Fit.all(Quan.same(m, n), s, l, a, b, c, d)

def Fit.rows(v: S.View, typ: Bool, l: U32, t: U32) -> Fit:
  match v:
    case S.View{s, m, a, b, _}:
      Fit.rows.b(S.Row.view(s, t), typ, l, m, a, b)

# u, t: the weak heads of u0 and t0. The calls of one def convert faster as they are
# way: 0 u and t are one, 1 two kinds, 2 two enums, 3 two ∀s, 4 they must convert
def Fit.go(way: Nat, s: S.St, l: U32, u: U32, t: U32, u0: U32, t0: U32) -> Fit:
  match way:
    case 0n:
      Fit.done{s, True{}}
    case 1n:
      Fit.rows(S.Row.view(s, u), True{}, l, t)
    case 2n:
      Fit.is(Enum.fits(s, u, t))
    case 3n:
      Fit.rows(S.Row.view(s, u), False{}, l, t)
    case _:
      Fit.is(Conv.of(s, l, u0, t0))

def Fit.way(+u: U32, +t: U32) -> Nat:
  +k = S.Ref.kind(u)
  Bool.pick(
    Nat, U32.is_eq(u, t), 0n,
    Bool.pick(
      Nat, U32.is_eq(k, S.Ref.kind(t)),
      Bool.pick(
        Nat, U32.is_eq(k, S.K.TYP()), 1n,
        Bool.pick(Nat, U32.is_eq(k, S.K.ENU()), 2n, Bool.pick(Nat, U32.is_eq(k, S.K.ALL()), 3n, 4n))),
      4n))

def Fit.b(r: S.St & U32, l: U32, +u: U32, u0: U32, t0: U32) -> Fit:
  (s, +t) = r
  Fit.go(Fit.way(u, t), s, l, u, t, u0, t0)

def Fit.a(r: S.St & U32, l: U32, +t: U32, u0: U32) -> Fit:
  (s, u) = r
  Fit.b(E.Weak.of(s, t), l, u, u0, t)

def Fit.of(same: Bool, s: S.St, l: U32, +u: U32, t: U32) -> Fit:
  match same:
    case True{}:
      Fit.done{s, True{}}
    case False{}:
      Fit.a(E.Weak.of(s, u), l, t, u)

def Fit.next.at(t: Two, l: U32) -> Fit:
  match t:
    case Two{s, u, v}:
      Fit.ask{s, U32.inc(l), u, v}

def Fit.next.if(ok: Bool, s: S.St, +l: U32, u: U32, t: U32) -> Fit:
  match ok:
    case True{}:
      Fit.next.at(Bind.two(s, u, t, [S.Ref.free(l)]), l)
    case False{}:
      Fit.done{s, False{}}

def Fit.next(r: S.St & Bool, l: U32, u: U32, t: U32) -> Fit:
  (s, ok) = r
  +l2 = l
  Fit.next.if(Bool.and(ok, U32.is_lt(l2, S.LEVELS())), s, l2, u, t)

def Fit.halt(c: Fit) -> S.St & Bool:
  match c:
    case Fit.done{s, _}:
      (S.St.halt(s), False{})
    case Fit.ask{s, _, _, _}:
      (S.St.halt(s), False{})
    case Fit.two{s, _, _, _, _, _}:
      (S.St.halt(s), False{})

def Fit.run(n: Nat, c: Fit) -> S.St & Bool:
  match n c:
    case 0n c:
      Fit.halt(c)
    case 1n+_ Fit.done{s, ok}:
      (s, ok)
    case 1n+p Fit.ask{s, l, +u, +t}:
      Fit.run(p, Fit.of(U32.is_eq(u, t), s, l, u, t))
    case 1n++p Fit.two{s, +l, u, t, u2, t2}:
      Fit.run(p, Fit.next(Fit.run(p, Fit.ask{s, l, u, t}), l, u2, t2))

# whether the type u fits the type t
def Fits.of(s: S.St, l: U32, +u: U32, t: U32) -> S.St & Bool:
  Fit.run(S.Steps.of(u), Fit.ask{s, l, u, t})

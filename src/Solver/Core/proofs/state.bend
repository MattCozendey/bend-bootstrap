import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./sealed.bend as Se

# A good state
# ============
#
# The store as Data (M), and what holds of it at all times (Ok), for the names N, the defs ds and the rows
# w. Each function of the core has one lemma: from a good state and numbers that stand for terms it gives a
# good state with more rows (Later), and a number that stands for a term. What the term has to do with the
# others holds only while there are steps left (May): a run that has none left gives any term.

# What does not change
# --------------------

# checks: a def is checked; else the book is read, and then no number has bit 31. w0: rows that all w have
# The store has room for 2^d rows
type Ctx is Data:
  Ctx{checks: Bool, N: Mg.Names, ds: List<&2, Bk.Def>, w0: Mg.Rows, d: Nat}

def Ctx.checks(c: Ctx) -> Bool:
  match c:
    case Ctx{x, _, _, _, _}:
      x

def Ctx.N(c: Ctx) -> Mg.Names:
  match c:
    case Ctx{_, x, _, _, _}:
      x

def Ctx.ds(c: Ctx) -> List<&2, Bk.Def>:
  match c:
    case Ctx{_, _, x, _, _}:
      x

def Ctx.w0(c: Ctx) -> Mg.Rows:
  match c:
    case Ctx{_, _, _, x, _}:
      x

def Ctx.d(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, x}:
      x

# t stands for T
def Is(-c: Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term) -> Data:
  Mg.Is<Ctx.N(c), w, t, T>

# while the book is read, no number has bit 31
def Older(-c: Ctx, -t: U32) -> Data:
  {Bool.or(Ctx.checks(c), Bool.not(Mg.Ref.is_new(t))) == True{} : Bool}

# The state as Data
# -----------------

type World is Data:
  World{
    book: Lf.Leaf<S.Head>, bm: U32, defs: Lf.Leaf<S.Def>, same: Lf.Leaf<S.Same>, seen: Lf.Leaf<U32>, log: Lf.Leaf<U32>,
    logged: U32, turn: U32, mark: U32, top: U32, era: U32, open: Bool}

type M is Data:
  M{
    rows: Lf.Leaf<S.Row>, heads: Lf.Leaf<S.Head>, mask: U32, weak: Lf.Leaf<S.Weak>, n: U32, g: U32, new: U32, left: U32, w: World}

def wo(w: World) -> S.World:
  match w:
    case World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      S.World{
        Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open}

def st(m: M) -> S.St:
  match m:
    case M{rows, heads, mask, weak, n, g, new, left, w}:
      S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, wo(w)}}

def M.rows(m: M) -> Lf.Leaf<S.Row>:
  match m:
    case M{x, _, _, _, _, _, _, _, _}:
      x

def M.heads(m: M) -> Lf.Leaf<S.Head>:
  match m:
    case M{_, x, _, _, _, _, _, _, _}:
      x

def M.mask(m: M) -> U32:
  match m:
    case M{_, _, x, _, _, _, _, _, _}:
      x

def M.weak(m: M) -> Lf.Leaf<S.Weak>:
  match m:
    case M{_, _, _, x, _, _, _, _, _}:
      x

def M.n(m: M) -> U32:
  match m:
    case M{_, _, _, _, x, _, _, _, _}:
      x

def M.g(m: M) -> U32:
  match m:
    case M{_, _, _, _, _, x, _, _, _}:
      x

def M.new(m: M) -> U32:
  match m:
    case M{_, _, _, _, _, _, x, _, _}:
      x

def M.left(m: M) -> U32:
  match m:
    case M{_, _, _, _, _, _, _, x, _}:
      x

def M.w(m: M) -> World:
  match m:
    case M{_, _, _, _, _, _, _, _, x}:
      x

# the steps that a store of room rows has left after the text (impl.bend, St.refill)
def M.fill(m: M, +room: U32) -> M:
  match m:
    case M{rows, heads, mask, weak, +n, g, new, left, w}:
      M{rows, heads, mask, weak, n, g, new, Bool.pick(U32, U32.is_zero(left), 0, U32.sub(room, n)), w}

def World.book(w: World) -> Lf.Leaf<S.Head>:
  match w:
    case World{x, _, _, _, _, _, _, _, _, _, _, _}:
      x

def World.defs(w: World) -> Lf.Leaf<S.Def>:
  match w:
    case World{_, _, x, _, _, _, _, _, _, _, _, _}:
      x

def World.same(w: World) -> Lf.Leaf<S.Same>:
  match w:
    case World{_, _, _, x, _, _, _, _, _, _, _, _}:
      x

def World.mark(w: World) -> U32:
  match w:
    case World{_, _, _, _, _, _, _, _, x, _, _, _}:
      x

def Head.r(h: S.Head) -> U32:
  match h:
    case S.Head{_, r}:
      r

# the place of the first row of a check
def Mark(m: M) -> Nat:
  U32.to_nat(World.mark(M.w(m)))

def World.top(w: World) -> U32:
  match w:
    case World{_, _, _, _, _, _, _, _, _, x, _, _}:
      x

def World.era(w: World) -> U32:
  match w:
    case World{_, _, _, _, _, _, _, _, _, _, x, _}:
      x

def World.open(w: World) -> Bool:
  match w:
    case World{_, _, _, _, _, _, _, _, _, _, _, x}:
      x

# While there are steps
# ---------------------

# P holds, or the state m has no step left
type May<-m: M, -P: Data> is Data:
  May.dead{e: {U32.is_zero(M.left(m)) == True{} : Bool}}
  May.yes{p: P}

# Numbers of rows
# ---------------

# no part of a row that is a term of this check, or the number itself is one
def New.ok(t: U32, a: U32, b: U32, c: U32) -> Bool:
  Bool.or(Mg.Ref.is_new(t), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c)))))

# i is 0, or the number of a term that has a row in w. k: a def is checked; else no number has bit 31
type Num<-k: Bool, -w: Mg.Rows, -i: U32> is Data:
  Num.none{e: {U32.is_zero(i) == True{} : Bool}}
  Num.some{
    m: U32, a: U32, b: U32, c: U32, nz: {U32.is_zero(i) == False{} : Bool}, in: Mg.In<w, Mg.Ent{Mg.Idx(i), m, a, b, c}>,
    km: {U32.shrn(m, 27n) == S.Ref.kind(i) : U32},
    lm: {S.Ref.loose(i) == U32.min(S.Mask.loose(m), 3) : U32},
    nw: {New.ok(i, a, b, c) == True{} : Bool},
    ol: {Bool.or(k, Bool.not(Mg.Ref.is_new(i))) == True{} : Bool}}

# the parts of a row: while the book is read none has bit 31, and the rest of a list of labels needs no index
def Parts.ok(k: Bool, +m: U32, a: U32, +b: U32, c: U32) -> Bool:
  Bool.and(
    Bool.or(k, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c))))),
    Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)))

# the rows that stay (of the book and of its arena) and those of a check, in w: bit 31 of the place of an entry
def Nb(w: Mg.Rows) -> Nat:
  match w:
    case Nil{}:
      0n
    case Con{Mg.Ent{i, _, _, _, _}, +rest}:
      Bool.pick(Nat, Mg.Ref.is_new(i), Nb(rest), 1n+Nb(rest))

def Nc(w: Mg.Rows) -> Nat:
  match w:
    case Nil{}:
      0n
    case Con{Mg.Ent{i, _, _, _, _}, +rest}:
      Bool.pick(Nat, Mg.Ref.is_new(i), 1n+Nc(rest), Nc(rest))

# the place of the next row after the rows rest: one of a check comes after the others of the check, from M on; one
# that stays after the others that stay, from 1 on
def PlaceN(+M: Nat, nw: Bool, +rest: Mg.Rows) -> Nat:
  Bool.pick(Nat, nw, Nat.add(Nc(rest), M), 1n+Nb(rest))

# its number: bit 31 for a row of a check
def Place(+M: Nat, nw: Bool, +rest: Mg.Rows) -> U32:
  Bool.pick(U32, nw, U32.or(U.U(Nat.add(Nc(rest), M)), 2147483648), U.U(1n+Nb(rest)))

# the place of the next row of the store: k, a def is checked
def Next(k: Bool, +M: Nat, +w: Mg.Rows) -> Nat:
  Bool.pick(Nat, k, Nat.add(Nc(w), M), 1n+Nb(w))

# the rows that stay
def Base(w: Mg.Rows) -> Mg.Rows:
  match w:
    case Nil{}:
      Nil{}
    case Con{Mg.Ent{+i, +m, +a, +b, +c}, +rest}:
      Bool.pick(Mg.Rows, Mg.Ref.is_new(i), Base(rest), Con{Mg.Ent{i, m, a, b, c}, Base(rest)})

# a row that stays has parts and a chain that stay
def Stays(+i: U32, a: U32, b: U32, c: U32, next: U32) -> Bool:
  Bool.or(Mg.Ref.is_new(i), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, next))))))

# the row of the entry e, which comes after the rows of rest. R: what holds of those
type Row.Ok<-k: Bool, -M: Nat, -e: Mg.Ent, -rest: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -R: Data> is Data:
  Row.Ok{
    i: U32, m: U32, a: U32, b: U32, c: U32, next: U32, ee: {e == Mg.Ent{i, m, a, b, c} : Mg.Ent},
    ei: {i == Place(M, Mg.Ref.is_new(i), rest) : U32}, ea: {S.Ref.at(i) == U.U(PlaceN(M, Mg.Ref.is_new(i), rest)) : U32},
    nz: {U32.is_zero(S.Ref.at(i)) == False{} : Bool}, at: {P.At(S.Row, rows, U.U(PlaceN(M, Mg.Ref.is_new(i), rest))) == S.Row{m, a, b, c, next} : S.Row}, op: {Parts.ok(k, m, a, b, c) == True{} : Bool},
    bo: {Stays(i, a, b, c, next) == True{} : Bool}, nx: Num<k, all, next>, r: R}

# the rows of the store hold the entries of w: those of a check one after the other from the place M on, the others
# from the place 1 on; and each chain goes on to a row of all
def Rows.Ok(-k: Bool, -M: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{e, +rest}:
      Row.Ok<k, M, e, rest, all, rows, Rows.Ok(k, M, rest, all, rows)>

# the same with a copy of w, for the proofs that go over it: elsewhere w is erased
type Rows.Held<-k: Bool, -M: Nat, -w: Mg.Rows, -rows: Lf.Leaf<S.Row>> is Data:
  Rows.Held{v: Mg.Rows, e: {v == w : Mg.Rows}, ok: Rows.Ok(k, M, v, v, rows)}

# What the tables hold. g: the stamp of now
# -----------------------------------------

def Lt(a: U32, b: U32) -> Bool:
  Nat.is_lt(U32.to_nat(a), U32.to_nat(b))

type HeadOk<-k: Bool, -w: Mg.Rows, -g: U32, -x: S.Head> is Data:
  HeadOk.old{g2: U32, r: U32, e: {x == S.Head{g2, r} : S.Head}, lt: {Lt(g2, g) == True{} : Bool}}
  HeadOk.now{r: U32, e: {x == S.Head{g, r} : S.Head}, p: Num<k, w, r>}

# r is the weak head of t, and needs no index, also when no step is left
type WeakOk<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: M, -x: S.Weak> is Data:
  WeakOk.old{g2: U32, t: U32, r: U32, e: {x == S.Weak{g2, t, r} : S.Weak}, lt: {Lt(g2, g) == True{} : Bool}}
  WeakOk.now{
    t: U32, r: U32, e: {x == S.Weak{g, t, r} : S.Weak}, T: Bk.Term, R: Bk.Term,
    pt: Mg.Is<N, w, t, T>, pr: Mg.Is<N, w, r, R>, q: May<m, MF.Run<ds, T, R>>, tr: {Mg.Term.loose(R) == 0n : Nat}}

# r is not 0 when a and b convert: a 0 says nothing
type SameOk<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: M, -x: S.Same> is Data:
  SameOk.old{g2: U32, a: U32, b: U32, r: U32, e: {x == S.Same{g2, a, b, r} : S.Same}, lt: {Lt(g2, g) == True{} : Bool}}
  SameOk.no{g2: U32, a: U32, b: U32, e: {x == S.Same{g2, a, b, 0} : S.Same}}
  SameOk.now{
    a: U32, b: U32, r: U32, e: {x == S.Same{g, a, b, r} : S.Same}, A: Bk.Term, B: Bk.Term,
    pa: Mg.Is<N, w, a, A>, pb: Mg.Is<N, w, b, B>, q: May<m, TD.ConvD<ds, A, B>>}

# Facts of all defs (eval.bend, Facts)
# ------------------------------------
#
# What a fact says holds in this book and in the book with a head for each opaque def (sealed.bend). The facts are in the upper half of each table, the check of one def in the lower one.

# the entry that no fact wrote, or: r is the weak head of t
type FactW<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Weak> is Data:
  FactW.none{e: {x == S.Weak{0, 0, 0} : S.Weak}}
  FactW.is{
    s: U32, t: U32, r: U32, e: {x == S.Weak{s, t, r} : S.Weak}, nz: {U32.is_zero(s) == False{} : Bool}, T: Bk.Term, R: Bk.Term,
    pt: Mg.Is<N, w, t, T>, pr: Mg.Is<N, w, r, R>, q: MF.Run<Se.Sealed(ds), T, R>, q2: MF.Run<ds, T, R>, tr: {Mg.Term.loose(R) == 0n : Nat},
    nn: {Mg.Ref.is_new(U32.or(t, r)) == False{} : Bool}}
  # a fact of another book, on a term that has no meaning in this one (a part of the book, part_cut.bend)
  FactW.lost{
    s: U32, t: U32, r: U32, e: {x == S.Weak{s, t, r} : S.Weak}, nz: {U32.is_zero(s) == False{} : Bool}, u: Mg.Unmeant<N, w, t>,
    nn: {Mg.Ref.is_new(U32.or(t, r)) == False{} : Bool}}

# the entry that no fact wrote, or: a and b convert
type FactS<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Same> is Data:
  FactS.none{e: {x == S.Same{0, 0, 0, 0} : S.Same}}
  FactS.is{
    s: U32, a: U32, b: U32, r: U32, e: {x == S.Same{s, a, b, r} : S.Same}, nz: {U32.is_zero(s) == False{} : Bool}, A: Bk.Term, B: Bk.Term,
    pa: Mg.Is<N, w, a, A>, pb: Mg.Is<N, w, b, B>, q: TD.ConvD<Se.Sealed(ds), A, B>, q2: TD.ConvD<ds, A, B>,
    nn: {Mg.Ref.is_new(U32.or(a, b)) == False{} : Bool}}
  FactS.lost{
    s: U32, a: U32, b: U32, r: U32, e: {x == S.Same{s, a, b, r} : S.Same}, nz: {U32.is_zero(s) == False{} : Bool}, u: Mg.Unmeant<N, w, a>,
    nn: {Mg.Ref.is_new(U32.or(a, b)) == False{} : Bool}}
  FactS.lost_b{
    s: U32, a: U32, b: U32, r: U32, e: {x == S.Same{s, a, b, r} : S.Same}, nz: {U32.is_zero(s) == False{} : Bool}, u: Mg.Unmeant<N, w, b>,
    nn: {Mg.Ref.is_new(U32.or(a, b)) == False{} : Bool}}

# a check that keeps facts is one in the book with heads
type Facts<-ds: List<&2, Bk.Def>, -x: World> is Data:
  Facts.off{e: {Bool.or(World.open(x), U32.is_zero(World.era(x))) == True{} : Bool}}
  Facts.on{e: {Se.Sealed(ds) == ds : List<&2, Bk.Def>}}

# the table of weak heads: 2^20 of this check, then 2^20 facts
type Weaks<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: M, -a: Lf.Leaf<S.Weak>> is Data:
  Weaks{
    xs: Lf.Leaf<S.Weak>, ys: Lf.Leaf<S.Weak>, e: {a == Lf.Leaf.two{xs, ys} : Lf.Leaf<S.Weak>}, sx: {P.Size(S.Weak, xs) == 1048576 : U32}, sy: {P.Size(S.Weak, ys) == 1048576 : U32},
    near: Ar.All<S.Weak, h => WeakOk<N, ds, w, g, m, h>, xs>, far: Ar.All<S.Weak, h => FactW<N, ds, w, h>, ys>}

# the table of comparisons: 2^19 of this check, then 2^19 facts; and which checks keep facts
type Sames<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: M, -x: World> is Data:
  Sames{
    xs: Lf.Leaf<S.Same>, ys: Lf.Leaf<S.Same>, e: {World.same(x) == Lf.Leaf.two{xs, ys} : Lf.Leaf<S.Same>}, sx: {P.Size(S.Same, xs) == 524288 : U32}, sy: {P.Size(S.Same, ys) == 524288 : U32},
    near: Ar.All<S.Same, h => SameOk<N, ds, w, g, m, h>, xs>, far: Ar.All<S.Same, h => FactS<N, ds, w, h>, ys>, fo: Facts<ds, x>}

# The defs
# --------

# The number 0 is the number of no name, so a cut there says something else: that no check opens the body of an
# opaque def. A proof with that mark (seal_run.bend) says nothing of such a body
def Shut(N: Mg.Names) -> Bool:
  Mg.Cut.at(Mg.Names.go(N, 0n), 0n)

# the def k that a rule rests on has the body v, or nothing is said of its body
type Dep<-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, -v: Bk.Term> is Data:
  Dep.is{n: Mg.Name, T: Bk.Term, o: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}}
  Dep.shut{sh: {Shut(N) == True{} : Bool}, n: Mg.Name, T: Bk.Term, u: Bk.Term, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, True{}}} : Maybe<Bk.Def>}}

# the body v of the def k has the fast rule of the number f; 0 is no rule
type RuleOk<-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, -v: Bk.Term, -f: U32> is Data:
  RuleOk.none{ef: {f == 0 : U32}}
  RuleOk.add{ef: {f == 1 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 6n) : Mg.Name}, ev: {v == K.Kt.add() : Bk.Term}}
  RuleOk.double{ef: {f == 2 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 7n) : Mg.Name}, ev: {v == K.Kt.double() : Bk.Term}}
  RuleOk.cmp{ef: {f == 3 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 8n) : Mg.Name}, ev: {v == K.Kt.cmp() : Bk.Term}}
  RuleOk.sub{ef: {f == 4 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 9n) : Mg.Name}, ev: {v == K.Kt.sub() : Bk.Term}}
  # a product is a sum of sums: Nat.add has its body too, and is not opaque
  RuleOk.mul{
    ef: {f == 5 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 10n) : Mg.Name}, ev: {v == K.Kt.mul() : Bk.Term},
    n: Mg.Name, T: Bk.Term,
    ea: {Ev.Book.get(ds, Mg.Names.go(K.Kt.names(), 6n)) == Some{Bk.Def{n, T, K.Kt.add(), False{}}} : Maybe<Bk.Def>}}
  # U32.from_nat calls U32.inc and has the literal 0, and U32.inc calls Word.inc
  RuleOk.nat{
    ef: {f == 6 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 11n) : Mg.Name}, ev: {v == K.Kt.nat() : Bk.Term},
    e1: Dep<N, ds, Mg.Names.go(K.Kt.names(), 12n), K.Kt.inc()>, e2: Dep<N, ds, Mg.Names.go(K.Kt.names(), 13n), K.Kt.step()>,
    e3: Dep<N, ds, Mg.Names.go(K.Kt.names(), 14n), K.Kt.u32(0n)>}
  # Word.from_nat of Shared calls Word.zero and Word.inc
  RuleOk.wnat{
    ef: {f == 7 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 21n) : Mg.Name}, ev: {v == K.Kt.wnat() : Bk.Term},
    e1: Dep<N, ds, Mg.Names.go(K.Kt.names(), 13n), K.Kt.step()>, e2: Dep<N, ds, Mg.Names.go(K.Kt.names(), 20n), K.Kt.wzero()>}
  # Nat.divmod calls Nat.divmod.go
  RuleOk.divmod{
    ef: {f == 8 : U32}, ek: {k == Mg.Names.go(K.Kt.names(), 24n) : Mg.Name}, ev: {v == K.Kt.divmod() : Bk.Term},
    e1: Dep<N, ds, Mg.Names.go(K.Kt.names(), 23n), K.Kt.divgo()>}

# a term that a def may have: no index and no free variable
def Closed(+T: Bk.Term) -> Bool:
  Bool.and(Nat.is_eq(Mg.Term.loose(T), 0n), Mg.Term.below(T, 0n))

# x, for all j. A check does not count to it while j is not known
def Whole(x: U32, j: Nat) -> Nat:
  match j:
    case 0n:
      U32.to_nat(x)
    case 1n+p:
      Whole(x, p)

def whole_is(-x: U32, j: Nat) -> {Whole(x, j) == U32.to_nat(x) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      whole_is(x, p)

# the place i of the def at the index j: the last def of ds has the place 2^24 - 1, and those before it lower ones
def Placed(ds: List<&2, Bk.Def>, i: U32, +j: Nat) -> Data:
  {Nat.add(U32.to_nat(i), List.length(&2, Bk.Def, ds)) == Nat.add(j, Whole(16777216, j)) : Nat}

# x is what the table has under the name k
type DefOk<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: U32, -x: S.Def> is Data:
  DefOk.none{e: {x == S.Def{0, 0, 0, 0} : S.Def}}
  # no term has a Ref of a cut name, and the book has no such def, so nothing is said of it
  DefOk.out{kc: {Mg.Names.cut(N, k) == True{} : Bool}, hk: {Mg.Names.has(N, k) == True{} : Bool}, no: {Ev.Book.get(ds, Mg.Names.get(N, k)) == None{} : Maybe<Bk.Def>}}
  # an opaque def whose body no check opens: nothing is said of the body in the table
  DefOk.shut{
    sh: {Shut(N) == True{} : Bool}, i: U32, t: U32, b: U32, f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, j: Nat, T: Bk.Term, v: Bk.Term,
    hk: {Mg.Names.has(N, k) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, pl: Placed(ds, i, j),
    gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, True{}}} : Maybe<&2, Bk.Def>},
    gb: {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, v, True{}}} : Maybe<Bk.Def>},
    gj: {Lv.Book.index(ds, Mg.Names.get(N, k)) == Some{j} : Maybe<&2, Nat>},
    pt: Mg.Is<N, w, t, T>, ct: {Closed(T) == True{} : Bool}, nt: {Mg.Ref.is_new(t) == False{} : Bool}, op: {U32.is_eq(U32.and(f, 1), 1) == True{} : Bool}}
  DefOk.some{
    i: U32, t: U32, b: U32, f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, j: Nat, T: Bk.Term, v: Bk.Term, o: Bool,
    hk: {Mg.Names.has(N, k) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, pl: Placed(ds, i, j),
    gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>},
    gb: {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<Bk.Def>},
    gj: {Lv.Book.index(ds, Mg.Names.get(N, k)) == Some{j} : Maybe<&2, Nat>},
    pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>,
    ct: {Closed(T) == True{} : Bool}, cv: {Closed(v) == True{} : Bool},
    nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool},
    op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, ru: RuleOk<N, ds, Mg.Names.get(N, k), v, U32.shr(f)>}

# the first n names
def DefsOk(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Lf.Leaf<S.Def>, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Ar.Both<DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>, DefsOk(N, ds, w, defs, p)>

# Names
# -----

# the names differ
def Names.Differ(N: Mg.Names) -> Data:
  match N:
    case Nil{}:
      Unit
    case Con{+k, +rest}:
      Ar.Both<{Th.Names.has(rest, k) == False{} : Bool}, Names.Differ(rest)>

# none is the name of a free variable
def Names.solid(N: Mg.Names) -> Bool:
  match N:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Mg.Name.below(k, 0n), Names.solid(rest))

# no name is cut
def Uncut(N: Mg.Names) -> Data:
  {Mg.Names.go(N, 0n) == Nil{} : Mg.Name}

def cut_nil(i: Nat) -> {Mg.Cut.at(Nil{}, i) == False{} : Bool}:
  {==}

# a name that is cut is not open
def cut_open(-P: Data, -b: Bool, h: {b == True{} : Bool}, g: {b == False{} : Bool}) -> P:
  Ar.no(P, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, g), h))

def uncut_shut(-N: Mg.Names, u: Uncut(N)) -> {Shut(N) == False{} : Bool}:
  %Equal.sym(Mg.Name, Mg.Names.go(N, 0n), Nil{}, u) : {Mg.Cut.at(_, 0n) == False{} : Bool}
  {==}

# without the mark each world is good, open or not
def shut_no(-N: Mg.Names, -b: Bool, h: {Shut(N) == False{} : Bool}) -> {Bool.and(Shut(N), b) == False{} : Bool}:
  %Equal.sym(Bool, Shut(N), False{}, h) : {Bool.and(_, b) == False{} : Bool}
  {==}

def uncut_open(-N: Mg.Names, +x: U32, u: Uncut(N)) -> {Mg.Names.cut(N, x) == False{} : Bool}:
  %Equal.sym(Mg.Name, Mg.Names.go(N, 0n), Nil{}, u) : {Mg.Cut.at(_, U32.to_nat(x)) == False{} : Bool}
  cut_nil(U32.to_nat(x))

# 0 is the number of no name, and those from 1 on are Kt.names and then others
type NamesOk<-N: Mg.Names> is Data:
  NamesOk{
    k0: Mg.Name, more: Mg.Names, eq: {N == Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)} : Mg.Names},
    df: Names.Differ(List.append(&2, Mg.Name, K.Kt.names(), more)),
    so: {Names.solid(List.append(&2, Mg.Name, K.Kt.names(), more)) == True{} : Bool}}

# A good state
# ------------

# what the check of the next def finds again: the rows w0 of the book with chains in them, and its finder and
# defs, which speak of those rows alone. No term of a check takes a place of them: they end before mark
type Based<-c: Ctx, -w: Mg.Rows, -m: M> is Data:
  # no table has an entry, so that ds may get more defs
  Based.read{
    e: {Ctx.checks(c) == False{} : Bool}, fr: P.Full(S.Row, Ctx.d(c), M.rows(m)), eg: {M.g(m) == 1 : U32},
    zw: Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, M.weak(m)>,
    zs: Ar.All<S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, World.same(M.w(m))>,
    zb: Ar.All<S.Head, h => {h == S.Head{0, 0} : S.Head}, World.book(M.w(m))>,
    uc: Uncut(Ctx.N(c)),
    # no row of a check, and none comes before them
    mz: {Mark(m) == 0n : Nat}, nc: {Nc(w) == 0n : Nat}, ze: {World.era(M.w(m)) == 0 : U32}}
  Based.check{
    e: {Ctx.checks(c) == True{} : Bool}, fr: P.Full(S.Row, Ctx.d(c), M.rows(m)),
    # the next row of the arena, before the first one of a check; the book has no row of a check
    et: {World.top(M.w(m)) == U.U(1n+Nb(w)) : U32}, tm: {Nat.is_le(1n+Nb(w), Mark(m)) == True{} : Bool}, b0: {Base(Ctx.w0(c)) == Ctx.w0(c) : Mg.Rows},
    ob: Ar.All<S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, World.book(M.w(m))>,
    dn: Nat, fd: P.Full(S.Def, dn, World.defs(M.w(m))), fn: {Nat.is_le(dn, 24n) == True{} : Bool},
    ln: {Nat.is_le(List.length(&2, Mg.Name, Ctx.N(c)), P.Pow(dn)) == True{} : Bool},
    de: DefsOk(Ctx.N(c), Ctx.ds(c), Ctx.w0(c), World.defs(M.w(m)), P.Pow(dn))}

type WorldOk<-k: Bool, -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: M, -x: World> is Data:
  WorldOk{
    hb: Ar.All<S.Head, h => HeadOk<k, w, 1, h>, World.book(x)>,
    dn: Nat, fd: P.Full(S.Def, dn, World.defs(x)), fn: {Nat.is_le(dn, 24n) == True{} : Bool},
    ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool},
    de: DefsOk(N, ds, w, World.defs(x), P.Pow(dn)),
    sa: Sames<N, ds, w, M.g(m), m, x>,
    so: {Bool.and(Shut(N), World.open(x)) == False{} : Bool}}

# the store has 2^d rows
type Room<-c: Ctx, -d: Nat> is Data:
  Room{le: {Nat.is_le(d, 24n) == True{} : Bool}, e: {d == Ctx.d(c) : Nat}}

type Ok<-c: Ctx, -w: Mg.Rows, -m: M> is Data:
  Ok{
    no: NamesOk<Ctx.N(c)>, x0: Mg.Ext<Ctx.w0(c), w>,
    # the rows
    d: Nat, hd: Room<c, d>, fr: P.Full(S.Row, d, M.rows(m)),
    rk: Rows.Held<Ctx.checks(c), Mark(m), w, M.rows(m)>,
    en: {M.n(m) == U.U(Next(Ctx.checks(c), Mark(m), w)) : U32},
    # a new row for each step that is left
    ro: {Nat.is_le(Nat.add(Next(Ctx.checks(c), Mark(m), w), U32.to_nat(M.left(m))), P.Pow(d)) == True{} : Bool},
    hs: Ar.All<S.Head, h => HeadOk<Ctx.checks(c), w, M.g(m), h>, M.heads(m)>,
    ws: Weaks<Ctx.N(c), Ctx.ds(c), w, M.g(m), m, M.weak(m)>,
    # bit 31, or nothing while the book is read
    nw: {M.new(m) == Bool.pick(U32, Ctx.checks(c), 2147483648, 0) : U32},
    # only a check has the small finder, whose stamp has one after it
    gb: {Bool.or(Bool.not(U32.is_eq(M.mask(m), S.Mask.small())), Lt(M.g(m), 4294967290)) == True{} : Bool},
    mk: {Bool.or(Bool.not(U32.is_eq(M.mask(m), S.Mask.small())), Ctx.checks(c)) == True{} : Bool},
    ml: Based<c, w, m>,
    wk: WorldOk<Ctx.checks(c), Ctx.N(c), Ctx.ds(c), w, m, M.w(m)>}

# Steps
# -----

# a: no step is left. When a holds, so does b, which comes after it
type Kept<-a: Bool, -b: Bool> is Data:
  Kept.same{e: {b == a : Bool}}
  Kept.none{e: {b == True{} : Bool}}

def kept(a: Bool, b: Bool, h: {Bool.or(Bool.not(a), b) == True{} : Bool}) -> Kept<a, b>:
  match a b:
    case False{} False{}:
      Kept.same{{==}}
    case _ True{}:
      Kept.none{{==}}
    case True{} False{}:
      Kept.none{h}

# m2 comes after m: more rows, no step comes back, and it is the check of the same def
type Later<-w: Mg.Rows, -m: M, -w2: Mg.Rows, -m2: M> is Data:
  Later{
    x: Mg.Ext<w, w2>,
    dd: Kept<U32.is_zero(M.left(m)), U32.is_zero(M.left(m2))>,
    em: {World.mark(M.w(m2)) == World.mark(M.w(m)) : U32},
    eo: {World.open(M.w(m2)) == World.open(M.w(m)) : Bool},
    ed: {World.defs(M.w(m2)) == World.defs(M.w(m)) : Lf.Leaf<S.Def>}}

# a function gives the state and the number r: from the state m, the number stands for a term T of which P holds,
# and Q too while there are steps
type Ran<-c: Ctx, -w: Mg.Rows, -m: M, -r: S.St & U32, -P: Bk.Term -> Data, -Q: Bk.Term -> Data> is Data:
  Ran{
    -w2: Mg.Rows, m2: M, t: U32, T: Bk.Term, e: {r == (st(m2), t) : S.St & U32}, ok: Ok<c, w2, m2>, la: Later<w, m, w2, m2>,
    pt: Is(c, w2, t, T), ol: Older(c, t), p: P(T), q: May<m2, Q(T)>}

type If<-b: Bool, -Q: Data> is Data:
  If.no{e: {b == False{} : Bool}}
  If.yes{q: Q}

# the same for an answer: when it is True, Q holds, while there are steps
type Said<-c: Ctx, -w: Mg.Rows, -m: M, -r: S.St & Bool, -Q: Data> is Data:
  Said{
    -w2: Mg.Rows, m2: M, b: Bool, e: {r == (st(m2), b) : S.St & Bool}, ok: Ok<c, w2, m2>, la: Later<w, m, w2, m2>, q: If<b, May<m2, Q>>}

# Reading a row
# -------------

def view_go(+m: M, +t: U32) -> {S.Row.view(st(m), t) == S.View.of((Ar.arr(S.Row, M.rows(m)), P.At(S.Row, M.rows(m), S.Ref.at(t))), M.left(m), S.Stay{Ar.arr(S.Head, M.heads(m)), M.mask(m), Ar.arr(S.Weak, M.weak(m)), M.n(m), M.g(m), M.new(m), wo(M.w(m))}) : S.View}:
  match m:
    case M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +w}:
      %Equal.sym(Array<S.Row> & S.Row, Array.get(S.Row, Ar.arr(S.Row, rows), S.Ref.at(t)), (Ar.arr(S.Row, rows), P.At(S.Row, rows, S.Ref.at(t))), P.get_is(S.Row, rows, S.Ref.at(t))) : {S.View.of(_, left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, wo(w)}) == S.View.of((Ar.arr(S.Row, rows), P.At(S.Row, rows, S.Ref.at(t))), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, wo(w)}) : S.View}
      {==}

# the row of an entry: its parts are in the store
type Held<-rows: Lf.Leaf<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Held{next: U32, e: {P.At(S.Row, rows, i) == S.Row{m, a, b, c, next} : S.Row}}

def ent_i(e: Mg.Ent) -> U32:
  match e:
    case Mg.Ent{i, _, _, _, _}:
      i

def ent_row(e: Mg.Ent, next: U32) -> S.Row:
  match e:
    case Mg.Ent{_, m, a, b, c}:
      S.Row{m, a, b, c, next}

def row_here(-k: Bool, -M: Nat, -t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, ok: Rows.Ok(k, M, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows)) -> Held<rows, S.Ref.at(i), m, a, b, c>:
  match ok:
    case Row.Ok{+i2, m2, a2, b2, c2, +next, +ee, ei, +ea, nz, at, op, bo, nx, r}:
      Held{next,
        (%Equal.sym(U32, i, i2, Equal.cong(Mg.Ent, U32, ent_i, Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, S.Ref.at(_)) == S.Row{m, a, b, c, next} : S.Row};
         %Equal.sym(S.Row, S.Row{m, a, b, c, next}, S.Row{m2, a2, b2, c2, next}, Equal.cong(Mg.Ent, S.Row, h => ent_row(h, next), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, S.Ref.at(i2)) == _ : S.Row};
         %Equal.sym(U32, S.Ref.at(i2), U.U(PlaceN(M, Mg.Ref.is_new(i2), t)), ea) : {P.At(S.Row, rows, _) == S.Row{m2, a2, b2, c2, next} : S.Row};
         at)}

def row_rest(-k: Bool, -M: Nat, -h: Mg.Ent, -t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, ok: Rows.Ok(k, M, Con{h, t}, all, rows)) -> Rows.Ok(k, M, t, all, rows):
  match ok:
    case Row.Ok{i, m, a, b, c, next, ee, ei, ea, nz, at, op, bo, nx, r}:
      r

def row_held(-k: Bool, -M: Nat, -w: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, in: Mg.In<w, Mg.Ent{i, m, a, b, c}>, ok: Rows.Ok(k, M, w, all, rows)) -> Held<rows, S.Ref.at(i), m, a, b, c>:
  match in:
    case Mg.In.here{t, eq}:
      row_here(k, M, t, all, rows, i, m, a, b, c, (%eq : Rows.Ok(k, M, _, all, rows); ok))
    case Mg.In.there{h, t, p, eq}:
      row_held(k, M, t, all, rows, i, m, a, b, c, p, row_rest(k, M, h, t, all, rows, (%eq : Rows.Ok(k, M, _, all, rows); ok)))

def view_st(m: M, -mm: U32, -a: U32, -b: U32, -c: U32) -> {S.View{S.St{Ar.arr(S.Row, M.rows(m)), M.left(m), S.Stay{Ar.arr(S.Head, M.heads(m)), M.mask(m), Ar.arr(S.Weak, M.weak(m)), M.n(m), M.g(m), M.new(m), wo(M.w(m))}}, mm, a, b, c} == S.View{st(m), mm, a, b, c} : S.View}:
  match m:
    case M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

# the parts of a row that an entry has
def row_view(+m: M, +t: U32, -mm: U32, -a: U32, -b: U32, -c: U32, h: Held<M.rows(m), S.Ref.at(t), mm, a, b, c>) -> {S.Row.view(st(m), t) == S.View{st(m), mm, a, b, c} : S.View}:
  match h:
    case Held{next, e}:
      %Equal.sym(S.View, S.Row.view(st(m), t), S.View.of((Ar.arr(S.Row, M.rows(m)), P.At(S.Row, M.rows(m), S.Ref.at(t))), M.left(m), S.Stay{Ar.arr(S.Head, M.heads(m)), M.mask(m), Ar.arr(S.Weak, M.weak(m)), M.n(m), M.g(m), M.new(m), wo(M.w(m))}), view_go(m, t)) : {_ == S.View{st(m), mm, a, b, c} : S.View}
      %Equal.sym(S.Row, P.At(S.Row, M.rows(m), S.Ref.at(t)), S.Row{mm, a, b, c, next}, e) : {S.View.of((Ar.arr(S.Row, M.rows(m)), _), M.left(m), S.Stay{Ar.arr(S.Head, M.heads(m)), M.mask(m), Ar.arr(S.Weak, M.weak(m)), M.n(m), M.g(m), M.new(m), wo(M.w(m))}) == S.View{st(m), mm, a, b, c} : S.View}
      view_st(m, mm, a, b, c)

def rows_ok(-k: Bool, -M: Nat, -w: Mg.Rows, -rows: Lf.Leaf<S.Row>, h: Rows.Held<k, M, w, rows>) -> Rows.Ok(k, M, w, w, rows):
  match h:
    case Rows.Held{v, e, ok}:
      %e : Rows.Ok(k, M, _, _, rows)
      ok

def ok_rows(-c: Ctx, -w: Mg.Rows, -m: M, ok: Ok<c, w, m>) -> Rows.Ok(Ctx.checks(c), Mark(m), w, w, M.rows(m)):
  match ok:
    case Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      rows_ok(Ctx.checks(c), Mark(m), w, M.rows(m), rk)

# the row of a term, in a good state
def view_is(-x: Ctx, -w: Mg.Rows, +m: M, ok: Ok<x, w, m>, +t: U32, -mm: U32, -a: U32, -b: U32, -c: U32, -T: Bk.Term, r: Mg.Rowed<w, t, mm, a, b, c, T>) -> {S.Row.view(st(m), t) == S.View{st(m), mm, a, b, c} : S.View}:
  match r:
    case Mg.Rowed{in, km, lm, cl, nf}:
      row_view(m, t, mm, a, b, c, (%Mg.at_idx(t) : Held<M.rows(m), _, mm, a, b, c>; row_held(Ctx.checks(x), Mark(m), w, w, M.rows(m), Mg.Idx(t), mm, a, b, c, in, ok_rows(x, w, m, ok))))

# while the book is read, no name is cut
def read_uncut(-c: Ctx, -w: Mg.Rows, -m: M, ok: Ok<c, w, m>, hc: {Ctx.checks(c) == False{} : Bool}) -> Uncut(Ctx.N(c)):
  match ok:
    case Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, Based.check{e, _, _, _, _, _, _, _, _, _, _}, _}:
      cut_open(Uncut(Ctx.N(c)), Ctx.checks(c), e, hc)
    case Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, Based.read{_, _, _, _, _, _, uc, _, _, _}, _}:
      uc

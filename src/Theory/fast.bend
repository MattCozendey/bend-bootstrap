import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ../Solver/spec.bend as Sv
import ./impl.bend as Th
import ./claims.bend as Cl
import ./ends.bend as En
import ./live.bend as Lv
import ./rewrites.bend as Rw
import ./proofs/typed_data.bend as TD

# Fast defs
# =========
#
# A law  ∀ x1..xn. {slow(x1, .., xn) == fast(x1, .., xn) : A}  lets the compiler run fast where
# the program calls slow: it compiles the book in which the body of slow is  λx1..xn. fast(x1, .., xn)
# (Book.swap), when that book is live and short (Swap.fits). A is a plain type: its closed values
# are plain terms, which Claim.one_result needs.
#
#   Claim.plain    a closed typed value at a plain type is plain
#   Claim.swap     a run of a closed typed term to a plain value in the book is one in the book
#                  swapped by rules of its laws, and the other way round

# Rules
# -----

# the law k says that slow and fast give one result. qs: the quantities at which the law's side
# slow(x1, .., xn) applies slow, which are those of the lambdas of slow's body; ps: those at which
# the side fast(x1, .., xn) applies fast
type Rule is Data:
  Rule{k: List<&2, Word(8n)>, slow: List<&2, Word(8n)>, fast: List<&2, Word(8n)>, qs: List<&2, Bk.Quan>, ps: List<&2, Bk.Quan>}

def Rule.law(r: Rule) -> List<&2, Word(8n)>:
  match r:
    case Rule{k, _, _, _, _}:
      k

def Rule.slow(r: Rule) -> List<&2, Word(8n)>:
  match r:
    case Rule{_, s, _, _, _}:
      s

def Rule.fast(r: Rule) -> List<&2, Word(8n)>:
  match r:
    case Rule{_, _, f, _, _}:
      f

def Rule.qs(r: Rule) -> List<&2, Bk.Quan>:
  match r:
    case Rule{_, _, _, qs, _}:
      qs

def Rule.ps(r: Rule) -> List<&2, Bk.Quan>:
  match r:
    case Rule{_, _, _, _, ps}:
      ps

def Quan.is_eq(p: Bk.Quan, q: Bk.Quan) -> Bool:
  Th.Quan.is_eq(p, q)

# the binders that a type starts with, in their order, and the type after them
type Prefix is Data:
  Prefix{qs: List<&2, Bk.Quan>, B: Bk.Term}

def Prefix.con(q: Bk.Quan, p: Prefix) -> Prefix:
  match p:
    case Prefix{qs, C}:
      Prefix{Con{q, qs}, C}

def Prefix.of(T: Bk.Term) -> Prefix:
  match T:
    case Bk.Term.All{q, _, B}:
      Prefix.con(q, Prefix.of(B))
    case u:
      Prefix{Nil{}, u}

def Spine.is.rev(t: Bk.Term, +f: List<&2, Word(8n)>, rs: List<&2, Bk.Quan>, +i: Nat) -> Bool:
  match t rs:
    case Bk.Term.Ref{k} Nil{}:
      Sd.Name.is_eq(k, f)
    case Bk.Term.App{q, g, Bk.Term.Var{j}} Con{r, rest}:
      Nat.is_eq(j, i) && Spine.is.rev(g, f, rest, 1n+i)
    case _ _:
      False{}

def Spine.is(t: Bk.Term, +f: List<&2, Word(8n)>, qs: List<&2, Bk.Quan>, +i: Nat) -> Bool:
  Spine.is.rev(t, f, List.reverse(&2, Bk.Quan, qs), i)

# the quantities of the applications of a spine, the first argument's first; rs: those after
def Spine.quans(t: Bk.Term, rs: List<&2, Bk.Quan>) -> List<&2, Bk.Quan>:
  match t:
    case Bk.Term.App{q, g, _}:
      Spine.quans(g, Con{q, rs})
    case _:
      rs

# the body v starts with the lambdas of the quantities qs
def Lams.are(v: Bk.Term, qs: List<&2, Bk.Quan>) -> Bool:
  match v qs:
    case _ Nil{}:
      True{}
    case Bk.Term.Lam{p, f} Con{q, rest}:
      Quan.is_eq(p, q) && Lams.are(f, rest)
    case _ _:
      False{}

# Plain types
# -----------
#
# A type whose closed values are plain: labels, {==}, and pairs of live quantities of such. A
# set S of types is plain when each of them runs (Eval) to such a head, and the parts of its
# pairs are again in S: the type of the first part, and that of the second part at each label of
# the first (or for any first part, when the second part does not use it). Plain.collect finds a
# candidate S; only the check of S counts.

def Names.is_eq(ks: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks js:
    case Nil{} Nil{}:
      True{}
    case Con{k, kr} Con{j, jr}:
      Sd.Name.is_eq(k, j) && Names.is_eq(kr, jr)
    case _ _:
      False{}

def Term.is_eq(t: Bk.Term, u: Bk.Term) -> Bool:
  match t u:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Ann{x, T} Bk.Term.Ann{y, U}:
      Term.is_eq(x, y) && Term.is_eq(T, U)
    case Bk.Term.Let{q, v, f} Bk.Term.Let{r, w, g}:
      Th.Quan.is_eq(q, r) && Term.is_eq(v, w) && Term.is_eq(f, g)
    case Bk.Term.Typ{q} Bk.Term.Typ{r}:
      Term.is_eq(q, r)
    case Bk.Term.Min{a, b} Bk.Term.Min{c, d}:
      Term.is_eq(a, c) && Term.is_eq(b, d)
    case Bk.Term.All{q, A, B} Bk.Term.All{r, C, D}:
      Th.Quan.is_eq(q, r) && Term.is_eq(A, C) && Term.is_eq(B, D)
    case Bk.Term.Lam{q, f} Bk.Term.Lam{r, g}:
      Th.Quan.is_eq(q, r) && Term.is_eq(f, g)
    case Bk.Term.App{q, f, x} Bk.Term.App{r, g, y}:
      Th.Quan.is_eq(q, r) && Term.is_eq(f, g) && Term.is_eq(x, y)
    case Bk.Term.Sig{q, A, B} Bk.Term.Sig{r, C, D}:
      Th.Quan.is_eq(q, r) && Term.is_eq(A, C) && Term.is_eq(B, D)
    case Bk.Term.Tup{q, a, b} Bk.Term.Tup{r, c, d}:
      Th.Quan.is_eq(q, r) && Term.is_eq(a, c) && Term.is_eq(b, d)
    case Bk.Term.Prj{h} Bk.Term.Prj{g}:
      Term.is_eq(h, g)
    case Bk.Term.Enu{ks} Bk.Term.Enu{js}:
      Names.is_eq(ks, js)
    case Bk.Term.Lab{k} Bk.Term.Lab{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{j, g, l}:
      Sd.Name.is_eq(k, j) && Term.is_eq(h, g) && Term.is_eq(m, l)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, T} Bk.Term.Eql{c, d, U}:
      Term.is_eq(a, c) && Term.is_eq(b, d) && Term.is_eq(T, U)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, P, f} Bk.Term.Rwt{g, Q, h}:
      Term.is_eq(e, g) && Term.is_eq(P, Q) && Term.is_eq(f, h)
    case _ _:
      False{}

def Terms.has(ts: List<&2, Bk.Term>, +t: Bk.Term) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{u, rest}:
      Term.is_eq(u, t) || Terms.has(rest, t)

# the head of the type A: A after steps of Eval, at most n of them; and the steps left
type Head is Data:
  Head{n: Nat, A: Bk.Term}

def Head.step(n: Nat, +ds: List<&2, Bk.Def>, A: Bk.Term, s: Maybe<Bk.Term>) -> Head:
  match n s:
    case 1n+m Some{+B}:
      Head.step(m, ds, B, Ev.Eval.step(ds, B))
    case _ _:
      Head{n, A}

def Head.of(n: Nat, +ds: List<&2, Bk.Def>, +A: Bk.Term) -> Head:
  Head.step(n, ds, A, Ev.Eval.step(ds, A))

def Labs.items(+C: Bk.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Term>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Ev.Term.inst(C, Bk.Term.Lab{k}), Labs.items(C, rest)}

# a term that is no type, so not plain
def Rest.closed(ok: Bool, C: Bk.Term) -> List<&2, Bk.Term>:
  match ok:
    case True{}:
      [Ev.Term.inst(C, Bk.Term.Efq{})]
    case False{}:
      [Bk.Term.Var{0n}]

# the second parts of a pair whose first part has the type of head h: C at each label, or C
# itself when it does not use the first part
def Rest.items(+C: Bk.Term, h: Head) -> List<&2, Bk.Term>:
  match h:
    case Head{_, Bk.Term.Enu{ks}}:
      Labs.items(C, ks)
    case _:
      Rest.closed(Th.Term.is_closed(C, 0n), C)

# how many steps a type may take to its head
def Type.fuel() -> Nat:
  4096n

# the types that a pair of the type A asks of its parts, when its head is that of a pair
def Next.of(+ds: List<&2, Bk.Def>, h: Head) -> List<&2, Bk.Term>:
  match h:
    case Head{_, Bk.Term.Sig{_, +B, C}}:
      Con{B, Rest.items(C, Head.of(Type.fuel(), ds, B))}
    case _:
      Nil{}

def Seen.add(has: Bool, +A: Bk.Term, seen: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match has:
    case True{}:
      seen
    case False{}:
      Con{A, seen}

def Todo.add(has: Bool, +ds: List<&2, Bk.Def>, +A: Bk.Term, rest: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match has:
    case True{}:
      rest
    case False{}:
      List.append(&2, Bk.Term, Next.of(ds, Head.of(Type.fuel(), ds, A)), rest)

# the types todo and those they ask, after seen, looking at n of them at most
def Plain.collect(+ds: List<&2, Bk.Def>, n: Nat, +seen: List<&2, Bk.Term>, todo: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match n todo:
    case 1n+m Con{+A, rest}:
      +has = Terms.has(seen, A)
      Plain.collect(ds, m, Seen.add(has, A, seen), Todo.add(has, ds, A, rest))
    case _ _:
      seen

def Terms.all_in(ts: List<&2, Bk.Term>, +S: List<&2, Bk.Term>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Terms.has(S, t) && Terms.all_in(rest, S)

# the head h of a type of S is plain, and the types that its pairs ask are in S
def Plain.head.fits(+ds: List<&2, Bk.Def>, +S: List<&2, Bk.Term>, h: Head) -> Bool:
  match h:
    case Head{1n+_, Bk.Term.Enu{_}}:
      True{}
    case Head{1n+_, Bk.Term.Eql{_, _, _}}:
      True{}
    case Head{1n+_, Bk.Term.Efq{}}:
      True{}
    case Head{1n+_, Bk.Term.Sig{q, +B, C}}:
      Ev.Quan.live(q) && Terms.all_in(Con{B, Rest.items(C, Head.of(Type.fuel(), ds, B))}, S)
    case _:
      False{}

# each type of ts fits in S
def Plain.fits(+ds: List<&2, Bk.Def>, ts: List<&2, Bk.Term>, +S: List<&2, Bk.Term>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+A, rest}:
      Plain.head.fits(ds, S, Head.of(Type.fuel(), ds, A)) && Plain.fits(ds, rest, S)

# how many types a check may look at
def Plain.fuel() -> Nat:
  1024n

def Plain.of(+ds: List<&2, Bk.Def>, +A: Bk.Term, +S: List<&2, Bk.Term>) -> Bool:
  Terms.has(S, A) && Plain.fits(ds, S, S)

def Type.is_plain.of(+ds: List<&2, Bk.Def>, +A: Bk.Term) -> Bool:
  Th.Term.is_closed(A, 0n) && Plain.of(ds, A, Plain.collect(ds, Plain.fuel(), Nil{}, [A]))

def Claim.plain() -> Type:
  @+ds: List<&2, Bk.Def> -> @+book: Cl.Defs.Typed(ds, ds) -> @+live: {Cl.Book.is_live(ds) == True{} : Bool} ->
  @+t: Bk.Term -> @+A: Bk.Term -> @typed: TD.TypedD<ds, Nil{}, t, A> -> @value: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool} ->
  @plain: {Type.is_plain.of(ds, A) == True{} : Bool} ->
  {Sv.Term.is_plain(t) == True{} : Bool}

# The rule of a law
# -----------------

def Rule.if(ok: Bool, r: Rule) -> Maybe<&2, Rule>:
  match ok:
    case True{}:
      Some{r}
    case False{}:
      None{}

# the body of slow starts with the lambdas of the law's binders, so the swap keeps when a call
# takes its arguments
def Rule.slow.fits(qs: List<&2, Bk.Quan>, d: Maybe<Bk.Def>) -> Bool:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Lams.are(v, qs)
    case None{}:
      False{}

def Rule.of.sides(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +qs: List<&2, Bk.Quan>, hs: Bk.Term, hf: Bk.Term, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term) -> Maybe<&2, Rule>:
  match hs hf:
    case Bk.Term.Ref{+s} Bk.Term.Ref{+f}:
      +qa = Spine.quans(a, Nil{})
      Rule.if(Spine.is(a, s, qs, 0n) && Spine.is(b, f, qs, 0n) && Type.is_plain.of(ds, A) && Rule.slow.fits(qa, Ev.Book.get(ds, s))
        && Bool.not(Sd.Name.is_eq(s, f)) && Bool.not(Sd.Name.is_eq(s, k)), Rule{k, s, f, qa, Spine.quans(b, Nil{})})
    case _ _:
      None{}

def Rule.of.eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, qs: List<&2, Bk.Quan>, E: Bk.Term) -> Maybe<&2, Rule>:
  match E:
    case Bk.Term.Eql{Bk.Term.App{+p, +a, +x}, +b, A}:
      Rule.of.sides(ds, k, qs, Ev.Term.head(Bk.Term.App{p, a, x}), Ev.Term.head(b), Bk.Term.App{p, a, x}, b, A)
    case _:
      None{}

def Rule.of.prefix(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, p: Prefix) -> Maybe<&2, Rule>:
  match p:
    case Prefix{+qs, E}:
      Rule.of.eq(ds, k, qs, E)

def Rule.of.def(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, d: Maybe<Bk.Def>) -> Maybe<&2, Rule>:
  match d:
    case Some{Bk.Def{_, T, _, _}}:
      Rule.of.prefix(ds, k, Prefix.of(T))
    case None{}:
      None{}

# the rule of the law k of the book ds, if its type has the form of one
def Rule.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Rule>:
  Rule.of.def(ds, k, Ev.Book.get(ds, k))

# Swaps
# -----

# f(x1, .., xn) at the quantities rs, the last argument's first. i: the variable of xn
def Eta.body(+f: List<&2, Word(8n)>, rs: List<&2, Bk.Quan>, +i: Nat) -> Bk.Term:
  match rs:
    case Nil{}:
      Bk.Term.Ref{f}
    case Con{q, rest}:
      Bk.Term.App{q, Eta.body(f, rest, 1n+i), Bk.Term.Var{i}}

def Eta.lams(qs: List<&2, Bk.Quan>, b: Bk.Term) -> Bk.Term:
  match qs:
    case Nil{}:
      b
    case Con{q, rest}:
      Bk.Term.Lam{q, Eta.lams(rest, b)}

# λx1..xn. f(x1, .., xn): the lambdas at the quantities qs, the applications at ps
def Eta.of(+f: List<&2, Word(8n)>, qs: List<&2, Bk.Quan>, ps: List<&2, Bk.Quan>) -> Bk.Term:
  Eta.lams(qs, Eta.body(f, List.reverse(&2, Bk.Quan, ps), 0n))

def Body.swap.if(b: Bool, e: Bk.Term, v: Bk.Term) -> Bk.Term:
  match b:
    case True{}:
      e
    case False{}:
      v

# the body of the def of the name n: that of the first rule whose slow is n, or v
def Body.swap(rs: List<&2, Rule>, +n: List<&2, Word(8n)>, v: Bk.Term) -> Bk.Term:
  match rs:
    case Nil{}:
      v
    case Con{Rule{_, s, +f, qs, ps}, rest}:
      Body.swap.if(Sd.Name.is_eq(s, n), Eta.of(f, qs, ps), Body.swap(rest, n, v))

def Def.swap(+rs: List<&2, Rule>, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{+n, T, v, o}:
      Bk.Def{n, T, Body.swap(rs, n, v), o}

# the book ds in which the body of each rule's slow def calls its fast one
def Book.swap(ds: List<&2, Bk.Def>, +rs: List<&2, Rule>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Def.swap(rs, d), Book.swap(rest, rs)}

# what the compiler checks of a swap: the swapped book is live and short
def Swap.fits(+ds: List<&2, Bk.Def>, +rs: List<&2, Rule>) -> Bool:
  +es = Book.swap(ds, rs)
  Cl.Book.is_live(es) && En.Book.is_short(es)

# each rule of rs is that of its law in the book ds
def Rules.Hold(-ds: List<&2, Bk.Def>, rs: List<&2, Rule>) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{r, rest}:
      Sigma<&2, &2, {Rule.of(ds, Rule.law(r)) == Some{r} : Maybe<&2, Rule>}, _ => Rules.Hold(ds, rest)>

# t runs to u in the book ds, and so in es
def Moves(-ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term) -> Type:
  Rw.Runs(ds, t, u) -> Rw.Runs(es, t, u)

# the congruence: a closed live typed term runs to a plain value in the book when it does so in
# the swapped book. Not only calls of slow at the top: also calls under binders, in arguments,
# in closures that other defs take. Each law is proven in ds, which is typed; the swapped book
# needs no type
def Claim.swap() -> Type:
  @+ds: List<&2, Bk.Def> -> @+book: Cl.Defs.Typed(ds, ds) -> @+live: {Cl.Book.is_live(ds) == True{} : Bool} -> @+short: {En.Book.is_short(ds) == True{} : Bool} ->
  @+rs: List<&2, Rule> -> @+rules: Rules.Hold(ds, rs) -> @+fits: {Swap.fits(ds, rs) == True{} : Bool} ->
  @+t: Bk.Term -> @+B: Bk.Term -> @+typed: TD.TypedD<ds, Nil{}, t, B> -> @+lt: {Cl.Term.is_live(ds, t) == True{} : Bool} ->
  @+u: Bk.Term -> @+plain: {Sv.Term.is_plain(u) == True{} : Bool} ->
  Sigma<Moves(ds, Book.swap(ds, rs), t, u), _ => Moves(Book.swap(ds, rs), ds, t, u)>

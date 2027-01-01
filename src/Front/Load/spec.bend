import Base
import ../Text/impl.bend as X
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Parse/state.bend as Ps
import ./impl.bend as L
import ./reach.bend as R
import ../../Shared/tree.bend as Tr

# What a session keeps: its law
# =============================
#
# A state is good when the steps that it keeps, if any, are the ones that the walk of the index gives for its files, and
# what it keeps of the reach is what the reach finds for them. A first state keeps none.

# a kept edge list is the one that a walk finds
def Edge.Good(m: Maybe<&2, List<&2, U32>>, es: List<&2, U32>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{e}:
      {e == es : List<&2, U32>}

# a kept memo of the reach is the one of the steps ss, but for the edges that it has met, and each of these is the one
# that a walk finds
def Memo.Good(me: Maybe<&2, R.Memo>, ss: List<&2, L.Step>, texts: Nm.Trie<X.Pack>) -> Type:
  match me:
    case None{}:
      Unit
    case Some{R.Memo{b, files, fs, edges}}:
      {R.Memo.ok(R.Memo{b, files, fs, Tr.Tree.none{}}) == True{} : Bool} &
        ({R.Memo{b, files, fs, Tr.Tree.none{}} == R.Memo.of(L.Steps.scans(ss)) : R.Memo} &
          (@+i: U32 -> Edge.Good(Tr.Tree.get(~List<&2, U32>, edges, i), R.Edges.of(R.Memo.of(L.Steps.scans(ss)), texts, i))))

def Kept.Good(k: L.Kept) -> Type:
  match k:
    case L.Kept{_, None{}, _}:
      Unit
    case L.Kept{f, Some{ss}, me}:
      {L.Files.scans(f) == Some{ss} : Maybe<&2, List<&2, L.Step>>} & Memo.Good(me, ss, L.Files.all(f))

# Parse result equivalence up to name-table ID bijection and declaration order
# ----------------------------------------------------------------------------

def Rename.at(m: Tr.Tree<Maybe<&2, U32>>, +x: U32) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, m, x), x)

def U32s.map(+f: Tr.Tree<Maybe<&2, U32>>, xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{Rename.at(f, x), U32s.map(f, r)}

def Term.map_names(+f: Tr.Tree<Maybe<&2, U32>>, t: T.Term) -> T.Term:
  match t:
    case T.Var{i}: T.Var{i}
    case T.Ref{k}: T.Ref{Rename.at(f, k)}
    case T.Let{bs, e, b}: T.Let{Term.map_names(f, bs), Term.map_names(f, e), Term.map_names(f, b)}
    case T.Typ{g}: T.Typ{Term.map_names(f, g)}
    case T.Qnt{}: T.Qnt{}
    case T.Qan{q}: T.Qan{q}
    case T.Min{a, b}: T.Min{Term.map_names(f, a), Term.map_names(f, b)}
    case T.All{q, i, A, e, B}: T.All{q, i, Term.map_names(f, A), Term.map_names(f, e), Term.map_names(f, B)}
    case T.Lam{q, i, e, b}: T.Lam{q, i, Term.map_names(f, e), Term.map_names(f, b)}
    case T.Ap{fn, x}: T.Ap{Term.map_names(f, fn), Term.map_names(f, x)}
    case T.Adt{k, xs, r}: T.Adt{Rename.at(f, k), Term.map_names(f, xs), U32s.map(f, r)}
    case T.Ctr{k, xs}: T.Ctr{Rename.at(f, k), Term.map_names(f, xs)}
    case T.Num{v}: T.Num{v}
    case T.Wrd{k, v}: T.Wrd{k, v}
    case T.Str{cs}: T.Str{cs}
    case T.Mat{k, h, m}: T.Mat{Rename.at(f, k), Term.map_names(f, h), Term.map_names(f, m)}
    case T.Efq{}: T.Efq{}
    case T.Eql{a, b, Ty}: T.Eql{Term.map_names(f, a), Term.map_names(f, b), Term.map_names(f, Ty)}
    case T.Rfl{}: T.Rfl{}
    case T.Rwt{e, p, b}: T.Rwt{Term.map_names(f, e), Term.map_names(f, p), Term.map_names(f, b)}
    case T.Hol{}: T.Hol{}
    case T.Ann{x, Ty}: T.Ann{Term.map_names(f, x), Term.map_names(f, Ty)}
    case T.At{x, Ty}: T.At{Term.map_names(f, x), Term.map_names(f, Ty)}
    case T.Sus{e, u}: T.Sus{Term.map_names(f, e), Term.map_names(f, u)}
    case T.Adr{a}: T.Adr{a}
    case T.Lvr{i, v}: T.Lvr{i, Term.map_names(f, v)}
    case T.End{}: T.End{}
    case T.Arg{x, xs}: T.Arg{Term.map_names(f, x), Term.map_names(f, xs)}
    case T.Nul{}: T.Nul{}
    case T.Bnd{i, v, e}: T.Bnd{i, Term.map_names(f, v), Term.map_names(f, e)}
    case T.Cmp{e, d}: T.Cmp{Term.map_names(f, e), Term.map_names(f, d)}
    case T.Bind{q, i, v, bs}: T.Bind{q, i, Term.map_names(f, v), Term.map_names(f, bs)}
    case T.Nam{k, +i, +r, p, at}: T.Nam{Rename.at(f, k), Bool.pick(U32, r, i, Rename.at(f, i)), r, p, at}
    case T.Pva{i, q}: T.Pva{i, q}
    case T.Mtc{es, rs}: T.Mtc{Term.map_names(f, es), Term.map_names(f, rs)}
    case T.Row{ps, b, rs}: T.Row{Term.map_names(f, ps), Term.map_names(f, b), Term.map_names(f, rs)}
    case T.Loc{ks, q, vs, b}: T.Loc{Term.map_names(f, ks), q, Term.map_names(f, vs), Term.map_names(f, b)}
    case T.Sub{i, v, b}: T.Sub{i, Term.map_names(f, v), Term.map_names(f, b)}
    case T.Tel{q, i, k, Ty, b, ti, r}: T.Tel{q, i, Rename.at(f, k), Term.map_names(f, Ty), b, ti, Term.map_names(f, r)}

def Con.map_names(+f: Tr.Tree<Maybe<&2, U32>>, c: T.Con) -> T.Con:
  match c:
    case T.Cst{k, n, Ty}:
      T.Cst{Rename.at(f, k), n, Term.map_names(f, Ty)}

def Cons.map_names(+f: Tr.Tree<Maybe<&2, U32>>, cs: List<&2, T.Con>) -> List<&2, T.Con>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      Con{Con.map_names(f, c), Cons.map_names(f, r)}

def Tld.map_names(+f: Tr.Tree<Maybe<&2, U32>>, t: T.Tld) -> T.Tld:
  match t:
    case T.Dat{n, g, Ty, cs, b, at}:
      T.Dat{n, g, Term.map_names(f, Ty), Cons.map_names(f, cs), b, at}
    case T.Def{n, x, ks, Ty, v, u, fr, b, at, m}:
      T.Def{n, x, U32s.map(f, ks), Term.map_names(f, Ty), Maybe.map(&2, T.Term, T.Term, z => Term.map_names(f, z), v), u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => Term.map_names(f, z), m)}

def Tld.clear_place(t: T.Tld) -> T.Tld:
  match t:
    case T.Dat{n, g, Ty, cs, b, _}:
      T.Dat{n, g, Ty, cs, b, 0}
    case T.Def{n, x, ks, Ty, v, u, fr, b, _, m}:
      T.Def{n, x, ks, Ty, v, u, fr, b, 0, m}

def Tld.place(t: T.Tld) -> U32:
  match t:
    case T.Dat{_, _, _, _, _, at}:
      at
    case T.Def{_, _, _, _, _, _, _, _, at, _}:
      at

def Own.map_names(+f: Tr.Tree<Maybe<&2, U32>>, c: T.Own) -> T.Own:
  match c:
    case T.Own{n, d}:
      T.Own{n, Rename.at(f, d)}

# the number that the next new name gets
def Names.next(ns: X.Names) -> U32:
  match ns:
    case X.Names{_, _, _, n}:
      n

def Hooks.map_names(+f: Tr.Tree<Maybe<&2, U32>>, h: L.Hooks) -> L.Hooks:
  match h:
    case L.Hooks{done, ty, next}:
      L.Hooks{Rename.at(f, done), Rename.at(f, ty), Rename.at(f, next)}

def Has.u32(xs: List<&2, U32>, +x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, r}:
      Bool.or(U32.is_eq(y, x), Has.u32(r, x))

def Count.u32(xs: List<&2, U32>, +x: U32) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{y, r}:
      Nat.add(Bool.pick(Nat, U32.is_eq(y, x), 1n, 0n), Count.u32(r, x))

def Book.order(b: T.Book) -> List<&2, U32>:
  match b:
    case T.Book{_, _, o, _}:
      o

def Book.count(b: T.Book) -> U32:
  match b:
    case T.Book{_, _, _, n}:
      n

# 0-based index of the last occurrence of x in ns (T.Book.names order)
def Last.pos.go(ns: List<&2, U32>, +x: U32, +i: U32, acc: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ns:
    case Nil{}:
      acc
    case Con{k, r}:
      Last.pos.go(r, x, U32.add(i, 1), Bool.pick(Maybe<&2, U32>, U32.is_eq(k, x), Some{i}, acc))

def Last.pos(ns: List<&2, U32>, x: U32) -> Maybe<&2, U32>:
  Last.pos.go(ns, x, 0, None{})

def Tld.at_ok.of(t: Maybe<&2, T.Tld>, p: Maybe<&2, U32>) -> Bool:
  match t p:
    case Some{t} Some{i}:
      U32.is_eq(Tld.place(t), i)
    case None{} None{}:
      True{}
    case _ _:
      False{}

# whether the Tld for x records its last index in T.Book.names(bk) (required by Emit)
def Tld.at_ok(+bk: T.Book, +x: U32) -> Bool:
  Tld.at_ok.of(T.Book.tld(bk, x), Last.pos(T.Book.names(bk), x))

def Before.u32.of(py: Maybe<&2, U32>, px: Maybe<&2, U32>) -> Bool:
  match py px:
    case Some{a} Some{b}:
      U32.is_le(a, b)
    case _ _:
      False{}

# whether y's last declaration comes at or before x's last declaration in ns
def Before.u32(+ns: List<&2, U32>, y: U32, x: U32) -> Bool:
  Before.u32.of(Last.pos(ns, y), Last.pos(ns, x))

def Own.is_data(c: Maybe<&2, T.Own>, +y: U32) -> Bool:
  match c:
    case Some{T.Own{_, d}}:
      U32.is_eq(d, y)
    case None{}:
      False{}

# whether term t references declaration y (directly or via a constructor of datatype y)
def Term.uses(+bk: T.Book, t: T.Term, +y: U32) -> Bool:
  match t:
    case T.Ref{k}: U32.is_eq(k, y)
    case T.Let{bs, e, b}: Bool.or(Term.uses(bk, bs, y), Bool.or(Term.uses(bk, e, y), Term.uses(bk, b, y)))
    case T.Typ{g}: Term.uses(bk, g, y)
    case T.Min{a, b}: Bool.or(Term.uses(bk, a, y), Term.uses(bk, b, y))
    case T.All{_, _, A, e, B}: Bool.or(Term.uses(bk, A, y), Bool.or(Term.uses(bk, e, y), Term.uses(bk, B, y)))
    case T.Lam{_, _, e, b}: Bool.or(Term.uses(bk, e, y), Term.uses(bk, b, y))
    case T.Ap{fn, x}: Bool.or(Term.uses(bk, fn, y), Term.uses(bk, x, y))
    case T.Adt{k, xs, r}: Bool.or(U32.is_eq(k, y), Bool.or(Term.uses(bk, xs, y), Has.u32(r, y)))
    case T.Ctr{+k, xs}: Bool.or(U32.is_eq(k, y), Bool.or(Own.is_data(T.Book.own(bk, k), y), Term.uses(bk, xs, y)))
    case T.Mat{k, h, m}: Bool.or(U32.is_eq(k, y), Bool.or(Term.uses(bk, h, y), Term.uses(bk, m, y)))
    case T.Eql{a, b, Ty}: Bool.or(Term.uses(bk, a, y), Bool.or(Term.uses(bk, b, y), Term.uses(bk, Ty, y)))
    case T.Rwt{e, p, b}: Bool.or(Term.uses(bk, e, y), Bool.or(Term.uses(bk, p, y), Term.uses(bk, b, y)))
    case T.Ann{x, Ty}: Bool.or(Term.uses(bk, x, y), Term.uses(bk, Ty, y))
    case T.At{x, Ty}: Bool.or(Term.uses(bk, x, y), Term.uses(bk, Ty, y))
    case T.Sus{e, u}: Bool.or(Term.uses(bk, e, y), Term.uses(bk, u, y))
    case T.Lvr{_, v}: Term.uses(bk, v, y)
    case T.Arg{x, xs}: Bool.or(Term.uses(bk, x, y), Term.uses(bk, xs, y))
    case T.Bnd{_, v, e}: Bool.or(Term.uses(bk, v, y), Term.uses(bk, e, y))
    case T.Cmp{e, d}: Bool.or(Term.uses(bk, e, y), Term.uses(bk, d, y))
    case T.Bind{_, _, v, bs}: Bool.or(Term.uses(bk, v, y), Term.uses(bk, bs, y))
    case T.Nam{k, i, r, _, _}: Bool.or(U32.is_eq(k, y), Bool.pick(Bool, r, False{}, U32.is_eq(i, y)))
    case T.Mtc{es, rs}: Bool.or(Term.uses(bk, es, y), Term.uses(bk, rs, y))
    case T.Row{ps, b, rs}: Bool.or(Term.uses(bk, ps, y), Bool.or(Term.uses(bk, b, y), Term.uses(bk, rs, y)))
    case T.Loc{ks, _, vs, b}: Bool.or(Term.uses(bk, ks, y), Bool.or(Term.uses(bk, vs, y), Term.uses(bk, b, y)))
    case T.Sub{_, v, b}: Bool.or(Term.uses(bk, v, y), Term.uses(bk, b, y))
    case T.Tel{_, _, k, Ty, _, _, r}: Bool.or(U32.is_eq(k, y), Bool.or(Term.uses(bk, Ty, y), Term.uses(bk, r, y)))
    case _: False{}

def Cons.uses(+bk: T.Book, cs: List<&2, T.Con>, +y: U32) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{T.Cst{_, _, Ty}, r}:
      Bool.or(Term.uses(bk, Ty, y), Cons.uses(bk, r, y))

def Maybe.term_uses(+bk: T.Book, m: Maybe<&2, T.Term>, +y: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{t}:
      Term.uses(bk, t, y)

def Tld.uses.of(+bk: T.Book, t: Maybe<&2, T.Tld>, +y: U32) -> Bool:
  match t:
    case None{}:
      False{}
    case Some{T.Dat{_, _, Ty, cs, _, _}}:
      Bool.or(Term.uses(bk, Ty, y), Cons.uses(bk, cs, y))
    case Some{T.Def{_, _, _, Ty, v, _, _, _, _, m}}:
      Bool.or(Term.uses(bk, Ty, y), Bool.or(Maybe.term_uses(bk, v, y), Maybe.term_uses(bk, m, y)))

# whether declaration x in bk references declaration y
def Tld.uses(+bk: T.Book, x: U32, +y: U32) -> Bool:
  Tld.uses.of(bk, T.Book.tld(bk, x), y)

# known: the names that the front end knows (X.Names.first) keep their numbers, since the code after the load compares
# with these numbers. find and hooks: that code finds main by its text, and makes a session of an IO main with the hooks.
# next: that code also adds names, and a new name must not get a number that is in use. So a number that is in use in the
# fresh names is in use in the kept ones. The kept names can also have numbers that nothing uses (each worker of a parallel
# load can take its own block of numbers)
type Res.OkEquiv<-ns1: X.Names, -bk1: T.Book, -h1: Maybe<&2, L.Hooks>, -ns2: X.Names, -bk2: T.Book, -h2: Maybe<&2, L.Hooks>> is Type:
  Res.OkEquiv{
    f: Tr.Tree<Maybe<&2, U32>>,
    g: Tr.Tree<Maybe<&2, U32>>,
    gf: @+x: U32 -> {Rename.at(g, Rename.at(f, x)) == x : U32},
    fg: @+y: U32 -> {Rename.at(f, Rename.at(g, y)) == y : U32},
    text: @+x: U32 -> {X.Names.text(ns1, x) == X.Names.text(ns2, Rename.at(f, x)) : X.Bytes},
    known: @+x: U32 -> {U32.is_le(x, X.K.q2()) == True{} : Bool} -> {Rename.at(f, x) == x : U32},
    find: @+k: X.Bytes -> {Maybe.map(&2, U32, U32, i => Rename.at(f, i), X.Names.find(ns1, k)) == X.Names.find(ns2, k) : Maybe<&2, U32>},
    next: @+x: U32 -> {U32.is_lt(Rename.at(f, x), Names.next(ns2)) == True{} : Bool} -> {U32.is_lt(x, Names.next(ns1)) == True{} : Bool},
    hooks: {Maybe.map(&2, L.Hooks, L.Hooks, h => Hooks.map_names(f, h), h1) == h2 : Maybe<&2, L.Hooks>},
    tld: @+x: U32 -> {Maybe.map(&2, T.Tld, T.Tld, t => Tld.clear_place(Tld.map_names(f, t)), T.Book.tld(bk1, x)) == Maybe.map(&2, T.Tld, T.Tld, t => Tld.clear_place(t), T.Book.tld(bk2, Rename.at(f, x))) : Maybe<&2, T.Tld>},
    own: @+x: U32 -> {Maybe.map(&2, T.Own, T.Own, c => Own.map_names(f, c), T.Book.own(bk1, x)) == T.Book.own(bk2, Rename.at(f, x)) : Maybe<&2, T.Own>},
    order_count: @+x: U32 -> {Count.u32(Book.order(bk1), x) == Count.u32(Book.order(bk2), Rename.at(f, x)) : Nat},
    order_n: {Book.count(bk1) == Book.count(bk2) : U32},
    order_place: @+x: U32 -> {Tld.at_ok(bk1, x) == Tld.at_ok(bk2, Rename.at(f, x)) : Bool},
    order_deps: @+x: U32 -> @+y: U32 -> {Tld.uses(bk2, Rename.at(f, x), Rename.at(f, y)) == True{} : Bool} -> {Before.u32(T.Book.names(bk1), y, x) == Before.u32(T.Book.names(bk2), Rename.at(f, y), Rename.at(f, x)) : Bool}
  }

def Res.Equiv(a: L.Res, b: L.Res) -> Type:
  match a b:
    case L.Res.bad{p1, a1, w1} L.Res.bad{p2, a2, w2}:
      {p1 == p2 : X.Bytes} & {a1 == a2 : U32} & {w1 == w2 : X.Bytes}
    case L.Res.ok{L.Load{Ps.World{ns1, bk1, _, _, _, _}, _, _, _, h1, _}} L.Res.ok{L.Load{Ps.World{ns2, bk2, _, _, _, _}, _, _, _, h2, _}}:
      Res.OkEquiv<ns1, bk1, h1, ns2, bk2, h2>
    case _ _:
      Empty

def Res.SameNames(a: L.Res, b: L.Res) -> Type:
  match a b:
    case L.Res.bad{_, _, _} L.Res.bad{_, _, _}:
      Unit
    case L.Res.ok{L.Load{Ps.World{ns1, _, _, _, _, _}, _, _, _, _, _}} L.Res.ok{L.Load{Ps.World{ns2, _, _, _, _, _}, _, _, _, _, _}}:
      {ns1 == ns2 : X.Names}
    case _ _:
      Empty

# a is b with its declarations in another order that b allows: the table of names is the same one
def Res.Reordered(a: L.Res, b: L.Res) -> Type:
  Res.SameNames(a, b) & Res.Equiv(a, b)

# LAW, a parse with kept files gives what a fresh one gives (up to name-table numbering and declaration order):
# for a good state k, a request for the names roots gives the declarations that a fresh front gives for the files of k,
# and the state after it is good
law kept_asks_as_fresh:
  for k: L.Kept
  for +roots: List<&2, X.Bytes>
  for g: Kept.Good(k)
  Res.Equiv(L.Asked.r(L.Front.ask(k, roots)), L.Fresh(L.Kept.f(k), roots)) & Kept.Good(L.Asked.k(L.Front.ask(k, roots)))

# LAW, an edit keeps a state good
law an_edit_is_good:
  for k: L.Kept
  for g: Kept.Good(k)
  for +path: X.Bytes
  for +bs: X.Bytes
  Kept.Good(L.Kept.edit(k, path, bs))

# LAW, a first request gives what a fresh front gives for the bundle (up to name-table numbering and declaration order):
# for the files of the bundle bs, the declarations that the names roots need
law a_first_ask_is_fresh:
  for +bs: X.Bytes
  for +roots: List<&2, X.Bytes>
  Res.Equiv(L.Asked.r(L.Front.ask(L.Kept.first(bs), roots)), L.Load.bundle.reach(bs, roots))

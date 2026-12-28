import Base
import ../Text/impl.bend as X
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Parse/state.bend as Ps
import ./impl.bend as L
import ./reach.bend as R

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
      {R.Memo.ok(R.Memo{b, files, fs, T.Tip{}}) == True{} : Bool} &
        ({R.Memo{b, files, fs, T.Tip{}} == R.Memo.of(L.Steps.scans(ss)) : R.Memo} &
          (@+i: U32 -> Edge.Good(T.Tab.get(List<&2, U32>, edges, i), R.Edges.of(R.Memo.of(L.Steps.scans(ss)), texts, i))))

def Kept.Good(k: L.Kept) -> Type:
  match k:
    case L.Kept{_, None{}, _}:
      Unit
    case L.Kept{f, Some{ss}, me}:
      {L.Files.scans(f) == Some{ss} : Maybe<&2, List<&2, L.Step>>} & Memo.Good(me, ss, L.Files.all(f))

# Parse result equivalence up to name-table ID bijection and declaration order
# ----------------------------------------------------------------------------

def Rename.at(m: T.Tab<U32>, +x: U32) -> U32:
  Maybe.default(&2, U32, T.Tab.get(U32, m, x), x)

def U32s.map(+f: T.Tab<U32>, xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{Rename.at(f, x), U32s.map(f, r)}

def Term.map_names(+f: T.Tab<U32>, t: T.Term) -> T.Term:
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

def Con.map_names(+f: T.Tab<U32>, c: T.Con) -> T.Con:
  match c:
    case T.Cst{k, n, Ty}:
      T.Cst{Rename.at(f, k), n, Term.map_names(f, Ty)}

def Cons.map_names(+f: T.Tab<U32>, cs: List<&2, T.Con>) -> List<&2, T.Con>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      Con{Con.map_names(f, c), Cons.map_names(f, r)}

def Tld.map_names(+f: T.Tab<U32>, t: T.Tld) -> T.Tld:
  match t:
    case T.Dat{n, g, Ty, cs, b, at}:
      T.Dat{n, g, Term.map_names(f, Ty), Cons.map_names(f, cs), b, at}
    case T.Def{n, x, ks, Ty, v, u, fr, b, at, m}:
      T.Def{n, x, U32s.map(f, ks), Term.map_names(f, Ty), Maybe.map(&2, T.Term, T.Term, z => Term.map_names(f, z), v), u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => Term.map_names(f, z), m)}

def Own.map_names(+f: T.Tab<U32>, c: T.Own) -> T.Own:
  match c:
    case T.Own{n, d}:
      T.Own{n, Rename.at(f, d)}

def Has.u32(xs: List<&2, U32>, +x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, r}:
      Bool.or(U32.is_eq(y, x), Has.u32(r, x))

def Book.order(b: T.Book) -> List<&2, U32>:
  match b:
    case T.Book{_, _, o, _}:
      o

type Res.OkEquiv<-ns1: X.Names, -bk1: T.Book, -ns2: X.Names, -bk2: T.Book> is Type:
  Res.OkEquiv{
    f: T.Tab<U32>,
    g: T.Tab<U32>,
    gf: @+x: U32 -> {Rename.at(g, Rename.at(f, x)) == x : U32},
    fg: @+y: U32 -> {Rename.at(f, Rename.at(g, y)) == y : U32},
    text: @+x: U32 -> {X.Names.text(ns1, x) == X.Names.text(ns2, Rename.at(f, x)) : X.Bytes},
    tld: @+x: U32 -> {Maybe.map(&2, T.Tld, T.Tld, t => Tld.map_names(f, t), T.Book.tld(bk1, x)) == T.Book.tld(bk2, Rename.at(f, x)) : Maybe<&2, T.Tld>},
    own: @+x: U32 -> {Maybe.map(&2, T.Own, T.Own, c => Own.map_names(f, c), T.Book.own(bk1, x)) == T.Book.own(bk2, Rename.at(f, x)) : Maybe<&2, T.Own>},
    order: @+x: U32 -> {Has.u32(Book.order(bk1), x) == Has.u32(Book.order(bk2), Rename.at(f, x)) : Bool}
  }

def Res.Equiv(a: L.Res, b: L.Res) -> Type:
  match a b:
    case L.Res.bad{_, _, _} L.Res.bad{_, _, _}:
      Unit
    case L.Res.ok{L.Load{Ps.World{ns1, bk1, _, _, _, _}, _, _, _, _, _}} L.Res.ok{L.Load{Ps.World{ns2, bk2, _, _, _, _}, _, _, _, _, _}}:
      Res.OkEquiv<ns1, bk1, ns2, bk2>
    case _ _:
      Empty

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

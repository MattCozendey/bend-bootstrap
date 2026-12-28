import Base
import ../../Compiler/Names/impl.bend as Nm
import ../../Shared/shared.bend as Sd
import ../../front.bend as F
import ../../Front/Text/impl.bend as X
import ../../Front/Term/impl.bend as T
import ../../Front/Load/impl.bend as L
import ../../Front/Parse/state.bend as P
import ../../Front/Gate/impl.bend as G

# Inspection uses the parsed declarations before emission. An open law
# has no body and is neither foreign nor part of Base (Emit/laws.bend).
def Term.hole(t: T.Term) -> Bool:
  match t:
    case T.Hol{}: True{}
    case T.Let{bs, e, f}: Term.hole(bs) || Term.hole(e) || Term.hole(f)
    case T.Typ{g}: Term.hole(g)
    case T.Min{a, b}: Term.hole(a) || Term.hole(b)
    case T.All{_, _, a, e, b}: Term.hole(a) || Term.hole(e) || Term.hole(b)
    case T.Lam{_, _, e, f}: Term.hole(e) || Term.hole(f)
    case T.Ap{f, x}: Term.hole(f) || Term.hole(x)
    case T.Adt{_, xs, _}: Term.hole(xs)
    case T.Ctr{_, xs}: Term.hole(xs)
    case T.Mat{_, h, m}: Term.hole(h) || Term.hole(m)
    case T.Eql{a, b, ty}: Term.hole(a) || Term.hole(b) || Term.hole(ty)
    case T.Rwt{e, p, f}: Term.hole(e) || Term.hole(p) || Term.hole(f)
    case T.Ann{x, ty}: Term.hole(x) || Term.hole(ty)
    case T.At{x, ty}: Term.hole(x) || Term.hole(ty)
    case T.Sus{e, t}: Term.hole(e) || Term.hole(t)
    case T.Lvr{_, v}: Term.hole(v)
    case T.Arg{x, xs}: Term.hole(x) || Term.hole(xs)
    case T.Bnd{_, v, e}: Term.hole(v) || Term.hole(e)
    case T.Cmp{e, d}: Term.hole(e) || Term.hole(d)
    case T.Bind{_, _, v, bs}: Term.hole(v) || Term.hole(bs)
    case T.Mtc{es, rs}: Term.hole(es) || Term.hole(rs)
    case T.Row{ps, f, rs}: Term.hole(ps) || Term.hole(f) || Term.hole(rs)
    case T.Loc{ks, _, vs, f}: Term.hole(ks) || Term.hole(vs) || Term.hole(f)
    case T.Sub{_, v, f}: Term.hole(v) || Term.hole(f)
    case T.Tel{_, _, _, ty, _, _, r}: Term.hole(ty) || Term.hole(r)
    case _: False{}

def Cons.hole(cs: List<&2, T.Con>) -> Bool:
  match cs:
    case Nil{}: False{}
    case Con{T.Cst{_, _, ty}, r}: Term.hole(ty) || Cons.hole(r)

def Line.of(show: Bool, +ns: X.Names, k: U32, label: String, rest: X.Bytes) -> X.Bytes:
  match show:
    case True{}:
      X.Bytes.cat(X.Bytes.of(label), X.Bytes.cat(X.Names.text(ns, k), Con{Sd.Byte.from_u32(10), rest}))
    case False{}:
      rest

def Holes.add(t: Maybe<&2, T.Tld>, +ns: X.Names, k: U32, +i: U32, rest: X.Bytes) -> X.Bytes:
  match t:
    case Some{T.Def{_, _, _, _, None{}, _, False{}, False{}, at, _}}:
      Line.of(U32.is_eq(i, at), ns, k, "open law ", rest)
    case Some{T.Def{_, _, _, ty, Some{body}, _, _, _, at, _}}:
      Line.of(U32.is_eq(i, at) && (Term.hole(ty) || Term.hole(body)), ns, k, "hole in ", rest)
    case Some{T.Dat{_, _, ty, cs, _, at}}:
      Line.of(U32.is_eq(i, at) && (Term.hole(ty) || Cons.hole(cs)), ns, k, "hole in ", rest)
    case _:
      rest

# Book.end stores the insertion index in the declaration. A law and
# its subsequent fill share a name. Only the final occurrence counts.
def Holes.of(ks: List<&2, U32>, +i: U32, +book: T.Book, +ns: X.Names) -> X.Bytes:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      Holes.add(T.Book.tld(book, k), ns, k, i, Holes.of(r, U32.add(i, 1), book, ns))

def Holes.show(lines: X.Bytes) -> X.Bytes:
  match lines:
    case Nil{}: X.Bytes.of("no open declarations")
    case Con{b, r}: Con{b, r}

def Inspect.has(root: X.Bytes, w: P.World) -> Bool:
  match root:
    case Nil{}: True{}
    case Con{b, r}: P.World.has(w, False{}, Con{b, r})

def Inspect.world(found: Bool, +w: P.World) -> X.Bytes:
  match found:
    case True{}:
      +b = P.World.book(w)
      Holes.of(T.Book.names(b), 0, b, P.World.names(w))
    case False{}:
      G.Error.of(X.Bytes.of("unknown declaration"))

# Recovery is local to this listing. Replace only the exact token
# refused by the parser, preserving byte positions. The resulting copy
# never goes to a checker or back to the session.
def Inspect.token(ok: Bool, +bs: X.Bytes, pos: Nat, i: Nat, book: L.Kept, +path: X.Bytes, at: U32, why: X.Bytes, again: L.Kept -> X.Bytes) -> X.Bytes:
  match ok:
    case False{}:
      G.Unchecked.of(F.Program.write(L.Res.bad{path, at, why}, False{}, True{}, False{}))
    case True{}:
      +left = List.take(&2, Word(8n), bs, pos)
      +right = List.drop(&2, Word(8n), bs, i)
      +copy = L.Kept.edit(book, path, X.Bytes.cat(left, X.Bytes.cat(X.Bytes.of("?help"), right)))
      X.Bytes.cat(path, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.cat(X.Bytes.num(U32.sub(at, 5)), X.Bytes.cat(X.Bytes.of(": ?TODO\n"), again(copy)))))

def Inspect.retry(todo: Bool, +book: L.Kept, +path: X.Bytes, +at: U32, +why: X.Bytes, again: L.Kept -> X.Bytes) -> X.Bytes:
  match todo:
    case False{}:
      G.Unchecked.of(F.Program.write(L.Res.bad{path, at, why}, False{}, True{}, False{}))
    case True{}:
      +pack = Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, L.Files.all(L.Kept.f(book))), X.Pack.end{})
      +bs = X.Pack.bytes(pack, Nil{})
      +i = U32.to_nat(at)
      +pos = Nat.sub(i, 5n)
      +word = List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, pos), 5n)
      Inspect.token(Sd.Name.is_eq(word, X.Bytes.of("?TODO")), bs, pos, i, book, path, at, why, again)

def Inspect.read(+book: L.Kept, root: X.Bytes) -> L.Res:
  match root:
    case Nil{}:
      L.Load.first(L.Kept.f(book), L.Ix.none{})
    case Con{b, r}:
      L.Asked.r(L.Front.ask(book, [Con{b, r}]))

type Recovery is Type:
  Stop{}
  Retry{go: L.Kept -> X.Bytes}

def Inspect.result(r: L.Res, book: L.Kept, root: X.Bytes, again: Recovery) -> X.Bytes:
  match r:
    case L.Res.bad{path, at, +why}:
      match again:
        case Stop{}:
          G.Unchecked.of(F.Program.write(L.Res.bad{path, at, why}, False{}, True{}, False{}))
        case Retry{go}:
          Inspect.retry(Sd.Name.is_eq(why, X.Bytes.of("a body in the place of ?TODO")), book, path, at, why, go)
    case L.Res.ok{l}:
      +w = L.Load.program(l)
      Inspect.world(Inspect.has(root, w), w)

def Inspect.run(n: Nat, +book: L.Kept, +root: X.Bytes) -> X.Bytes:
  match n:
    case 0n:
      Inspect.result(Inspect.read(book, root), book, root, Stop{})
    case 1n+m:
      Inspect.result(Inspect.read(book, root), book, root, Retry{copy => Inspect.run(m, copy, root)})

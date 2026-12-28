import Base
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Parse/state.bend as S
import ./index.bend as I

# The reach
# =========
#
# The items of the files that the names of a request need: those that declare one of them, and then those that declare a
# name that a reached item writes, as the parser would read it (S.P.reso): in the namespace of its file, as it is, or in the
# namespace of the alias that heads it. Every one of these that some item declares is reached, so the parse of the items
# that are reached never asks for one that is not. Base and the host overrides are reached whole.

# a file as the index saw it: its namespace, its aliases, and its items, where each begins in the file
# end: how many bytes the file has
type Scan is Data:
  Scan{path: X.Bytes, ns: X.Bytes, al: List<&2, S.Alias>, xs: List<&2, I.Item>, end: U32}

def Scan.path(f: Scan) -> X.Bytes:
  match f:
    case Scan{path, _, _, _, _}:
      path

# an item: its file (a number of the list of files), where it begins and where the next one does
type Ref is Data:
  Ref{f: U32, at: U32, next: U32, first: U32}

# Names
# -----

def Colon() -> Word(8n):
  Sd.Byte.from_u32(58)

# k in the namespace ns
def Qual(+ns: X.Bytes, +k: X.Bytes) -> X.Bytes:
  match ns:
    case Nil{}:
      k
    case _:
      X.Bytes.cat(ns, Con{Colon, k})

def Alias.of(m: Maybe<&2, X.Bytes>, +rest: X.Bytes) -> Maybe<&2, X.Bytes>:
  match m:
    case Some{+ns}:
      Some{Qual(ns, rest)}
    case None{}:
      None{}

def Alias.split(r: Maybe<&2, Sigma<&2, &2, X.Bytes, _ => X.Bytes>>, +al: List<&2, S.Alias>) -> Maybe<&2, X.Bytes>:
  match r:
    case Some{(+a, +rest)}:
      Alias.of(S.Alias.find(al, a), rest)
    case None{}:
      None{}

# the name k in the namespace of the alias that heads it
def Aliased(+al: List<&2, S.Alias>, +k: X.Bytes) -> Maybe<&2, X.Bytes>:
  Alias.split(X.Bytes.split(k, 46), al)

def Names.with(m: Maybe<&2, X.Bytes>, ks: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match m:
    case Some{k}:
      Con{k, ks}
    case None{}:
      ks

# the names that k, written in a file of the namespace ns and the aliases al, can stand for
def Names.of(+ns: X.Bytes, +al: List<&2, S.Alias>, +k: X.Bytes) -> List<&2, X.Bytes>:
  Names.with(Aliased(al, k), [Qual(ns, k), k])

# Declarations
# ------------

# the table of declarations: each name, with the numbers of the items that declare it
def Decls() -> Data:
  Nm.Trie<List<&2, U32>>

def Decls.add(+k: X.Bytes, +i: U32, +t: Decls()) -> Decls():
  Nm.Trie.set(List<&2, U32>, k, Some{Con{i, Maybe.default(&2, List<&2, U32>, Nm.Trie.get(List<&2, U32>, k, t), Nil{})}}, t)

def Decls.all(ks: List<&2, X.Bytes>, +i: U32, t: Decls()) -> Decls():
  match ks:
    case Nil{}:
      t
    case Con{+k, r}:
      Decls.all(r, i, Decls.add(k, i, t))

# the names that the declaration d of a file declares: a def or a law also where an alias names it, since it may fill
# the law of another file there
def Decl.names(d: I.Decl, +ns: X.Bytes, +al: List<&2, S.Alias>) -> List<&2, X.Bytes>:
  match d:
    case I.Decl{+k, True{}}:
      [Qual(ns, k)]
    case I.Decl{+k, False{}}:
      Names.with(Aliased(al, k), [Qual(ns, k)])

def Decl.list(ds: List<&2, I.Decl>, +ns: X.Bytes, +al: List<&2, S.Alias>) -> List<&2, X.Bytes>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, r}:
      List.append(&2, X.Bytes, Decl.names(d, ns, al), Decl.list(r, ns, al))

# All the items
# -------------

# the table of declarations, the items by their numbers, and how many there are
type Known is Data:
  Known{decls: Decls(), refs: T.Tab<Ref>, n: U32}

def Items.next(xs: List<&2, I.Item>, +end: U32) -> U32:
  match xs:
    case Nil{}:
      end
    case Con{I.Item{at, _}, _}:
      at

# first: the number of the first item of the file f
def Known.add(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, S.Alias>, xs: List<&2, I.Item>, +end: U32, b: Known) -> Known:
  match xs b:
    case Nil{} b:
      b
    case Con{I.Item{+at, ds}, +r} Known{decls, refs, +n}:
      Known.add(f, first, ns, al, r, end, Known{Decls.all(Decl.list(ds, ns, al), n, decls), T.Tab.put(Ref, refs, n, Ref{f, at, Items.next(r, end), first}), U32.add(n, 1)})

# Tokens
# ------

def Tokens.with(head: Bool, +bs: X.Bytes, ks: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match head:
    case True{}:
      Con{X.Bytes.name(bs), ks}
    case False{}:
      ks

def Tokens.line.if(end: Bool, +r: X.Bytes, rest: Unit -> X.Bytes) -> X.Bytes:
  match end:
    case True{}:
      r
    case False{}:
      rest(Unit{})

# the bytes after the end of the line
def Tokens.line(bs: X.Bytes) -> X.Bytes:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, +r}:
      Tokens.line.if(U32.is_eq(Sd.Byte.to_u32(b), 10), r, u => Tokens.line(r))

# the bytes after a name, after a comment, or after one byte
def Tokens.past(head: Bool, hash: Bool, +bs: X.Bytes, +r: X.Bytes) -> X.Bytes:
  match head hash:
    case True{} _:
      X.Lex.rest(X.Lex.read(bs, 0))
    case False{} True{}:
      Tokens.line(r)
    case False{} False{}:
      r

# the names that the bytes bs write, before ks; a comment, to the end of its line, writes none
def Tokens.go(n: Nat, +bs: X.Bytes, ks: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match n bs:
    case 1n+p Con{+b, +r}:
      +x = Sd.Byte.to_u32(b)
      Tokens.go(p, Tokens.past(X.Code.is_head(x), U32.is_eq(x, 35), bs, r), Tokens.with(X.Code.is_head(x), bs, ks))
    case _ _:
      ks

# The walk
# --------

def Known.n(b: Known) -> U32:
  match b:
    case Known{_, _, n}:
      n

def Known.files(fs: List<&2, Scan>, +i: U32, +b: Known) -> Known:
  match fs:
    case Nil{}:
      b
    case Con{Scan{_, +ns, +al, xs, +end}, r}:
      Known.files(r, U32.add(i, 1), Known.add(i, Known.n(b), ns, al, xs, end, b))

def Known.decls(b: Known) -> Decls():
  match b:
    case Known{decls, _, _}:
      decls

def Known.ref(b: Known, +i: U32) -> Maybe<&2, Ref>:
  match b:
    case Known{_, refs, _}:
      T.Tab.get(Ref, refs, i)

def Files.tab(fs: List<&2, Scan>, +i: U32, t: T.Tab<Scan>) -> T.Tab<Scan>:
  match fs:
    case Nil{}:
      t
    case Con{+f, r}:
      Files.tab(r, U32.add(i, 1), T.Tab.put(Scan, t, i, f))

# the items that declare one of the names ks, before is
def Ids.of(ks: List<&2, X.Bytes>, +d: Decls(), more: List<&2, U32>) -> List<&2, U32>:
  match ks:
    case Nil{}:
      more
    case Con{+k, r}:
      Ids.of(r, d, List.append(&2, U32, Maybe.default(&2, List<&2, U32>, Nm.Trie.get(List<&2, U32>, k, d), Nil{}), more))

# the items that the names ts can stand for, in a file of the namespace ns and the aliases al
def Ids.all(ts: List<&2, X.Bytes>, +ns: X.Bytes, +al: List<&2, S.Alias>, +d: Decls(), more: List<&2, U32>) -> List<&2, U32>:
  match ts:
    case Nil{}:
      more
    case Con{+t, r}:
      Ids.all(r, ns, al, d, Ids.of(Names.of(ns, al, t), d, more))

# seen: the items reached; texts: the bytes of each item of a file that the walk met; todo: the items to reach
type Walk is Data:
  Walk{seen: T.Tab<Bool>, texts: T.Tab<X.Bytes>, todo: List<&2, U32>}

# the bytes of the items from the number i on, from the byte at on, which bs begins with, into t
def Slices(xs: List<&2, I.Item>, +i: U32, +at: U32, +bs: X.Bytes, t: T.Tab<X.Bytes>) -> T.Tab<X.Bytes>:
  match xs:
    case Nil{}:
      t
    case Con{I.Item{+a, _}, +r}:
      +n = U32.sub(Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      Slices(r, U32.add(i, 1), U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)), T.Tab.put(X.Bytes, t, i, List.take(&2, Word(8n), from, U32.to_nat(n))))

# the texts, with those of the items of the file of the item i when they are not there yet: first: the number of its first item
def Texts.of(m: Maybe<&2, X.Bytes>, +i: U32, +first: U32, +xs: List<&2, I.Item>, +path: X.Bytes, +fs: Nm.Trie<X.Pack>, t: T.Tab<X.Bytes>) -> T.Tab<X.Bytes>:
  match m:
    case Some{_}:
      t
    case None{}:
      Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, fs), X.Pack.end{}), Nil{}), t)

# the item i of the file f, which it reaches now: the names that it writes are to reach next
def Walk.visit(+i: U32, r: Maybe<&2, Ref>, m: Maybe<&2, Scan>, w: Walk, +d: Decls(), +fs: Nm.Trie<X.Pack>) -> Walk:
  match r m w:
    case Some{Ref{_, _, _, +first}} Some{Scan{+path, +ns, +al, +xs, _}} Walk{seen, +texts, todo}:
      +t = Texts.of(T.Tab.get(X.Bytes, texts, i), i, first, xs, path, fs, texts)
      +ts = Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, T.Tab.get(X.Bytes, t, i), Nil{}), Nil{})
      Walk{seen, t, Ids.all(ts, ns, al, d, todo)}
    case _ _ w:
      w

def Ref.file(r: Maybe<&2, Ref>, +files: T.Tab<Scan>) -> Maybe<&2, Scan>:
  match r:
    case Some{Ref{f, _, _, _}}:
      T.Tab.get(Scan, files, f)
    case None{}:
      None{}

def Walk.at(met: Bool, +i: U32, w: Walk, +b: Known, +files: T.Tab<Scan>, +fs: Nm.Trie<X.Pack>) -> Walk:
  match met w:
    case True{} w:
      w
    case False{} Walk{seen, texts, todo}:
      +r = Known.ref(b, i)
      Walk.visit(i, r, Ref.file(r, files), Walk{T.Tab.put(Bool, seen, i, True{}), texts, todo}, Known.decls(b), fs)

# the items reached from those of w's todo
def Walk.go(n: Nat, w: Walk, +b: Known, +files: T.Tab<Scan>, +fs: Nm.Trie<X.Pack>) -> T.Tab<Bool>:
  match n w:
    case 1n+p Walk{+seen, texts, Con{+i, rest}}:
      Walk.go(p, Walk.at(Maybe.is_some(&2, Bool, T.Tab.get(Bool, seen, i)), i, Walk{seen, texts, rest}, b, files, fs), b, files, fs)
    case _ Walk{seen, _, _}:
      seen

# the number of items of Base, the first file of fs
def Scan.size(fs: List<&2, Scan>) -> U32:
  match fs:
    case Con{Scan{_, _, _, xs, _}, _}:
      U32.from_nat(List.length(&2, I.Item, xs))
    case Nil{}:
      0

def Range(n: Nat, +i: U32, more: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      more
    case 1n+p:
      Range(p, U32.add(i, 1), Con{i, more})

# A host definition named Host.k fills k in Base. No source token need
# mention Host.k or the Live hooks that wrap an IO main. Start the walk
# from these host files as well, so their own imports are followed too.
# Paths inside the host bundle are relative to src. User paths are absolute.
def Scan.host(keep: Bool, n: Nat, i: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match keep:
    case True{}:
      Range(n, i, rest)
    case False{}:
      rest

def Scan.hosts(fs: List<&2, Scan>, +i: U32) -> List<&2, U32>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Scan{path, _, _, xs, _}, r}:
      +n = List.length(&2, I.Item, xs)
      Scan.host(X.Bytes.starts("Front/Host/", path), n, i, Scan.hosts(r, U32.add(i, U32.from_nat(n))))

# The result
# ----------

def Only.if(keep: Bool, +at: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match keep:
    case True{}:
      Con{at, rest}
    case False{}:
      rest

# where each item of xs that is reached begins; i: the number of the first one
def Only.of(xs: List<&2, I.Item>, +i: U32, +seen: T.Tab<Bool>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{+at, _}, r}:
      Only.if(Maybe.is_some(&2, Bool, T.Tab.get(Bool, seen, i)), at, Only.of(r, U32.add(i, 1), seen))

def Keep.set(+path: X.Bytes, ats: List<&2, U32>, t: Nm.Trie<List<&2, U32>>) -> Nm.Trie<List<&2, U32>>:
  match ats:
    case Nil{}:
      t
    case _:
      Nm.Trie.set(List<&2, U32>, path, Some{ats}, t)

# where the items of each file that are reached begin, for the files with one; i: the number of the first item of the
# files fs
def Keep.of(fs: List<&2, Scan>, +i: U32, +seen: T.Tab<Bool>, t: Nm.Trie<List<&2, U32>>) -> Nm.Trie<List<&2, U32>>:
  match fs:
    case Nil{}:
      t
    case Con{Scan{+path, _, _, +xs, _}, r}:
      Keep.of(r, U32.add(i, U32.from_nat(List.length(&2, I.Item, xs))), seen, Keep.set(path, Only.of(xs, i, seen), t))

# the items of the files fs (Base first) that the names roots of the file of the namespace of the first one need
def Reach.of(+fs: List<&2, Scan>, +texts: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>) -> Nm.Trie<List<&2, U32>>:
  +b = Known.files(fs, 0, Known{Nm.Trie.empty{}, T.Tip{}, 0})
  +base = Range(U32.to_nat(Scan.size(fs)), 0, Scan.hosts(fs, 0))
  +seen = Walk.go(1000000000n, Walk{T.Tip{}, T.Tip{}, Ids.of(roots, Known.decls(b), base)}, b, Files.tab(fs, 0, T.Tip{}), texts)
  Keep.of(fs, 0, seen, Nm.Trie.empty{})

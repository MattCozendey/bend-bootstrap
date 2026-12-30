import Base
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Parse/state.bend as S
import ./index.bend as I
import ../../Shared/tree.bend as Tr
import ../../Shared/set.bend as Se

# The reach
# =========
#
# The items of the files that the names of a request need: those that declare one of them, and then those that declare a
# name that a reached item writes, as the parser would read it (S.P.reso): in the namespace of its file, as it is, or in the
# namespace of the alias that heads it. Every one of these that some item declares is reached, so the parse of the items
# that are reached never asks for one that is not. Base is reached whole.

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

def Host.is_io_hook.h(eq: Bool, k: X.Bytes) -> Bool:
  match eq:
    case True{}:
      True{}
    case False{}:
      Sd.Name.is_eq(k, X.Bytes.of("Host.IO.bind"))

def Host.is_io_hook.l2(eq: Bool, k: X.Bytes) -> Bool:
  match eq:
    case True{}:
      True{}
    case False{}:
      Sd.Name.is_eq(k, X.Bytes.of("Live.Next"))

def Host.is_io_hook.l1(eq: Bool, +k: X.Bytes) -> Bool:
  match eq:
    case True{}:
      True{}
    case False{}:
      Host.is_io_hook.l2(Sd.Name.is_eq(k, X.Bytes.of("Live.Main")), k)

def Host.is_io_hook.by(is_l: Bool, is_h: Bool, +k: X.Bytes) -> Bool:
  match is_l is_h:
    case True{} _:
      Host.is_io_hook.l1(Sd.Name.is_eq(k, X.Bytes.of("Live.done")), k)
    case False{} True{}:
      Host.is_io_hook.h(Sd.Name.is_eq(k, X.Bytes.of("Host.IO.pure")), k)
    case False{} False{}:
      False{}

def Host.is_io_hook(k: X.Bytes) -> Bool:
  match k:
    case Nil{}:
      False{}
    case Con{+b, r}:
      +c = Sd.Byte.to_u32(b)
      Host.is_io_hook.by(U32.is_eq(c, 76), U32.is_eq(c, 72), Con{b, r})

def Host.bare(has: Bool, +k: X.Bytes, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match has:
    case True{}:
      Con{List.drop(&2, Word(8n), k, X.Text.len("Host.")), rest}
    case False{}:
      rest

def Host.hook(is_hook: Bool, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match is_hook:
    case True{}:
      Con{X.Bytes.of("IO"), rest}
    case False{}:
      rest

# extra names under which a top-level host declaration is reached: Host.x under x, and the IO hooks under IO
def Host.names(ns: X.Bytes, +k: X.Bytes, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match ns:
    case Nil{}:
      Host.bare(X.Bytes.starts("Host.", k), k, Host.hook(Host.is_io_hook(k), rest))
    case _:
      rest

# the names that the declaration d of a file declares: a def or a law also where an alias names it, since it may fill
# the law of another file there. A host declaration Host.x is also reached under x, and the IO hooks under IO
def Decl.names(d: I.Decl, +ns: X.Bytes, +al: List<&2, S.Alias>) -> List<&2, X.Bytes>:
  match d:
    case I.Decl{+k, True{}}:
      Host.names(ns, k, [Qual(ns, k)])
    case I.Decl{+k, False{}}:
      Host.names(ns, k, Names.with(Aliased(al, k), [Qual(ns, k)]))

def Decl.list(ds: List<&2, I.Decl>, +ns: X.Bytes, +al: List<&2, S.Alias>) -> List<&2, X.Bytes>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, r}:
      List.append(&2, X.Bytes, Decl.names(d, ns, al), Decl.list(r, ns, al))

# All the items
# -------------

# the table of declarations, the items by their numbers, how many there are, and whether neither items nor files overflowed U32
type Known is Data:
  Known{decls: Decls(), refs: Tr.Tree<Maybe<&2, Ref>>, n: U32, ok: Bool}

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
    case Con{I.Item{+at, ds}, +r} Known{decls, refs, +n, ok}:
      Known.add(f, first, ns, al, r, end, Known{Decls.all(Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~Ref, refs, n, Ref{f, at, Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))})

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
    case Known{_, _, n, _}:
      n

def Known.ok(b: Known) -> Bool:
  match b:
    case Known{_, _, _, ok}:
      ok

def Known.and(b: Known, c: Bool) -> Known:
  match b:
    case Known{decls, refs, n, ok}:
      Known{decls, refs, n, Bool.and(ok, c)}

def Known.files(fs: List<&2, Scan>, +i: U32, +b: Known) -> Known:
  match fs:
    case Nil{}:
      b
    case Con{Scan{_, +ns, +al, xs, +end}, r}:
      Known.files(r, U32.add(i, 1), Known.add(i, Known.n(b), ns, al, xs, end, Known.and(b, U32.is_lt(i, 4294967295))))

def Known.decls(b: Known) -> Decls():
  match b:
    case Known{decls, _, _, _}:
      decls

def Known.ref(b: Known, +i: U32) -> Maybe<&2, Ref>:
  match b:
    case Known{_, refs, _, _}:
      Tr.Tree.get(~Ref, refs, i)

def Files.tab(fs: List<&2, Scan>, +i: U32, t: Tr.Tree<Maybe<&2, Scan>>) -> Tr.Tree<Maybe<&2, Scan>>:
  match fs:
    case Nil{}:
      t
    case Con{+f, r}:
      Files.tab(r, U32.add(i, 1), Tr.Tree.add(~Scan, t, i, f))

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

# seen: the items reached; texts: the bytes of each item of a file that the walk met; todo: the items to reach; edges: the
# items that each item met so far can stand for
type Walk is Data:
  Walk{seen: Se.Keys(), texts: Tr.Tree<Maybe<&2, X.Bytes>>, todo: List<&2, U32>, edges: Tr.Tree<Maybe<&2, List<&2, U32>>>}

type Slice is Data:
  Slice{hd: X.Bytes, tl: X.Bytes}

def Slice.hd(s: Slice) -> X.Bytes:
  match s:
    case Slice{hd, _}:
      hd

def Slice.tl(s: Slice) -> X.Bytes:
  match s:
    case Slice{_, tl}:
      tl

def Slice.take(n: Nat, bs: X.Bytes, acc: X.Bytes) -> Slice:
  match n bs:
    case 0n rest:
      Slice{List.reverse(&2, Word(8n), acc), rest}
    case 1n+p Con{b, rest}:
      Slice.take(p, rest, Con{b, acc})
    case 1n+_ Nil{}:
      Slice{List.reverse(&2, Word(8n), acc), Nil{}}

def Slice.split(r: List<&2, I.Item>, +a: U32, +from: X.Bytes) -> Slice:
  match r:
    case Nil{}:
      Slice{from, Nil{}}
    case Con{I.Item{b, _}, _}:
      Slice.take(U32.to_nat(U32.sub(b, a)), from, Nil{})

def Slice.drop(n: Nat, bs: X.Bytes) -> X.Bytes:
  match n bs:
    case 0n bs:
      bs
    case 1n+p Con{_, r}:
      Slice.drop(p, r)
    case 1n+_ Nil{}:
      Nil{}

# the bytes of the items from the number i on, from the byte at on, which bs begins with, into t
def Slices(xs: List<&2, I.Item>, +i: U32, +at: U32, +bs: X.Bytes, t: Tr.Tree<Maybe<&2, X.Bytes>>) -> Tr.Tree<Maybe<&2, X.Bytes>>:
  match xs:
    case Nil{}:
      t
    case Con{I.Item{+a, _}, +r}:
      +from = Slice.drop(U32.to_nat(U32.sub(a, at)), bs)
      +sp = Slice.split(r, a, from)
      Slices(r, U32.add(i, 1), Items.next(r, 4294967295), Slice.tl(sp), Tr.Tree.add(~X.Bytes, t, i, Slice.hd(sp)))

# the texts, with those of the items of the file of the item i when they are not there yet: first: the number of its first item
def Texts.of(m: Maybe<&2, X.Bytes>, +i: U32, +first: U32, +xs: List<&2, I.Item>, +path: X.Bytes, +fs: Nm.Trie<X.Pack>, t: Tr.Tree<Maybe<&2, X.Bytes>>) -> Tr.Tree<Maybe<&2, X.Bytes>>:
  match m:
    case Some{_}:
      t
    case None{}:
      Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, fs), X.Pack.end{}), Nil{}), t)

# the item i of the file f, which it reaches now: the names that it writes are to reach next
def Walk.visit(+i: U32, r: Maybe<&2, Ref>, m: Maybe<&2, Scan>, w: Walk, +d: Decls(), +fs: Nm.Trie<X.Pack>) -> Walk:
  match r m w:
    case Some{Ref{_, _, _, +first}} Some{Scan{+path, +ns, +al, +xs, _}} Walk{seen, +texts, todo, edges}:
      +t = Texts.of(Tr.Tree.get(~X.Bytes, texts, i), i, first, xs, path, fs, texts)
      +ts = Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t, i), Nil{}), Nil{})
      +es = Ids.all(ts, ns, al, d, Nil{})
      Walk{seen, t, List.append(&2, U32, es, todo), Tr.Tree.add(~List<&2, U32>, edges, i, es)}
    case _ _ w:
      w

def Ref.file(r: Maybe<&2, Ref>, +files: Tr.Tree<Maybe<&2, Scan>>) -> Maybe<&2, Scan>:
  match r:
    case Some{Ref{f, _, _, _}}:
      Tr.Tree.get(~Scan, files, f)
    case None{}:
      None{}

# the item i, by the edges that the walk keeps for it, or else from its text
def Walk.step(m: Maybe<&2, List<&2, U32>>, +i: U32, w: Walk, +b: Known, +files: Tr.Tree<Maybe<&2, Scan>>, +fs: Nm.Trie<X.Pack>) -> Walk:
  match m w:
    case Some{es} Walk{seen, texts, todo, edges}:
      Walk{seen, texts, List.append(&2, U32, es, todo), edges}
    case None{} w:
      +r = Known.ref(b, i)
      Walk.visit(i, r, Ref.file(r, files), w, Known.decls(b), fs)

def Walk.at(met: Bool, +i: U32, w: Walk, +b: Known, +files: Tr.Tree<Maybe<&2, Scan>>, +fs: Nm.Trie<X.Pack>) -> Walk:
  match met w:
    case True{} w:
      w
    case False{} Walk{seen, texts, todo, +edges}:
      Walk.step(Tr.Tree.get(~List<&2, U32>, edges, i), i, Walk{Se.Keys.add(seen, i), texts, todo, edges}, b, files, fs)

# the walk w, when it has reached the items reached from those of its todo
def Walk.go(n: Nat, w: Walk, +b: Known, +files: Tr.Tree<Maybe<&2, Scan>>, +fs: Nm.Trie<X.Pack>) -> Walk:
  match n w:
    case 1n+p Walk{+seen, texts, Con{+i, rest}, edges}:
      Walk.go(p, Walk.at(Se.Keys.has(seen, i), i, Walk{seen, texts, rest, edges}, b, files, fs), b, files, fs)
    case _ w:
      w

def Range(n: Nat, +i: U32, more: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      more
    case 1n+p:
      Range(p, U32.add(i, 1), Con{i, more})

# The result
# ----------

def Only.if(keep: Bool, +at: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match keep:
    case True{}:
      Con{at, rest}
    case False{}:
      rest

# where each item of xs that is reached begins; i: the number of the first one
def Only.of(xs: List<&2, I.Item>, +i: U32, +seen: Se.Keys()) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{+at, _}, r}:
      Only.if(Se.Keys.has(seen, i), at, Only.of(r, U32.add(i, 1), seen))

def Only.all(xs: List<&2, I.Item>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{at, _}, r}:
      Con{at, Only.all(r)}

def Keep.items(is_base: Bool, xs: List<&2, I.Item>, +i: U32, +seen: Se.Keys()) -> List<&2, U32>:
  match is_base:
    case True{}:
      Only.all(xs)
    case False{}:
      Only.of(xs, i, seen)

def Keep.set(+path: X.Bytes, ats: List<&2, U32>, t: Nm.Trie<List<&2, U32>>) -> Nm.Trie<List<&2, U32>>:
  match ats:
    case Nil{}:
      t
    case _:
      Nm.Trie.set(List<&2, U32>, path, Some{ats}, t)

# where the items of each file that are reached begin, for the files with one; Base is kept whole. i: the number of the
# first item of the files fs
def Keep.of(fs: List<&2, Scan>, +i: U32, +seen: Se.Keys(), t: Nm.Trie<List<&2, U32>>) -> Nm.Trie<List<&2, U32>>:
  match fs:
    case Nil{}:
      t
    case Con{Scan{+path, _, _, +xs, _}, r}:
      Keep.of(r, U32.add(i, U32.from_nat(List.length(&2, I.Item, xs))), seen, Keep.set(path, Keep.items(Sd.Name.is_eq(path, X.Bytes.of("Base")), xs, i, seen), t))

# What a reach keeps
# ------------------

# for the files fs: their declarations and their items (b, files), and the edges of each item that a walk met
type Memo is Data:
  Memo{b: Known, files: Tr.Tree<Maybe<&2, Scan>>, fs: List<&2, Scan>, edges: Tr.Tree<Maybe<&2, List<&2, U32>>>}

# the memo of the files fs (Base first), with no edges yet
def Memo.of(+fs: List<&2, Scan>) -> Memo:
  Memo{Known.files(fs, 0, Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}}), Files.tab(fs, 0, Tr.Tree.none{}), fs, Tr.Tree.none{}}

def Memo.ok(m: Memo) -> Bool:
  match m:
    case Memo{b, _, _, _}:
      Known.ok(b)

# where the items that a request reaches begin, by file, and the memo after it
type Reached is Data:
  Reached{keep: Nm.Trie<List<&2, U32>>, m: Memo}

def Reached.of(w: Walk, +b: Known, +files: Tr.Tree<Maybe<&2, Scan>>, +fs: List<&2, Scan>) -> Reached:
  match w:
    case Walk{seen, _, _, edges}:
      Reached{Keep.of(fs, 0, seen, Nm.Trie.empty{}), Memo{b, files, fs, edges}}

# the items that the names roots of the file of the namespace of the first file need, from the memo m of the files
def Reach.with(m: Memo, +texts: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>) -> Reached:
  match m:
    case Memo{+b, +files, +fs, edges}:
      Reached.of(Walk.go(1000000000n, Walk{Se.Keys.empty(), Tr.Tree.none{}, Ids.of(roots, Known.decls(b), Nil{}), edges}, b, files, texts), b, files, fs)

def Reached.keep(r: Reached) -> Nm.Trie<List<&2, U32>>:
  match r:
    case Reached{keep, _}:
      keep

def Reached.m(r: Reached) -> Memo:
  match r:
    case Reached{_, m}:
      m

def Scan.count(s: Scan) -> U32:
  match s:
    case Scan{_, _, _, xs, _}:
      U32.from_nat(List.length(&2, I.Item, xs))

def Items.pick(c: Bool, xs: List<&2, I.Item>, ys: List<&2, I.Item>) -> List<&2, I.Item>:
  match c:
    case True{}:
      xs
    case False{}:
      ys

def Found.if(hit: Bool, +f: U32, +i: U32, +s: Scan, more: Unit -> Maybe<&2, Found>) -> Maybe<&2, Found>:
  match hit:
    case True{}:
      Some{Found{f, i, s}}
    case False{}:
      more(Unit{})

def Nat.if_add(c: Bool, n: Nat) -> Nat:
  match c:
    case True{}:
      1n+n
    case False{}:
      n

def Memo.if(c: Bool, yes: Unit -> Memo) -> Maybe<&2, Memo>:
  match c:
    case True{}:
      Some{yes(Unit{})}
    case False{}:
      None{}

# Edits
# -----

def Decl.is_eq(a: I.Decl, b: I.Decl) -> Bool:
  match a b:
    case I.Decl{k, True{}} I.Decl{j, True{}}:
      Sd.Name.is_eq(k, j)
    case I.Decl{k, False{}} I.Decl{j, False{}}:
      Sd.Name.is_eq(k, j)
    case _ _:
      False{}

def Decls.is_eq.go(a: List<&2, I.Decl>, b: List<&2, I.Decl>, ok: Bool) -> Bool:
  match a b ok:
    case _ _ False{}:
      False{}
    case Nil{} Nil{} True{}:
      True{}
    case Con{d, r} Con{e, q} True{}:
      Decls.is_eq.go(r, q, Decl.is_eq(d, e))
    case _ _ _:
      False{}

def Decls.is_eq(a: List<&2, I.Decl>, b: List<&2, I.Decl>) -> Bool:
  Decls.is_eq.go(a, b, True{})

def Items.same.go(xs: List<&2, I.Item>, ys: List<&2, I.Item>, ok: Bool) -> Bool:
  match xs ys ok:
    case _ _ False{}:
      False{}
    case Nil{} Nil{} True{}:
      True{}
    case Con{I.Item{_, ds}, r} Con{I.Item{_, es}, q} True{}:
      Items.same.go(r, q, Decls.is_eq(ds, es))
    case _ _ _:
      False{}

# whether the items xs and ys declare the same names, one item for one
def Items.same(xs: List<&2, I.Item>, ys: List<&2, I.Item>) -> Bool:
  Items.same.go(xs, ys, True{})

# where the file path is in the files fs from the number f on, whose items begin at the number i: its number, the number of
# its first item, and its scan
type Found is Data:
  Found{f: U32, i: U32, s: Scan}

def Scans.find(fs: List<&2, Scan>, +path: X.Bytes, +f: U32, +i: U32) -> Maybe<&2, Found>:
  match fs:
    case Nil{}:
      None{}
    case Con{+s, r}:
      Found.if(Sd.Name.is_eq(Scan.path(s), path), f, i, s, u => Scans.find(r, path, U32.add(f, 1), U32.add(i, Scan.count(s))))

def Scans.with(fs: List<&2, Scan>, +path: X.Bytes, +xs: List<&2, I.Item>) -> List<&2, Scan>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Scan{+p, ns, al, ys, end}, r}:
      Con{Scan{p, ns, al, Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}, Scans.with(r, path, xs)}

# the refs of the items xs of the file f, from the number i on, whose first one is first
def Refs.set(xs: List<&2, I.Item>, +f: U32, +i: U32, +first: U32, +end: U32, t: Tr.Tree<Maybe<&2, Ref>>) -> Tr.Tree<Maybe<&2, Ref>>:
  match xs:
    case Nil{}:
      t
    case Con{I.Item{+at, _}, +r}:
      Refs.set(r, f, U32.add(i, 1), first, end, Tr.Tree.add(~Ref, t, i, Ref{f, at, Items.next(r, end), first}))

# the edges, with none for the items from the number i on, n of them
def Edges.drop(n: Nat, +i: U32, t: Tr.Tree<Maybe<&2, List<&2, U32>>>) -> Tr.Tree<Maybe<&2, List<&2, U32>>>:
  match n:
    case 0n:
      t
    case 1n+p:
      Edges.drop(p, U32.add(i, 1), Tr.Tree.drop(~List<&2, U32>, t, i))

def Memo.at(m: Maybe<&2, Found>, +path: X.Bytes, +xs: List<&2, I.Item>, b: Known, files: Tr.Tree<Maybe<&2, Scan>>, fs: List<&2, Scan>, edges: Tr.Tree<Maybe<&2, List<&2, U32>>>) -> Maybe<&2, Memo>:
  match m b:
    case Some{Found{+f, +i, Scan{_, ns, al, ys, +end}}} Known{decls, refs, n, True{}}:
      Memo.if(Items.same(ys, xs), u => Memo{Known{decls, Refs.set(xs, f, i, i, end, refs), n, True{}}, Tr.Tree.add(~Scan, files, f, Scan{path, ns, al, xs, end}),
        Scans.with(fs, path, xs), Edges.drop(List.length(&2, I.Item, xs), i, edges)})
    case _ _:
      None{}

# how many times the file path is in the files fs, after n
def Scans.hits(fs: List<&2, Scan>, +path: X.Bytes, n: Nat) -> Nat:
  match fs:
    case Nil{}:
      n
    case Con{s, r}:
      Scans.hits(r, path, Nat.if_add(Sd.Name.is_eq(Scan.path(s), path), n))

# only when the walk scans the file once: one that it scans twice has two places
def Memo.once(c: Bool, yes: Unit -> Maybe<&2, Memo>) -> Maybe<&2, Memo>:
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      None{}

# the memo m after the file path has the items xs and the same imports: when they declare what they did, only the places of
# its items and their edges change
def Memo.edit(m: Memo, +path: X.Bytes, +xs: List<&2, I.Item>) -> Maybe<&2, Memo>:
  match m:
    case Memo{b, files, +fs, edges}:
      Memo.once(Nat.is_eq(Scans.hits(fs, path, 0n), 1n), u => Memo.at(Scans.find(fs, path, 0, 0), path, xs, b, files, fs, edges))

def Walk.edges(w: Walk, +i: U32) -> List<&2, U32>:
  match w:
    case Walk{_, _, _, edges}:
      Maybe.default(&2, List<&2, U32>, Tr.Tree.get(~List<&2, U32>, edges, i), Nil{})

# the edges of the item i that a walk finds, from the memo m of the files
def Edges.of(m: Memo, +texts: Nm.Trie<X.Pack>, +i: U32) -> List<&2, U32>:
  match m:
    case Memo{+b, +files, _, _}:
      +r = Known.ref(b, i)
      Walk.edges(Walk.visit(i, r, Ref.file(r, files), Walk{Se.Keys.empty(), Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, Known.decls(b), texts), i)

# the items of the files fs (Base first) that the names roots of the file of the namespace of the first one need
def Reach.of(+fs: List<&2, Scan>, +texts: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>) -> Nm.Trie<List<&2, U32>>:
  Reached.keep(Reach.with(Memo.of(fs), texts, roots))

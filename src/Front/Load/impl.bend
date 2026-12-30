import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Parse/state.bend as S
import ../Parse/impl.bend as P
import ./index.bend as I
import ./reach.bend as R
import ../../Shared/tree.bend as Tr
import ../../Shared/ctrl.bend as Ct

# Files
# =====
#
# The input of the front end is a bundle: the files of a program one after the other, the entry first. A
# file is its path and its text, and before each of them are 4 bytes, the lowest first, that say how long
# it is. A path is absolute, and the one of Base is "Base". A bundle for a module also has the host file
# (../Host/impl.bend), which is read right after Base, then ../Host/float.bend if the program may use F32, ../Host/atomic.bend
# if it may use Array.atomic, and the files that these import. The path of each of them is the one from our src/.

# Paths
# -----

def Segs() -> Data:
  List<&2, X.Bytes>

def Segs.push(b: Word(8n), +ks: Segs) -> Segs:
  match ks:
    case Nil{}:
      [[b]]
    case Con{k, r}:
      Con{Con{b, k}, r}

def Segs.cut(hit: Bool, b: Word(8n), +ks: Segs) -> Segs:
  match hit:
    case True{}:
      Con{Nil{}, ks}
    case False{}:
      Segs.push(b, ks)

# the parts of k between the bytes c
def Bytes.parts(k: X.Bytes, +c: U32) -> Segs:
  match k:
    case Nil{}:
      [[]]
    case Con{+b, r}:
      Segs.cut(U32.is_eq(Sd.Byte.to_u32(b), c), b, Bytes.parts(r, c))

def Path.parts(k: X.Bytes) -> Segs:
  Bytes.parts(k, 47)

def Path.join(ks: Segs) -> X.Bytes:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, Nil{}}:
      k
    case Con{k, r}:
      X.Bytes.cat(k, Con{Sd.Byte.from_u32(47), Path.join(r)})

def Seg.is_up(k: X.Bytes) -> Bool:
  match k:
    case Con{b0, Con{b1, Nil{}}}:
      Bool.and(U32.is_eq(Sd.Byte.to_u32(b0), 46), U32.is_eq(Sd.Byte.to_u32(b1), 46))
    case _:
      False{}

def Seg.is_here(k: X.Bytes) -> Bool:
  match k:
    case Con{b0, Nil{}}:
      U32.is_eq(Sd.Byte.to_u32(b0), 46)
    case _:
      False{}

def Code.is_word(+c: U32) -> Bool:
  Bool.or(X.Code.is_head(c), Bool.or(X.Code.is_digit(c), U32.is_eq(c, 45)))

def Seg.all_word.go(k: X.Bytes, ok: Bool) -> Bool:
  match k ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{b, r} True{}:
      Seg.all_word.go(r, Code.is_word(Sd.Byte.to_u32(b)))

def Seg.all_word(k: X.Bytes) -> Bool:
  Seg.all_word.go(k, True{})

# whether k is a plain name: a letter or _, then letters, digits, _ and -
def Seg.is_plain(k: X.Bytes) -> Bool:
  match k:
    case Nil{}:
      False{}
    case Con{b, r}:
      Seg.all_word.go(r, X.Code.is_head(Sd.Byte.to_u32(b)))

def Segs.all_plain.go(ks: Segs, ok: Bool) -> Bool:
  match ks ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{k, r} True{}:
      Segs.all_plain.go(r, Seg.is_plain(k))

def Segs.all_plain(ks: Segs) -> Bool:
  Segs.all_plain.go(ks, True{})

def Segs.is_ok.go(ks: Segs, is_up: Bool, +k: X.Bytes) -> Bool:
  match ks is_up:
    case Nil{} True{}:
      False{}
    case Con{+k2, r} True{}:
      Segs.is_ok.go(r, Seg.is_up(k2), k2)
    case r False{}:
      Segs.all_plain.go(r, Seg.is_plain(k))

# whether ks is some "..", if up, and then one plain name or more
def Segs.is_ok(ks: Segs, up: Bool) -> Bool:
  match ks up:
    case Nil{} _:
      False{}
    case Con{+k, r} True{}:
      Segs.is_ok.go(r, Seg.is_up(k), k)
    case Con{k, r} False{}:
      Segs.all_plain.go(r, Seg.is_plain(k))

def Segs.start.if(here: Bool, k: X.Bytes, r: Segs) -> Segs:
  match here:
    case True{}:
      r
    case False{}:
      Con{k, r}

# the parts of a path that an import writes: a first "." is dropped
def Segs.start(ks: Segs) -> Segs:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, r}:
      Segs.start.if(Seg.is_here(k), k, r)

# whether ks is a path that an import can name
def Segs.is_path(ks: Segs) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{Nil{}, r}:
      Segs.is_ok(r, False{})
    case Con{k, r}:
      Segs.is_ok(Con{k, r}, True{})

def Segs.climb(up: Bool, k: X.Bytes, +dir: Segs) -> Segs:
  match up:
    case True{}:
      List.tail(&2, X.Bytes, dir)
    case False{}:
      Con{k, dir}

# the path ks from the folder dir, whose last part is the first one here
def Segs.from(ks: Segs, dir: Segs) -> Segs:
  match ks:
    case Nil{}:
      List.reverse(&2, X.Bytes, dir)
    case Con{+k, r}:
      Segs.from(r, Segs.climb(Seg.is_up(k), k, dir))

def Segs.resolve(ks: Segs, dir: Segs) -> Segs:
  match ks:
    case Con{Nil{}, r}:
      Con{Nil{}, r}
    case ks:
      Segs.from(ks, dir)

def Segs.ups(dir: Segs, ks: Segs) -> Segs:
  match dir:
    case Nil{}:
      ks
    case Con{_, r}:
      Con{X.Bytes.of(".."), Segs.ups(r, ks)}

def Segs.if(c: Bool, yes: Unit -> Segs, no: Unit -> Segs) -> Segs:
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

# the path to ks from the folder dir, whose first part is the first one here
def Segs.relative(dir: Segs, ks: Segs) -> Segs:
  match dir ks:
    case Con{+d, +r} Con{+k, +s}:
      Segs.if(Sd.Name.is_eq(d, k), u => Segs.relative(r, s), u => Segs.ups(Con{d, r}, Con{k, s}))
    case dir ks:
      Segs.ups(dir, ks)

# the folder of a file, with its last part first
def Path.dir(k: X.Bytes) -> Segs:
  List.tail(&2, X.Bytes, List.reverse(&2, X.Bytes, Path.parts(k)))

# k without its last 5 bytes
def Bytes.stem(+k: X.Bytes) -> X.Bytes:
  List.take(&2, Word(8n), k, Nat.sub(List.length(&2, Word(8n), k), 5n))

# Imports
# -------

type Import is Data:
  Import.base{}
  Import.file{path: X.Bytes, name: X.Bytes}
  Import.bad{}

# a line of the head of a file
type Line is Data:
  # it has nothing, or a comment
  Line.none{}
  Line.import{i: Import}
  # the head is over
  Line.end{}

def Import.alias(hit: Bool, path: X.Bytes, name: X.Bytes) -> Import:
  match hit:
    case True{}:
      Import.file{path, name}
    case False{}:
      Import.bad{}

# the name at the start of k, which a comment may follow
def Import.name(path: X.Bytes, +k: X.Bytes) -> Import:
  +n = X.Bytes.name(k)
  +r = X.Bytes.peek(List.drop(&2, Word(8n), k, List.length(&2, Word(8n), n)))
  Import.alias(Bool.and(Bool.and(X.Code.is_head(X.Bytes.peek(n)), Bool.or(U32.is_eq(r, 35), U32.is_eq(r, X.Code.end))),
    Maybe.is_none(&2, Sigma<&2, &2, X.Bytes, _ => X.Bytes>, X.Bytes.split(n, 46))), path, n)

def Import.base_if(is_base: Bool) -> Import:
  match is_base:
    case True{}:
      Import.base{}
    case False{}:
      Import.bad{}

def Import.as_if(has: Bool, path: X.Bytes, a: X.Bytes) -> Import:
  match has:
    case True{}:
      Import.name(path, a)
    case False{}:
      Import.bad{}

# the import that the words of a line after its first one write. No word starts with #
def Import.of(ws: Segs) -> Import:
  match ws:
    case Con{k, Nil{}}:
      Import.base_if(Sd.Name.is_eq(k, X.Bytes.of("Base")))
    case Con{k, Con{as_, Con{a, Nil{}}}}:
      Import.as_if(Sd.Name.is_eq(as_, X.Bytes.of("as")), k, a)
    case _:
      Import.bad{}

def Words.push(space: Bool, +b: Word(8n), +ws: Segs) -> Segs:
  match space:
    case True{}:
      Con{Nil{}, ws}
    case False{}:
      Segs.push(b, ws)

# the parts of a line between single spaces
def Line.parts(k: X.Bytes) -> Segs:
  match k:
    case Nil{}:
      [[]]
    case Con{+b, r}:
      Words.push(X.Code.is_space(Sd.Byte.to_u32(b)), b, Line.parts(r))

# the parts that are words, up to a comment
def Words.clean(ks: Segs) -> Segs:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Nil{}, r}:
      Words.clean(r)
    case Con{Con{+b, k}, r}:
      Ct.If(~Segs, U32.is_eq(Sd.Byte.to_u32(b), 35), u => Nil{}, u => Con{Con{b, k}, Words.clean(r)})

def Line.of_if(hit: Bool, ws: Segs) -> Line:
  match hit:
    case True{}:
      Line.import{Import.of(ws)}
    case False{}:
      Line.end{}

def Line.of(ws: Segs) -> Line:
  match ws:
    case Nil{}:
      Line.none{}
    case Con{k, r}:
      Line.of_if(Sd.Name.is_eq(k, X.Bytes.of(X.Text.import())), r)

# the bytes up to the end of the line
def Bytes.line(bs: X.Bytes) -> X.Bytes:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, r}:
      X.Bytes.name.if(Bool.not(U32.is_eq(Sd.Byte.to_u32(b), 10)), u => Con{b, Bytes.line(r)})

# an import, and where it is
type Item is Data:
  Item{i: Import, at: U32}

type Head is Data:
  # c: the text after the imports
  # ok: the text of no import line goes past the end of the file
  Head{ims: List<&2, Item>, c: X.Cur, ok: Bool}

def Head.push(i: Item, h: Head) -> Head:
  match h:
    case Head{ims, c, ok}:
      Head{Con{i, ims}, c, ok}

def Head.if(c: Bool, yes: Unit -> Head, no: Unit -> Head) -> Head:
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

type HeadJob is Data:
  HeadJob.line{}
  HeadJob.of{l: Line, n: Nat}

# the imports from the line at c on, in a file of end bytes. old: the text after the last import
def Head.read(n: Nat, j: HeadJob, +c: X.Cur, +old: X.Cur, +end: U32) -> Head:
  match n j:
    case 0n _:
      Head{Nil{}, old, True{}}
    case 1n+p HeadJob.line{}:
      +l = Bytes.line(X.Cur.bs(c))
      +m : Nat = 1n+List.length(&2, Word(8n), l)
      Head.if(Bool.or(U32.is_eq(X.Cur.peek(c), X.Code.end), U32.is_ge(X.Cur.at(c), end)), u => Head{Nil{}, old, True{}},
        u => Head.if(U32.is_gt(U32.add(X.Cur.at(c), U32.from_nat(m)), end), u => Head{Nil{}, old, False{}},
          u => Head.read(p, HeadJob.of{Line.of(Words.clean(Line.parts(l))), m}, c, old, end)))
    case 1n+p HeadJob.of{Line.none{}, m}:
      Head.read(p, HeadJob.line{}, X.Cur.move(m, c), old, end)
    case 1n+p HeadJob.of{Line.import{i}, m}:
      +d = X.Cur.move(m, c)
      Head.push(Item{i, X.Cur.at(c)}, Head.read(p, HeadJob.line{}, d, d, end))
    case 1n+_ HeadJob.of{Line.end{}, _}:
      Head{Nil{}, old, True{}}

# The index of a file
# -------------------

def Items.at(xs: List<&2, I.Item>, +d: U32) -> List<&2, I.Item>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{at, ds}, r}:
      Con{I.Item{U32.add(at, d), ds}, Items.at(r, d)}

# the items of the text at c, where each begins in its file
def Cur.items(+c: X.Cur) -> List<&2, I.Item>:
  Items.at(I.Index.of(X.Cur.bs(c)), X.Cur.at(c))

# the imports of a file and its items
type Fix is Data:
  Fix{ims: List<&2, Item>, xs: List<&2, I.Item>}

def Head.fix(h: Head) -> Fix:
  match h:
    case Head{ims, c, _}:
      Fix{ims, Cur.items(c)}

# the index of the file of the bytes bs
def Fix.of(bs: X.Bytes) -> Fix:
  +c = X.Cur.first(bs)
  Head.fix(Head.read(1000000000n, HeadJob.line{}, c, c, 4294967295))

def Fix.with(ims: List<&2, Item>, +at: U32, m: Maybe<&2, List<&2, I.Item>>) -> Maybe<&2, Fix>:
  match m:
    case Some{xs}:
      Some{Fix{ims, Items.at(xs, at)}}
    case None{}:
      None{}

def Head.fix.to(h: Head, +end: U32) -> Maybe<&2, Fix>:
  match h:
    case Head{ims, +c, True{}}:
      Fix.with(ims, X.Cur.at(c), I.Index.to(X.Cur.bs(c), U32.sub(end, X.Cur.at(c))))
    case Head{_, _, False{}}:
      None{}

# the index of the file of the first end bytes of bs, which go on with others; none when its last line has no end
def Fix.to(bs: X.Bytes, +end: U32) -> Maybe<&2, Fix>:
  +c = X.Cur.first(bs)
  Head.fix.to(Head.read(1000000000n, HeadJob.line{}, c, c, end), end)

# A file waits packed: only one that is open has its bytes as a list.

# a part, packed, the index of its text when it is asked for, and what follows
type Slice is Data:
  Slice{p: X.Pack, fix: Maybe<&2, Fix>, bs: X.Bytes}

def Fix.or(m: Maybe<&2, Fix>, +p: X.Pack) -> Fix:
  match m:
    case Some{x}:
      x
    case None{}:
      Fix.of(X.Pack.bytes(p, Nil{}))

def Slice.of(c: X.Cut, m: Maybe<&2, Fix>) -> Slice:
  match c:
    case X.Cut{+p, bs}:
      Slice{p, Some{Fix.or(m, p)}, bs}

def Slice.cut(c: X.Cut) -> Slice:
  match c:
    case X.Cut{p, bs}:
      Slice{p, None{}, bs}

def Part.of(ix: Bool, +n: U32, +bs: X.Bytes) -> Slice:
  match ix:
    case True{}:
      Slice.of(X.Pack.read(n, bs), Fix.to(bs, n))
    case False{}:
      Slice.cut(X.Pack.read(n, bs))

# a part with its size before it, and what follows; with the index of its text when ix, read from the bytes before they
# are packed
def Part.read(ix: Bool, bs: X.Bytes) -> Slice:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, r}}}}:
      Part.of(ix, X.Bytes.four(a, b, c, d), r)
    case _:
      Slice{X.Pack.end{}, None{}, Nil{}}

# the files, packed, and the index of each that is kept
type Files is Data:
  Files{first: X.Bytes, all: Nm.Trie<X.Pack>, fixes: Nm.Trie<Fix>}

def Fix.if(m: Maybe<&2, Fix>, +path: X.Bytes, t: Nm.Trie<Fix>) -> Nm.Trie<Fix>:
  match m:
    case Some{x}:
      Nm.Trie.set(Fix, path, Some{x}, t)
    case None{}:
      t

def Files.first(+k: X.Bytes, old: X.Bytes) -> X.Bytes:
  match old:
    case Nil{}:
      k
    case old:
      old

# what Files.read reads next
type Part is Data:
  Part.path{bs: X.Bytes}
  Part.text{path: Slice}
  Part.done{path: X.Bytes, text: Slice}

# the files of a bundle, with the index of each when ix. first: the path of the first one
def Files.read(n: Nat, j: Part, +ix: Bool, first: X.Bytes, all: Nm.Trie<X.Pack>, fixes: Nm.Trie<Fix>) -> Files:
  match n j:
    case 0n _:
      Files{first, all, fixes}
    case 1n+_ Part.path{Nil{}}:
      Files{first, all, fixes}
    case 1n+p Part.path{bs}:
      Files.read(p, Part.text{Part.read(False{}, bs)}, ix, first, all, fixes)
    case 1n+p Part.text{Slice{path, _, bs}}:
      Files.read(p, Part.done{X.Pack.bytes(path, Nil{}), Part.read(ix, bs)}, ix, first, all, fixes)
    case 1n+p Part.done{+path, Slice{text, m, bs}}:
      Files.read(p, Part.path{bs}, ix, Files.first(path, first), Nm.Trie.set(X.Pack, path, Some{text}, all), Fix.if(m, path, fixes))

# Loading
# =======

# the names of the host file that the new main of a program needs: Live.done, Live.Main and Live.Next
type Hooks is Data:
  Hooks{done: U32, T: U32, next: U32}

# a step of the walk over the files: the index of a file, or the start or the end of the host files
type Step is Data:
  Step.file{s: R.Scan}
  Step.host{}
  Step.hosted{}

# what a walk over the files does with each: parse it all (none), or only index it (collect: the steps so far, the last
# one first, and the indexes that are kept, by file)
type Ix is Data:
  Ix.none{}
  Ix.collect{fs: List<&2, Step>, fixes: Nm.Trie<Fix>}

def Ix.push(ix: Ix, s: Step) -> Ix:
  match ix:
    case Ix.none{}:
      Ix.none{}
    case Ix.collect{fs, fixes}:
      Ix.collect{Con{s, fs}, fixes}

# w: the names and the book so far; seen: the files that are read (True), or whose imports are read now; hooks: those
# of the host file, once it is read
type Load is Data:
  Load{w: S.World, seen: Nm.Trie<Bool>, fs: Nm.Trie<X.Pack>, top: Segs, hooks: Maybe<&2, Hooks>, ix: Ix}

type Res is Data:
  Res.ok{l: Load}
  # what is wrong at the byte at of the file path
  Res.bad{path: X.Bytes, at: U32, why: X.Bytes}

def Res.then(r: Res, f: Load -> Res) -> Res:
  match r:
    case Res.ok{l}:
      f(l)
    case Res.bad{path, at, why}:
      Res.bad{path, at, why}

def Load.world(l: Load) -> S.World:
  match l:
    case Load{w, _, _, _, _, _}:
      w

def Load.seen(l: Load, path: X.Bytes) -> Maybe<&2, Bool>:
  match l:
    case Load{_, seen, _, _, _, _}:
      Nm.Trie.get(Bool, path, seen)

def Load.text(l: Load, path: X.Bytes) -> Maybe<&2, X.Pack>:
  match l:
    case Load{_, _, fs, _, _, _}:
      Nm.Trie.get(X.Pack, path, fs)

def Load.mark(l: Load, path: X.Bytes, done: Bool) -> Load:
  match l:
    case Load{w, seen, fs, top, hooks, ix}:
      Load{w, Nm.Trie.set(Bool, path, Some{done}, seen), fs, top, hooks, ix}

def Load.with(l: Load, w: S.World) -> Load:
  match l:
    case Load{_, seen, fs, top, hooks, ix}:
      Load{w, seen, fs, top, hooks, ix}

def Load.top(l: Load) -> Segs:
  match l:
    case Load{_, _, _, top, _, _}:
      top

def World.at(w: S.World, own: X.Bytes, al: List<&2, S.Alias>) -> S.World:
  match w:
    case S.World{ns, bk, _, _, over, _}:
      S.World{ns, bk, own, al, over, Tr.Tree.none{}}

def Tld.base(t: T.Tld) -> T.Tld:
  match t:
    case T.Dat{n, g, A, cs, _, at}:
      T.Dat{n, g, A, cs, True{}, at}
    case T.Def{n, x, ks, A, v, u, f, _, at, m}:
      T.Def{n, x, ks, A, v, u, f, True{}, at, m}

def Book.base_at(+b: T.Book, k: U32, t: Maybe<&2, T.Tld>) -> T.Book:
  match t:
    case None{}:
      b
    case Some{t}:
      T.Book.put(b, k, Tld.base(t))

# the first n declarations of ks are Base's
def Book.base(ks: +List<U32>, n: Nat, +b: T.Book) -> T.Book:
  match ks n:
    case Con{+k, r} 1n+p:
      Book.base(r, p, Book.base_at(b, k, T.Book.tld(b, k)))
    case _ _:
      b

def Book.count(b: T.Book) -> U32:
  match b:
    case T.Book{_, _, _, n}:
      n

def Book.order(b: T.Book) -> +List<U32>:
  match b:
    case T.Book{_, _, o, _}:
      o

def World.base(is_base: Bool, +old: S.World, +w: S.World) -> S.World:
  match is_base:
    case False{}:
      w
    case True{}:
      +b = S.World.book(w)
      S.World.rebook(w, Book.base(Book.order(b), U32.to_nat(U32.sub(Book.count(b), Book.count(S.World.book(old)))), b))

# The host files
# --------------

def Path.is_base(+path: X.Bytes) -> Bool:
  Sd.Name.is_eq(path, X.Bytes.of("Base"))

def Path.host() -> X.Bytes:
  X.Bytes.of("Front/Host/impl.bend")

def Path.hosts() -> List<&2, X.Bytes>:
  [Path.host, X.Bytes.of("Front/Host/float.bend"), X.Bytes.of("Front/Host/atomic.bend")]

def World.over(w: S.World, over: Bool) -> S.World:
  match w:
    case S.World{ns, bk, own, al, _, qm}:
      S.World{ns, bk, own, al, over, qm}

def Names.retext.at(i: Maybe<&2, U32>, t: X.Bytes, ns: X.Names) -> X.Names:
  match i ns:
    case Some{i} X.Names{ids, txs, ks, n}:
      X.Names{ids, Tr.Tree.add(~X.Bytes, txs, i, t), ks, n}
    case None{} ns:
      ns

# the number of k has the text t now
def Names.retext(+ns: X.Names, k: X.Bytes, t: X.Bytes) -> X.Names:
  Names.retext.at(X.Names.find(ns, k), t, ns)

# a new number for the text k. The number i, which had it, has the text t now
def Names.take(ns: X.Names, i: U32, +k: X.Bytes, t: X.Bytes) -> X.Names & U32:
  match ns:
    case X.Names{ids, txs, ks, +n}:
      (X.Names{Nm.Trie.set(U32, k, Some{n}, ids), Tr.Tree.add(~X.Bytes, Tr.Tree.add(~X.Bytes, txs, i, t), n, k), ks, U32.add(n, 1)}, n)

# the constructors of Live go out without "Live."
def Names.bare(ks: +List<String>, +ns: X.Names) -> X.Names:
  match ks:
    case Nil{}:
      ns
    case Con{+k, r}:
      Names.bare(r, Names.retext(ns, X.Bytes.cat(X.Bytes.of("Live."), X.Bytes.of(k)), X.Bytes.of(k)))

# the names new, where only those of old are known
def Names.known(old: X.Names, new: X.Names) -> X.Names:
  match old new:
    case X.Names{ids, _, _, _} X.Names{_, txs, ks, n}:
      X.Names{ids, txs, ks, n}

def Hooks.of(done: Maybe<&2, U32>, T: Maybe<&2, U32>, next: Maybe<&2, U32>) -> Maybe<&2, Hooks>:
  match done T next:
    case Some{done} Some{T} Some{next}:
      Some{Hooks{done, T, next}}
    case _ _ _:
      None{}

# l, which reads the host files next: a path from src/ is one from the folder of the program
def Load.hosting(l: Load) -> Load:
  match l:
    case Load{w, seen, fs, _, hooks, ix}:
      Load{World.over(w, True{}), seen, fs, Nil{}, hooks, Ix.push(ix, Step.host{})}

# l, with what the host files and their imports add to the book in m. Their names go, but for the hooks, and the program
# can import the same files again, as its own
def Load.hosted(l: Load, m: Load) -> Load:
  match l m:
    case Load{old, seen, _, top, _, _} Load{+w, _, fs, _, _, ix}:
      +ns = S.World.names(w)
      Load{S.World.rename(World.over(w, False{}), Names.known(S.World.names(old), Names.bare(["Do", "Nil", "Con"], ns))),
        Nm.Trie.set(Bool, Path.host, Some{True{}}, seen), fs, top,
        Hooks.of(X.Names.find(ns, X.Bytes.of("Live.done")), X.Names.find(ns, X.Bytes.of("Live.Main")), X.Names.find(ns, X.Bytes.of("Live.Next"))),
        Ix.push(ix, Step.hosted{})}

type Look is Data:
  Look.at{t: T.Term}
  # the def k, and what the book says of it
  Look.def{k: U32, t: Maybe<&2, T.Tld>}

# whether the type at j is an IO: its head is Base's IO, or a def that stands for one
def Type.is_io.go(n: Nat, found: Bool, j: Look, +b: T.Book) -> Bool:
  match n found j:
    case _ True{} _:
      True{}
    case 1n+p False{} Look.at{T.Ann{x, _}}:
      Type.is_io.go(p, False{}, Look.at{x}, b)
    case 1n+p False{} Look.at{T.At{x, _}}:
      Type.is_io.go(p, False{}, Look.at{x}, b)
    case 1n+p False{} Look.at{T.Ap{f, _}}:
      Type.is_io.go(p, False{}, Look.at{f}, b)
    case 1n+p False{} Look.at{T.Lam{_, _, _, f}}:
      Type.is_io.go(p, False{}, Look.at{f}, b)
    case 1n+p False{} Look.at{T.Ref{+k}}:
      Type.is_io.go(p, False{}, Look.def{k, T.Book.tld(b, k)}, b)
    case 1n+p False{} Look.def{k, Some{T.Def{_, _, _, _, Some{v}, _, _, _, _, _}}}:
      Type.is_io.go(p, U32.is_eq(k, X.K.IO), Look.at{v}, b)
    case _ _ _:
      False{}

def Type.is_io(n: Nat, j: Look, +b: T.Book) -> Bool:
  Type.is_io.go(n, False{}, j, b)

def Main.is_io(t: Maybe<&2, T.Tld>, b: T.Book) -> Bool:
  match t:
    case Some{T.Def{0n, _, _, A, Some{_}, _, _, _, _, _}}:
      Type.is_io(1000000n, Look.at{A}, b)
    case _:
      False{}

# a new def main (../Host/impl.bend) for the def k, which was main and is an IO
def World.main(+w: S.World, r: X.Names & U32, k: U32, h: Hooks) -> S.World:
  (ns, i) = r
  Hooks{done, T, next} = h
  S.World.rebook(S.World.rename(w, ns), P.Book.end(S.World.book(w), i, T.Def{0n, 0n, Nil{}, T.Ref{T}, Some{T.Lam{Bk.Quan.Q1{}, 0, T.Nul{},
    T.Term.apps(T.Term.args2(T.Adt{X.K.Unit, T.End{}, Nil{}}, T.Ctr{next, T.Arg{T.Lam{Bk.Quan.Q1{}, 1, T.Nul{}, T.Ref{done}}, T.End{}}}), T.Ref{k})}}, False{}, False{}, False{}, 0, None{}}))

def World.main_if(io: Bool, +w: S.World, +k: U32, h: Hooks) -> S.World:
  match io:
    case False{}:
      w
    case True{}:
      World.main(w, Names.take(S.World.names(w), k, X.Bytes.of("main"), X.Bytes.of("main.io")), k, h)

def World.hooked(+w: S.World, h: Maybe<&2, Hooks>, k: Maybe<&2, U32>) -> S.World:
  match h k:
    case Some{h} Some{+k}:
      World.main_if(Main.is_io(T.Book.tld(S.World.book(w), k), S.World.book(w)), w, k, h)
    case _ _:
      w

# the names and the book of the program. When its main is an IO, the main of the book is a session
def Load.program(l: Load) -> S.World:
  match l:
    case Load{+w, _, _, _, hooks, _}:
      World.hooked(w, hooks, X.Names.find(S.World.names(w), X.Bytes.of("main")))

def Load.parsed(r: S.Out<Unit>, +path: X.Bytes, +l: Load) -> Res:
  match r:
    case S.Bad{at, why}:
      Res.bad{path, at, X.Bytes.of(why)}
    case S.Got{s, _}:
      Res.ok{Load.mark(Load.with(l, World.base(Bool.or(Path.is_base(path), S.World.over(Load.world(l))), Load.world(l), S.State.world(s))), path, True{})}

def Alias.fresh(al: List<&2, S.Alias>, k: X.Bytes) -> Bool:
  Maybe.is_none(&2, X.Bytes, S.Alias.find(al, k))

def Res.if(c: Bool, no: Unit -> Res, yes: Unit -> Res) -> Res:
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

# the text of a file after its imports, or its items, from its index
type Body is Data:
  Body.cur{c: X.Cur}
  Body.ix{xs: List<&2, I.Item>}

type Job is Data:
  # the file path, whose names are in the namespace ns
  Job.file{path: X.Bytes, ns: X.Bytes}
  Job.open{path: X.Bytes, ns: X.Bytes, seen: Maybe<&2, Bool>, text: Maybe<&2, X.Pack>}
  # the host file, when there is one and it is not read
  Job.host{seen: Maybe<&2, Bool>, text: Maybe<&2, X.Pack>}
  # those of the host files ks that there are
  Job.hosts{ks: List<&2, X.Bytes>}
  # its imports is, then its text c. al: the aliases of the imports before
  Job.head{path: X.Bytes, ns: X.Bytes, ims: List<&2, Item>, al: List<&2, S.Alias>, c: Body}
  # the import of the file ks as a
  Job.import{path: X.Bytes, ns: X.Bytes, ims: List<&2, Item>, al: List<&2, S.Alias>, c: Body, at: U32, a: X.Bytes, ks: Segs, ok: Bool}

def Job.of.head(path: X.Bytes, ns: X.Bytes, h: Head) -> Job:
  match h:
    case Head{ims, c, _}:
      Job.head{path, ns, ims, Nil{}, Body.cur{c}}

def Job.of.text(path: X.Bytes, ns: X.Bytes, text: X.Pack) -> Job:
  +c = X.Cur.first(X.Pack.bytes(text, Nil{}))
  Job.of.head(path, ns, Head.read(1000000000n, HeadJob.line{}, c, c, 4294967295))

def Job.of.fix(m: Maybe<&2, Fix>, path: X.Bytes, ns: X.Bytes, text: X.Pack) -> Job:
  match m:
    case Some{Fix{ims, xs}}:
      Job.head{path, ns, ims, Nil{}, Body.ix{xs}}
    case None{}:
      Job.of.text(path, ns, text)

# the file path in the namespace ns, of the text text: from its index, when a walk of the index keeps it, or else open
def Job.of(ix: Ix, +path: X.Bytes, ns: X.Bytes, text: X.Pack) -> Job:
  match ix:
    case Ix.collect{_, fixes}:
      Job.of.fix(Nm.Trie.get(Fix, path, fixes), path, ns, text)
    case Ix.none{}:
      Job.of.text(path, ns, text)

def Load.ix(l: Load) -> Ix:
  match l:
    case Load{_, _, _, _, _, ix}:
      ix

def Load.with_ix(l: Load, ix: Ix) -> Load:
  match l:
    case Load{w, seen, fs, top, hooks, _}:
      Load{w, seen, fs, top, hooks, ix}

def Body.items(b: Body) -> List<&2, I.Item>:
  match b:
    case Body.cur{c}:
      Cur.items(c)
    case Body.ix{xs}:
      xs

# the file path, of the namespace ns and the aliases al, whose text after its imports is b: parsed whole, or indexed
def Load.file(ix: Ix, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, S.Alias>, b: Body, +l: Load) -> Res:
  match ix b:
    case Ix.none{} Body.cur{c}:
      Load.parsed(P.File.parse(c, World.at(Load.world(l), ns, al)), path, l)
    case Ix.none{} Body.ix{_}:
      Res.bad{path, 0, X.Bytes.of("the text of the file")}
    case Ix.collect{fs, fixes} b:
      Res.ok{Load.mark(Load.with_ix(l, Ix.collect{Con{Step.file{R.Scan{path, ns, al, Body.items(b), 4294967295}}, fs}, fixes}), path, True{})}

def Load.go(n: Nat, j: Job, +l: Load) -> Res:
  match n j:
    case 0n _:
      Res.bad{Nil{}, 0, X.Bytes.of("fewer files")}
    case 1n+p Job.file{+path, ns}:
      Load.go(p, Job.open{path, ns, Load.seen(l, path), Load.text(l, path)}, l)
    case 1n+_ Job.open{_, _, Some{True{}}, _}:
      Res.ok{l}
    case 1n+_ Job.open{path, _, Some{False{}}, _}:
      Res.bad{path, 0, X.Bytes.of("no import cycle")}
    case 1n+_ Job.open{path, _, None{}, None{}}:
      Res.bad{path, 0, X.Bytes.of("a file (it does not exist)")}
    case 1n+p Job.open{+path, ns, None{}, Some{text}}:
      Load.go(p, Job.of(Load.ix(l), path, ns, text), Load.mark(l, path, False{}))
    case 1n++p Job.host{None{}, Some{_}}:
      Res.then(Load.go(p, Job.hosts{Path.hosts}, Load.hosting(l)), m => Res.ok{Load.hosted(l, m)})
    case 1n+_ Job.host{_, _}:
      Res.ok{l}
    case 1n+_ Job.hosts{Nil{}}:
      Res.ok{l}
    case 1n++p Job.hosts{Con{+k, +ks}}:
      Res.then(Res.if(Maybe.is_some(&2, X.Pack, Load.text(l, k)), u => Res.ok{l}, u => Load.go(p, Job.file{k, Nil{}}, l)),
        m => Load.go(p, Job.hosts{ks}, m))
    case 1n+_ Job.head{+path, +ns, Nil{}, +al, +c}:
      Load.file(Load.ix(l), path, ns, al, c, l)
    case 1n+_ Job.head{path, _, Con{Item{Import.bad{}, at}, _}, _, _}:
      Res.bad{path, at, X.Bytes.of("an import ('import Base', or 'import <path>.bend as <Name>')")}
    case 1n++p Job.head{+path, +ns, Con{Item{Import.base{}, _}, +ims}, +al, +c}:
      Res.then(Load.go(p, Job.file{X.Bytes.of("Base"), Nil{}}, l), +m =>
        Res.then(Load.go(p, Job.host{Load.seen(m, Path.host), Load.text(m, Path.host)}, m), m => Load.go(p, Job.head{path, ns, ims, al, c}, m)))
    case 1n+p Job.head{+path, ns, Con{Item{Import.file{+k, +a}, at}, ims}, +al, c}:
      +ks = Segs.start(Path.parts(Bytes.stem(k)))
      +to = Segs.resolve(ks, Path.dir(path))
      Load.go(p, Job.import{path, ns, ims, al, c, at, a, to,
        Bool.and(P.Bytes.ends(k, ".bend"), Bool.and(Alias.fresh(al, a), Segs.is_path(ks)))}, l)
    case 1n+_ Job.import{path, _, _, _, _, at, _, _, False{}}:
      Res.bad{path, at, X.Bytes.of("a path of plain names that ends in .bend, and a fresh alias")}
    case 1n++p Job.import{+path, +ns, +ims, +al, +c, +at, +a, +to, True{}}:
      +sub = Segs.relative(Load.top(l), to)
      Res.if(Segs.is_ok(sub, True{}), u => Res.bad{path, at, X.Bytes.of("a path of plain names from the folder of the program")},
        u => Res.then(Load.go(p, Job.file{X.Bytes.cat(Path.join(to), X.Bytes.of(".bend")), Path.join(sub)}, l),
          m => Load.go(p, Job.head{path, ns, ims, Con{S.Alias{a, Path.join(sub)}, al}, c}, m)))

def World.first() -> S.World:
  S.World{X.Names.first, T.Book{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, 0}, Nil{}, Nil{}, False{}, Tr.Tree.none{}}

def Load.start(f: Files, ix: Ix) -> Load:
  match f:
    case Files{first, all, _}:
      Load{World.first, Nm.Trie.empty{}, all, List.reverse(&2, X.Bytes, Path.dir(first)), None{}, ix}

def Load.first(+f: Files, ix: Ix) -> Res:
  match f:
    case Files{+first, _, _}:
      Load.go(1000000000n, Job.file{first, Nil{}}, Load.start(f, ix))

def Files.of(bs: X.Bytes) -> Files:
  Files.read(1000000000n, Part.path{bs}, False{}, Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{})

# the same, with the index of each file
def Files.indexed(bs: X.Bytes) -> Files:
  Files.read(1000000000n, Part.path{bs}, True{}, Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{})

# the declarations of the program in the bundle bs
def Load.bundle(bs: X.Bytes) -> Res:
  Load.first(Files.of(bs), Ix.none{})

def Files.all(f: Files) -> Nm.Trie<X.Pack>:
  match f:
    case Files{_, all, _}:
      all

def Files.fixes(f: Files) -> Nm.Trie<Fix>:
  match f:
    case Files{_, _, fixes}:
      fixes

# a walk of the index of the files f
def Ix.of(f: Files) -> Ix:
  Ix.collect{Nil{}, Files.fixes(f)}

def Steps.scans(ss: List<&2, Step>) -> List<&2, R.Scan>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Step.file{s}, r}:
      Con{s, Steps.scans(r)}
    case Con{_, r}:
      Steps.scans(r)

# l, after the items of the file path that begin at the bytes m, if any
def Load.only(m: Maybe<&2, List<&2, U32>>, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, S.Alias>, +l: Load, +all: Nm.Trie<X.Pack>) -> Res:
  match m:
    case None{}:
      Res.ok{l}
    case Some{ats}:
      +c = X.Cur.first(X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}))
      Load.parsed(P.File.parse.only(c, World.at(Load.world(l), ns, al), ats), path, l)

# the walk ss again, where a file is parsed for the items of it that k has, and is not opened when it has none. outer: the
# state before each start of the host files that has no end yet
def Load.replay(ss: List<&2, Step>, x: Res, outer: List<&2, Load>, +k: Nm.Trie<List<&2, U32>>, +all: Nm.Trie<X.Pack>) -> Res:
  match ss x outer:
    case _ Res.bad{path, at, why} _:
      Res.bad{path, at, why}
    case Nil{} x _:
      x
    case Con{Step.file{R.Scan{+path, +ns, +al, _, _}}, r} Res.ok{+l} o:
      Load.replay(r, Load.only(Nm.Trie.get(List<&2, U32>, path, k), path, ns, al, l, all), o, k, all)
    case Con{Step.host{}, r} Res.ok{+l} o:
      Load.replay(r, Res.ok{Load.hosting(l)}, Con{l, o}, k, all)
    case Con{Step.hosted{}, r} Res.ok{m} Con{l, o}:
      Load.replay(r, Res.ok{Load.hosted(l, m)}, o, k, all)
    case Con{Step.hosted{}, _} Res.ok{_} Nil{}:
      Res.bad{Nil{}, 0, X.Bytes.of("the start of the host files")}

# the declarations of the files f that the items k say are reached, from the walk ss of their index (Base first)
def Load.kept(+f: Files, ss: List<&2, Step>, k: Nm.Trie<List<&2, U32>>) -> Res:
  +all = Files.all(f)
  Load.replay(ss, Res.ok{Load.start(f, Ix.none{})}, Nil{}, k, all)

# the declarations of the files f that the names roots need, from the walk ss of their index (Base first)
def Load.keep(+f: Files, +ss: List<&2, Step>, +roots: List<&2, X.Bytes>) -> Res:
  Load.kept(f, ss, R.Reach.of(Steps.scans(ss), Files.all(f), roots))

def Load.reach.of(r: Res, +f: Files, +roots: List<&2, X.Bytes>) -> Res:
  match r:
    case Res.ok{Load{_, _, _, _, _, Ix.collect{fs, _}}}:
      Load.keep(f, List.reverse(&2, Step, fs), roots)
    case r:
      r

# the declarations of the program in the bundle bs that the names roots of its first file need (Front/Load/reach.bend)
def Load.bundle.reach(bs: X.Bytes, +roots: List<&2, X.Bytes>) -> Res:
  +f = Files.indexed(bs)
  Load.reach.of(Load.first(f, Ix.of(f)), f, roots)

# What a session keeps
# --------------------
#
# The files of a program, and, while no file has changed its imports since, the steps of the walk of their index
# (Ix.collect). A request gives what Load.bundle.reach gives for these files; an edit forgets the steps, unless the file
# keeps its imports.

type Kept is Data:
  Kept{f: Files, scans: Maybe<&2, List<&2, Step>>, memo: Maybe<&2, R.Memo>}

# the files of the bundle bs, each with its index, and no steps yet
def Kept.first(bs: X.Bytes) -> Kept:
  Kept{Files.indexed(bs), None{}, None{}}

def Files.set(f: Files, +path: X.Bytes, +bs: X.Bytes, +x: Fix) -> Files:
  match f:
    case Files{first, all, fixes}:
      Files{first, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), Nm.Trie.set(Fix, path, Some{x}, fixes)}

def Import.is_eq(a: Import, b: Import) -> Bool:
  match a b:
    case Import.base{} Import.base{}:
      True{}
    case Import.bad{} Import.bad{}:
      True{}
    case Import.file{k, a} Import.file{j, b}:
      Bool.and(Sd.Name.is_eq(k, j), Sd.Name.is_eq(a, b))
    case _ _:
      False{}

def Ims.is_eq(a: List<&2, Item>, b: List<&2, Item>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{Item{i, at}, r} Con{Item{j, bt}, q}:
      X.Bool.and_then(Bool.and(U32.is_eq(at, bt), Import.is_eq(i, j)), u => Ims.is_eq(r, q))
    case _ _:
      False{}

# whether the file of the index m has the imports of the index x
def Fix.same(m: Maybe<&2, Fix>, +x: Fix) -> Bool:
  match m x:
    case Some{Fix{a, _}} Fix{b, _}:
      Ims.is_eq(a, b)
    case None{} _:
      False{}

def Items.pick(c: Bool, xs: List<&2, I.Item>, ys: List<&2, I.Item>) -> List<&2, I.Item>:
  match c:
    case True{}:
      xs
    case False{}:
      ys

# the steps ss, where the file path has the items xs
def Steps.with(ss: List<&2, Step>, +path: X.Bytes, +xs: List<&2, I.Item>) -> List<&2, Step>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Step.file{R.Scan{+p, ns, al, ys, end}}, r}:
      Con{Step.file{R.Scan{p, ns, al, Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}}, Steps.with(r, path, xs)}
    case Con{s, r}:
      Con{s, Steps.with(r, path, xs)}

def Fix.xs(x: Fix) -> List<&2, I.Item>:
  match x:
    case Fix{_, xs}:
      xs

# the walk ss after the file path gets the index x: when the file was there and its imports are the same, the walk goes the
# same way, and only the items of the file change
def Steps.edit(m: Maybe<&2, List<&2, Step>>, same: Bool, +path: X.Bytes, +x: Fix) -> Maybe<&2, List<&2, Step>>:
  match m same:
    case Some{ss} True{}:
      Some{Steps.with(ss, path, Fix.xs(x))}
    case _ _:
      None{}

# the memo of the reach me after the file path gets the index x, when the walk goes the same way
def Memo.edit(me: Maybe<&2, R.Memo>, same: Bool, +path: X.Bytes, +x: Fix) -> Maybe<&2, R.Memo>:
  match me same:
    case Some{m} True{}:
      R.Memo.edit(m, path, Fix.xs(x))
    case _ _:
      None{}

def Had.same(had: Bool, path: X.Bytes, fx: Nm.Trie<Fix>, x: Fix) -> Bool:
  match had:
    case True{}:
      Fix.same(Nm.Trie.get(Fix, path, fx), x)
    case False{}:
      False{}

# the file path has the bytes bs now
def Kept.edit(k: Kept, +path: X.Bytes, +bs: X.Bytes) -> Kept:
  match k:
    case Kept{+f, m, me}:
      +x = Fix.of(bs)
      +had = Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, Files.all(f)))
      +same = Had.same(had, path, Files.fixes(f), x)
      Kept{Files.set(f, path, bs, x), Steps.edit(m, same, path, x), Memo.edit(me, same, path, x)}

# the walk of the index of the files f, Base first
def Scans.of(r: Res) -> Maybe<&2, List<&2, Step>>:
  match r:
    case Res.ok{Load{_, _, _, _, _, Ix.collect{fs, _}}}:
      Some{List.reverse(&2, Step, fs)}
    case _:
      None{}

def Files.scans(+f: Files) -> Maybe<&2, List<&2, Step>>:
  Scans.of(Load.first(f, Ix.of(f)))

# what a request gives: the declarations that the names roots need, and the state after it
type Asked is Data:
  Asked{k: Kept, r: Res}

def Memo.or(me: Maybe<&2, R.Memo>, +ss: List<&2, Step>) -> R.Memo:
  match me:
    case Some{m}:
      m
    case None{}:
      R.Memo.of(Steps.scans(ss))

def Ask.at(+f: Files, +ss: List<&2, Step>, x: R.Reached) -> Asked:
  match x:
    case R.Reached{k, +m}:
      Asked{Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, R.Memo.ok(m), Some{m}, None{})}, Load.kept(f, ss, k)}

def Ask.with(m: Maybe<&2, List<&2, Step>>, me: Maybe<&2, R.Memo>, +f: Files, +roots: List<&2, X.Bytes>) -> Asked:
  match m:
    case Some{+ss}:
      Ask.at(f, ss, R.Reach.with(Memo.or(me, ss), Files.all(f), roots))
    case None{}:
      Asked{Kept{f, None{}, None{}}, Load.reach.of(Load.first(f, Ix.of(f)), f, roots)}

# the declarations of the files of k that the names roots need, as Load.bundle.reach gives them
def Front.ask(k: Kept, +roots: List<&2, X.Bytes>) -> Asked:
  match k:
    case Kept{+f, Some{+ss}, me}:
      Ask.with(Some{ss}, me, f, roots)
    case Kept{+f, None{}, _}:
      Ask.with(Files.scans(f), None{}, f, roots)

def Kept.f(k: Kept) -> Files:
  match k:
    case Kept{f, _, _}:
      f

def Asked.k(a: Asked) -> Kept:
  match a:
    case Asked{k, _}:
      k

def Asked.r(a: Asked) -> Res:
  match a:
    case Asked{_, r}:
      r

# what a fresh front gives for the files f and the names roots (Load.bundle.reach)
def Fresh(+f: Files, +roots: List<&2, X.Bytes>) -> Res:
  Load.reach.of(Load.first(f, Ix.of(f)), f, roots)

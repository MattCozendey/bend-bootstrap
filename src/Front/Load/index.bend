import Base
import ../../Shared/shared.bend as Sd
import ../Text/impl.bend as X

# The index of a file
# ===================
#
# The top-level items of a text, in a walk of its lines that parses no term: each item begins on a line that begins with
# def, type, law or @; a line with @ joins the item below it. An item is where it begins,
# and the names that it declares as they are written: the name after def, type or law, and the constructors of a type, the
# lines of two spaces and a name in its block.

type Decl is Data:
  Decl{name: X.Bytes, ctr: Bool}

# at: the byte where the item begins
type Item is Data:
  Item{at: U32, decls: List<&2, Decl>}

def Item.at(i: Item) -> U32:
  match i:
    case Item{at, _}:
      at

def Item.decls(i: Item) -> List<&2, Decl>:
  match i:
    case Item{_, ds}:
      ds

# Lines
# -----

# the bytes after the line, the offset after it, and whether it passed or reached end
type LineEnd is Data:
  LineEnd{cut: Bool, done: Bool, rest: X.Bytes, next: U32}

def Line.next.if(end: Bool, r: X.Bytes, +n: U32, +lim: U32, rest: Unit -> LineEnd) -> LineEnd:
  match end:
    case True{}:
      +m = U32.add(n, 1)
      LineEnd{U32.is_gt(m, lim), U32.is_ge(m, lim), r, m}
    case False{}:
      rest(Unit{})

def Line.next(bs: X.Bytes, +n: U32, +lim: U32) -> LineEnd:
  match bs:
    case Nil{}:
      LineEnd{U32.is_gt(n, lim), U32.is_ge(n, lim), Nil{}, n}
    case Con{b, +r}:
      Line.next.if(U32.is_eq(Sd.Byte.to_u32(b), 10), r, n, lim, u => Line.next(r, U32.add(n, 1), lim))

# the name at the start of bs
def Name.at(bs: X.Bytes) -> X.Bytes:
  X.Bytes.name(bs)

# the name after the word w and one space or more, at the start of bs, or nothing
def After.if(hit: Bool, +w: String, bs: X.Bytes) -> X.Bytes:
  match hit:
    case True{}:
      Name.at(X.Cur.bs(X.Cur.skip(X.Cur.move(X.Text.len(w), X.Cur.first(bs)))))
    case False{}:
      Nil{}

def After.word(+w: String, +bs: X.Bytes) -> X.Bytes:
  After.if(X.Bytes.starts(w, bs), w, bs)

# Items
# -----

# what the walk knows of the item that is open: none, a lone @ line, or an item and whether it is a type
type Open is Data:
  Open.none{}
  Open.mark{at: U32}
  Open.item{at: U32, ds: List<&2, Decl>, ty: Bool}

def Open.close(o: Open, xs: List<&2, Item>) -> List<&2, Item>:
  match o:
    case Open.item{at, ds, _}:
      Con{Item{at, List.reverse(&2, Decl, ds)}, xs}
    case Open.mark{at}:
      Con{Item{at, Nil{}}, xs}
    case Open.none{}:
      xs

# the walk: the item that is open, and the items before it, the last one first
type Walk is Data:
  Walk{o: Open, xs: List<&2, Item>}

# the declaration of a head line: the name after def, type or law; ty: it is a type
type Head is Data:
  Head{name: X.Bytes, ty: Bool}

def Head.pick(+d: X.Bytes, +t: X.Bytes, +l: X.Bytes) -> Head:
  match d t:
    case Con{_, _} _:
      Head{d, False{}}
    case Nil{} Con{_, _}:
      Head{t, True{}}
    case Nil{} Nil{}:
      Head{l, False{}}

def Head.of(+bs: X.Bytes) -> Head:
  +d = After.word("def ", bs)
  +t = After.word("type ", bs)
  +l = After.word("law ", bs)
  Head.pick(d, t, l)

def Decls.with(+name: X.Bytes, +ctr: Bool, ds: List<&2, Decl>) -> List<&2, Decl>:
  match name:
    case Nil{}:
      ds
    case _:
      Con{Decl{name, ctr}, ds}

def Ctr.if(head: Bool, +r: X.Bytes, ds: List<&2, Decl>) -> List<&2, Decl>:
  match head:
    case True{}:
      Decls.with(Name.at(r), True{}, ds)
    case False{}:
      ds

def Ctr.at(two: Bool, +r: X.Bytes, ds: List<&2, Decl>) -> List<&2, Decl>:
  match two r:
    case True{} Con{b, _}:
      Ctr.if(X.Code.is_head(Sd.Byte.to_u32(b)), r, ds)
    case _ _:
      ds

def Ctr.of(space: Bool, +bs: X.Bytes, ds: List<&2, Decl>) -> List<&2, Decl>:
  match space bs:
    case True{} Con{_, Con{b, r}}:
      Ctr.at(U32.is_eq(Sd.Byte.to_u32(b), 32), r, ds)
    case _ _:
      ds

# a line in the block of a type: two spaces and a name is a constructor
def Open.ctr(o: Open, +c: U32, +bs: X.Bytes) -> Open:
  match o:
    case Open.item{at, ds, True{}}:
      Open.item{at, Ctr.of(U32.is_eq(c, 32), bs, ds), True{}}
    case o:
      o

# a head line at the byte at: a new item, or the item below a lone @
def Open.head(o: Open, +at: U32, h: Head, xs: List<&2, Item>) -> Walk:
  match o h:
    case Open.mark{m} Head{name, ty}:
      Walk{Open.item{m, Decls.with(name, False{}, Nil{}), ty}, xs}
    case o Head{name, ty}:
      Walk{Open.item{at, Decls.with(name, False{}, Nil{}), ty}, Open.close(o, xs)}

def Open.line.if(inner: Bool, mark: Bool, o: Open, +c: U32, +at: U32, +bs: X.Bytes, xs: List<&2, Item>) -> Walk:
  match inner mark:
    case True{} _:
      Walk{Open.ctr(o, c, bs), xs}
    case False{} True{}:
      Walk{Open.mark{at}, Open.close(o, xs)}
    case False{} False{}:
      Open.head(o, at, Head.of(bs), xs)

# whether bs, a line, begins an item: def, type, law or @
def Line.is_head(+c: U32, +bs: X.Bytes) -> Bool:
  Bool.or(Bool.or(U32.is_eq(c, 64), X.Bytes.starts("def ", bs)), Bool.or(X.Bytes.starts("type ", bs), X.Bytes.starts("law ", bs)))

# fast path: lines starting with space (32), '#' (35), or '\n' (10) are all < 64 and can never start a top-level item
def Open.line.lo(lo: Bool, o: Open, +c: U32, +at: U32, +bs: X.Bytes, xs: List<&2, Item>) -> Walk:
  match lo:
    case True{}:
      Walk{Open.ctr(o, c, bs), xs}
    case False{}:
      Open.line.if(Bool.not(Line.is_head(c, bs)), U32.is_eq(c, 64), o, c, at, bs, xs)

# a line of the item o at the byte at, whose first byte is c
def Open.line(o: Open, +c: U32, +at: U32, +bs: X.Bytes, xs: List<&2, Item>) -> Walk:
  Open.line.lo(U32.is_lt(c, 64), o, c, at, bs, xs)

# the items of the text bs, from the byte at on, before the byte end; none when its last line goes past end. done: at is
# end or past it; cut: past it
def Index.go(n: Nat, e: LineEnd, r: Walk, +end: U32) -> Maybe<&2, List<&2, Item>>:
  match n e r:
    case _ LineEnd{True{}, _, _, _} _:
      None{}
    case 1n+p LineEnd{False{}, False{}, Con{+b, +r0}, +at} Walk{o, xs}:
      +c = Sd.Byte.to_u32(b)
      Index.go(p, Line.next.if(U32.is_eq(c, 10), r0, at, end, u => Line.next(r0, U32.add(at, 1), end)), Open.line(o, c, at, Con{b, r0}, xs), end)
    case _ _ Walk{o, xs}:
      Some{List.reverse(&2, Item, Open.close(o, xs))}

# the items of the first end bytes of bs, the first one first; none when its last line has no end before them
def Index.to(+bs: X.Bytes, +end: U32) -> Maybe<&2, List<&2, Item>>:
  Index.go(1000000000n, LineEnd{False{}, U32.is_zero(end), bs, 0}, Walk{Open.none{}, Nil{}}, end)

# the items of the text bs, the first one first
def Index.of(+bs: X.Bytes) -> List<&2, Item>:
  Maybe.default(&2, List<&2, Item>, Index.to(bs, 4294967295), Nil{})

import Base
import ../../Shared/shared.bend as Sd
import ../Text/impl.bend as X

# The index of a file
# ===================
#
# The top-level items of a text, in a walk of its lines that parses no term: each item begins on a line whose first byte is
# no space, no # and no new line, and that is no import; a line with @ joins the item below it. An item is where it begins,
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

# the bytes up to the end of the line, and their number
def Line.size.if(end: Bool, +n: U32, rest: Unit -> U32) -> U32:
  match end:
    case True{}:
      U32.add(n, 1)
    case False{}:
      rest(Unit{})

def Line.size(bs: X.Bytes, +n: U32) -> U32:
  match bs:
    case Nil{}:
      n
    case Con{b, r}:
      Line.size.if(U32.is_eq(Sd.Byte.to_u32(b), 10), n, u => Line.size(r, U32.add(n, 1)))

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

def Open.line.if(inner: Bool, imp: Bool, mark: Bool, o: Open, +c: U32, +at: U32, +bs: X.Bytes, xs: List<&2, Item>) -> Walk:
  match inner imp mark:
    case True{} _ _:
      Walk{Open.ctr(o, c, bs), xs}
    case False{} True{} _:
      Walk{o, xs}
    case False{} False{} True{}:
      Walk{Open.mark{at}, Open.close(o, xs)}
    case False{} False{} False{}:
      Open.head(o, at, Head.of(bs), xs)

# a line of the item o at the byte at, whose first byte is c
def Open.line(o: Open, +c: U32, +at: U32, +bs: X.Bytes, xs: List<&2, Item>) -> Walk:
  Open.line.if(Bool.or(Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)), Bool.or(U32.is_eq(c, 35), U32.is_eq(c, 10))), X.Bytes.starts("import", bs),
    U32.is_eq(c, 64), o, c, at, bs, xs)

# the items of the lines of bs from the byte at on, after those of is (the last one first)
def Index.go(n: Nat, +bs: X.Bytes, +at: U32, r: Walk) -> List<&2, Item>:
  match n bs r:
    case 1n+p Con{b, _} Walk{o, xs}:
      +size = Line.size(bs, 0)
      Index.go(p, List.drop(&2, Word(8n), bs, U32.to_nat(size)), U32.add(at, size), Open.line(o, Sd.Byte.to_u32(b), at, bs, xs))
    case _ _ Walk{o, xs}:
      List.reverse(&2, Item, Open.close(o, xs))

# the items of the text bs, the first one first
def Index.of(+bs: X.Bytes) -> List<&2, Item>:
  Index.go(1000000000n, bs, 0, Walk{Open.none{}, Nil{}})


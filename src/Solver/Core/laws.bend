import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/live.bend as Lv
import ../spec.bend as D
import ./impl.bend as C

# Laws
# ====
#
# The statements of the core's laws in Bend2. A law is a type here; its proof is a def of that type.
#
#   Law.Def    a def that the core answers 1 for is typed in the book and live, and is the first of its name
#   Law.Book   when each def of a book has such an answer, from any sessions, the names differ and each def
#              is typed and live
#   Law.Seals  a def that is not opaque and has the answer 1 stays typed and live with any other bodies for
#              the opaque defs
#
# The book is what the compiler reads from the same bytes (Bk.Book.read). No law says that a good def gets
# a 1: each other answer leaves it open.

# Sessions
# --------

# the bytes that the command i leaves of the book, after the bytes bs
def Command.book.if(sizes: Bool, more: Bool, x: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match sizes more:
    case True{} _:
      Nil{}
    case False{} True{}:
      List.append(&2, Word(8n), bs, x)
    case False{} False{}:
      bs

def Command.book(i: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Nil{}:
      bs
    case Con{+b, x}:
      Command.book.if(U32.is_eq(Sd.Byte.to_u32(b), 73), U32.is_eq(Sd.Byte.to_u32(b), 66), x, bs)

# the bytes of the book that the commands cs give, after the bytes bs: I begins a book, B gives more of it
def Commands.book(cs: List<&2, List<&2, Word(8n)>>, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      bs
    case Con{i, rest}:
      Commands.book(rest, Command.book(i, bs))

def Reply.core(r: C.Reply) -> C.Core:
  match r:
    case C.Reply{_, c}:
      c

def Reply.bytes(r: C.Reply) -> List<&2, Word(8n)>:
  match r:
    case C.Reply{bs, _}:
      bs

# the core after the commands cs
def Core.after(cs: List<&2, List<&2, Word(8n)>>, c: C.Core) -> C.Core:
  match cs:
    case Nil{}:
      c
    case Con{i, rest}:
      Core.after(rest, Reply.core(C.Core.run(i, c)))

def Bytes.at(bs: List<&2, Word(8n)>, n: Nat) -> Maybe<&2, Word(8n)>:
  match bs n:
    case Nil{} _:
      None{}
    case Con{b, _} 0n:
      Some{b}
    case Con{_, rest} 1n+p:
      Bytes.at(rest, p)

# the byte, or the letter ? when there is none
def Byte.or(b: Maybe<&2, Word(8n)>) -> Word(8n):
  match b:
    case None{}:
      Sd.Byte.from_u32(63)
    case Some{x}:
      x

# the command that asks for count defs from the index from on
def Command.ask(from: U32, count: U32) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(67), C.Bytes.four(from, C.Bytes.four(count, Nil{}))}

# a session that got the book of the bytes bs, after the commands cs of any kind, answers 1 for the def at
# the index i
type Found<-ds: List<&2, Bk.Def>, -i: Nat> is Data:
  Found{
    cs: List<&2, List<&2, Word(8n)>>,
    from: U32,
    count: U32,
    j: Nat,
    read: {Bk.Book.read(Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>},
    at: {i == U32.to_nat(U32.add(from, U32.from_nat(j))) : Nat},
    one: {Bytes.at(Reply.bytes(C.Core.run(Command.ask(from, count), Core.after(cs, C.Core.first()))), Nat.add(12n, j)) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}
  }

# the same for each of the first n defs. It is a list and no function of the index, since a proof may use a
# function once, and so for one def only
def Founds(-ds: List<&2, Bk.Def>, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Sigma<&2, &2, Found<ds, p>, _ => Founds(ds, p)>

# What they say
# -------------

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

# the def at the index i is typed in the book ds and live, and no def before it has its name
type Good<-ds: List<&2, Bk.Def>, -i: Nat> is Type:
  Good{
    d: Bk.Def,
    at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>},
    good: D.Def.Good(ds, i, d),
    first: {Lv.Book.index(ds, Def.name(d)) == Some{i} : Maybe<&2, Nat>}
  }

# no name is twice in the book: each def is the first of its name
def Defs.Distinct(ds: List<&2, Bk.Def>) -> Type:
  @+i: Nat -> @+d: Bk.Def ->
    {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>} -> {Lv.Book.index(ds, Def.name(d)) == Some{i} : Maybe<&2, Nat>}

# Other bodies for opaque defs
# ----------------------------

# only the body of an opaque def may differ
def Body.Kept(o: Bool, v: Bk.Term, w: Bk.Term) -> Data:
  match o:
    case True{}:
      Unit
    case False{}:
      {v == w : Bk.Term}

# es is ds with other bodies for some opaque defs: the same names, types and flags, in the same order
def Defs.Resealed(ds: List<&2, Bk.Def>, es: List<&2, Bk.Def>) -> Data:
  match ds es:
    case Nil{} Nil{}:
      Unit
    case Con{Bk.Def{k, T, v, +o}, rest} Con{Bk.Def{j, U, w, p}, more}:
      Sigma<&2, &2, {k == j : List<&2, Word(8n)>}, _ => Sigma<&2, &2, {T == U : Bk.Term}, _ => Sigma<&2, &2, {o == p : Bool}, _ =>
        Sigma<&2, &2, Body.Kept(o, v, w), _ => Defs.Resealed(rest, more)>>>>
    case _ _:
      Empty

# Laws
# ----

def Law.Def() -> Type:
  @+ds: List<&2, Bk.Def> -> @+i: Nat -> Found<ds, i> -> Good<ds, i>

def Law.Book() -> Type:
  @+ds: List<&2, Bk.Def> ->
    Founds(ds, List.length(&2, Bk.Def, ds)) ->
      Sigma<D.Defs.Good(ds, 0n, ds), _ => Defs.Distinct(ds)>

# nothing is asked of the new bodies
def Law.Seals() -> Type:
  @+ds: List<&2, Bk.Def> -> @+es: List<&2, Bk.Def> -> @+i: Nat -> @+k: List<&2, Word(8n)> -> @+T: Bk.Term -> @+v: Bk.Term ->
    {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>} -> Defs.Resealed(ds, es) -> Found<ds, i> -> Good<es, i>

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Facts/impl.bend as Fa
import ../../Compiler/Names/impl.bend as Nm
import ../../Solver/Core/rest.bend as Y
import ../../Solver/Core/shelf.bend as Sh
import ../../Solver/Core/small.bend as Sb
import ../Text/impl.bend as X

# Asking the solver
# =================
#
# The solver gets the whole book in one small book (Facts), and the opaque defs in another one. One store for the whole
# book reads each def once: groups of defs would each read again the defs that they share. When defs are left, they go on
# to the next small book, which has more bodies and a larger store. The last one has each body that they reach: what the
# solver finds in the whole book is never lost to a guess.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# the largest store that the solver may take has 2^24 terms
def Store.most() -> U32:
  24

def Defs.names(ds: List<&2, Bk.Def>) -> Names():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, _, _}, rest}:
      Con{k, Defs.names(rest)}

# Seals
# -----
#
# The solver is asked for the sealed defs (the opaque ones) on their own, and in the small books of the others no sealed
# def has its body (Need.sealed of Facts).

# js with k when both are sealed, or neither is
def Names.keep(k_sealed: Bool, sealed: Bool, k: List<&2, Word(8n)>, js: Names()) -> Names():
  match k_sealed sealed:
    case True{} True{}:
      Con{k, js}
    case False{} False{}:
      Con{k, js}
    case _ _:
      js

# the names of js that are sealed, or those that are not
def Names.part(js: Names(), +sealed: Bool, +ls: Fa.Links) -> Names():
  match js:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.keep(Fa.Link.is_sealed(Fa.Links.get(k, ls)), sealed, k, Names.part(rest, sealed, ls))

# Bodies
# ------
#
# A check opens a function to compute with it, and seldom the proof of an equation. So all small books but the last one
# have only the type of such a proof.

# whether T ends in an equation
def Type.is_equation(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.All{_, _, B}:
      Type.is_equation(B)
    case Bk.Term.Lam{_, f}:
      Type.is_equation(f)
    case Bk.Term.Eql{_, _, _}:
      True{}
    case _:
      False{}

def Link.is_proof(l: Maybe<&2, Fa.Link>) -> Bool:
  match l:
    case Some{Fa.Link{Bk.Def{_, T, _, _}, _, _, _, _, _, _, _}}:
      Type.is_equation(T)
    case None{}:
      False{}

# ks: the names that were new in the last step. seen: all names so far. open: those of them that are no such proof
type Reach is Data:
  Reach{ks: Names(), seen: Nm.Trie<Bool>, open: Nm.Trie<Bool>}

def Reach.add(is_proof: Bool, +k: List<&2, Word(8n)>, r: Reach) -> Reach:
  match is_proof r:
    case True{} Reach{ks, seen, open}:
      Reach{ks, Y.Marks.put(k, seen), open}
    case False{} Reach{ks, seen, open}:
      Reach{Con{k, ks}, Y.Marks.put(k, seen), Y.Marks.put(k, open)}

def Reach.has(r: Reach, k: List<&2, Word(8n)>) -> Bool:
  match r:
    case Reach{_, seen, _}:
      Y.Marks.has(k, seen)

def Reach.put(ks: Names(), +ls: Fa.Links, +r: Reach) -> Reach:
  match ks:
    case Nil{}:
      r
    case Con{+k, rest}:
      Reach.put(rest, ls, Bool.pick(Unit -> Reach, Reach.has(r, k), u => r, u => Reach.add(Link.is_proof(Fa.Links.get(k, ls)), k, r))(Unit{}))

def Reach.refs(ks: Names(), +ls: Fa.Links, r: Reach) -> Reach:
  match ks:
    case Nil{}:
      r
    case Con{k, rest}:
      Reach.refs(rest, ls, Reach.put(Fa.Link.refs(Fa.Links.get(k, ls)), ls, r))

# the names that the defs of r reach in n steps, each from a def to what it names
def Reach.go(n: Nat, r: Reach, +ls: Fa.Links) -> Nm.Trie<Bool>:
  match n r:
    case _ Reach{Nil{}, _, open}:
      open
    case 0n Reach{Con{_, _}, _, open}:
      open
    case 1n+m Reach{Con{k, ks}, seen, open}:
      Reach.go(m, Reach.refs(Con{k, ks}, ls, Reach{Nil{}, seen, open}), ls)

# what a small book has for the defs js, with the bodies that js reach in n steps
def Need.near(n: Nat, +js: Names(), +ls: Fa.Links) -> Fa.Need:
  +s = Sb.Names.all(js, Nm.Trie.empty{})
  Fa.Need.go(Fa.Links.room(ls), Fa.Next{Fa.Need{Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, js},
    Fa.Rule{Reach.go(n, Reach{js, s, s}, ls), Nm.Trie.empty{}, Fa.Width.wide{}}, ls)

# what the small book number n has for the defs js
def Need.number(n: Nat, +js: Names(), +ls: Fa.Links) -> Fa.Need:
  match n:
    case 0n:
      Fa.Need.of(js, ls, Fa.Width.few{})
    case 1n:
      Need.near(65536n, js, ls)
    case _:
      Fa.Need.of(js, ls, Fa.Width.all{})

# what the first small book of the defs that are not sealed has: each def of the book ns, with its body. So no walk from
# def to def is needed to know it
def Need.whole(+ns: Names()) -> Fa.Need:
  Fa.Need{ns, Sb.Names.all(ns, Nm.Trie.empty{}), Nm.Trie.empty{}}

def Need.first(n: Nat, first: Fa.Need, +js: Names(), +ls: Fa.Links) -> Fa.Need:
  match n:
    case 0n:
      first
    case 1n+p:
      Need.number(1n+p, js, ls)

def Need.pick(n: Nat, sealed: Bool, first: Fa.Need, +js: Names(), +ls: Fa.Links) -> Fa.Need:
  match sealed:
    case True{}:
      Need.number(n, js, ls)
    case False{}:
      Need.first(n, first, js, ls)

def Need.of(n: Nat, +sealed: Bool, first: Fa.Need, +js: Names(), +ls: Fa.Links) -> Fa.Need:
  Fa.Need.sealed(sealed, Need.pick(n, sealed, first, js, ls), ls)

# The answer
# ----------

def Left.rest(same: Bool, js: Names()) -> Names():
  match same js:
    case True{} Con{_, rest}:
      rest
    case _ js:
      js

def Left.put(is_left: Bool, k: List<&2, Word(8n)>, js: Names()) -> Names():
  match is_left:
    case True{}:
      Con{k, js}
    case False{}:
      js

# the names of js that have no mark 1. bs: the marks of the defs ds. Both js and ds are in the order of the book
def Names.left(ds: List<&2, Bk.Def>, js: Names(), bs: List<&2, Word(8n)>) -> Names():
  match ds js bs:
    case Con{Bk.Def{j, _, _, _}, rest} Con{+k, r} Con{b, s}:
      +same = Sd.Name.is_eq(j, k)
      Left.put(Bool.and(same, Bool.not(U32.is_eq(Sd.Byte.to_u32(b), 49))), k, Names.left(rest, Left.rest(same, Con{k, r}), s))
    case _ js _:
      js

# the place of the first def of the name k. n: that of the first one of ds
def Defs.place(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: Nat) -> Nat:
  match ds:
    case Nil{}:
      n
    case Con{Bk.Def{j, _, _, _}, rest}:
      Bool.pick(Unit -> Nat, Sd.Name.is_eq(j, k), u => n, u => Defs.place(rest, k, 1n+n))(Unit{})

def Names.last(js: Names(), k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match js:
    case Nil{}:
      k
    case Con{j, rest}:
      Names.last(rest, j)

# js: the names that are left. short: the solver had too few steps for one of them
type Left is Data:
  Left{js: Names(), short: Bool}

# what the solver leaves of js. bs: its marks for the defs of ds from the place at on
def Small.marked(js: Names(), ds: List<&2, Bk.Def>, at: Nat, +bs: List<&2, Word(8n)>) -> Left:
  Left{Names.left(List.drop(&2, Bk.Def, ds, at), js, bs), Fa.Marks.are_short(bs)}

# the same, when the solver is asked for count defs
def Small.ask(fits: Bool, +rows: U32, +e: U32, js: Names(), +ds: List<&2, Bk.Def>, +at: Nat, count: Nat) -> Left:
  match fits:
    case True{}:
      Small.marked(js, ds, at, Fa.Book.marks(rows, e, ds, U32.from_nat(at), U32.from_nat(count)))
    case False{}:
      Left{js, False{}}

# the store for the book ds has 2^this terms. more: 2^more times what a book of this size needs most of the time
def Store.rows(ds: List<&2, Bk.Def>, more: U32) -> U32:
  U32.min(U32.add(U32.sub(U32.max(Fa.Defs.log(ds), 14), 4), more), Store.most())

# The size of the tables for names (Command.sizes of Facts): 2^5 letters for each def. Names share their first letters:
# our own source has 57000 defs, and 6 letters for each. Few steps are seldom due to these tables, so they grow slowly
def Store.names(ds: List<&2, Bk.Def>, more: U32) -> U32:
  U32.add(U32.add(U32.from_nat(U32.log2(U32.from_nat(List.length(&2, Bk.Def, ds)))), 9), U32.shr(U32.shr(more)))

# what the solver leaves of js, when it is asked for all defs of ds from the first one of js to the last one
def Small.left(+more: U32, +js: Names(), +ds: List<&2, Bk.Def>) -> Left:
  +c = List.length(&2, Bk.Def, ds)
  +at = Defs.place(ds, Names.last(List.take(&2, List<&2, Word(8n)>, js, 1n), Nil{}), 0n)
  Small.ask(Nat.is_eq(U32.to_nat(U32.from_nat(c)), c), Store.rows(ds, more), Store.names(ds, more), js, ds, at,
    1n+Nat.sub(Defs.place(ds, Names.last(js, Nil{}), 0n), at))

def Need.left(+more: U32, js: Names(), x: Sh.Shelf, need: Fa.Need) -> Left:
  match need:
    case Fa.Need{ks, real, _}:
      Small.left(more, js, Sb.Small.book(ks, real, x))

# after a small book, the next one has more bodies, and a larger store when there were too few steps. first: what the
# first one has
type Try is Data:
  Try{n: Nat, more: U32, first: Fa.Need}

def Try.next(t: Try, short: Bool) -> Try:
  match t:
    case Try{n, more, first}:
      Try{1n+n, U32.add(more, Bool.pick(U32, short, 4, 0)), first}

def Try.left(t: Try, sealed: Bool, +js: Names(), x: Sh.Shelf, ls: Fa.Links) -> Left:
  match t:
    case Try{n, more, first}:
      Need.left(more, js, x, Need.of(n, sealed, first, js, ls))

def Left.then(l: Left, next: Names() -> Bool -> Names()) -> Names():
  match l:
    case Left{js, short}:
      next(js, short)

# what the solver leaves of js after at most m small books
def Names.go(m: Nat, +t: Try, +sealed: Bool, js: Names(), +x: Sh.Shelf, +ls: Fa.Links) -> Names():
  match m js:
    case _ Nil{}:
      Nil{}
    case 0n js:
      js
    case 1n+p Con{+k, +r}:
      Left.then(Try.left(t, sealed, Con{k, r}, x, ls), js => short => Names.go(p, Try.next(t, short), sealed, js, x, ls))

def Part.left(+sealed: Bool, js: Names(), x: Sh.Shelf, +ls: Fa.Links, first: Fa.Need) -> Names():
  Names.go(6n, Try{0n, 0, first}, sealed, Names.part(js, sealed, ls), x, ls)

def Names.if(js: Names(), next: Unit -> Names()) -> Names():
  match js:
    case Nil{}:
      next(Unit{})
    case Con{k, r}:
      Con{k, r}

# what the solver leaves of the defs js that are not sealed, and when it leaves none, of the sealed ones
def Parts.left(+js: Names(), +x: Sh.Shelf, +ls: Fa.Links) -> Names():
  +first = Need.whole(js)
  Names.if(Part.left(False{}, js, x, ls, first), u => Part.left(True{}, js, x, ls, first))

def Book.if(is_new: Bool, next: Unit -> Names()) -> Names():
  match is_new:
    case True{}:
      next(Unit{})
    case False{}:
      [X.Bytes.of("two defs of one name")]

# names of ds that the solver does not find, and none when it finds each def of ds and no name is there twice
def Book.left(+ds: List<&2, Bk.Def>) -> Names():
  Book.if(Fa.Defs.are_new(ds, Nm.Trie.empty{}), u => Parts.left(Defs.names(ds), Fa.Defs.shelf(ds), Fa.Links.on(ds, Nm.Trie.empty{})))

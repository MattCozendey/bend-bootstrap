import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as S

# Store
# =====
#
# The shared store of the supersolver (TODO.md 1.1): interned names, terms (4 x U32) and
# defs; light books mapping names to defs with places; kept answers with their reads; edits;
# and the tactic interface.

# Rows
# ----

# the greatest capacity of an array of rows (Base's Array.size wraps at 2^32)
def Rows.MAX() -> U32:
  2147483648

# a term in the store: head packs kind (bits 0..4), quantity (bits 5..6), and one more than
# its greatest loose variable, 0 when closed (bits 7..31); a, b and c are its three parts
type TermRow is Data:
  TermRow{head: U32, a: U32, b: U32, c: U32}

# one node of a hash-consed list of label name numbers (0 is empty; 1 + row id is non-empty)
type LabelRow is Data:
  LabelRow{label: U32, tail: U32}

# a def stored once by content: name number, type term number, body term number, opaque flag
type DefRow is Data:
  DefRow{name: U32, ty: U32, body: U32, opaque: Bool}

# Books
# -----

# handle to an open book in the store
type BookId is Data:
  BookId{id: U32}

# one def entry in a book: its DefRow id, its order key (place), and whether the book has
# more than one def of this name
type BookEntry is Data:
  BookEntry{def_id: U32, place: U32, dup: Bool}

# 4-way persistent radix map keyed by a U32 id, split two bits at a time
type Slots<-V: Data> is Data:
  Slots.empty{}
  Slots.node{val: Maybe<&2, V>, a: Slots<V>, b: Slots<V>, c: Slots<V>, d: Slots<V>}

# 4-way MSB-first persistent radix trie keyed by place (U32 -> name id), for O(log N) max
# and predecessor queries on edits
type Order is Data:
  Order.empty{}
  Order.leaf{place: U32, name: U32}
  Order.node{a: Order, b: Order, c: Order, d: Order}

# a book: a light table from name numbers to defs with places, the inverse place-order index,
# its def count, and the set of name numbers that are open (holes)
type Book is Data:
  Book{entries: Slots<BookEntry>, order: Order, count: U32, open: Slots<Unit>}

# Reads and kept answers
# ----------------------

# what a book holds for a name's type: absent, one unique term id, or more than one def
type Seen is Data:
  Seen.none{}
  Seen.one{term: U32}
  Seen.many{}

# what a book holds for a name's body: absent, one open def (hole), one unique closed def's
# body term id, or more than one def
type BodySeen is Data:
  BodySeen.none{}
  BodySeen.open{}
  BodySeen.one{term: U32}
  BodySeen.many{}

# one fact that a kept answer read from a book
type Read is Data:
  # the type of a name
  Read.type{name: U32, got: Seen}
  # the body of a name
  Read.body{name: U32, got: BodySeen}
  # which of two defs comes first
  Read.before{first: U32, second: U32, got: Maybe<&2, Cmp>}

# a constraint position using the store's name number
type Pos is Data:
  Pos{name: U32, claim: S.Claim}

# the tag of a named position in a goal
type TagAt is Data:
  TagAt{at: Pos, tag: Contract.Tag}

# a question using the store's name numbers
type Goal is Data:
  Goal{asked: List<&2, TagAt>, rest: Contract.Tag}

# one open def's filled body: the open def's name number and its body's term number
type Fill is Data:
  Fill{name: U32, body: U32}

# a kept answer: the goal, its verdict, an optional witness (filled bodies), and what it read
type Answer is Data:
  Answer{
    goal: Goal,
    verdict: Contract.Verdict,
    witness: Maybe<&2, List<&2, Fill>>,
    reads: List<&2, Read>
  }

# Edits
# -----

# where Edit.put places a def: before the first def of name (or at the end if absent), at
# the def's existing place (or at the end if new), or at the end
type Place is Data:
  Place.before{name: List<&2, Word(8n)>}
  Place.keep{}
  Place.end{}

# a change to a book: put a def at a place, remove a def, or open/close a hole by name
type Edit is Data:
  Edit.put{d: Bk.Def, at: Place}
  Edit.remove{name: List<&2, Word(8n)>}
  Edit.open_hole{name: List<&2, Word(8n)>}
  Edit.close_hole{name: List<&2, Word(8n)>}

# Tactics
# -------

# one remaining hole in a partial suggestion: binder types in reach (innermost first) and
# the hole's expected type, as term numbers in the store
type HoleHint is Data:
  HoleHint{ctx: List<&2, U32>, ty: U32}

# what a tactic proposes for a goal: a world, a counterexample (def name and argument terms),
# a partial body with holes as a hint (never a fact; no law speaks of it), or nothing
type Proposal is Data:
  Proposal.world{fills: List<&2, Fill>}
  Proposal.counter{name: U32, args: List<&2, U32>}
  Proposal.partial{name: U32, body: U32, holes: List<&2, HoleHint>}
  Proposal.none{}

# The store
# ---------

# high-water mark: temporary values allocated past it go all at once after each question
type Mark is Data:
  Mark{names: U32, labels: U32, terms: U32, defs: U32}

# hash finder into an array of rows: buckets holds 0 (empty) or 1 + row id; next links rows
# in the same bucket (0 = end). Lookups compare the row itself on a match
type Finder is Type:
  Finder{buckets: Array<U32>, mask: U32, next: Array<U32>}

# the single-owner shared store
type Store is Type:
  Store{
    name_bytes: Array<List<&2, Word(8n)>>,
    name_count: U32,
    name_find: Finder,
    label_rows: Array<LabelRow>,
    label_count: U32,
    label_find: Finder,
    term_rows: Array<TermRow>,
    term_count: U32,
    term_find: Finder,
    node_types: Array<U32>,
    def_rows: Array<DefRow>,
    def_count: U32,
    def_find: Finder,
    books: Array<Maybe<&2, Book>>,
    book_count: U32,
    answers: Array<Maybe<&2, Answer>>,
    answer_count: U32,
    mark: Mark
  }

# result of opening or editing a book: ok with the book's handle, or full when the book does
# not fit or the 32-bit store has no room (keeping every previously open book as it was)
type Opened is Type:
  Opened.ok{store: Store, book: BookId}
  Opened.full{store: Store}

# result of answering a goal in a book of the store
type Outcome is Type:
  Outcome{store: Store, fuel: U32, answer: Answer}

# what a tactic returns: the store (which may hold temporary terms past the mark),
# remaining fuel, and its proposal
type Proposed is Type:
  Proposed{store: Store, fuel: U32, proposal: Proposal}

# interface of a tactic: gets the store, a book, a goal and fuel, and proposes a world,
# a counterexample, or nothing. Only the proven checker makes a proposal count
type Tactic is Type:
  Tactic{run: Store -> BookId -> Goal -> U32 -> Proposed}

# Accessors
# ---------

def BookId.id(b: BookId) -> U32:
  match b:
    case BookId{id}:
      id

def BookEntry.place(e: BookEntry) -> U32:
  match e:
    case BookEntry{_, place, _}:
      place

def Book.entries(bk: Book) -> Slots<BookEntry>:
  match bk:
    case Book{entries, _, _, _}:
      entries

def Book.order(bk: Book) -> Order:
  match bk:
    case Book{_, order, _, _}:
      order

def Book.open(bk: Book) -> Slots<Unit>:
  match bk:
    case Book{_, _, _, open}:
      open

def Answer.goal(a: Answer) -> Goal:
  match a:
    case Answer{goal, _, _, _}:
      goal

def Answer.reads(a: Answer) -> List<&2, Read>:
  match a:
    case Answer{_, _, _, reads}:
      reads

def Store.name_bytes(st: Store) -> Array<List<&2, Word(8n)>>:
  match st:
    case Store{name_bytes, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      name_bytes

def Store.name_count(st: Store) -> U32:
  match st:
    case Store{_, name_count, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      name_count

def Store.name_find(st: Store) -> Finder:
  match st:
    case Store{_, _, name_find, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      name_find

def Store.label_rows(st: Store) -> Array<LabelRow>:
  match st:
    case Store{_, _, _, label_rows, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      label_rows

def Store.label_count(st: Store) -> U32:
  match st:
    case Store{_, _, _, _, label_count, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      label_count

def Store.label_find(st: Store) -> Finder:
  match st:
    case Store{_, _, _, _, _, label_find, _, _, _, _, _, _, _, _, _, _, _, _}:
      label_find

def Store.term_rows(st: Store) -> Array<TermRow>:
  match st:
    case Store{_, _, _, _, _, _, term_rows, _, _, _, _, _, _, _, _, _, _, _}:
      term_rows

def Store.term_count(st: Store) -> U32:
  match st:
    case Store{_, _, _, _, _, _, _, term_count, _, _, _, _, _, _, _, _, _, _}:
      term_count

def Store.term_find(st: Store) -> Finder:
  match st:
    case Store{_, _, _, _, _, _, _, _, term_find, _, _, _, _, _, _, _, _, _}:
      term_find

def Store.node_types(st: Store) -> Array<U32>:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, node_types, _, _, _, _, _, _, _, _}:
      node_types

def Store.def_rows(st: Store) -> Array<DefRow>:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, def_rows, _, _, _, _, _, _, _}:
      def_rows

def Store.def_count(st: Store) -> U32:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, _, def_count, _, _, _, _, _, _}:
      def_count

def Store.def_find(st: Store) -> Finder:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, _, _, def_find, _, _, _, _, _}:
      def_find

def Store.books(st: Store) -> Array<Maybe<&2, Book>>:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, _, _, _, books, _, _, _, _}:
      books

def Store.book_count(st: Store) -> U32:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, _, _, _, _, book_count, _, _, _}:
      book_count

def Store.answers(st: Store) -> Array<Maybe<&2, Answer>>:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, answers, _, _}:
      answers

def Store.answer_count(st: Store) -> U32:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, answer_count, _}:
      answer_count

def Store.mark(st: Store) -> Mark:
  match st:
    case Store{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mark}:
      mark

def Mark.names(m: Mark) -> U32:
  match m:
    case Mark{names, _, _, _}:
      names

def Mark.labels(m: Mark) -> U32:
  match m:
    case Mark{_, labels, _, _}:
      labels

def Mark.terms(m: Mark) -> U32:
  match m:
    case Mark{_, _, terms, _}:
      terms

def Mark.defs(m: Mark) -> U32:
  match m:
    case Mark{_, _, _, defs}:
      defs

# Hashes
# ------
#
# FNV-1a 32-bit hashes used by the finders. Soundness never assumes hashes do not collide:
# lookups compare the row itself on a match.

def Hash.step(h: U32, x: U32) -> U32:
  U32.mul(U32.xor(h, x), 16777619)

def Hash.end(+h: U32) -> U32:
  U32.xor(h, U32.shrn(h, 15n))

def Hash.name.go(k: List<&2, Word(8n)>, h: U32) -> U32:
  match k:
    case Nil{}:
      h
    case Con{b, rest}:
      Hash.name.go(rest, Hash.step(h, Sd.Byte.to_u32(b)))

def Hash.name(k: List<&2, Word(8n)>) -> U32:
  Hash.end(Hash.name.go(k, 2166136261))

def Hash.label(r: LabelRow) -> U32:
  match r:
    case LabelRow{label, tail}:
      Hash.end(Hash.step(Hash.step(2166136261, label), tail))

def Hash.term(r: TermRow) -> U32:
  match r:
    case TermRow{head, a, b, c}:
      Hash.end(Hash.step(Hash.step(Hash.step(Hash.step(2166136261, head), a), b), c))

def Hash.def(r: DefRow) -> U32:
  match r:
    case DefRow{name, ty, body, opaque}:
      Hash.end(Hash.step(Hash.step(Hash.step(Hash.step(2166136261, name), ty), body), Bool.to_u32(opaque)))

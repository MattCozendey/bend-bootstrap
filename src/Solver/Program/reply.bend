import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as D
import ../Core/impl.bend as C
import ../Core/rest.bend as Y
import ../Core/solver_laws.bend as Sl
import ../Core/solver.bend as V
import ../Core/write.bend as W
import ./protocol.bend as P
import ./same.bend as Same

# Reply
# =====
#
# The bytes of a page. No page has no bytes. A number is four bytes, the highest first.
#
#   byte 0            done: 1 (49) or 0 (48)
#   bytes 1 to 4      the fuel that is left
#   bytes 5 + 6i ...  the row i, in six bytes: its verdict, 1 (49) found, 0 (48) none, ? (63) unknown or L (76) in the book; its
#                     kind; its position
#   six bytes 0       the end of the rows
#   the rest          a book, as Bk.Book.read reads it, with one def for each row of kind 2 or 3. In the bytes the def of the first
#                     such row is the first one, so in the list that Bk.Book.read gives it is the last one
#
# The kind of a row:
#
#   0   no worlds and no hints
#   1   one world, with no bodies, and no hints
#   2   the def has the worlds as its type and the hints as its body
#   3   the position is 2^32 or more: the verdict is the def's name, and the type is Ann{Var{position}, worlds}
#
# A list is Min{the items before, the last item}, and Efq{} when it is empty. A world is the list of its bodies. A name with
# a body is Mat{k, v, Efq{}}. A def is Mat{k, T, v}, in a Prj when its flag is set. A hint is Mat{letter : k, a, b}:
#
#   p partial    k: none             a: Enu{filled}              b: next
#   x fix        k: none             a: Enu{changed}             b: next
#   c cut        k: none             a: choices                  b: Efq{}
#   r refused    k: b, then the def  a: choices                  b: Efq{}
#   u gave_up    k: b, then the def  a: choices                  b: Efq{}
#   h headed     k: b, then the def  a: choices                  b: Enu{heads}
#   m missing    k: the def          a: Lab{by}, or Efq{}        b: Efq{}
#   t twice      k: the def          a: Lab{by}, or Efq{}        b: Efq{}
#   l fuel       k: units, then the def                          a, b: Efq{}
#   o open       k: the claim and the tag, as in a question of protocol.bend, then the def    a, b: Efq{}
#
#   g guess      k: the chance as four bytes          a: changes, in their order            b: Enu{see}
#
# A change of a guess is one of these. The flag is 1 when the def is a hole, and 0 when it is not:
#
#   put       Mat{p : flag, the def, Efq{}}
#   before    Mat{b : flag, then k, the def, Efq{}}
#   drop      Lab{k}
#
# next is Ann{opens, defs}: the changes that make the new instance from the instance that the question is about, which the
# reader has. Its open names come first, each one as a def with no type and no body, and then its defs. The changes are a list
# in the order of the new book, and they walk through the old book:
#
#   a def                              it comes next in the new book
#   Lab{four bytes}, or Var{n} from 2^32 on   so many defs come over from the old book as they are
#   Efq{}                              the next def of the old book is gone
#
# A def that differs is both: the old one is gone, and the new one is here. After the last change come all that are left.
#
# The writer walks through both books at once. Only a def with a name in open or in a can differ (Reply.Near of
# proofs/reply.bend), so only these are compared with their old def; so a hole that is as it was costs nothing. The marks of
# these names come from one trie for the page, with the old open names, and each hint puts only its other names in

def Byte(n: U32) -> Word(8n):
  Sd.Byte.from_u32(n)

def Name() -> Data:
  List<&2, Word(8n)>

# Lists
# -----

# the items after those of t. Both ways are loops
def Items.term(~A: Data, ~f: A -> Bk.Term, xs: List<&2, A>, t: Bk.Term) -> Bk.Term:
  match xs:
    case Nil{}:
      t
    case Con{x, rest}:
      Items.term(~A, ~f, rest, Bk.Term.Min{t, f(x)})

def Items.put(-A: Data, x: Maybe<&2, A>, acc: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match x acc:
    case Some{x} Some{acc}:
      Some{Con{x, acc}}
    case _ _:
      None{}

def Items.read(~A: Data, ~g: Bk.Term -> Maybe<&2, A>, t: Bk.Term, acc: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match t:
    case Bk.Term.Efq{}:
      acc
    case Bk.Term.Min{rest, x}:
      Items.read(~A, ~g, rest, Items.put(A, g(x), acc))
    case _:
      None{}

# Worlds
# ------

def World.term(w: List<&2, Bk.Term>) -> Bk.Term:
  Items.term(~Bk.Term, ~(v => v), w, Bk.Term.Efq{})

def World.read(t: Bk.Term) -> Maybe<&2, List<&2, Bk.Term>>:
  Items.read(~Bk.Term, ~(v => Some{v}), t, Some{Nil{}})

def Worlds.term(ws: List<&2, List<&2, Bk.Term>>) -> Bk.Term:
  Items.term(~List<&2, Bk.Term>, ~World.term, ws, Bk.Term.Efq{})

def Worlds.read(t: Bk.Term) -> Maybe<&2, List<&2, List<&2, Bk.Term>>>:
  Items.read(~List<&2, Bk.Term>, ~World.read, t, Some{Nil{}})

# Changes
# -------

def Def.term(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{k, T, v, False{}}:
      Bk.Term.Mat{k, T, v}
    case Bk.Def{k, T, v, True{}}:
      Bk.Term.Prj{Bk.Term.Mat{k, T, v}}

def Def.read(t: Bk.Term) -> Maybe<&2, Bk.Def>:
  match t:
    case Bk.Term.Mat{k, T, v}:
      Some{Bk.Def{k, T, v, False{}}}
    case Bk.Term.Prj{Bk.Term.Mat{k, T, v}}:
      Some{Bk.Def{k, T, v, True{}}}
    case _:
      None{}

# whether four bytes hold the number
def At.fits(+at: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(U32.from_nat(at)), at)

def Run.if(fits: Bool, n: Nat) -> Bk.Term:
  match fits:
    case True{}:
      Bk.Term.Lab{C.Bytes.four(U32.from_nat(n), Nil{})}
    case False{}:
      Bk.Term.Var{n}

def Run.term(+n: Nat) -> Bk.Term:
  Run.if(At.fits(n), n)

# the changes t, and a run of n defs
def Run.put(n: Nat, t: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      t
    case 1n+p:
      Bk.Term.Min{t, Run.term(1n+p)}

# the changes t, and n defs that are gone
def Gone.put(n: Nat, t: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      t
    case 1n+p:
      Gone.put(p, Bk.Term.Min{t, Bk.Term.Efq{}})

# s, with the names ks that it has not
def Marks.add.if(has: Bool, +k: Name(), s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match has:
    case True{}:
      s
    case False{}:
      Y.Marks.put(k, s)

def Marks.add(ks: List<&2, Name()>, +s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      s
    case Con{+k, rest}:
      Marks.add(rest, Marks.add.if(Y.Marks.has(k, s), k, s))

# marked names that still appear in ds, so Spot.of consumes deleted marked defs in O(1)
def Marks.keep(ds: List<&2, Bk.Def>, +marks: Nm.Trie<Bool>, +s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ds:
    case Nil{}:
      s
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Marks.keep(rest, marks, Marks.add.if(Bool.or(Bool.not(Y.Marks.has(k, marks)), Y.Marks.has(k, s)), k, s))

# where the old book has the def of a name
type Spot is Data:
  # it is o, after so many that are gone, and before the defs rest
  Spot.at{gone: Nat, o: Bk.Def, rest: List<&2, Bk.Def>}
  # not here; gone marked defs before rest are deleted and consumed
  Spot.no{gone: Nat, rest: List<&2, Bk.Def>}

def Spot.if(is_it: Bool, gone: Nat, o: Bk.Def, rest: List<&2, Bk.Def>, more: Unit -> Spot) -> Spot:
  match is_it:
    case True{}:
      Spot.at{gone, o, rest}
    case False{}:
      more(Unit{})

def Spot.past(skip: Bool, gone: Nat, rest: List<&2, Bk.Def>, more: Unit -> Spot) -> Spot:
  match skip:
    case True{}:
      more(Unit{})
    case False{}:
      Spot.no{gone, rest}

def Spot.of(old: List<&2, Bk.Def>, +k: Name(), +marked_d: Bool, +marks: Nm.Trie<Bool>, +keep: Nm.Trie<Bool>, +gone: Nat) -> Spot:
  match old:
    case Nil{}:
      Spot.no{gone, Nil{}}
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      Spot.if(Sd.Name.is_eq(j, k), gone, Bk.Def{j, T, v, o}, rest,
        _ => Spot.past(
          Bool.and(Y.Marks.has(j, marks), Bool.or(Bool.not(marked_d), Bool.not(Y.Marks.has(j, keep)))),
          gone, Con{Bk.Def{j, T, v, o}, rest},
          _ => Spot.of(rest, k, marked_d, marks, keep, 1n+gone)))

# whether the new def d is its old def o. A def with no mark is
def Def.kept(is_marked: Bool, d: Bk.Def, o: Bk.Def) -> Bool:
  match is_marked:
    case True{}:
      Same.Def.same(d, o)
    case False{}:
      True{}

# the old defs that are left, the run so far, and the changes so far
type Step is Data:
  Step{old: List<&2, Bk.Def>, n: Nat, t: Bk.Term}

def Step.at(is_kept: Bool, gone: Nat, d: Bk.Def, rest: List<&2, Bk.Def>, n: Nat, t: Bk.Term) -> Step:
  match is_kept gone:
    case True{} 0n:
      Step{rest, 1n+n, t}
    case True{} 1n+g:
      Step{rest, 1n, Gone.put(1n+g, Run.put(n, t))}
    case False{} g:
      Step{rest, 0n, Bk.Term.Min{Gone.put(1n+g, Run.put(n, t)), Def.term(d)}}

def Step.of(s: Spot, +d: Bk.Def, marked_d: Bool, n: Nat, t: Bk.Term) -> Step:
  match s:
    case Spot.at{gone, o, rest}:
      Step.at(Def.kept(marked_d, d, o), gone, d, rest, n, t)
    case Spot.no{gone, rest}:
      Step{rest, 0n, Bk.Term.Min{Gone.put(gone, Run.put(n, t)), Def.term(d)}}

def Step.old(s: Step) -> List<&2, Bk.Def>:
  match s:
    case Step{old, _, _}:
      old

def Step.run(s: Step) -> Nat:
  match s:
    case Step{_, n, _}:
      n

def Step.term(s: Step) -> Bk.Term:
  match s:
    case Step{_, _, t}:
      t

def Changes.end(old: List<&2, Bk.Def>, n: Nat, t: Bk.Term) -> Bk.Term:
  match old:
    case Nil{}:
      t
    case Con{o, rest}:
      Gone.put(List.length(&2, Bk.Def, Con{o, rest}), Run.put(n, t))

# the changes t, a run of n defs, and what makes the defs ds of the defs old. This is a loop
def Changes.term(ds: List<&2, Bk.Def>, +old: List<&2, Bk.Def>, +marks: Nm.Trie<Bool>, +keep: Nm.Trie<Bool>, n: Nat, t: Bk.Term) -> Bk.Term:
  match ds:
    case Nil{}:
      Changes.end(old, n, t)
    case Con{Bk.Def{+k, +T, +v, +o}, rest}:
      +md = Y.Marks.has(k, marks)
      +s = Step.of(Spot.of(old, k, md, marks, keep, 0n), Bk.Def{k, T, v, o}, md, n, t)
      Changes.term(rest, Step.old(s), marks, keep, Step.run(s), Step.term(s))

# the open names, each one as a def
def Opens.of(ks: List<&2, Name()>) -> List<&2, Bk.Def>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Bk.Def{k, Bk.Term.Efq{}, Bk.Term.Efq{}, False{}}, Opens.of(rest)}

def Opens.names(ds: List<&2, Bk.Def>) -> List<&2, Name()>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, _, _}, rest}:
      Con{k, Opens.names(rest)}

# the instance that the question is about: its defs, and its open names as defs
type Was is Data:
  Was{book: List<&2, Bk.Def>, opens: List<&2, Bk.Def>}

def Was.of(i: D.Instance) -> Was:
  match i:
    case D.Instance{ds, open}:
      Was{ds, Opens.of(open)}

# base: the marks of the old open names
def Instance.term(was: Was, base: Nm.Trie<Bool>, next: D.Instance, changed: List<&2, Name()>) -> Bk.Term:
  match was next:
    case Was{book, opens} D.Instance{+ds, +open}:
      +marks = Marks.add(List.append(&2, Name(), open, changed), base)
      Bk.Term.Ann{
        Changes.term(Opens.of(open), opens, marks, V.Marks.of(open), 0n, Bk.Term.Efq{}),
        Changes.term(ds, book, marks, Marks.keep(ds, marks, Nm.Trie.empty{}), 0n, Bk.Term.Efq{})}

type Piece is Data:
  Piece.def{d: Bk.Def}
  Piece.run{n: Nat}
  Piece.gone{}

def Num.x(r: C.Num) -> U32:
  match r:
    case C.Num{x, _}:
      x

def Piece.of(d: Maybe<&2, Bk.Def>) -> Maybe<&2, Piece>:
  match d:
    case Some{d}:
      Some{Piece.def{d}}
    case None{}:
      None{}

def Piece.read(t: Bk.Term) -> Maybe<&2, Piece>:
  match t:
    case Bk.Term.Efq{}:
      Some{Piece.gone{}}
    case Bk.Term.Lab{bs}:
      Some{Piece.run{U32.to_nat(Num.x(C.Num.next(bs)))}}
    case Bk.Term.Var{n}:
      Some{Piece.run{n}}
    case t:
      Piece.of(Def.read(t))

# the first n defs, and what more gives for the others
def Defs.skip(n: Nat, ds: List<&2, Bk.Def>, more: List<&2, Bk.Def> -> List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match n ds:
    case 0n ds:
      more(ds)
    case 1n+_ Nil{}:
      more(Nil{})
    case 1n+p Con{d, rest}:
      Con{d, Defs.skip(p, rest, more)}

def Defs.tail(ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the new defs, from the old ones
def Pieces.fill(ps: List<&2, Piece>, old: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ps:
    case Nil{}:
      old
    case Con{Piece.def{d}, rest}:
      Con{d, Pieces.fill(rest, old)}
    case Con{Piece.run{n}, rest}:
      Defs.skip(n, old, old => Pieces.fill(rest, old))
    case Con{Piece.gone{}, rest}:
      Pieces.fill(rest, Defs.tail(old))

def Changes.read(t: Bk.Term) -> Maybe<&2, List<&2, Piece>>:
  Items.read(~Piece, ~Piece.read, t, Some{Nil{}})

def Instance.of(was: Was, open: Maybe<&2, List<&2, Piece>>, ds: Maybe<&2, List<&2, Piece>>) -> Maybe<&2, D.Instance>:
  match was open ds:
    case Was{book, opens} Some{ps} Some{qs}:
      Some{D.Instance{Pieces.fill(qs, book), Opens.names(Pieces.fill(ps, opens))}}
    case _ _ _:
      None{}

def Instance.read(was: Was, t: Bk.Term) -> Maybe<&2, D.Instance>:
  match t:
    case Bk.Term.Ann{open, ds}:
      Instance.of(was, Changes.read(open), Changes.read(ds))
    case _:
      None{}

# Hints
# -----

def Choice.term(c: Sl.Choice) -> Bk.Term:
  match c:
    case Sl.Choice{k, v}:
      Bk.Term.Mat{k, v, Bk.Term.Efq{}}

def Choice.read(t: Bk.Term) -> Maybe<&2, Sl.Choice>:
  match t:
    case Bk.Term.Mat{k, v, _}:
      Some{Sl.Choice{k, v}}
    case _:
      None{}

def Choices.term(cs: List<&2, Sl.Choice>) -> Bk.Term:
  Items.term(~Sl.Choice, ~Choice.term, cs, Bk.Term.Efq{})

def Choices.read(t: Bk.Term) -> Maybe<&2, List<&2, Sl.Choice>>:
  Items.read(~Sl.Choice, ~Choice.read, t, Some{Nil{}})

def Edit.flag(is_open: Bool) -> Word(8n):
  match is_open:
    case True{}:
      Byte(1)
    case False{}:
      Byte(0)

def Edit.term(c: Sl.Change) -> Bk.Term:
  match c:
    case Sl.Change.put{d, is_open}:
      Bk.Term.Mat{Con{Byte(112), Con{Edit.flag(is_open), Nil{}}}, Def.term(d), Bk.Term.Efq{}}
    case Sl.Change.before{d, k, is_open}:
      Bk.Term.Mat{Con{Byte(98), Con{Edit.flag(is_open), k}}, Def.term(d), Bk.Term.Efq{}}
    case Sl.Change.drop{k}:
      Bk.Term.Lab{k}

def Edit.of(is_before: Bool, is_open: Bool, k: Name(), d: Maybe<&2, Bk.Def>) -> Maybe<&2, Sl.Change>:
  match is_before d:
    case True{} Some{d}:
      Some{Sl.Change.before{d, k, is_open}}
    case False{} Some{d}:
      Some{Sl.Change.put{d, is_open}}
    case _ None{}:
      None{}

def Edit.read(t: Bk.Term) -> Maybe<&2, Sl.Change>:
  match t:
    case Bk.Term.Lab{k}:
      Some{Sl.Change.drop{k}}
    case Bk.Term.Mat{Con{x, Con{flag, k}}, d, _}:
      Edit.of(U32.is_eq(Sd.Byte.to_u32(x), 98), U32.is_eq(Sd.Byte.to_u32(flag), 1), k, Def.read(d))
    case _:
      None{}

def Edits.term(cs: List<&2, Sl.Change>) -> Bk.Term:
  Items.term(~Sl.Change, ~Edit.term, cs, Bk.Term.Efq{})

def Edits.read(t: Bk.Term) -> Maybe<&2, List<&2, Sl.Change>>:
  Items.read(~Sl.Change, ~Edit.read, t, Some{Nil{}})

def By.term(by: Maybe<&2, Name()>) -> Bk.Term:
  match by:
    case Some{k}:
      Bk.Term.Lab{k}
    case None{}:
      Bk.Term.Efq{}

def By.read(t: Bk.Term) -> Maybe<&2, Name()>:
  match t:
    case Bk.Term.Lab{k}:
      Some{k}
    case _:
      None{}

def Claim.byte(c: D.Claim) -> U32:
  match c:
    case D.Claim.Proven{}:
      0
    case D.Claim.True{}:
      1

def Tag.byte(t: Contract.Tag) -> U32:
  match t:
    case Contract.Ignore{}:
      0
    case Contract.Obey{}:
      1
    case Contract.Break{}:
      2

def Hint.of(letter: U32, k: Name(), a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Mat{Con{Byte(letter), k}, a, b}

def Hint.term(was: Was, base: Nm.Trie<Bool>, h: Sl.Hint) -> Bk.Term:
  match h:
    case Sl.Hint.partial{+filled, next}:
      Hint.of(112, Nil{}, Bk.Term.Enu{filled}, Instance.term(was, base, next, filled))
    case Sl.Hint.fix{+changed, next}:
      Hint.of(120, Nil{}, Bk.Term.Enu{changed}, Instance.term(was, base, next, changed))
    case Sl.Hint.cut{cs}:
      Hint.of(99, Nil{}, Choices.term(cs), Bk.Term.Efq{})
    case Sl.Hint.refused{cs, k, b}:
      Hint.of(114, Con{b, k}, Choices.term(cs), Bk.Term.Efq{})
    case Sl.Hint.missing{by, k}:
      Hint.of(109, k, By.term(by), Bk.Term.Efq{})
    case Sl.Hint.twice{by, k}:
      Hint.of(116, k, By.term(by), Bk.Term.Efq{})
    case Sl.Hint.gave_up{cs, k, b}:
      Hint.of(117, Con{b, k}, Choices.term(cs), Bk.Term.Efq{})
    case Sl.Hint.headed{cs, heads, k, b}:
      Hint.of(104, Con{b, k}, Choices.term(cs), Bk.Term.Enu{heads})
    case Sl.Hint.fuel{k, units}:
      Hint.of(108, C.Bytes.four(units, k), Bk.Term.Efq{}, Bk.Term.Efq{})
    case Sl.Hint.open{D.Position{k, claim}, tag}:
      Hint.of(111, Con{Byte(Claim.byte(claim)), Con{Byte(Tag.byte(tag)), k}}, Bk.Term.Efq{}, Bk.Term.Efq{})
    case Sl.Hint.guess{chance, changes, see}:
      Hint.of(103, C.Bytes.four(chance, Nil{}), Edits.term(changes), Bk.Term.Enu{see})

type Mark is Data:
  Mark.partial{}
  Mark.fix{}
  Mark.cut{}
  Mark.refused{}
  Mark.missing{}
  Mark.twice{}
  Mark.gave_up{}
  Mark.headed{}
  Mark.fuel{}
  Mark.open{}
  Mark.guess{}
  Mark.no{}

def Mark.of(+b: U32) -> Mark:
  Bool.pick(Mark, U32.is_eq(b, 112), Mark.partial{}, Bool.pick(Mark, U32.is_eq(b, 120), Mark.fix{}, Bool.pick(Mark, U32.is_eq(b, 99), Mark.cut{},
    Bool.pick(Mark, U32.is_eq(b, 114), Mark.refused{}, Bool.pick(Mark, U32.is_eq(b, 109), Mark.missing{}, Bool.pick(Mark, U32.is_eq(b, 116), Mark.twice{},
      Bool.pick(Mark, U32.is_eq(b, 117), Mark.gave_up{}, Bool.pick(Mark, U32.is_eq(b, 104), Mark.headed{}, Bool.pick(Mark, U32.is_eq(b, 108), Mark.fuel{},
        Bool.pick(Mark, U32.is_eq(b, 111), Mark.open{}, Bool.pick(Mark, U32.is_eq(b, 103), Mark.guess{}, Mark.no{})))))))))))

def Hint.fuel(r: C.Num) -> Maybe<&2, Sl.Hint>:
  match r:
    case C.Num{units, k}:
      Some{Sl.Hint.fuel{k, units}}

def Hint.open(k: Name(), claim: Maybe<&2, D.Claim>, tag: Maybe<&2, Contract.Tag>) -> Maybe<&2, Sl.Hint>:
  match claim tag:
    case Some{claim} Some{tag}:
      Some{Sl.Hint.open{D.Position{k, claim}, tag}}
    case _ _:
      None{}

def Hint.guess(r: C.Num, cs: Maybe<&2, List<&2, Sl.Change>>, see: List<&2, Name()>) -> Maybe<&2, Sl.Hint>:
  match r cs:
    case C.Num{chance, _} Some{cs}:
      Some{Sl.Hint.guess{chance, cs, see}}
    case _ None{}:
      None{}

def Hint.made(was: Was, m: Mark, k: Name(), a: Bk.Term, b: Bk.Term) -> Maybe<&2, Sl.Hint>:
  match m k a b:
    case Mark.partial{} _ Bk.Term.Enu{ks} b:
      Maybe.map(&2, D.Instance, Sl.Hint, i => Sl.Hint.partial{ks, i}, Instance.read(was, b))
    case Mark.fix{} _ Bk.Term.Enu{ks} b:
      Maybe.map(&2, D.Instance, Sl.Hint, i => Sl.Hint.fix{ks, i}, Instance.read(was, b))
    case Mark.cut{} _ a _:
      Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.cut{cs}, Choices.read(a))
    case Mark.refused{} Con{x, k} a _:
      Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.refused{cs, k, x}, Choices.read(a))
    case Mark.missing{} k a _:
      Some{Sl.Hint.missing{By.read(a), k}}
    case Mark.twice{} k a _:
      Some{Sl.Hint.twice{By.read(a), k}}
    case Mark.gave_up{} Con{x, k} a _:
      Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.gave_up{cs, k, x}, Choices.read(a))
    case Mark.headed{} Con{x, k} a Bk.Term.Enu{heads}:
      Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.headed{cs, heads, k, x}, Choices.read(a))
    case Mark.fuel{} k _ _:
      Hint.fuel(C.Num.next(k))
    case Mark.open{} Con{x, Con{y, k}} _ _:
      Hint.open(k, P.Claim.read(P.Byte.num(x)), P.Tag.read(P.Byte.num(y)))
    case Mark.guess{} k a Bk.Term.Enu{see}:
      Hint.guess(C.Num.next(k), Edits.read(a), see)
    case _ _ _ _:
      None{}

def Hint.read(was: Was, t: Bk.Term) -> Maybe<&2, Sl.Hint>:
  match t:
    case Bk.Term.Mat{Con{x, k}, a, b}:
      Hint.made(was, Mark.of(Sd.Byte.to_u32(x)), k, a, b)
    case _:
      None{}

# Items.term and Items.read, for hints: what needs the old instance is no template argument
def Hints.put(+was: Was, +base: Nm.Trie<Bool>, hs: List<&2, Sl.Hint>, t: Bk.Term) -> Bk.Term:
  match hs:
    case Nil{}:
      t
    case Con{h, rest}:
      Hints.put(was, base, rest, Bk.Term.Min{t, Hint.term(was, base, h)})

def Hints.term(was: Was, base: Nm.Trie<Bool>, hs: List<&2, Sl.Hint>) -> Bk.Term:
  Hints.put(was, base, hs, Bk.Term.Efq{})

def Hints.go(+was: Was, t: Bk.Term, acc: Maybe<&2, List<&2, Sl.Hint>>) -> Maybe<&2, List<&2, Sl.Hint>>:
  match t:
    case Bk.Term.Efq{}:
      acc
    case Bk.Term.Min{rest, x}:
      Hints.go(was, rest, Items.put(Sl.Hint, Hint.read(was, x), acc))
    case _:
      None{}

def Hints.read(was: Was, t: Bk.Term) -> Maybe<&2, List<&2, Sl.Hint>>:
  Hints.go(was, t, Some{Nil{}})

# Rows
# ----

def Verdict.byte(v: Contract.Verdict) -> U32:
  match v:
    case Contract.Verdict.Found{}:
      49
    case Contract.Verdict.None{}:
      48
    case Contract.Verdict.Unknown{}:
      63

def Verdict.of(+b: U32) -> Maybe<&2, Contract.Verdict>:
  Bool.pick(Maybe<&2, Contract.Verdict>, U32.is_eq(b, 49), Some{Contract.Verdict.Found{}},
    Bool.pick(Maybe<&2, Contract.Verdict>, U32.is_eq(b, 48), Some{Contract.Verdict.None{}},
      Bool.pick(Maybe<&2, Contract.Verdict>, U32.is_eq(b, 63), Some{Contract.Verdict.Unknown{}}, None{})))

def Verdict.read(b: Word(8n)) -> Maybe<&2, Contract.Verdict>:
  Verdict.of(Sd.Byte.to_u32(b))

def Row.kind(ws: List<&2, List<&2, Bk.Term>>, hs: List<&2, Sl.Hint>) -> U32:
  match ws hs:
    case Nil{} Nil{}:
      0
    case Con{Nil{}, Nil{}} Nil{}:
      1
    case _ _:
      2

def Row.line(fits: Bool, at: Nat, v: Contract.Verdict, kind: U32, rest: P.Bytes()) -> P.Bytes():
  match fits:
    case True{}:
      Con{Byte(Verdict.byte(v)), Con{Byte(kind), C.Bytes.four(U32.from_nat(at), rest)}}
    case False{}:
      Con{Byte(76), Con{Byte(3), C.Bytes.four(0, rest)}}

def Rows.table(rows: List<&2, Sl.Row>, rest: P.Bytes()) -> P.Bytes():
  match rows:
    case Nil{}:
      rest
    case Con{Sl.Row{+at, v, ws, hs}, more}:
      Row.line(At.fits(at), at, v, Row.kind(ws, hs), Rows.table(more, rest))

# the def of the row, before the defs ds
def Row.def(was: Was, base: Nm.Trie<Bool>, fits: Bool, at: Nat, v: Contract.Verdict, ws: List<&2, List<&2, Bk.Term>>, hs: List<&2, Sl.Hint>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match fits ws hs:
    case True{} Nil{} Nil{}:
      ds
    case True{} Con{Nil{}, Nil{}} Nil{}:
      ds
    case True{} ws hs:
      Con{Bk.Def{Nil{}, Worlds.term(ws), Hints.term(was, base, hs), False{}}, ds}
    case False{} ws hs:
      Con{Bk.Def{[Byte(Verdict.byte(v))], Bk.Term.Ann{Bk.Term.Var{at}, Worlds.term(ws)}, Hints.term(was, base, hs), False{}}, ds}

# the defs of the rows, the last one first, before the defs ds. The bytes of a book come last def first, so there the first
# row is the first one again
def Rows.defs(+was: Was, +base: Nm.Trie<Bool>, rows: List<&2, Sl.Row>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match rows:
    case Nil{}:
      ds
    case Con{Sl.Row{+at, v, ws, hs}, more}:
      Rows.defs(was, base, more, Row.def(was, base, At.fits(at), at, v, ws, hs, ds))

type Head is Data:
  Head{v: Word(8n), kind: Word(8n), at: U32}

# the heads of the rows, the last one first, and the bytes after them
type Table is Data:
  Table{hs: List<&2, Head>, rest: P.Bytes()}

def Table.next(is_end: Bool, rest: P.Bytes(), hs: List<&2, Head>, more: List<&2, Head> -> Table) -> Table:
  match is_end:
    case True{}:
      Table{hs, rest}
    case False{}:
      more(hs)

def Table.read(bs: P.Bytes(), hs: List<&2, Head>) -> Table:
  match bs:
    case Con{+v, Con{kind, Con{a, Con{b, Con{c, Con{d, +rest}}}}}}:
      Table.next(U32.is_zero(Sd.Byte.to_u32(v)), rest, hs,
        hs => Table.read(rest, Con{Head{v, kind, Num.x(C.Num.next(Con{a, Con{b, Con{c, Con{d, Nil{}}}}}))}, hs}))
    case _:
      Table{hs, Nil{}}

# a row, and the defs that are left
type Taken is Data:
  Taken{r: Sl.Row, ds: List<&2, Bk.Def>}

def Taken.of(at: Nat, v: Maybe<&2, Contract.Verdict>, ws: Maybe<&2, List<&2, List<&2, Bk.Term>>>, hs: Maybe<&2, List<&2, Sl.Hint>>, ds: List<&2, Bk.Def>) -> Maybe<&2, Taken>:
  match v ws hs:
    case Some{v} Some{ws} Some{hs}:
      Some{Taken{Sl.Row{at, v, ws, hs}, ds}}
    case _ _ _:
      None{}

def Head.take(was: Was, kind: Nat, at: U32, v: Word(8n), ds: List<&2, Bk.Def>) -> Maybe<&2, Taken>:
  match kind ds:
    case 0n ds:
      Taken.of(U32.to_nat(at), Verdict.read(v), Some{Nil{}}, Some{Nil{}}, ds)
    case 1n ds:
      Taken.of(U32.to_nat(at), Verdict.read(v), Some{[Nil{}]}, Some{Nil{}}, ds)
    case 2n Con{Bk.Def{_, ws, hs, _}, ds}:
      Taken.of(U32.to_nat(at), Verdict.read(v), Worlds.read(ws), Hints.read(was, hs), ds)
    case 3n Con{Bk.Def{Con{v, _}, Bk.Term.Ann{Bk.Term.Var{at}, ws}, hs, _}, ds}:
      Taken.of(at, Verdict.read(v), Worlds.read(ws), Hints.read(was, hs), ds)
    case _ _:
      None{}

def Taken.then(t: Maybe<&2, Taken>, rows: List<&2, Sl.Row>, more: List<&2, Bk.Def> -> List<&2, Sl.Row> -> Maybe<&2, List<&2, Sl.Row>>) -> Maybe<&2, List<&2, Sl.Row>>:
  match t:
    case Some{Taken{r, ds}}:
      more(ds, Con{r, rows})
    case None{}:
      None{}

# the rows of the heads, before the rows
def Rows.read(+was: Was, hs: List<&2, Head>, ds: List<&2, Bk.Def>, rows: List<&2, Sl.Row>) -> Maybe<&2, List<&2, Sl.Row>>:
  match hs ds:
    case Nil{} Nil{}:
      Some{rows}
    case Nil{} _:
      None{}
    case Con{Head{v, kind, at}, more} ds:
      Taken.then(Head.take(was, P.Byte.num(kind), at, v, ds), rows, ds => rows => Rows.read(was, more, ds, rows))

# Replies
# -------

def Flag.byte(done: Bool) -> U32:
  match done:
    case True{}:
      49
    case False{}:
      48

def Flag.read(+b: U32) -> Maybe<&2, Bool>:
  Bool.pick(Maybe<&2, Bool>, U32.is_eq(b, 49), Some{True{}}, Bool.pick(Maybe<&2, Bool>, U32.is_eq(b, 48), Some{False{}}, None{}))

def Reply.bytes(+was: Was, +base: Nm.Trie<Bool>, r: Maybe<&2, P.Reply>) -> P.Bytes():
  match r:
    case None{}:
      Nil{}
    case Some{P.Reply{+rows, left, done}}:
      Con{Byte(Flag.byte(done)), C.Bytes.four(left, Rows.table(rows, Con{Byte(0), Con{Byte(0), C.Bytes.four(0, W.Write.book(Rows.defs(was, base, rows, Nil{})))}}))}

# i: the instance that the question is about
def Reply.write(+i: D.Instance, r: Maybe<&2, P.Reply>) -> P.Bytes():
  Reply.bytes(Was.of(i), V.Marks.of(Sl.Instance.open(i)), r)

def Reply.of(done: Maybe<&2, Bool>, left: U32, rows: Maybe<&2, List<&2, Sl.Row>>) -> Maybe<&2, P.Reply>:
  match done rows:
    case Some{done} Some{rows}:
      Some{P.Reply{rows, left, done}}
    case _ _:
      None{}

def Reply.book(+was: Was, done: Maybe<&2, Bool>, left: U32, hs: List<&2, Head>, ds: Maybe<List<&2, Bk.Def>>) -> Maybe<&2, P.Reply>:
  match ds:
    case Some{ds}:
      Reply.of(done, left, Rows.read(was, hs, ds, Nil{}))
    case None{}:
      None{}

def Reply.table(+was: Was, done: Maybe<&2, Bool>, left: U32, t: Table) -> Maybe<&2, P.Reply>:
  match t:
    case Table{hs, rest}:
      Reply.book(was, done, left, hs, Bk.Book.read(rest))

def Reply.left(+was: Was, done: Maybe<&2, Bool>, r: C.Num) -> Maybe<&2, P.Reply>:
  match r:
    case C.Num{left, rest}:
      Reply.table(was, done, left, Table.read(rest, Nil{}))

# i: the instance that the question is about
def Reply.read(i: D.Instance, bs: P.Bytes()) -> Maybe<&2, P.Reply>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, rest}:
      Reply.left(Was.of(i), Flag.read(Sd.Byte.to_u32(b)), C.Num.next(rest))

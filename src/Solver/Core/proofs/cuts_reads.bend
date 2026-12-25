import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../store.bend as S
import ../read.bend as R
import ../impl.bend as C
import ../laws.bend as L
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../solver_laws.bend as Sl

# What a letter rests on
# ======================
#
# Two statements with no proof: Law.Typed and Law.Reads are types, and no def has them.
#
#   Law.Typed  a def that got a 1 is typed in each book that has the defs that its check read, with the same
#              types, and with the same bodies where it read the body: a part of the book, the book after a
#              change elsewhere, and the book with other bodies for the goals
#   Law.Reads  another letter is the same in each book that agrees on what the check read
#
# The core has the log already: S.World.seen has the turn of the last check that read the type (2k) and the
# body (2k + 1) of the name k. Only a way to ask for it is missing.
#
# Law.Reads is weaker than `the same letter`:
#   - one of the two letters may give up: the rows of the whole book count for the room and the steps, and
#     the hash tables see other numbers;
#   - the order, the types and the flags agree for all defs, since the live check reads the places of the defs;
#   - the bodies of the def itself and of Nat.add agree. The log has no entry for them: the first is read as
#     the question, and the second by the fast rule of Nat.mul, when the book was read (../known.bend).

# The log
# -------

def Log.of(r: Array<U32> & U32, turn: U32) -> Bool:
  (_, x) = r
  U32.is_eq(x, turn)

def World.is_read(w: S.World, key: U32) -> Bool:
  match w:
    case S.World{_, _, _, _, seen, _, _, turn, _, _}:
      Log.of(Array.get(U32, seen, key), turn)

def St.is_read(s: S.St, key: U32) -> Bool:
  match s:
    case S.St{_, _, _, _, _, _, _, _, w}:
      World.is_read(w, key)

def Name.key(r: Array<U32> & U32, s: S.St, part: U32) -> Bool:
  (_, k) = r
  St.is_read(s, U32.add(U32.shl(k), part))

# whether the last check of the core c read the type (part 0) or the body (part 1) of the def at the index i.
# The last def was read first
def Core.has_read(c: C.Core, part: U32, i: U32) -> Bool:
  match c:
    case C.Core{R.Reader{s, _, _, order, count, _}, _, _, _, _, _, _, _}:
      Name.key(Array.get(U32, order, U32.sub(U32.sub(count, 1), i)), s, part)

# The books
# ---------

def Same.if(must: Bool, v: Bk.Term, v2: Bk.Term) -> Data:
  match must:
    case True{}:
      {v == v2 : Bk.Term}
    case False{}:
      Unit

# Nat.add
def Name.add() -> List<&2, Word(8n)>:
  [
    Sd.Byte.from_u32(78), Sd.Byte.from_u32(97), Sd.Byte.from_u32(116), Sd.Byte.from_u32(46), Sd.Byte.from_u32(97),
    Sd.Byte.from_u32(100), Sd.Byte.from_u32(100)]

# the reply to the question for the def at the index i, after the commands cs
def Asked(cs: List<&2, List<&2, Word(8n)>>, i: U32) -> C.Reply:
  C.Core.run(L.Command.ask(i, 1), L.Core.after(cs, C.Core.first()))

# whether the letter of the def at the index i rests on the body of the def k at the index m
def Rests(+cs: List<&2, List<&2, Word(8n)>>, +i: U32, +m: U32, k: List<&2, Word(8n)>) -> Bool:
  Bool.or(U32.is_eq(i, m), Bool.or(Sd.Name.is_eq(k, Name.add()), Core.has_read(L.Reply.core(Asked(cs, i)), 1, m)))

# Nat.mul
def Name.mul() -> List<&2, Word(8n)>:
  [
    Sd.Byte.from_u32(78), Sd.Byte.from_u32(97), Sd.Byte.from_u32(116), Sd.Byte.from_u32(46), Sd.Byte.from_u32(109),
    Sd.Byte.from_u32(117), Sd.Byte.from_u32(108)]

# the defs from the index m on have the same names, types and flags, and the same bodies where the letter of
# the def at the index i rests on them
def Agree(+cs: List<&2, List<&2, Word(8n)>>, +i: U32, +m: U32, ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>) -> Data:
  match ds ds2:
    case Nil{} Nil{}:
      Unit
    case Con{Bk.Def{+k, T, v, o}, rest} Con{Bk.Def{k2, T2, v2, o2}, rest2}:
      Sigma<&2, &2, {k == k2 : List<&2, Word(8n)>}, _ => Sigma<&2, &2, {T == T2 : Bk.Term}, _ => Sigma<&2, &2, {o == o2 : Bool}, _ => Sigma<&2, &2, Same.if(Rests(cs, i, m, k), v, v2), _ =>
        Agree(cs, i, U32.inc(m), rest, rest2)>>>>
    case _ _:
      Empty

# The def in another book
# -----------------------

# the book ds2 has the def of the name k and the type T, and with the body v when same is True
type Has<-ds2: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -same: Bool> is Data:
  Has{v2: Bk.Term, o2: Bool, at: {Ev.Book.get(ds2, k) == Some{Bk.Def{k, T, v2, o2}} : Maybe<Bk.Def>}, e: Same.if(same, v2, v)}

def Has.if(must: Bool, ds2: List<&2, Bk.Def>, k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, same: Bool) -> Data:
  match must:
    case True{}:
      Has<ds2, k, T, v, same>
    case False{}:
      Unit

# whether the check of the def at the index i read the body of Nat.mul, whose fast rule rests on Nat.add
def Reads.mul(+cs: List<&2, List<&2, Word(8n)>>, +i: U32, +m: U32, ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{Bk.Def{k, _, _, _}, rest}:
      Bool.or(Bool.and(Sd.Name.is_eq(k, Name.mul()), Core.has_read(L.Reply.core(Asked(cs, i)), 1, m)), Reads.mul(cs, i, U32.inc(m), rest))

# whether it read the part of the def k at the index m. mul: it read the body of Nat.mul
def Reads(+cs: List<&2, List<&2, Word(8n)>>, +i: U32, +part: U32, +m: U32, k: List<&2, Word(8n)>, mul: Bool) -> Bool:
  Bool.or(Bool.and(mul, Sd.Name.is_eq(k, Name.add())), Core.has_read(L.Reply.core(Asked(cs, i)), part, m))

# ds2 has each def of ds, from the index m on, that the check of the def at the index i read
def Covers(+cs: List<&2, List<&2, Word(8n)>>, +i: U32, +m: U32, +mul: Bool, ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{+k, T, v, _}, rest}:
      Sigma<&2, &2, Has.if(Bool.or(Reads(cs, i, 0, m, k, mul), Reads(cs, i, 1, m, k, mul)), ds2, k, T, v, Reads(cs, i, 1, m, k, mul)), _ => Covers(cs, i, U32.inc(m), mul, rest, ds2)>

# The statements
# --------------

# cs give the book ds, whose def d at the index i got a 1, and ds2 has what that check read. So d is typed in
# ds2. That it is live there is a matter of the order of the names, and not of the core
def Law.Typed() -> Type:
  @+cs: List<&2, List<&2, Word(8n)>> -> @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> -> @+i: U32 -> @+d: Bk.Def ->
    {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>} ->
      {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{d} : Maybe<&2, Bk.Def>} ->
        Covers(cs, i, 0, Reads.mul(cs, i, 0, ds), ds, ds2) ->
          {L.Bytes.at(L.Reply.bytes(Asked(cs, i)), 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>} -> Th.Def.Typed<ds2, d>

def Letters.agree(+b: Word(8n), +b2: Word(8n)) -> Bool:
  Bool.or(
    U32.is_eq(Sd.Byte.to_u32(b), Sd.Byte.to_u32(b2)),
    Bool.or(Sl.Letter.gives_up(Sd.Byte.to_u32(b)), Sl.Letter.gives_up(Sd.Byte.to_u32(b2))))

# cs and cs2 give the books ds and ds2, which agree where the letter b of the def i in ds rests on them. So
# the letter b2 of that def in ds2 is b, or one of the two gives up
def Law.Reads() -> Type:
  @+cs: List<&2, List<&2, Word(8n)>> -> @+cs2: List<&2, List<&2, Word(8n)>> -> @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> ->
    @+i: U32 -> @+b: Word(8n) -> @+b2: Word(8n) ->
      {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>} ->
        {Bk.Book.read(L.Commands.book(cs2, Nil{})) == Some{ds2} : Maybe<List<&2, Bk.Def>>} ->
          Agree(cs, i, 0, ds, ds2) ->
            {L.Bytes.at(L.Reply.bytes(Asked(cs, i)), 12n) == Some{b} : Maybe<&2, Word(8n)>} ->
              {L.Bytes.at(L.Reply.bytes(Asked(cs2, i)), 12n) == Some{b2} : Maybe<&2, Word(8n)>} ->
                {Letters.agree(b, b2) == True{} : Bool}

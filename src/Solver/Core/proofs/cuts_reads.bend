import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../store.bend as S
import ../read.bend as R
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl

# What a letter rests on
# ======================
#
# A statement with no proof: Law.Reads is a type, and no def has it. It says that the letter of a def is the
# same in each book with the same bodies for the defs whose bodies the check read. It is only needed for a
# letter that is not 1: ./heads.bend proves the like for a 1, and needs no log.
#
# The core has the log already: S.World.seen has the turn of the last check that read the type (2k) and the
# body (2k + 1) of the name k. Only a way to ask for it is missing.
#
# Three things make the statement weaker than `the same letter`:
#   - one of the two letters may give up: the rows of the whole book count for the room and the steps, and
#     the hash tables see other numbers;
#   - the types agree for all defs, since the check of a def may use the type of a later one;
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

def Name.key(r: Array<U32> & U32, s: S.St) -> Bool:
  (_, k) = r
  St.is_read(s, U32.add(U32.shl(k), 1))

# whether the last check of the core c read the body of the def at the index i. The last def was read first
def Core.reads_body(c: C.Core, i: U32) -> Bool:
  match c:
    case C.Core{R.Reader{s, _, _, order, count, _}, _, _, _, _, _, _, _}:
      Name.key(Array.get(U32, order, U32.sub(U32.sub(count, 1), i)), s)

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
  Bool.or(U32.is_eq(i, m), Bool.or(Sd.Name.is_eq(k, Name.add()), Core.reads_body(L.Reply.core(Asked(cs, i)), m)))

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

# The statement
# -------------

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

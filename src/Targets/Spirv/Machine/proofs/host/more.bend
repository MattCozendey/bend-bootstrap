# What a turn of a function does, beyond its rule
# ===============================================
#
# ./rule.bend says which words a turn of a function may touch, and where it may go to. A walk of a lane asks more of each turn (../../../Build/proofs/lanes_inside_more.bend). Turn.more is that, of one turn from the variables vs and the buffers u. Each clause is about the words that the turn touches, or about the
# variables behind it: both are the same for two machines that read the same. Only the register of the old space, and the end of the memory, are compared with what control had.
#
#   low      it stores no word of control from 11 to 15. With Owns of ./rule.bend: below the word 16 only the words 0, 3 and 4, which are for the host
#   host     what it says to the host is 4 or more: 4 asks for pages, 6 is a trap. The status 1, 2 and 3 are in the code of the start and of the turn only
#   first    in a helper: it stores nothing in the first word of the memory. The rule of a lane allows this store, since Rt.output makes it
#   frames   when it makes a frame, or goes to a function with a last word that is a frame, the rule lets it load the flags of this frame
#   marks    an operation with the mark of a def is at the depth 1
#   sets     it does not write where the space of the lane is (20, 25, 27 and 28). In a helper: it writes no function for the next input, each other register gets a high half that is 0. Where the old space starts stays, and so do the count of the gaps, the end of the memory and the counts of the pages (a helper has none of its own, and the host says 0 to it)
#   ends     in the first lane: the end of the memory does not fall, its high half is 0, and it is the end of whole pages that the memory has. The old space starts where it did, or where the register 28 says. The gaps get 0. The next cell, the end of the nursery, and the two ends of the region that a collection moves get a high half that is 0
#   counts   what it stores in the word that counts the watched frames, or in the last one of these words, has a high half that is 0
#   stays    it is in the call still, and at the depth 1 not at the start of a function. Only for a turn inside a function
#
# low, host, marks and stays follow from the code and the rule. first, frames, sets, ends and counts are on the words that the turn has, so the run of Native must have the right ones: Asked of ../../../Link/proofs/asked.bend. A walk that needs none of these five asks for no words.

import Base
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Model/shared/memory.bend as Mm
import ../../group.bend as G
import ../../impl.bend as Ma
import ../writes.bend as W
import ../../../../shared/word.bend as Wo
import ../run.bend as R
import ../together.bend as T
import ../may_memory.bend as Mz
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ./rule.bend as Ru

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# zo: the words of the memory that the lane may touch. helper: the lane is none that is the first one. count: the address of the word that counts the watched frames. starts: where the functions of the program start. words: if the clauses first, frames, sets, ends and counts are asked too
type Asks is Data:
  Asks{zo: Ck.Rule, helper: Bool, count: Maybe<&2, Nat>, starts: Vs(), words: Bool}

def Asks.zo(a: Asks) -> Ck.Rule:
  match a:
    case Asks{zo, _, _, _, _}:
      zo

def Asks.words(a: Asks) -> Bool:
  match a:
    case Asks{_, _, _, _, w}:
      w

# x is there, and it is n
def Is(x: Mu(), +n: U32) -> Bool:
  match x:
    case Some{+y}:
      U32.is_eq(y, n)
    case None{}:
      False{}

def Same(x: Mu(), y: Mu()) -> Bool:
  match x y:
    case Some{+a} Some{+b}:
      U32.is_eq(a, b)
    case _ _:
      False{}

def Up(x: Mu(), y: Mu()) -> Bool:
  match x y:
    case Some{+a} Some{+b}:
      U32.is_le(a, b)
    case _ _:
      False{}

# x is there, and it is n or more
def Least(x: Mu(), +n: U32) -> Bool:
  match x:
    case Some{+y}:
      U32.is_le(n, y)
    case None{}:
      False{}

def Among(as: Vs(), +x: Mu()) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{a, rest}:
      Is(x, a) || Among(rest, x)

def Var(+ws: Vs(), +i: U32) -> Mu():
  Me.At(U32, ws, i, 0)

# when p, then q
def Then(p: Bool, q: Bool) -> Bool:
  Bool.not(p) || q

# The operation
# -------------

# the instruction is o, with the mark of a def or without it
def Op.same(c: Mu(), +o: Ma.Op) -> Bool:
  match c:
    case Some{+n}:
      U32.is_eq(U32.and(n, 127), Ma.Op.number(o))
    case None{}:
      False{}

def Op.is(+ws: Vs(), +o: Ma.Op) -> Bool:
  Op.same(Var(ws, Ma.Code()), o)

def Marked.of(c: Mu()) -> Bool:
  match c:
    case Some{+n}:
      U32.is_eq(U32.and(n, 128), 128)
    case None{}:
      False{}

# The words that it touches
# -------------------------

def Low.one(t: T.Touch) -> Bool:
  match t:
    case T.Touch{True{}, +b, +i}:
      Bool.not(U32.is_eq(b, 0)) || Bool.not(U32.is_lt(U32.sub(i, 11), 5))
    case T.Touch{False{}, _, _}:
      True{}

def Low(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Low.one(t) && Low(rest)

# t stores the half i of the memory
def Stores.one(t: T.Touch, +i: U32) -> Bool:
  match t:
    case T.Touch{True{}, +b, +j}:
      U32.is_eq(b, 1) && U32.is_eq(j, i)
    case T.Touch{False{}, _, _}:
      False{}

def Stores(ts: T.Touches(), +i: U32) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Stores.one(t, i) || Stores(rest, i)

def First(+ts: T.Touches()) -> Bool:
  Bool.not(Stores(ts, 0)) && Bool.not(Stores(ts, 1))

# The host
# --------

def Host(+ws: Vs()) -> Bool:
  Then(Op.is(ws, Ma.Op.host{}), Least(Var(ws, Ma.PD()), 4))

# Frames
# ------

def High.frame(h: Mu()) -> Bool:
  match h:
    case Some{+x}:
      U32.is_eq(U32.shrn(x, 7n), Wo.Kind.frame())
    case None{}:
      False{}

# the rule lets the lane load the flags of the frame at the address l
def Flags(+zo: Ck.Rule, l: Mu()) -> Bool:
  match l:
    case Some{+x}:
      Mz.Touch.may(zo, T.Touch{False{}, 1, U32.add(U32.shrn(x, 2n), 1)})
    case None{}:
      False{}

def Frame(+zo: Ck.Rule, +ws: Vs(), +l: U32, +h: U32) -> Bool:
  Then(High.frame(Var(ws, h)), Flags(zo, Var(ws, l)))

def Frames(+zo: Ck.Rule, +ws: Vs()) -> Bool:
  Then(Op.is(ws, Ma.Op.new{}), Frame(zo, ws, Ma.RL(), Ma.RH())) && (Then(Op.is(ws, Ma.Op.jump_one{}), Frame(zo, ws, Ma.XL(), Ma.XHi())) && Then(Op.is(ws, Ma.Op.jump_two{}) || Op.is(ws, Ma.Op.goto_one{}), Frame(zo, ws, Ma.YL(), Ma.YHi())))

# The mark of a def
# -----------------

def Marks(+vs: Vs(), +ws: Vs()) -> Bool:
  Then((Op.is(ws, Ma.Op.jump_one{}) || Op.is(ws, Ma.Op.jump_two{})) && Marked.of(Var(ws, Ma.Code())), Is(Var(vs, Ma.Sp()), 1))

# The registers
# -------------

# 14 is the end of the memory, 16 to 19 have the counts of the pages, 21 is where the old space starts, 22 the gaps
def Stands(+r: U32) -> Bool:
  (U32.is_eq(r, 14) || U32.is_lt(U32.sub(r, 16), 4)) || (U32.is_eq(r, 21) || U32.is_eq(r, 22))

# where the nursery starts, the end of its room, where the first nursery starts, and where the old space goes when all of it is collected
def Fixed(+r: U32) -> Bool:
  (U32.is_eq(r, 20) || U32.is_eq(r, 25)) || (U32.is_eq(r, 27) || U32.is_eq(r, 28))

# the register with the number d (8 to 28: where it is in control, in words of 64 bits) gets what x and h are
def Set.one(+u: Mm.Buffers, d: Mu(), +x: Mu(), +h: Mu()) -> Bool:
  match d:
    case Some{+r}:
      ((Bool.not(U32.is_eq(r, 15)) && U32.is_lt(r, 29)) && Bool.not(Fixed(r))) && (Is(h, 0) && Then(Stands(r), Same(Me.Read(u, 0, U32.shln(r, 1n)), x)))
    case None{}:
      False{}

def Sets(+ws: Vs(), +u: Mm.Buffers) -> Bool:
  Then(Op.is(ws, Ma.Op.set{}), Set.one(u, Var(ws, Ma.PD()), Var(ws, Ma.XL()), Var(ws, Ma.XHi())))

# x is the end, in bytes, of whole pages in a buffer of n words
def Paged(n: Mu(), x: Mu()) -> Bool:
  match n x:
    case Some{+k} Some{+e}:
      U32.is_eq(U32.and(e, 65535), 0) && U32.is_le(U32.shrn(e, 2n), k)
    case _ _:
      False{}

# the two words from i on in control are x and h
def Two(+u: Mm.Buffers, +i: U32, +x: Mu(), +h: Mu()) -> Bool:
  Same(Me.Read(u, 0, i), x) && Same(Me.Read(u, 0, U32.add(i, 1)), h)

# the register with the number d gets what x and h are. 14, the end of the memory, is the words 28 and 29
def End.one(+u: Mm.Buffers, d: Mu(), +x: Mu(), +h: Mu()) -> Bool:
  match d:
    case Some{+r}:
      Bool.not(Fixed(r)) && ((Then(U32.is_lt(U32.sub(r, 8), 3) || U32.is_eq(r, 12), Is(h, 0)) && Then(U32.is_eq(r, 14), Is(h, 0) && (Up(Me.Read(u, 0, 28), x) && Paged(W.Size(u, 1), x)))) &&
        (Then(U32.is_eq(r, 21), Two(u, 42, x, h) || Two(u, 56, x, h)) && Then(U32.is_eq(r, 22), Is(x, 0) && Is(h, 0))))
    case None{}:
      False{}

def Ends(+ws: Vs(), +u: Mm.Buffers) -> Bool:
  Then(Op.is(ws, Ma.Op.set{}), End.one(u, Var(ws, Ma.PD()), Var(ws, Ma.XL()), Var(ws, Ma.XHi())))

# The word that counts the watched frames
# ---------------------------------------

# the high half of the word a
def High.at(a: Nat) -> U32:
  U32.add(U32.shln(U32.from_nat(a), 1n), 1)

# the last one of the words that a lane keeps for its watched frames is so many words behind the one that counts them. It says how many words fewer a collection may keep
def Last() -> Nat:
  959n

def Counts(c: Maybe<&2, Nat>, +ts: T.Touches(), +ws: Vs()) -> Bool:
  match c:
    case Some{+a}:
      Then(Stores(ts, High.at(a)) || Stores(ts, High.at(Nat.add(Last(), a))), Op.is(ws, Ma.Op.store{}) && Is(Var(ws, Ma.YHi()), 0))
    case None{}:
      True{}

# Together
# --------

def Ask(a: Asks, +vs: Vs(), +u: Mm.Buffers, +ws: Vs(), +ts: T.Touches()) -> Bool:
  match a:
    case Asks{+zo, +helper, +count, _, words}:
      ((Low(ts) && Host(ws)) && Marks(vs, ws)) && Then(words, (Frames(zo, ws) && Counts(count, ts, ws)) && (Then(helper, First(ts) && Sets(ws, u)) && Then(Bool.not(helper), Ends(ws, u))))

# the turn made a frame, so the memory has the word of its flags
def Made(+ws: Vs(), +m: Mm.Buffers) -> Bool:
  Then(Op.is(ws, Ma.Op.new{}) && Is(Me.Exp.eval(G.IsFrame(Ma.V(Ma.RH())), 0, ws, m), 1), Maybe.is_some(&2, U32, Me.Exp.eval(G.Flags(Ma.V(Ma.RL())), 0, ws, m)))

def Ask.end(e: R.End(), +a: Asks, +vs: Vs(), +u: Mm.Buffers) -> Bool:
  match e:
    case Some{Me.St{+ws, +m}}:
      (Ask(a, vs, u, ws, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)) && Made(ws, m)) && Ru.Asks.fine(ws, m)
    case None{}:
      True{}

# OF EACH TURN
def Turn.more(+a: Asks, +vs: Vs(), +u: Mm.Buffers) -> Bool:
  Ask.end(R.Run(Ma.Turn(), 0, 0, vs, u), a, vs, u)

def Asks.starts(a: Asks) -> Vs():
  match a:
    case Asks{_, _, _, ss, _}:
      ss

def Stays.vars(+ss: Vs(), +ws: Vs()) -> Bool:
  Bool.not(Is(Var(ws, Ma.Sp()), 0)) && Then(Is(Var(ws, Ma.Sp()), 1), Bool.not(Among(ss, Var(ws, Ma.Pc()))))

def Stays.end(e: R.End(), +ss: Vs()) -> Bool:
  match e:
    case Some{Me.St{+ws, _}}:
      Stays.vars(ss, ws)
    case None{}:
      True{}

# OF EACH TURN INSIDE A FUNCTION
def Turn.stays(+a: Asks, +vs: Vs(), +u: Mm.Buffers) -> Bool:
  Stays.end(R.Run(Ma.Turn(), 0, 0, vs, u), Asks.starts(a))

# The turn behind an answer
# -------------------------

# t stores the word i of control
def Puts.one(t: T.Touch, +i: U32) -> Bool:
  match t:
    case T.Touch{True{}, +b, +j}:
      U32.is_eq(b, 0) && U32.is_eq(j, i)
    case T.Touch{False{}, _, _}:
      False{}

def Puts(ts: T.Touches(), +i: U32) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Puts.one(t, i) || Puts(rest, i)

# the word i has the number of the pages. 65536 is there behind an answer (Stale of ./sure.bend), and then the turn puts there what the host said, the word 4. Else it leaves the word
def Tells.one(+ws: Vs(), +ts: T.Touches(), +u: Mm.Buffers, +i: U32) -> Bool:
  Bool.pick(Bool, Is(Me.Read(u, 0, i), 65536), Op.is(ws, Ma.Op.set{}) && (Is(Var(ws, Ma.PD()), U32.shrn(i, 1n)) && Same(Var(ws, Ma.XL()), Me.Read(u, 0, 4))), Bool.not(Puts(ts, i)))

def Tells.end(e: R.End(), +vs: Vs(), +u: Mm.Buffers) -> Bool:
  match e:
    case Some{Me.St{+ws, _}}:
      Tells.one(ws, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u), u, 34) && Tells.one(ws, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u), u, 38)
    case None{}:
      True{}

# only for the host of many lanes (Gives of ./model.bend): no other one leaves 65536 there
def Turn.tells(+vs: Vs(), +u: Mm.Buffers) -> Bool:
  Tells.end(R.Run(Ma.Turn(), 0, 0, vs, u), vs, u)

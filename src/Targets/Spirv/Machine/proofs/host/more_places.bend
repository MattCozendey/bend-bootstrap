# Where a turn of a function stores, and three words that it leaves
# =================================================================
#
# Turn.more of ./more.bend does not say these, and Words.law of ../../../Build/proofs/lanes_more_whole.bend is false without them (handover/worker/words_case.bend has the machines). Turn.places has the form of Turn.more, and is for the same turns.
#
#   places   a store in control below the word 64 is one of these: the words 0, 3 and 4 of an operation for the host; the word 0 of a jump that gives nothing, which is then a stop; the word 16 of an operation that makes a cell; the two words of the register that Op.set names
#   aims     in the first lane: the store that reaches the high half of the count of the watched frames begins at its low half
#   pages    in the first lane: the register 17 gets what the word 34 has

import Base
import ../../impl.bend as Ma
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Model/shared/memory.bend as Mm
import ../run.bend as R
import ../together.bend as T
import ./more.bend as Mo

def Vs() -> Data:
  List<&2, U32>

def Front(+i: U32) -> Bool:
  U32.is_eq(0, i) || (U32.is_eq(3, i) || U32.is_eq(4, i))

def Stop(+ws: Vs()) -> Bool:
  Mo.Is(Mo.Var(ws, Ma.Many.var()), 0) && (Mo.Op.is(ws, Ma.Op.goto{}) || Mo.Op.is(ws, Ma.Op.goto_one{}))

# one of the two words of the register that the turn sets
def Put(+ws: Vs(), +i: U32) -> Bool:
  U32.is_le(16, i) && (Mo.Is(Mo.Var(ws, Ma.PD()), U32.shrn(i, 1n)) && Mo.Op.is(ws, Ma.Op.set{}))

def Spot(+ws: Vs(), +i: U32) -> Bool:
  Bool.not(U32.is_lt(i, 64)) || ((Front(i) && Mo.Op.is(ws, Ma.Op.host{})) || ((U32.is_eq(0, i) && Stop(ws)) || ((U32.is_eq(16, i) && Mo.Op.is(ws, Ma.Op.new{})) || Put(ws, i))))

def Place.one(t: T.Touch, +ws: Vs()) -> Bool:
  match t:
    case T.Touch{True{}, +b, +i}:
      Bool.not(U32.is_eq(b, 0)) || Spot(ws, i)
    case T.Touch{False{}, _, _}:
      True{}

def Places(ts: T.Touches(), +ws: Vs()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Place.one(t, ws) && Places(rest, ws)

# U has the half where the store begins
def Aims(c: Maybe<&2, Nat>, +ts: T.Touches(), +ws: Vs()) -> Bool:
  match c:
    case Some{+a}:
      Mo.Then(Mo.Stores(ts, Mo.High.at(a)), Mo.Is(Mo.Var(ws, Ma.U()), U32.shln(U32.from_nat(a), 1n)))
    case None{}:
      True{}

def Pages(+ws: Vs(), +u: Mm.Buffers) -> Bool:
  Mo.Then(Mo.Op.is(ws, Ma.Op.set{}) && Mo.Is(Mo.Var(ws, Ma.PD()), 17), Mo.Same(Me.Read(u, 0, 34), Mo.Var(ws, Ma.XL())))

def Ask(a: Mo.Asks, +u: Mm.Buffers, +ws: Vs(), +ts: T.Touches()) -> Bool:
  match a:
    case Mo.Asks{_, helper, count, _, _}:
      Places(ts, ws) && Mo.Then(Bool.not(helper), Aims(count, ts, ws) && Pages(ws, u))

def Ask.end(e: R.End(), +a: Mo.Asks, +vs: Vs(), +u: Mm.Buffers) -> Bool:
  match e:
    case Some{Me.St{+ws, _}}:
      Ask(a, u, ws, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u))
    case None{}:
      True{}

def Turn.places(+a: Mo.Asks, +vs: Vs(), +u: Mm.Buffers) -> Bool:
  Ask.end(R.Run(Ma.Turn(), 0, 0, vs, u), a, vs, u)

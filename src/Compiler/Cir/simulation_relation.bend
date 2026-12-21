# compiler: the state relation of the simulation
# ===============================================
#
# The model's run, inside run's body (or inside a helper function), holds a
# Cir state st when its memory is {pages, limit, grows, bytes} with Inv: the
# book's cells (RC from cell 1) and the machine's own (RC from first to next)
# read from the bytes as Cir.Cells.get gives them (4 fields, 16 bytes each),
# mem[8] holds free, mem[12] holds next, bytes >= 16 * next are zero while
# outn == 0 (ZT), the input's bytes read from a and the output's from
# 16 * next (RB), and the bounds of the numbers (Bounds) hold. The queries
# give what the code of an expression reads.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr
import ../need_big.bend as N
import ./instrs_round_trip.bend as I
import ./module_round_trip.bend as M
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z

# Kit
# ---

# a U32 with a property, as Data
def EXU(-B: U32 -> Data) -> Data:
  Sigma<&2, &2, U32, x => B(x)>

def some.inj(-x: U32, -y: U32, e: {Some{x} == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Some{x}, Some{y}, e)

def is.some(x: Maybe<&2, U32>) -> Data:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def none.some(-y: U32, e: {None{} == Some{y} : Maybe<&2, U32>}) -> Empty:
  %Equal.sym(Maybe<&2, U32>, None{}, Some{y}, e) : is.some(_)
  Unit{}

def is.some8(x: Maybe<&2, Word(8n)>) -> Data:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def none.some8(-y: Word(8n), e: {None{} == Some{y} : Maybe<&2, Word(8n)>}) -> Empty:
  %Equal.sym(Maybe<&2, Word(8n)>, None{}, Some{y}, e) : is.some8(_)
  Unit{}

# Zero tails of Wasm.Bytes
# ------------------------
#
# B.zfrom(st, n, w, m) holds when every byte in the n-bit trie m at address
# >= w (st = False) or > w (st = True) is Word.zero(8n).

def z.and.i(a: Bool, b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

def z.cmp.hi(st: Bool, c: Cmp) -> Bool:
  match st:
    case False{}:
      Cmp.is_ge(c)
    case True{}:
      Cmp.is_gt(c)

def z.cmp.lo(st: Bool, c: Cmp) -> Bool:
  match st:
    case False{}:
      Cmp.is_lt(c)
    case True{}:
      Cmp.is_le(c)

def z.cmp.mono(st1: Bool, st2: Bool, c: Cmp) -> Bool:
  match st1 st2:
    case True{} False{}:
      Cmp.is_lt(c)
    case _ _:
      Cmp.is_le(c)

def z.fin.hi(st: Bool, ab: Bool, wb: Bool, c: Cmp) ->
  {z.cmp.hi(st, Word.cmp.fin(ab, wb, c)) == z.cmp.hi(Bool.pick(Bool, ab, Bool.and(st, wb), Bool.or(st, wb)), c) : Bool}:
  match st ab wb c:
    case False{} False{} False{} LT{}: {==}
    case False{} False{} False{} EQ{}: {==}
    case False{} False{} False{} GT{}: {==}
    case False{} False{} True{} LT{}: {==}
    case False{} False{} True{} EQ{}: {==}
    case False{} False{} True{} GT{}: {==}
    case False{} True{} False{} LT{}: {==}
    case False{} True{} False{} EQ{}: {==}
    case False{} True{} False{} GT{}: {==}
    case False{} True{} True{} LT{}: {==}
    case False{} True{} True{} EQ{}: {==}
    case False{} True{} True{} GT{}: {==}
    case True{} False{} False{} LT{}: {==}
    case True{} False{} False{} EQ{}: {==}
    case True{} False{} False{} GT{}: {==}
    case True{} False{} True{} LT{}: {==}
    case True{} False{} True{} EQ{}: {==}
    case True{} False{} True{} GT{}: {==}
    case True{} True{} False{} LT{}: {==}
    case True{} True{} False{} EQ{}: {==}
    case True{} True{} False{} GT{}: {==}
    case True{} True{} True{} LT{}: {==}
    case True{} True{} True{} EQ{}: {==}
    case True{} True{} True{} GT{}: {==}

def z.fin.lo(st: Bool, ab: Bool, wb: Bool, c: Cmp) ->
  {z.cmp.lo(st, Word.cmp.fin(ab, wb, c)) == z.cmp.lo(Bool.pick(Bool, ab, Bool.and(st, wb), Bool.or(st, wb)), c) : Bool}:
  match st ab wb c:
    case False{} False{} False{} LT{}: {==}
    case False{} False{} False{} EQ{}: {==}
    case False{} False{} False{} GT{}: {==}
    case False{} False{} True{} LT{}: {==}
    case False{} False{} True{} EQ{}: {==}
    case False{} False{} True{} GT{}: {==}
    case False{} True{} False{} LT{}: {==}
    case False{} True{} False{} EQ{}: {==}
    case False{} True{} False{} GT{}: {==}
    case False{} True{} True{} LT{}: {==}
    case False{} True{} True{} EQ{}: {==}
    case False{} True{} True{} GT{}: {==}
    case True{} False{} False{} LT{}: {==}
    case True{} False{} False{} EQ{}: {==}
    case True{} False{} False{} GT{}: {==}
    case True{} False{} True{} LT{}: {==}
    case True{} False{} True{} EQ{}: {==}
    case True{} False{} True{} GT{}: {==}
    case True{} True{} False{} LT{}: {==}
    case True{} True{} False{} EQ{}: {==}
    case True{} True{} False{} GT{}: {==}
    case True{} True{} True{} LT{}: {==}
    case True{} True{} True{} EQ{}: {==}
    case True{} True{} True{} GT{}: {==}

def z.fin.mono.lo(st1: Bool, st2: Bool, b1: Bool, b2: Bool, c: Cmp,
  e: {z.cmp.mono(st1, st2, Word.cmp.fin(b1, b2, c)) == True{} : Bool}) ->
  {z.cmp.mono(Bool.or(st1, b1), Bool.or(st2, b2), c) == True{} : Bool}:
  match st1 st2 b1 b2 c:
    case False{} False{} False{} False{} LT{}: {==}
    case False{} False{} False{} False{} EQ{}: {==}
    case False{} False{} False{} False{} GT{}: e
    case False{} False{} False{} True{} LT{}: {==}
    case False{} False{} False{} True{} EQ{}: {==}
    case False{} False{} False{} True{} GT{}: e
    case False{} False{} True{} False{} LT{}: {==}
    case False{} False{} True{} False{} EQ{}: Empty.absurd({False{} == True{} : Bool}, N.false_ne_true(e))
    case False{} False{} True{} False{} GT{}: e
    case False{} False{} True{} True{} LT{}: {==}
    case False{} False{} True{} True{} EQ{}: {==}
    case False{} False{} True{} True{} GT{}: e
    case False{} True{} False{} False{} LT{}: {==}
    case False{} True{} False{} False{} EQ{}: {==}
    case False{} True{} False{} False{} GT{}: e
    case False{} True{} False{} True{} LT{}: {==}
    case False{} True{} False{} True{} EQ{}: {==}
    case False{} True{} False{} True{} GT{}: e
    case False{} True{} True{} False{} LT{}: {==}
    case False{} True{} True{} False{} EQ{}: {==}
    case False{} True{} True{} False{} GT{}: e
    case False{} True{} True{} True{} LT{}: {==}
    case False{} True{} True{} True{} EQ{}: {==}
    case False{} True{} True{} True{} GT{}: e
    case True{} False{} False{} False{} LT{}: {==}
    case True{} False{} False{} False{} EQ{}: e
    case True{} False{} False{} False{} GT{}: e
    case True{} False{} False{} True{} LT{}: {==}
    case True{} False{} False{} True{} EQ{}: {==}
    case True{} False{} False{} True{} GT{}: e
    case True{} False{} True{} False{} LT{}: {==}
    case True{} False{} True{} False{} EQ{}: e
    case True{} False{} True{} False{} GT{}: e
    case True{} False{} True{} True{} LT{}: {==}
    case True{} False{} True{} True{} EQ{}: {==}
    case True{} False{} True{} True{} GT{}: e
    case True{} True{} False{} False{} LT{}: {==}
    case True{} True{} False{} False{} EQ{}: {==}
    case True{} True{} False{} False{} GT{}: e
    case True{} True{} False{} True{} LT{}: {==}
    case True{} True{} False{} True{} EQ{}: {==}
    case True{} True{} False{} True{} GT{}: e
    case True{} True{} True{} False{} LT{}: {==}
    case True{} True{} True{} False{} EQ{}: {==}
    case True{} True{} True{} False{} GT{}: e
    case True{} True{} True{} True{} LT{}: {==}
    case True{} True{} True{} True{} EQ{}: {==}
    case True{} True{} True{} True{} GT{}: e

def z.fin.mono.hi(st1: Bool, st2: Bool, b1: Bool, b2: Bool, c: Cmp,
  e: {z.cmp.mono(st1, st2, Word.cmp.fin(b1, b2, c)) == True{} : Bool}) ->
  {z.cmp.mono(Bool.and(st1, b1), Bool.and(st2, b2), c) == True{} : Bool}:
  match st1 st2 b1 b2 c:
    case False{} False{} False{} False{} LT{}: {==}
    case False{} False{} False{} False{} EQ{}: {==}
    case False{} False{} False{} False{} GT{}: e
    case False{} False{} False{} True{} LT{}: {==}
    case False{} False{} False{} True{} EQ{}: {==}
    case False{} False{} False{} True{} GT{}: e
    case False{} False{} True{} False{} LT{}: {==}
    case False{} False{} True{} False{} EQ{}: {==}
    case False{} False{} True{} False{} GT{}: e
    case False{} False{} True{} True{} LT{}: {==}
    case False{} False{} True{} True{} EQ{}: {==}
    case False{} False{} True{} True{} GT{}: e
    case False{} True{} False{} False{} LT{}: {==}
    case False{} True{} False{} False{} EQ{}: {==}
    case False{} True{} False{} False{} GT{}: e
    case False{} True{} False{} True{} LT{}: {==}
    case False{} True{} False{} True{} EQ{}: {==}
    case False{} True{} False{} True{} GT{}: e
    case False{} True{} True{} False{} LT{}: {==}
    case False{} True{} True{} False{} EQ{}: {==}
    case False{} True{} True{} False{} GT{}: e
    case False{} True{} True{} True{} LT{}: {==}
    case False{} True{} True{} True{} EQ{}: {==}
    case False{} True{} True{} True{} GT{}: e
    case True{} False{} False{} False{} LT{}: {==}
    case True{} False{} False{} False{} EQ{}: {==}
    case True{} False{} False{} False{} GT{}: e
    case True{} False{} False{} True{} LT{}: {==}
    case True{} False{} False{} True{} EQ{}: {==}
    case True{} False{} False{} True{} GT{}: e
    case True{} False{} True{} False{} LT{}: {==}
    case True{} False{} True{} False{} EQ{}: e
    case True{} False{} True{} False{} GT{}: e
    case True{} False{} True{} True{} LT{}: {==}
    case True{} False{} True{} True{} EQ{}: e
    case True{} False{} True{} True{} GT{}: e
    case True{} True{} False{} False{} LT{}: {==}
    case True{} True{} False{} False{} EQ{}: {==}
    case True{} True{} False{} False{} GT{}: e
    case True{} True{} False{} True{} LT{}: {==}
    case True{} True{} False{} True{} EQ{}: {==}
    case True{} True{} False{} True{} GT{}: e
    case True{} True{} True{} False{} LT{}: {==}
    case True{} True{} True{} False{} EQ{}: Empty.absurd({False{} == True{} : Bool}, N.false_ne_true(e))
    case True{} True{} True{} False{} GT{}: e
    case True{} True{} True{} True{} LT{}: {==}
    case True{} True{} True{} True{} EQ{}: {==}
    case True{} True{} True{} True{} GT{}: e

def B.zfrom(n: Nat, w: Word(n), +st: Bool, m: Wa.Wasm.Bytes) -> Bool:
  match n w:
    case 0n WNil{}:
      match st:
        case True{}:
          True{}
        case False{}:
          match m:
            case Wa.Wasm.Bytes.zero{}:
              True{}
            case Wa.Wasm.Bytes.byte{b}:
              Cmp.is_eq(Word.cmp(8n, b, Word.zero(8n)))
            case Wa.Wasm.Bytes.node{_, _}:
              True{}
    case 1n+(+p) WCon{+wb, +wt}:
      match m:
        case Wa.Wasm.Bytes.zero{}:
          True{}
        case Wa.Wasm.Bytes.byte{_}:
          True{}
        case Wa.Wasm.Bytes.node{lo, hi}:
          B.zfrom(p, wt, Bool.or(st, wb), lo) && B.zfrom(p, wt, Bool.and(st, wb), hi)

def zfrom.zero(n: Nat, w: Word(n), st: Bool) -> {B.zfrom(n, w, st, Wa.Wasm.Bytes.zero{}) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      match st:
        case True{}: {==}
        case False{}: {==}
    case 1n+_ WCon{_, _}:
      {==}

def zfrom.get(+n: Nat, +w: Word(n), +a: Word(n), +st: Bool, +m: Wa.Wasm.Bytes,
  hz: {B.zfrom(n, w, st, m) == True{} : Bool}, hc: {z.cmp.hi(st, Word.cmp(n, a, w)) == True{} : Bool}) ->
  {Y.B.get(n, a, m) == Word.zero(8n) : Word(8n)}:
  match n w a:
    case 0n WNil{} WNil{}:
      match st:
        case True{}:
          Empty.absurd({Y.B.get(0n, WNil{}, m) == Word.zero(8n) : Word(8n)}, N.false_ne_true(hc))
        case False{}:
          match m:
            case Wa.Wasm.Bytes.zero{}: {==}
            case Wa.Wasm.Bytes.byte{+b}: Y.W.eq(8n, b, Word.zero(8n), hz)
            case Wa.Wasm.Bytes.node{_, _}: {==}
    case 1n+(+p) WCon{+wb, +wt} WCon{ab, +at}:
      match ab m:
        case False{} Wa.Wasm.Bytes.zero{}: {==}
        case True{} Wa.Wasm.Bytes.zero{}: {==}
        case False{} Wa.Wasm.Bytes.byte{_}: {==}
        case True{} Wa.Wasm.Bytes.byte{_}: {==}
        case False{} Wa.Wasm.Bytes.node{+lo, +hi}:
          zfrom.get(p, wt, at, Bool.or(st, wb), lo,
            I.and.l(B.zfrom(p, wt, Bool.or(st, wb), lo), B.zfrom(p, wt, Bool.and(st, wb), hi), hz),
            Equal.trans(Bool, z.cmp.hi(Bool.or(st, wb), Word.cmp(p, at, wt)), z.cmp.hi(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), True{},
              Equal.sym(Bool, z.cmp.hi(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), z.cmp.hi(Bool.or(st, wb), Word.cmp(p, at, wt)), z.fin.hi(st, False{}, wb, Word.cmp(p, at, wt))), hc))
        case True{} Wa.Wasm.Bytes.node{+lo, +hi}:
          zfrom.get(p, wt, at, Bool.and(st, wb), hi,
            I.and.r(B.zfrom(p, wt, Bool.or(st, wb), lo), B.zfrom(p, wt, Bool.and(st, wb), hi), hz),
            Equal.trans(Bool, z.cmp.hi(Bool.and(st, wb), Word.cmp(p, at, wt)), z.cmp.hi(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), True{},
              Equal.sym(Bool, z.cmp.hi(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), z.cmp.hi(Bool.and(st, wb), Word.cmp(p, at, wt)), z.fin.hi(st, True{}, wb, Word.cmp(p, at, wt))), hc))

def zfrom.set(+n: Nat, +w: Word(n), +a: Word(n), +st: Bool, +m: Wa.Wasm.Bytes, +b: Word(8n),
  +hz: {B.zfrom(n, w, st, m) == True{} : Bool}, hc: {z.cmp.lo(st, Word.cmp(n, a, w)) == True{} : Bool}) ->
  {B.zfrom(n, w, st, Wa.Wasm.Bytes.set(n, a, m, b)) == True{} : Bool}:
  match n w a:
    case 0n WNil{} WNil{}:
      match st:
        case True{}:
          {==}
        case False{}:
          Empty.absurd({B.zfrom(0n, WNil{}, False{}, Wa.Wasm.Bytes.byte{b}) == True{} : Bool}, N.false_ne_true(hc))
    case 1n+(+p) WCon{+wb, +wt} WCon{ab, +at}:
      match ab m:
        case False{} Wa.Wasm.Bytes.node{+lo, +hi}:
          z.and.i(B.zfrom(p, wt, Bool.or(st, wb), Wa.Wasm.Bytes.set(p, at, lo, b)), B.zfrom(p, wt, Bool.and(st, wb), hi),
            zfrom.set(p, wt, at, Bool.or(st, wb), lo, b,
              I.and.l(B.zfrom(p, wt, Bool.or(st, wb), lo), B.zfrom(p, wt, Bool.and(st, wb), hi), hz),
              Equal.trans(Bool, z.cmp.lo(Bool.or(st, wb), Word.cmp(p, at, wt)), z.cmp.lo(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), True{},
                Equal.sym(Bool, z.cmp.lo(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), z.cmp.lo(Bool.or(st, wb), Word.cmp(p, at, wt)), z.fin.lo(st, False{}, wb, Word.cmp(p, at, wt))), hc)),
            I.and.r(B.zfrom(p, wt, Bool.or(st, wb), lo), B.zfrom(p, wt, Bool.and(st, wb), hi), hz))
        case True{} Wa.Wasm.Bytes.node{+lo, +hi}:
          z.and.i(B.zfrom(p, wt, Bool.or(st, wb), lo), B.zfrom(p, wt, Bool.and(st, wb), Wa.Wasm.Bytes.set(p, at, hi, b)),
            I.and.l(B.zfrom(p, wt, Bool.or(st, wb), lo), B.zfrom(p, wt, Bool.and(st, wb), hi), hz),
            zfrom.set(p, wt, at, Bool.and(st, wb), hi, b,
              I.and.r(B.zfrom(p, wt, Bool.or(st, wb), lo), B.zfrom(p, wt, Bool.and(st, wb), hi), hz),
              Equal.trans(Bool, z.cmp.lo(Bool.and(st, wb), Word.cmp(p, at, wt)), z.cmp.lo(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), True{},
                Equal.sym(Bool, z.cmp.lo(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), z.cmp.lo(Bool.and(st, wb), Word.cmp(p, at, wt)), z.fin.lo(st, True{}, wb, Word.cmp(p, at, wt))), hc)))
        case False{} Wa.Wasm.Bytes.zero{}:
          z.and.i(B.zfrom(p, wt, Bool.or(st, wb), Wa.Wasm.Bytes.set(p, at, Wa.Wasm.Bytes.zero{}, b)), B.zfrom(p, wt, Bool.and(st, wb), Wa.Wasm.Bytes.zero{}),
            zfrom.set(p, wt, at, Bool.or(st, wb), Wa.Wasm.Bytes.zero{}, b, zfrom.zero(p, wt, Bool.or(st, wb)),
              Equal.trans(Bool, z.cmp.lo(Bool.or(st, wb), Word.cmp(p, at, wt)), z.cmp.lo(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), True{},
                Equal.sym(Bool, z.cmp.lo(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), z.cmp.lo(Bool.or(st, wb), Word.cmp(p, at, wt)), z.fin.lo(st, False{}, wb, Word.cmp(p, at, wt))), hc)),
            zfrom.zero(p, wt, Bool.and(st, wb)))
        case True{} Wa.Wasm.Bytes.zero{}:
          z.and.i(B.zfrom(p, wt, Bool.or(st, wb), Wa.Wasm.Bytes.zero{}), B.zfrom(p, wt, Bool.and(st, wb), Wa.Wasm.Bytes.set(p, at, Wa.Wasm.Bytes.zero{}, b)),
            zfrom.zero(p, wt, Bool.or(st, wb)),
            zfrom.set(p, wt, at, Bool.and(st, wb), Wa.Wasm.Bytes.zero{}, b, zfrom.zero(p, wt, Bool.and(st, wb)),
              Equal.trans(Bool, z.cmp.lo(Bool.and(st, wb), Word.cmp(p, at, wt)), z.cmp.lo(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), True{},
                Equal.sym(Bool, z.cmp.lo(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), z.cmp.lo(Bool.and(st, wb), Word.cmp(p, at, wt)), z.fin.lo(st, True{}, wb, Word.cmp(p, at, wt))), hc)))
        case False{} Wa.Wasm.Bytes.byte{_}:
          z.and.i(B.zfrom(p, wt, Bool.or(st, wb), Wa.Wasm.Bytes.set(p, at, Wa.Wasm.Bytes.zero{}, b)), B.zfrom(p, wt, Bool.and(st, wb), Wa.Wasm.Bytes.zero{}),
            zfrom.set(p, wt, at, Bool.or(st, wb), Wa.Wasm.Bytes.zero{}, b, zfrom.zero(p, wt, Bool.or(st, wb)),
              Equal.trans(Bool, z.cmp.lo(Bool.or(st, wb), Word.cmp(p, at, wt)), z.cmp.lo(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), True{},
                Equal.sym(Bool, z.cmp.lo(st, Word.cmp.fin(False{}, wb, Word.cmp(p, at, wt))), z.cmp.lo(Bool.or(st, wb), Word.cmp(p, at, wt)), z.fin.lo(st, False{}, wb, Word.cmp(p, at, wt))), hc)),
            zfrom.zero(p, wt, Bool.and(st, wb)))
        case True{} Wa.Wasm.Bytes.byte{_}:
          z.and.i(B.zfrom(p, wt, Bool.or(st, wb), Wa.Wasm.Bytes.zero{}), B.zfrom(p, wt, Bool.and(st, wb), Wa.Wasm.Bytes.set(p, at, Wa.Wasm.Bytes.zero{}, b)),
            zfrom.zero(p, wt, Bool.or(st, wb)),
            zfrom.set(p, wt, at, Bool.and(st, wb), Wa.Wasm.Bytes.zero{}, b, zfrom.zero(p, wt, Bool.and(st, wb)),
              Equal.trans(Bool, z.cmp.lo(Bool.and(st, wb), Word.cmp(p, at, wt)), z.cmp.lo(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), True{},
                Equal.sym(Bool, z.cmp.lo(st, Word.cmp.fin(True{}, wb, Word.cmp(p, at, wt))), z.cmp.lo(Bool.and(st, wb), Word.cmp(p, at, wt)), z.fin.lo(st, True{}, wb, Word.cmp(p, at, wt))), hc)))

def zfrom.mono(+n: Nat, +w1: Word(n), +w2: Word(n), +st1: Bool, +st2: Bool, +m: Wa.Wasm.Bytes,
  +hz: {B.zfrom(n, w1, st1, m) == True{} : Bool}, +hc: {z.cmp.mono(st1, st2, Word.cmp(n, w1, w2)) == True{} : Bool}) ->
  {B.zfrom(n, w2, st2, m) == True{} : Bool}:
  match n w1 w2:
    case 0n WNil{} WNil{}:
      match st1 st2:
        case False{} False{}: hz
        case False{} True{}: {==}
        case True{} True{}: {==}
        case True{} False{}: Empty.absurd({B.zfrom(0n, WNil{}, False{}, m) == True{} : Bool}, N.false_ne_true(hc))
    case 1n+(+p) WCon{+b1, +t1} WCon{+b2, +t2}:
      match m:
        case Wa.Wasm.Bytes.zero{}: {==}
        case Wa.Wasm.Bytes.byte{_}: {==}
        case Wa.Wasm.Bytes.node{+lo, +hi}:
          z.and.i(B.zfrom(p, t2, Bool.or(st2, b2), lo), B.zfrom(p, t2, Bool.and(st2, b2), hi),
            zfrom.mono(p, t1, t2, Bool.or(st1, b1), Bool.or(st2, b2), lo,
              I.and.l(B.zfrom(p, t1, Bool.or(st1, b1), lo), B.zfrom(p, t1, Bool.and(st1, b1), hi), hz),
              z.fin.mono.lo(st1, st2, b1, b2, Word.cmp(p, t1, t2), hc)),
            zfrom.mono(p, t1, t2, Bool.and(st1, b1), Bool.and(st2, b2), hi,
              I.and.r(B.zfrom(p, t1, Bool.or(st1, b1), lo), B.zfrom(p, t1, Bool.and(st1, b1), hi), hz),
              z.fin.mono.hi(st1, st2, b1, b2, Word.cmp(p, t1, t2), hc)))

def ZGe(m: Wa.Wasm.Bytes, a: U32) -> Bool:
  match a:
    case U32{w}:
      B.zfrom(32n, w, False{}, m)

def ZGe.zero(+a: U32) -> {ZGe(Wa.Wasm.Bytes.zero{}, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      zfrom.zero(32n, w, False{})

def ZGe.R8(+m: Wa.Wasm.Bytes, +w: U32, +a: U32,
  hz: {ZGe(m, w) == True{} : Bool}, hc: {U32.is_ge(a, w) == True{} : Bool}) ->
  {Y.R8(m, a) == Word.zero(8n) : Word(8n)}:
  match w a:
    case U32{+ww} U32{+aw}:
      zfrom.get(32n, ww, aw, False{}, m, hz, hc)

def ZGe.V32(+m: Wa.Wasm.Bytes, +w: U32, +a: U32,
  +hz: {ZGe(m, w) == True{} : Bool},
  h0: {U32.is_ge(a, w) == True{} : Bool}, h1: {U32.is_ge(U32.add(a, 1), w) == True{} : Bool},
  h2: {U32.is_ge(U32.add(a, 2), w) == True{} : Bool}, h3: {U32.is_ge(U32.add(a, 3), w) == True{} : Bool}) ->
  {Y.V32(m, a) == 0 : U32}:
  Equal.trans(U32, Y.V32(m, a), Y.V4(Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0,
    Y.V4.cong(Y.R8(m, a), Y.R8(m, U32.add(a, 1)), Y.R8(m, U32.add(a, 2)), Y.R8(m, U32.add(a, 3)),
      Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n),
      ZGe.R8(m, w, a, hz, h0), ZGe.R8(m, w, U32.add(a, 1), hz, h1),
      ZGe.R8(m, w, U32.add(a, 2), hz, h2), ZGe.R8(m, w, U32.add(a, 3), hz, h3)), {==})

def ZGe.write8(+m: Wa.Wasm.Bytes, +w: U32, +a: U32, +b: Word(8n),
  hz: {ZGe(m, w) == True{} : Bool}, hc: {U32.is_lt(a, w) == True{} : Bool}) ->
  {ZGe(Wa.Wasm.write8(m, a, b), w) == True{} : Bool}:
  match w a:
    case U32{+ww} U32{+aw}:
      zfrom.set(32n, ww, aw, False{}, m, b, hz, hc)

def ZGe.write32(+m: Wa.Wasm.Bytes, +w: U32, +a: U32, +v: U32,
  +hz: {ZGe(m, w) == True{} : Bool},
  h0: {U32.is_lt(a, w) == True{} : Bool}, h1: {U32.is_lt(U32.add(a, 1), w) == True{} : Bool},
  h2: {U32.is_lt(U32.add(a, 2), w) == True{} : Bool}, h3: {U32.is_lt(U32.add(a, 3), w) == True{} : Bool}) ->
  {ZGe(Wa.Wasm.write32(m, a, v), w) == True{} : Bool}:
  +m1 = Wa.Wasm.write8(m, a, Sd.Byte.from_u32(v))
  +m2 = Wa.Wasm.write8(m1, U32.add(a, 1), Sd.Byte.from_u32(U32.shrn(v, 8n)))
  +m3 = Wa.Wasm.write8(m2, U32.add(a, 2), Sd.Byte.from_u32(U32.shrn(v, 16n)))
  +hz1 = ZGe.write8(m, w, a, Sd.Byte.from_u32(v), hz, h0)
  +hz2 = ZGe.write8(m1, w, U32.add(a, 1), Sd.Byte.from_u32(U32.shrn(v, 8n)), hz1, h1)
  +hz3 = ZGe.write8(m2, w, U32.add(a, 2), Sd.Byte.from_u32(U32.shrn(v, 16n)), hz2, h2)
  ZGe.write8(m3, w, U32.add(a, 3), Sd.Byte.from_u32(U32.shrn(v, 24n)), hz3, h3)

def ZGe.mono(+m: Wa.Wasm.Bytes, +w1: U32, +w2: U32,
  hz: {ZGe(m, w1) == True{} : Bool}, hc: {U32.is_le(w1, w2) == True{} : Bool}) ->
  {ZGe(m, w2) == True{} : Bool}:
  match w1 w2:
    case U32{+ww1} U32{+ww2}:
      zfrom.mono(32n, ww1, ww2, False{}, False{}, m, hz, hc)

def ZT.lt(b: Bool, +nx: U32, +m: Wa.Wasm.Bytes) -> Data:
  match b:
    case True{}:
      {ZGe(m, Cr.Cir.at(nx)) == True{} : Bool}
    case False{}:
      Unit

def ZT(o: Nat, +nx: U32, +m: Wa.Wasm.Bytes) -> Data:
  match o:
    case 0n:
      ZT.lt(U32.is_lt(nx, 268435456), nx, m)
    case 1n+_:
      Unit

# The configurations
# ------------------

# run's locals: its two parameters, then status, next, outn, tmp, need and
# addr, then the registers
def Loc(+a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +nd: U32, +ad: U32, +rg: List<&2, U32>) -> List<&2, U32>:
  Con{a, Con{n, Con{s, Con{nx, Con{on, Con{t, Con{nd, Con{ad, rg}}}}}}}}

# a running call stack with top frame (code, ls, res, stk, loc) over callers
def Cfg(+code: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory) -> S.MStep:
  S.MStep.next{Con{Wa.Wasm.Frame{code, ls, res, stk, loc}, callers}, mem}

def St(+rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) -> Cr.Cir.State:
  Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}

# The views of the memory
# -----------------------

# the first byte of field j of the cell c
def at.f(+c: U32, +j: Nat) -> U32:
  U32.add(Cr.Cir.at(c), U32.shln(U32.from_nat(j), 2n))

# the cell c, as the bytes hold it (4 fields, 16 bytes)
def RCell(+m: Wa.Wasm.Bytes, +c: U32) -> Cr.Cir.Cell:
  Cr.Cir.Cell{Y.V32(m, at.f(c, 0n)), Y.V32(m, at.f(c, 1n)), Y.V32(m, at.f(c, 2n)), Y.V32(m, at.f(c, 3n))}

# q cells from c, as the bytes hold them
def RC(q: Nat, +m: Wa.Wasm.Bytes, +c: U32) -> List<&2, Cr.Cir.Cell>:
  match q:
    case 0n:
      Nil{}
    case 1n+p:
      Con{RCell(m, c), RC(p, m, U32.inc(c))}

# q cells from c, as Cir has them
def GC(q: Nat, +cl: Cr.Cir.Cells, +c: U32) -> List<&2, Cr.Cir.Cell>:
  match q:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Cr.Cir.Cells.get(cl, c), GC(p, cl, U32.inc(c))}

# q bytes from x
def RB(q: Nat, +m: Wa.Wasm.Bytes, +x: U32) -> List<&2, Word(8n)>:
  match q:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Y.R8(m, x), RB(p, m, U32.inc(x))}

# The relation
# ------------

# 2^16 × the pages: the memory's bytes
def PB(+pg: U32) -> Nat:
  N.D(16n, U32.to_nat(pg))

# no cell, or the cells up to next fit in B bytes
def CF(q: Nat, +NX: Nat, +B: Nat) -> Data:
  match q:
    case 0n:
      Unit
    case 1n+_:
      N.Le(N.D(4n, NX), B)

# no output, or the output after 16 × next fits in B bytes
def OF(o: Nat, +NX: Nat, +B: Nat) -> Data:
  match o:
    case 0n:
      Unit
    case 1n+p:
      N.Le(Nat.add(N.D(4n, NX), 1n+p), B)

# the numbers' bounds, with P = 2^28 and G = 2^16, kept as variables:
# the book's cells, the input's end at most 2^32 - 16, in the memory, and
# before the first cell of the machine; next at most P; the cells and the
# output in the memory; the limit at most G pages, and the pages at most the
# limit
def Bounds(+P: Nat, +G: Nat, +a: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +on: U32) -> Data:
  +A = U32.to_nat(a)
  +NX = U32.to_nat(nx)
  +FI = U32.to_nat(fi)
  +K = U32.to_nat(im)
  +E = Nat.add(A, List.length(&2, Word(8n), inp))
  S.P2(S.P2(S.P2({A == N.D(4n, 1n+K) : Nat}, N.Le(2n+K, P)), S.P2(N.Le(Nat.add(16n, E), N.D(4n, P)), N.Le(E, PB(pg)))),
       S.P2(S.P2(N.Le(E, N.D(4n, FI)), N.Le(NX, P)),
            S.P2(S.P2(CF(Nat.sub(NX, FI), NX, PB(pg)), OF(U32.to_nat(on), NX, PB(pg))),
                 S.P2(N.Le(U32.to_nat(lm), G), N.Le(U32.to_nat(pg), U32.to_nat(lm))))))

# what the state of a run holds, beside its locals: the input's address a and
# length n, the cells, the input's bytes, the output's, mem[8] = free,
# mem[12] = next, the zero tail above 16 * next while outn == 0, and Bounds
def Inv(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes) -> Data:
  +NX = U32.to_nat(nx)
  +FI = U32.to_nat(fi)
  +K = U32.to_nat(im)
  +L = List.length(&2, Word(8n), inp)
  S.P2(S.P2(S.P2({a == Cr.Cir.input.at(im) : U32}, {n == Cr.Wasm.encode.len(Word(8n), inp) : U32}),
            S.P2({RC(K, m, 1) == GC(K, cl, 1) : List<&2, Cr.Cir.Cell>}, {RB(L, m, a) == inp : List<&2, Word(8n)>})),
       S.P2(S.P2(N.Le(FI, NX), {RC(Nat.sub(NX, FI), m, fi) == GC(Nat.sub(NX, FI), cl, fi) : List<&2, Cr.Cir.Cell>}),
            S.P2(S.P2({RB(U32.to_nat(on), m, Cr.Cir.at(nx)) == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>},
                      S.P2({Y.V32(m, 8) == fr : U32}, {Y.V32(m, 12) == nx : U32})),
                 S.P2(ZT(U32.to_nat(on), nx, m), Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)))))

# The parts of the relation
# -------------------------

def inv.ea(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {a == Cr.Cir.input.at(im) : U32}:
  (h0, h1) = hI
  (h00, h01) = h0
  (ea, en) = h00
  ea

def inv.book(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {RC(U32.to_nat(im), m, 1) == GC(U32.to_nat(im), cl, 1) : List<&2, Cr.Cir.Cell>}:
  (h0, h1) = hI
  (h00, h01) = h0
  (hb, hi) = h01
  hb

def inv.inp(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {RB(List.length(&2, Word(8n), inp), m, a) == inp : List<&2, Word(8n)>}:
  (h0, h1) = hI
  (h00, h01) = h0
  (hb, hi) = h01
  hi

def inv.fle(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  N.Le(U32.to_nat(fi), U32.to_nat(nx)):
  (h0, h1) = hI
  (h10, h11) = h1
  (hf, hm) = h10
  hf

def inv.mach(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {RC(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), m, fi) == GC(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), cl, fi) : List<&2, Cr.Cir.Cell>}:
  (h0, h1) = hI
  (h10, h11) = h1
  (hf, hm) = h10
  hm

def inv.out(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {RB(U32.to_nat(on), m, Cr.Cir.at(nx)) == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>}:
  (h0, h1) = hI
  (h10, h11) = h1
  (h110, h111) = h11
  (ho, hfn) = h110
  ho

def inv.free(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {Y.V32(m, 8) == fr : U32}:
  (h0, h1) = hI
  (h10, h11) = h1
  (h110, h111) = h11
  (ho, hfn) = h110
  (hfr, hnx) = hfn
  hfr

def inv.next(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {Y.V32(m, 12) == nx : U32}:
  (h0, h1) = hI
  (h10, h11) = h1
  (h110, h111) = h11
  (ho, hfn) = h110
  (hfr, hnx) = hfn
  hnx

def inv.zt(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  ZT(U32.to_nat(on), nx, m):
  (h0, h1) = hI
  (h10, h11) = h1
  (h110, h111) = h11
  (hzt, hb) = h111
  hzt

def inv.bounds(-P: Nat, -G: Nat, -a: U32, -n: U32, -cl: Cr.Cir.Cells, -fr: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32,
  -inp: List<&2, Word(8n)>, -ou: List<&2, Word(8n)>, -on: U32, -m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  Bounds(P, G, a, nx, fi, im, pg, lm, inp, on):
  (h0, h1) = hI
  (h10, h11) = h1
  (h110, h111) = h11
  (hzt, hb) = h111
  hb

# The bounds, one by one

def b.a(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> {U32.to_nat(a) == N.D(4n, 1n+U32.to_nat(im)) : Nat}:
  (x0, x1) = hB
  (x00, x01) = x0
  (y0, y1) = x00
  y0

def b.k(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(2n+U32.to_nat(im), P):
  (x0, x1) = hB
  (x00, x01) = x0
  (y0, y1) = x00
  y1

def b.e16(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(Nat.add(16n, Nat.add(U32.to_nat(a), List.length(&2, Word(8n), inp))), N.D(4n, P)):
  (x0, x1) = hB
  (x00, x01) = x0
  (y0, y1) = x01
  y0

def b.epb(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(Nat.add(U32.to_nat(a), List.length(&2, Word(8n), inp)), PB(pg)):
  (x0, x1) = hB
  (x00, x01) = x0
  (y0, y1) = x01
  y1

def b.efi(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(Nat.add(U32.to_nat(a), List.length(&2, Word(8n), inp)), N.D(4n, U32.to_nat(fi))):
  (x0, x1) = hB
  (x10, x11) = x1
  (y0, y1) = x10
  y0

def b.nx(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(U32.to_nat(nx), P):
  (x0, x1) = hB
  (x10, x11) = x1
  (y0, y1) = x10
  y1

def b.cf(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> CF(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), U32.to_nat(nx), PB(pg)):
  (x0, x1) = hB
  (x10, x11) = x1
  (y0, y1) = x11
  (z0, z1) = y0
  z0

def b.of(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> OF(U32.to_nat(on), U32.to_nat(nx), PB(pg)):
  (x0, x1) = hB
  (x10, x11) = x1
  (y0, y1) = x11
  (z0, z1) = y0
  z1

def b.lm(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(U32.to_nat(lm), G):
  (x0, x1) = hB
  (x10, x11) = x1
  (y0, y1) = x11
  (z0, z1) = y1
  z0

def b.pg(-P: Nat, -G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(U32.to_nat(pg), U32.to_nat(lm)):
  (x0, x1) = hB
  (x10, x11) = x1
  (y0, y1) = x11
  (z0, z1) = y1
  z1

# Elements of the views
# ---------------------

def hd.cell(l: List<&2, Cr.Cir.Cell>) -> Cr.Cir.Cell:
  match l:
    case Nil{}:
      Cr.Cir.Cell.zero()
    case Con{h, _}:
      h

def tl.cell(l: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  match l:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

# the cell j of two equal views
def view.at(q: Nat, +m: Wa.Wasm.Bytes, +cl: Cr.Cir.Cells, +c: U32, j: Nat, h: N.Le(1n+j, q),
  e: {RC(q, m, c) == GC(q, cl, c) : List<&2, Cr.Cir.Cell>}) -> {RCell(m, Z.incn(j, c)) == Cr.Cir.Cells.get(cl, Z.incn(j, c)) : Cr.Cir.Cell}:
  match q j:
    case 0n _:
      Empty.absurd({RCell(m, Z.incn(j, c)) == Cr.Cir.Cells.get(cl, Z.incn(j, c)) : Cr.Cir.Cell}, h)
    case 1n+p 0n:
      Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.Cell, l => hd.cell(l), RC(1n+p, m, c), GC(1n+p, cl, c), e)
    case 1n+p 1n+i:
      view.at(p, m, cl, U32.inc(c), i, h,
        Equal.cong(List<&2, Cr.Cir.Cell>, List<&2, Cr.Cir.Cell>, l => tl.cell(l), RC(1n+p, m, c), GC(1n+p, cl, c), e))

# the byte j of a view
def RB.get(q: Nat, +m: Wa.Wasm.Bytes, +c: U32, j: Nat, h: N.Le(1n+j, q)) ->
  {List.get(&2, Word(8n), RB(q, m, c), j) == Some{Y.R8(m, Z.incn(j, c))} : Maybe<&2, Word(8n)>}:
  match q j:
    case 0n _:
      Empty.absurd({List.get(&2, Word(8n), RB(0n, m, c), j) == Some{Y.R8(m, Z.incn(j, c))} : Maybe<&2, Word(8n)>}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+i:
      RB.get(p, m, U32.inc(c), i, h)

# an element of a list is below its length
def get.lt(l: List<&2, Word(8n)>, j: Nat, -b: Word(8n), e: {List.get(&2, Word(8n), l, j) == Some{b} : Maybe<&2, Word(8n)>}) ->
  N.Le(1n+j, List.length(&2, Word(8n), l)):
  match l j:
    case Nil{} _:
      Empty.absurd(N.Le(1n+j, 0n), none.some8(b, e))
    case Con{h, +t} 0n:
      N.le_zero(List.length(&2, Word(8n), t))
    case Con{h, t} 1n+i:
      get.lt(t, i, b, e)

# field k of a cell, as the bytes hold it (k <= 3)
def rcell.get(+m: Wa.Wasm.Bytes, +i: U32, k: Nat, hk: {Nat.is_le(k, 3n) == True{} : Bool}) ->
  {Cr.Cir.Cell.get(k, RCell(m, i)) == Y.V32(m, U32.add(Cr.Cir.at(i), U32.shln(U32.from_nat(k), 2n))) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+k1:
      match k1:
        case 0n:
          {==}
        case 1n+k2:
          match k2:
            case 0n:
              {==}
            case 1n+k3:
              match k3:
                case 0n:
                  {==}
                case 1n+k4:
                  Empty.absurd({Cr.Cir.Cell.get(4n+k4, RCell(m, i)) == Y.V32(m, U32.add(Cr.Cir.at(i), U32.shln(U32.from_nat(4n+k4), 2n))) : U32},
                    N.false_ne_true(hk))

# Numbers
# -------

def sub0(x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

def succ.sub(+x: Nat, h: N.Le(1n, x)) -> {1n+Nat.sub(x, 1n) == x : Nat}:
  match x:
    case 0n:
      Empty.absurd({1n+Nat.sub(0n, 1n) == 0n : Nat}, h)
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(p, 0n), p, sub0(p))

# f <= i < x gives i - f < x - f
def sub.lt(+f: Nat, +i: Nat, +x: Nat, h1: N.Le(f, i), h2: N.Le(1n+i, x)) -> N.Le(1n+Nat.sub(i, f), Nat.sub(x, f)):
  match f:
    case 0n:
      N.le_rw_r(1n+Nat.sub(i, 0n), x, Nat.sub(x, 0n), Equal.sym(Nat, Nat.sub(x, 0n), x, sub0(x)),
        N.le_rw_l(1n+i, 1n+Nat.sub(i, 0n), x, Equal.cong(Nat, Nat, z => 1n+z, i, Nat.sub(i, 0n), Equal.sym(Nat, Nat.sub(i, 0n), i, sub0(i))), h2))
    case 1n+g:
      match i x:
        case 0n _:
          Empty.absurd(N.Le(1n+Nat.sub(0n, 1n+g), Nat.sub(x, 1n+g)), h1)
        case 1n+j 0n:
          Empty.absurd(N.Le(1n+Nat.sub(1n+j, 1n+g), Nat.sub(0n, 1n+g)), h2)
        case 1n+j 1n+y:
          sub.lt(g, j, y, h1, h2)

# Shift-left exactness on n-bit words
def shl.pout(n: Nat, c: Bool, w: Word(n)) -> Bool:
  match n:
    case 0n:
      c
    case 1n+p:
      match w:
        case WCon{b, t}:
          shl.pout(p, b, t)

def shl.put.fin(+s: Bool, +c: Bool, +V: Nat, +D0: Nat, +R: Nat,
  ih: {Nat.add(V, D0) == Nat.add(Z.H.bn(c), Nat.double(R)) : Nat}) ->
  {Nat.add(Nat.add(Z.H.bn(s), Nat.double(V)), Nat.double(D0)) == Nat.add(Z.H.bn(s), Nat.double(Nat.add(Z.H.bn(c), Nat.double(R)))) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(Z.H.bn(s), Nat.double(V)), Nat.double(D0)),
    Nat.add(Z.H.bn(s), Nat.add(Nat.double(V), Nat.double(D0))),
    Nat.add(Z.H.bn(s), Nat.double(Nat.add(Z.H.bn(c), Nat.double(R)))),
    Z.add.assoc(Z.H.bn(s), Nat.double(V), Nat.double(D0)),
    Equal.cong(Nat, Nat, z => Nat.add(Z.H.bn(s), z), Nat.add(Nat.double(V), Nat.double(D0)), Nat.double(Nat.add(Z.H.bn(c), Nat.double(R))),
      Equal.trans(Nat, Nat.add(Nat.double(V), Nat.double(D0)), Nat.double(Nat.add(V, D0)), Nat.double(Nat.add(Z.H.bn(c), Nat.double(R))),
        Z.H.dd(V, D0), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(V, D0), Nat.add(Z.H.bn(c), Nat.double(R)), ih))))

def shl.put(+n: Nat, +c: Bool, +w: Word(n)) ->
  {Nat.add(Word.to_nat(n, Word.shl.put(n, c, w)), N.D(n, Z.H.bn(shl.pout(n, c, w)))) == Nat.add(Z.H.bn(c), Nat.double(Word.to_nat(n, w))) : Nat}:
  match n:
    case 0n:
      match c w:
        case False{} WNil{}: {==}
        case True{} WNil{}: {==}
    case 1n+p:
      match c w:
        case False{} WCon{False{}, +t}:
          shl.put.fin(False{}, False{}, Word.to_nat(p, Word.shl.put(p, False{}, t)), N.D(p, Z.H.bn(shl.pout(p, False{}, t))), Word.to_nat(p, t), shl.put(p, False{}, t))
        case False{} WCon{True{}, +t}:
          shl.put.fin(False{}, True{}, Word.to_nat(p, Word.shl.put(p, True{}, t)), N.D(p, Z.H.bn(shl.pout(p, True{}, t))), Word.to_nat(p, t), shl.put(p, True{}, t))
        case True{} WCon{False{}, +t}:
          shl.put.fin(True{}, False{}, Word.to_nat(p, Word.shl.put(p, False{}, t)), N.D(p, Z.H.bn(shl.pout(p, False{}, t))), Word.to_nat(p, t), shl.put(p, False{}, t))
        case True{} WCon{True{}, +t}:
          shl.put.fin(True{}, True{}, Word.to_nat(p, Word.shl.put(p, True{}, t)), N.D(p, Z.H.bn(shl.pout(p, True{}, t))), Word.to_nat(p, t), shl.put(p, True{}, t))

def shl.sout(n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          shl.pout(p, b, t)

def shl.val(+n: Nat, +w: Word(n)) ->
  {Nat.add(Word.to_nat(n, Word.shl(n, w)), N.D(n, Z.H.bn(shl.sout(n, w)))) == Nat.double(Word.to_nat(n, w)) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          shl.put.fin(False{}, False{}, Word.to_nat(p, Word.shl.put(p, False{}, t)), N.D(p, Z.H.bn(shl.pout(p, False{}, t))), Word.to_nat(p, t), shl.put(p, False{}, t))
        case WCon{True{}, +t}:
          shl.put.fin(False{}, True{}, Word.to_nat(p, Word.shl.put(p, True{}, t)), N.D(p, Z.H.bn(shl.pout(p, True{}, t))), Word.to_nat(p, t), shl.put(p, True{}, t))

def D.zero(n: Nat) -> {N.D(n, 0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), N.D(p, 0n), 0n, D.zero(p))

def shl.noc(o: Bool, +n: Nat, +V: Nat, +S0: Nat, e: {Nat.add(V, N.D(n, Z.H.bn(o))) == S0 : Nat}, h: N.Le(1n+S0, Z.H.W(n))) -> {V == S0 : Nat}:
  match o:
    case False{}:
      Equal.trans(Nat, V, Nat.add(V, 0n), S0, Equal.sym(Nat, Nat.add(V, 0n), V, N.add_zero(V)),
        Equal.trans(Nat, Nat.add(V, 0n), Nat.add(V, N.D(n, 0n)), S0,
          Equal.cong(Nat, Nat, z => Nat.add(V, z), 0n, N.D(n, 0n), Equal.sym(Nat, N.D(n, 0n), 0n, D.zero(n))), e))
    case True{}:
      +h1 = N.le_rw_r(Z.H.W(n), Nat.add(V, Z.H.W(n)), S0, e, N.le_add_l(V, Z.H.W(n)))
      Empty.absurd({V == S0 : Nat}, N.not_succ_le(S0, N.le_trans(1n+S0, Z.H.W(n), S0, h, h1)))

def shl.ex(+n: Nat, +w: Word(n), h: N.Le(1n+Nat.double(Word.to_nat(n, w)), Z.H.W(n))) ->
  {Word.to_nat(n, Word.shl(n, w)) == Nat.double(Word.to_nat(n, w)) : Nat}:
  shl.noc(shl.sout(n, w), n, Word.to_nat(n, Word.shl(n, w)), Nat.double(Word.to_nat(n, w)), shl.val(n, w), h)

def shlj(j: Nat, +n: Nat, w: Word(n)) -> Word(n):
  match j:
    case 0n:
      w
    case 1n+q:
      Word.shl(n, shlj(q, n, w))

def le.double(+x: Nat) -> N.Le(x, Nat.double(x)):
  match x:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), le.double(p))

def shlj.ex(+j: Nat, +n: Nat, +w: Word(n), +h: N.Le(1n+N.D(j, Word.to_nat(n, w)), Z.H.W(n))) ->
  {Word.to_nat(n, shlj(j, n, w)) == N.D(j, Word.to_nat(n, w)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+q:
      +X = Word.to_nat(n, w)
      +Y0 = N.D(q, X)
      +sq = shlj(q, n, w)
      +ih = shlj.ex(q, n, w, N.le_trans(1n+Y0, 1n+Nat.double(Y0), Z.H.W(n), le.double(Y0), h))
      Equal.trans(Nat, Word.to_nat(n, Word.shl(n, sq)), Nat.double(Word.to_nat(n, sq)), Nat.double(Y0),
        shl.ex(n, sq, N.le_rw_l(1n+Nat.double(Y0), 1n+Nat.double(Word.to_nat(n, sq)), Z.H.W(n),
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Y0, Word.to_nat(n, sq), Equal.sym(Nat, Word.to_nat(n, sq), Y0, ih)), h)),
        Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(n, sq), Y0, ih))

# 16 × w is exact on an n-bit word when w < P and 16 * P = W = 2^n
def at.nat.w(+n: Nat, +w: Word(n), +P: Nat, +W: Nat, +hW: {W == Z.H.W(n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  hc: N.Le(1n+Word.to_nat(n, w), P)) -> {Word.to_nat(n, shlj(4n, n, w)) == N.D(4n, Word.to_nat(n, w)) : Nat}:
  +I = Word.to_nat(n, w)
  +h0 = N.le_trans(1n+N.D(4n, I), 16n+N.D(4n, I), W, Z.le.add_r(1n, 16n, N.D(4n, I), Unit{}),
    N.le_rw_r(16n+N.D(4n, I), N.D(4n, P), W, hP, M.D_mono(4n, 1n+I, P, hc)))
  shlj.ex(4n, n, w, N.le_rw_r(1n+N.D(4n, I), W, Z.H.W(n), hW, h0))

# 16 × c is exact on U32 when c < P = 2^28 (N.D(4n, P) == W == 2^32)
def at.nat(+c: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  hc: N.Le(1n+U32.to_nat(c), P)) -> {U32.to_nat(Cr.Cir.at(c)) == N.D(4n, U32.to_nat(c)) : Nat}:
  match c:
    case U32{+w}:
      at.nat.w(32n, w, P, W, hW, hP, hc)

# The cells that the machine may use
# ----------------------------------

def qf.cell.if(b1: Bool, +P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +i: U32, +e1: {Bool.and(Bool.not(U32.is_zero(i)), U32.is_le(i, im)) == b1 : Bool},
  +hc: {Bool.or(b1, Bool.and(U32.is_le(fi, i), U32.is_lt(i, nx))) == True{} : Bool}) ->
  {RCell(m, i) == Cr.Cir.Cells.get(cl, i) : Cr.Cir.Cell}:
  match b1:
    case True{}:
      +hnz = I.and.l(Bool.not(U32.is_zero(i)), U32.is_le(i, im), e1)
      +hle = I.and.r(Bool.not(U32.is_zero(i)), U32.is_le(i, im), e1)
      +I1 = Z.nz.of(i, Z.not.t(U32.is_zero(i), hnz))
      +K = U32.to_nat(im)
      +j = Nat.sub(U32.to_nat(i), 1n)
      +hj = N.le_rw_l(U32.to_nat(i), 1n+j, K, Equal.sym(Nat, 1n+j, U32.to_nat(i), succ.sub(U32.to_nat(i), I1)), Z.le.of(i, im, hle))
      +va = view.at(K, m, cl, 1, j, hj, inv.book(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
      +ei = Z.incn.one(i, I1)
      Equal.trans(Cr.Cir.Cell, RCell(m, i), RCell(m, Z.incn(j, 1)), Cr.Cir.Cells.get(cl, i),
        Equal.cong(U32, Cr.Cir.Cell, z => RCell(m, z), i, Z.incn(j, 1), Equal.sym(U32, Z.incn(j, 1), i, ei)),
        Equal.trans(Cr.Cir.Cell, RCell(m, Z.incn(j, 1)), Cr.Cir.Cells.get(cl, Z.incn(j, 1)), Cr.Cir.Cells.get(cl, i), va,
          Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(cl, z), Z.incn(j, 1), i, ei)))
    case False{}:
      +hfi = Z.le.of(fi, i, I.and.l(U32.is_le(fi, i), U32.is_lt(i, nx), hc))
      +hnx = Z.lt.of(i, nx, I.and.r(U32.is_le(fi, i), U32.is_lt(i, nx), hc))
      +FI = U32.to_nat(fi)
      +j = Nat.sub(U32.to_nat(i), FI)
      +hj = sub.lt(FI, U32.to_nat(i), U32.to_nat(nx), hfi, hnx)
      +va = view.at(Nat.sub(U32.to_nat(nx), FI), m, cl, fi, j, hj, inv.mach(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
      +ei = Z.incn.sub(i, fi, hfi)
      Equal.trans(Cr.Cir.Cell, RCell(m, i), RCell(m, Z.incn(j, fi)), Cr.Cir.Cells.get(cl, i),
        Equal.cong(U32, Cr.Cir.Cell, z => RCell(m, z), i, Z.incn(j, fi), Equal.sym(U32, Z.incn(j, fi), i, ei)),
        Equal.trans(Cr.Cir.Cell, RCell(m, Z.incn(j, fi)), Cr.Cir.Cells.get(cl, Z.incn(j, fi)), Cr.Cir.Cells.get(cl, i), va,
          Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(cl, z), Z.incn(j, fi), i, ei)))

# The memory's accesses
# ---------------------

# the memory is at most 2^32
def pb.le(-P: Nat, +G: Nat, -a: U32, -nx: U32, -fi: U32, -im: U32, +pg: U32, +lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Bounds(P, G, a, nx, fi, im, pg, lm, inp, on), +W: Nat, hG: {N.D(16n, G) == W : Nat}) -> N.Le(PB(pg), W):
  +PG = U32.to_nat(pg)
  +h1 = N.le_trans(PG, U32.to_nat(lm), G, b.pg(P, G, a, nx, fi, im, pg, lm, inp, on, hB), b.lm(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
  N.le_rw_r(N.D(16n, PG), N.D(16n, G), W, hG, M.D_mono(16n, PG, G, h1))

# no cell is left when q >= 1
def cf.use(q: Nat, +NX: Nat, +B: Nat, h: CF(q, NX, B), hq: N.Le(1n, q)) -> N.Le(N.D(4n, NX), B):
  match q:
    case 0n:
      Empty.absurd(N.Le(N.D(4n, NX), B), hq)
    case 1n+r:
      h

# the offset of field k and its four bytes are within the 16-byte cell
def off.le(k: Nat, hk: {Nat.is_le(k, 3n) == True{} : Bool}) -> N.Le(Nat.add(U32.to_nat(U32.shln(U32.from_nat(k), 2n)), 4n), 16n):
  match k:
    case 0n:
      Unit{}
    case 1n+k1:
      match k1:
        case 0n:
          Unit{}
        case 1n+k2:
          match k2:
            case 0n:
              Unit{}
            case 1n+k3:
              match k3:
                case 0n:
                  Unit{}
                case 1n+k4:
                  Empty.absurd(N.Le(Nat.add(U32.to_nat(U32.shln(U32.from_nat(4n+k4), 2n)), 4n), 16n), N.false_ne_true(hk))

# a field of the cell i is inside the memory, when the cells up to NB fit
def in.cell(+P: Nat, +pg: U32, +i: U32, +k: Nat, +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +NB: Nat, h1: N.Le(1n+U32.to_nat(i), NB),
  h2: N.Le(N.D(4n, NB), PB(pg)), hIP: N.Le(1n+U32.to_nat(i), P), hb: N.Le(PB(pg), W)) ->
  {Wa.Wasm.inside(pg, Cr.Cir.at(i), U32.shln(U32.from_nat(k), 2n), 4) == True{} : Bool}:
  +I = U32.to_nat(i)
  +T = U32.to_nat(Cr.Cir.at(i))
  +o = U32.shln(U32.from_nat(k), 2n)
  +O = U32.to_nat(o)
  +et = at.nat(i, P, W, hW, hP, hIP)
  +s1 = Equal.trans(Nat, Nat.add(Nat.add(T, O), 4n), Nat.add(T, Nat.add(O, 4n)), Nat.add(N.D(4n, I), Nat.add(O, 4n)),
    Z.add.assoc(T, O, 4n), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(O, 4n)), T, N.D(4n, I), et))
  +l1 = N.add_mono(N.D(4n, I), N.D(4n, I), Nat.add(O, 4n), 16n, N.le_refl(N.D(4n, I)), off.le(k, hk))
  +l2 = N.le_rw_r(Nat.add(N.D(4n, I), Nat.add(O, 4n)), Nat.add(N.D(4n, I), 16n), N.D(4n, 1n+I), Z.add.comm(N.D(4n, I), 16n), l1)
  +l3 = N.le_trans(Nat.add(N.D(4n, I), Nat.add(O, 4n)), N.D(4n, 1n+I), PB(pg), l2,
    N.le_trans(N.D(4n, 1n+I), N.D(4n, NB), PB(pg), M.D_mono(4n, 1n+I, NB, h1), h2))
  Z.inside.le(pg, Cr.Cir.at(i), o, 4, W, hW, Unit{},
    N.le_rw_l(Nat.add(N.D(4n, I), Nat.add(O, 4n)), Nat.add(Nat.add(T, O), 4n), PB(pg),
      Equal.sym(Nat, Nat.add(Nat.add(T, O), 4n), Nat.add(N.D(4n, I), Nat.add(O, 4n)), s1), l3), hb)

def qi.cell.if(b1: Bool, +P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hG: {N.D(16n, G) == W : Nat},
  +i: U32, +k: Nat, +hk: {Nat.is_le(k, 3n) == True{} : Bool},
  +e1: {Bool.and(Bool.not(U32.is_zero(i)), U32.is_le(i, im)) == b1 : Bool},
  +hc: {Bool.or(b1, Bool.and(U32.is_le(fi, i), U32.is_lt(i, nx))) == True{} : Bool}) ->
  {Wa.Wasm.inside(pg, Cr.Cir.at(i), U32.shln(U32.from_nat(k), 2n), 4) == True{} : Bool}:
  match b1:
    case True{}:
      +hB = inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hb = pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
      +hle = I.and.r(Bool.not(U32.is_zero(i)), U32.is_le(i, im), e1)
      +IK = Z.le.of(i, im, hle)
      +K = U32.to_nat(im)
      +A = U32.to_nat(a)
      +E = Nat.add(A, List.length(&2, Word(8n), inp))
      +h2 = N.le_rw_l(A, N.D(4n, 1n+K), PB(pg), b.a(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
        N.le_trans(A, E, PB(pg), N.le_add_r(A, List.length(&2, Word(8n), inp)), b.epb(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
      +hIP = N.le_trans(1n+U32.to_nat(i), 1n+K, P, IK, N.weaken(1n+K, P, b.k(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
      in.cell(P, pg, i, k, hk, W, hW, hP, 1n+K, IK, h2, hIP, hb)
    case False{}:
      +hB = inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hb = pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
      +hfi = Z.le.of(fi, i, I.and.l(U32.is_le(fi, i), U32.is_lt(i, nx), hc))
      +hnx = Z.lt.of(i, nx, I.and.r(U32.is_le(fi, i), U32.is_lt(i, nx), hc))
      +FI = U32.to_nat(fi)
      +NX = U32.to_nat(nx)
      +j = Nat.sub(U32.to_nat(i), FI)
      +hj = sub.lt(FI, U32.to_nat(i), NX, hfi, hnx)
      +hq = N.le_trans(1n, 1n+j, Nat.sub(NX, FI), N.le_zero(j), hj)
      +h2 = cf.use(Nat.sub(NX, FI), NX, PB(pg), b.cf(P, G, a, nx, fi, im, pg, lm, inp, on, hB), hq)
      +hIP = N.le_trans(1n+U32.to_nat(i), NX, P, hnx, b.nx(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
      in.cell(P, pg, i, k, hk, W, hW, hP, NX, hnx, h2, hIP, hb)

# Queries
# -------

# a field of a cell that the machine may use is inside the memory
def q.field.in(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hG: {N.D(16n, G) == W : Nat},
  +i: U32, +k: Nat, +hc: {Cr.Cir.is_cell(i, im, fi, nx) == True{} : Bool}, +hk: {Nat.is_le(k, 3n) == True{} : Bool}) ->
  {Wa.Wasm.inside(pg, Cr.Cir.at(i), U32.shln(U32.from_nat(k), 2n), 4) == True{} : Bool}:
  qi.cell.if(Bool.and(Bool.not(U32.is_zero(i)), U32.is_le(i, im)), P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI,
    W, hW, hP, hG, i, k, hk, {==}, hc)

# a field of a cell that the machine may use holds what Cir says
def q.field.val(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +i: U32, +k: Nat, hc: {Cr.Cir.is_cell(i, im, fi, nx) == True{} : Bool}, hk: {Nat.is_le(k, 3n) == True{} : Bool}) ->
  {Y.V32(m, U32.add(Cr.Cir.at(i), U32.shln(U32.from_nat(k), 2n))) == Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cl, i)) : U32}:
  Equal.trans(U32, Y.V32(m, U32.add(Cr.Cir.at(i), U32.shln(U32.from_nat(k), 2n))), Cr.Cir.Cell.get(k, RCell(m, i)),
    Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cl, i)),
    Equal.sym(U32, Cr.Cir.Cell.get(k, RCell(m, i)), Y.V32(m, U32.add(Cr.Cir.at(i), U32.shln(U32.from_nat(k), 2n))), rcell.get(m, i, k, hk)),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(k, z), RCell(m, i), Cr.Cir.Cells.get(cl, i),
      qf.cell.if(Bool.and(Bool.not(U32.is_zero(i)), U32.is_le(i, im)), P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, i, {==}, hc)))

# a byte of the input is inside the memory
def q.byte.in(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +x: U32, +b: Word(8n), +hb: {List.get(&2, Word(8n), inp, U32.to_nat(x)) == Some{b} : Maybe<&2, Word(8n)>}) ->
  {Wa.Wasm.inside(pg, U32.add(x, a), 0, 1) == True{} : Bool}:
  +hB = inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +X = U32.to_nat(x)
  +A = U32.to_nat(a)
  +L = List.length(&2, Word(8n), inp)
  +XA = Nat.add(X, A)
  +hL = get.lt(inp, X, b, hb)
  +t1 = N.le_rw_r(1n+XA, Nat.add(L, A), Nat.add(A, L), Z.add.comm(L, A), Z.le.add_r(1n+X, L, A, hL))
  +t3 = N.le_trans(1n+XA, Nat.add(A, L), PB(pg), t1, b.epb(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
  +hb2 = pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
  +ex = Z.u32.add_ex(x, a, W, hW, N.le_trans(1n+XA, PB(pg), W, t3, hb2))
  +Q = U32.to_nat(U32.add(x, a))
  +eq = Equal.trans(Nat, Nat.add(Nat.add(Q, 0n), 1n), Nat.add(Q, 1n), 1n+XA,
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.add(Q, 0n), Q, N.add_zero(Q)),
    Equal.trans(Nat, Nat.add(Q, 1n), Nat.add(XA, 1n), 1n+XA, Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Q, XA, ex), Z.add.comm(XA, 1n)))
  Z.inside.le(pg, U32.add(x, a), 0, 1, W, hW, Unit{},
    N.le_rw_l(1n+XA, Nat.add(Nat.add(Q, 0n), 1n), PB(pg), Equal.sym(Nat, Nat.add(Nat.add(Q, 0n), 1n), 1n+XA, eq), t3), hb2)

# a byte of the input holds what Cir says
def q.byte.val(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +x: U32, +b: Word(8n), +hb: {List.get(&2, Word(8n), inp, U32.to_nat(x)) == Some{b} : Maybe<&2, Word(8n)>}) ->
  {Y.R8(m, U32.add(U32.add(x, a), 0)) == b : Word(8n)}:
  +X = U32.to_nat(x)
  +L = List.length(&2, Word(8n), inp)
  +hL = get.lt(inp, X, b, hb)
  +e1 = Equal.trans(Maybe<&2, Word(8n)>, Some{Y.R8(m, Z.incn(X, a))}, List.get(&2, Word(8n), RB(L, m, a), X), Some{b},
    Equal.sym(Maybe<&2, Word(8n)>, List.get(&2, Word(8n), RB(L, m, a), X), Some{Y.R8(m, Z.incn(X, a))}, RB.get(L, m, a, X, hL)),
    Equal.trans(Maybe<&2, Word(8n)>, List.get(&2, Word(8n), RB(L, m, a), X), List.get(&2, Word(8n), inp, X), Some{b},
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, Word(8n)>, l => List.get(&2, Word(8n), l, X), RB(L, m, a), inp,
        inv.inp(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)), hb))
  +ex = Equal.trans(U32, U32.add(U32.add(x, a), 0), U32.add(x, a), Z.incn(X, a), Y.U32.add_zero(U32.add(x, a)),
    Equal.trans(U32, U32.add(x, a), U32.add(U32.from_nat(X), a), Z.incn(X, a),
      Equal.cong(U32, U32, z => U32.add(z, a), x, U32.from_nat(X), Equal.sym(U32, U32.from_nat(X), x, Z.from.to(x))),
      Equal.sym(U32, Z.incn(X, a), U32.add(U32.from_nat(X), a), Z.incn.add(X, a))))
  Equal.trans(Word(8n), Y.R8(m, U32.add(U32.add(x, a), 0)), Y.R8(m, Z.incn(X, a)), b,
    Equal.cong(U32, Word(8n), z => Y.R8(m, z), U32.add(U32.add(x, a), 0), Z.incn(X, a), ex),
    Equal.cong(Maybe<&2, Word(8n)>, Word(8n), z => Maybe.default(&2, Word(8n), z, Word.zero(8n)), Some{Y.R8(m, Z.incn(X, a))}, Some{b}, e1))

# the input's length is n
def q.size(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, hI: Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {n == Cr.Wasm.encode.len(Word(8n), inp) : U32}:
  (h0, h1) = hI
  (h00, h01) = h0
  (ea, en) = h00
  en

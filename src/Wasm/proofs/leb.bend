import Base
import ../../Shared/shared.bend as Sd
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old
import ./facts.bend as F

# LEB128
# ======
#
# The old decoder's LEB128 numbers (Wasm/i32/impl.bend), of 32 bits, are the
# decoder's (decode.bend), on every list of bytes. Each byte gives 7 bits,
# so the widths that a read goes through are 4 + 7j: 32, 25, 18, 11 and 4
# (uleb.go, at the end); the last is the width of a fifth byte.

# 7j
def M(j: Nat) -> Nat:
  match j:
    case 0n:
      0n
    case 1n+i:
      7n+M(i)

# the low k bits of the n bits of w, 0 past them
def ext(k: Nat, n: Nat, w: Word(n)) -> Word(k):
  match k n:
    case 0n _:
      WNil{}
    case 1n+q 0n:
      WCon{False{}, ext(q, 0n, WNil{})}
    case 1n+q 1n+p:
      match w:
        case WCon{h, t}:
          WCon{h, ext(q, p, t)}

# the decoder's number of n bits, as the old decoder's U32
def uv(n: Nat, m: Maybe<&2, Dc.Wasm.Decoded<Word(n)>>) -> Maybe<&2, Old.Wasm.Decoded<U32>>:
  match m:
    case None{}:
      None{}
    case Some{Dc.Wasm.Decoded{w, r}}:
      Some{Old.Wasm.Decoded{U32{ext(32n, n, w)}, r}}

def ext.zero(k: Nat, n: Nat) -> {ext(k, n, Word.zero(n)) == Word.zero(k) : Word(k)}:
  match k n:
    case 0n _:
      {==}
    case 1n+(+q) 0n:
      %ext.zero(q, 0n) : {WCon{False{}, ext(q, 0n, WNil{})} == WCon{False{}, _} : Word(1n+q)}
      {==}
    case 1n+(+q) 1n+(+p):
      %ext.zero(q, p) : {WCon{False{}, ext(q, p, Word.zero(p))} == WCon{False{}, _} : Word(1n+q)}
      {==}

def ext.same(n: Nat, w: Word(n)) -> {ext(n, n, w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+np:
      match w:
        case WCon{head, tail}:
          %Equal.sym(Word(np), ext(np, np, tail), tail, ext.same(np, tail)) :
            {WCon{head, _} == WCon{head, tail} : Word(1n+np)}
          {==}

def ext.low(k: Nat, -m: Nat, n: Nat, w: Word(n)) -> {Sd.Word.low(k, m, ext(Nat.add(k, m), n, w)) == ext(k, n, w) : Word(k)}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      match n:
        case 0n:
          %Equal.sym(Word(kp), Sd.Word.low(kp, m, ext(Nat.add(kp, m), 0n, WNil{})), ext(kp, 0n, WNil{}), ext.low(kp, m, 0n, WNil{})) :
            {WCon{False{}, _} == ext(1n+kp, 0n, w) : Word(1n+kp)}
          {==}
        case 1n+np:
          match w:
            case WCon{head, tail}:
              %Equal.sym(Word(kp), Sd.Word.low(kp, m, ext(Nat.add(kp, m), np, tail)), ext(kp, np, tail), ext.low(kp, m, np, tail)) :
                {WCon{head, _} == ext(1n+kp, 1n+np, WCon{head, tail}) : Word(1n+kp)}
              {==}

# a byte that goes on is from 2^7 up
def lt128.hi(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool) -> {U32.is_lt(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 128) == False{} : Bool}:
  match b0 b1 b2 b3 b4 b5 b6:
    case True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{}:
      {==}

# the low 7 bits of a byte that goes on, then the bits of e
def uleb.join(e: Word(32n), b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool) ->
  {U32.or(U32.and(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 127), U32.shln(U32{e}, 7n)) ==
    U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Sd.Word.low(25n, 7n, e)}}}}}}}} : U32}:
  match e:
    case WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{e4, WCon{e5, WCon{e6, WCon{e7, WCon{e8, WCon{e9, WCon{e10, WCon{e11, WCon{e12, WCon{e13, WCon{e14, WCon{e15, WCon{e16, WCon{e17, WCon{e18, WCon{e19, WCon{e20, WCon{e21, WCon{e22, WCon{e23, WCon{e24, WCon{e25, WCon{e26, WCon{e27, WCon{e28, WCon{e29, WCon{e30, WCon{e31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      match b0 b1 b2 b3 b4 b5 b6:
        case True{} True{} True{} True{} True{} True{} True{}:
          {==}
        case True{} True{} True{} True{} True{} True{} False{}:
          {==}
        case True{} True{} True{} True{} True{} False{} True{}:
          {==}
        case True{} True{} True{} True{} True{} False{} False{}:
          {==}
        case True{} True{} True{} True{} False{} True{} True{}:
          {==}
        case True{} True{} True{} True{} False{} True{} False{}:
          {==}
        case True{} True{} True{} True{} False{} False{} True{}:
          {==}
        case True{} True{} True{} True{} False{} False{} False{}:
          {==}
        case True{} True{} True{} False{} True{} True{} True{}:
          {==}
        case True{} True{} True{} False{} True{} True{} False{}:
          {==}
        case True{} True{} True{} False{} True{} False{} True{}:
          {==}
        case True{} True{} True{} False{} True{} False{} False{}:
          {==}
        case True{} True{} True{} False{} False{} True{} True{}:
          {==}
        case True{} True{} True{} False{} False{} True{} False{}:
          {==}
        case True{} True{} True{} False{} False{} False{} True{}:
          {==}
        case True{} True{} True{} False{} False{} False{} False{}:
          {==}
        case True{} True{} False{} True{} True{} True{} True{}:
          {==}
        case True{} True{} False{} True{} True{} True{} False{}:
          {==}
        case True{} True{} False{} True{} True{} False{} True{}:
          {==}
        case True{} True{} False{} True{} True{} False{} False{}:
          {==}
        case True{} True{} False{} True{} False{} True{} True{}:
          {==}
        case True{} True{} False{} True{} False{} True{} False{}:
          {==}
        case True{} True{} False{} True{} False{} False{} True{}:
          {==}
        case True{} True{} False{} True{} False{} False{} False{}:
          {==}
        case True{} True{} False{} False{} True{} True{} True{}:
          {==}
        case True{} True{} False{} False{} True{} True{} False{}:
          {==}
        case True{} True{} False{} False{} True{} False{} True{}:
          {==}
        case True{} True{} False{} False{} True{} False{} False{}:
          {==}
        case True{} True{} False{} False{} False{} True{} True{}:
          {==}
        case True{} True{} False{} False{} False{} True{} False{}:
          {==}
        case True{} True{} False{} False{} False{} False{} True{}:
          {==}
        case True{} True{} False{} False{} False{} False{} False{}:
          {==}
        case True{} False{} True{} True{} True{} True{} True{}:
          {==}
        case True{} False{} True{} True{} True{} True{} False{}:
          {==}
        case True{} False{} True{} True{} True{} False{} True{}:
          {==}
        case True{} False{} True{} True{} True{} False{} False{}:
          {==}
        case True{} False{} True{} True{} False{} True{} True{}:
          {==}
        case True{} False{} True{} True{} False{} True{} False{}:
          {==}
        case True{} False{} True{} True{} False{} False{} True{}:
          {==}
        case True{} False{} True{} True{} False{} False{} False{}:
          {==}
        case True{} False{} True{} False{} True{} True{} True{}:
          {==}
        case True{} False{} True{} False{} True{} True{} False{}:
          {==}
        case True{} False{} True{} False{} True{} False{} True{}:
          {==}
        case True{} False{} True{} False{} True{} False{} False{}:
          {==}
        case True{} False{} True{} False{} False{} True{} True{}:
          {==}
        case True{} False{} True{} False{} False{} True{} False{}:
          {==}
        case True{} False{} True{} False{} False{} False{} True{}:
          {==}
        case True{} False{} True{} False{} False{} False{} False{}:
          {==}
        case True{} False{} False{} True{} True{} True{} True{}:
          {==}
        case True{} False{} False{} True{} True{} True{} False{}:
          {==}
        case True{} False{} False{} True{} True{} False{} True{}:
          {==}
        case True{} False{} False{} True{} True{} False{} False{}:
          {==}
        case True{} False{} False{} True{} False{} True{} True{}:
          {==}
        case True{} False{} False{} True{} False{} True{} False{}:
          {==}
        case True{} False{} False{} True{} False{} False{} True{}:
          {==}
        case True{} False{} False{} True{} False{} False{} False{}:
          {==}
        case True{} False{} False{} False{} True{} True{} True{}:
          {==}
        case True{} False{} False{} False{} True{} True{} False{}:
          {==}
        case True{} False{} False{} False{} True{} False{} True{}:
          {==}
        case True{} False{} False{} False{} True{} False{} False{}:
          {==}
        case True{} False{} False{} False{} False{} True{} True{}:
          {==}
        case True{} False{} False{} False{} False{} True{} False{}:
          {==}
        case True{} False{} False{} False{} False{} False{} True{}:
          {==}
        case True{} False{} False{} False{} False{} False{} False{}:
          {==}
        case False{} True{} True{} True{} True{} True{} True{}:
          {==}
        case False{} True{} True{} True{} True{} True{} False{}:
          {==}
        case False{} True{} True{} True{} True{} False{} True{}:
          {==}
        case False{} True{} True{} True{} True{} False{} False{}:
          {==}
        case False{} True{} True{} True{} False{} True{} True{}:
          {==}
        case False{} True{} True{} True{} False{} True{} False{}:
          {==}
        case False{} True{} True{} True{} False{} False{} True{}:
          {==}
        case False{} True{} True{} True{} False{} False{} False{}:
          {==}
        case False{} True{} True{} False{} True{} True{} True{}:
          {==}
        case False{} True{} True{} False{} True{} True{} False{}:
          {==}
        case False{} True{} True{} False{} True{} False{} True{}:
          {==}
        case False{} True{} True{} False{} True{} False{} False{}:
          {==}
        case False{} True{} True{} False{} False{} True{} True{}:
          {==}
        case False{} True{} True{} False{} False{} True{} False{}:
          {==}
        case False{} True{} True{} False{} False{} False{} True{}:
          {==}
        case False{} True{} True{} False{} False{} False{} False{}:
          {==}
        case False{} True{} False{} True{} True{} True{} True{}:
          {==}
        case False{} True{} False{} True{} True{} True{} False{}:
          {==}
        case False{} True{} False{} True{} True{} False{} True{}:
          {==}
        case False{} True{} False{} True{} True{} False{} False{}:
          {==}
        case False{} True{} False{} True{} False{} True{} True{}:
          {==}
        case False{} True{} False{} True{} False{} True{} False{}:
          {==}
        case False{} True{} False{} True{} False{} False{} True{}:
          {==}
        case False{} True{} False{} True{} False{} False{} False{}:
          {==}
        case False{} True{} False{} False{} True{} True{} True{}:
          {==}
        case False{} True{} False{} False{} True{} True{} False{}:
          {==}
        case False{} True{} False{} False{} True{} False{} True{}:
          {==}
        case False{} True{} False{} False{} True{} False{} False{}:
          {==}
        case False{} True{} False{} False{} False{} True{} True{}:
          {==}
        case False{} True{} False{} False{} False{} True{} False{}:
          {==}
        case False{} True{} False{} False{} False{} False{} True{}:
          {==}
        case False{} True{} False{} False{} False{} False{} False{}:
          {==}
        case False{} False{} True{} True{} True{} True{} True{}:
          {==}
        case False{} False{} True{} True{} True{} True{} False{}:
          {==}
        case False{} False{} True{} True{} True{} False{} True{}:
          {==}
        case False{} False{} True{} True{} True{} False{} False{}:
          {==}
        case False{} False{} True{} True{} False{} True{} True{}:
          {==}
        case False{} False{} True{} True{} False{} True{} False{}:
          {==}
        case False{} False{} True{} True{} False{} False{} True{}:
          {==}
        case False{} False{} True{} True{} False{} False{} False{}:
          {==}
        case False{} False{} True{} False{} True{} True{} True{}:
          {==}
        case False{} False{} True{} False{} True{} True{} False{}:
          {==}
        case False{} False{} True{} False{} True{} False{} True{}:
          {==}
        case False{} False{} True{} False{} True{} False{} False{}:
          {==}
        case False{} False{} True{} False{} False{} True{} True{}:
          {==}
        case False{} False{} True{} False{} False{} True{} False{}:
          {==}
        case False{} False{} True{} False{} False{} False{} True{}:
          {==}
        case False{} False{} True{} False{} False{} False{} False{}:
          {==}
        case False{} False{} False{} True{} True{} True{} True{}:
          {==}
        case False{} False{} False{} True{} True{} True{} False{}:
          {==}
        case False{} False{} False{} True{} True{} False{} True{}:
          {==}
        case False{} False{} False{} True{} True{} False{} False{}:
          {==}
        case False{} False{} False{} True{} False{} True{} True{}:
          {==}
        case False{} False{} False{} True{} False{} True{} False{}:
          {==}
        case False{} False{} False{} True{} False{} False{} True{}:
          {==}
        case False{} False{} False{} True{} False{} False{} False{}:
          {==}
        case False{} False{} False{} False{} True{} True{} True{}:
          {==}
        case False{} False{} False{} False{} True{} True{} False{}:
          {==}
        case False{} False{} False{} False{} True{} False{} True{}:
          {==}
        case False{} False{} False{} False{} True{} False{} False{}:
          {==}
        case False{} False{} False{} False{} False{} True{} True{}:
          {==}
        case False{} False{} False{} False{} False{} True{} False{}:
          {==}
        case False{} False{} False{} False{} False{} False{} True{}:
          {==}
        case False{} False{} False{} False{} False{} False{} False{}:
          {==}
# a byte that goes on, then the number after it
def uleb.more(+j: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +m: Maybe<&2, Dc.Wasm.Decoded<Word(4n+M(j))>>) ->
  {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), uv(4n+M(j), m)) ==
    uv(11n+M(j), Dc.Wasm.decode.leb.more(3n+M(j), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, m)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match m:
    case None{}:
      {==}
    case Some{Dc.Wasm.Decoded{+w, +r}}:
      %Equal.sym(U32, U32.or(U32.and(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 127), U32.shln(U32{ext(32n, 4n+M(j), w)}, 7n)), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Sd.Word.low(25n, 7n, ext(32n, 4n+M(j), w))}}}}}}}}, uleb.join(ext(32n, 4n+M(j), w), b0, b1, b2, b3, b4, b5, b6)) :
        {Some{Old.Wasm.Decoded{_, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, ext(25n, 4n+M(j), w)}}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Word(25n), Sd.Word.low(25n, 7n, ext(32n, 4n+M(j), w)), ext(25n, 4n+M(j), w), ext.low(25n, 7n, 4n+M(j), w)) :
        {Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, _}}}}}}}}, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, ext(25n, 4n+M(j), w)}}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}

def uleb.last.byte(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.uleb(4n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == uv(4n, Dc.Wasm.decode.uleb(4n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case True{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      {==}

# a fifth byte, of 4 bits
def uleb.last(bs: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.uleb(4n, bs) == uv(4n, Dc.Wasm.decode.uleb(4n, bs)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match bs:
    case Nil{}:
      {==}
    case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}:
      uleb.last.byte(b0, b1, b2, b3, b4, b5, b6, b7, rest)

def uleb.step(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +rest: List<&2, Word(8n)>,
  ih: {Old.Wasm.decode.uleb(4n+M(i), rest) == uv(4n+M(i), Dc.Wasm.decode.uleb(4n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {Old.Wasm.decode.uleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == uv(11n+M(i), Dc.Wasm.decode.uleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b7:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 128), False{}, lt128.hi(b0, b1, b2, b3, b4, b5, b6)) :
        {Old.Wasm.decode.leb.if(_, True{}, Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), rest, r => Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.uleb(4n+M(i), r))) == uv(11n+M(i), Dc.Wasm.decode.uleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.uleb(4n+M(i), rest), uv(4n+M(i), Dc.Wasm.decode.uleb(4n+M(i), rest)), ih) :
        {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), _) == uv(11n+M(i), Dc.Wasm.decode.leb.more(3n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Dc.Wasm.decode.uleb(4n+M(i), rest))) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      uleb.more(i, b0, b1, b2, b3, b4, b5, b6, Dc.Wasm.decode.uleb(4n+M(i), rest))
    case False{}:
      %Equal.sym(Word(25n), ext(25n, 4n+M(i), Word.zero(4n+M(i))), Word.zero(25n), ext.zero(25n, 4n+M(i))) :
        {Some{Old.Wasm.Decoded{Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}), rest}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, _}}}}}}}}, rest}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}

# the old decoder's uN, for N = 4 + 7j, is the decoder's
def uleb.go(j: Nat, bs: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.uleb(4n+M(j), bs) == uv(4n+M(j), Dc.Wasm.decode.uleb(4n+M(j), bs)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match j:
    case 0n:
      uleb.last(bs)
    case 1n+(+i):
      match bs:
        case Nil{}:
          {==}
        case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, +rest}:
          uleb.step(i, b0, b1, b2, b3, b4, b5, b6, b7, rest, uleb.go(i, rest))

def u32.of(m: Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>) ->
  {F.conv(U32, uv(32n, m)) == Dc.Wasm.decode.map(Word(32n), U32, w => U32{w}, m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match m:
    case None{}:
      {==}
    case Some{Dc.Wasm.Decoded{+w, +r}}:
      %Equal.sym(Word(32n), ext(32n, 32n, w), w, ext.same(32n, w)) : {Some{Dc.Wasm.Decoded{U32{_}, r}} == Some{Dc.Wasm.Decoded{U32{w}, r}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      {==}

# u32 (spec 5.2.2)
def u32(+bs: List<&2, Word(8n)>) -> {F.conv(U32, Old.Wasm.decode.u32(bs)) == Dc.Wasm.decode.u32(bs) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.uleb(32n, bs), uv(32n, Dc.Wasm.decode.uleb(32n, bs)), uleb.go(4n, bs)) :
    {F.conv(U32, _) == Dc.Wasm.decode.u32(bs) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
  u32.of(Dc.Wasm.decode.uleb(32n, bs))

# Signed numbers
# --------------

# n copies of the bit s
def fill(n: Nat, +s: Bool) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+q:
      WCon{s, fill(q, s)}

# the low k bits of the n bits of w, then copies of s
def sx(k: Nat, +s: Bool, n: Nat, w: Word(n)) -> Word(k):
  match k n:
    case 0n _:
      WNil{}
    case 1n+q 0n:
      WCon{s, sx(q, s, 0n, WNil{})}
    case 1n+q 1n+r:
      match w:
        case WCon{h, t}:
          WCon{h, sx(q, s, r, t)}

# the top bit of the n bits of w: the sign of a number in two's complement
def top(+n: Nat, w: Word(n)) -> Bool:
  Dc.Wasm.word.bit(n, w, Nat.sub(n, 1n))

# the decoder's signed number of n bits, as the old decoder's U32
def sv(+n: Nat, m: Maybe<&2, Dc.Wasm.Decoded<Word(n)>>) -> Maybe<&2, Old.Wasm.Decoded<U32>>:
  match m:
    case None{}:
      None{}
    case Some{Dc.Wasm.Decoded{+w, r}}:
      Some{Old.Wasm.Decoded{U32{sx(32n, top(n, w), n, w)}, r}}

def sfit.fill(q: Nat, +s: Bool) -> {Dc.Wasm.word.sfit(q, s, 0n, WNil{}) == Some{fill(1n+q, s)} : Maybe<&2, Word(1n+q)>}:
  match q:
    case 0n:
      match s:
        case True{}:
          {==}
        case False{}:
          {==}
    case 1n+(+r):
      %Equal.sym(Maybe<&2, Word(1n+r)>, Dc.Wasm.word.sfit(r, s, 0n, WNil{}), Some{fill(1n+r, s)}, sfit.fill(r, s)) :
        {Dc.Wasm.word.con(1n+r, s, _) == Some{fill(2n+r, s)} : Maybe<&2, Word(2n+r)>}
      {==}

def bit.fill(q: Nat, +s: Bool) -> {Dc.Wasm.word.bit(1n+q, fill(1n+q, s), q) == s : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      bit.fill(r, s)

def sx.fill(k: Nat, n: Nat, +s: Bool) -> {sx(k, s, n, fill(n, s)) == fill(k, s) : Word(k)}:
  match k n:
    case 0n _:
      {==}
    case 1n+(+q) 0n:
      %sx.fill(q, 0n, s) : {WCon{s, sx(q, s, 0n, WNil{})} == WCon{s, _} : Word(1n+q)}
      {==}
    case 1n+(+q) 1n+(+r):
      %sx.fill(q, r, s) : {WCon{s, sx(q, s, r, fill(r, s))} == WCon{s, _} : Word(1n+q)}
      {==}

def sx.same(n: Nat, +s: Bool, w: Word(n)) -> {sx(n, s, n, w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+q):
      match w:
        case WCon{+h, +t}:
          %sx.same(q, s, t) : {WCon{h, sx(q, s, q, t)} == WCon{h, _} : Word(1n+q)}
          {==}

def sx.low(k: Nat, -m: Nat, +s: Bool, n: Nat, w: Word(n)) -> {Sd.Word.low(k, m, sx(Nat.add(k, m), s, n, w)) == sx(k, s, n, w) : Word(k)}:
  match k n:
    case 0n _:
      {==}
    case 1n+(+q) 0n:
      %sx.low(q, m, s, 0n, WNil{}) : {WCon{s, Sd.Word.low(q, m, sx(Nat.add(q, m), s, 0n, WNil{}))} == WCon{s, _} : Word(1n+q)}
      {==}
    case 1n+(+q) 1n+(+r):
      match w:
        case WCon{+h, +t}:
          %sx.low(q, m, s, r, t) : {WCon{h, Sd.Word.low(q, m, sx(Nat.add(q, m), s, r, t))} == WCon{h, _} : Word(1n+q)}
          {==}

def sx.low_eq(k: Nat, -m: Nat, +s: Bool, w: Word(Nat.add(k, m))) -> {sx(k, s, Nat.add(k, m), w) == Sd.Word.low(k, m, w) : Word(k)}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      match w:
        case WCon{+h, +t}:
          %sx.low_eq(q, m, s, t) : {WCon{h, sx(q, s, Nat.add(q, m), t)} == WCon{h, _} : Word(1n+q)}
          {==}

# the six low bits of a last byte, then copies of its sign
def sfit.six(+k: Nat, +s: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool) ->
  {Dc.Wasm.word.sfit(6n+k, s, 6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) == Some{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(1n+k, s)}}}}}}} : Maybe<&2, Word(7n+k)>}:
  %Equal.sym(Maybe<&2, Word(1n+k)>, Dc.Wasm.word.sfit(k, s, 0n, WNil{}), Some{fill(1n+k, s)}, sfit.fill(k, s)) :
    {Dc.Wasm.word.con(6n+k, b0, Dc.Wasm.word.con(5n+k, b1, Dc.Wasm.word.con(4n+k, b2, Dc.Wasm.word.con(3n+k, b3, Dc.Wasm.word.con(2n+k, b4, Dc.Wasm.word.con(1n+k, b5, _)))))) == Some{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(1n+k, s)}}}}}}} : Maybe<&2, Word(7n+k)>}
  {==}

def sv.six(+q: Nat, +s: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +r: List<&2, Word(8n)>) ->
  {sv(7n+q, Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(1n+q, s)}}}}}}, r}}) == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  %Equal.sym(Bool, Dc.Wasm.word.bit(1n+q, fill(1n+q, s), q), s, bit.fill(q, s)) :
    {Some{Old.Wasm.Decoded{U32{sx(32n, _, 7n+q, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(1n+q, s)}}}}}})}, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
  %Equal.sym(Word(26n), sx(26n, s, 1n+q, fill(1n+q, s)), fill(26n, s), sx.fill(26n, 1n+q, s)) :
    {Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
  {==}

# a last byte of the old decoder's sN, after the first, for N = 4 + 7j
def sleb.old.last(+i: Nat, s: Bool, b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{s, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}}, rest}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match s b0 b1 b2 b3 b4 b5:
    case True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{}:
      {==}

def sleb.new.last(+i: Nat, +s: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +rest: List<&2, Word(8n)>) ->
  {sv(11n+M(i), Dc.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{s, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}}, rest}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  %Equal.sym(Maybe<&2, Word(11n+M(i))>, Dc.Wasm.word.sfit(10n+M(i), s, 6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}), Some{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(5n+M(i), s)}}}}}}}, sfit.six(4n+M(i), s, b0, b1, b2, b3, b4, b5)) :
    {sv(11n+M(i), Dc.Wasm.decode.leb.if(Word(11n+M(i)), True{}, _, rest, r => Dc.Wasm.decode.leb.more(3n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{s, WCon{False{}, WNil{}}}}}}}}}, Dc.Wasm.decode.sleb(4n+M(i), r)))) == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}}, rest}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
  sv.six(4n+M(i), s, b0, b1, b2, b3, b4, b5, rest)

def sleb.old.more(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest}) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.sleb(4n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  %Equal.sym(Bool, U32.is_lt(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 128), False{}, lt128.hi(b0, b1, b2, b3, b4, b5, b6)) :
    {Old.Wasm.decode.leb.if(_, True{}, Old.Wasm.decode.sleb.sign(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}})), rest, r => Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.sleb(4n+M(i), r))) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.sleb(4n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}
  {==}

def sleb.more(+j: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +m: Maybe<&2, Dc.Wasm.Decoded<Word(4n+M(j))>>) ->
  {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), sv(4n+M(j), m)) == sv(11n+M(j), Dc.Wasm.decode.leb.more(3n+M(j), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, m)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match m:
    case None{}:
      {==}
    case Some{Dc.Wasm.Decoded{+w, +r}}:
      %Equal.sym(U32, U32.or(U32.and(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 127), U32.shln(U32{sx(32n, top(4n+M(j), w), 4n+M(j), w)}, 7n)), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Sd.Word.low(25n, 7n, sx(32n, top(4n+M(j), w), 4n+M(j), w))}}}}}}}}, uleb.join(sx(32n, top(4n+M(j), w), 4n+M(j), w), b0, b1, b2, b3, b4, b5, b6)) :
        {Some{Old.Wasm.Decoded{_, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, sx(25n, top(4n+M(j), w), 4n+M(j), w)}}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Word(25n), Sd.Word.low(25n, 7n, sx(32n, top(4n+M(j), w), 4n+M(j), w)), sx(25n, top(4n+M(j), w), 4n+M(j), w), sx.low(25n, 7n, top(4n+M(j), w), 4n+M(j), w)) :
        {Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, _}}}}}}}}, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, sx(25n, top(4n+M(j), w), 4n+M(j), w)}}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}

def sleb.last.byte(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.sleb(4n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == sv(4n, Dc.Wasm.decode.sleb(4n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case True{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      {==}

def sleb.last(bs: List<&2, Word(8n)>) -> {Old.Wasm.decode.sleb(4n, bs) == sv(4n, Dc.Wasm.decode.sleb(4n, bs)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match bs:
    case Nil{}:
      {==}
    case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}:
      sleb.last.byte(b0, b1, b2, b3, b4, b5, b6, b7, rest)

def sleb.step(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>,
  ih: {Old.Wasm.decode.sleb(4n+M(i), rest) == sv(4n+M(i), Dc.Wasm.decode.sleb(4n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {Old.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == sv(11n+M(i), Dc.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b7:
    case True{}:
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest}), Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.sleb(4n+M(i), rest)), sleb.old.more(i, b0, b1, b2, b3, b4, b5, b6, rest)) :
        {_ == sv(11n+M(i), Dc.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.sleb(4n+M(i), rest), sv(4n+M(i), Dc.Wasm.decode.sleb(4n+M(i), rest)), ih) :
        {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), _) == sv(11n+M(i), Dc.Wasm.decode.leb.more(3n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Dc.Wasm.decode.sleb(4n+M(i), rest))) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      sleb.more(i, b0, b1, b2, b3, b4, b5, b6, Dc.Wasm.decode.sleb(4n+M(i), rest))
    case False{}:
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest}), Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, b6)}}}}}}}, rest}}, sleb.old.last(i, b6, b0, b1, b2, b3, b4, b5, rest)) :
        {_ == sv(11n+M(i), Dc.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, sv(11n+M(i), Dc.Wasm.decode.sleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest})), Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, b6)}}}}}}}, rest}}, sleb.new.last(i, b6, b0, b1, b2, b3, b4, b5, rest)) :
        {Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, b6)}}}}}}}, rest}} == _ : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}

# the old decoder's sN, for N = 4 + 7j, is the decoder's, sign-extended
def sleb.go(j: Nat, bs: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.sleb(4n+M(j), bs) == sv(4n+M(j), Dc.Wasm.decode.sleb(4n+M(j), bs)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match j:
    case 0n:
      sleb.last(bs)
    case 1n+(+i):
      match bs:
        case Nil{}:
          {==}
        case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, +rest}:
          sleb.step(i, b0, b1, b2, b3, b4, b5, b6, b7, rest, sleb.go(i, rest))


# Type indices
# ------------

# the decoder's number of n bits, as the old decoder's U32, when it is at
# least 0
def nn.of(t: Bool, +n: Nat, w: Word(n), r: List<&2, Word(8n)>) -> Maybe<&2, Old.Wasm.Decoded<U32>>:
  match t:
    case True{}:
      None{}
    case False{}:
      Some{Old.Wasm.Decoded{U32{sx(32n, False{}, n, w)}, r}}

def nn(+n: Nat, m: Maybe<&2, Dc.Wasm.Decoded<Word(n)>>) -> Maybe<&2, Old.Wasm.Decoded<U32>>:
  match m:
    case None{}:
      None{}
    case Some{Dc.Wasm.Decoded{+w, r}}:
      nn.of(top(n, w), n, w, r)

def nn.six(+q: Nat, s: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +r: List<&2, Word(8n)>) ->
  {nn(7n+q, Some{Dc.Wasm.Decoded{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(1n+q, s)}}}}}}, r}}) == nn.of(s, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}, r) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match s:
    case True{}:
      %Equal.sym(Bool, Dc.Wasm.word.bit(1n+q, fill(1n+q, True{}), q), True{}, bit.fill(q, True{})) :
        {nn.of(_, 7n+q, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(1n+q, True{})}}}}}}, r) == nn.of(True{}, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, True{})}}}}}}, r) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}
    case False{}:
      %Equal.sym(Bool, Dc.Wasm.word.bit(1n+q, fill(1n+q, False{}), q), False{}, bit.fill(q, False{})) :
        {nn.of(_, 7n+q, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(1n+q, False{})}}}}}}, r) == nn.of(False{}, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, False{})}}}}}}, r) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Word(26n), sx(26n, False{}, 1n+q, fill(1n+q, False{})), fill(26n, False{}), sx.fill(26n, 1n+q, False{})) :
        {Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}, r}} == nn.of(False{}, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, False{})}}}}}}, r) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}

def s33.old.last(+i: Nat, s: Bool, b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.s33.go(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{s, WCon{False{}, WNil{}}}}}}}}}, rest}) == nn.of(s, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}, rest) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match s b0 b1 b2 b3 b4 b5:
    case True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{}:
      {==}

def s33.new.last(+i: Nat, +s: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +rest: List<&2, Word(8n)>) ->
  {nn(12n+M(i), Dc.Wasm.decode.sleb(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{s, WCon{False{}, WNil{}}}}}}}}}, rest})) == nn.of(s, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}, rest) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  %Equal.sym(Maybe<&2, Word(12n+M(i))>, Dc.Wasm.word.sfit(11n+M(i), s, 6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}), Some{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(6n+M(i), s)}}}}}}}, sfit.six(5n+M(i), s, b0, b1, b2, b3, b4, b5)) :
    {nn(12n+M(i), Dc.Wasm.decode.leb.if(Word(12n+M(i)), True{}, _, rest, r => Dc.Wasm.decode.leb.more(4n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{s, WCon{False{}, WNil{}}}}}}}}}, Dc.Wasm.decode.sleb(5n+M(i), r)))) == nn.of(s, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, s)}}}}}}, rest) : Maybe<&2, Old.Wasm.Decoded<U32>>}
  nn.six(5n+M(i), s, b0, b1, b2, b3, b4, b5, rest)

def s33.old.more(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.s33.go(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest}) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.s33.go(5n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  %Equal.sym(Bool, U32.is_lt(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 128), False{}, lt128.hi(b0, b1, b2, b3, b4, b5, b6)) :
    {Old.Wasm.decode.leb.if(_, U32.is_lt(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 64), Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), rest, r => Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.s33.go(5n+M(i), r))) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.s33.go(5n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}
  {==}

def s33.more.of(+j: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, t: Bool, +w: Word(5n+M(j)), +r: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), nn.of(t, 5n+M(j), w, r)) == nn.of(t, 12n+M(j), Dc.Wasm.word.cat(7n, 5n+M(j), Sd.Word.low(7n, 1n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), w), r) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match t:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, U32.or(U32.and(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 127), U32.shln(U32{sx(32n, False{}, 5n+M(j), w)}, 7n)), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Sd.Word.low(25n, 7n, sx(32n, False{}, 5n+M(j), w))}}}}}}}}, uleb.join(sx(32n, False{}, 5n+M(j), w), b0, b1, b2, b3, b4, b5, b6)) :
        {Some{Old.Wasm.Decoded{_, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, sx(25n, False{}, 5n+M(j), w)}}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Word(25n), Sd.Word.low(25n, 7n, sx(32n, False{}, 5n+M(j), w)), sx(25n, False{}, 5n+M(j), w), sx.low(25n, 7n, False{}, 5n+M(j), w)) :
        {Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, _}}}}}}}}, r}} == Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, sx(25n, False{}, 5n+M(j), w)}}}}}}}}, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}

def s33.more(+j: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, m: Maybe<&2, Dc.Wasm.Decoded<Word(5n+M(j))>>) ->
  {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), nn(5n+M(j), m)) == nn(12n+M(j), Dc.Wasm.decode.leb.more(4n+M(j), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, m)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match m:
    case None{}:
      {==}
    case Some{Dc.Wasm.Decoded{+w, +r}}:
      s33.more.of(j, b0, b1, b2, b3, b4, b5, b6, top(5n+M(j), w), w, r)

def s33.last.byte(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.s33.go(5n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == nn(5n, Dc.Wasm.decode.sleb(5n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case True{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      {==}

def s33.last(bs: List<&2, Word(8n)>) -> {Old.Wasm.decode.s33.go(5n, bs) == nn(5n, Dc.Wasm.decode.sleb(5n, bs)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match bs:
    case Nil{}:
      {==}
    case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}:
      s33.last.byte(b0, b1, b2, b3, b4, b5, b6, b7, rest)

def s33.step(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>,
  ih: {Old.Wasm.decode.s33.go(5n+M(i), rest) == nn(5n+M(i), Dc.Wasm.decode.sleb(5n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {Old.Wasm.decode.s33.go(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == nn(12n+M(i), Dc.Wasm.decode.sleb(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b7:
    case True{}:
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.s33.go(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest}), Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.s33.go(5n+M(i), rest)), s33.old.more(i, b0, b1, b2, b3, b4, b5, b6, rest)) :
        {_ == nn(12n+M(i), Dc.Wasm.decode.sleb(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.s33.go(5n+M(i), rest), nn(5n+M(i), Dc.Wasm.decode.sleb(5n+M(i), rest)), ih) :
        {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), _) == nn(12n+M(i), Dc.Wasm.decode.leb.more(4n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Dc.Wasm.decode.sleb(5n+M(i), rest))) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      s33.more(i, b0, b1, b2, b3, b4, b5, b6, Dc.Wasm.decode.sleb(5n+M(i), rest))
    case False{}:
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.s33.go(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest}), nn.of(b6, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, b6)}}}}}}, rest), s33.old.last(i, b6, b0, b1, b2, b3, b4, b5, rest)) :
        {_ == nn(12n+M(i), Dc.Wasm.decode.sleb(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest})) : Maybe<&2, Old.Wasm.Decoded<U32>>}
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, nn(12n+M(i), Dc.Wasm.decode.sleb(12n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest})), nn.of(b6, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, b6)}}}}}}, rest), s33.new.last(i, b6, b0, b1, b2, b3, b4, b5, rest)) :
        {nn.of(b6, 32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, fill(26n, b6)}}}}}}, rest) == _ : Maybe<&2, Old.Wasm.Decoded<U32>>}
      {==}

# the old decoder's sN at least 0, for N = 5 + 7j, is the decoder's sN, when at least 0
def s33.go(j: Nat, bs: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.s33.go(5n+M(j), bs) == nn(5n+M(j), Dc.Wasm.decode.sleb(5n+M(j), bs)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match j:
    case 0n:
      s33.last(bs)
    case 1n+(+i):
      match bs:
        case Nil{}:
          {==}
        case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, +rest}:
          s33.step(i, b0, b1, b2, b3, b4, b5, b6, b7, rest, s33.go(i, rest))

def s33.of.t(t: Bool, +w: Word(33n), +r: List<&2, Word(8n)>) ->
  {F.conv(U32, nn.of(t, 33n, w, r)) == Dc.Wasm.decode.keep(U32, Bool.not(t), U32{Sd.Word.low(32n, 1n, w)}, r) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match t:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Word(32n), sx(32n, False{}, 33n, w), Sd.Word.low(32n, 1n, w), sx.low_eq(32n, 1n, False{}, w)) :
        {Some{Dc.Wasm.Decoded{U32{_}, r}} == Some{Dc.Wasm.Decoded{U32{Sd.Word.low(32n, 1n, w)}, r}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      {==}

def s33.of(m: Maybe<&2, Dc.Wasm.Decoded<Word(33n)>>) ->
  {F.conv(U32, nn(33n, m)) == Dc.Wasm.decode.bind(Word(33n), U32, m, w => r => Dc.Wasm.decode.s33.if(w, r)) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match m:
    case None{}:
      {==}
    case Some{Dc.Wasm.Decoded{+w, +r}}:
      s33.of.t(Dc.Wasm.word.bit(33n, w, 32n), w, r)

# a type index of a block type (spec 5.4.2), an s33 at least 0
def s33(+bs: List<&2, Word(8n)>) -> {F.conv(U32, Old.Wasm.decode.s33(bs)) == Dc.Wasm.decode.s33(bs) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.s33.go(33n, bs), nn(33n, Dc.Wasm.decode.sleb(33n, bs)), s33.go(4n, bs)) :
    {F.conv(U32, _) == Dc.Wasm.decode.s33(bs) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
  s33.of(Dc.Wasm.decode.sleb(33n, bs))

# 64-bit numbers
# --------------

# the decoder's number of n + 32 bits, as the old decoder's U32, when it
# fits n bits
def fitn.of(+n: Nat, u: Maybe<&2, Word(n)>, r: List<&2, Word(8n)>) -> Maybe<&2, Old.Wasm.Decoded<U32>>:
  match u:
    case None{}:
      None{}
    case Some{v}:
      Some{Old.Wasm.Decoded{U32{ext(32n, n, v)}, r}}

def fitn(+n: Nat, m: Maybe<&2, Dc.Wasm.Decoded<Word(32n+n)>>) -> Maybe<&2, Old.Wasm.Decoded<U32>>:
  match m:
    case None{}:
      None{}
    case Some{Dc.Wasm.Decoded{w, r}}:
      fitn.of(n, Dc.Wasm.word.fit(n, 32n+n, w), r)

def is_all.zero(n: Nat) -> {Dc.Wasm.word.is_all(False{}, n, Word.zero(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      is_all.zero(q)

def fit.zero(k: Nat, n: Nat) -> {Dc.Wasm.word.fit(k, n, Word.zero(n)) == Some{Word.zero(k)} : Maybe<&2, Word(k)>}:
  match k n:
    case 0n +q:
      %Equal.sym(Bool, Dc.Wasm.word.is_all(False{}, q, Word.zero(q)), True{}, is_all.zero(q)) :
        {Dc.Wasm.keep(Word(0n), _, WNil{}) == Some{WNil{}} : Maybe<&2, Word(0n)>}
      {==}
    case 1n+q 0n:
      {==}
    case 1n+(+q) 1n+(+r):
      %Equal.sym(Maybe<&2, Word(q)>, Dc.Wasm.word.fit(q, r, Word.zero(r)), Some{Word.zero(q)}, fit.zero(q, r)) :
        {Dc.Wasm.word.con(q, False{}, _) == Some{Word.zero(1n+q)} : Maybe<&2, Word(1n+q)>}
      {==}

def uleb.old.more(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +rest: List<&2, Word(8n)>) ->
  {Old.Wasm.decode.uleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest}) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.uleb(4n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  %Equal.sym(Bool, U32.is_lt(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), 128), False{}, lt128.hi(b0, b1, b2, b3, b4, b5, b6)) :
    {Old.Wasm.decode.leb.if(_, True{}, Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), rest, r => Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.uleb(4n+M(i), r))) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.uleb(4n+M(i), rest)) : Maybe<&2, Old.Wasm.Decoded<U32>>}
  {==}

def u64.more.of(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, u: Maybe<&2, Word(4n+M(i))>, +r2: List<&2, Word(8n)>) ->
  {fitn.of(11n+M(i), Dc.Wasm.word.con(10n+M(i), b0, Dc.Wasm.word.con(9n+M(i), b1, Dc.Wasm.word.con(8n+M(i), b2, Dc.Wasm.word.con(7n+M(i), b3, Dc.Wasm.word.con(6n+M(i), b4, Dc.Wasm.word.con(5n+M(i), b5, Dc.Wasm.word.con(4n+M(i), b6, u))))))), r2) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), fitn.of(4n+M(i), u, r2)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match u:
    case None{}:
      {==}
    case Some{+v}:
      Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), uv(4n+M(i), Some{Dc.Wasm.Decoded{v, r2}})), uv(11n+M(i), Dc.Wasm.decode.leb.more(3n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Some{Dc.Wasm.Decoded{v, r2}})), uleb.more(i, b0, b1, b2, b3, b4, b5, b6, Some{Dc.Wasm.Decoded{v, r2}}))

def u64.more.eq(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, m: Maybe<&2, Dc.Wasm.Decoded<Word(36n+M(i))>>) ->
  {fitn(11n+M(i), Dc.Wasm.decode.leb.more(35n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, m)) == Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), fitn(4n+M(i), m)) : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match m:
    case None{}:
      {==}
    case Some{Dc.Wasm.Decoded{+w, +r2}}:
      u64.more.of(i, b0, b1, b2, b3, b4, b5, b6, Dc.Wasm.word.fit(4n+M(i), 36n+M(i), w), r2)

def u64.cont(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, mo: Maybe<&2, Old.Wasm.Decoded<U32>>, +m: Maybe<&2, Dc.Wasm.Decoded<Word(36n+M(i))>>, -x: U32, -r: List<&2, Word(8n)>,
  hm: @y:U32 -> @r2:List<&2, Word(8n)> -> {mo == Some{Old.Wasm.Decoded{y, r2}} : Maybe<&2, Old.Wasm.Decoded<U32>>} -> {fitn(4n+M(i), m) == Some{Old.Wasm.Decoded{y, r2}} : Maybe<&2, Old.Wasm.Decoded<U32>>},
  h: {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), mo) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), fitn(4n+M(i), m)) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match mo:
    case None{}:
      F.none.some(Old.Wasm.Decoded<U32>, {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), fitn(4n+M(i), m)) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case Some{Old.Wasm.Decoded{+y, +r2}}:
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, fitn(4n+M(i), m), Some{Old.Wasm.Decoded{y, r2}}, hm(y, r2, {==})) :
        {Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), _) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      h

def u64.zero(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +rest: List<&2, Word(8n)>) ->
  {fitn(11n+M(i), Dc.Wasm.decode.uleb(43n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}), rest}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  %Equal.sym(Maybe<&2, Word(4n+M(i))>, Dc.Wasm.word.fit(4n+M(i), 36n+M(i), Word.zero(36n+M(i))), Some{Word.zero(4n+M(i))}, fit.zero(4n+M(i), 36n+M(i))) :
    {fitn.of(11n+M(i), Dc.Wasm.word.con(10n+M(i), b0, Dc.Wasm.word.con(9n+M(i), b1, Dc.Wasm.word.con(8n+M(i), b2, Dc.Wasm.word.con(7n+M(i), b3, Dc.Wasm.word.con(6n+M(i), b4, Dc.Wasm.word.con(5n+M(i), b5, Dc.Wasm.word.con(4n+M(i), b6, _))))))), rest) == Some{Old.Wasm.Decoded{Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}), rest}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
  %Equal.sym(Word(25n), ext(25n, 4n+M(i), Word.zero(4n+M(i))), Word.zero(25n), ext.zero(25n, 4n+M(i))) :
    {Some{Old.Wasm.Decoded{U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, _}}}}}}}}, rest}} == Some{Old.Wasm.Decoded{Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}), rest}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
  {==}

def u64.last.byte(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.uleb(4n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case True{} True{} True{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} True{} False{} False{} False{} False{}:
      h
    case True{} True{} True{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} True{} False{} False{} False{} False{} False{}:
      h
    case True{} True{} False{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} True{} False{} False{} False{} False{}:
      h
    case True{} True{} False{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} True{} False{} False{} False{} False{} False{} False{}:
      h
    case True{} False{} True{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} True{} False{} False{} False{} False{}:
      h
    case True{} False{} True{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} True{} False{} False{} False{} False{} False{}:
      h
    case True{} False{} False{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} True{} False{} False{} False{} False{}:
      h
    case True{} False{} False{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case True{} False{} False{} False{} False{} False{} False{} False{}:
      h
    case False{} True{} True{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} True{} False{} False{} False{} False{}:
      h
    case False{} True{} True{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} True{} False{} False{} False{} False{} False{}:
      h
    case False{} True{} False{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} True{} False{} False{} False{} False{}:
      h
    case False{} True{} False{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} True{} False{} False{} False{} False{} False{} False{}:
      h
    case False{} False{} True{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} True{} False{} False{} False{} False{}:
      h
    case False{} False{} True{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} True{} False{} False{} False{} False{} False{}:
      h
    case False{} False{} False{} True{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} True{} False{} False{} False{} False{}:
      h
    case False{} False{} False{} False{} True{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} True{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} True{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} True{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} True{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} True{} False{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} True{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} True{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} True{} False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} False{} True{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      h

def u64.last(bs: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>, h: {Old.Wasm.decode.uleb(4n, bs) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {fitn(4n, Dc.Wasm.decode.uleb(36n, bs)) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match bs:
    case Nil{}:
      F.none.some(Old.Wasm.Decoded<U32>, {fitn(4n, Dc.Wasm.decode.uleb(36n, [])) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
    case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}:
      u64.last.byte(b0, b1, b2, b3, b4, b5, b6, b7, rest, x, r, h)

def u64.step(+i: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  ih: @y:U32 -> @r2:List<&2, Word(8n)> -> {Old.Wasm.decode.uleb(4n+M(i), rest) == Some{Old.Wasm.Decoded{y, r2}} : Maybe<&2, Old.Wasm.Decoded<U32>>} ->
    {fitn(4n+M(i), Dc.Wasm.decode.uleb(36n+M(i), rest)) == Some{Old.Wasm.Decoded{y, r2}} : Maybe<&2, Old.Wasm.Decoded<U32>>},
  h: {Old.Wasm.decode.uleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {fitn(11n+M(i), Dc.Wasm.decode.uleb(43n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest})) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match b7:
    case True{}:
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, fitn(11n+M(i), Dc.Wasm.decode.leb.more(35n+M(i), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Dc.Wasm.decode.uleb(36n+M(i), rest))), Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), fitn(4n+M(i), Dc.Wasm.decode.uleb(36n+M(i), rest))), u64.more.eq(i, b0, b1, b2, b3, b4, b5, b6, Dc.Wasm.decode.uleb(36n+M(i), rest))) :
        {_ == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
      u64.cont(i, b0, b1, b2, b3, b4, b5, b6, Old.Wasm.decode.uleb(4n+M(i), rest), Dc.Wasm.decode.uleb(36n+M(i), rest), x, r, ih,
        Equal.trans(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.uleb(4n+M(i), rest)), Old.Wasm.decode.uleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest}), Some{Old.Wasm.Decoded{x, r}},
          Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.uleb(11n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, rest}), Old.Wasm.decode.leb.more(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}), Old.Wasm.decode.uleb(4n+M(i), rest)), uleb.old.more(i, b0, b1, b2, b3, b4, b5, b6, rest)), h))
    case False{}:
      %h : {fitn(11n+M(i), Dc.Wasm.decode.uleb(43n+M(i), Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, rest})) == _ : Maybe<&2, Old.Wasm.Decoded<U32>>}
      u64.zero(i, b0, b1, b2, b3, b4, b5, b6, rest)

# the old decoder's uN, for N = 4 + 7j, is the decoder's u(N + 32), which then fits N bits
def u64.go(j: Nat, bs: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>, h: {Old.Wasm.decode.uleb(4n+M(j), bs) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  {fitn(4n+M(j), Dc.Wasm.decode.uleb(36n+M(j), bs)) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}:
  match j:
    case 0n:
      u64.last(bs, x, r, h)
    case 1n+(+i):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {fitn(11n+M(i), Dc.Wasm.decode.uleb(43n+M(i), [])) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}, Old.Wasm.Decoded{x, r}, h)
        case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, +rest}:
          u64.step(i, b0, b1, b2, b3, b4, b5, b6, b7, rest, x, r, y => r2 => hh => u64.go(i, rest, y, r2, hh), h)

# the U32 of the low 32 bits of a u64 that fits them
def g64(w: Word(64n)) -> Maybe<&2, U32>:
  Maybe.map(&2, Word(32n), U32, v => U32{v}, Dc.Wasm.word.fit(32n, 64n, w))

def rest_of(m: Maybe<&2, Old.Wasm.Decoded<U32>>) -> List<&2, Word(8n)>:
  match m:
    case Some{Old.Wasm.Decoded{_, r}}:
      r
    case None{}:
      Nil{}

def val_of(m: Maybe<&2, Old.Wasm.Decoded<U32>>) -> Maybe<&2, U32>:
  match m:
    case Some{Old.Wasm.Decoded{x, _}}:
      Some{x}
    case None{}:
      None{}

def u64.val(+v: Word(32n), -x: U32, +e: {Some{U32{ext(32n, 32n, v)}} == Some{x} : Maybe<&2, U32>}) -> {Some{U32{v}} == Some{x} : Maybe<&2, U32>}:
  %ext.same(32n, v) : {Some{U32{_}} == Some{x} : Maybe<&2, U32>}
  e

def u64.got.of(u: Maybe<&2, Word(32n)>, +r2: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  +h: {fitn.of(32n, u, r2) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {r2 == r : List<&2, Word(8n)>} & {Maybe.map(&2, Word(32n), U32, v => U32{v}, u) == Some{x} : Maybe<&2, U32>}:
  match u:
    case None{}:
      F.none.some(Old.Wasm.Decoded<U32>, {r2 == r : List<&2, Word(8n)>} & {None{} == Some{x} : Maybe<&2, U32>}, Old.Wasm.Decoded{x, r}, h)
    case Some{+v}:
      (Equal.cong(Maybe<&2, Old.Wasm.Decoded<U32>>, List<&2, Word(8n)>, m => rest_of(m), Some{Old.Wasm.Decoded{U32{ext(32n, 32n, v)}, r2}}, Some{Old.Wasm.Decoded{x, r}}, h),
        u64.val(v, x, Equal.cong(Maybe<&2, Old.Wasm.Decoded<U32>>, Maybe<&2, U32>, m => val_of(m), Some{Old.Wasm.Decoded{U32{ext(32n, 32n, v)}, r2}}, Some{Old.Wasm.Decoded{x, r}}, h)))

def u64.got.pair(+w: Word(64n), +r2: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  p: {r2 == r : List<&2, Word(8n)>} & {g64(w) == Some{x} : Maybe<&2, U32>}
) -> F.Got(Word(64n), U32, g64, Some{Dc.Wasm.Decoded{w, r2}}, x, r):
  match p:
    case (er, ev):
      (w, (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, l => Some{Dc.Wasm.Decoded{w, l}}, r2, r, er), ev))

def u64.got(m: Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, -x: U32, -r: List<&2, Word(8n)>,
  h: {fitn(32n, m) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> F.Got(Word(64n), U32, g64, m, x, r):
  match m:
    case None{}:
      F.none.some(Old.Wasm.Decoded<U32>, F.Got(Word(64n), U32, g64, None{}, x, r), Old.Wasm.Decoded{x, r}, h)
    case Some{Dc.Wasm.Decoded{+w, +r2}}:
      u64.got.pair(w, r2, x, r, u64.got.of(Dc.Wasm.word.fit(32n, 64n, w), r2, x, r, h))

# a u32 of the old decoder is a u64 of the decoder that fits 32 bits: a
# memarg's offset and a memory's minimum
def u64(+bs: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>, h: {Old.Wasm.decode.u32(bs) == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}) ->
  F.Got(Word(64n), U32, g64, Dc.Wasm.decode.u64(bs), x, r):
  u64.got(Dc.Wasm.decode.uleb(64n, bs), x, r, u64.go(4n, bs, x, r, h))


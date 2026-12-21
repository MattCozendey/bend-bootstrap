# compiler: the round trips of LEB128
# ====================================
#
# Wasm.decode.uleb and Wasm.decode.sleb read back, at 32 bits, what
# Wasm.encode.uleb and Wasm.encode.sleb write, for every U32 and every list
# of bytes after it (uleb.round and sleb.round, at the end).
#
# The proof goes byte by byte (uleb.step, sleb.step: the bytes of x >> 7 give
# those of x), down to the fifth byte (uleb.last, sleb.last). The facts about
# bits are lemmas on Word(n), by induction on n, applied to a U32 split into
# its 32 bits, where the shifts compute and only the bits stay open.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr

# the word of n bits whose k lowest bits are set
def Word.low(n: Nat, k: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match k:
        case 0n:
          WCon{False{}, Word.low(p, 0n)}
        case 1n+q:
          WCon{True{}, Word.low(p, q)}

# the bits of w where m is set, and False elsewhere (matching m first)
def Word.andm(n: Nat, w: Word(n), m: Word(n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w m:
        case WCon{a, t} WCon{True{}, mt}:
          WCon{a, Word.andm(p, t, mt)}
        case WCon{a, t} WCon{False{}, mt}:
          WCon{False{}, Word.andm(p, t, mt)}

# the bits of w where m is clear, and False elsewhere
def Word.sel(n: Nat, w: Word(n), m: Word(n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w m:
        case WCon{a, t} WCon{True{}, mt}:
          WCon{False{}, Word.sel(p, t, mt)}
        case WCon{a, t} WCon{False{}, mt}:
          WCon{a, Word.sel(p, t, mt)}

def Word.and_is_andm(n: Nat, w: Word(n), m: Word(n)) -> {Word.and(n, w, m) == Word.andm(n, w, m) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w m:
        case WCon{True{}, t} WCon{True{}, mt}:
          %Word.and_is_andm(p, t, mt) : {WCon{True{}, Word.and(p, t, mt)} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, t} WCon{True{}, mt}:
          %Word.and_is_andm(p, t, mt) : {WCon{False{}, Word.and(p, t, mt)} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, t} WCon{False{}, mt}:
          %Word.and_is_andm(p, t, mt) : {WCon{False{}, Word.and(p, t, mt)} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, t} WCon{False{}, mt}:
          %Word.and_is_andm(p, t, mt) : {WCon{False{}, Word.and(p, t, mt)} == WCon{False{}, _} : Word(1n+p)}
          {==}

def T(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def ft.empty(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool, False{}, True{}, h) : T(_)
  Unit{}

# False is not True
def ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, ft.empty(h))

# w is the bits of w where m is set, with the bits where it is clear
def Word.or_and_sel(n: Nat, w: Word(n), m: Word(n)) ->
  {Word.or(n, Word.and(n, w, m), Word.sel(n, w, m)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w m:
        case WCon{True{}, t} WCon{True{}, mt}:
          %Word.or_and_sel(p, t, mt) : {WCon{True{}, Word.or(p, Word.and(p, t, mt), Word.sel(p, t, mt))} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, t} WCon{True{}, mt}:
          %Word.or_and_sel(p, t, mt) : {WCon{False{}, Word.or(p, Word.and(p, t, mt), Word.sel(p, t, mt))} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, t} WCon{False{}, mt}:
          %Word.or_and_sel(p, t, mt) : {WCon{True{}, Word.or(p, Word.and(p, t, mt), Word.sel(p, t, mt))} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, t} WCon{False{}, mt}:
          %Word.or_and_sel(p, t, mt) : {WCon{False{}, Word.or(p, Word.and(p, t, mt), Word.sel(p, t, mt))} == WCon{False{}, _} : Word(1n+p)}
          {==}

# w with no bits cleared, then all kept, is w
def Word.and_or_zero(n: Nat, w: Word(n)) ->
  {Word.and(n, Word.or(n, w, Word.zero(n)), Word.low(n, n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{True{}, t}:
          %Word.and_or_zero(p, t) : {WCon{True{}, Word.and(p, Word.or(p, t, Word.zero(p)), Word.low(p, p))} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, t}:
          %Word.and_or_zero(p, t) : {WCon{False{}, Word.and(p, Word.or(p, t, Word.zero(p)), Word.low(p, p))} == WCon{False{}, _} : Word(1n+p)}
          {==}

def Cmp.fin_lt(a: Bool, c: Cmp) -> {Cmp.is_lt(Word.cmp.fin(a, False{}, c)) == Cmp.is_lt(c) : Bool}:
  match a c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}

# no word is below zero
def Word.not_lt_zero(n: Nat, w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          Equal.trans(Bool, Cmp.is_lt(Word.cmp.fin(a, False{}, Word.cmp(p, t, Word.zero(p)))),
            Cmp.is_lt(Word.cmp(p, t, Word.zero(p))), False{},
            Cmp.fin_lt(a, Word.cmp(p, t, Word.zero(p))), Word.not_lt_zero(p, t))

def Cmp.fin_eq.bit(a: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, False{}, c)) == True{} : Bool}) -> {a == False{} : Bool}:
  match a c:
    case True{} LT{}:
      ft({True{} == False{} : Bool}, h)
    case True{} GT{}:
      ft({True{} == False{} : Bool}, h)
    case True{} EQ{}:
      ft({True{} == False{} : Bool}, h)
    case False{} _:
      {==}

def Cmp.fin_eq.rest(a: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, False{}, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      ft({False{} == True{} : Bool}, h)
    case GT{}:
      ft({False{} == True{} : Bool}, h)
    case EQ{}:
      {==}

# a word equal to zero is zero
def Word.eq_zero(n: Nat, w: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}) -> {w == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          +c = Word.cmp(p, t, Word.zero(p))
          %Equal.sym(Bool, a, False{}, Cmp.fin_eq.bit(a, c, h)) : {WCon{_, t} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
          %Equal.sym(Word(p), t, Word.zero(p), Word.eq_zero(p, t, Cmp.fin_eq.rest(a, c, h))) : {WCon{False{}, _} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
          {==}

# the word of n bits without its top bit
def Word.init(n: Nat, w: Word(1n+n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{b, Word.init(p, t)}

# the 25 low bits of a word of 32
def Word.low25(w: Word(32n)) -> Word(25n):
  Word.init(25n, Word.init(26n, Word.init(27n, Word.init(28n, Word.init(29n, Word.init(30n, Word.init(31n, w)))))))

# a word of 7 bits, then 25 zeros
def Word.ext7(u: Word(7n)) -> Word(32n):
  match u:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}:
      WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

# U32 facts about the low byte of a LEB128 number

def U32.and127_lt(+x: U32) -> {U32.is_lt(U32.and(x, 127), 128) == True{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {U32.is_lt(U32{_}, 128) == True{} : Bool}
      {==}

def U32.or128_not_lt(+x: U32) -> {U32.is_lt(U32.or(U32.and(x, 127), 128), 128) == False{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {U32.is_lt(U32.or(U32{_}, 128), 128) == False{} : Bool}
      Word.not_lt_zero(7n, Word.or(7n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}}, Word.zero(7n)))

def U32.or128_low(+x: U32) -> {U32.and(U32.or(U32.and(x, 127), 128), 127) == U32.and(x, 127) : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {U32.and(U32.or(U32{_}, 128), 127) == U32{_} : U32}
      Equal.cong(Word(7n), U32, u => U32{Word.ext7(u)},
        Word.and(7n, Word.or(7n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}}, Word.zero(7n)), Word.low(7n, 7n)), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}},
        Word.and_or_zero(7n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}}))

def U32.split7(+x: U32) -> {U32.or(U32.and(x, 127), U32.shln(U32.shrn(x, 7n), 7n)) == x : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.cong(Word(32n), U32, u => U32{u},
        Word.or(32n, Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.sel(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))), WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
        Word.or_and_sel(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)))

def U32.small_low(+x: U32, +h: {U32.is_zero(U32.shrn(x, 7n)) == True{} : Bool}) -> {U32.and(x, 127) == x : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +e = Word.eq_zero(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, h)
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {U32{_} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      Equal.cong(Word(32n), U32, u => U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, Word.low25(u)}}}}}}}},
        Word.zero(32n), WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Equal.sym(Word(32n), WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(32n), e))

# a byte of 7 bits, or of 7 bits and bit 7, keeps its value through Word(8n)

def Byte.low7(+x: U32) -> {Sd.Byte.to_u32(Sd.Byte.from_u32(U32.and(x, 127))) == U32.and(x, 127) : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {Sd.Byte.to_u32(Sd.Byte.from_u32(U32{_})) == U32{_} : U32}
      {==}

def Byte.or128(+x: U32) -> {Sd.Byte.to_u32(Sd.Byte.from_u32(U32.or(U32.and(x, 127), 128))) == U32.or(U32.and(x, 127), 128) : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {Sd.Byte.to_u32(Sd.Byte.from_u32(U32.or(U32{_}, 128))) == U32.or(U32{_}, 128) : U32}
      {==}

# Unsigned round trip
# -------------------

def uleb.step.if(+f: Nat, +p: Nat, +x: U32, +rest: List<&2, Word(8n)>, z: Bool,
  ez: {U32.is_zero(U32.shrn(x, 7n)) == z : Bool},
  ih: {Wa.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.uleb.go(f, U32.shrn(x, 7n)), rest)) == Some{Wa.Wasm.Decoded{U32.shrn(x, 7n), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.uleb(8n+p, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(z, U32.and(x, 127), u => Cr.Wasm.encode.uleb.go(f, U32.shrn(x, 7n))), rest)) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match z:
    case True{}:
      %Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(U32.and(x, 127))), U32.and(x, 127), Byte.low7(x)) : {Wa.Wasm.decode.leb.if(U32.is_lt(_, 128), True{}, _, rest, r => Wa.Wasm.decode.leb.more(_, Wa.Wasm.decode.uleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Bool, U32.is_lt(U32.and(x, 127), 128), True{}, U32.and127_lt(x)) : {Wa.Wasm.decode.leb.if(_, True{}, U32.and(x, 127), rest, r => Wa.Wasm.decode.leb.more(U32.and(x, 127), Wa.Wasm.decode.uleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      Equal.cong(U32, Maybe<&2, Wa.Wasm.Decoded<U32>>, y => Some{Wa.Wasm.Decoded{y, rest}}, U32.and(x, 127), x, U32.small_low(x, ez))
    case False{}:
      %Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(U32.or(U32.and(x, 127), 128))), U32.or(U32.and(x, 127), 128), Byte.or128(x)) : {Wa.Wasm.decode.leb.if(U32.is_lt(_, 128), True{}, _, List.append(&2, Word(8n), Cr.Wasm.encode.uleb.go(f, U32.shrn(x, 7n)), rest), r => Wa.Wasm.decode.leb.more(_, Wa.Wasm.decode.uleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Bool, U32.is_lt(U32.or(U32.and(x, 127), 128), 128), False{}, U32.or128_not_lt(x)) : {Wa.Wasm.decode.leb.if(_, True{}, U32.or(U32.and(x, 127), 128), List.append(&2, Word(8n), Cr.Wasm.encode.uleb.go(f, U32.shrn(x, 7n)), rest), r => Wa.Wasm.decode.leb.more(U32.or(U32.and(x, 127), 128), Wa.Wasm.decode.uleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<U32>>, Wa.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.uleb.go(f, U32.shrn(x, 7n)), rest)), Some{Wa.Wasm.Decoded{U32.shrn(x, 7n), rest}}, ih) : {Wa.Wasm.decode.leb.more(U32.or(U32.and(x, 127), 128), _) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(U32, U32.and(U32.or(U32.and(x, 127), 128), 127), U32.and(x, 127), U32.or128_low(x)) : {Some{Wa.Wasm.Decoded{U32.or(_, U32.shln(U32.shrn(x, 7n), 7n)), rest}} == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      Equal.cong(U32, Maybe<&2, Wa.Wasm.Decoded<U32>>, y => Some{Wa.Wasm.Decoded{y, rest}}, U32.or(U32.and(x, 127), U32.shln(U32.shrn(x, 7n), 7n)), x, U32.split7(x))

# one byte more of a number: from the bytes of x >> 7 to those of x
def uleb.step(+f: Nat, +p: Nat, +x: U32, +rest: List<&2, Word(8n)>,
  ih: {Wa.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.uleb.go(f, U32.shrn(x, 7n)), rest)) == Some{Wa.Wasm.Decoded{U32.shrn(x, 7n), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.uleb(8n+p, List.append(&2, Word(8n), Cr.Wasm.encode.uleb.go(1n+f, x), rest)) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  uleb.step.if(f, p, x, rest, U32.is_zero(U32.shrn(x, 7n)), {==}, ih)

# the last byte: the 4 top bits of v
def uleb.last(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.uleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.uleb.go(1n, U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n)), rest)) == Some{Wa.Wasm.Decoded{U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match v:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.cong(Word(32n), Maybe<&2, Wa.Wasm.Decoded<U32>>, u => Some{Wa.Wasm.Decoded{U32{u}, rest}},
        Word.and(32n, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)))

def uleb.round(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.uleb(32n, List.append(&2, Word(8n), Cr.Wasm.encode.uleb(v), rest)) == Some{Wa.Wasm.Decoded{v, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  +v1 = U32.shrn(v, 7n)
  +v2 = U32.shrn(v1, 7n)
  +v3 = U32.shrn(v2, 7n)
  uleb.step(4n, 24n, v, rest,
    uleb.step(3n, 17n, v1, rest,
      uleb.step(2n, 10n, v2, rest,
        uleb.step(1n, 3n, v3, rest, uleb.last(v, rest)))))

# Signed round trip
# -----------------

# the bits w where m is clear, and True elsewhere (matching m first)
def Word.orm(n: Nat, w: Word(n), m: Word(n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w m:
        case WCon{a, t} WCon{True{}, mt}:
          WCon{True{}, Word.orm(p, t, mt)}
        case WCon{a, t} WCon{False{}, mt}:
          WCon{a, Word.orm(p, t, mt)}

def Word.or_is_orm(n: Nat, w: Word(n), m: Word(n)) -> {Word.or(n, w, m) == Word.orm(n, w, m) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w m:
        case WCon{True{}, t} WCon{True{}, mt}:
          %Word.or_is_orm(p, t, mt) : {WCon{True{}, Word.or(p, t, mt)} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, t} WCon{True{}, mt}:
          %Word.or_is_orm(p, t, mt) : {WCon{True{}, Word.or(p, t, mt)} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, t} WCon{False{}, mt}:
          %Word.or_is_orm(p, t, mt) : {WCon{True{}, Word.or(p, t, mt)} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, t} WCon{False{}, mt}:
          %Word.or_is_orm(p, t, mt) : {WCon{False{}, Word.or(p, t, mt)} == WCon{False{}, _} : Word(1n+p)}
          {==}

def Cmp.fin_ge(a: Bool, c: Cmp) -> {Cmp.is_ge(Word.cmp.fin(a, False{}, c)) == Cmp.is_ge(c) : Bool}:
  match a c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}

# every word is at least zero
def Word.ge_zero(n: Nat, w: Word(n)) -> {Cmp.is_ge(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          Equal.trans(Bool, Cmp.is_ge(Word.cmp.fin(a, False{}, Word.cmp(p, t, Word.zero(p)))),
            Cmp.is_ge(Word.cmp(p, t, Word.zero(p))), True{},
            Cmp.fin_ge(a, Word.cmp(p, t, Word.zero(p))), Word.ge_zero(p, t))

def Cmp.fin_one.bit(a: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, True{}, c)) == True{} : Bool}) -> {a == True{} : Bool}:
  match a c:
    case False{} LT{}:
      ft({False{} == True{} : Bool}, h)
    case False{} GT{}:
      ft({False{} == True{} : Bool}, h)
    case False{} EQ{}:
      ft({False{} == True{} : Bool}, h)
    case True{} _:
      {==}

def Cmp.fin_one.rest(a: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, True{}, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      ft({False{} == True{} : Bool}, h)
    case GT{}:
      ft({False{} == True{} : Bool}, h)
    case EQ{}:
      {==}

# a word equal to all ones is all ones
def Word.eq_ones(n: Nat, w: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, Word.low(n, n))) == True{} : Bool}) -> {w == Word.low(n, n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          +c = Word.cmp(p, t, Word.low(p, p))
          %Equal.sym(Bool, a, True{}, Cmp.fin_one.bit(a, c, h)) : {WCon{_, t} == WCon{True{}, Word.low(p, p)} : Word(1n+p)}
          %Equal.sym(Word(p), t, Word.low(p, p), Word.eq_ones(p, t, Cmp.fin_one.rest(a, c, h))) : {WCon{True{}, _} == WCon{True{}, Word.low(p, p)} : Word(1n+p)}
          {==}

# the k bits lo, then the n bits hi
def Word.cat(k: Nat, n: Nat, lo: Word(k), hi: Word(n)) -> Word(Nat.add(k, n)):
  match k:
    case 0n:
      hi
    case 1n+p:
      match lo:
        case WCon{b, t}:
          WCon{b, Word.cat(p, n, t, hi)}

# subtracting a number whose k low bits are zero leaves the k low bits
def Word.sub_cat(k: Nat, +n: Nat, lo: Word(k), +a: Word(n), +b: Word(n)) ->
  {Word.adc(Nat.add(k, n), Word.cat(k, n, lo, a), Word.cat(k, n, Word.zero(k), b), True{}, True{}) == Word.cat(k, n, lo, Word.adc(n, a, b, True{}, True{})) : Word(Nat.add(k, n))}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      match lo:
        case WCon{True{}, +t}:
          %Word.sub_cat(p, n, t, a, b) : {WCon{True{}, Word.adc(Nat.add(p, n), Word.cat(p, n, t, a), Word.cat(p, n, Word.zero(p), b), True{}, True{})} == WCon{True{}, _} : Word(1n+Nat.add(p, n))}
          {==}
        case WCon{False{}, +t}:
          %Word.sub_cat(p, n, t, a, b) : {WCon{False{}, Word.adc(Nat.add(p, n), Word.cat(p, n, t, a), Word.cat(p, n, Word.zero(p), b), True{}, True{})} == WCon{False{}, _} : Word(1n+Nat.add(p, n))}
          {==}

# what the encoder shifts right next: x >> 7, arithmetic
def sleb.next(+x: U32) -> U32:
  U32.or(U32.shrn(x, 7n), Cr.Wasm.encode.sign(U32.is_ne(U32.and(x, 2147483648), 0)))

# the same, bit by bit
def U32.asr7(x: U32) -> U32:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{b31, WCon{b31, WCon{b31, WCon{b31, WCon{b31, WCon{b31, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def U32.next_is_asr7(+x: U32) -> {sleb.next(x) == U32.asr7(x) : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32.or(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 7n), Cr.Wasm.encode.sign(U32.is_ne(U32{_}, 0))) == U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      %Equal.sym(Word(32n), Word.or(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.orm(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.or_is_orm(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32{_} == U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      {==}
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32.or(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 7n), Cr.Wasm.encode.sign(U32.is_ne(U32{_}, 0))) == U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      %Equal.sym(Word(32n), Word.or(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.orm(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.or_is_orm(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32{_} == U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      {==}

# bit 6 of x, alone
def U32.bit6(x: U32) -> U32:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b6, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def U32.bit6_is(+x: U32) -> {U32.and(U32.and(x, 127), 64) == U32.bit6(x) : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {U32.and(U32{_}, 64) == U32.bit6(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}) : U32}
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32{_} == U32.bit6(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}) : U32}
      {==}

# when the encoder stops: r is the rest of the number, c bit 6 of its byte
def sleb.stop(+r: U32, +c: U32) -> Bool:
  (U32.is_zero(r) && U32.is_zero(c)) || (U32.is_eq(r, 4294967295) && Bool.not(U32.is_zero(c)))

def Bool.stop_a(z: Bool, h: {Bool.or(Bool.and(z, True{}), False{}) == True{} : Bool}) -> {z == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      ft({False{} == True{} : Bool}, h)

def Bool.stop_b(z: Bool, h: {Bool.or(Bool.and(z, False{}), False{}) == True{} : Bool}) -> Empty:
  match z:
    case True{}:
      ft.empty(h)
    case False{}:
      ft.empty(h)

def Bool.stop_c(z: Bool, h: {Bool.and(z, False{}) == True{} : Bool}) -> Empty:
  match z:
    case True{}:
      ft.empty(h)
    case False{}:
      ft.empty(h)

def Bool.stop_d(z: Bool, h: {Bool.and(z, True{}) == True{} : Bool}) -> {z == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      ft({False{} == True{} : Bool}, h)

def U32.stop_sign.go(+x: U32, +h: {sleb.stop(U32.asr7(x), U32.bit6(x)) == True{} : Bool}) ->
  {Wa.Wasm.decode.sleb.sign(U32.and(x, 127)) == x : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{False{}, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +e = Word.eq_zero(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Bool.stop_a(U32.is_zero(U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h))
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {Wa.Wasm.decode.sleb.sign(U32{_}) == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      Equal.cong(Word(32n), U32, u => U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, Word.low25(u)}}}}}}}}, Word.zero(32n), WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Equal.sym(Word(32n), WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(32n), e))
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{False{}, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Empty.absurd({Wa.Wasm.decode.sleb.sign(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 127)) == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}, Bool.stop_c(U32.is_eq(U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 4294967295), h))
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{True{}, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Empty.absurd({Wa.Wasm.decode.sleb.sign(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 127)) == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}, Bool.stop_b(U32.is_zero(U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h))
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{True{}, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +e = Word.eq_ones(32n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Bool.stop_d(U32.is_eq(U32{WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 4294967295), h))
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {Wa.Wasm.decode.sleb.sign(U32{_}) == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      %Equal.sym(Bool, Cmp.is_lt(Word.cmp(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}, Word.zero(6n))), False{}, Word.not_lt_zero(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}})) : {Wa.Wasm.decode.sleb.pick(_, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}) == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      %Equal.sym(Word(32n), Word.adc(32n, Word.cat(6n, 26n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.cat(6n, 26n, Word.zero(6n), WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}), True{}, True{}), Word.cat(6n, 26n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}, Word.adc(26n, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, True{}, True{})), Word.sub_cat(6n, 26n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32{_} == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      Equal.cong(Word(32n), U32, u => U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, Word.low25(u)}}}}}}}}, Word.low(32n, 32n), WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Equal.sym(Word(32n), WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 32n), e))

# when the encoder stops, the sign of its byte is x
def U32.stop_sign(+x: U32, +h: {sleb.stop(sleb.next(x), U32.and(U32.and(x, 127), 64)) == True{} : Bool}) ->
  {Wa.Wasm.decode.sleb.sign(U32.and(x, 127)) == x : U32}:
  +e1 = Equal.cong(U32, Bool, y => sleb.stop(y, U32.and(U32.and(x, 127), 64)), U32.asr7(x), sleb.next(x),
    Equal.sym(U32, sleb.next(x), U32.asr7(x), U32.next_is_asr7(x)))
  +e2 = Equal.cong(U32, Bool, y => sleb.stop(U32.asr7(x), y), U32.bit6(x), U32.and(U32.and(x, 127), 64),
    Equal.sym(U32, U32.and(U32.and(x, 127), 64), U32.bit6(x), U32.bit6_is(x)))
  U32.stop_sign.go(x, Equal.trans(Bool, sleb.stop(U32.asr7(x), U32.bit6(x)), sleb.stop(U32.asr7(x), U32.and(U32.and(x, 127), 64)), True{}, e2,
    Equal.trans(Bool, sleb.stop(U32.asr7(x), U32.and(U32.and(x, 127), 64)), sleb.stop(sleb.next(x), U32.and(U32.and(x, 127), 64)), True{}, e1, h)))

def U32.split7s(+x: U32) -> {U32.or(U32.and(x, 127), U32.shln(sleb.next(x), 7n)) == x : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, sleb.next(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.asr7(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.next_is_asr7(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 127), U32.shln(_, 7n)) == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      U32.split7(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})

def sleb.step.if(+f: Nat, +p: Nat, +x: U32, +rest: List<&2, Word(8n)>, z: Bool,
  ez: {sleb.stop(sleb.next(x), U32.and(U32.and(x, 127), 64)) == z : Bool},
  ih: {Wa.Wasm.decode.sleb(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(f, sleb.next(x)), rest)) == Some{Wa.Wasm.Decoded{sleb.next(x), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.sleb(8n+p, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(z, U32.and(x, 127), u => Cr.Wasm.encode.sleb.go(f, sleb.next(x))), rest)) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match z:
    case True{}:
      %Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(U32.and(x, 127))), U32.and(x, 127), Byte.low7(x)) : {Wa.Wasm.decode.leb.if(U32.is_lt(_, 128), True{}, Wa.Wasm.decode.sleb.sign(_), rest, r => Wa.Wasm.decode.leb.more(_, Wa.Wasm.decode.sleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Bool, U32.is_lt(U32.and(x, 127), 128), True{}, U32.and127_lt(x)) : {Wa.Wasm.decode.leb.if(_, True{}, Wa.Wasm.decode.sleb.sign(U32.and(x, 127)), rest, r => Wa.Wasm.decode.leb.more(U32.and(x, 127), Wa.Wasm.decode.sleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      Equal.cong(U32, Maybe<&2, Wa.Wasm.Decoded<U32>>, y => Some{Wa.Wasm.Decoded{y, rest}}, Wa.Wasm.decode.sleb.sign(U32.and(x, 127)), x, U32.stop_sign(x, ez))
    case False{}:
      %Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(U32.or(U32.and(x, 127), 128))), U32.or(U32.and(x, 127), 128), Byte.or128(x)) : {Wa.Wasm.decode.leb.if(U32.is_lt(_, 128), True{}, Wa.Wasm.decode.sleb.sign(_), List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(f, sleb.next(x)), rest), r => Wa.Wasm.decode.leb.more(_, Wa.Wasm.decode.sleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Bool, U32.is_lt(U32.or(U32.and(x, 127), 128), 128), False{}, U32.or128_not_lt(x)) : {Wa.Wasm.decode.leb.if(_, True{}, Wa.Wasm.decode.sleb.sign(U32.or(U32.and(x, 127), 128)), List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(f, sleb.next(x)), rest), r => Wa.Wasm.decode.leb.more(U32.or(U32.and(x, 127), 128), Wa.Wasm.decode.sleb(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<U32>>, Wa.Wasm.decode.sleb(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(f, sleb.next(x)), rest)), Some{Wa.Wasm.Decoded{sleb.next(x), rest}}, ih) : {Wa.Wasm.decode.leb.more(U32.or(U32.and(x, 127), 128), _) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(U32, U32.and(U32.or(U32.and(x, 127), 128), 127), U32.and(x, 127), U32.or128_low(x)) : {Some{Wa.Wasm.Decoded{U32.or(_, U32.shln(sleb.next(x), 7n)), rest}} == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      Equal.cong(U32, Maybe<&2, Wa.Wasm.Decoded<U32>>, y => Some{Wa.Wasm.Decoded{y, rest}}, U32.or(U32.and(x, 127), U32.shln(sleb.next(x), 7n)), x, U32.split7s(x))

# one byte more of a signed number: from the bytes of x >> 7 to those of x
def sleb.step(+f: Nat, +p: Nat, +x: U32, +rest: List<&2, Word(8n)>,
  ih: {Wa.Wasm.decode.sleb(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(f, sleb.next(x)), rest)) == Some{Wa.Wasm.Decoded{sleb.next(x), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.sleb(8n+p, List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(1n+f, x), rest)) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  sleb.step.if(f, p, x, rest, sleb.stop(sleb.next(x), U32.and(U32.and(x, 127), 64)), {==}, ih)

# the last byte: the 4 top bits of v, and its sign
def sleb.last.go(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(1n, U32.asr7(U32.asr7(U32.asr7(U32.asr7(v))))), rest)) == Some{Wa.Wasm.Decoded{U32.asr7(U32.asr7(U32.asr7(U32.asr7(v)))), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match v:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, sleb.next(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.next_is_asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(sleb.stop(_, U32.and(U32.and(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 127), 64)), U32.and(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 127), u => Cr.Wasm.encode.sleb.go(0n, _)), rest)) == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Word(32n), Word.and(32n, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(sleb.stop(U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.and(U32{_}, 64)), U32{_}, u => Cr.Wasm.encode.sleb.go(0n, U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}))), rest)) == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Word(32n), Word.and(32n, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.and_is_andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(sleb.stop(U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32{_}), U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, u => Cr.Wasm.encode.sleb.go(0n, U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}))), rest)) == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      {==}
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, sleb.next(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.next_is_asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(sleb.stop(_, U32.and(U32.and(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 127), 64)), U32.and(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 127), u => Cr.Wasm.encode.sleb.go(0n, _)), rest)) == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Word(32n), Word.and(32n, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(sleb.stop(U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32.and(U32{_}, 64)), U32{_}, u => Cr.Wasm.encode.sleb.go(0n, U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}))), rest)) == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Word(32n), Word.and(32n, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.and_is_andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(sleb.stop(U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), U32{_}), U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, u => Cr.Wasm.encode.sleb.go(0n, U32.asr7(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}))), rest)) == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Bool, Cmp.is_ge(Word.cmp(3n, WCon{b28, WCon{b29, WCon{b30, WNil{}}}}, Word.zero(3n))), True{}, Word.ge_zero(3n, WCon{b28, WCon{b29, WCon{b30, WNil{}}}})) : {Wa.Wasm.decode.keep(U32, _, Wa.Wasm.decode.sleb.sign(U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), rest) == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Word(32n), Word.adc(32n, Word.cat(3n, 29n, WCon{b28, WCon{b29, WCon{b30, WNil{}}}}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Word.cat(3n, 29n, Word.zero(3n), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), True{}, True{}), Word.cat(3n, 29n, WCon{b28, WCon{b29, WCon{b30, WNil{}}}}, Word.adc(29n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, True{}, True{})), Word.sub_cat(3n, 29n, WCon{b28, WCon{b29, WCon{b30, WNil{}}}}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) : {Some{Wa.Wasm.Decoded{U32{_}, rest}} == Some{Wa.Wasm.Decoded{U32{WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      {==}

def sleb.next_asr(+y: U32, +z: U32, e: {y == z : U32}) -> {sleb.next(y) == U32.asr7(z) : U32}:
  Equal.trans(U32, sleb.next(y), sleb.next(z), U32.asr7(z),
    Equal.cong(U32, U32, w => sleb.next(w), y, z, e), U32.next_is_asr7(z))

def sleb.last(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(1n, sleb.next(sleb.next(sleb.next(sleb.next(v))))), rest)) == Some{Wa.Wasm.Decoded{sleb.next(sleb.next(sleb.next(sleb.next(v)))), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  +e = sleb.next_asr(sleb.next(sleb.next(sleb.next(v))), U32.asr7(U32.asr7(U32.asr7(v))), sleb.next_asr(sleb.next(sleb.next(v)), U32.asr7(U32.asr7(v)), sleb.next_asr(sleb.next(v), U32.asr7(v), U32.next_is_asr7(v))))
  %Equal.sym(U32, sleb.next(sleb.next(sleb.next(sleb.next(v)))), U32.asr7(U32.asr7(U32.asr7(U32.asr7(v)))), e) : {Wa.Wasm.decode.sleb(4n, List.append(&2, Word(8n), Cr.Wasm.encode.sleb.go(1n, _), rest)) == Some{Wa.Wasm.Decoded{_, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
  sleb.last.go(v, rest)

def sleb.round(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.sleb(32n, List.append(&2, Word(8n), Cr.Wasm.encode.sleb(v), rest)) == Some{Wa.Wasm.Decoded{v, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  +v1 = sleb.next(v)
  +v2 = sleb.next(v1)
  +v3 = sleb.next(v2)
  sleb.step(4n, 24n, v, rest,
    sleb.step(3n, 17n, v1, rest,
      sleb.step(2n, 10n, v2, rest,
        sleb.step(1n, 3n, v3, rest, sleb.last(v, rest)))))

# Signed 33-bit round trip, of numbers at least 0
# -----------------------------------------------

# Wasm.decode.s33 reads back what Wasm.encode.s33 writes, for every U32 and
# every list of bytes after it (s33.round): as for uleb, byte by byte
# (s33.step) down to the fifth byte (s33.last); a byte is the last when the
# rest is 0 and its bit 6 (the sign) is 0.

# the first byte of a number that goes on is neither 0x40 nor 0x7F, the
# bytes of the block types of no value and of i32
def U32.or128_ne64(+x: U32) -> {U32.is_eq(U32.or(U32.and(x, 127), 128), 64) == False{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {U32.is_eq(U32.or(U32{_}, 128), 64) == False{} : Bool}
      {==}

def U32.or128_ne127(+x: U32) -> {U32.is_eq(U32.or(U32.and(x, 127), 128), 127) == False{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n))) : {U32.is_eq(U32.or(U32{_}, 128), 127) == False{} : Bool}
      {==}

# a byte that goes on: from the bytes of x >> 7 to those of x
def s33.more(+f: Nat, +p: Nat, +x: U32, +rest: List<&2, Word(8n)>,
  ih: {Wa.Wasm.decode.s33.go(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n)), rest)) == Some{Wa.Wasm.Decoded{U32.shrn(x, 7n), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.s33.go(8n+p, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(False{}, U32.and(x, 127), u => Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n))), rest)) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  %Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(U32.or(U32.and(x, 127), 128))), U32.or(U32.and(x, 127), 128), Byte.or128(x)) : {Wa.Wasm.decode.leb.if(U32.is_lt(_, 128), U32.is_lt(_, 64), _, List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n)), rest), r => Wa.Wasm.decode.leb.more(_, Wa.Wasm.decode.s33.go(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
  %Equal.sym(Bool, U32.is_lt(U32.or(U32.and(x, 127), 128), 128), False{}, U32.or128_not_lt(x)) : {Wa.Wasm.decode.leb.if(_, U32.is_lt(U32.or(U32.and(x, 127), 128), 64), U32.or(U32.and(x, 127), 128), List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n)), rest), r => Wa.Wasm.decode.leb.more(U32.or(U32.and(x, 127), 128), Wa.Wasm.decode.s33.go(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<U32>>, Wa.Wasm.decode.s33.go(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n)), rest)), Some{Wa.Wasm.Decoded{U32.shrn(x, 7n), rest}}, ih) : {Wa.Wasm.decode.leb.more(U32.or(U32.and(x, 127), 128), _) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
  %Equal.sym(U32, U32.and(U32.or(U32.and(x, 127), 128), 127), U32.and(x, 127), U32.or128_low(x)) : {Some{Wa.Wasm.Decoded{U32.or(_, U32.shln(U32.shrn(x, 7n), 7n)), rest}} == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
  Equal.cong(U32, Maybe<&2, Wa.Wasm.Decoded<U32>>, y => Some{Wa.Wasm.Decoded{y, rest}}, U32.or(U32.and(x, 127), U32.shln(U32.shrn(x, 7n), 7n)), x, U32.split7(x))

def s33.step.if(+f: Nat, +p: Nat, +x: U32, +rest: List<&2, Word(8n)>, z1: Bool, z2: Bool,
  ez1: {U32.is_zero(U32.shrn(x, 7n)) == z1 : Bool}, ez2: {U32.is_lt(U32.and(x, 127), 64) == z2 : Bool},
  ih: {Wa.Wasm.decode.s33.go(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n)), rest)) == Some{Wa.Wasm.Decoded{U32.shrn(x, 7n), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.s33.go(8n+p, List.append(&2, Word(8n), Cr.Wasm.encode.leb.if(Bool.and(z1, z2), U32.and(x, 127), u => Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n))), rest)) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match z1 z2:
    case True{} True{}:
      %Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(U32.and(x, 127))), U32.and(x, 127), Byte.low7(x)) : {Wa.Wasm.decode.leb.if(U32.is_lt(_, 128), U32.is_lt(_, 64), _, rest, r => Wa.Wasm.decode.leb.more(_, Wa.Wasm.decode.s33.go(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Bool, U32.is_lt(U32.and(x, 127), 128), True{}, U32.and127_lt(x)) : {Wa.Wasm.decode.leb.if(_, U32.is_lt(U32.and(x, 127), 64), U32.and(x, 127), rest, r => Wa.Wasm.decode.leb.more(U32.and(x, 127), Wa.Wasm.decode.s33.go(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      %Equal.sym(Bool, U32.is_lt(U32.and(x, 127), 64), True{}, ez2) : {Wa.Wasm.decode.leb.if(True{}, _, U32.and(x, 127), rest, r => Wa.Wasm.decode.leb.more(U32.and(x, 127), Wa.Wasm.decode.s33.go(1n+p, r))) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      Equal.cong(U32, Maybe<&2, Wa.Wasm.Decoded<U32>>, y => Some{Wa.Wasm.Decoded{y, rest}}, U32.and(x, 127), x, U32.small_low(x, ez1))
    case True{} False{}:
      s33.more(f, p, x, rest, ih)
    case False{} _:
      s33.more(f, p, x, rest, ih)

# one byte more of a number at least 0: from the bytes of x >> 7 to those of x
def s33.step(+f: Nat, +p: Nat, +x: U32, +rest: List<&2, Word(8n)>,
  ih: {Wa.Wasm.decode.s33.go(1n+p, List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(f, U32.shrn(x, 7n)), rest)) == Some{Wa.Wasm.Decoded{U32.shrn(x, 7n), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.s33.go(8n+p, List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(1n+f, x), rest)) == Some{Wa.Wasm.Decoded{x, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  s33.step.if(f, p, x, rest, U32.is_zero(U32.shrn(x, 7n)), U32.is_lt(U32.and(x, 127), 64), {==}, {==}, ih)

# the last byte: the 4 top bits of v, below 2^4
def s33.last(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.s33.go(5n, List.append(&2, Word(8n), Cr.Wasm.encode.s33.go(1n, U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n)), rest)) == Some{Wa.Wasm.Decoded{U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n), rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match v:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.cong(Word(32n), Maybe<&2, Wa.Wasm.Decoded<U32>>, u => Some{Wa.Wasm.Decoded{U32{u}, rest}},
        Word.and(32n, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)), Word.and_is_andm(32n, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.low(32n, 7n)))

def s33.round(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.s33(List.append(&2, Word(8n), Cr.Wasm.encode.s33(v), rest)) == Some{Wa.Wasm.Decoded{v, rest}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  +v1 = U32.shrn(v, 7n)
  +v2 = U32.shrn(v1, 7n)
  +v3 = U32.shrn(v2, 7n)
  s33.step(4n, 25n, v, rest,
    s33.step(3n, 18n, v1, rest,
      s33.step(2n, 11n, v2, rest,
        s33.step(1n, 4n, v3, rest, s33.last(v, rest)))))

# Encode length (8x unrolled) and single-pass data section
# --------------------------------------------------------

def Word.adc_zero_r(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, False{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, r}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, r, Word.zero(p), False{}, False{}), r, Word.adc_zero_r(p, r))
        case WCon{True{}, r}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, r, Word.zero(p), False{}, False{}), r, Word.adc_zero_r(p, r))

def Word.adc_zero_l(n: Nat, b: Word(n)) -> {Word.adc(n, Word.zero(n), b, False{}, False{}) == b : Word(n)}:
  match n:
    case 0n:
      match b:
        case WNil{}:
          {==}
    case 1n+p:
      match b:
        case WCon{False{}, r}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.zero(p), r, False{}, False{}), r, Word.adc_zero_l(p, r))
        case WCon{True{}, r}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.zero(p), r, False{}, False{}), r, Word.adc_zero_l(p, r))

def Word.adc_carry(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, ra} WCon{False{}, rb}:
          {==}
        case WCon{False{}, ra} WCon{True{}, rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, ra, rb, False{}, True{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_carry(p, ra, rb))
        case WCon{True{}, ra} WCon{False{}, rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, ra, rb, False{}, True{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_carry(p, ra, rb))
        case WCon{True{}, ra} WCon{True{}, rb}:
          {==}

def Word.adc_inc_l(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, Word.inc(n, a), b, False{}, False{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{False{}, ra} WCon{False{}, rb}:
          {==}
        case WCon{False{}, ra} WCon{True{}, rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, ra, rb, False{}, True{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_carry(p, ra, rb))
        case WCon{True{}, ra} WCon{False{}, rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, Word.inc(p, ra), rb, False{}, False{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_inc_l(p, ra, rb))
        case WCon{True{}, +ra} WCon{True{}, +rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, Word.inc(p, ra), rb, False{}, False{}), Word.adc(p, ra, rb, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, Word.inc(p, ra), rb, False{}, False{}),
              Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc(p, ra, rb, False{}, True{}),
              Word.adc_inc_l(p, ra, rb),
              Equal.sym(Word(p), Word.adc(p, ra, rb, False{}, True{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_carry(p, ra, rb))))

def Word.adc_inc_r(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, a, Word.inc(n, b), False{}, False{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{False{}, ra} WCon{False{}, rb}:
          {==}
        case WCon{True{}, ra} WCon{False{}, rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, ra, rb, False{}, True{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_carry(p, ra, rb))
        case WCon{False{}, ra} WCon{True{}, rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, ra, Word.inc(p, rb), False{}, False{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_inc_r(p, ra, rb))
        case WCon{True{}, +ra} WCon{True{}, +rb}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, ra, Word.inc(p, rb), False{}, False{}), Word.adc(p, ra, rb, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, ra, Word.inc(p, rb), False{}, False{}),
              Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc(p, ra, rb, False{}, True{}),
              Word.adc_inc_r(p, ra, rb),
              Equal.sym(Word(p), Word.adc(p, ra, rb, False{}, True{}), Word.inc(p, Word.adc(p, ra, rb, False{}, False{})), Word.adc_carry(p, ra, rb))))

def U32.add_zero_r(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{wa}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, wa, Word.zero(32n), False{}, False{}), wa, Word.adc_zero_r(32n, wa))

def U32.add_zero_l(b: U32) -> {U32.add(0, b) == b : U32}:
  match b:
    case U32{wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, Word.zero(32n), wb, False{}, False{}), wb, Word.adc_zero_l(32n, wb))

def U32.add_inc_l(a: U32, b: U32) -> {U32.add(U32.inc(a), b) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.adc(32n, Word.inc(32n, wa), wb, False{}, False{}),
        Word.inc(32n, Word.adc(32n, wa, wb, False{}, False{})), Word.adc_inc_l(32n, wa, wb))

def U32.add_inc_r(a: U32, b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.adc(32n, wa, Word.inc(32n, wb), False{}, False{}),
        Word.inc(32n, Word.adc(32n, wa, wb, False{}, False{})), Word.adc_inc_r(32n, wa, wb))

def U32.add4_inc4(+n: U32) -> {U32.add(4, n) == U32.inc(U32.inc(U32.inc(U32.inc(n)))) : U32}:
  +e4 = U32.add_inc_l(3, n)
  +e3 = Equal.cong(U32, U32, x => U32.inc(x), U32.add(3, n), U32.inc(U32.add(2, n)), U32.add_inc_l(2, n))
  +e2 = Equal.cong(U32, U32, x => U32.inc(U32.inc(x)), U32.add(2, n), U32.inc(U32.add(1, n)), U32.add_inc_l(1, n))
  +e1 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(x))), U32.add(1, n), U32.inc(U32.add(0, n)), U32.add_inc_l(0, n))
  +e0 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(U32.inc(x)))), U32.add(0, n), n, U32.add_zero_l(n))
  Equal.trans(U32, U32.add(4, n), U32.inc(U32.add(3, n)), U32.inc(U32.inc(U32.inc(U32.inc(n)))), e4,
    Equal.trans(U32, U32.inc(U32.add(3, n)), U32.inc(U32.inc(U32.add(2, n))), U32.inc(U32.inc(U32.inc(U32.inc(n)))), e3,
      Equal.trans(U32, U32.inc(U32.inc(U32.add(2, n))), U32.inc(U32.inc(U32.inc(U32.add(1, n)))), U32.inc(U32.inc(U32.inc(U32.inc(n)))), e2,
        Equal.trans(U32, U32.inc(U32.inc(U32.inc(U32.add(1, n)))), U32.inc(U32.inc(U32.inc(U32.inc(U32.add(0, n))))), U32.inc(U32.inc(U32.inc(U32.inc(n)))), e1, e0))))

def U32.add8_inc8(+n: U32) ->
  {U32.add(n, 8) == U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))) : U32}:
  +e8 = U32.add_inc_r(n, 7)
  +e7 = Equal.cong(U32, U32, x => U32.inc(x), U32.add(n, 7), U32.inc(U32.add(n, 6)), U32.add_inc_r(n, 6))
  +e6 = Equal.cong(U32, U32, x => U32.inc(U32.inc(x)), U32.add(n, 6), U32.inc(U32.add(n, 5)), U32.add_inc_r(n, 5))
  +e5 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(x))), U32.add(n, 5), U32.inc(U32.add(n, 4)), U32.add_inc_r(n, 4))
  +e4 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(U32.inc(x)))), U32.add(n, 4), U32.inc(U32.add(n, 3)), U32.add_inc_r(n, 3))
  +e3 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(x))))), U32.add(n, 3), U32.inc(U32.add(n, 2)), U32.add_inc_r(n, 2))
  +e2 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(x)))))), U32.add(n, 2), U32.inc(U32.add(n, 1)), U32.add_inc_r(n, 1))
  +e1 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(x))))))), U32.add(n, 1), U32.inc(U32.add(n, 0)), U32.add_inc_r(n, 0))
  +e0 = Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(x)))))))), U32.add(n, 0), n, U32.add_zero_r(n))
  Equal.trans(U32, U32.add(n, 8), U32.inc(U32.add(n, 7)), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e8,
    Equal.trans(U32, U32.inc(U32.add(n, 7)), U32.inc(U32.inc(U32.add(n, 6))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e7,
      Equal.trans(U32, U32.inc(U32.inc(U32.add(n, 6))), U32.inc(U32.inc(U32.inc(U32.add(n, 5)))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e6,
        Equal.trans(U32, U32.inc(U32.inc(U32.inc(U32.add(n, 5)))), U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 4))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e5,
          Equal.trans(U32, U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 4))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 3)))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e4,
            Equal.trans(U32, U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 3)))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 2))))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e3,
              Equal.trans(U32, U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 2))))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 1)))))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e2,
                Equal.trans(U32, U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 1)))))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(n, 0))))))))), U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))), e1, e0))))))))

def len.go.inc(-A: Data, xs: List<&2, A>, +n: U32) ->
  {Cr.Wasm.encode.len.go(A, xs, U32.inc(n)) == U32.inc(Cr.Wasm.encode.len.go(A, xs, n)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}}:
      %Equal.sym(U32, U32.add(U32.inc(n), 8), U32.inc(U32.add(n, 8)), U32.add_inc_l(n, 8)) :
        {Cr.Wasm.encode.len.go(A, rest, _) == U32.inc(Cr.Wasm.encode.len.go(A, rest, U32.add(n, 8))) : U32}
      len.go.inc(A, rest, U32.add(n, 8))

def len.go.cons(-A: Data, xs: List<&2, A>, x: A, +n: U32) ->
  {Cr.Wasm.encode.len.go(A, Con{x, xs}, n) == Cr.Wasm.encode.len.go(A, xs, U32.inc(n)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      U32.add8_inc8(n)
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{x8, +rest2}}}}}}}}:
      Equal.trans(U32,
        Cr.Wasm.encode.len.go(A, Con{x8, rest2}, U32.add(n, 8)),
        Cr.Wasm.encode.len.go(A, rest2, U32.inc(U32.add(n, 8))),
        Cr.Wasm.encode.len.go(A, rest2, U32.add(U32.inc(n), 8)),
        len.go.cons(A, rest2, x8, U32.add(n, 8)),
        Equal.cong(U32, U32, k => Cr.Wasm.encode.len.go(A, rest2, k),
          U32.inc(U32.add(n, 8)), U32.add(U32.inc(n), 8),
          Equal.sym(U32, U32.add(U32.inc(n), 8), U32.inc(U32.add(n, 8)), U32.add_inc_l(n, 8))))

def len.cons(-A: Data, x: A, +xs: List<&2, A>) ->
  {Cr.Wasm.encode.len(A, Con{x, xs}) == U32.inc(Cr.Wasm.encode.len(A, xs)) : U32}:
  Equal.trans(U32, Cr.Wasm.encode.len.go(A, Con{x, xs}, 0), Cr.Wasm.encode.len.go(A, xs, 1), U32.inc(Cr.Wasm.encode.len.go(A, xs, 0)),
    len.go.cons(A, xs, x, 0), len.go.inc(A, xs, 0))

def len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {Cr.Wasm.encode.len(A, List.append(&2, A, xs, ys)) == U32.add(Cr.Wasm.encode.len(A, xs), Cr.Wasm.encode.len(A, ys)) : U32}:
  match xs:
    case Nil{}:
      Equal.sym(U32, U32.add(0, Cr.Wasm.encode.len(A, ys)), Cr.Wasm.encode.len(A, ys), U32.add_zero_l(Cr.Wasm.encode.len(A, ys)))
    case Con{+x, +t}:
      +ly = Cr.Wasm.encode.len(A, ys)
      +lt = Cr.Wasm.encode.len(A, t)
      +l1 = len.cons(A, x, List.append(&2, A, t, ys))
      +l2 = Equal.cong(U32, U32, v => U32.inc(v), Cr.Wasm.encode.len(A, List.append(&2, A, t, ys)), U32.add(lt, ly), len.app(A, t, ys))
      +l3 = Equal.sym(U32, U32.add(U32.inc(lt), ly), U32.inc(U32.add(lt, ly)), U32.add_inc_l(lt, ly))
      +l4 = Equal.cong(U32, U32, v => U32.add(v, ly), U32.inc(lt), Cr.Wasm.encode.len(A, Con{x, t}), Equal.sym(U32, Cr.Wasm.encode.len(A, Con{x, t}), U32.inc(lt), len.cons(A, x, t)))
      Equal.trans(U32, Cr.Wasm.encode.len(A, Con{x, List.append(&2, A, t, ys)}), U32.inc(Cr.Wasm.encode.len(A, List.append(&2, A, t, ys))), U32.add(Cr.Wasm.encode.len(A, Con{x, t}), ly), l1,
        Equal.trans(U32, U32.inc(Cr.Wasm.encode.len(A, List.append(&2, A, t, ys))), U32.inc(U32.add(lt, ly)), U32.add(Cr.Wasm.encode.len(A, Con{x, t}), ly), l2,
          Equal.trans(U32, U32.inc(U32.add(lt, ly)), U32.add(U32.inc(lt), ly), U32.add(Cr.Wasm.encode.len(A, Con{x, t}), ly), l3, l4)))

def app.nil.b(xs: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), xs, []) == xs : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, t}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, l => Con{x, l}, List.append(&2, Word(8n), t, []), t, app.nil.b(t))

def app.assoc.b(xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>) ->
  {List.append(&2, Word(8n), List.append(&2, Word(8n), xs, ys), zs) == List.append(&2, Word(8n), xs, List.append(&2, Word(8n), ys, zs)) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, t}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, l => Con{x, l},
        List.append(&2, Word(8n), List.append(&2, Word(8n), t, ys), zs), List.append(&2, Word(8n), t, List.append(&2, Word(8n), ys, zs)), app.assoc.b(t, ys, zs))

# Wasm.encode.data equals Wasm.encode.section(11, ..., [])
def data.eq(+o: U32, +bs: List<&2, Word(8n)>) ->
  {Cr.Wasm.encode.data(Some{Wa.Wasm.Segment{o, bs}}) ==
    Cr.Wasm.encode.section(11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65),
      List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}, []) : List<&2, Word(8n)>}:
  +blen = Cr.Wasm.encode.len(Word(8n), bs)
  +bsize = Cr.Wasm.encode.uleb(blen)
  +osleb = Cr.Wasm.encode.sleb(o)
  +sz = List.append(&2, Word(8n), bsize, bs)
  +c_sz = {Con{Sd.Byte.from_u32(11), sz} : List<&2, Word(8n)>}
  +c_mid = List.append(&2, Word(8n), osleb, c_sz)
  +c65 = {Con{Sd.Byte.from_u32(65), c_mid} : List<&2, Word(8n)>}
  +c0 = {Con{Sd.Byte.from_u32(0), c65} : List<&2, Word(8n)>}
  +c1 = {Con{Sd.Byte.from_u32(1), c0} : List<&2, Word(8n)>}
  +slen = U32.add(4, U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen)))
  +l_sz = len.app(Word(8n), bsize, bs)
  +l_csz = Equal.trans(U32, Cr.Wasm.encode.len(Word(8n), c_sz), U32.inc(Cr.Wasm.encode.len(Word(8n), sz)),
    U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen)),
    len.cons(Word(8n), Sd.Byte.from_u32(11), sz),
    Equal.cong(U32, U32, v => U32.inc(v), Cr.Wasm.encode.len(Word(8n), sz), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen), l_sz))
  +l_mid = Equal.trans(U32, Cr.Wasm.encode.len(Word(8n), c_mid),
    U32.add(Cr.Wasm.encode.len(Word(8n), osleb), Cr.Wasm.encode.len(Word(8n), c_sz)),
    U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))),
    len.app(Word(8n), osleb, c_sz),
    Equal.trans(U32, U32.add(Cr.Wasm.encode.len(Word(8n), osleb), Cr.Wasm.encode.len(Word(8n), c_sz)),
      U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))),
      U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))),
      Equal.cong(U32, U32, v => U32.add(Cr.Wasm.encode.len(Word(8n), osleb), v), Cr.Wasm.encode.len(Word(8n), c_sz), U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen)), l_csz),
      U32.add_inc_r(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))))
  +l_c65 = Equal.trans(U32, Cr.Wasm.encode.len(Word(8n), c65), U32.inc(Cr.Wasm.encode.len(Word(8n), c_mid)),
    U32.inc(U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen)))),
    len.cons(Word(8n), Sd.Byte.from_u32(65), c_mid),
    Equal.cong(U32, U32, v => U32.inc(v), Cr.Wasm.encode.len(Word(8n), c_mid), U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))), l_mid))
  +l_c0 = Equal.trans(U32, Cr.Wasm.encode.len(Word(8n), c0), U32.inc(Cr.Wasm.encode.len(Word(8n), c65)),
    U32.inc(U32.inc(U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))))),
    len.cons(Word(8n), Sd.Byte.from_u32(0), c65),
    Equal.cong(U32, U32, v => U32.inc(v), Cr.Wasm.encode.len(Word(8n), c65), U32.inc(U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen)))), l_c65))
  +l_c1 = Equal.trans(U32, Cr.Wasm.encode.len(Word(8n), c1), U32.inc(Cr.Wasm.encode.len(Word(8n), c0)), slen,
    len.cons(Word(8n), Sd.Byte.from_u32(1), c0),
    Equal.trans(U32, U32.inc(Cr.Wasm.encode.len(Word(8n), c0)),
      U32.inc(U32.inc(U32.inc(U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen)))))), slen,
      Equal.cong(U32, U32, v => U32.inc(v), Cr.Wasm.encode.len(Word(8n), c0), U32.inc(U32.inc(U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))))), l_c0),
      Equal.sym(U32, slen, U32.inc(U32.inc(U32.inc(U32.inc(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen)))))),
        U32.add4_inc4(U32.add(Cr.Wasm.encode.len(Word(8n), osleb), U32.add(Cr.Wasm.encode.len(Word(8n), bsize), blen))))))
  +e_len = Equal.cong(U32, List<&2, Word(8n)>, v => Con{Sd.Byte.from_u32(11), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(v), c1)},
    slen, Cr.Wasm.encode.len(Word(8n), c1), Equal.sym(U32, Cr.Wasm.encode.len(Word(8n), c1), slen, l_c1))
  +e_nil = Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Con{Sd.Byte.from_u32(11), xs},
    List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c1)), c1),
    List.append(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c1)), c1), []),
    Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c1)), c1), []),
      List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c1)), c1),
      app.nil.b(List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c1)), c1))))
  Equal.trans(List<&2, Word(8n)>,
    Con{Sd.Byte.from_u32(11), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(slen), c1)},
    Con{Sd.Byte.from_u32(11), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c1)), c1)},
    Cr.Wasm.encode.section(11, c1, []), e_len, e_nil)

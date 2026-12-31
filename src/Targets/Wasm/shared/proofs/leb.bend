# Facts about Wasm: numbers in LEB128
# ===================================
#
# The decoder reads back each number that ../leb.bend writes, whatever bytes
# follow it, and the numbers of a fixed size that the linker writes (Four, Ten).

import Base
import ../bytes.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/decode.bend as Dc
import ../leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# Bytes
# -----

def Uleb(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Lb.Leb.unsigned(~Word(8n), ~By.Put, x, r)

def Sleb(hi: U32, lo: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Lb.Leb.signed(~Word(8n), ~By.Put, hi, lo, r)

# the bits of a number: the 7 low ones, and the others
def cut(a: Word(7n), c: Word(Nu.n25())) -> U32:
  U32{W.cat(7n, Nu.n25(), a, c)}

def one(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, Word.zero(p)}

def and127(+a: Word(7n), +c: Word(Nu.n25())) -> {U32.and(cut(a, c), 127) == cut(a, Word.zero(Nu.n25())) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), W.cat(7n, Nu.n25(), a, c), W.cat(7n, Nu.n25(), W.ones(7n), Word.zero(Nu.n25()))), W.cat(7n, Nu.n25(), a, Word.zero(Nu.n25())), W.mask.low(7n, Nu.n25(), a, c))

def or128(+a: Word(7n)) -> {U32.or(cut(a, Word.zero(Nu.n25())), 128) == cut(a, one(Nu.n25())) : U32}:
  %W.or.zero(7n, a) : {U32.or(cut(a, Word.zero(Nu.n25())), 128) == cut(_, one(Nu.n25())) : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.or(Nu.n32(), W.cat(7n, Nu.n25(), a, Word.zero(Nu.n25())), W.cat(7n, Nu.n25(), Word.zero(7n), one(Nu.n25()))), W.cat(7n, Nu.n25(), Word.or(7n, a, Word.zero(7n)), one(Nu.n25())),
    W.or.cat(7n, Nu.n25(), a, Word.zero(7n), Word.zero(Nu.n25()), one(Nu.n25())))

# the byte that ends a number, and one that does not
def last(a: Word(7n)) -> Word(8n):
  W.cat(7n, 1n, a, WCon{False{}, WNil{}})

def more(a: Word(7n)) -> Word(8n):
  W.cat(7n, 1n, a, WCon{True{}, WNil{}})

def byte.last(+a: Word(7n)) -> {Sd.Byte.from_u32(cut(a, Word.zero(Nu.n25()))) == last(a) : Word(8n)}:
  match a:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}:
      {==}

def byte.more(+a: Word(7n)) -> {Sd.Byte.from_u32(cut(a, one(Nu.n25()))) == more(a) : Word(8n)}:
  match a:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}:
      {==}

def put.last(+a: Word(7n), +c: Word(Nu.n25()), +r: List<&2, Word(8n)>) -> {U321.Put(U32.and(cut(a, c), 127), r) == Con{last(a), r} : List<&2, Word(8n)>}:
  %Equal.sym(U32, U32.and(cut(a, c), 127), cut(a, Word.zero(Nu.n25())), and127(a, c)) : {U321.Put(_, r) == Con{last(a), r} : List<&2, Word(8n)>}
  %byte.last(a) : {Con{Sd.Byte.from_u32(cut(a, Word.zero(Nu.n25()))), r} == Con{_, r} : List<&2, Word(8n)>}
  {==}

def put.more(+a: Word(7n), +c: Word(Nu.n25()), +r: List<&2, Word(8n)>) -> {U321.Put(U32.or(U32.and(cut(a, c), 127), 128), r) == Con{more(a), r} : List<&2, Word(8n)>}:
  %Equal.sym(U32, U32.and(cut(a, c), 127), cut(a, Word.zero(Nu.n25())), and127(a, c)) : {U321.Put(U32.or(_, 128), r) == Con{more(a), r} : List<&2, Word(8n)>}
  %Equal.sym(U32, U32.or(cut(a, Word.zero(Nu.n25())), 128), cut(a, one(Nu.n25())), or128(a)) : {U321.Put(_, r) == Con{more(a), r} : List<&2, Word(8n)>}
  %byte.more(a) : {Con{Sd.Byte.from_u32(cut(a, one(Nu.n25()))), r} == Con{_, r} : List<&2, Word(8n)>}
  {==}

# Unsigned
# --------

# what a decoder gives for the item x, then the bytes r
def Got(-A: Data, x: A, r: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<A>>:
  Some{Dc.Wasm.Decoded{x, r}}

def read.last(-p: Nat, +a: Word(7n), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(8n+p, Con{last(a), r}) == Got(Word(8n+p), W.cat(7n, 1n+p, a, Word.zero(1n+p)), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match a:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}:
      {==}

def read.more(-p: Nat, +a: Word(7n), +c: Word(1n+p), +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Dc.Wasm.decode.uleb(1n+p, s) == Got(Word(1n+p), c, r) : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}) ->
  {Dc.Wasm.decode.uleb(8n+p, Con{more(a), s}) == Got(Word(8n+p), W.cat(7n, 1n+p, a, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WNil{}}}}}}}}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>, Dc.Wasm.decode.uleb(1n+p, s), Got(Word(1n+p), c, r), h) :
        {Dc.Wasm.decode.leb.more(p, more(WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}), _) ==
          Got(Word(8n+p), W.cat(7n, 1n+p, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      {==}

# a word below 1 is 0
def lt.one.bit(c: Cmp, x: Bool, h: {Cmp.is_lt(Word.cmp.fin(x, True{}, c)) == True{} : Bool}, g: {Cmp.is_ge(c) == True{} : Bool}) ->
  K.P2({x == False{} : Bool}, {c == EQ{} : Cmp}):
  match c x:
    case LT{} +x0:
      K.ff(K.P2({x0 == False{} : Bool}, {LT{} == EQ{} : Cmp}), g)
    case EQ{} False{}:
      ({==}, {==})
    case EQ{} True{}:
      K.ff(K.P2({True{} == False{} : Bool}, {EQ{} == EQ{} : Cmp}), h)
    case GT{} +x0:
      K.ff(K.P2({x0 == False{} : Bool}, {GT{} == EQ{} : Cmp}), h)

def lt.one.con(-p: Nat, -x: Bool, +t: Word(p), h: K.P2({x == False{} : Bool}, {Word.cmp(p, t, Word.zero(p)) == EQ{} : Cmp}), ih: {Word.cmp(p, t, Word.zero(p)) == EQ{} : Cmp} -> {t == Word.zero(p) : Word(p)}) ->
  {WCon{x, t} == Word.zero(1n+p) : Word(1n+p)}:
  (a, b) = h
  W.con2.eq(p, x, False{}, t, Word.zero(p), a, ih(b))

def lt.one(+p: Nat, w: Word(1n+p), h: {Cmp.is_lt(Word.cmp(1n+p, w, one(1n+p))) == True{} : Bool}) -> {w == Word.zero(1n+p) : Word(1n+p)}:
  match w:
    case WCon{+x, +t}:
      lt.one.con(p, x, t, lt.one.bit(Word.cmp(p, t, Word.zero(p)), x, h, U321.ge.zero(p, t)), e => W.eq.word(p, t, Word.zero(p), e))

def seq.lt.ge(a: Cmp, b: Cmp, g: {Cmp.is_ge(b) == True{} : Bool}, h: {Cmp.is_lt(W.seq(a, b)) == True{} : Bool}) -> {Cmp.is_lt(a) == True{} : Bool}:
  match a b:
    case LT{} _:
      {==}
    case GT{} _:
      h
    case EQ{} LT{}:
      K.ff({False{} == True{} : Bool}, g)
    case EQ{} EQ{}:
      h
    case EQ{} GT{}:
      h

# a number below 128 has no bits but the 7 low ones
def lt128(+a: Word(7n), +c: Word(Nu.n25()), +h: {U32.is_lt(cut(a, c), 128) == True{} : Bool}) -> {c == Word.zero(Nu.n25()) : Word(Nu.n25())}:
  lt.one(Nu.n24(), c, seq.lt.ge(Word.cmp(Nu.n25(), c, one(Nu.n25())), Word.cmp(7n, a, Word.zero(7n)), U321.ge.zero(7n, a),
    (%W.cmp.cat(7n, Nu.n25(), a, Word.zero(7n), c, one(Nu.n25())) : {Cmp.is_lt(_) == True{} : Bool}; h : {Cmp.is_lt(W.seq(Word.cmp(Nu.n25(), c, one(Nu.n25())), Word.cmp(7n, a, Word.zero(7n)))) == True{} : Bool})))

def unsigned.if(+p: Nat, last: Bool, +x: U32, +r: List<&2, Word(8n)>) -> {Lb.Leb.if(~Word(8n), ~By.Put, last, U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s)) == Lb.Leb.unsigned.at(~Word(8n), ~By.Put, 1n+p, last, x, r) : List<&2, Word(8n)>}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def signed.if(+p: Nat, last: Bool, +hi: U32, +lo: U32, +r: List<&2, Word(8n)>) -> {Lb.Leb.if(~Word(8n), ~By.Put, last, U32.and(lo, 127), r, s => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s)) == Lb.Leb.signed.at(~Word(8n), ~By.Put, 1n+p, last, hi, lo, r) : List<&2, Word(8n)>}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

# one group of 7 bits: with z, the last one
def step(-p: Nat, +k: Nat, +a: Word(7n), +b: Word(Nu.n25()), +c: Word(1n+p), +r: List<&2, Word(8n)>, z: Bool, +e: {U32.is_lt(cut(a, b), 128) == z : Bool},
  hz: {b == Word.zero(Nu.n25()) : Word(Nu.n25())} -> {c == Word.zero(1n+p) : Word(1n+p)},
  ih: {Dc.Wasm.decode.uleb(1n+p, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, U32.shrn(cut(a, b), 7n), r)) == Got(Word(1n+p), c, r) : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}) ->
  {Dc.Wasm.decode.uleb(8n+p, Lb.Leb.if(~Word(8n), ~By.Put, z, U32.and(cut(a, b), 127), r, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, U32.shrn(cut(a, b), 7n), s))) ==
    Got(Word(8n+p), W.cat(7n, 1n+p, a, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match z:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, U321.Put(U32.and(cut(a, b), 127), r), Con{last(a), r}, put.last(a, b, r)) :
        {Dc.Wasm.decode.uleb(8n+p, _) == Got(Word(8n+p), W.cat(7n, 1n+p, a, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Word(1n+p), c, Word.zero(1n+p), hz(lt128(a, b, e))) :
        {Dc.Wasm.decode.uleb(8n+p, Con{last(a), r}) == Got(Word(8n+p), W.cat(7n, 1n+p, a, _), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      read.last(p, a, r)
    case False{}:
      %Equal.sym(List<&2, Word(8n)>, U321.Put(U32.or(U32.and(cut(a, b), 127), 128), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, U32.shrn(cut(a, b), 7n), r)), Con{more(a), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, U32.shrn(cut(a, b), 7n), r)},
        put.more(a, b, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, U32.shrn(cut(a, b), 7n), r))) :
        {Dc.Wasm.decode.uleb(8n+p, _) == Got(Word(8n+p), W.cat(7n, 1n+p, a, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      read.more(p, a, c, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, U32.shrn(cut(a, b), 7n), r), r, ih)

# one group of the number x; the groups after it are those of x1. The two numbers have equations
# of their own: the kernel in Lean unfolds the writer at each place where its number is not the
# same text
def group(-p: Nat, +k: Nat, +a: Word(7n), +b: Word(Nu.n25()), +c: Word(1n+p), +x: U32, +x1: U32, +r: List<&2, Word(8n)>, e: {cut(a, b) == x : U32}, e1: {x1 == U32.shrn(cut(a, b), 7n) : U32},
  hz: {b == Word.zero(Nu.n25()) : Word(Nu.n25())} -> {c == Word.zero(1n+p) : Word(1n+p)}, ih: {Dc.Wasm.decode.uleb(1n+p, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x1, r)) == Got(Word(1n+p), c, r) : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}) ->
  {Dc.Wasm.decode.uleb(8n+p, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+k, x, r)) == Got(Word(8n+p), W.cat(7n, 1n+p, a, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  %e : {Dc.Wasm.decode.uleb(8n+p, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+k, _, r)) == Got(Word(8n+p), W.cat(7n, 1n+p, a, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
  %unsigned.if(k, U32.is_lt(cut(a, b), 128), cut(a, b), r) : {Dc.Wasm.decode.uleb(8n+p, _) == Got(Word(8n+p), W.cat(7n, 1n+p, a, c), r) : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
  step(p, k, a, b, c, r, U32.is_lt(cut(a, b), 128), {==}, hz, (%e1 : {Dc.Wasm.decode.uleb(1n+p, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, _, r)) == Got(Word(1n+p), c, r) : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}; ih : {Dc.Wasm.decode.uleb(1n+p, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x1, r)) == Got(Word(1n+p), c, r) : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}))

# The groups of a number of 32 bits, read as 32 bits and as 64
# ------------------------------------------------------------

def pad.zero(+n: Nat, +m: Nat, +w: Word(n), h: {Sd.Word.pad(n, m, w) == Word.zero(Nat.add(n, m)) : Word(Nat.add(n, m))}) -> {w == Word.zero(n) : Word(n)}:
  %W.low.cat(n, m, w, Word.zero(m)) : {_ == Word.zero(n) : Word(n)}
  %W.pad.cat(n, m, w) : {Sd.Word.low(n, m, _) == Word.zero(n) : Word(n)}
  %Equal.sym(Word(Nat.add(n, m)), Sd.Word.pad(n, m, w), Word.zero(Nat.add(n, m)), h) : {Sd.Word.low(n, m, _) == Word.zero(n) : Word(n)}
  %W.zero.cat(n, m) : {Sd.Word.low(n, m, _) == Word.zero(n) : Word(n)}
  W.low.cat(n, m, Word.zero(n), Word.zero(m))

def u32.g4(+w: Word(4n), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(4n, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n, U32{Sd.Word.pad(4n, Nu.n28(), w)}, r)) == Got(Word(4n), w, r) : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}:
  match w:
    case WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WNil{}}}}}:
      %Equal.sym(List<&2, Word(8n)>, U321.Put(U32.and(cut(WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}, Word.zero(Nu.n25())), 127), r), Con{last(WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}), r}, put.last(WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}, Word.zero(Nu.n25()), r)) :
        {Dc.Wasm.decode.uleb(4n, _) == Got(Word(4n), WCon{e0, WCon{e1, WCon{e2, WCon{e3, WNil{}}}}}, r) : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      {==}

def u32.g3(+w: Word(11n), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(11n, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 2n, U32{Sd.Word.pad(11n, Nu.n21(), w)}, r)) == Got(Word(11n), w, r) : Maybe<&2, Dc.Wasm.Decoded<Word(11n)>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WNil{}}}}}}}}}}}}:
      group(3n, 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(4n, Nu.n21(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}, U32{Sd.Word.pad(11n, Nu.n21(), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}}}}}}}})}, U32{Sd.Word.pad(4n, Nu.n28(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}})}, r, {==}, {==},
        u => pad.zero(4n, Nu.n21(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}, u), u32.g4(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}, r))

def u32.g2(+w: Word(Nu.n18()), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n18(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 3n, U32{Sd.Word.pad(Nu.n18(), 14n, w)}, r)) == Got(Word(Nu.n18()), w, r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n18())>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WNil{}}}}}}}}}}}}}}}}}}}:
      group(10n, 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(11n, 14n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}, U32{Sd.Word.pad(Nu.n18(), 14n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}}}}}}}})}, U32{Sd.Word.pad(11n, Nu.n21(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}})}, r, {==}, {==},
        u => pad.zero(11n, 14n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}, u), u32.g3(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}, r))

def u32.g1(+w: Word(Nu.n25()), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n25(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 4n, U32{Sd.Word.pad(Nu.n25(), 7n, w)}, r)) == Got(Word(Nu.n25()), w, r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n25())>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      group(Nu.n17(), 3n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(Nu.n18(), 7n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}, U32{Sd.Word.pad(Nu.n25(), 7n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}})}, U32{Sd.Word.pad(Nu.n18(), 14n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}})}, r, {==}, {==},
        u => pad.zero(Nu.n18(), 7n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}, u), u32.g2(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}, r))

def u32.g0(+w: Word(Nu.n32()), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n32(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 5n, U32{w}, r)) == Got(Word(Nu.n32()), w, r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n32())>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      group(Nu.n24(), 4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(Nu.n25(), 0n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}, U32{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, U32{Sd.Word.pad(Nu.n25(), 7n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}})}, r, {==}, {==},
        u => pad.zero(Nu.n25(), 0n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}, u), u32.g1(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}, r))

def u64.g4(+w: Word(4n), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n36(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n, U32{Sd.Word.pad(4n, Nu.n28(), w)}, r)) == Got(Word(Nu.n36()), Sd.Word.pad(4n, Nu.n32(), w), r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n36())>>}:
  match w:
    case WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WNil{}}}}}:
      %Equal.sym(List<&2, Word(8n)>, U321.Put(U32.and(cut(WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}, Word.zero(Nu.n25())), 127), r), Con{last(WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}), r}, put.last(WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}, Word.zero(Nu.n25()), r)) :
        {Dc.Wasm.decode.uleb(Nu.n36(), _) == Got(Word(Nu.n36()), Sd.Word.pad(4n, Nu.n32(), WCon{e0, WCon{e1, WCon{e2, WCon{e3, WNil{}}}}}), r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n36())>>}
      read.last(Nu.n28(), WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}, r)

def u64.g3(+w: Word(11n), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n43(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 2n, U32{Sd.Word.pad(11n, Nu.n21(), w)}, r)) == Got(Word(Nu.n43()), Sd.Word.pad(11n, Nu.n32(), w), r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n43())>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WNil{}}}}}}}}}}}}:
      group(Nu.n35(), 1n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(4n, Nu.n21(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}), Sd.Word.pad(4n, Nu.n32(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}), U32{Sd.Word.pad(11n, Nu.n21(), WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}}}}}}}})}, U32{Sd.Word.pad(4n, Nu.n28(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}})}, r, {==}, {==},
        u => Equal.cong(Word(4n), Word(Nu.n36()), y => Sd.Word.pad(4n, Nu.n32(), y), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}, Word.zero(4n), pad.zero(4n, Nu.n21(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}, u)), u64.g4(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WNil{}}}}}, r))

def u64.g2(+w: Word(Nu.n18()), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n50(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 3n, U32{Sd.Word.pad(Nu.n18(), 14n, w)}, r)) == Got(Word(Nu.n50()), Sd.Word.pad(Nu.n18(), Nu.n32(), w), r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n50())>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WNil{}}}}}}}}}}}}}}}}}}}:
      group(Nu.n42(), 2n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(11n, 14n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}), Sd.Word.pad(11n, Nu.n32(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}), U32{Sd.Word.pad(Nu.n18(), 14n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}}}}}}}})}, U32{Sd.Word.pad(11n, Nu.n21(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}})}, r, {==}, {==},
        u => Equal.cong(Word(11n), Word(Nu.n43()), y => Sd.Word.pad(11n, Nu.n32(), y), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}, Word.zero(11n), pad.zero(11n, 14n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}, u)), u64.g3(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}}}}}, r))

def u64.g1(+w: Word(Nu.n25()), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n57(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 4n, U32{Sd.Word.pad(Nu.n25(), 7n, w)}, r)) == Got(Word(Nu.n57()), Sd.Word.pad(Nu.n25(), Nu.n32(), w), r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n57())>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      group(Nu.n49(), 3n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(Nu.n18(), 7n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}), Sd.Word.pad(Nu.n18(), Nu.n32(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}), U32{Sd.Word.pad(Nu.n25(), 7n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}})}, U32{Sd.Word.pad(Nu.n18(), 14n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}})}, r, {==}, {==},
        u => Equal.cong(Word(Nu.n18()), Word(Nu.n50()), y => Sd.Word.pad(Nu.n18(), Nu.n32(), y), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}, Word.zero(Nu.n18()), pad.zero(Nu.n18(), 7n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}, u)), u64.g2(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WNil{}}}}}}}}}}}}}}}}}}}, r))

def u64.g0(+w: Word(Nu.n32()), +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(Nu.n64(), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 5n, U32{w}, r)) == Got(Word(Nu.n64()), Sd.Word.pad(Nu.n32(), Nu.n32(), w), r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n64())>>}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      group(Nu.n56(), 4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WNil{}}}}}}}}, Sd.Word.pad(Nu.n25(), 0n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}), Sd.Word.pad(Nu.n25(), Nu.n32(), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}), U32{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, U32{Sd.Word.pad(Nu.n25(), 7n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}})}, r, {==}, {==},
        u => Equal.cong(Word(Nu.n25()), Word(Nu.n57()), y => Sd.Word.pad(Nu.n25(), Nu.n32(), y), WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(Nu.n25()), pad.zero(Nu.n25(), 0n, WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}, u)), u64.g1(WCon{a7, WCon{a8, WCon{a9, WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WCon{a18, WCon{a19, WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WCon{a28, WCon{a29, WCon{a30, WCon{a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}, r))

# a number of 32 bits
def u32(x: U32, +r: List<&2, Word(8n)>) -> {Dc.Wasm.decode.u32(Uleb(x, r)) == Got(U32, x, r) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match x:
    case U32{+w}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n32())>>, Maybe<&2, Dc.Wasm.Decoded<U32>>, m => Dc.Wasm.decode.map(Word(Nu.n32()), U32, v => U32{v}, m),
        Dc.Wasm.decode.uleb(Nu.n32(), Uleb(U32{w}, r)), Got(Word(Nu.n32()), w, r), u32.g0(w, r))

# the same bytes, as a number of 64 bits
def u64(x: U32, +r: List<&2, Word(8n)>) -> {Dc.Wasm.decode.u64(Uleb(x, r)) == Got(Word(Nu.n64()), H.W64(0, x), r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n64())>>}:
  match x:
    case U32{+w}:
      %H.extend_u(U32{w}) : {Dc.Wasm.decode.u64(Uleb(U32{w}, r)) == Got(Word(Nu.n64()), _, r) : Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n64())>>}
      u64.g0(w, r)

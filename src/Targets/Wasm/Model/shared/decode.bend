import Base
import ../../../../Shared/shared.bend as Sd
import ./shared/syntax.bend as Sx

# Decoding
# ========
#
# The binary format of WebAssembly 3.0 (spec 5). Wasm.decode.module reads the
# bytes of a module into its abstract syntax (syntax.bend). A decoder takes
# bytes and gives the value that they start with and the bytes after it, or
# None when they are malformed or hold what syntax.bend does not cover: an
# import, which the host of README 3.1 does not give, and the types and
# instructions of garbage-collected data.

# Types
# -----

# a decoded value and the bytes after it
type Wasm.Decoded<-A: Data> is Data:
  Wasm.Decoded{x: A, rest: List<&2, Word(8n)>}

# the start of a structured instruction (spec 5.4.2): a block, a loop, an if
# before its else, an if after its else with the instructions before it, or
# a try_table with its catch clauses
type Wasm.Head is Data:
  Wasm.Head.block{bt: Sx.Wasm.Blocktype}
  Wasm.Head.loop{bt: Sx.Wasm.Blocktype}
  Wasm.Head.if{bt: Sx.Wasm.Blocktype}
  Wasm.Head.else{bt: Sx.Wasm.Blocktype, then: List<&2, Sx.Wasm.Instr>}
  Wasm.Head.try_table{bt: Sx.Wasm.Blocktype, catches: List<&2, Sx.Wasm.Catch>}

# the head of an instruction: an instruction, the start of a structured one,
# its else (0x05), or the end of a block (0x0B)
type Wasm.Token is Data:
  Wasm.Token.instr{x: Sx.Wasm.Instr}
  Wasm.Token.start{h: Wasm.Head}
  Wasm.Token.else{}
  Wasm.Token.end{}

# an open block: its start, and the instructions before it in its own block,
# the last first
type Wasm.Open is Data:
  Wasm.Open{h: Wasm.Head, before: List<&2, Sx.Wasm.Instr>}

# a character of a name being read (spec 5.2.4): the bytes it has left, its
# value so far, and the least value of its number of bytes
type Wasm.Char is Data:
  Wasm.Char{left: Nat, ch: U32, min: U32}

# a reference type (spec 5.3.4): whether it holds null, and its heap type
type Wasm.Reftype is Data:
  Wasm.Reftype{null: Bool, ht: Sx.Wasm.Heaptype}

# locals of a function (spec 5.5.13): their number, and their type
type Wasm.Locals is Data:
  Wasm.Locals{n: U32, t: Sx.Wasm.Valtype}

# a function's code (spec 5.5.13): its locals and its body
type Wasm.Code is Data:
  Wasm.Code{locals: List<&2, Sx.Wasm.Valtype>, body: List<&2, Sx.Wasm.Instr>}

# a section (spec 5.5.2): its id, and its content
type Wasm.Section is Data:
  Wasm.Section{id: Nat, content: List<&2, Word(8n)>}

# Combinators
# -----------

# x, when ok holds
def Wasm.keep(-A: Data, ok: Bool, x: A) -> Maybe<&2, A>:
  match ok:
    case True{}:
      Some{x}
    case False{}:
      None{}

# x and the bytes after it, when ok holds
def Wasm.decode.keep(-A: Data, ok: Bool, x: A, rest: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<A>>:
  match ok:
    case True{}:
      Some{Wasm.Decoded{x, rest}}
    case False{}:
      None{}

# the value of m and the bytes after it, then f of them
def Wasm.decode.bind(
  -A: Data, -B: Data, m: Maybe<&2, Wasm.Decoded<A>>, f: A -> List<&2, Word(8n)> -> Maybe<&2, Wasm.Decoded<B>>
) -> Maybe<&2, Wasm.Decoded<B>>:
  match m:
    case None{}:
      None{}
    case Some{Wasm.Decoded{x, rest}}:
      f(x, rest)

# the value of m, made a value of f
def Wasm.decode.map(-A: Data, -B: Data, f: A -> B, m: Maybe<&2, Wasm.Decoded<A>>) -> Maybe<&2, Wasm.Decoded<B>>:
  match m:
    case None{}:
      None{}
    case Some{Wasm.Decoded{x, rest}}:
      Some{Wasm.Decoded{f(x), rest}}

# the item x, then the items of m
def Wasm.decode.cons(-A: Data, x: A, m: Maybe<&2, Wasm.Decoded<List<&2, A>>>) -> Maybe<&2, Wasm.Decoded<List<&2, A>>>:
  match m:
    case None{}:
      None{}
    case Some{Wasm.Decoded{xs, rest}}:
      Some{Wasm.Decoded{Con{x, xs}, rest}}

# the value of m, when it takes all of the bytes
def Wasm.decode.done(-A: Data, m: Maybe<&2, Wasm.Decoded<A>>) -> Maybe<&2, A>:
  match m:
    case Some{Wasm.Decoded{x, Nil{}}}:
      Some{x}
    case _:
      None{}

# the value of m, when it takes all of its bytes, then the bytes after
def Wasm.decode.whole(-A: Data, m: Maybe<&2, Wasm.Decoded<A>>, after: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<A>>:
  match m:
    case Some{Wasm.Decoded{x, Nil{}}}:
      Some{Wasm.Decoded{x, after}}
    case _:
      None{}

# Values
# ------

# bit i of the word w; 0 past its bits
def Wasm.word.bit(n: Nat, w: Word(n), i: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{h, t}:
          match i:
            case 0n:
              h
            case 1n+j:
              Wasm.word.bit(p, t, j)

# every bit of the word w is s
def Wasm.word.is_all(+s: Bool, n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Bool.not(Bool.xor(h, s)) && Wasm.word.is_all(s, p, t)

# the n bits of a, then the m bits of b
def Wasm.word.cat(n: Nat, -m: Nat, a: Word(n), b: Word(m)) -> Word(Nat.add(n, m)):
  match n:
    case 0n:
      b
    case 1n+p:
      match a:
        case WCon{h, t}:
          WCon{h, Wasm.word.cat(p, m, t, b)}

# the bit h, then the bits of m
def Wasm.word.con(-k: Nat, h: Bool, m: Maybe<&2, Word(k)>) -> Maybe<&2, Word(1n+k)>:
  match m:
    case None{}:
      None{}
    case Some{w}:
      Some{WCon{h, w}}

# the low k bits of the word w, 0s past its bits, when its bits from k up are
# all 0
def Wasm.word.fit(k: Nat, n: Nat, w: Word(n)) -> Maybe<&2, Word(k)>:
  match k n:
    case 0n _:
      Wasm.keep(Word(0n), Wasm.word.is_all(False{}, n, w), WNil{})
    case 1n+q 0n:
      Some{Word.zero(1n+q)}
    case 1n+q 1n+p:
      match w:
        case WCon{h, t}:
          Wasm.word.con(q, h, Wasm.word.fit(q, p, t))

# the low k bits of the word w, copies of the bit s past its bits, then the
# bit s, when its bits from k up are all s: w and s as a number of k + 1 bits
# in two's complement
def Wasm.word.sfit(k: Nat, +s: Bool, n: Nat, w: Word(n)) -> Maybe<&2, Word(1n+k)>:
  match k n:
    case 0n _:
      Wasm.keep(Word(1n), Wasm.word.is_all(s, n, w), WCon{s, WNil{}})
    case 1n+q 0n:
      Wasm.word.con(1n+q, s, Wasm.word.sfit(q, s, 0n, WNil{}))
    case 1n+q 1n+p:
      match w:
        case WCon{h, t}:
          Wasm.word.con(1n+q, h, Wasm.word.sfit(q, s, p, t))

# a byte of a LEB128 number is its last when its bit 7 is 0
def Wasm.byte.is_last(b: Word(8n)) -> Bool:
  Bool.not(Wasm.word.bit(8n, b, 7n))

# a last byte gives x; after another, more decodes the rest
def Wasm.decode.leb.if(
  -A: Data, last: Bool, x: Maybe<&2, A>, rest: List<&2, Word(8n)>, more: List<&2, Word(8n)> -> Maybe<&2, Wasm.Decoded<A>>
) -> Maybe<&2, Wasm.Decoded<A>>:
  match last x:
    case True{} None{}:
      None{}
    case True{} Some{v}:
      Some{Wasm.Decoded{v, rest}}
    case False{} _:
      more(rest)

# the low 7 bits of the byte b, then the bits of the number after it
def Wasm.decode.leb.more(-p: Nat, b: Word(8n), m: Maybe<&2, Wasm.Decoded<Word(1n+p)>>) -> Maybe<&2, Wasm.Decoded<Word(8n+p)>>:
  match m:
    case None{}:
      None{}
    case Some{Wasm.Decoded{w, rest}}:
      Some{Wasm.Decoded{Wasm.word.cat(7n, 1n+p, Sd.Word.low(7n, 1n, b), w), rest}}

# uN, an unsigned LEB128 number of at most n bits (spec 5.2.2), as its N bits:
#   a byte n < 2^7 with n < 2^N is n; a byte n >= 2^7 with N > 7, then
#   m of u(N-7), is 2^7 * m + (n - 2^7)
def Wasm.decode.uleb(+n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Word(n)>>:
  match n bs:
    case _ Nil{}:
      None{}
    case 8n+p Con{+b, rest}:
      Wasm.decode.leb.if(Word(8n+p), Wasm.byte.is_last(b), Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, b)), rest,
        r => Wasm.decode.leb.more(p, b, Wasm.decode.uleb(1n+p, r)))
    case k Con{+b, rest}:
      Wasm.decode.leb.if(Word(k), Wasm.byte.is_last(b), Wasm.word.fit(k, 7n, Sd.Word.low(7n, 1n, b)), rest,
        r => None{})

# sN, a signed LEB128 number of at most n bits (spec 5.2.2), as its N bits in
# two's complement:
#   a byte n < 2^6 with n < 2^(N-1) is n; a byte 2^6 <= n < 2^7 with
#   n >= 2^7 - 2^(N-1) is n - 2^7; a byte n >= 2^7 with N > 7, then i of
#   s(N-7), is 2^7 * i + (n - 2^7)
def Wasm.decode.sleb(+n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Word(n)>>:
  match n bs:
    case _ Nil{}:
      None{}
    case 8n+p Con{+b, rest}:
      Wasm.decode.leb.if(Word(8n+p), Wasm.byte.is_last(b),
        Wasm.word.sfit(7n+p, Wasm.word.bit(8n, b, 6n), 6n, Sd.Word.low(6n, 2n, b)), rest,
        r => Wasm.decode.leb.more(p, b, Wasm.decode.sleb(1n+p, r)))
    case 1n+q Con{+b, rest}:
      Wasm.decode.leb.if(Word(1n+q), Wasm.byte.is_last(b),
        Wasm.word.sfit(q, Wasm.word.bit(8n, b, 6n), 6n, Sd.Word.low(6n, 2n, b)), rest,
        r => None{})
    case 0n Con{_, _}:
      None{}

# u32 (spec 5.2.2)
def Wasm.decode.u32(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<U32>>:
  Wasm.decode.map(Word(32n), U32, w => U32{w}, Wasm.decode.uleb(32n, bs))

# u64 (spec 5.2.2)
def Wasm.decode.u64(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Word(64n)>>:
  Wasm.decode.uleb(64n, bs)

# the number of an s33 (spec 5.2.2) at least 0, which fits a u32
def Wasm.decode.s33.if(+w: Word(33n), rest: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<U32>>:
  Wasm.decode.keep(U32, Bool.not(Wasm.word.bit(33n, w, 32n)), U32{Sd.Word.low(32n, 1n, w)}, rest)

def Wasm.decode.s33(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<U32>>:
  Wasm.decode.bind(Word(33n), U32, Wasm.decode.sleb(33n, bs), w => r => Wasm.decode.s33.if(w, r))

# the bits of the byte b, then the bits of m
def Wasm.decode.word.more(-p: Nat, b: Word(8n), m: Maybe<&2, Wasm.Decoded<Word(p)>>) -> Maybe<&2, Wasm.Decoded<Word(8n+p)>>:
  match m:
    case None{}:
      None{}
    case Some{Wasm.Decoded{w, rest}}:
      Some{Wasm.Decoded{Wasm.word.cat(8n, p, b, w), rest}}

# the n bits of n / 8 bytes, the lowest byte first: the bits of fN (spec
# 5.2.3) and of a v128 constant (spec 5.4.9)
def Wasm.decode.word(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Word(n)>>:
  match n:
    case 0n:
      Some{Wasm.Decoded{WNil{}, bs}}
    case 8n+p:
      match bs:
        case Nil{}:
          None{}
        case Con{b, rest}:
          Wasm.decode.word.more(p, b, Wasm.decode.word(p, rest))
    case _:
      None{}

# a byte (spec 5.2.1), as its value
def Wasm.decode.byte(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Nat>>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, rest}:
      Some{Wasm.Decoded{Word.to_nat(8n, b), rest}}

# the byte of the value b, exactly
def Wasm.decode.exact(+b: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Nat>>:
  match bs:
    case Nil{}:
      None{}
    case Con{c, rest}:
      +v = Word.to_nat(8n, c)
      Wasm.decode.keep(Nat, Nat.is_eq(b, v), v, rest)

def Wasm.has.if(zero: Bool, more: Unit -> Bool) -> Bool:
  match zero:
    case True{}:
      True{}
    case False{}:
      more(Unit{})

# xs holds at least n bytes
def Wasm.has(xs: List<&2, Word(8n)>, +n: U32) -> Bool:
  match xs:
    case Nil{}:
      U32.is_zero(n)
    case Con{_, rest}:
      Wasm.has.if(U32.is_zero(n), u => Wasm.has(rest, U32.sub(n, 1)))

# the length of a list (spec 5.1.3), which counts items of a byte or more, so
# no more than the bytes after it; only then is it made a Nat, as a larger
# one could take as many steps to make as it counts
def Wasm.decode.count.if(ok: Bool, n: U32, rest: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Nat>>:
  match ok:
    case True{}:
      Some{Wasm.Decoded{U32.to_nat(n), rest}}
    case False{}:
      None{}

def Wasm.decode.count(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Nat>>:
  Wasm.decode.bind(U32, Nat, Wasm.decode.u32(bs), +n => +r => Wasm.decode.count.if(Wasm.has(r, n), n, r))

# n bytes
def Wasm.decode.take(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<List<&2, Word(8n)>>>:
  match n:
    case 0n:
      Some{Wasm.Decoded{Nil{}, bs}}
    case 1n+p:
      match bs:
        case Nil{}:
          None{}
        case Con{b, rest}:
          Wasm.decode.cons(Word(8n), b, Wasm.decode.take(p, rest))

# n items, each decoded by d, which reads instructions with the fuel f
def Wasm.decode.items(
  ~A: Data, ~d: Nat -> List<&2, Word(8n)> -> Maybe<&2, Wasm.Decoded<A>>, +f: Nat, n: Nat, bs: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<List<&2, A>>>:
  match n:
    case 0n:
      Some{Wasm.Decoded{Nil{}, bs}}
    case 1n+p:
      Wasm.decode.bind(A, List<&2, A>, d(f, bs), x => r => Wasm.decode.cons(A, x, Wasm.decode.items(~A, ~d, f, p, r)))

# a list of items (spec 5.1.3), each decoded by d with the fuel f
def Wasm.decode.list(
  ~A: Data, ~d: Nat -> List<&2, Word(8n)> -> Maybe<&2, Wasm.Decoded<A>>, +f: Nat, bs: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<List<&2, A>>>:
  Wasm.decode.bind(Nat, List<&2, A>, Wasm.decode.count(bs), n => r => Wasm.decode.items(~A, ~d, f, n, r))

# a list of bytes
def Wasm.decode.bytes(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<List<&2, Word(8n)>>>:
  Wasm.decode.bind(Nat, List<&2, Word(8n)>, Wasm.decode.count(bs), n => r => Wasm.decode.take(n, r))

# a list of u32
def Wasm.decode.u32s(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<List<&2, U32>>>:
  Wasm.decode.list(~U32, ~(f => b => Wasm.decode.u32(b)), 0n, bs)

# a name (spec 5.2.4) is UTF-8: each character, of value ch, is 1 byte below
# 0x80 for ch < U+0080; or a first byte from 0xC0, 0xE0 or 0xF0 (to 0xF8)
# for 1, 2 or 3 more bytes, from 0x80 to 0xC0, which each give 6 more bits:
# 2 bytes for U+0080 <= ch < U+0800, 3 for U+0800 <= ch < U+10000, 4 for
# U+10000 <= ch < U+110000, and none for U+D800 <= ch < U+E000
def Wasm.utf8.first.if(+v: U32, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> Maybe<&2, Wasm.Char>:
  match a b c d e:
    case True{} _ _ _ _:
      Some{Wasm.Char{0n, v, 0}}
    case False{} True{} _ _ _:
      None{}
    case False{} False{} True{} _ _:
      Some{Wasm.Char{1n, U32.sub(v, 192), 128}}
    case False{} False{} False{} True{} _:
      Some{Wasm.Char{2n, U32.sub(v, 224), 2048}}
    case False{} False{} False{} False{} True{}:
      Some{Wasm.Char{3n, U32.sub(v, 240), 65536}}
    case False{} False{} False{} False{} False{}:
      None{}

def Wasm.utf8.first(+v: U32) -> Maybe<&2, Wasm.Char>:
  Wasm.utf8.first.if(v, U32.is_lt(v, 128), U32.is_lt(v, 192), U32.is_lt(v, 224), U32.is_lt(v, 240), U32.is_lt(v, 248))

# a byte after the first (ok: from 0x80 to 0xC0), with left bytes after it
def Wasm.utf8.more(ok: Bool, left: Nat, +ch: U32, +min: U32) -> Maybe<&2, Wasm.Char>:
  match ok left:
    case False{} _:
      None{}
    case True{} 0n:
      Wasm.keep(Wasm.Char, U32.is_le(min, ch) && U32.is_lt(ch, 1114112) && (U32.is_lt(ch, 55296) || U32.is_ge(ch, 57344)),
        Wasm.Char{0n, 0, 0})
    case True{} 1n+k:
      Some{Wasm.Char{1n+k, ch, min}}

# the state after the byte of value v
def Wasm.utf8.step(c: Wasm.Char, +v: U32) -> Maybe<&2, Wasm.Char>:
  match c:
    case Wasm.Char{left, ch, min}:
      match left:
        case 0n:
          Wasm.utf8.first(v)
        case 1n+k:
          Wasm.utf8.more(U32.is_ge(v, 128) && U32.is_lt(v, 192), k, U32.add(U32.mul(ch, 64), U32.sub(v, 128)), min)

def Wasm.utf8.if(m: Maybe<&2, Wasm.Char>, more: Wasm.Char -> Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{c}:
      more(c)

# the bytes xs end the characters, from the state c
def Wasm.utf8.go(xs: List<&2, Word(8n)>, c: Wasm.Char) -> Bool:
  match xs:
    case Nil{}:
      match c:
        case Wasm.Char{left, _, _}:
          Nat.is_eq(left, 0n)
    case Con{b, rest}:
      Wasm.utf8.if(Wasm.utf8.step(c, Sd.Byte.to_u32(b)), c2 => Wasm.utf8.go(rest, c2))

# a name (spec 5.2.4): a list of bytes, the UTF-8 of its characters
def Wasm.decode.name(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<List<&2, Word(8n)>>>:
  Wasm.decode.bind(List<&2, Word(8n)>, List<&2, Word(8n)>, Wasm.decode.bytes(bs), +xs => r =>
    Wasm.decode.keep(List<&2, Word(8n)>, Wasm.utf8.go(xs, Wasm.Char{0n, 0, 0}), xs, r))

# Types
# -----

# an abstract heap type (spec 5.3.3), by its byte; those of garbage-collected
# data (0x6A to 0x6E, and 0x71) are not covered
def Wasm.absheaptype(b: Nat) -> Maybe<&2, Sx.Wasm.Heaptype>:
  match b:
    case 105n:
      Some{Sx.Wasm.Heaptype.exn{}}
    case 111n:
      Some{Sx.Wasm.Heaptype.extern{}}
    case 112n:
      Some{Sx.Wasm.Heaptype.func{}}
    case 114n:
      Some{Sx.Wasm.Heaptype.noextern{}}
    case 115n:
      Some{Sx.Wasm.Heaptype.nofunc{}}
    case 116n:
      Some{Sx.Wasm.Heaptype.noexn{}}
    case _:
      None{}

# a heap type (spec 5.3.3): an abstract one, by its byte; or the index of a
# type, an s33 at least 0
def Wasm.decode.heaptype.of(
  m: Maybe<&2, Sx.Wasm.Heaptype>, rest: List<&2, Word(8n)>, bs: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Heaptype>>:
  match m:
    case Some{ht}:
      Some{Wasm.Decoded{ht, rest}}
    case None{}:
      Wasm.decode.map(U32, Sx.Wasm.Heaptype, x => Sx.Wasm.Heaptype.idx{x}, Wasm.decode.s33(bs))

def Wasm.decode.heaptype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Heaptype>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Wasm.decode.heaptype.of(Wasm.absheaptype(Word.to_nat(8n, b)), rest, Con{b, rest})

def Wasm.decode.reftype.abs(
  m: Maybe<&2, Sx.Wasm.Heaptype>, rest: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<Wasm.Reftype>>:
  match m:
    case None{}:
      None{}
    case Some{ht}:
      Some{Wasm.Decoded{Wasm.Reftype{True{}, ht}, rest}}

# a reference type (spec 5.3.4): 0x63 and a heap type, which holds null; 0x64
# and a heap type, which does not; or an abstract heap type, which holds null
def Wasm.decode.reftype.of(+b: Nat, rest: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Reftype>>:
  match b:
    case 99n:
      Wasm.decode.map(Sx.Wasm.Heaptype, Wasm.Reftype, ht => Wasm.Reftype{True{}, ht}, Wasm.decode.heaptype(rest))
    case 100n:
      Wasm.decode.map(Sx.Wasm.Heaptype, Wasm.Reftype, ht => Wasm.Reftype{False{}, ht}, Wasm.decode.heaptype(rest))
    case _:
      Wasm.decode.reftype.abs(Wasm.absheaptype(b), rest)

def Wasm.decode.reftype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Reftype>>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, rest}:
      Wasm.decode.reftype.of(Word.to_nat(8n, b), rest)

def Wasm.valtype.of(rt: Wasm.Reftype) -> Sx.Wasm.Valtype:
  match rt:
    case Wasm.Reftype{null, ht}:
      Sx.Wasm.Valtype.ref{null, ht}

# a value type (spec 5.3.5): a number type (spec 5.3.1), the vector type
# (spec 5.3.2), or a reference type
def Wasm.decode.valtype.of(b: Nat, rest: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Valtype>>:
  match b:
    case 127n:
      Some{Wasm.Decoded{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, rest}}
    case 126n:
      Some{Wasm.Decoded{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, rest}}
    case 125n:
      Some{Wasm.Decoded{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, rest}}
    case 124n:
      Some{Wasm.Decoded{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, rest}}
    case 123n:
      Some{Wasm.Decoded{Sx.Wasm.Valtype.v128{}, rest}}
    case _:
      Wasm.decode.map(Wasm.Reftype, Sx.Wasm.Valtype, rt => Wasm.valtype.of(rt), Wasm.decode.reftype(bs))

def Wasm.decode.valtype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Valtype>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Wasm.decode.valtype.of(Word.to_nat(8n, b), rest, Con{b, rest})

# a result type (spec 5.3.6): a list of value types
def Wasm.decode.resulttype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>:
  Wasm.decode.list(~Sx.Wasm.Valtype, ~(f => b => Wasm.decode.valtype(b)), 0n, bs)

# a function type (spec 5.3.7): 0x60, then the types of its parameters and of
# its results; the other composite types are of garbage-collected data
def Wasm.decode.functype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Functype>>:
  Wasm.decode.bind(Nat, Sx.Wasm.Functype, Wasm.decode.exact(96n, bs), z => r =>
    Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, Wasm.decode.resulttype(r), ps => r2 =>
      Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, qs => Sx.Wasm.Functype{ps, qs}, Wasm.decode.resulttype(r2))))

# a sub type (spec 5.3.8) that syntax.bend covers, a final function type with
# no supertypes: 0x4F (final) and an empty list of supertypes, then the
# function type; or the function type alone
def Wasm.decode.subtype.of(b: Nat, rest: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Functype>>:
  match b:
    case 79n:
      Wasm.decode.bind(List<&2, U32>, Sx.Wasm.Functype, Wasm.decode.u32s(rest), +xs => r =>
        Wasm.decode.bind(List<&2, U32>, Sx.Wasm.Functype, Wasm.decode.keep(List<&2, U32>, List.is_empty(&2, U32, xs), xs, r), z => r2 =>
          Wasm.decode.functype(r2)))
    case _:
      Wasm.decode.functype(bs)

def Wasm.decode.subtype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Functype>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Wasm.decode.subtype.of(Word.to_nat(8n, b), rest, Con{b, rest})

# the one item of a list
def Wasm.decode.one(-A: Data, xs: List<&2, A>, rest: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<A>>:
  match xs:
    case Con{x, Nil{}}:
      Some{Wasm.Decoded{x, rest}}
    case _:
      None{}

# a recursive type (spec 5.3.8) that syntax.bend covers: 0x4E and a list of
# one sub type, or the sub type alone
def Wasm.decode.rectype.of(b: Nat, rest: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Functype>>:
  match b:
    case 78n:
      Wasm.decode.bind(List<&2, Sx.Wasm.Functype>, Sx.Wasm.Functype,
        Wasm.decode.list(~Sx.Wasm.Functype, ~(f => c => Wasm.decode.subtype(c)), 0n, rest), ts => r =>
        Wasm.decode.one(Sx.Wasm.Functype, ts, r))
    case _:
      Wasm.decode.subtype(bs)

def Wasm.decode.rectype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Functype>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Wasm.decode.rectype.of(Word.to_nat(8n, b), rest, Con{b, rest})

# the limits after their minimum n, with a maximum when max holds
def Wasm.decode.limits.max(
  max: Bool, at: Sx.Wasm.Addrtype, n: Word(64n), bs: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Memtype>>:
  match max:
    case False{}:
      Some{Wasm.Decoded{Sx.Wasm.Memtype{at, Sx.Wasm.Limits{n, None{}}}, bs}}
    case True{}:
      Wasm.decode.map(Word(64n), Sx.Wasm.Memtype, m => Sx.Wasm.Memtype{at, Sx.Wasm.Limits{n, Some{m}}}, Wasm.decode.u64(bs))

def Wasm.decode.limits.of(at: Sx.Wasm.Addrtype, max: Bool, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Memtype>>:
  Wasm.decode.bind(Word(64n), Sx.Wasm.Memtype, Wasm.decode.u64(bs), n => r => Wasm.decode.limits.max(max, at, n, r))

# limits (spec 5.3.9), with their address type: the byte 0x00 (i32) or 0x04
# (i64), then a u64 minimum; or 0x01 (i32) or 0x05 (i64), then a u64 minimum
# and a u64 maximum
def Wasm.decode.limits.flag(flag: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Memtype>>:
  match flag:
    case 0n:
      Wasm.decode.limits.of(Sx.Wasm.Addrtype.i32{}, False{}, bs)
    case 1n:
      Wasm.decode.limits.of(Sx.Wasm.Addrtype.i32{}, True{}, bs)
    case 4n:
      Wasm.decode.limits.of(Sx.Wasm.Addrtype.i64{}, False{}, bs)
    case 5n:
      Wasm.decode.limits.of(Sx.Wasm.Addrtype.i64{}, True{}, bs)
    case _:
      None{}

# a memory type (spec 5.3.12): its limits
def Wasm.decode.memtype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Memtype>>:
  Wasm.decode.bind(Nat, Sx.Wasm.Memtype, Wasm.decode.byte(bs), flag => r => Wasm.decode.limits.flag(flag, r))

# a tag type (spec 5.3.10): 0x00, then a type index
def Wasm.decode.tagtype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<U32>>:
  Wasm.decode.bind(Nat, U32, Wasm.decode.exact(0n, bs), z => r => Wasm.decode.u32(r))

def Wasm.decode.mut(b: Nat, rest: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Bool>>:
  match b:
    case 0n:
      Some{Wasm.Decoded{False{}, rest}}
    case 1n:
      Some{Wasm.Decoded{True{}, rest}}
    case _:
      None{}

# a global type (spec 5.3.11): a value type, then 0x00 (constant) or 0x01
# (mutable)
def Wasm.decode.globaltype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Globaltype>>:
  Wasm.decode.bind(Sx.Wasm.Valtype, Sx.Wasm.Globaltype, Wasm.decode.valtype(bs), t => r =>
    Wasm.decode.bind(Nat, Sx.Wasm.Globaltype, Wasm.decode.byte(r), b => r2 =>
      Wasm.decode.map(Bool, Sx.Wasm.Globaltype, m => Sx.Wasm.Globaltype{m, t}, Wasm.decode.mut(b, r2))))

def Wasm.tabletype.of(rt: Wasm.Reftype, mt: Sx.Wasm.Memtype) -> Sx.Wasm.Tabletype:
  match rt mt:
    case Wasm.Reftype{null, ht} Sx.Wasm.Memtype{at, lim}:
      Sx.Wasm.Tabletype{at, lim, null, ht}

# a table type (spec 5.3.13): a reference type, then limits
def Wasm.decode.tabletype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Tabletype>>:
  Wasm.decode.bind(Wasm.Reftype, Sx.Wasm.Tabletype, Wasm.decode.reftype(bs), rt => r =>
    Wasm.decode.map(Sx.Wasm.Memtype, Sx.Wasm.Tabletype, mt => Wasm.tabletype.of(rt, mt), Wasm.decode.memtype(r)))

# Instructions
# ------------

# an instruction of no more bytes
def Wasm.decode.as(x: Sx.Wasm.Instr, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Some{Wasm.Decoded{Wasm.Token.instr{x}, bs}}

# an instruction with a u32 immediate, which k turns into the instruction
def Wasm.decode.index(k: U32 -> Sx.Wasm.Instr, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(U32, Wasm.Token, Wasm.decode.u32(bs), i => r => Wasm.decode.as(k(i), r))

# an instruction with two u32 immediates, in their order
def Wasm.decode.index2(k: U32 -> U32 -> Sx.Wasm.Instr, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(U32, Wasm.Token, Wasm.decode.u32(bs), i => r => Wasm.decode.index(k(i), r))

# a vector instruction (spec 5.4.9) of the operator op
def Wasm.decode.v(op: Sx.Wasm.Vecop, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.as(Sx.Wasm.Instr.vec{op}, bs)

# a lane index (spec 5.4.9): a byte, here below 0x80. No shape has a lane
# from 0x80, so validation fails on one; the reference interpreter reads such
# a byte as the first of a LEB128 u8 and can find the module malformed, so the
# decoder takes no such byte
def Wasm.decode.laneidx(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Nat>>:
  Wasm.decode.bind(Nat, Nat, Wasm.decode.byte(bs), +l => r => Wasm.decode.keep(Nat, Nat.is_lt(l, 128n), l, r))

# an instruction with a lane index
def Wasm.decode.lane(k: Nat -> Sx.Wasm.Instr, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Nat, Wasm.Token, Wasm.decode.laneidx(bs), l => r => Wasm.decode.as(k(l), r))

# the vector shapes (spec 2.4.2)
def Wasm.i8x16() -> Sx.Wasm.Shape:
  Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{8n}, 16n}

def Wasm.i16x8() -> Sx.Wasm.Shape:
  Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{16n}, 8n}

def Wasm.i32x4() -> Sx.Wasm.Shape:
  Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{32n}, 4n}

def Wasm.i64x2() -> Sx.Wasm.Shape:
  Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{64n}, 2n}

def Wasm.f32x4() -> Sx.Wasm.Shape:
  Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{32n}, 4n}

def Wasm.f64x2() -> Sx.Wasm.Shape:
  Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{64n}, 2n}

# i8x16.shuffle (spec 5.4.9): 16 lane indices
def Wasm.decode.shuffle(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(List<&2, Nat>, Wasm.Token, Wasm.decode.items(~Nat, ~(f => b => Wasm.decode.laneidx(b)), 0n, 16n, bs), ls => r =>
    Wasm.decode.v(Sx.Wasm.Vecop.shuffle{ls}, r))

# v128.const (spec 5.4.9): 16 bytes, the lowest first
def Wasm.decode.v128(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Word(128n), Wasm.Token, Wasm.decode.word(128n, bs), w => r =>
    Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.v128{w}}, r))

# the alignment and memory of a memarg after its u32 flags n (spec 5.4.5):
# below 2^6, n, of memory 0; from 2^6 to 2^7, n - 2^6, of the memory index
# that follows; then a u64 offset. Flags of 2^7 or more are malformed
def Wasm.decode.memarg.of(low: Bool, flagged: Bool, n: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Memarg>>:
  match low flagged:
    case True{} _:
      Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{0, n, o}, Wasm.decode.u64(bs))
    case False{} True{}:
      Wasm.decode.bind(U32, Sx.Wasm.Memarg, Wasm.decode.u32(bs), x => r =>
        Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, U32.sub(n, 64), o}, Wasm.decode.u64(r)))
    case False{} False{}:
      None{}

def Wasm.decode.memarg(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Memarg>>:
  Wasm.decode.bind(U32, Sx.Wasm.Memarg, Wasm.decode.u32(bs), +n => r =>
    Wasm.decode.memarg.of(U32.is_lt(n, 64), U32.is_lt(n, 128), n, r))

# a memory instruction with a memarg (spec 5.4.5)
def Wasm.decode.mem(k: Sx.Wasm.Memarg -> Sx.Wasm.Instr, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Sx.Wasm.Memarg, Wasm.Token, Wasm.decode.memarg(bs), ma => r => Wasm.decode.as(k(ma), r))

# a memory instruction with a memarg, then a lane index (spec 5.4.9)
def Wasm.decode.mem_lane(k: Sx.Wasm.Memarg -> Nat -> Sx.Wasm.Instr, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Sx.Wasm.Memarg, Wasm.Token, Wasm.decode.memarg(bs), ma => r => Wasm.decode.lane(k(ma), r))

def Wasm.decode.load(t: Sx.Wasm.Numtype, pack: Maybe<&2, Sx.Wasm.Pack>, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.mem(ma => Sx.Wasm.Instr.load{t, pack, ma}, bs)

def Wasm.decode.store(t: Sx.Wasm.Numtype, bits: Maybe<&2, Nat>, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.mem(ma => Sx.Wasm.Instr.store{t, bits, ma}, bs)

# the block type of a first byte that is 0x40 (empty), below 0x40 or from 0x80
# (the first of an s33, index), or else of a value type
def Wasm.decode.blocktype.if(
  empty: Bool, index: Bool, rest: List<&2, Word(8n)>, bs: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Blocktype>>:
  match empty index:
    case True{} _:
      Some{Wasm.Decoded{Sx.Wasm.Blocktype.empty{}, rest}}
    case False{} True{}:
      Wasm.decode.map(U32, Sx.Wasm.Blocktype, x => Sx.Wasm.Blocktype.index{x}, Wasm.decode.s33(bs))
    case False{} False{}:
      Wasm.decode.map(Sx.Wasm.Valtype, Sx.Wasm.Blocktype, t => Sx.Wasm.Blocktype.value{t}, Wasm.decode.valtype(bs))

# a block type (spec 5.4.2): 0x40, of no values; a value type, of one result;
# or a type index, an s33 at least 0. A value type begins with a byte from
# 0x40 to 0x80, which s33 reads as a number below 0
def Wasm.decode.blocktype(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Blocktype>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      +v = Word.to_nat(8n, b)
      Wasm.decode.blocktype.if(Nat.is_eq(v, 64n), Nat.is_lt(v, 64n) || Nat.is_ge(v, 128n), rest, Con{b, rest})

# the start of a block, a loop or an if (spec 5.4.2): its block type
def Wasm.decode.block(k: Sx.Wasm.Blocktype -> Wasm.Head, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.map(Sx.Wasm.Blocktype, Wasm.Token, bt => Wasm.Token.start{k(bt)}, Wasm.decode.blocktype(bs))

# a catch clause (spec 5.4.2): 0x00 (catch) or 0x01 (catch_ref), then a tag
# index and a label index; or 0x02 (catch_all) or 0x03 (catch_all_ref), then a
# label index
def Wasm.decode.catch.of(b: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Catch>>:
  match b:
    case 0n:
      Wasm.decode.bind(U32, Sx.Wasm.Catch, Wasm.decode.u32(bs), x => r =>
        Wasm.decode.map(U32, Sx.Wasm.Catch, l => Sx.Wasm.Catch.tag{x, l}, Wasm.decode.u32(r)))
    case 1n:
      Wasm.decode.bind(U32, Sx.Wasm.Catch, Wasm.decode.u32(bs), x => r =>
        Wasm.decode.map(U32, Sx.Wasm.Catch, l => Sx.Wasm.Catch.tag_ref{x, l}, Wasm.decode.u32(r)))
    case 2n:
      Wasm.decode.map(U32, Sx.Wasm.Catch, l => Sx.Wasm.Catch.all{l}, Wasm.decode.u32(bs))
    case 3n:
      Wasm.decode.map(U32, Sx.Wasm.Catch, l => Sx.Wasm.Catch.all_ref{l}, Wasm.decode.u32(bs))
    case _:
      None{}

def Wasm.decode.catch(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Catch>>:
  Wasm.decode.bind(Nat, Sx.Wasm.Catch, Wasm.decode.byte(bs), b => r => Wasm.decode.catch.of(b, r))

# the start of a try_table (spec 5.4.2): its block type, then a list of catch
# clauses
def Wasm.decode.try_table(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Sx.Wasm.Blocktype, Wasm.Token, Wasm.decode.blocktype(bs), bt => r =>
    Wasm.decode.map(List<&2, Sx.Wasm.Catch>, Wasm.Token, cs => Wasm.Token.start{Wasm.Head.try_table{bt, cs}},
      Wasm.decode.list(~Sx.Wasm.Catch, ~(f => b => Wasm.decode.catch(b)), 0n, r)))

# br_table (spec 5.4.2): a list of label indices, then the default label index
def Wasm.decode.br_table(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(List<&2, U32>, Wasm.Token, Wasm.decode.u32s(bs), ls => r =>
    Wasm.decode.index(d => Sx.Wasm.Instr.br_table{ls, d}, r))

# select with types (spec 5.4.1): a list of value types, of which syntax.bend
# holds one
def Wasm.decode.select(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Wasm.Token, Wasm.decode.resulttype(bs), ts => r =>
    Wasm.decode.bind(Sx.Wasm.Valtype, Wasm.Token, Wasm.decode.one(Sx.Wasm.Valtype, ts, r), t => r2 =>
      Wasm.decode.as(Sx.Wasm.Instr.select{Some{t}}, r2)))

# the constants (spec 5.4.8): i32 and i64 of a signed LEB128 number, f32 and
# f64 of their bytes, the lowest first
def Wasm.decode.i32(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Word(32n), Wasm.Token, Wasm.decode.sleb(32n, bs), w => r =>
    Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}, r))

def Wasm.decode.i64(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Word(64n), Wasm.Token, Wasm.decode.sleb(64n, bs), w => r =>
    Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w}}, r))

def Wasm.decode.f32(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Word(32n), Wasm.Token, Wasm.decode.word(32n, bs), w => r =>
    Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.f32{w}}, r))

def Wasm.decode.f64(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Word(64n), Wasm.Token, Wasm.decode.word(64n, bs), w => r =>
    Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.f64{w}}, r))

# ref.null (spec 5.4.6): a heap type
def Wasm.decode.ref_null(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  Wasm.decode.bind(Sx.Wasm.Heaptype, Wasm.Token, Wasm.decode.heaptype(bs), ht => r =>
    Wasm.decode.as(Sx.Wasm.Instr.ref_null{ht}, r))

# a numeric instruction (spec 5.4.8) of opcode op, from 0x45 to 0xC4, which has
# no immediates
def Wasm.decode.numeric(op: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  match op:
    case 69n:
      Wasm.decode.as(Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, bs)
    case 70n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}}, bs)
    case 71n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ne{}}, bs)
    case 72n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.lt{True{}}}, bs)
    case 73n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.lt{False{}}}, bs)
    case 74n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.gt{True{}}}, bs)
    case 75n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.gt{False{}}}, bs)
    case 76n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.le{True{}}}, bs)
    case 77n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.le{False{}}}, bs)
    case 78n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ge{True{}}}, bs)
    case 79n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ge{False{}}}, bs)
    case 80n:
      Wasm.decode.as(Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, bs)
    case 81n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}}, bs)
    case 82n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ne{}}, bs)
    case 83n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{True{}}}, bs)
    case 84n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}, bs)
    case 85n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{True{}}}, bs)
    case 86n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}}, bs)
    case 87n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.le{True{}}}, bs)
    case 88n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.le{False{}}}, bs)
    case 89n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{True{}}}, bs)
    case 90n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}}, bs)
    case 91n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Relop.eq{}}, bs)
    case 92n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Relop.ne{}}, bs)
    case 93n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Relop.flt{}}, bs)
    case 94n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Relop.fgt{}}, bs)
    case 95n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Relop.fle{}}, bs)
    case 96n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Relop.fge{}}, bs)
    case 97n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Relop.eq{}}, bs)
    case 98n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Relop.ne{}}, bs)
    case 99n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Relop.flt{}}, bs)
    case 100n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Relop.fgt{}}, bs)
    case 101n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Relop.fle{}}, bs)
    case 102n:
      Wasm.decode.as(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Relop.fge{}}, bs)
    case 103n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Unop.clz{}}, bs)
    case 104n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Unop.ctz{}}, bs)
    case 105n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Unop.popcnt{}}, bs)
    case 106n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, bs)
    case 107n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, bs)
    case 108n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, bs)
    case 109n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.div{True{}}}, bs)
    case 110n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.div{False{}}}, bs)
    case 111n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.rem{True{}}}, bs)
    case 112n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.rem{False{}}}, bs)
    case 113n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, bs)
    case 114n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, bs)
    case 115n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.xor{}}, bs)
    case 116n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, bs)
    case 117n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{True{}}}, bs)
    case 118n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, bs)
    case 119n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.rotl{}}, bs)
    case 120n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.rotr{}}, bs)
    case 121n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Unop.clz{}}, bs)
    case 122n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Unop.ctz{}}, bs)
    case 123n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Unop.popcnt{}}, bs)
    case 124n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, bs)
    case 125n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}, bs)
    case 126n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, bs)
    case 127n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{True{}}}, bs)
    case 128n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}, bs)
    case 129n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{True{}}}, bs)
    case 130n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}, bs)
    case 131n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}, bs)
    case 132n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}, bs)
    case 133n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}, bs)
    case 134n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, bs)
    case 135n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{True{}}}, bs)
    case 136n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, bs)
    case 137n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rotl{}}, bs)
    case 138n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rotr{}}, bs)
    case 139n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.abs{}}, bs)
    case 140n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.neg{}}, bs)
    case 141n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.ceil{}}, bs)
    case 142n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.floor{}}, bs)
    case 143n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.trunc{}}, bs)
    case 144n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.nearest{}}, bs)
    case 145n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.sqrt{}}, bs)
    case 146n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.add{}}, bs)
    case 147n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.sub{}}, bs)
    case 148n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.mul{}}, bs)
    case 149n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.fdiv{}}, bs)
    case 150n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.min{}}, bs)
    case 151n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.max{}}, bs)
    case 152n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.copysign{}}, bs)
    case 153n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Unop.abs{}}, bs)
    case 154n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Unop.neg{}}, bs)
    case 155n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Unop.ceil{}}, bs)
    case 156n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Unop.floor{}}, bs)
    case 157n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Unop.trunc{}}, bs)
    case 158n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Unop.nearest{}}, bs)
    case 159n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Unop.sqrt{}}, bs)
    case 160n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Binop.add{}}, bs)
    case 161n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Binop.sub{}}, bs)
    case 162n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Binop.mul{}}, bs)
    case 163n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Binop.fdiv{}}, bs)
    case 164n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Binop.min{}}, bs)
    case 165n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Binop.max{}}, bs)
    case 166n:
      Wasm.decode.as(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Binop.copysign{}}, bs)
    case 167n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, bs)
    case 168n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc{True{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 169n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc{False{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 170n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc{True{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 171n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc{False{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 172n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Sx.Wasm.Numtype.i32{}}, bs)
    case 173n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, bs)
    case 174n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc{True{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 175n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc{False{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 176n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc{True{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 177n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc{False{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 178n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.convert{True{}}, Sx.Wasm.Numtype.i32{}}, bs)
    case 179n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.convert{False{}}, Sx.Wasm.Numtype.i32{}}, bs)
    case 180n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.convert{True{}}, Sx.Wasm.Numtype.i64{}}, bs)
    case 181n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.convert{False{}}, Sx.Wasm.Numtype.i64{}}, bs)
    case 182n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.demote{}, Sx.Wasm.Numtype.f64{}}, bs)
    case 183n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Cvtop.convert{True{}}, Sx.Wasm.Numtype.i32{}}, bs)
    case 184n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Cvtop.convert{False{}}, Sx.Wasm.Numtype.i32{}}, bs)
    case 185n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Cvtop.convert{True{}}, Sx.Wasm.Numtype.i64{}}, bs)
    case 186n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Cvtop.convert{False{}}, Sx.Wasm.Numtype.i64{}}, bs)
    case 187n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Cvtop.promote{}, Sx.Wasm.Numtype.f32{}}, bs)
    case 188n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.reinterpret{}, Sx.Wasm.Numtype.f32{}}, bs)
    case 189n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.reinterpret{}, Sx.Wasm.Numtype.f64{}}, bs)
    case 190n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.reinterpret{}, Sx.Wasm.Numtype.i32{}}, bs)
    case 191n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f64{}, Sx.Wasm.Cvtop.reinterpret{}, Sx.Wasm.Numtype.i64{}}, bs)
    case 192n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Unop.extend{8n}}, bs)
    case 193n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Unop.extend{16n}}, bs)
    case 194n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Unop.extend{8n}}, bs)
    case 195n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Unop.extend{16n}}, bs)
    case 196n:
      Wasm.decode.as(Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Unop.extend{32n}}, bs)
    case _:
      None{}
# an instruction of the prefix 0xFC (spec 5.4.4, 5.4.5, 5.4.8), by its u32
# opcode op: saturating truncation, and bulk memory and table instructions
def Wasm.decode.fc(op: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  match op:
    case 0n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc_sat{True{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 1n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc_sat{False{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 2n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc_sat{True{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 3n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.trunc_sat{False{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 4n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc_sat{True{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 5n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc_sat{False{}}, Sx.Wasm.Numtype.f32{}}, bs)
    case 6n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc_sat{True{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 7n:
      Wasm.decode.as(Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.trunc_sat{False{}}, Sx.Wasm.Numtype.f64{}}, bs)
    case 8n:
      Wasm.decode.index2(y => x => Sx.Wasm.Instr.memory_init{x, y}, bs)
    case 9n:
      Wasm.decode.index(x => Sx.Wasm.Instr.data_drop{x}, bs)
    case 10n:
      Wasm.decode.index2(x => y => Sx.Wasm.Instr.memory_copy{x, y}, bs)
    case 11n:
      Wasm.decode.index(x => Sx.Wasm.Instr.memory_fill{x}, bs)
    case 12n:
      Wasm.decode.index2(y => x => Sx.Wasm.Instr.table_init{x, y}, bs)
    case 13n:
      Wasm.decode.index(x => Sx.Wasm.Instr.elem_drop{x}, bs)
    case 14n:
      Wasm.decode.index2(x => y => Sx.Wasm.Instr.table_copy{x, y}, bs)
    case 15n:
      Wasm.decode.index(x => Sx.Wasm.Instr.table_grow{x}, bs)
    case 16n:
      Wasm.decode.index(x => Sx.Wasm.Instr.table_size{x}, bs)
    case 17n:
      Wasm.decode.index(x => Sx.Wasm.Instr.table_fill{x}, bs)
    case _:
      None{}
# an instruction of the prefix 0xFD (spec 5.4.9), by its u32 opcode op: the
# vector instructions, with relaxed ones from 256
def Wasm.decode.fd(op: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  match op:
    case 0n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.full{}, ma}, bs)
    case 1n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.extend{8n, 8n, True{}}, ma}, bs)
    case 2n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.extend{8n, 8n, False{}}, ma}, bs)
    case 3n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.extend{16n, 4n, True{}}, ma}, bs)
    case 4n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.extend{16n, 4n, False{}}, ma}, bs)
    case 5n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.extend{32n, 2n, True{}}, ma}, bs)
    case 6n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.extend{32n, 2n, False{}}, ma}, bs)
    case 7n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.splat{8n}, ma}, bs)
    case 8n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.splat{16n}, ma}, bs)
    case 9n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.splat{32n}, ma}, bs)
    case 10n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.splat{64n}, ma}, bs)
    case 11n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vstore{ma}, bs)
    case 12n:
      Wasm.decode.v128(bs)
    case 13n:
      Wasm.decode.shuffle(bs)
    case 14n:
      Wasm.decode.v(Sx.Wasm.Vecop.swizzle{}, bs)
    case 15n:
      Wasm.decode.v(Sx.Wasm.Vecop.splat{Wasm.i8x16()}, bs)
    case 16n:
      Wasm.decode.v(Sx.Wasm.Vecop.splat{Wasm.i16x8()}, bs)
    case 17n:
      Wasm.decode.v(Sx.Wasm.Vecop.splat{Wasm.i32x4()}, bs)
    case 18n:
      Wasm.decode.v(Sx.Wasm.Vecop.splat{Wasm.i64x2()}, bs)
    case 19n:
      Wasm.decode.v(Sx.Wasm.Vecop.splat{Wasm.f32x4()}, bs)
    case 20n:
      Wasm.decode.v(Sx.Wasm.Vecop.splat{Wasm.f64x2()}, bs)
    case 21n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.i8x16(), True{}, l}}, bs)
    case 22n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.i8x16(), False{}, l}}, bs)
    case 23n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.replace_lane{Wasm.i8x16(), l}}, bs)
    case 24n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.i16x8(), True{}, l}}, bs)
    case 25n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.i16x8(), False{}, l}}, bs)
    case 26n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.replace_lane{Wasm.i16x8(), l}}, bs)
    case 27n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.i32x4(), False{}, l}}, bs)
    case 28n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.replace_lane{Wasm.i32x4(), l}}, bs)
    case 29n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.i64x2(), False{}, l}}, bs)
    case 30n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.replace_lane{Wasm.i64x2(), l}}, bs)
    case 31n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.f32x4(), False{}, l}}, bs)
    case 32n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.replace_lane{Wasm.f32x4(), l}}, bs)
    case 33n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.extract_lane{Wasm.f64x2(), False{}, l}}, bs)
    case 34n:
      Wasm.decode.lane(l => Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.replace_lane{Wasm.f64x2(), l}}, bs)
    case 35n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.eq{}}, bs)
    case 36n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.ne{}}, bs)
    case 37n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.lt{True{}}}, bs)
    case 38n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.lt{False{}}}, bs)
    case 39n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.gt{True{}}}, bs)
    case 40n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.gt{False{}}}, bs)
    case 41n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.le{True{}}}, bs)
    case 42n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.le{False{}}}, bs)
    case 43n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.ge{True{}}}, bs)
    case 44n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i8x16(), Sx.Wasm.Relop.ge{False{}}}, bs)
    case 45n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.eq{}}, bs)
    case 46n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.ne{}}, bs)
    case 47n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.lt{True{}}}, bs)
    case 48n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.lt{False{}}}, bs)
    case 49n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.gt{True{}}}, bs)
    case 50n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.gt{False{}}}, bs)
    case 51n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.le{True{}}}, bs)
    case 52n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.le{False{}}}, bs)
    case 53n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.ge{True{}}}, bs)
    case 54n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i16x8(), Sx.Wasm.Relop.ge{False{}}}, bs)
    case 55n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.eq{}}, bs)
    case 56n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.ne{}}, bs)
    case 57n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.lt{True{}}}, bs)
    case 58n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.lt{False{}}}, bs)
    case 59n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.gt{True{}}}, bs)
    case 60n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.gt{False{}}}, bs)
    case 61n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.le{True{}}}, bs)
    case 62n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.le{False{}}}, bs)
    case 63n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.ge{True{}}}, bs)
    case 64n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i32x4(), Sx.Wasm.Relop.ge{False{}}}, bs)
    case 65n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f32x4(), Sx.Wasm.Relop.eq{}}, bs)
    case 66n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f32x4(), Sx.Wasm.Relop.ne{}}, bs)
    case 67n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f32x4(), Sx.Wasm.Relop.flt{}}, bs)
    case 68n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f32x4(), Sx.Wasm.Relop.fgt{}}, bs)
    case 69n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f32x4(), Sx.Wasm.Relop.fle{}}, bs)
    case 70n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f32x4(), Sx.Wasm.Relop.fge{}}, bs)
    case 71n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f64x2(), Sx.Wasm.Relop.eq{}}, bs)
    case 72n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f64x2(), Sx.Wasm.Relop.ne{}}, bs)
    case 73n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f64x2(), Sx.Wasm.Relop.flt{}}, bs)
    case 74n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f64x2(), Sx.Wasm.Relop.fgt{}}, bs)
    case 75n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f64x2(), Sx.Wasm.Relop.fle{}}, bs)
    case 76n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.f64x2(), Sx.Wasm.Relop.fge{}}, bs)
    case 77n:
      Wasm.decode.v(Sx.Wasm.Vecop.vvnot{}, bs)
    case 78n:
      Wasm.decode.v(Sx.Wasm.Vecop.vvand{}, bs)
    case 79n:
      Wasm.decode.v(Sx.Wasm.Vecop.vvandnot{}, bs)
    case 80n:
      Wasm.decode.v(Sx.Wasm.Vecop.vvor{}, bs)
    case 81n:
      Wasm.decode.v(Sx.Wasm.Vecop.vvxor{}, bs)
    case 82n:
      Wasm.decode.v(Sx.Wasm.Vecop.vvbitselect{}, bs)
    case 83n:
      Wasm.decode.v(Sx.Wasm.Vecop.vvany_true{}, bs)
    case 84n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vload_lane{8n, ma, l}, bs)
    case 85n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vload_lane{16n, ma, l}, bs)
    case 86n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vload_lane{32n, ma, l}, bs)
    case 87n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vload_lane{64n, ma, l}, bs)
    case 88n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vstore_lane{8n, ma, l}, bs)
    case 89n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vstore_lane{16n, ma, l}, bs)
    case 90n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vstore_lane{32n, ma, l}, bs)
    case 91n:
      Wasm.decode.mem_lane(ma => l => Sx.Wasm.Instr.vstore_lane{64n, ma, l}, bs)
    case 92n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.zero{32n}, ma}, bs)
    case 93n:
      Wasm.decode.mem(ma => Sx.Wasm.Instr.vload{Sx.Wasm.Vload.zero{64n}, ma}, bs)
    case 94n:
      Wasm.decode.v(Sx.Wasm.Vecop.demote_zero{}, bs)
    case 95n:
      Wasm.decode.v(Sx.Wasm.Vecop.promote_low{}, bs)
    case 96n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i8x16(), Sx.Wasm.Unop.abs{}}, bs)
    case 97n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i8x16(), Sx.Wasm.Unop.neg{}}, bs)
    case 98n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i8x16(), Sx.Wasm.Unop.popcnt{}}, bs)
    case 99n:
      Wasm.decode.v(Sx.Wasm.Vecop.all_true{Wasm.i8x16()}, bs)
    case 100n:
      Wasm.decode.v(Sx.Wasm.Vecop.bitmask{Wasm.i8x16()}, bs)
    case 101n:
      Wasm.decode.v(Sx.Wasm.Vecop.narrow{Wasm.i16x8(), Wasm.i8x16(), True{}}, bs)
    case 102n:
      Wasm.decode.v(Sx.Wasm.Vecop.narrow{Wasm.i16x8(), Wasm.i8x16(), False{}}, bs)
    case 103n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f32x4(), Sx.Wasm.Unop.ceil{}}, bs)
    case 104n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f32x4(), Sx.Wasm.Unop.floor{}}, bs)
    case 105n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f32x4(), Sx.Wasm.Unop.trunc{}}, bs)
    case 106n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f32x4(), Sx.Wasm.Unop.nearest{}}, bs)
    case 107n:
      Wasm.decode.v(Sx.Wasm.Vecop.shl{Wasm.i8x16()}, bs)
    case 108n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i8x16(), True{}}, bs)
    case 109n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i8x16(), False{}}, bs)
    case 110n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i8x16(), Sx.Wasm.Binop.add{}}, bs)
    case 111n:
      Wasm.decode.v(Sx.Wasm.Vecop.add_sat{Wasm.i8x16(), True{}}, bs)
    case 112n:
      Wasm.decode.v(Sx.Wasm.Vecop.add_sat{Wasm.i8x16(), False{}}, bs)
    case 113n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i8x16(), Sx.Wasm.Binop.sub{}}, bs)
    case 114n:
      Wasm.decode.v(Sx.Wasm.Vecop.sub_sat{Wasm.i8x16(), True{}}, bs)
    case 115n:
      Wasm.decode.v(Sx.Wasm.Vecop.sub_sat{Wasm.i8x16(), False{}}, bs)
    case 116n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f64x2(), Sx.Wasm.Unop.ceil{}}, bs)
    case 117n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f64x2(), Sx.Wasm.Unop.floor{}}, bs)
    case 118n:
      Wasm.decode.v(Sx.Wasm.Vecop.imin{Wasm.i8x16(), True{}}, bs)
    case 119n:
      Wasm.decode.v(Sx.Wasm.Vecop.imin{Wasm.i8x16(), False{}}, bs)
    case 120n:
      Wasm.decode.v(Sx.Wasm.Vecop.imax{Wasm.i8x16(), True{}}, bs)
    case 121n:
      Wasm.decode.v(Sx.Wasm.Vecop.imax{Wasm.i8x16(), False{}}, bs)
    case 122n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f64x2(), Sx.Wasm.Unop.trunc{}}, bs)
    case 123n:
      Wasm.decode.v(Sx.Wasm.Vecop.avgr_u{Wasm.i8x16()}, bs)
    case 124n:
      Wasm.decode.v(Sx.Wasm.Vecop.extadd_pairwise{Wasm.i8x16(), Wasm.i16x8(), True{}}, bs)
    case 125n:
      Wasm.decode.v(Sx.Wasm.Vecop.extadd_pairwise{Wasm.i8x16(), Wasm.i16x8(), False{}}, bs)
    case 126n:
      Wasm.decode.v(Sx.Wasm.Vecop.extadd_pairwise{Wasm.i16x8(), Wasm.i32x4(), True{}}, bs)
    case 127n:
      Wasm.decode.v(Sx.Wasm.Vecop.extadd_pairwise{Wasm.i16x8(), Wasm.i32x4(), False{}}, bs)
    case 128n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i16x8(), Sx.Wasm.Unop.abs{}}, bs)
    case 129n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i16x8(), Sx.Wasm.Unop.neg{}}, bs)
    case 130n:
      Wasm.decode.v(Sx.Wasm.Vecop.q15mulr_sat_s{}, bs)
    case 131n:
      Wasm.decode.v(Sx.Wasm.Vecop.all_true{Wasm.i16x8()}, bs)
    case 132n:
      Wasm.decode.v(Sx.Wasm.Vecop.bitmask{Wasm.i16x8()}, bs)
    case 133n:
      Wasm.decode.v(Sx.Wasm.Vecop.narrow{Wasm.i32x4(), Wasm.i16x8(), True{}}, bs)
    case 134n:
      Wasm.decode.v(Sx.Wasm.Vecop.narrow{Wasm.i32x4(), Wasm.i16x8(), False{}}, bs)
    case 135n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i8x16(), Wasm.i16x8(), False{}, True{}}, bs)
    case 136n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i8x16(), Wasm.i16x8(), True{}, True{}}, bs)
    case 137n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i8x16(), Wasm.i16x8(), False{}, False{}}, bs)
    case 138n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i8x16(), Wasm.i16x8(), True{}, False{}}, bs)
    case 139n:
      Wasm.decode.v(Sx.Wasm.Vecop.shl{Wasm.i16x8()}, bs)
    case 140n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i16x8(), True{}}, bs)
    case 141n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i16x8(), False{}}, bs)
    case 142n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i16x8(), Sx.Wasm.Binop.add{}}, bs)
    case 143n:
      Wasm.decode.v(Sx.Wasm.Vecop.add_sat{Wasm.i16x8(), True{}}, bs)
    case 144n:
      Wasm.decode.v(Sx.Wasm.Vecop.add_sat{Wasm.i16x8(), False{}}, bs)
    case 145n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i16x8(), Sx.Wasm.Binop.sub{}}, bs)
    case 146n:
      Wasm.decode.v(Sx.Wasm.Vecop.sub_sat{Wasm.i16x8(), True{}}, bs)
    case 147n:
      Wasm.decode.v(Sx.Wasm.Vecop.sub_sat{Wasm.i16x8(), False{}}, bs)
    case 148n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f64x2(), Sx.Wasm.Unop.nearest{}}, bs)
    case 149n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i16x8(), Sx.Wasm.Binop.mul{}}, bs)
    case 150n:
      Wasm.decode.v(Sx.Wasm.Vecop.imin{Wasm.i16x8(), True{}}, bs)
    case 151n:
      Wasm.decode.v(Sx.Wasm.Vecop.imin{Wasm.i16x8(), False{}}, bs)
    case 152n:
      Wasm.decode.v(Sx.Wasm.Vecop.imax{Wasm.i16x8(), True{}}, bs)
    case 153n:
      Wasm.decode.v(Sx.Wasm.Vecop.imax{Wasm.i16x8(), False{}}, bs)
    case 155n:
      Wasm.decode.v(Sx.Wasm.Vecop.avgr_u{Wasm.i16x8()}, bs)
    case 156n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i8x16(), Wasm.i16x8(), False{}, True{}}, bs)
    case 157n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i8x16(), Wasm.i16x8(), True{}, True{}}, bs)
    case 158n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i8x16(), Wasm.i16x8(), False{}, False{}}, bs)
    case 159n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i8x16(), Wasm.i16x8(), True{}, False{}}, bs)
    case 160n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i32x4(), Sx.Wasm.Unop.abs{}}, bs)
    case 161n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i32x4(), Sx.Wasm.Unop.neg{}}, bs)
    case 163n:
      Wasm.decode.v(Sx.Wasm.Vecop.all_true{Wasm.i32x4()}, bs)
    case 164n:
      Wasm.decode.v(Sx.Wasm.Vecop.bitmask{Wasm.i32x4()}, bs)
    case 167n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i16x8(), Wasm.i32x4(), False{}, True{}}, bs)
    case 168n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i16x8(), Wasm.i32x4(), True{}, True{}}, bs)
    case 169n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i16x8(), Wasm.i32x4(), False{}, False{}}, bs)
    case 170n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i16x8(), Wasm.i32x4(), True{}, False{}}, bs)
    case 171n:
      Wasm.decode.v(Sx.Wasm.Vecop.shl{Wasm.i32x4()}, bs)
    case 172n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i32x4(), True{}}, bs)
    case 173n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i32x4(), False{}}, bs)
    case 174n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i32x4(), Sx.Wasm.Binop.add{}}, bs)
    case 177n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i32x4(), Sx.Wasm.Binop.sub{}}, bs)
    case 181n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i32x4(), Sx.Wasm.Binop.mul{}}, bs)
    case 182n:
      Wasm.decode.v(Sx.Wasm.Vecop.imin{Wasm.i32x4(), True{}}, bs)
    case 183n:
      Wasm.decode.v(Sx.Wasm.Vecop.imin{Wasm.i32x4(), False{}}, bs)
    case 184n:
      Wasm.decode.v(Sx.Wasm.Vecop.imax{Wasm.i32x4(), True{}}, bs)
    case 185n:
      Wasm.decode.v(Sx.Wasm.Vecop.imax{Wasm.i32x4(), False{}}, bs)
    case 186n:
      Wasm.decode.v(Sx.Wasm.Vecop.dot_s{}, bs)
    case 188n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i16x8(), Wasm.i32x4(), False{}, True{}}, bs)
    case 189n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i16x8(), Wasm.i32x4(), True{}, True{}}, bs)
    case 190n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i16x8(), Wasm.i32x4(), False{}, False{}}, bs)
    case 191n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i16x8(), Wasm.i32x4(), True{}, False{}}, bs)
    case 192n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i64x2(), Sx.Wasm.Unop.abs{}}, bs)
    case 193n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.i64x2(), Sx.Wasm.Unop.neg{}}, bs)
    case 195n:
      Wasm.decode.v(Sx.Wasm.Vecop.all_true{Wasm.i64x2()}, bs)
    case 196n:
      Wasm.decode.v(Sx.Wasm.Vecop.bitmask{Wasm.i64x2()}, bs)
    case 199n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i32x4(), Wasm.i64x2(), False{}, True{}}, bs)
    case 200n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i32x4(), Wasm.i64x2(), True{}, True{}}, bs)
    case 201n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i32x4(), Wasm.i64x2(), False{}, False{}}, bs)
    case 202n:
      Wasm.decode.v(Sx.Wasm.Vecop.extend{Wasm.i32x4(), Wasm.i64x2(), True{}, False{}}, bs)
    case 203n:
      Wasm.decode.v(Sx.Wasm.Vecop.shl{Wasm.i64x2()}, bs)
    case 204n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i64x2(), True{}}, bs)
    case 205n:
      Wasm.decode.v(Sx.Wasm.Vecop.shr{Wasm.i64x2(), False{}}, bs)
    case 206n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i64x2(), Sx.Wasm.Binop.add{}}, bs)
    case 209n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i64x2(), Sx.Wasm.Binop.sub{}}, bs)
    case 213n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.i64x2(), Sx.Wasm.Binop.mul{}}, bs)
    case 214n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i64x2(), Sx.Wasm.Relop.eq{}}, bs)
    case 215n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i64x2(), Sx.Wasm.Relop.ne{}}, bs)
    case 216n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i64x2(), Sx.Wasm.Relop.lt{True{}}}, bs)
    case 217n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i64x2(), Sx.Wasm.Relop.gt{True{}}}, bs)
    case 218n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i64x2(), Sx.Wasm.Relop.le{True{}}}, bs)
    case 219n:
      Wasm.decode.v(Sx.Wasm.Vecop.relop{Wasm.i64x2(), Sx.Wasm.Relop.ge{True{}}}, bs)
    case 220n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i32x4(), Wasm.i64x2(), False{}, True{}}, bs)
    case 221n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i32x4(), Wasm.i64x2(), True{}, True{}}, bs)
    case 222n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i32x4(), Wasm.i64x2(), False{}, False{}}, bs)
    case 223n:
      Wasm.decode.v(Sx.Wasm.Vecop.extmul{Wasm.i32x4(), Wasm.i64x2(), True{}, False{}}, bs)
    case 224n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f32x4(), Sx.Wasm.Unop.abs{}}, bs)
    case 225n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f32x4(), Sx.Wasm.Unop.neg{}}, bs)
    case 227n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f32x4(), Sx.Wasm.Unop.sqrt{}}, bs)
    case 228n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f32x4(), Sx.Wasm.Binop.add{}}, bs)
    case 229n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f32x4(), Sx.Wasm.Binop.sub{}}, bs)
    case 230n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f32x4(), Sx.Wasm.Binop.mul{}}, bs)
    case 231n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f32x4(), Sx.Wasm.Binop.fdiv{}}, bs)
    case 232n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f32x4(), Sx.Wasm.Binop.min{}}, bs)
    case 233n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f32x4(), Sx.Wasm.Binop.max{}}, bs)
    case 234n:
      Wasm.decode.v(Sx.Wasm.Vecop.pmin{Wasm.f32x4()}, bs)
    case 235n:
      Wasm.decode.v(Sx.Wasm.Vecop.pmax{Wasm.f32x4()}, bs)
    case 236n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f64x2(), Sx.Wasm.Unop.abs{}}, bs)
    case 237n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f64x2(), Sx.Wasm.Unop.neg{}}, bs)
    case 239n:
      Wasm.decode.v(Sx.Wasm.Vecop.unop{Wasm.f64x2(), Sx.Wasm.Unop.sqrt{}}, bs)
    case 240n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f64x2(), Sx.Wasm.Binop.add{}}, bs)
    case 241n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f64x2(), Sx.Wasm.Binop.sub{}}, bs)
    case 242n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f64x2(), Sx.Wasm.Binop.mul{}}, bs)
    case 243n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f64x2(), Sx.Wasm.Binop.fdiv{}}, bs)
    case 244n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f64x2(), Sx.Wasm.Binop.min{}}, bs)
    case 245n:
      Wasm.decode.v(Sx.Wasm.Vecop.binop{Wasm.f64x2(), Sx.Wasm.Binop.max{}}, bs)
    case 246n:
      Wasm.decode.v(Sx.Wasm.Vecop.pmin{Wasm.f64x2()}, bs)
    case 247n:
      Wasm.decode.v(Sx.Wasm.Vecop.pmax{Wasm.f64x2()}, bs)
    case 248n:
      Wasm.decode.v(Sx.Wasm.Vecop.trunc_sat{Wasm.f32x4(), Wasm.i32x4(), False{}, True{}}, bs)
    case 249n:
      Wasm.decode.v(Sx.Wasm.Vecop.trunc_sat{Wasm.f32x4(), Wasm.i32x4(), False{}, False{}}, bs)
    case 250n:
      Wasm.decode.v(Sx.Wasm.Vecop.convert{Wasm.i32x4(), Wasm.f32x4(), False{}, True{}}, bs)
    case 251n:
      Wasm.decode.v(Sx.Wasm.Vecop.convert{Wasm.i32x4(), Wasm.f32x4(), False{}, False{}}, bs)
    case 252n:
      Wasm.decode.v(Sx.Wasm.Vecop.trunc_sat{Wasm.f64x2(), Wasm.i32x4(), True{}, True{}}, bs)
    case 253n:
      Wasm.decode.v(Sx.Wasm.Vecop.trunc_sat{Wasm.f64x2(), Wasm.i32x4(), True{}, False{}}, bs)
    case 254n:
      Wasm.decode.v(Sx.Wasm.Vecop.convert{Wasm.i32x4(), Wasm.f64x2(), True{}, True{}}, bs)
    case 255n:
      Wasm.decode.v(Sx.Wasm.Vecop.convert{Wasm.i32x4(), Wasm.f64x2(), True{}, False{}}, bs)
    case 256n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_swizzle{}, bs)
    case 257n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_trunc{Wasm.f32x4(), Wasm.i32x4(), False{}, True{}}, bs)
    case 258n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_trunc{Wasm.f32x4(), Wasm.i32x4(), False{}, False{}}, bs)
    case 259n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_trunc{Wasm.f64x2(), Wasm.i32x4(), True{}, True{}}, bs)
    case 260n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_trunc{Wasm.f64x2(), Wasm.i32x4(), True{}, False{}}, bs)
    case 261n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_madd{Wasm.f32x4()}, bs)
    case 262n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_nmadd{Wasm.f32x4()}, bs)
    case 263n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_madd{Wasm.f64x2()}, bs)
    case 264n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_nmadd{Wasm.f64x2()}, bs)
    case 265n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_laneselect{Wasm.i8x16()}, bs)
    case 266n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_laneselect{Wasm.i16x8()}, bs)
    case 267n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_laneselect{Wasm.i32x4()}, bs)
    case 268n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_laneselect{Wasm.i64x2()}, bs)
    case 269n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_min{Wasm.f32x4()}, bs)
    case 270n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_max{Wasm.f32x4()}, bs)
    case 271n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_min{Wasm.f64x2()}, bs)
    case 272n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_max{Wasm.f64x2()}, bs)
    case 273n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_q15mulr_s{}, bs)
    case 274n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_dot_s{}, bs)
    case 275n:
      Wasm.decode.v(Sx.Wasm.Vecop.relaxed_dot_add_s{}, bs)
    case _:
      None{}

# a u32 below n, as a Nat: the opcode after a prefix, or the flags of a
# segment
def Wasm.decode.below.if(ok: Bool, n: U32, rest: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Nat>>:
  match ok:
    case True{}:
      Some{Wasm.Decoded{U32.to_nat(n), rest}}
    case False{}:
      None{}

def Wasm.decode.below(+n: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Nat>>:
  Wasm.decode.bind(U32, Nat, Wasm.decode.u32(bs), +k => r => Wasm.decode.below.if(U32.is_lt(k, n), k, r))

# the head of the instruction of opcode op (spec 5.4), with its immediates; the
# opcodes 0xD3 (ref.eq) and 0xFB are of garbage-collected data
def Wasm.decode.token(op: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Token>>:
  match op:
    case 0n:
      Wasm.decode.as(Sx.Wasm.Instr.unreachable{}, bs)
    case 1n:
      Wasm.decode.as(Sx.Wasm.Instr.nop{}, bs)
    case 2n:
      Wasm.decode.block(bt => Wasm.Head.block{bt}, bs)
    case 3n:
      Wasm.decode.block(bt => Wasm.Head.loop{bt}, bs)
    case 4n:
      Wasm.decode.block(bt => Wasm.Head.if{bt}, bs)
    case 5n:
      Some{Wasm.Decoded{Wasm.Token.else{}, bs}}
    case 8n:
      Wasm.decode.index(x => Sx.Wasm.Instr.throw{x}, bs)
    case 10n:
      Wasm.decode.as(Sx.Wasm.Instr.throw_ref{}, bs)
    case 11n:
      Some{Wasm.Decoded{Wasm.Token.end{}, bs}}
    case 12n:
      Wasm.decode.index(l => Sx.Wasm.Instr.br{l}, bs)
    case 13n:
      Wasm.decode.index(l => Sx.Wasm.Instr.br_if{l}, bs)
    case 14n:
      Wasm.decode.br_table(bs)
    case 15n:
      Wasm.decode.as(Sx.Wasm.Instr.return{}, bs)
    case 16n:
      Wasm.decode.index(x => Sx.Wasm.Instr.call{x}, bs)
    case 17n:
      Wasm.decode.index2(y => x => Sx.Wasm.Instr.call_indirect{x, y}, bs)
    case 18n:
      Wasm.decode.index(x => Sx.Wasm.Instr.return_call{x}, bs)
    case 19n:
      Wasm.decode.index2(y => x => Sx.Wasm.Instr.return_call_indirect{x, y}, bs)
    case 20n:
      Wasm.decode.index(x => Sx.Wasm.Instr.call_ref{x}, bs)
    case 21n:
      Wasm.decode.index(x => Sx.Wasm.Instr.return_call_ref{x}, bs)
    case 26n:
      Wasm.decode.as(Sx.Wasm.Instr.drop{}, bs)
    case 27n:
      Wasm.decode.as(Sx.Wasm.Instr.select{None{}}, bs)
    case 28n:
      Wasm.decode.select(bs)
    case 31n:
      Wasm.decode.try_table(bs)
    case 32n:
      Wasm.decode.index(x => Sx.Wasm.Instr.local_get{x}, bs)
    case 33n:
      Wasm.decode.index(x => Sx.Wasm.Instr.local_set{x}, bs)
    case 34n:
      Wasm.decode.index(x => Sx.Wasm.Instr.local_tee{x}, bs)
    case 35n:
      Wasm.decode.index(x => Sx.Wasm.Instr.global_get{x}, bs)
    case 36n:
      Wasm.decode.index(x => Sx.Wasm.Instr.global_set{x}, bs)
    case 37n:
      Wasm.decode.index(x => Sx.Wasm.Instr.table_get{x}, bs)
    case 38n:
      Wasm.decode.index(x => Sx.Wasm.Instr.table_set{x}, bs)
    case 40n:
      Wasm.decode.load(Sx.Wasm.Numtype.i32{}, None{}, bs)
    case 41n:
      Wasm.decode.load(Sx.Wasm.Numtype.i64{}, None{}, bs)
    case 42n:
      Wasm.decode.load(Sx.Wasm.Numtype.f32{}, None{}, bs)
    case 43n:
      Wasm.decode.load(Sx.Wasm.Numtype.f64{}, None{}, bs)
    case 44n:
      Wasm.decode.load(Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, True{}}}, bs)
    case 45n:
      Wasm.decode.load(Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, bs)
    case 46n:
      Wasm.decode.load(Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{16n, True{}}}, bs)
    case 47n:
      Wasm.decode.load(Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{16n, False{}}}, bs)
    case 48n:
      Wasm.decode.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, True{}}}, bs)
    case 49n:
      Wasm.decode.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, bs)
    case 50n:
      Wasm.decode.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{16n, True{}}}, bs)
    case 51n:
      Wasm.decode.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{16n, False{}}}, bs)
    case 52n:
      Wasm.decode.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, True{}}}, bs)
    case 53n:
      Wasm.decode.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, bs)
    case 54n:
      Wasm.decode.store(Sx.Wasm.Numtype.i32{}, None{}, bs)
    case 55n:
      Wasm.decode.store(Sx.Wasm.Numtype.i64{}, None{}, bs)
    case 56n:
      Wasm.decode.store(Sx.Wasm.Numtype.f32{}, None{}, bs)
    case 57n:
      Wasm.decode.store(Sx.Wasm.Numtype.f64{}, None{}, bs)
    case 58n:
      Wasm.decode.store(Sx.Wasm.Numtype.i32{}, Some{8n}, bs)
    case 59n:
      Wasm.decode.store(Sx.Wasm.Numtype.i32{}, Some{16n}, bs)
    case 60n:
      Wasm.decode.store(Sx.Wasm.Numtype.i64{}, Some{8n}, bs)
    case 61n:
      Wasm.decode.store(Sx.Wasm.Numtype.i64{}, Some{16n}, bs)
    case 62n:
      Wasm.decode.store(Sx.Wasm.Numtype.i64{}, Some{32n}, bs)
    case 63n:
      Wasm.decode.index(x => Sx.Wasm.Instr.memory_size{x}, bs)
    case 64n:
      Wasm.decode.index(x => Sx.Wasm.Instr.memory_grow{x}, bs)
    case 65n:
      Wasm.decode.i32(bs)
    case 66n:
      Wasm.decode.i64(bs)
    case 67n:
      Wasm.decode.f32(bs)
    case 68n:
      Wasm.decode.f64(bs)
    case 208n:
      Wasm.decode.ref_null(bs)
    case 209n:
      Wasm.decode.as(Sx.Wasm.Instr.ref_is_null{}, bs)
    case 210n:
      Wasm.decode.index(x => Sx.Wasm.Instr.ref_func{x}, bs)
    case 212n:
      Wasm.decode.as(Sx.Wasm.Instr.ref_as_non_null{}, bs)
    case 213n:
      Wasm.decode.index(l => Sx.Wasm.Instr.br_on_null{l}, bs)
    case 214n:
      Wasm.decode.index(l => Sx.Wasm.Instr.br_on_non_null{l}, bs)
    case 252n:
      Wasm.decode.bind(Nat, Wasm.Token, Wasm.decode.below(18, bs), k => r => Wasm.decode.fc(k, r))
    case 253n:
      Wasm.decode.bind(Nat, Wasm.Token, Wasm.decode.below(276, bs), k => r => Wasm.decode.fd(k, r))
    case _:
      Wasm.decode.numeric(op, bs)

# the instruction of a block that ends, of its start and its body
def Wasm.decode.closed(h: Wasm.Head, body: List<&2, Sx.Wasm.Instr>) -> Sx.Wasm.Instr:
  match h:
    case Wasm.Head.block{bt}:
      Sx.Wasm.Instr.block{bt, body}
    case Wasm.Head.loop{bt}:
      Sx.Wasm.Instr.loop{bt, body}
    case Wasm.Head.if{bt}:
      Sx.Wasm.Instr.if{bt, body, Nil{}}
    case Wasm.Head.else{bt, then}:
      Sx.Wasm.Instr.if{bt, then, body}
    case Wasm.Head.try_table{bt, cs}:
      Sx.Wasm.Instr.try_table{bt, cs, body}

# an end: of the outermost block, its instructions; of an open block, the
# block joins the instructions before it
def Wasm.decode.instrs.end(
  st: List<&2, Wasm.Open>,
  xs: List<&2, Sx.Wasm.Instr>,
  r: List<&2, Word(8n)>,
  more: List<&2, Word(8n)> -> List<&2, Sx.Wasm.Instr> -> List<&2, Wasm.Open> -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>
) -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>:
  match st:
    case Nil{}:
      Some{Wasm.Decoded{List.reverse(&2, Sx.Wasm.Instr, xs), r}}
    case Con{Wasm.Open{h, before}, outer}:
      more(r, Con{Wasm.decode.closed(h, List.reverse(&2, Sx.Wasm.Instr, xs)), before}, outer)

# an else (spec 5.4.2), only in an if before its else: the instructions so
# far are its then
def Wasm.decode.instrs.else(
  st: List<&2, Wasm.Open>,
  xs: List<&2, Sx.Wasm.Instr>,
  r: List<&2, Word(8n)>,
  more: List<&2, Word(8n)> -> List<&2, Sx.Wasm.Instr> -> List<&2, Wasm.Open> -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>
) -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>:
  match st:
    case Con{Wasm.Open{Wasm.Head.if{bt}, before}, outer}:
      more(r, Nil{}, Con{Wasm.Open{Wasm.Head.else{bt, List.reverse(&2, Sx.Wasm.Instr, xs)}, before}, outer})
    case _:
      None{}

# the next head, after the instructions xs (the last first) of the innermost
# open block, inside the open blocks st (the innermost first)
def Wasm.decode.instrs.then(
  t: Maybe<&2, Wasm.Decoded<Wasm.Token>>,
  xs: List<&2, Sx.Wasm.Instr>,
  st: List<&2, Wasm.Open>,
  more: List<&2, Word(8n)> -> List<&2, Sx.Wasm.Instr> -> List<&2, Wasm.Open> -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>
) -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>:
  match t:
    case None{}:
      None{}
    case Some{Wasm.Decoded{Wasm.Token.instr{x}, r}}:
      more(r, Con{x, xs}, st)
    case Some{Wasm.Decoded{Wasm.Token.start{h}, r}}:
      more(r, Nil{}, Con{Wasm.Open{h, xs}, st})
    case Some{Wasm.Decoded{Wasm.Token.else{}, r}}:
      Wasm.decode.instrs.else(st, xs, r, more)
    case Some{Wasm.Decoded{Wasm.Token.end{}, r}}:
      Wasm.decode.instrs.end(st, xs, r, more)

# the instructions up to the end (0x0B) of their block, and the bytes after
# it, one head at a time, as the reader of Book reads its tokens: xs and st
# hold the instructions and open blocks so far. Each head takes a byte or
# more, so fuel of the bytes' length always suffices.
def Wasm.decode.instrs.go(
  fuel: Nat, bs: List<&2, Word(8n)>, xs: List<&2, Sx.Wasm.Instr>, st: List<&2, Wasm.Open>
) -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>:
  match fuel bs:
    case 0n _:
      None{}
    case 1n+p Nil{}:
      None{}
    case 1n+p Con{op, rest}:
      Wasm.decode.instrs.then(Wasm.decode.token(Word.to_nat(8n, op), rest), xs, st,
        r => ys => st2 => Wasm.decode.instrs.go(p, r, ys, st2))

# an expression (spec 5.4.10): instructions, then 0x0B; fuel f of the length
# of the bytes that hold it suffices
def Wasm.decode.expr(f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>:
  Wasm.decode.instrs.go(f, bs, Nil{}, Nil{})

# Modules
# -------

# an import (spec 5.5.5): the host of README 3.1 gives none, so a module with
# one is not covered
def Wasm.decode.import(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Unit>>:
  None{}

# a table whose initializer is ref.null of its heap type
def Wasm.table.null(tt: Sx.Wasm.Tabletype) -> Sx.Wasm.Table:
  match tt:
    case Sx.Wasm.Tabletype{at, lim, null, +ht}:
      Sx.Wasm.Table{Sx.Wasm.Tabletype{at, lim, null, ht}, [Sx.Wasm.Instr.ref_null{ht}]}

# a table (spec 5.5.7): 0x40 0x00, a table type and its initializer; or a
# table type, whose initializer is ref.null
def Wasm.decode.table.of(b: Nat, f: Nat, rest: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Table>>:
  match b:
    case 64n:
      Wasm.decode.bind(Nat, Sx.Wasm.Table, Wasm.decode.exact(0n, rest), z => r =>
        Wasm.decode.bind(Sx.Wasm.Tabletype, Sx.Wasm.Table, Wasm.decode.tabletype(r), tt => r2 =>
          Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Table, e => Sx.Wasm.Table{tt, e}, Wasm.decode.expr(f, r2))))
    case _:
      Wasm.decode.map(Sx.Wasm.Tabletype, Sx.Wasm.Table, tt => Wasm.table.null(tt), Wasm.decode.tabletype(bs))

def Wasm.decode.table(f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Table>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Wasm.decode.table.of(Word.to_nat(8n, b), f, rest, Con{b, rest})

# a global (spec 5.5.9): its type, then its initializer
def Wasm.decode.global(f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Global>>:
  Wasm.decode.bind(Sx.Wasm.Globaltype, Sx.Wasm.Global, Wasm.decode.globaltype(bs), gt => r =>
    Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Global, e => Sx.Wasm.Global{gt, e}, Wasm.decode.expr(f, r)))

# what an export names (spec 5.5.1), by its byte
def Wasm.decode.externidx.of(b: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Externidx>>:
  match b:
    case 0n:
      Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.func{x}, Wasm.decode.u32(bs))
    case 1n:
      Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.table{x}, Wasm.decode.u32(bs))
    case 2n:
      Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.memory{x}, Wasm.decode.u32(bs))
    case 3n:
      Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.global{x}, Wasm.decode.u32(bs))
    case 4n:
      Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.tag{x}, Wasm.decode.u32(bs))
    case _:
      None{}

# an export (spec 5.5.10): a name, then what it names
def Wasm.decode.export(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Export>>:
  Wasm.decode.bind(List<&2, Word(8n)>, Sx.Wasm.Export, Wasm.decode.name(bs), n => r =>
    Wasm.decode.bind(Nat, Sx.Wasm.Export, Wasm.decode.byte(r), b => r2 =>
      Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{n, x}, Wasm.decode.externidx.of(b, r2))))

# the elements of function indices: ref.func of each
def Wasm.elem.funcs(ys: List<&2, U32>) -> List<&2, List<&2, Sx.Wasm.Instr>>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{y, rest}:
      Con{[Sx.Wasm.Instr.ref_func{y}], Wasm.elem.funcs(rest)}

# an element segment of function indices, of the element kind (spec 5.5.12)
# 0x00, references to functions that are not null
def Wasm.decode.elem.funcs(mode: Sx.Wasm.Mode, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>:
  Wasm.decode.map(List<&2, U32>, Sx.Wasm.Elem, ys => Sx.Wasm.Elem{False{}, Sx.Wasm.Heaptype.func{}, Wasm.elem.funcs(ys), mode},
    Wasm.decode.u32s(bs))

def Wasm.decode.elem.kind(mode: Sx.Wasm.Mode, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>:
  Wasm.decode.bind(Nat, Sx.Wasm.Elem, Wasm.decode.exact(0n, bs), z => r => Wasm.decode.elem.funcs(mode, r))

def Wasm.elem.of(rt: Wasm.Reftype, init: List<&2, List<&2, Sx.Wasm.Instr>>, mode: Sx.Wasm.Mode) -> Sx.Wasm.Elem:
  match rt:
    case Wasm.Reftype{null, ht}:
      Sx.Wasm.Elem{null, ht, init, mode}

# an element segment of expressions of the reference type rt
def Wasm.decode.elem.exprs(rt: Wasm.Reftype, mode: Sx.Wasm.Mode, +f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>:
  Wasm.decode.map(List<&2, List<&2, Sx.Wasm.Instr>>, Sx.Wasm.Elem, es => Wasm.elem.of(rt, es, mode),
    Wasm.decode.list(~List<&2, Sx.Wasm.Instr>, ~Wasm.decode.expr, f, bs))

def Wasm.decode.elem.typed(mode: Sx.Wasm.Mode, +f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>:
  Wasm.decode.bind(Wasm.Reftype, Sx.Wasm.Elem, Wasm.decode.reftype(bs), rt => r => Wasm.decode.elem.exprs(rt, mode, f, r))

# the table index and offset of an active segment, then the rest, which k
# decodes in its mode
def Wasm.decode.elem.active(
  x: U32, +f: Nat, k: Sx.Wasm.Mode -> List<&2, Word(8n)> -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>, bs: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>:
  Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Elem, Wasm.decode.expr(f, bs), e => r => k(Sx.Wasm.Mode.active{x, e}, r))

# an element segment (spec 5.5.12), by its u32 flags. With bit 0, it is
# passive, or declarative with bit 1; without, it is active, in table 0, or in
# the table index that follows with bit 1, then its offset. With bit 2, it
# holds expressions, else function indices; with flags 0 and 4, of (ref func)
# and (ref null func), else after the element kind 0x00, (ref func), or after
# a reference type
def Wasm.decode.elem.of(flags: Nat, +f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>:
  match flags:
    case 0n:
      Wasm.decode.elem.active(0, f, m => r => Wasm.decode.elem.funcs(m, r), bs)
    case 1n:
      Wasm.decode.elem.kind(Sx.Wasm.Mode.passive{}, bs)
    case 2n:
      Wasm.decode.bind(U32, Sx.Wasm.Elem, Wasm.decode.u32(bs), x => r =>
        Wasm.decode.elem.active(x, f, m => r2 => Wasm.decode.elem.kind(m, r2), r))
    case 3n:
      Wasm.decode.elem.kind(Sx.Wasm.Mode.declarative{}, bs)
    case 4n:
      Wasm.decode.elem.active(0, f, m => r => Wasm.decode.elem.exprs(Wasm.Reftype{True{}, Sx.Wasm.Heaptype.func{}}, m, f, r), bs)
    case 5n:
      Wasm.decode.elem.typed(Sx.Wasm.Mode.passive{}, f, bs)
    case 6n:
      Wasm.decode.bind(U32, Sx.Wasm.Elem, Wasm.decode.u32(bs), x => r =>
        Wasm.decode.elem.active(x, f, m => r2 => Wasm.decode.elem.typed(m, f, r2), r))
    case 7n:
      Wasm.decode.elem.typed(Sx.Wasm.Mode.declarative{}, f, bs)
    case _:
      None{}

def Wasm.decode.elem(f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Elem>>:
  Wasm.decode.bind(Nat, Sx.Wasm.Elem, Wasm.decode.below(8, bs), flags => r => Wasm.decode.elem.of(flags, f, r))

# locals (spec 5.5.13): their number, then their type
def Wasm.decode.local(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Locals>>:
  Wasm.decode.bind(U32, Wasm.Locals, Wasm.decode.u32(bs), n => r =>
    Wasm.decode.map(Sx.Wasm.Valtype, Wasm.Locals, t => Wasm.Locals{n, t}, Wasm.decode.valtype(r)))

# the locals of the groups gs, after acc of them, number fewer than 2^32
# (spec 5.5.13): each sum below 2^32 is at least the last
def Wasm.locals.fit(gs: List<&2, Wasm.Locals>, +acc: U32) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{Wasm.Locals{n, _}, rest}:
      +s = U32.add(acc, n)
      U32.is_ge(s, acc) && Wasm.locals.fit(rest, s)

# the locals of the groups gs, in their order
def Wasm.locals.of(gs: List<&2, Wasm.Locals>) -> List<&2, Sx.Wasm.Valtype>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Wasm.Locals{n, t}, rest}:
      List.append(&2, Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), t), Wasm.locals.of(rest))

def Wasm.decode.func.if(
  ok: Bool, gs: List<&2, Wasm.Locals>, f: Nat, bs: List<&2, Word(8n)>
) -> Maybe<&2, Wasm.Decoded<Wasm.Code>>:
  match ok:
    case True{}:
      Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Wasm.Code, b => Wasm.Code{Wasm.locals.of(gs), b}, Wasm.decode.expr(f, bs))
    case False{}:
      None{}

# a function's code (spec 5.5.13): a list of its groups of locals, then its
# body
def Wasm.decode.func(f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Code>>:
  Wasm.decode.bind(List<&2, Wasm.Locals>, Wasm.Code, Wasm.decode.list(~Wasm.Locals, ~(f => b => Wasm.decode.local(b)), 0n, bs), +gs => r =>
    Wasm.decode.func.if(Wasm.locals.fit(gs, 0), gs, f, r))

# an entry of the code section (spec 5.5.13): its size, then exactly that many
# bytes of code
def Wasm.decode.code(f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Code>>:
  Wasm.decode.bind(Nat, Wasm.Code, Wasm.decode.count(bs), n => r =>
    Wasm.decode.bind(List<&2, Word(8n)>, Wasm.Code, Wasm.decode.take(n, r), c => r2 =>
      Wasm.decode.whole(Wasm.Code, Wasm.decode.func(f, c), r2)))

# the offset of an active data segment of memory x, then its bytes
def Wasm.decode.data.active(x: U32, f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Data>>:
  Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Data, Wasm.decode.expr(f, bs), e => r =>
    Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, e}}, Wasm.decode.bytes(r)))

# a data segment (spec 5.5.14), by its u32 flags: 0, active in memory 0; 1,
# passive; 2, active in the memory index that follows
def Wasm.decode.data.of(flags: Nat, f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Data>>:
  match flags:
    case 0n:
      Wasm.decode.data.active(0, f, bs)
    case 1n:
      Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.passive{}}, Wasm.decode.bytes(bs))
    case 2n:
      Wasm.decode.bind(U32, Sx.Wasm.Data, Wasm.decode.u32(bs), x => r => Wasm.decode.data.active(x, f, r))
    case _:
      None{}

def Wasm.decode.data(f: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Sx.Wasm.Data>>:
  Wasm.decode.bind(Nat, Sx.Wasm.Data, Wasm.decode.below(3, bs), flags => r => Wasm.decode.data.of(flags, f, r))

# a section (spec 5.5.2): its id, a byte, then its u32 size, then exactly that
# many bytes
def Wasm.decode.section(bs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Decoded<Wasm.Section>>:
  match bs:
    case Nil{}:
      None{}
    case Con{id, rest}:
      Wasm.decode.bind(Nat, Wasm.Section, Wasm.decode.count(rest), n => r =>
        Wasm.decode.map(List<&2, Word(8n)>, Wasm.Section, c => Wasm.Section{Word.to_nat(8n, id), c}, Wasm.decode.take(n, r)))

def Wasm.decode.sections.cons(x: Wasm.Section, m: Maybe<&2, List<&2, Wasm.Section>>) -> Maybe<&2, List<&2, Wasm.Section>>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{Con{x, xs}}

def Wasm.decode.sections.got(
  m: Maybe<&2, Wasm.Decoded<Wasm.Section>>, more: List<&2, Word(8n)> -> Maybe<&2, List<&2, Wasm.Section>>
) -> Maybe<&2, List<&2, Wasm.Section>>:
  match m:
    case None{}:
      None{}
    case Some{Wasm.Decoded{x, rest}}:
      Wasm.decode.sections.cons(x, more(rest))

# the sections up to the end of the bytes; each takes 2 bytes or more, so
# fuel of the bytes' length always suffices
def Wasm.decode.sections(fuel: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Wasm.Section>>:
  match fuel bs:
    case _ Nil{}:
      Some{Nil{}}
    case 0n Con{_, _}:
      None{}
    case 1n+f Con{b, rest}:
      Wasm.decode.sections.got(Wasm.decode.section(Con{b, rest}), r => Wasm.decode.sections(f, r))

# the place of a section in a module (spec 5.5.17), by its id: type (1),
# import (2), function (3), table (4), memory (5), tag (13), global (6),
# export (7), start (8), element (9), data count (12), code (10) and data
# (11); 0 for an id of no section
def Wasm.section.rank(id: Nat) -> Nat:
  match id:
    case 1n:
      1n
    case 2n:
      2n
    case 3n:
      3n
    case 4n:
      4n
    case 5n:
      5n
    case 13n:
      6n
    case 6n:
      7n
    case 7n:
      8n
    case 8n:
      9n
    case 9n:
      10n
    case 12n:
      11n
    case 10n:
      12n
    case 11n:
      13n
    case _:
      0n

# a custom section (spec 5.5.3): the id 0, then a name, then bytes that mean
# nothing to the module
def Wasm.section.is_custom.if(zero: Bool, c: List<&2, Word(8n)>) -> Bool:
  match zero:
    case True{}:
      Maybe.is_some(&2, Wasm.Decoded<List<&2, Word(8n)>>, Wasm.decode.name(c))
    case False{}:
      False{}

def Wasm.section.is_custom(s: Wasm.Section) -> Bool:
  match s:
    case Wasm.Section{id, c}:
      Wasm.section.is_custom.if(Nat.is_eq(id, 0n), c)

def Wasm.sections.drop_custom.if(custom: Bool, s: Wasm.Section, rest: List<&2, Wasm.Section>) -> List<&2, Wasm.Section>:
  match custom:
    case True{}:
      rest
    case False{}:
      Con{s, rest}

# the sections without the custom ones, which may come anywhere, any number of
# times (spec 5.5.17)
def Wasm.sections.drop_custom(ss: List<&2, Wasm.Section>) -> List<&2, Wasm.Section>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, rest}:
      Wasm.sections.drop_custom.if(Wasm.section.is_custom(s), s, Wasm.sections.drop_custom(rest))

# the sections are of known ids, each at most once and in order (spec 5.5.17)
def Wasm.sections.is_ordered(ss: List<&2, Wasm.Section>, +last: Nat) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Wasm.Section{id, _}, rest}:
      +k = Wasm.section.rank(id)
      Nat.is_gt(k, last) && Wasm.sections.is_ordered(rest, k)

def Wasm.sections.find.if(
  hit: Bool, c: List<&2, Word(8n)>, more: Unit -> Maybe<&2, List<&2, Word(8n)>>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      Some{c}
    case False{}:
      more(Unit{})

# the content of the section of the id, if any
def Wasm.sections.find(ss: List<&2, Wasm.Section>, +id: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match ss:
    case Nil{}:
      None{}
    case Con{Wasm.Section{k, c}, rest}:
      Wasm.sections.find.if(Nat.is_eq(k, id), c, u => Wasm.sections.find(rest, id))

# the items of a section (spec 5.5.2), its whole content, a list; none without
# it. An expression in it is no longer than the content, which gives the fuel
def Wasm.decode.part(
  ~A: Data, ~d: Nat -> List<&2, Word(8n)> -> Maybe<&2, Wasm.Decoded<A>>, c: Maybe<&2, List<&2, Word(8n)>>
) -> Maybe<&2, List<&2, A>>:
  match c:
    case None{}:
      Some{Nil{}}
    case Some{+bs}:
      Wasm.decode.done(List<&2, A>, Wasm.decode.list(~A, ~d, 1n+List.length(&2, Word(8n), bs), bs))

# the u32 of a section that holds one (spec 5.5.11, 5.5.15); none without it
def Wasm.decode.single(c: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, Maybe<&2, U32>>:
  match c:
    case None{}:
      Some{None{}}
    case Some{bs}:
      Maybe.map(&2, U32, Maybe<&2, U32>, x => Some{x}, Wasm.decode.done(U32, Wasm.decode.u32(bs)))

def Wasm.funcs.cons(f: Sx.Wasm.Func, m: Maybe<&2, List<&2, Sx.Wasm.Func>>) -> Maybe<&2, List<&2, Sx.Wasm.Func>>:
  match m:
    case None{}:
      None{}
    case Some{fs}:
      Some{Con{f, fs}}

# the functions, of the function section's type indices and the code
# section's codes, one each (spec 5.5.17)
def Wasm.funcs.of(idx: List<&2, U32>, cs: List<&2, Wasm.Code>) -> Maybe<&2, List<&2, Sx.Wasm.Func>>:
  match idx cs:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{i, idx2} Con{Wasm.Code{ls, b}, cs2}:
      Wasm.funcs.cons(Sx.Wasm.Func{i, ls, b}, Wasm.funcs.of(idx2, cs2))
    case _ _:
      None{}

# the instructions use a data index (spec 5.5.17): memory.init or data.drop,
# also inside a block
def Wasm.instrs.has_data(xs: List<&2, Sx.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Sx.Wasm.Instr.memory_init{_, _}, _}:
      True{}
    case Con{Sx.Wasm.Instr.data_drop{_}, _}:
      True{}
    case Con{Sx.Wasm.Instr.block{_, body}, rest}:
      Wasm.instrs.has_data(body) || Wasm.instrs.has_data(rest)
    case Con{Sx.Wasm.Instr.loop{_, body}, rest}:
      Wasm.instrs.has_data(body) || Wasm.instrs.has_data(rest)
    case Con{Sx.Wasm.Instr.if{_, then, else}, rest}:
      Wasm.instrs.has_data(then) || Wasm.instrs.has_data(else) || Wasm.instrs.has_data(rest)
    case Con{Sx.Wasm.Instr.try_table{_, _, body}, rest}:
      Wasm.instrs.has_data(body) || Wasm.instrs.has_data(rest)
    case Con{_, rest}:
      Wasm.instrs.has_data(rest)

def Wasm.funcs.has_data(fs: List<&2, Sx.Wasm.Func>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Sx.Wasm.Func{_, _, body}, rest}:
      Wasm.instrs.has_data(body) || Wasm.funcs.has_data(rest)

# k counts the items of ds, without making k a Nat
def Wasm.datacount.counts(ds: List<&2, Sx.Wasm.Data>, +k: U32) -> Bool:
  match ds:
    case Nil{}:
      U32.is_zero(k)
    case Con{_, rest}:
      Bool.not(U32.is_zero(k)) && Wasm.datacount.counts(rest, U32.sub(k, 1))

# the data count (spec 5.5.17): if any, the number of data segments; if none,
# no function uses a data index
def Wasm.datacount.is_ok(n: Maybe<&2, U32>, ds: List<&2, Sx.Wasm.Data>, fs: List<&2, Sx.Wasm.Func>) -> Bool:
  match n:
    case Some{k}:
      Wasm.datacount.counts(ds, k)
    case None{}:
      Bool.not(Wasm.funcs.has_data(fs))

# the module of its parts, when the functions' types and codes agree, and so
# do the data count and the data segments (spec 5.5.17)
def Wasm.module.of(
  ts: List<&2, Sx.Wasm.Functype>,
  idx: List<&2, U32>,
  tabs: List<&2, Sx.Wasm.Table>,
  mems: List<&2, Sx.Wasm.Memtype>,
  tags: List<&2, U32>,
  gs: List<&2, Sx.Wasm.Global>,
  es: List<&2, Sx.Wasm.Export>,
  start: Maybe<&2, U32>,
  els: List<&2, Sx.Wasm.Elem>,
  n: Maybe<&2, U32>,
  cs: List<&2, Wasm.Code>,
  +ds: List<&2, Sx.Wasm.Data>
) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Func>, Sx.Wasm.Module, Wasm.funcs.of(idx, cs), +fs =>
    Wasm.keep(Sx.Wasm.Module, Wasm.datacount.is_ok(n, ds, fs), Sx.Wasm.Module{ts, fs, tabs, mems, gs, tags, els, ds, start, es}))

# the module of its sections without the custom ones, in order (spec 5.5.17)
def Wasm.decode.module.parts(+ss: List<&2, Wasm.Section>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Functype>, Sx.Wasm.Module,
    Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Wasm.decode.rectype(b)), Wasm.sections.find(ss, 1n)), ts =>
  Maybe.bind(&2, List<&2, Unit>, Sx.Wasm.Module,
    Wasm.decode.part(~Unit, ~(f => b => Wasm.decode.import(b)), Wasm.sections.find(ss, 2n)), ims =>
  Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module,
    Wasm.decode.part(~U32, ~(f => b => Wasm.decode.u32(b)), Wasm.sections.find(ss, 3n)), idx =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module,
    Wasm.decode.part(~Sx.Wasm.Table, ~Wasm.decode.table, Wasm.sections.find(ss, 4n)), tabs =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module,
    Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Wasm.decode.memtype(b)), Wasm.sections.find(ss, 5n)), mems =>
  Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module,
    Wasm.decode.part(~U32, ~(f => b => Wasm.decode.tagtype(b)), Wasm.sections.find(ss, 13n)), tags =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
    Wasm.decode.part(~Sx.Wasm.Global, ~Wasm.decode.global, Wasm.sections.find(ss, 6n)), gs =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
    Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Wasm.decode.export(b)), Wasm.sections.find(ss, 7n)), es =>
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module,
    Wasm.decode.single(Wasm.sections.find(ss, 8n)), start =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
    Wasm.decode.part(~Sx.Wasm.Elem, ~Wasm.decode.elem, Wasm.sections.find(ss, 9n)), els =>
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module,
    Wasm.decode.single(Wasm.sections.find(ss, 12n)), n =>
  Maybe.bind(&2, List<&2, Wasm.Code>, Sx.Wasm.Module,
    Wasm.decode.part(~Wasm.Code, ~Wasm.decode.code, Wasm.sections.find(ss, 10n)), cs =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Data>, Sx.Wasm.Module,
    Wasm.decode.part(~Sx.Wasm.Data, ~Wasm.decode.data, Wasm.sections.find(ss, 11n)), ds =>
  Wasm.module.of(ts, idx, tabs, mems, tags, gs, es, start, els, n, cs, ds))))))))))))))

def Wasm.decode.module.if(ok: Bool, +ss: List<&2, Wasm.Section>) -> Maybe<&2, Sx.Wasm.Module>:
  match ok:
    case True{}:
      Wasm.decode.module.parts(ss)
    case False{}:
      None{}

def Wasm.decode.module.sections(m: Maybe<&2, List<&2, Wasm.Section>>) -> Maybe<&2, Sx.Wasm.Module>:
  match m:
    case None{}:
      None{}
    case Some{ss}:
      +ks = Wasm.sections.drop_custom(ss)
      Wasm.decode.module.if(Wasm.sections.is_ordered(ks, 0n), ks)

# the sections after a right header
def Wasm.decode.sections.if(ok: Bool, +rest: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Wasm.Section>>:
  match ok:
    case True{}:
      Wasm.decode.sections(List.length(&2, Word(8n), rest), rest)
    case False{}:
      None{}

# the 8 bytes that begin a module (spec 5.5.17): the magic \0asm, then version 1
def Wasm.header() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(0), Sd.Byte.from_u32(97), Sd.Byte.from_u32(115), Sd.Byte.from_u32(109),
    Sd.Byte.from_u32(1), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)]

def Wasm.decode.module.header(m: Maybe<&2, Wasm.Decoded<List<&2, Word(8n)>>>) -> Maybe<&2, Sx.Wasm.Module>:
  match m:
    case None{}:
      None{}
    case Some{Wasm.Decoded{h, +rest}}:
      Wasm.decode.module.sections(
        Wasm.decode.sections.if(Sd.Name.is_eq(h, Wasm.header()), rest))

# a module (spec 5.5.17): the header, then its sections
def Wasm.decode.module(bs: List<&2, Word(8n)>) -> Maybe<&2, Sx.Wasm.Module>:
  Wasm.decode.module.header(Wasm.decode.take(8n, bs))

# Facts about Wasm: reading whole code
# ====================================
#
# What the decoder makes of the bytes of code (code.bend), whatever follows:
# reads, for code inside a block, and expr, for the body of a function.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ./leb.bend as L
import ./sleb.bend as S
import ./fixed.bend as Fx
import ../../../../Shared/f32.bend as F32
import ../flo.bend as Fo
import ./blind.bend as Bl
import ./code.bend as C
import ./read.bend as R
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By

# Numbers of one byte
# -------------------

# a number of 7 bits is one byte
def byte.u32(x: U32, +m: List<&2, Word(8n)>, +h: {U32.is_lt(x, 128) == True{} : Bool}) ->
  {Dc.Wasm.decode.u32(U321.Put(x, m)) == L.Got(U32, x, m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match x:
    case U32{+w}:
      %W.cat.eta(7n, 25n, w) : {Dc.Wasm.decode.u32(U321.Put(U32{_}, m)) == L.Got(U32, U32{_}, m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      %Equal.sym(Word(25n), Sd.Word.high(7n, 25n, w), Word.zero(25n), L.lt128(Sd.Word.low(7n, 25n, w), Sd.Word.high(7n, 25n, w), (%Equal.sym(Word(32n), W.cat(7n, 25n, Sd.Word.low(7n, 25n, w), Sd.Word.high(7n, 25n, w)), w, W.cat.eta(7n, 25n, w)) : {U32.is_lt(U32{_}, 128) == True{} : Bool}; h : {U32.is_lt(L.cut(Sd.Word.low(7n, 25n, w), Sd.Word.high(7n, 25n, w)), 128) == True{} : Bool}))) : {Dc.Wasm.decode.u32(U321.Put(L.cut(Sd.Word.low(7n, 25n, w), _), m)) == L.Got(U32, L.cut(Sd.Word.low(7n, 25n, w), _), m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      %Equal.sym(Word(8n), Sd.Byte.from_u32(L.cut(Sd.Word.low(7n, 25n, w), Word.zero(25n))), L.last(Sd.Word.low(7n, 25n, w)), L.byte.last(Sd.Word.low(7n, 25n, w))) : {Dc.Wasm.decode.u32(Con{_, m}) == L.Got(U32, L.cut(Sd.Word.low(7n, 25n, w), Word.zero(25n)), m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, Maybe<&2, Dc.Wasm.Decoded<U32>>, u => Dc.Wasm.decode.map(Word(32n), U32, v => U32{v}, u), Dc.Wasm.decode.uleb(32n, Con{L.last(Sd.Word.low(7n, 25n, w)), m}), L.Got(Word(32n), W.cat(7n, 25n, Sd.Word.low(7n, 25n, w), Word.zero(25n)), m), L.read.last(24n, Sd.Word.low(7n, 25n, w), m))

def byte.i32.cut(+a: Word(6n), +q: Bool, +b: Word(25n), +m: List<&2, Word(8n)>, +h: {U32.is_lt(L.cut(S.six(a, q), b), 64) == True{} : Bool}) ->
  {Dc.Wasm.decode.sleb(32n, U321.Put(L.cut(S.six(a, q), b), m)) == L.Got(Word(32n), W.cat(7n, 25n, S.six(a, q), b), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}:
  +e = S.lt64(a, q, b, h)
  %Equal.sym(Bool, q, False{}, Equal.cong(Word(26n), Bool, w => S.head(25n, w), WCon{q, b}, Word.zero(26n), e)) :
    {Dc.Wasm.decode.sleb(32n, U321.Put(L.cut(S.six(a, _), b), m)) == L.Got(Word(32n), W.cat(7n, 25n, S.six(a, _), b), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
  %Equal.sym(Word(25n), b, Word.zero(25n), Equal.cong(Word(26n), Word(25n), w => S.tail(25n, w), WCon{q, b}, Word.zero(26n), e)) :
    {Dc.Wasm.decode.sleb(32n, U321.Put(L.cut(S.six(a, False{}), _), m)) == L.Got(Word(32n), W.cat(7n, 25n, S.six(a, False{}), _), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
  (%Equal.sym(Word(8n), Sd.Byte.from_u32(L.cut(S.six(a, False{}), Word.zero(25n))), L.last(S.six(a, False{})), L.byte.last(S.six(a, False{}))) : {Dc.Wasm.decode.sleb(32n, Con{_, m}) == L.Got(Word(32n), W.cat(7n, 25n, S.six(a, False{}), Word.zero(25n)), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}; S.read.last(24n, a, m))

def byte.i32(x: U32, +m: List<&2, Word(8n)>, +h: {U32.is_lt(x, 64) == True{} : Bool}) ->
  {Dc.Wasm.decode.sleb(32n, U321.Put(x, m)) == L.Got(Word(32n), H.bits(x), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, +b}}}}}}}}:
      byte.i32.cut(WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}}, a6, b, m, h)

# Instructions with numbers
# -------------------------

def index(-k: U32 -> Sx.Wasm.Instr, -s: List<&2, Word(8n)>, -i: U32, -m: List<&2, Word(8n)>, h: {Dc.Wasm.decode.u32(s) == L.Got(U32, i, m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}) ->
  {Dc.Wasm.decode.index(k, s) == Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{k(i)}, m}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}:
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<U32>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>, u => Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, u, j => r => Dc.Wasm.decode.as(k(j), r)),
    Dc.Wasm.decode.u32(s), L.Got(U32, i, m), h)

def const64(-s: List<&2, Word(8n)>, -w: Word(64n), -m: List<&2, Word(8n)>, h: {Dc.Wasm.decode.sleb(64n, s) == L.Got(Word(64n), w, m) : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}) ->
  R.Tok(Sd.Byte.from_u32(66), s, Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w}}, m):
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>,
    u => Dc.Wasm.decode.bind(Word(64n), Dc.Wasm.Token, u, v => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{v}}, r)),
    Dc.Wasm.decode.sleb(64n, s), L.Got(Word(64n), w, m), h)

def const32(x: U32, +m: List<&2, Word(8n)>, +h: {U32.is_lt(x, 64) == True{} : Bool}) ->
  R.Tok(Sd.Byte.from_u32(65), U321.Put(x, m), Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, m):
  match x:
    case U32{+w}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>,
        u => Dc.Wasm.decode.bind(Word(32n), Dc.Wasm.Token, u, v => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{v}}}, r)),
        Dc.Wasm.decode.sleb(32n, U321.Put(x, m)), L.Got(Word(32n), w, m), byte.i32(x, m, h))

# the offset of an access of 8 bytes
def memarg(-k: Sx.Wasm.Memarg -> Sx.Wasm.Instr, +o: U32, +m: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.mem(k, U321.Put(3, L.Uleb(o, m))) == Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{k(C.arg8(o))}, m}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}:
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>,
    u => Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, v => Sx.Wasm.Memarg{0, 3, v}, u), a => r => Dc.Wasm.decode.as(k(a), r)),
    Dc.Wasm.decode.u64(L.Uleb(o, m)), L.Got(Word(64n), H.W64(0, o), m), L.u64(o, m))

def skip.trans(-s: List<&2, Word(8n)>, -m: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, p: R.Skips(s, m), q: R.Skips(m, r)) -> R.Skips(s, r):
  (+i, e) = p
  (+j, d) = q
  (Nat.add(j, i), Equal.trans(Nat, R.len(s), Nat.add(R.len(m), i), Nat.add(R.len(r), Nat.add(j, i)), e,
    (%Equal.sym(Nat, R.len(m), Nat.add(R.len(r), j), d) : {Nat.add(_, i) == Nat.add(R.len(r), Nat.add(j, i)) : Nat}; K.add.assoc(R.len(r), j, i) : {Nat.add(R.len(m), i) == Nat.add(R.len(r), Nat.add(j, i)) : Nat})))

# Blocks
# ------

def value() -> Sx.Wasm.Blocktype:
  Sx.Wasm.Blocktype.value{C.i64()}

def open.if(+f: Nat, +a: List<&2, Word(8n)>, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>) ->
  R.Rd(f, U321.Put(4, U321.Put(126, a)), ys, st, a, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}):
  (1n+f, Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, n => R.go(n, a, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}),
    1n+Nat.add(R.len(a), f), Nat.add(R.len(a), 1n+f), Equal.sym(Nat, Nat.add(R.len(a), 1n+f), 1n+Nat.add(R.len(a), f), K.add.succ(R.len(a), f))))

# the instructions xs, put in order again
def twice(+xs: List<&2, Sx.Wasm.Instr>) -> {List.reverse(&2, Sx.Wasm.Instr, K.rev(Sx.Wasm.Instr, xs, Nil{})) == xs : List<&2, Sx.Wasm.Instr>}:
  Equal.trans(List<&2, Sx.Wasm.Instr>, K.rev(Sx.Wasm.Instr, K.rev(Sx.Wasm.Instr, xs, Nil{}), Nil{}), K.app(Sx.Wasm.Instr, xs, Nil{}), xs,
    K.rev.rev(Sx.Wasm.Instr, xs, Nil{}, Nil{}), K.app.nil(Sx.Wasm.Instr, xs))

def end(f: Nat, -m: List<&2, Word(8n)>, +xs: List<&2, Sx.Wasm.Instr>, -h: Dc.Wasm.Head, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>) ->
  R.Rd(f, U321.Put(11, m), K.rev(Sx.Wasm.Instr, xs, Nil{}), Con{Dc.Wasm.Open{h, ys}, st}, m, Con{Dc.Wasm.decode.closed(h, xs), ys}, st):
  %twice(xs) : R.Rd(f, U321.Put(11, m), K.rev(Sx.Wasm.Instr, xs, Nil{}), Con{Dc.Wasm.Open{h, ys}, st}, m, Con{Dc.Wasm.decode.closed(h, _), ys}, st)
  (f, {==})

# the numbers of js are not negative
def Is.fits(js: List<&2, Fo.Is>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{Fo.Is.num{hi, _}, rest}:
      Bool.and(Bool.not(H.sign(hi)), Is.fits(rest))
    case Con{_, rest}:
      Is.fits(rest)

# the code js, then what comes at m
def flo(js: List<&2, Fo.Is>, +t: U32, +m: List<&2, Word(8n)>, +xs: List<&2, Sx.Wasm.Instr>, +r: List<&2, Word(8n)>, +f: Nat, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>, +h: {Is.fits(js) == True{} : Bool},
  q: @+g: Nat -> @+zs: List<&2, Sx.Wasm.Instr> -> R.Rd(g, m, zs, st, r, K.rev(Sx.Wasm.Instr, xs, zs), st)) -> R.Rd(f, C.Is.bytes(js, t, m), ys, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st):
  match js:
    case Nil{}:
      q(f, ys)
    case Con{Fo.Is.op{+o}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.op{o}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        {\{F32.Flo.add: (f, {==}); \{F32.Flo.sub: (f, {==}); \{F32.Flo.mul: (f, {==}); \{F32.Flo.div: (f, {==}); \{F32.Flo.sqrt: (f, {==}); \{F32.Flo.floor: (f, {==}); \{F32.Flo.ceil: (f, {==}); \{F32.Flo.trunc: (f, {==}); \{F32.Flo.convert: (f, {==}); \{}}}}}}}}}} : @o2: F32.Flo -> R.Rd(f, U321.Put(Fo.Flo.byte(o2), C.Is.bytes(js2, t, m)), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Flo.instr(o2), ys}, st)}(o),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.op{o}, t), ys}, st, h, q))
    case Con{Fo.Is.wrap{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.wrap{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.wrap{}, t), ys}, st, h, q))
    case Con{Fo.Is.from{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.from{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.from{}, t), ys}, st, h, q))
    case Con{Fo.Is.bits{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.bits{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.bits{}, t), ys}, st, h, q))
    case Con{Fo.Is.wide{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.wide{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.wide{}, t), ys}, st, h, q))
    case Con{Fo.Is.and{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.and{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.and{}, t), ys}, st, h, q))
    case Con{Fo.Is.less{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.less{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.less{}, t), ys}, st, h, q))
    case Con{Fo.Is.pick{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.pick{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.pick{}, t), ys}, st, h, q))
    case Con{Fo.Is.set{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.set{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(33), L.Uleb(t, C.Is.bytes(js2, t, m)), C.Is.bytes(js2, t, m), Sx.Wasm.Instr.local_set{t}, ys, st, f, R.skip.uleb(t, C.Is.bytes(js2, t, m)), index(j => Sx.Wasm.Instr.local_set{j}, L.Uleb(t, C.Is.bytes(js2, t, m)), t, C.Is.bytes(js2, t, m), L.u32(t, C.Is.bytes(js2, t, m)))),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.set{}, t), ys}, st, h, q))
    case Con{Fo.Is.tee{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.tee{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(34), L.Uleb(t, C.Is.bytes(js2, t, m)), C.Is.bytes(js2, t, m), Sx.Wasm.Instr.local_tee{t}, ys, st, f, R.skip.uleb(t, C.Is.bytes(js2, t, m)), index(j => Sx.Wasm.Instr.local_tee{j}, L.Uleb(t, C.Is.bytes(js2, t, m)), t, C.Is.bytes(js2, t, m), L.u32(t, C.Is.bytes(js2, t, m)))),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.tee{}, t), ys}, st, h, q))
    case Con{Fo.Is.get{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.get{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(32), L.Uleb(t, C.Is.bytes(js2, t, m)), C.Is.bytes(js2, t, m), Sx.Wasm.Instr.local_get{t}, ys, st, f, R.skip.uleb(t, C.Is.bytes(js2, t, m)), index(j => Sx.Wasm.Instr.local_get{j}, L.Uleb(t, C.Is.bytes(js2, t, m)), t, C.Is.bytes(js2, t, m), L.u32(t, C.Is.bytes(js2, t, m)))),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.get{}, t), ys}, st, h, q))
    case Con{Fo.Is.num{+hi, +lo}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.num{hi, lo}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(66), L.Sleb(hi, lo, C.Is.bytes(js2, t, m)), C.Is.bytes(js2, t, m), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys, st, f, R.skip.sleb(hi, lo, C.Is.bytes(js2, t, m)), const64(L.Sleb(hi, lo, C.Is.bytes(js2, t, m)), H.W64(hi, lo), C.Is.bytes(js2, t, m), S.sleb(hi, lo, C.Is.bytes(js2, t, m), K.not.t(H.sign(hi), K.and.l(Bool.not(H.sign(hi)), Is.fits(js2), h))))),
        +g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.num{hi, lo}, t), ys}, st, K.and.r(Bool.not(H.sign(hi)), Is.fits(js2), h), q))

# All code
# --------

# the bytes of the code xs, then r: the decoder goes on at r with xs
def reads(xs: List<&2, C.As>, +r: List<&2, Word(8n)>, +f: Nat, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>, +h: {C.As.ok(xs) == True{} : Bool}) ->
  R.Rd(f, C.As.bytes(xs, r), ys, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st):
  match xs:
    case Nil{}:
      (f, {==})
    case Con{C.As.flo{+o, +t}, +rest}:
      flo(Fo.Flo.code(o), t, C.As.bytes(rest, r), C.As.code(rest, Nil{}), r, f, ys, st, {\{F32.Flo.add: {==}; \{F32.Flo.sub: {==}; \{F32.Flo.mul: {==}; \{F32.Flo.div: {==}; \{F32.Flo.sqrt: {==}; \{F32.Flo.floor: {==}; \{F32.Flo.ceil: {==}; \{F32.Flo.trunc: {==}; \{F32.Flo.convert: {==}; \{}}}}}}}}}} : @o2: F32.Flo -> {Is.fits(Fo.Flo.code(o2)) == True{} : Bool}}(o), g => zs => reads(rest, r, g, zs, st, h))
    case Con{C.As.op{+o}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{C.Op.instr(o), ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.op(o, C.As.bytes(rest, r), ys, st, f, K.and.l(C.As.fits(C.As.op{o}), C.As.ok(rest), h)),
        +g => reads(rest, r, g, Con{C.Op.instr(o), ys}, st, K.and.r(C.As.fits(C.As.op{o}), C.As.ok(rest), h)))
    case Con{C.As.i32{+x}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(65), U321.Put(x, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, ys, st, f, R.skip.one(Sd.Byte.from_u32(x), C.As.bytes(rest, r)), const32(x, C.As.bytes(rest, r), K.and.l(C.As.fits(C.As.i32{x}), C.As.ok(rest), h))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, ys}, st, K.and.r(C.As.fits(C.As.i32{x}), C.As.ok(rest), h)))
    case Con{C.As.i64{+hi, +lo}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(66), L.Sleb(hi, lo, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys, st, f, R.skip.sleb(hi, lo, C.As.bytes(rest, r)), const64(L.Sleb(hi, lo, C.As.bytes(rest, r)), H.W64(hi, lo), C.As.bytes(rest, r), S.sleb(hi, lo, C.As.bytes(rest, r), K.not.t(H.sign(hi), K.and.l(C.As.fits(C.As.i64{hi, lo}), C.As.ok(rest), h))))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys}, st, K.and.r(C.As.fits(C.As.i64{hi, lo}), C.As.ok(rest), h)))
    case Con{C.As.ten{+hi, +lo}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(66), Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys, st, f, R.skip.ten(9n, hi, lo, U32.is_ge(hi, 2147483648), C.As.bytes(rest, r)), const64(Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), C.As.bytes(rest, r)), H.W64(hi, lo), C.As.bytes(rest, r), Fx.ten(hi, lo, U32.is_ge(hi, 2147483648), C.As.bytes(rest, r), U321.sign.ge(hi)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys}, st, h))
    case Con{C.As.low{+hi, +lo}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(66), Fx.Low(hi, lo, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys, st, f, R.skip.low(hi, lo, C.As.bytes(rest, r)), const64(Fx.Low(hi, lo, C.As.bytes(rest, r)), H.W64(hi, lo), C.As.bytes(rest, r), Fx.low(hi, lo, C.As.bytes(rest, r), K.and.l(Fx.High(hi), Fx.is_cut(lo), K.and.l(C.As.fits(C.As.low{hi, lo}), C.As.ok(rest), h)), K.and.r(Fx.High(hi), Fx.is_cut(lo), K.and.l(C.As.fits(C.As.low{hi, lo}), C.As.ok(rest), h))))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, ys}, st, K.and.r(C.As.fits(C.As.low{hi, lo}), C.As.ok(rest), h)))
    case Con{C.As.four{+x}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(66), Fx.Four(x, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}, ys, st, f, R.skip.four(x, C.As.bytes(rest, r)), const64(Fx.Four(x, C.As.bytes(rest, r)), H.W64(0, x), C.As.bytes(rest, r), Fx.i64(x, C.As.bytes(rest, r), K.and.l(C.As.fits(C.As.four{x}), C.As.ok(rest), h)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}, ys}, st, K.and.r(C.As.fits(C.As.four{x}), C.As.ok(rest), h)))
    case Con{C.As.mask{+m}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(m)}}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(66), C.Mask.bytes(m, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(m)}}, ys, st, f, R.skip.mask(m, C.As.bytes(rest, r)), {\{C.Mask.ones: {==}; \{C.Mask.aligned: {==}; \{C.Mask.high: {==}; \{C.Mask.no_data: {==}; \{C.Mask.no_u: {==}; \{}}}}}} : @k2: C.Mask -> R.Tok(Sd.Byte.from_u32(66), C.Mask.bytes(k2, C.As.bytes(rest, r)), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(k2)}}, C.As.bytes(rest, r))}(m)),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(m)}}, ys}, st, h))
    case Con{C.As.get{+i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.get{i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.local_get{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.get{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(32), L.Uleb(i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.local_get{i}, ys, st, f, R.skip.uleb(i, C.As.bytes(rest, r)), index(j => Sx.Wasm.Instr.local_get{j}, L.Uleb(i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), L.u32(i, C.As.bytes(rest, r)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.local_get{i}, ys}, st, h))
    case Con{C.As.set{+i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.set{i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.local_set{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.set{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(33), L.Uleb(i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.local_set{i}, ys, st, f, R.skip.uleb(i, C.As.bytes(rest, r)), index(j => Sx.Wasm.Instr.local_set{j}, L.Uleb(i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), L.u32(i, C.As.bytes(rest, r)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.local_set{i}, ys}, st, h))
    case Con{C.As.tee{+i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.tee{i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.local_tee{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.tee{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(34), L.Uleb(i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.local_tee{i}, ys, st, f, R.skip.uleb(i, C.As.bytes(rest, r)), index(j => Sx.Wasm.Instr.local_tee{j}, L.Uleb(i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), L.u32(i, C.As.bytes(rest, r)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.local_tee{i}, ys}, st, h))
    case Con{C.As.reg{+i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.reg{i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.global_get{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.reg{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(35), U321.Put(i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.global_get{i}, ys, st, f, R.skip.one(Sd.Byte.from_u32(i), C.As.bytes(rest, r)), index(j => Sx.Wasm.Instr.global_get{j}, U321.Put(i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), byte.u32(i, C.As.bytes(rest, r), K.and.l(C.As.fits(C.As.reg{i}), C.As.ok(rest), h)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.global_get{i}, ys}, st, K.and.r(C.As.fits(C.As.reg{i}), C.As.ok(rest), h)))
    case Con{C.As.reg_set{+i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.reg_set{i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.global_set{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.reg_set{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(36), U321.Put(i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.global_set{i}, ys, st, f, R.skip.one(Sd.Byte.from_u32(i), C.As.bytes(rest, r)), index(j => Sx.Wasm.Instr.global_set{j}, U321.Put(i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), byte.u32(i, C.As.bytes(rest, r), K.and.l(C.As.fits(C.As.reg_set{i}), C.As.ok(rest), h)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.global_set{i}, ys}, st, K.and.r(C.As.fits(C.As.reg_set{i}), C.As.ok(rest), h)))
    case Con{C.As.load{+o}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(41), U321.Put(3, L.Uleb(o, C.As.bytes(rest, r))), C.As.bytes(rest, r), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, ys, st, f, R.skip.put(Sd.Byte.from_u32(3), L.Uleb(o, C.As.bytes(rest, r)), C.As.bytes(rest, r), R.skip.uleb(o, C.As.bytes(rest, r))), memarg(a => Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, a}, o, C.As.bytes(rest, r))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, ys}, st, h))
    case Con{C.As.store{+o}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(55), U321.Put(3, L.Uleb(o, C.As.bytes(rest, r))), C.As.bytes(rest, r), Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, ys, st, f, R.skip.put(Sd.Byte.from_u32(3), L.Uleb(o, C.As.bytes(rest, r)), C.As.bytes(rest, r), R.skip.uleb(o, C.As.bytes(rest, r))), memarg(a => Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, a}, o, C.As.bytes(rest, r))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}, ys}, st, h))
    case Con{C.As.load8{}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(49), U321.Put(0, U321.Put(0, C.As.bytes(rest, r))), C.As.bytes(rest, r), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, ys, st, f, R.skip.put(Sd.Byte.from_u32(0), U321.Put(0, C.As.bytes(rest, r)), C.As.bytes(rest, r), R.skip.one(Sd.Byte.from_u32(0), C.As.bytes(rest, r))), {==}),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, ys}, st, h))
    case Con{C.As.store8{}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(60), U321.Put(0, U321.Put(0, C.As.bytes(rest, r))), C.As.bytes(rest, r), Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, ys, st, f, R.skip.put(Sd.Byte.from_u32(0), U321.Put(0, C.As.bytes(rest, r)), C.As.bytes(rest, r), R.skip.one(Sd.Byte.from_u32(0), C.As.bytes(rest, r))), {==}),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, ys}, st, h))
    case Con{C.As.grow{}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.memory_grow{0}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(64), U321.Put(0, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.memory_grow{0}, ys, st, f, R.skip.one(Sd.Byte.from_u32(0), C.As.bytes(rest, r)), {==}),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.memory_grow{0}, ys}, st, h))
    case Con{C.As.far_load{}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(41), U321.Put(67, U321.Put(1, U321.Put(0, C.As.bytes(rest, r)))), C.As.bytes(rest, r), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, ys, st, f, R.skip.put(Sd.Byte.from_u32(67), U321.Put(1, U321.Put(0, C.As.bytes(rest, r))), C.As.bytes(rest, r), R.skip.put(Sd.Byte.from_u32(1), U321.Put(0, C.As.bytes(rest, r)), C.As.bytes(rest, r), R.skip.one(Sd.Byte.from_u32(0), C.As.bytes(rest, r)))), {==}),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, ys}, st, h))
    case Con{C.As.far_store{}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(55), U321.Put(67, U321.Put(1, U321.Put(0, C.As.bytes(rest, r)))), C.As.bytes(rest, r), Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, ys, st, f, R.skip.put(Sd.Byte.from_u32(67), U321.Put(1, U321.Put(0, C.As.bytes(rest, r))), C.As.bytes(rest, r), R.skip.put(Sd.Byte.from_u32(1), U321.Put(0, C.As.bytes(rest, r)), C.As.bytes(rest, r), R.skip.one(Sd.Byte.from_u32(0), C.As.bytes(rest, r)))), {==}),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, ys}, st, h))
    case Con{C.As.far_grow{}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.memory_grow{1}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(64), U321.Put(1, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.memory_grow{1}, ys, st, f, R.skip.one(Sd.Byte.from_u32(1), C.As.bytes(rest, r)), {==}),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.memory_grow{1}, ys}, st, h))
    case Con{C.As.call{+i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.call{i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.call{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.call{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(16), L.Uleb(i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.call{i}, ys, st, f, R.skip.uleb(i, C.As.bytes(rest, r)), index(j => Sx.Wasm.Instr.call{j}, L.Uleb(i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), L.u32(i, C.As.bytes(rest, r)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.call{i}, ys}, st, h))
    case Con{C.As.tail{+y, +i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.tail{y, i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.return_call{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.tail{y, i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(18), C.Num.put(y, i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.return_call{i}, ys, st, f, By.bool(y, long2 => R.Skips(C.Num.put(long2, i, C.As.bytes(rest, r)), C.As.bytes(rest, r)), R.skip.four(i, C.As.bytes(rest, r)), R.skip.uleb(i, C.As.bytes(rest, r))), index(j => Sx.Wasm.Instr.return_call{j}, C.Num.put(y, i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), By.bool(y, long => @h2: {C.Num.fits(long, i) == True{} : Bool} -> {Dc.Wasm.decode.u32(C.Num.put(long, i, C.As.bytes(rest, r))) == L.Got(U32, i, C.As.bytes(rest, r)) : Maybe<&2, Dc.Wasm.Decoded<U32>>}, h2 => Fx.u32(i, C.As.bytes(rest, r), h2), h2 => L.u32(i, C.As.bytes(rest, r)))(K.and.l(C.As.fits(C.As.tail{y, i}), C.As.ok(rest), h)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.return_call{i}, ys}, st, K.and.r(C.As.fits(C.As.tail{y, i}), C.As.ok(rest), h)))
    case Con{C.As.goto{+t}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.return_call_indirect{0, t}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(19), L.Uleb(t, U321.Put(0, C.As.bytes(rest, r))), C.As.bytes(rest, r), Sx.Wasm.Instr.return_call_indirect{0, t}, ys, st, f, skip.trans(L.Uleb(t, U321.Put(0, C.As.bytes(rest, r))), U321.Put(0, C.As.bytes(rest, r)), C.As.bytes(rest, r), R.skip.uleb(t, U321.Put(0, C.As.bytes(rest, r))), R.skip.one(Sd.Byte.from_u32(0), C.As.bytes(rest, r))), Equal.cong(Maybe<&2, Dc.Wasm.Decoded<U32>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>, u => Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, u, i2 => r2 => Dc.Wasm.decode.index(j2 => Sx.Wasm.Instr.return_call_indirect{j2, i2}, r2)), Dc.Wasm.decode.u32(L.Uleb(t, U321.Put(0, C.As.bytes(rest, r)))), L.Got(U32, t, U321.Put(0, C.As.bytes(rest, r))), L.u32(t, U321.Put(0, C.As.bytes(rest, r))))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.return_call_indirect{0, t}, ys}, st, h))
    case Con{C.As.if{+a, +b}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.if{a, b}, rest}, r), ys, st, C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r))))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.if{a, b}, rest}, Nil{}), ys), st,
        open.if(f, C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r))))), ys, st),
        +g => R.then(g, C.As.bytes(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r))))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r)))), K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.if{a, b}, rest}, Nil{}), ys), st,
          reads(a, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r)))), g, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}, K.and.l(C.As.ok(a), C.As.ok(b), K.and.l(Bool.and(C.As.ok(a), C.As.ok(b)), C.As.ok(rest), h))),
          +i => R.then(i, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r)))), K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.else{value(), C.As.code(a, Nil{})}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.if{a, b}, rest}, Nil{}), ys), st,
            (%twice(C.As.code(a, Nil{})) : R.Rd(i, U321.Put(5, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r)))), K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.else{value(), _}, ys}, st}); (i, {==})),
            +j => R.then(j, C.As.bytes(b, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.else{value(), C.As.code(a, Nil{})}, ys}, st}, U321.Put(11, C.As.bytes(rest, r)), K.rev(Sx.Wasm.Instr, C.As.code(b, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.else{value(), C.As.code(a, Nil{})}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.if{a, b}, rest}, Nil{}), ys), st,
              reads(b, U321.Put(11, C.As.bytes(rest, r)), j, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.else{value(), C.As.code(a, Nil{})}, ys}, st}, K.and.r(C.As.ok(a), C.As.ok(b), K.and.l(Bool.and(C.As.ok(a), C.As.ok(b)), C.As.ok(rest), h))),
              +k => R.then(k, U321.Put(11, C.As.bytes(rest, r)), K.rev(Sx.Wasm.Instr, C.As.code(b, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.else{value(), C.As.code(a, Nil{})}, ys}, st}, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.if{value(), C.As.code(a, Nil{}), C.As.code(b, Nil{})}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.if{a, b}, rest}, Nil{}), ys), st,
                end(k, C.As.bytes(rest, r), C.As.code(b, Nil{}), Dc.Wasm.Head.else{value(), C.As.code(a, Nil{})}, ys, st),
                +l => reads(rest, r, l, Con{Sx.Wasm.Instr.if{value(), C.As.code(a, Nil{}), C.As.code(b, Nil{})}, ys}, st, K.and.r(Bool.and(C.As.ok(a), C.As.ok(b)), C.As.ok(rest), h)))))))
    case Con{C.As.when{+a}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.when{a}, rest}, r), ys, st, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.when{a}, rest}, Nil{}), ys), st,
        (1n+f, Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, n => R.go(n, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys}, st}), 1n+Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), f), Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), 1n+f), Equal.sym(Nat, Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), 1n+f), 1n+Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), f), K.add.succ(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), f)))),
        +g => R.then(g, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys}, st}, U321.Put(11, C.As.bytes(rest, r)), K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.when{a}, rest}, Nil{}), ys), st,
          reads(a, U321.Put(11, C.As.bytes(rest, r)), g, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys}, st}, K.and.l(C.As.ok(a), C.As.ok(rest), h)),
          +k => R.then(k, U321.Put(11, C.As.bytes(rest, r)), K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys}, st}, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(a, Nil{}), Nil{}}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.when{a}, rest}, Nil{}), ys), st,
            end(k, C.As.bytes(rest, r), C.As.code(a, Nil{}), Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys, st),
            +l => reads(rest, r, l, Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(a, Nil{}), Nil{}}, ys}, st, K.and.r(C.As.ok(a), C.As.ok(rest), h)))))
    case Con{C.As.loop{+a}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.loop{a}, rest}, r), ys, st, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{value()}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.loop{a}, rest}, Nil{}), ys), st,
        (1n+f, Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, n2 => R.go(n2, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{value()}, ys}, st}), 1n+Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), f), Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), 1n+f), Equal.sym(Nat, Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), 1n+f), 1n+Nat.add(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), f), K.add.succ(R.len(C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r)))), f)))),
        +g => R.then(g, C.As.bytes(a, U321.Put(11, C.As.bytes(rest, r))), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{value()}, ys}, st}, U321.Put(11, C.As.bytes(rest, r)), K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{value()}, ys}, st}, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.loop{a}, rest}, Nil{}), ys), st,
          reads(a, U321.Put(11, C.As.bytes(rest, r)), g, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{value()}, ys}, st}, K.and.l(C.As.ok(a), C.As.ok(rest), h)),
          +k => R.then(k, U321.Put(11, C.As.bytes(rest, r)), K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{}), Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{value()}, ys}, st}, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.loop{value(), C.As.code(a, Nil{})}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.loop{a}, rest}, Nil{}), ys), st,
            end(k, C.As.bytes(rest, r), C.As.code(a, Nil{}), Dc.Wasm.Head.loop{value()}, ys, st),
            +l => reads(rest, r, l, Con{Sx.Wasm.Instr.loop{value(), C.As.code(a, Nil{})}, ys}, st, K.and.r(C.As.ok(a), C.As.ok(rest), h)))))
    case Con{C.As.br{+i}, +rest}:
      R.then(f, C.As.bytes(Con{C.As.br{i}, rest}, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.br{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.br{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(12), L.Uleb(i, C.As.bytes(rest, r)), C.As.bytes(rest, r), Sx.Wasm.Instr.br{i}, ys, st, f, R.skip.uleb(i, C.As.bytes(rest, r)), index(j => Sx.Wasm.Instr.br{j}, L.Uleb(i, C.As.bytes(rest, r)), i, C.As.bytes(rest, r), L.u32(i, C.As.bytes(rest, r)))),
        +g => reads(rest, r, g, Con{Sx.Wasm.Instr.br{i}, ys}, st, h))

# the code xs, then the end of the function, then r. The fuel f is at least the
# number of bytes
def expr(+xs: List<&2, C.As>, +r: List<&2, Word(8n)>, +f: Nat, +h: {C.As.ok(xs) == True{} : Bool},
  +g: {Nat.is_le(R.len(C.As.bytes(xs, U321.Put(11, r))), f) == True{} : Bool}) ->
  {Dc.Wasm.decode.expr(f, C.As.bytes(xs, U321.Put(11, r))) == Some{Dc.Wasm.Decoded{C.As.code(xs, Nil{}), r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  +n = R.len(C.As.bytes(xs, U321.Put(11, r)))
  %K.le.sub(n, f, g) : {Dc.Wasm.decode.expr(_, C.As.bytes(xs, U321.Put(11, r))) == Some{Dc.Wasm.Decoded{C.As.code(xs, Nil{}), r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {\{Tuple: g2 => e => (%twice(C.As.code(xs, Nil{})) : {Dc.Wasm.decode.expr(Nat.add(R.len(C.As.bytes(xs, U321.Put(11, r))), Nat.sub(f, n)), C.As.bytes(xs, U321.Put(11, r))) == Some{Dc.Wasm.Decoded{_, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}; e); \{}} : @p2: R.Rd(Nat.sub(f, n), C.As.bytes(xs, U321.Put(11, r)), Nil{}, Nil{}, U321.Put(11, r), K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), Nil{}), Nil{}) -> {Dc.Wasm.decode.expr(Nat.add(R.len(C.As.bytes(xs, U321.Put(11, r))), Nat.sub(f, n)), C.As.bytes(xs, U321.Put(11, r))) == Some{Dc.Wasm.Decoded{C.As.code(xs, Nil{}), r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}}(reads(xs, U321.Put(11, r), Nat.sub(f, n), Nil{}, Nil{}, h))

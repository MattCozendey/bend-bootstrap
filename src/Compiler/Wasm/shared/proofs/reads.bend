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
import ../leb.bend as Leb
import ../bytes.bend as Byt

# Numbers of one byte
# -------------------

# a number of 7 bits is one byte
def rev.code2(a: List<&2, C.As>) -> List<&2, (Sx.Wasm.Instr)>:
  K.rev(Sx.Wasm.Instr, C.As.code(a, Nil{}), Nil{})

def rev.code(xs: List<&2, C.As>, ys: List<&2, (Sx.Wasm.Instr)>) -> List<&2, (Sx.Wasm.Instr)>:
  K.rev(Sx.Wasm.Instr, C.As.code(xs, Nil{}), ys)

def byte.u32(x: U32, +m: List<&2, Word(8n)>, +h: K.Yes(U32.is_lt(x, 128))) ->
  {Dc.Wasm.decode.u32(Sd.Byte.put(x, m)) == L.Got(U32, x, m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match x:
    case U32{+w}:
      +t2 = Sd.Word.high(7n, 25n, w)
      +t1 = Sd.Word.low(7n, 25n, w)
      %W.cat.eta(7n, 25n, w) : {Dc.Wasm.decode.u32(Sd.Byte.put(U32{_}, m)) == L.Got(U32, U32{_}, m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      %Equal.sym(Word(25n), t2, Word.zero(25n), L.lt128(t1, t2, (%Equal.sym(Word(32n), W.cat(7n, 25n, t1, t2), w, W.cat.eta(7n, 25n, w)) : K.Yes(U32.is_lt(U32{_}, 128)); h : K.Yes(U32.is_lt(L.cut(t1, t2), 128))))) : {Dc.Wasm.decode.u32(Sd.Byte.put(L.cut(t1, _), m)) == L.Got(U32, L.cut(t1, _), m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      %Equal.sym(Word(8n), Sd.Byte.from_u32(L.cut(t1, Word.zero(25n))), L.last(t1), L.byte.last(t1)) : {Dc.Wasm.decode.u32(Con{_, m}) == L.Got(U32, L.cut(t1, Word.zero(25n)), m) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      %L.read.last(24n, t1, m) : {Dc.Wasm.decode.map(Word(32n), U32, v => U32{v}, Dc.Wasm.decode.uleb(32n, Con{L.last(t1), m})) == Dc.Wasm.decode.map(Word(32n), U32, v => U32{v}, _) : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      {==}

def byte.i32(x: U32, +m: List<&2, Word(8n)>, +h: K.Yes(U32.is_lt(x, 64))) ->
  {Dc.Wasm.decode.sleb(32n, Sd.Byte.put(x, m)) == L.Got(Word(32n), H.bits(x), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, +b}}}}}}}}:
      +t1 = S.six(WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}}, False{})
      +e = S.lt64(WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}}, a6, b, h)
      %Equal.sym(Bool, a6, False{}, (%e : {S.head(25n, WCon{a6, b}) == S.head(25n, _) : Bool}; {==})) : {Dc.Wasm.decode.sleb(32n, Sd.Byte.put(L.cut(S.six(WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}}, _), b), m)) == L.Got(Word(32n), W.cat(7n, 25n, S.six(WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}}, _), b), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      %Equal.sym(Word(25n), b, Word.zero(25n), (%e : {S.tail(25n, WCon{a6, b}) == S.tail(25n, _) : Word(25n)}; {==})) : {Dc.Wasm.decode.sleb(32n, Sd.Byte.put(L.cut(t1, _), m)) == L.Got(Word(32n), W.cat(7n, 25n, t1, _), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}
      (%Equal.sym(Word(8n), Sd.Byte.from_u32(L.cut(t1, Word.zero(25n))), L.last(t1), L.byte.last(t1)) : {Dc.Wasm.decode.sleb(32n, Con{_, m}) == L.Got(Word(32n), W.cat(7n, 25n, t1, Word.zero(25n)), m) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}; S.read.last(24n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}}, m))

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

def const32(x: U32, +m: List<&2, Word(8n)>, +h: K.Yes(U32.is_lt(x, 64))) ->
  R.Tok(Sd.Byte.from_u32(65), Sd.Byte.put(x, m), Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, m):
  match x:
    case U32{+w}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>,
        u => Dc.Wasm.decode.bind(Word(32n), Dc.Wasm.Token, u, v => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{v}}}, r)),
        Dc.Wasm.decode.sleb(32n, Sd.Byte.put(x, m)), L.Got(Word(32n), w, m), byte.i32(x, m, h))

# the offset of an access of 8 bytes
def memarg(-k: Sx.Wasm.Memarg -> Sx.Wasm.Instr, +o: U32, +m: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.mem(k, Sd.Byte.put(3, L.Uleb(o, m))) == Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{k(C.arg8(o))}, m}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>}:
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>,
    u => Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, v => Sx.Wasm.Memarg{0, 3, v}, u), a => r => Dc.Wasm.decode.as(k(a), r)),
    Dc.Wasm.decode.u64(L.Uleb(o, m)), L.Got(Word(64n), H.W64(0, o), m), L.u64(o, m))

def skip.trans(-s: List<&2, Word(8n)>, -m: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, p: R.Skips(s, m), q: R.Skips(m, r)) -> R.Skips(s, r):
  (+i, e) = p
  (+j, d) = q
  -t1 = Nat.add(Sd.Name.len(r), Nat.add(j, i))
  (Nat.add(j, i), Equal.trans(Nat, Sd.Name.len(s), Nat.add(Sd.Name.len(m), i), t1, e,
    (%Equal.sym(Nat, Sd.Name.len(m), Nat.add(Sd.Name.len(r), j), d) : {Nat.add(_, i) == t1 : Nat}; K.add.assoc(Sd.Name.len(r), j, i) : {Nat.add(Sd.Name.len(m), i) == t1 : Nat})))

# Blocks
# ------

def value() -> Sx.Wasm.Blocktype:
  Sx.Wasm.Blocktype.value{C.i64()}

# the instructions xs, put in order again
def twice(+xs: List<&2, Sx.Wasm.Instr>) -> {List.reverse(&2, Sx.Wasm.Instr, K.rev(Sx.Wasm.Instr, xs, Nil{})) == xs : List<&2, Sx.Wasm.Instr>}:
  %K.app.nil(Sx.Wasm.Instr, xs) : {K.rev(Sx.Wasm.Instr, K.rev(Sx.Wasm.Instr, xs, Nil{}), Nil{}) == _ : List<&2, Sx.Wasm.Instr>}
  K.rev.rev(Sx.Wasm.Instr, xs, Nil{}, Nil{})

def end(f: Nat, -m: List<&2, Word(8n)>, +xs: List<&2, Sx.Wasm.Instr>, -h: Dc.Wasm.Head, -ys: List<&2, Sx.Wasm.Instr>, -st: List<&2, Dc.Wasm.Open>) ->
  R.Rd(f, Sd.Byte.put(11, m), K.rev(Sx.Wasm.Instr, xs, Nil{}), Con{Dc.Wasm.Open{h, ys}, st}, m, Con{Dc.Wasm.decode.closed(h, xs), ys}, st):
  %twice(xs) : R.Rd(f, Sd.Byte.put(11, m), K.rev(Sx.Wasm.Instr, xs, Nil{}), Con{Dc.Wasm.Open{h, ys}, st}, m, Con{Dc.Wasm.decode.closed(h, _), ys}, st)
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
def flo(js: List<&2, Fo.Is>, +t: U32, +m: List<&2, Word(8n)>, +xs: List<&2, Sx.Wasm.Instr>, +r: List<&2, Word(8n)>, +f: Nat, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>, +h: K.Yes(Is.fits(js)),
  q: @+g: Nat -> @+zs: List<&2, Sx.Wasm.Instr> -> R.Rd(g, m, zs, st, r, K.rev(Sx.Wasm.Instr, xs, zs), st)) -> R.Rd(f, C.Is.bytes(js, t, m), ys, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st):
  match js:
    case Nil{}:
      q(f, ys)
    case Con{Fo.Is.op{+o}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.op{o}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        {\{F32.Flo.add: (f, {==}); \{F32.Flo.sub: (f, {==}); \{F32.Flo.mul: (f, {==}); \{F32.Flo.div: (f, {==}); \{F32.Flo.sqrt: (f, {==}); \{F32.Flo.floor: (f, {==}); \{F32.Flo.ceil: (f, {==}); \{F32.Flo.trunc: (f, {==}); \{F32.Flo.convert: (f, {==}); \{}}}}}}}}}} : @o2: F32.Flo -> R.Rd(f, Sd.Byte.put(Fo.Flo.byte(o2), C.Is.bytes(js2, t, m)), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Flo.instr(o2), ys}, st)}(o),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.op{o}, t), ys}, st, h, q))
    case Con{Fo.Is.wrap{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.wrap{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.wrap{}, t), ys}, st, h, q))
    case Con{Fo.Is.from{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.from{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.from{}, t), ys}, st, h, q))
    case Con{Fo.Is.bits{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.bits{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.bits{}, t), ys}, st, h, q))
    case Con{Fo.Is.wide{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.wide{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.wide{}, t), ys}, st, h, q))
    case Con{Fo.Is.and{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.and{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.and{}, t), ys}, st, h, q))
    case Con{Fo.Is.less{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.less{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.less{}, t), ys}, st, h, q))
    case Con{Fo.Is.pick{}, +js2}:
      R.then(f, C.Is.bytes(js, t, m), ys, st, C.Is.bytes(js2, t, m), Con{Bl.Is.instr(Fo.Is.pick{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        (f, {==}),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.pick{}, t), ys}, st, h, q))
    case Con{Fo.Is.set{}, +js2}:
      +t1 = C.Is.bytes(js2, t, m)
      R.then(f, C.Is.bytes(js, t, m), ys, st, t1, Con{Bl.Is.instr(Fo.Is.set{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(33), L.Uleb(t, t1), t1, Sx.Wasm.Instr.local_set{t}, ys, st, f, R.skip.uleb(t, t1), index(j => Sx.Wasm.Instr.local_set{j}, L.Uleb(t, t1), t, t1, L.u32(t, t1))),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.set{}, t), ys}, st, h, q))
    case Con{Fo.Is.tee{}, +js2}:
      +t2 = C.Is.bytes(js2, t, m)
      R.then(f, C.Is.bytes(js, t, m), ys, st, t2, Con{Bl.Is.instr(Fo.Is.tee{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(34), L.Uleb(t, t2), t2, Sx.Wasm.Instr.local_tee{t}, ys, st, f, R.skip.uleb(t, t2), index(j => Sx.Wasm.Instr.local_tee{j}, L.Uleb(t, t2), t, t2, L.u32(t, t2))),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.tee{}, t), ys}, st, h, q))
    case Con{Fo.Is.get{}, +js2}:
      +t3 = C.Is.bytes(js2, t, m)
      R.then(f, C.Is.bytes(js, t, m), ys, st, t3, Con{Bl.Is.instr(Fo.Is.get{}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(32), L.Uleb(t, t3), t3, Sx.Wasm.Instr.local_get{t}, ys, st, f, R.skip.uleb(t, t3), index(j => Sx.Wasm.Instr.local_get{j}, L.Uleb(t, t3), t, t3, L.u32(t, t3))),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.get{}, t), ys}, st, h, q))
    case Con{Fo.Is.num{+hi, +lo}, +js2}:
      +t4 = C.Is.bytes(js2, t, m)
      R.then(f, C.Is.bytes(js, t, m), ys, st, t4, Con{Bl.Is.instr(Fo.Is.num{hi, lo}, t), ys}, st, r, K.rev(Sx.Wasm.Instr, Bl.Is.code(js, t, xs), ys), st,
        R.tok(Sd.Byte.from_u32(66), L.Sleb(hi, lo, t4), t4, H.const.i64(hi, lo), ys, st, f, R.skip.sleb(hi, lo, t4), const64(L.Sleb(hi, lo, t4), H.W64(hi, lo), t4, S.sleb(hi, lo, t4, K.not.t(H.sign(hi), K.and.l(Bool.not(H.sign(hi)), Is.fits(js2), h))))),
        g => flo(js2, t, m, xs, r, g, Con{Bl.Is.instr(Fo.Is.num{hi, lo}, t), ys}, st, K.and.r(Bool.not(H.sign(hi)), Is.fits(js2), h), q))

# All code
# --------

# the bytes of the code xs, then r: the decoder goes on at r with xs
def reads(xs: List<&2, C.As>, +r: List<&2, Word(8n)>, +f: Nat, +ys: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>, +h: K.Yes(C.As.ok(xs))) ->
  R.Rd(f, C.As.bytes(xs, r), ys, st, r, rev.code(xs, ys), st):
  match xs:
    case Nil{}:
      (f, {==})
    case Con{C.As.flo{+o, +t}, +rest}:
      flo(Fo.Flo.code(o), t, C.As.bytes(rest, r), C.As.code(rest, Nil{}), r, f, ys, st, {\{F32.Flo.add: {==}; \{F32.Flo.sub: {==}; \{F32.Flo.mul: {==}; \{F32.Flo.div: {==}; \{F32.Flo.sqrt: {==}; \{F32.Flo.floor: {==}; \{F32.Flo.ceil: {==}; \{F32.Flo.trunc: {==}; \{F32.Flo.convert: {==}; \{}}}}}}}}}} : @o2: F32.Flo -> K.Yes(Is.fits(Fo.Flo.code(o2)))}(o), g => zs => reads(rest, r, g, zs, st, h))
    case Con{C.As.op{+o}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{C.Op.instr(o), ys}, st, r, rev.code(xs, ys), st,
        R.op(o, C.As.bytes(rest, r), ys, st, f, K.and.l(C.As.fits(C.As.op{o}), C.As.ok(rest), h)),
        g => reads(rest, r, g, Con{C.Op.instr(o), ys}, st, K.and.r(C.As.fits(C.As.op{o}), C.As.ok(rest), h)))
    case Con{C.As.i32{+x}, +rest}:
      +t2: Sx.Wasm.Instr = Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}
      +t1 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t1, Con{t2, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(65), Sd.Byte.put(x, t1), t1, t2, ys, st, f, R.skip.one(Sd.Byte.from_u32(x), t1), const32(x, t1, K.and.l(C.As.fits(C.As.i32{x}), C.As.ok(rest), h))),
        g => reads(rest, r, g, Con{t2, ys}, st, K.and.r(C.As.fits(C.As.i32{x}), C.As.ok(rest), h)))
    case Con{C.As.i64{+hi, +lo}, +rest}:
      +t3 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t3, Con{H.const.i64(hi, lo), ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(66), L.Sleb(hi, lo, t3), t3, H.const.i64(hi, lo), ys, st, f, R.skip.sleb(hi, lo, t3), const64(L.Sleb(hi, lo, t3), H.W64(hi, lo), t3, S.sleb(hi, lo, t3, K.not.t(H.sign(hi), K.and.l(C.As.fits(C.As.i64{hi, lo}), C.As.ok(rest), h))))),
        g => reads(rest, r, g, Con{H.const.i64(hi, lo), ys}, st, K.and.r(C.As.fits(C.As.i64{hi, lo}), C.As.ok(rest), h)))
    case Con{C.As.ten{+hi, +lo}, +rest}:
      +t4 = C.As.bytes(rest, r)
      -t5 = Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), t4)
      R.then(f, C.As.bytes(xs, r), ys, st, t4, Con{H.const.i64(hi, lo), ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(66), t5, t4, H.const.i64(hi, lo), ys, st, f, R.skip.ten(9n, hi, lo, U32.is_ge(hi, 2147483648), t4), const64(t5, H.W64(hi, lo), t4, Fx.ten(hi, lo, U32.is_ge(hi, 2147483648), t4, U321.sign.ge(hi)))),
        g => reads(rest, r, g, Con{H.const.i64(hi, lo), ys}, st, h))
    case Con{C.As.low{+hi, +lo}, +rest}:
      +t8 = K.and.l(C.As.fits(C.As.low{hi, lo}), C.As.ok(rest), h)
      +t6 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t6, Con{H.const.i64(hi, lo), ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(66), Fx.Low(hi, lo, t6), t6, H.const.i64(hi, lo), ys, st, f, (-t2 = Leb.Leb.more(U32.shrn(lo, 14n)); +t = Leb.Leb.signed.go(~Word(8n), ~Byt.Put, 5n, 0, U32.shrn(hi, 3n), t6); -t1 = Sd.Byte.put(Leb.Leb.more(U32.shrn(lo, 21n)), Sd.Byte.put(128, t)); R.skip.put(Sd.Byte.from_u32(Leb.Leb.more(lo)), Sd.Byte.put(Leb.Leb.more(U32.shrn(lo, 7n)), Sd.Byte.put(t2, t1)), t6, R.skip.put(Sd.Byte.from_u32(Leb.Leb.more(U32.shrn(lo, 7n))), Sd.Byte.put(t2, t1), t6, R.skip.put(Sd.Byte.from_u32(t2), t1, t6, R.skip.put(Sd.Byte.from_u32(Leb.Leb.more(U32.shrn(lo, 21n))), Sd.Byte.put(128, t), t6, R.skip.put(Sd.Byte.from_u32(128), t, t6, R.skip.sleb.go(5n, 0, U32.shrn(hi, 3n), t6))))))), const64(Fx.Low(hi, lo, t6), H.W64(hi, lo), t6, (%{\{U32: +w => h2 => (+l = Sd.Word.low(28n, 4n, w); -t7 = W.cat(28n, 4n, l, Word.zero(4n)); %Equal.sym(Word(32n), Sd.Word.pad(28n, 4n, l), t7, W.pad.cat(28n, 4n, l)) : {U32{_} == U32{w} : U32}; (%W.cat.eta(28n, 4n, w) : {U32{t7} == U32{_} : U32}; %Equal.sym(Word(4n), Sd.Word.high(28n, 4n, w), Word.zero(4n), W.zero.eq(4n, Sd.Word.high(28n, 4n, w), h2)) : {U32{t7} == U32{W.cat(28n, 4n, l, _)} : U32}; {==})); \{}} : @x2: U32 -> @h2: K.Yes(Fx.is_cut(x2)) -> {Fx.Cut(x2) == x2 : U32}}(lo, K.and.r(Fx.High(hi), Fx.is_cut(lo), t8)) : {Dc.Wasm.decode.sleb(64n, Fx.Low(hi, _, t6)) == L.Got(Word(64n), H.W64(hi, _), t6) : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}; {\{U32: w2 => Fx.low.of(hi, Sd.Word.low(28n, 4n, w2), t6, K.and.l(Fx.High(hi), Fx.is_cut(lo), t8)); \{}} : @x3: U32 -> {Dc.Wasm.decode.sleb(64n, Fx.Low(hi, Fx.Cut(x3), t6)) == L.Got(Word(64n), H.W64(hi, Fx.Cut(x3)), t6) : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}}(lo)))),
        g => reads(rest, r, g, Con{H.const.i64(hi, lo), ys}, st, K.and.r(C.As.fits(C.As.low{hi, lo}), C.As.ok(rest), h)))
    case Con{C.As.four{+x}, +rest}:
      +t10: Sx.Wasm.Instr = Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}
      +t9 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t9, Con{t10, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(66), Fx.Four(x, t9), t9, t10, ys, st, f, R.skip.four(x, t9), const64(Fx.Four(x, t9), H.W64(0, x), t9, (%Fx.small.eq(x, K.and.l(C.As.fits(C.As.four{x}), C.As.ok(rest), h)) : {Dc.Wasm.decode.sleb(64n, Fx.Four(_, t9)) == L.Got(Word(64n), H.W64(0, _), t9) : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}; %Equal.sym(List<&2, Word(8n)>, Fx.Four(U32{Sd.Word.pad(27n, 5n, H.low.bits(x))}, t9), Con{L.more(Sd.Word.low(7n, 20n, H.low.bits(x))), Con{L.more(Sd.Word.low(7n, 13n, Sd.Word.high(7n, 20n, H.low.bits(x)))), Con{L.more(Sd.Word.low(7n, 6n, Sd.Word.high(14n, 13n, H.low.bits(x)))), Con{L.last(S.six(Sd.Word.high(21n, 6n, H.low.bits(x)), False{})), t9}}}}, Fx.four.bytes(H.low.bits(x), t9)) : {Dc.Wasm.decode.sleb(64n, _) == L.Got(Word(64n), H.W64(0, U32{Sd.Word.pad(27n, 5n, H.low.bits(x))}), t9) : Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>}; Fx.i64.read(H.low.bits(x), t9)))),
        g => reads(rest, r, g, Con{t10, ys}, st, K.and.r(C.As.fits(C.As.four{x}), C.As.ok(rest), h)))
    case Con{C.As.mask{+m}, +rest}:
      +t12 = C.As.bytes(rest, r)
      +t11: Sx.Wasm.Instr = Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(m)}}
      R.then(f, C.As.bytes(xs, r), ys, st, t12, Con{t11, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(66), C.Mask.bytes(m, t12), t12, t11, ys, st, f, R.skip.mask(m, t12), {\{C.Mask.ones: {==}; \{C.Mask.aligned: {==}; \{C.Mask.high: {==}; \{C.Mask.no_data: {==}; \{C.Mask.no_u: {==}; \{}}}}}} : @k2: C.Mask -> R.Tok(Sd.Byte.from_u32(66), C.Mask.bytes(k2, t12), Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(k2)}}, t12)}(m)),
        g => reads(rest, r, g, Con{t11, ys}, st, h))
    case Con{C.As.get{+i}, +rest}:
      +t13 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.get{i}, rest}, r), ys, st, t13, Con{Sx.Wasm.Instr.local_get{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.get{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(32), L.Uleb(i, t13), t13, Sx.Wasm.Instr.local_get{i}, ys, st, f, R.skip.uleb(i, t13), index(j => Sx.Wasm.Instr.local_get{j}, L.Uleb(i, t13), i, t13, L.u32(i, t13))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.local_get{i}, ys}, st, h))
    case Con{C.As.set{+i}, +rest}:
      +t14 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.set{i}, rest}, r), ys, st, t14, Con{Sx.Wasm.Instr.local_set{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.set{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(33), L.Uleb(i, t14), t14, Sx.Wasm.Instr.local_set{i}, ys, st, f, R.skip.uleb(i, t14), index(j => Sx.Wasm.Instr.local_set{j}, L.Uleb(i, t14), i, t14, L.u32(i, t14))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.local_set{i}, ys}, st, h))
    case Con{C.As.tee{+i}, +rest}:
      +t15 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.tee{i}, rest}, r), ys, st, t15, Con{Sx.Wasm.Instr.local_tee{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.tee{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(34), L.Uleb(i, t15), t15, Sx.Wasm.Instr.local_tee{i}, ys, st, f, R.skip.uleb(i, t15), index(j => Sx.Wasm.Instr.local_tee{j}, L.Uleb(i, t15), i, t15, L.u32(i, t15))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.local_tee{i}, ys}, st, h))
    case Con{C.As.reg{+i}, +rest}:
      +t16 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.reg{i}, rest}, r), ys, st, t16, Con{Sx.Wasm.Instr.global_get{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.reg{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(35), Sd.Byte.put(i, t16), t16, Sx.Wasm.Instr.global_get{i}, ys, st, f, R.skip.one(Sd.Byte.from_u32(i), t16), index(j => Sx.Wasm.Instr.global_get{j}, Sd.Byte.put(i, t16), i, t16, byte.u32(i, t16, K.and.l(C.As.fits(C.As.reg{i}), C.As.ok(rest), h)))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.global_get{i}, ys}, st, K.and.r(C.As.fits(C.As.reg{i}), C.As.ok(rest), h)))
    case Con{C.As.reg_set{+i}, +rest}:
      +t17 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.reg_set{i}, rest}, r), ys, st, t17, Con{Sx.Wasm.Instr.global_set{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.reg_set{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(36), Sd.Byte.put(i, t17), t17, Sx.Wasm.Instr.global_set{i}, ys, st, f, R.skip.one(Sd.Byte.from_u32(i), t17), index(j => Sx.Wasm.Instr.global_set{j}, Sd.Byte.put(i, t17), i, t17, byte.u32(i, t17, K.and.l(C.As.fits(C.As.reg_set{i}), C.As.ok(rest), h)))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.global_set{i}, ys}, st, K.and.r(C.As.fits(C.As.reg_set{i}), C.As.ok(rest), h)))
    case Con{C.As.load{+o}, +rest}:
      +t19: Sx.Wasm.Instr = Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}
      +t18 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t18, Con{t19, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(41), Sd.Byte.put(3, L.Uleb(o, t18)), t18, t19, ys, st, f, R.skip.put(Sd.Byte.from_u32(3), L.Uleb(o, t18), t18, R.skip.uleb(o, t18)), memarg(a => Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, a}, o, t18)),
        g => reads(rest, r, g, Con{t19, ys}, st, h))
    case Con{C.As.store{+o}, +rest}:
      +t21: Sx.Wasm.Instr = Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(o)}
      +t20 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t20, Con{t21, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(55), Sd.Byte.put(3, L.Uleb(o, t20)), t20, t21, ys, st, f, R.skip.put(Sd.Byte.from_u32(3), L.Uleb(o, t20), t20, R.skip.uleb(o, t20)), memarg(a => Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, a}, o, t20)),
        g => reads(rest, r, g, Con{t21, ys}, st, h))
    case Con{C.As.load8{}, +rest}:
      +t22 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t22, Con{C.load.i64(), ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(49), Sd.Byte.put(0, C.put.bytes(rest, r)), t22, C.load.i64(), ys, st, f, R.skip.put(Sd.Byte.from_u32(0), C.put.bytes(rest, r), t22, R.skip.one(Sd.Byte.from_u32(0), t22)), {==}),
        g => reads(rest, r, g, Con{C.load.i64(), ys}, st, h))
    case Con{C.As.store8{}, +rest}:
      +t23 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t23, Con{C.store.i64(), ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(60), Sd.Byte.put(0, C.put.bytes(rest, r)), t23, C.store.i64(), ys, st, f, R.skip.put(Sd.Byte.from_u32(0), C.put.bytes(rest, r), t23, R.skip.one(Sd.Byte.from_u32(0), t23)), {==}),
        g => reads(rest, r, g, Con{C.store.i64(), ys}, st, h))
    case Con{C.As.grow{}, +rest}:
      R.then(f, C.As.bytes(xs, r), ys, st, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.memory_grow{0}, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(64), C.put.bytes(rest, r), C.As.bytes(rest, r), Sx.Wasm.Instr.memory_grow{0}, ys, st, f, R.skip.one(Sd.Byte.from_u32(0), C.As.bytes(rest, r)), {==}),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.memory_grow{0}, ys}, st, h))
    case Con{C.As.far_load{}, +rest}:
      +t24 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t24, Con{C.load.far(), ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(41), Sd.Byte.put(67, Sd.Byte.put(1, C.put.bytes(rest, r))), t24, C.load.far(), ys, st, f, R.skip.put(Sd.Byte.from_u32(67), Sd.Byte.put(1, C.put.bytes(rest, r)), t24, R.skip.put(Sd.Byte.from_u32(1), C.put.bytes(rest, r), t24, R.skip.one(Sd.Byte.from_u32(0), t24))), {==}),
        g => reads(rest, r, g, Con{C.load.far(), ys}, st, h))
    case Con{C.As.far_store{}, +rest}:
      +t25 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t25, Con{C.store.far(), ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(55), Sd.Byte.put(67, Sd.Byte.put(1, C.put.bytes(rest, r))), t25, C.store.far(), ys, st, f, R.skip.put(Sd.Byte.from_u32(67), Sd.Byte.put(1, C.put.bytes(rest, r)), t25, R.skip.put(Sd.Byte.from_u32(1), C.put.bytes(rest, r), t25, R.skip.one(Sd.Byte.from_u32(0), t25))), {==}),
        g => reads(rest, r, g, Con{C.store.far(), ys}, st, h))
    case Con{C.As.far_grow{}, +rest}:
      +t26 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t26, Con{Sx.Wasm.Instr.memory_grow{1}, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(64), Sd.Byte.put(1, t26), t26, Sx.Wasm.Instr.memory_grow{1}, ys, st, f, R.skip.one(Sd.Byte.from_u32(1), t26), {==}),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.memory_grow{1}, ys}, st, h))
    case Con{C.As.call{+i}, +rest}:
      +t27 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.call{i}, rest}, r), ys, st, t27, Con{Sx.Wasm.Instr.call{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.call{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(16), L.Uleb(i, t27), t27, Sx.Wasm.Instr.call{i}, ys, st, f, R.skip.uleb(i, t27), index(j => Sx.Wasm.Instr.call{j}, L.Uleb(i, t27), i, t27, L.u32(i, t27))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.call{i}, ys}, st, h))
    case Con{C.As.tail{+y, +i}, +rest}:
      +t28 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.tail{y, i}, rest}, r), ys, st, t28, Con{Sx.Wasm.Instr.return_call{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.tail{y, i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(18), C.Num.put(y, i, t28), t28, Sx.Wasm.Instr.return_call{i}, ys, st, f, By.bool(y, long2 => R.Skips(C.Num.put(long2, i, t28), t28), R.skip.four(i, t28), R.skip.uleb(i, t28)), index(j => Sx.Wasm.Instr.return_call{j}, C.Num.put(y, i, t28), i, t28, By.bool(y, long => @h2: K.Yes(C.Num.fits(long, i)) -> {Dc.Wasm.decode.u32(C.Num.put(long, i, t28)) == L.Got(U32, i, t28) : Maybe<&2, Dc.Wasm.Decoded<U32>>}, h2 => (-t1 = Sd.Word.pad(27n, 5n, H.low.bits(i)); %Fx.small.eq(i, h2) : {Dc.Wasm.decode.u32(Fx.Four(_, t28)) == L.Got(U32, _, t28) : Maybe<&2, Dc.Wasm.Decoded<U32>>}; Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, Maybe<&2, Dc.Wasm.Decoded<U32>>, m => Dc.Wasm.decode.map(Word(32n), U32, v => U32{v}, m), Dc.Wasm.decode.uleb(32n, Fx.Four(U32{t1}, t28)), L.Got(Word(32n), t1, t28), (%Equal.sym(List<&2, Word(8n)>, Fx.Four(U32{t1}, t28), Con{L.more(Sd.Word.low(7n, 20n, H.low.bits(i))), Con{L.more(Sd.Word.low(7n, 13n, Sd.Word.high(7n, 20n, H.low.bits(i)))), Con{L.more(Sd.Word.low(7n, 6n, Sd.Word.high(14n, 13n, H.low.bits(i)))), Con{L.last(S.six(Sd.Word.high(21n, 6n, H.low.bits(i)), False{})), t28}}}}, Fx.four.bytes(H.low.bits(i), t28)) : {Dc.Wasm.decode.uleb(32n, _) == L.Got(Word(32n), t1, t28) : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>}; Fx.u32.read(H.low.bits(i), t28)))), h2 => L.u32(i, t28))(K.and.l(C.As.fits(C.As.tail{y, i}), C.As.ok(rest), h)))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.return_call{i}, ys}, st, K.and.r(C.As.fits(C.As.tail{y, i}), C.As.ok(rest), h)))
    case Con{C.As.goto{+t}, +rest}:
      +t31 = C.As.bytes(rest, r)
      +t30: Sx.Wasm.Instr = Sx.Wasm.Instr.return_call_indirect{0, t}
      +t29 = C.put.bytes(rest, r)
      R.then(f, C.As.bytes(xs, r), ys, st, t31, Con{t30, ys}, st, r, rev.code(xs, ys), st,
        R.tok(Sd.Byte.from_u32(19), L.Uleb(t, t29), t31, t30, ys, st, f, skip.trans(L.Uleb(t, t29), t29, t31, R.skip.uleb(t, t29), R.skip.one(Sd.Byte.from_u32(0), t31)), Equal.cong(Maybe<&2, Dc.Wasm.Decoded<U32>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>, u => Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, u, i2 => r2 => Dc.Wasm.decode.index(j2 => Sx.Wasm.Instr.return_call_indirect{j2, i2}, r2)), Dc.Wasm.decode.u32(L.Uleb(t, t29)), L.Got(U32, t, t29), L.u32(t, t29))),
        g => reads(rest, r, g, Con{t30, ys}, st, h))
    case Con{C.As.if{+a, +b}, +rest}:
      +t39 = K.and.l(Bool.and(C.As.ok(a), C.As.ok(b)), C.As.ok(rest), h)
      +t38 = C.bytes.put(b, rest, r)
      +t37 = Sd.Byte.put(11, C.As.bytes(rest, r))
      +t36 = C.As.code(a, Nil{})
      +t35: Dc.Wasm.Open = Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}
      +t34 = Sd.Byte.put(5, t38)
      +t33: Dc.Wasm.Open = Dc.Wasm.Open{Dc.Wasm.Head.else{value(), t36}, ys}
      -t32 = K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.if{a, b}, rest}, Nil{}), ys)
      R.then(f, C.As.bytes(Con{C.As.if{a, b}, rest}, r), ys, st, C.As.bytes(a, t34), Nil{}, Con{t35, st}, r, t32, st,
        (1n+f, Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, n => R.go(n, C.As.bytes(a, t34), Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.if{value()}, ys}, st}), 1n+Nat.add(Sd.Name.len(C.As.bytes(a, t34)), f), Nat.add(Sd.Name.len(C.As.bytes(a, t34)), 1n+f), Equal.sym(Nat, Nat.add(Sd.Name.len(C.As.bytes(a, t34)), 1n+f), 1n+Nat.add(Sd.Name.len(C.As.bytes(a, t34)), f), K.add.succ(Sd.Name.len(C.As.bytes(a, t34)), f)))),
        +g => R.then(g, C.As.bytes(a, t34), Nil{}, Con{t35, st}, t34, rev.code2(a), Con{t35, st}, r, t32, st,
          reads(a, t34, g, Nil{}, Con{t35, st}, K.and.l(C.As.ok(a), C.As.ok(b), t39)),
          +i => R.then(i, t34, rev.code2(a), Con{t35, st}, t38, Nil{}, Con{t33, st}, r, t32, st,
            (%twice(t36) : R.Rd(i, t34, rev.code2(a), Con{t35, st}, t38, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.else{value(), _}, ys}, st}); (i, {==})),
            +j => R.then(j, t38, Nil{}, Con{t33, st}, t37, rev.code2(b), Con{t33, st}, r, t32, st,
              reads(b, t37, j, Nil{}, Con{t33, st}, K.and.r(C.As.ok(a), C.As.ok(b), t39)),
              +k => R.then(k, t37, rev.code2(b), Con{t33, st}, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.if{value(), t36, C.As.code(b, Nil{})}, ys}, st, r, t32, st,
                end(k, C.As.bytes(rest, r), C.As.code(b, Nil{}), Dc.Wasm.Head.else{value(), t36}, ys, st),
                l => reads(rest, r, l, Con{Sx.Wasm.Instr.if{value(), t36, C.As.code(b, Nil{})}, ys}, st, K.and.r(Bool.and(C.As.ok(a), C.As.ok(b)), C.As.ok(rest), h)))))))
    case Con{C.As.when{+a}, +rest}:
      +t44: Sx.Wasm.Instr = Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(a, Nil{}), Nil{}}
      +t43 = Sd.Byte.put(11, C.As.bytes(rest, r))
      -t42 = K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.when{a}, rest}, Nil{}), ys)
      +t41 = C.bytes.put(a, rest, r)
      +t40: Dc.Wasm.Open = Dc.Wasm.Open{Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys}
      R.then(f, C.As.bytes(Con{C.As.when{a}, rest}, r), ys, st, t41, Nil{}, Con{t40, st}, r, t42, st,
        (1n+f, Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, n => R.go(n, t41, Nil{}, Con{t40, st}), 1n+Nat.add(Sd.Name.len(t41), f), Nat.add(Sd.Name.len(t41), 1n+f), Equal.sym(Nat, Nat.add(Sd.Name.len(t41), 1n+f), 1n+Nat.add(Sd.Name.len(t41), f), K.add.succ(Sd.Name.len(t41), f)))),
        +g => R.then(g, t41, Nil{}, Con{t40, st}, t43, rev.code2(a), Con{t40, st}, r, t42, st,
          reads(a, t43, g, Nil{}, Con{t40, st}, K.and.l(C.As.ok(a), C.As.ok(rest), h)),
          +k => R.then(k, t43, rev.code2(a), Con{t40, st}, C.As.bytes(rest, r), Con{t44, ys}, st, r, t42, st,
            end(k, C.As.bytes(rest, r), C.As.code(a, Nil{}), Dc.Wasm.Head.if{Sx.Wasm.Blocktype.empty{}}, ys, st),
            l => reads(rest, r, l, Con{t44, ys}, st, K.and.r(C.As.ok(a), C.As.ok(rest), h)))))
    case Con{C.As.loop{+a}, +rest}:
      +t48 = Sd.Byte.put(11, C.As.bytes(rest, r))
      -t47 = K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.loop{a}, rest}, Nil{}), ys)
      +t46 = C.bytes.put(a, rest, r)
      +t45: Dc.Wasm.Open = Dc.Wasm.Open{Dc.Wasm.Head.loop{value()}, ys}
      R.then(f, C.As.bytes(Con{C.As.loop{a}, rest}, r), ys, st, t46, Nil{}, Con{t45, st}, r, t47, st,
        (1n+f, Equal.cong(Nat, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, n2 => R.go(n2, t46, Nil{}, Con{t45, st}), 1n+Nat.add(Sd.Name.len(t46), f), Nat.add(Sd.Name.len(t46), 1n+f), Equal.sym(Nat, Nat.add(Sd.Name.len(t46), 1n+f), 1n+Nat.add(Sd.Name.len(t46), f), K.add.succ(Sd.Name.len(t46), f)))),
        +g => R.then(g, t46, Nil{}, Con{t45, st}, t48, rev.code2(a), Con{t45, st}, r, t47, st,
          reads(a, t48, g, Nil{}, Con{t45, st}, K.and.l(C.As.ok(a), C.As.ok(rest), h)),
          +k => R.then(k, t48, rev.code2(a), Con{t45, st}, C.As.bytes(rest, r), Con{Sx.Wasm.Instr.loop{value(), C.As.code(a, Nil{})}, ys}, st, r, t47, st,
            end(k, C.As.bytes(rest, r), C.As.code(a, Nil{}), Dc.Wasm.Head.loop{value()}, ys, st),
            l => reads(rest, r, l, Con{Sx.Wasm.Instr.loop{value(), C.As.code(a, Nil{})}, ys}, st, K.and.r(C.As.ok(a), C.As.ok(rest), h)))))
    case Con{C.As.br{+i}, +rest}:
      +t49 = C.As.bytes(rest, r)
      R.then(f, C.As.bytes(Con{C.As.br{i}, rest}, r), ys, st, t49, Con{Sx.Wasm.Instr.br{i}, ys}, st, r, K.rev(Sx.Wasm.Instr, C.As.code(Con{C.As.br{i}, rest}, Nil{}), ys), st,
        R.tok(Sd.Byte.from_u32(12), L.Uleb(i, t49), t49, Sx.Wasm.Instr.br{i}, ys, st, f, R.skip.uleb(i, t49), index(j => Sx.Wasm.Instr.br{j}, L.Uleb(i, t49), i, t49, L.u32(i, t49))),
        g => reads(rest, r, g, Con{Sx.Wasm.Instr.br{i}, ys}, st, h))

# the code xs, then the end of the function, then r. The fuel f is at least the
# number of bytes
def expr(+xs: List<&2, C.As>, +r: List<&2, Word(8n)>, +f: Nat, +h: K.Yes(C.As.ok(xs)),
  +g: K.Yes(Nat.is_le(Sd.Name.len(C.As.bytes(xs, Sd.Byte.put(11, r))), f))) ->
  {Dc.Wasm.decode.expr(f, C.As.bytes(xs, Sd.Byte.put(11, r))) == Some{Dc.Wasm.Decoded{C.As.code(xs, Nil{}), r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  +t1 = C.As.bytes(xs, Sd.Byte.put(11, r))
  +n = Sd.Name.len(t1)
  -t2 = Dc.Wasm.decode.expr(Nat.add(Sd.Name.len(t1), Nat.sub(f, n)), t1)
  %K.le.sub(n, f, g) : {Dc.Wasm.decode.expr(_, t1) == Some{Dc.Wasm.Decoded{C.As.code(xs, Nil{}), r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {\{Tuple: g2 => e => (%twice(C.As.code(xs, Nil{})) : {t2 == Some{Dc.Wasm.Decoded{_, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}; e); \{}} : @p2: R.Rd(Nat.sub(f, n), t1, Nil{}, Nil{}, Sd.Byte.put(11, r), rev.code2(xs), Nil{}) -> {t2 == Some{Dc.Wasm.Decoded{C.As.code(xs, Nil{}), r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}}(reads(xs, Sd.Byte.put(11, r), Nat.sub(f, n), Nil{}, Nil{}, h))

# Facts about Wasm: four bytes in one number
# ==========================================
#
# Pack puts the low bytes of four numbers in one, the first one lowest; Four
# writes the bytes of a number, the lowest one first: the four bytes again.

import Base
import ../../../Shared/shared.bend as Sd
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./leb.bend as L

def Pack(a: U32, b: U32, c: U32, d: U32) -> U32:
  U32.or(U32.and(a, 255), U32.or(U32.shln(U32.and(b, 255), 8n), U32.or(U32.shln(U32.and(c, 255), 16n), U32.shln(d, 24n))))

def Four(+w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  L.Put(w, L.Put(U32.shrn(w, 8n), L.Put(U32.shrn(w, 16n), L.Put(U32.shrn(w, 24n), r))))

# a number of four bytes
def Of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32{Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{}))))}

def Z() -> Word(8n):
  Word.zero(8n)

def cut(u: U32) -> {Of(Sd.Word.low(8n, 24n, H.bits(u)), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, H.bits(u))), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, H.bits(u))), Sd.Word.high(24n, 8n, H.bits(u))) == u : U32}:
  match u:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def or.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +b1: Word(8n), +c1: Word(8n), +d1: Word(8n)) ->
  {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == Of(Word.or(8n, a, a1), Word.or(8n, b, b1), Word.or(8n, c, c1), Word.or(8n, d, d1)) : U32}:
  %W.or.cat(8n, 0n, d, d1, WNil{}, WNil{}) : {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, 24n, Word.or(8n, a, a1), Sd.Word.cat(8n, 16n, Word.or(8n, b, b1), Sd.Word.cat(8n, 8n, Word.or(8n, c, c1), _)))} : U32}
  %W.or.cat(8n, 8n, c, c1, Sd.Word.cat(8n, 0n, d, WNil{}), Sd.Word.cat(8n, 0n, d1, WNil{})) : {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, 24n, Word.or(8n, a, a1), Sd.Word.cat(8n, 16n, Word.or(8n, b, b1), _))} : U32}
  %W.or.cat(8n, 16n, b, b1, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{})), Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{}))) :
    {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, 24n, Word.or(8n, a, a1), _)} : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{})))), Sd.Word.cat(8n, 24n, a1, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{}))))),
    Sd.Word.cat(8n, 24n, Word.or(8n, a, a1), Word.or(24n, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{}))), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{}))))),
    W.or.cat(8n, 24n, a, a1, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{}))), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{})))))

def low.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {U32.and(Of(a, b, c, d), 255) == Of(a, Z(), Z(), Z()) : U32}:
  +r = Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{})))
  Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Sd.Word.cat(8n, 24n, a, r), Sd.Word.cat(8n, 24n, W.ones(8n), Word.zero(24n))), Sd.Word.cat(8n, 24n, a, Word.zero(24n)), W.mask.low(8n, 24n, a, r))

def up8(a: Word(8n)) -> {U32.shln(Of(a, Z(), Z(), Z()), 8n) == Of(Z(), a, Z(), Z()) : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up16(a: Word(8n)) -> {U32.shln(Of(a, Z(), Z(), Z()), 16n) == Of(Z(), Z(), a, Z()) : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up24(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), 24n) == Of(Z(), Z(), Z(), a) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def pack.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) ->
  {U32.or(Of(a, Z(), Z(), Z()), U32.or(Of(Z(), b, Z(), Z()), U32.or(Of(Z(), Z(), c, Z()), Of(Z(), Z(), Z(), d)))) == Of(a, b, c, d) : U32}:
  %Equal.sym(U32, U32.or(Of(Z(), Z(), c, Z()), Of(Z(), Z(), Z(), d)), Of(Z(), Z(), Word.or(8n, c, Z()), Word.or(8n, Z(), d)), or.of(Z(), Z(), c, Z(), Z(), Z(), Z(), d)) :
    {U32.or(Of(a, Z(), Z(), Z()), U32.or(Of(Z(), b, Z(), Z()), _)) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, c, Z()), c, W.or.zero(8n, c)) : {U32.or(Of(a, Z(), Z(), Z()), U32.or(Of(Z(), b, Z(), Z()), Of(Z(), Z(), _, Word.or(8n, Z(), d)))) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, Z(), d), d, W.zero.or(8n, d)) : {U32.or(Of(a, Z(), Z(), Z()), U32.or(Of(Z(), b, Z(), Z()), Of(Z(), Z(), c, _))) == Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.or(Of(Z(), b, Z(), Z()), Of(Z(), Z(), c, d)), Of(Z(), Word.or(8n, b, Z()), Word.or(8n, Z(), c), Word.or(8n, Z(), d)), or.of(Z(), b, Z(), Z(), Z(), Z(), c, d)) :
    {U32.or(Of(a, Z(), Z(), Z()), _) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, b, Z()), b, W.or.zero(8n, b)) : {U32.or(Of(a, Z(), Z(), Z()), Of(Z(), _, Word.or(8n, Z(), c), Word.or(8n, Z(), d))) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, Z(), c), c, W.zero.or(8n, c)) : {U32.or(Of(a, Z(), Z(), Z()), Of(Z(), b, _, Word.or(8n, Z(), d))) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, Z(), d), d, W.zero.or(8n, d)) : {U32.or(Of(a, Z(), Z(), Z()), Of(Z(), b, c, _)) == Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.or(Of(a, Z(), Z(), Z()), Of(Z(), b, c, d)), Of(Word.or(8n, a, Z()), Word.or(8n, Z(), b), Word.or(8n, Z(), c), Word.or(8n, Z(), d)), or.of(a, Z(), Z(), Z(), Z(), b, c, d)) : {_ == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, a, Z()), a, W.or.zero(8n, a)) : {Of(_, Word.or(8n, Z(), b), Word.or(8n, Z(), c), Word.or(8n, Z(), d)) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, Z(), b), b, W.zero.or(8n, b)) : {Of(a, _, Word.or(8n, Z(), c), Word.or(8n, Z(), d)) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, Z(), c), c, W.zero.or(8n, c)) : {Of(a, b, _, Word.or(8n, Z(), d)) == Of(a, b, c, d) : U32}
  %Equal.sym(Word(8n), Word.or(8n, Z(), d), d, W.zero.or(8n, d)) : {Of(a, b, c, _) == Of(a, b, c, d) : U32}
  {==}

# four numbers, of which only the low bytes a, b, c, d matter
def packed(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n), +d1: Word(8n), +d2: Word(8n), +d3: Word(8n)) ->
  {Pack(Of(a, a1, a2, a3), Of(b, b1, b2, b3), Of(c, c1, c2, c3), Of(d, d1, d2, d3)) == Of(a, b, c, d) : U32}:
  %Equal.sym(U32, U32.and(Of(a, a1, a2, a3), 255), Of(a, Z(), Z(), Z()), low.of(a, a1, a2, a3)) :
    {U32.or(_, U32.or(U32.shln(U32.and(Of(b, b1, b2, b3), 255), 8n), U32.or(U32.shln(U32.and(Of(c, c1, c2, c3), 255), 16n), U32.shln(Of(d, d1, d2, d3), 24n)))) == Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.and(Of(b, b1, b2, b3), 255), Of(b, Z(), Z(), Z()), low.of(b, b1, b2, b3)) :
    {U32.or(Of(a, Z(), Z(), Z()), U32.or(U32.shln(_, 8n), U32.or(U32.shln(U32.and(Of(c, c1, c2, c3), 255), 16n), U32.shln(Of(d, d1, d2, d3), 24n)))) == Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.and(Of(c, c1, c2, c3), 255), Of(c, Z(), Z(), Z()), low.of(c, c1, c2, c3)) :
    {U32.or(Of(a, Z(), Z(), Z()), U32.or(U32.shln(Of(b, Z(), Z(), Z()), 8n), U32.or(U32.shln(_, 16n), U32.shln(Of(d, d1, d2, d3), 24n)))) == Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Of(b, Z(), Z(), Z()), 8n), Of(Z(), b, Z(), Z()), up8(b)) :
    {U32.or(Of(a, Z(), Z(), Z()), U32.or(_, U32.or(U32.shln(Of(c, Z(), Z(), Z()), 16n), U32.shln(Of(d, d1, d2, d3), 24n)))) == Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Of(c, Z(), Z(), Z()), 16n), Of(Z(), Z(), c, Z()), up16(c)) :
    {U32.or(Of(a, Z(), Z(), Z()), U32.or(Of(Z(), b, Z(), Z()), U32.or(_, U32.shln(Of(d, d1, d2, d3), 24n)))) == Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Of(d, d1, d2, d3), 24n), Of(Z(), Z(), Z(), d), up24(d, d1, d2, d3)) :
    {U32.or(Of(a, Z(), Z(), Z()), U32.or(Of(Z(), b, Z(), Z()), U32.or(Of(Z(), Z(), c, Z()), _))) == Of(a, b, c, d) : U32}
  pack.of(a, b, c, d)

def byte.of(a: Word(8n), -b: Word(8n), -c: Word(8n), -d: Word(8n)) -> {Sd.Byte.from_u32(Of(a, b, c, d)) == a : Word(8n)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def down8(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shrn(Of(a, b, c, d), 8n) == Of(b, c, d, Z()) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def down16(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shrn(Of(a, b, c, d), 16n) == Of(c, d, Z(), Z()) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def down24(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shrn(Of(a, b, c, d), 24n) == Of(d, Z(), Z(), Z()) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def bytes.eq(-a: Word(8n), -b: Word(8n), -c: Word(8n), -d: Word(8n), -a1: Word(8n), -b1: Word(8n), -c1: Word(8n), -d1: Word(8n), -r: List<&2, Word(8n)>, ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}, ec: {c == c1 : Word(8n)}, ed: {d == d1 : Word(8n)}) ->
  {Con{a, Con{b, Con{c, Con{d, r}}}} == Con{a1, Con{b1, Con{c1, Con{d1, r}}}} : List<&2, Word(8n)>}:
  %ea : {Con{a, Con{b, Con{c, Con{d, r}}}} == Con{_, Con{b1, Con{c1, Con{d1, r}}}} : List<&2, Word(8n)>}
  %eb : {Con{a, Con{b, Con{c, Con{d, r}}}} == Con{a, Con{_, Con{c1, Con{d1, r}}}} : List<&2, Word(8n)>}
  %ec : {Con{a, Con{b, Con{c, Con{d, r}}}} == Con{a, Con{b, Con{_, Con{d1, r}}}} : List<&2, Word(8n)>}
  %ed : {Con{a, Con{b, Con{c, Con{d, r}}}} == Con{a, Con{b, Con{c, Con{_, r}}}} : List<&2, Word(8n)>}
  {==}

# the bytes of a number of four bytes
def four.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), -r: List<&2, Word(8n)>) -> {Four(Of(a, b, c, d), r) == Con{a, Con{b, Con{c, Con{d, r}}}} : List<&2, Word(8n)>}:
  bytes.eq(Sd.Byte.from_u32(Of(a, b, c, d)), Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), 8n)), Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), 16n)), Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), 24n)), a, b, c, d, r,
    byte.of(a, b, c, d),
    (%Equal.sym(U32, U32.shrn(Of(a, b, c, d), 8n), Of(b, c, d, Z()), down8(a, b, c, d)) : {Sd.Byte.from_u32(_) == b : Word(8n)}; byte.of(b, c, d, Z()) : {Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), 8n)) == b : Word(8n)}),
    (%Equal.sym(U32, U32.shrn(Of(a, b, c, d), 16n), Of(c, d, Z(), Z()), down16(a, b, c, d)) : {Sd.Byte.from_u32(_) == c : Word(8n)}; byte.of(c, d, Z(), Z()) : {Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), 16n)) == c : Word(8n)}),
    (%Equal.sym(U32, U32.shrn(Of(a, b, c, d), 24n), Of(d, Z(), Z(), Z()), down24(a, b, c, d)) : {Sd.Byte.from_u32(_) == d : Word(8n)}; byte.of(d, Z(), Z(), Z()) : {Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), 24n)) == d : Word(8n)}))

# the parts of a number, the lowest byte first
def B0(u: U32) -> Word(8n):
  Sd.Word.low(8n, 24n, H.bits(u))

def B1(u: U32) -> Word(8n):
  Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, H.bits(u)))

def B2(u: U32) -> Word(8n):
  Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, H.bits(u)))

def B3(u: U32) -> Word(8n):
  Sd.Word.high(24n, 8n, H.bits(u))

def byte(+u: U32) -> {B0(u) == Sd.Byte.from_u32(u) : Word(8n)}:
  %cut(u) : {B0(u) == Sd.Byte.from_u32(_) : Word(8n)}
  Equal.sym(Word(8n), Sd.Byte.from_u32(Of(B0(u), B1(u), B2(u), B3(u))), B0(u), byte.of(B0(u), B1(u), B2(u), B3(u)))

# the four bytes that were packed
def four(+a: U32, +b: U32, +c: U32, +d: U32, +r: List<&2, Word(8n)>) -> {Four(Pack(a, b, c, d), r) == L.Put(a, L.Put(b, L.Put(c, L.Put(d, r)))) : List<&2, Word(8n)>}:
  +w = Of(B0(a), B0(b), B0(c), B0(d))
  %Equal.sym(U32, Pack(a, b, c, d), w,
    (%cut(a) : {Pack(_, b, c, d) == w : U32};
     %cut(b) : {Pack(Of(B0(a), B1(a), B2(a), B3(a)), _, c, d) == w : U32};
     %cut(c) : {Pack(Of(B0(a), B1(a), B2(a), B3(a)), Of(B0(b), B1(b), B2(b), B3(b)), _, d) == w : U32};
     %cut(d) : {Pack(Of(B0(a), B1(a), B2(a), B3(a)), Of(B0(b), B1(b), B2(b), B3(b)), Of(B0(c), B1(c), B2(c), B3(c)), _) == w : U32};
     packed(B0(a), B0(b), B0(c), B0(d), B1(a), B2(a), B3(a), B1(b), B2(b), B3(b), B1(c), B2(c), B3(c), B1(d), B2(d), B3(d))
     : {Pack(a, b, c, d) == w : U32})) : {Four(_, r) == L.Put(a, L.Put(b, L.Put(c, L.Put(d, r)))) : List<&2, Word(8n)>}
  %byte(a) : {Four(w, r) == Con{_, L.Put(b, L.Put(c, L.Put(d, r)))} : List<&2, Word(8n)>}
  %byte(b) : {Four(w, r) == Con{B0(a), Con{_, L.Put(c, L.Put(d, r))}} : List<&2, Word(8n)>}
  %byte(c) : {Four(w, r) == Con{B0(a), Con{B0(b), Con{_, L.Put(d, r)}}} : List<&2, Word(8n)>}
  %byte(d) : {Four(w, r) == Con{B0(a), Con{B0(b), Con{B0(c), Con{_, r}}}} : List<&2, Word(8n)>}
  four.of(B0(a), B0(b), B0(c), B0(d), r)

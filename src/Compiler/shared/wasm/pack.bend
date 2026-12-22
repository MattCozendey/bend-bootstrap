# Facts about Wasm: up to four bytes in one number
# ================================================
#
# Object keeps up to three bytes of code in a number, the first one lowest, until the
# fourth one comes: more1, more2 and more3 are for one byte more after 1, 2 and 3.
# Four writes the bytes of a number, the lowest one first.

import Base
import ../../../Shared/shared.bend as Sd
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./leb.bend as L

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

def and.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +b1: Word(8n), +c1: Word(8n), +d1: Word(8n)) ->
  {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == Of(Word.and(8n, a, a1), Word.and(8n, b, b1), Word.and(8n, c, c1), Word.and(8n, d, d1)) : U32}:
  %W.and.cat(8n, 0n, d, d1, WNil{}, WNil{}) : {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, 24n, Word.and(8n, a, a1), Sd.Word.cat(8n, 16n, Word.and(8n, b, b1), Sd.Word.cat(8n, 8n, Word.and(8n, c, c1), _)))} : U32}
  %W.and.cat(8n, 8n, c, c1, Sd.Word.cat(8n, 0n, d, WNil{}), Sd.Word.cat(8n, 0n, d1, WNil{})) : {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, 24n, Word.and(8n, a, a1), Sd.Word.cat(8n, 16n, Word.and(8n, b, b1), _))} : U32}
  %W.and.cat(8n, 16n, b, b1, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{})), Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{}))) :
    {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, 24n, Word.and(8n, a, a1), _)} : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{})))), Sd.Word.cat(8n, 24n, a1, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{}))))),
    Sd.Word.cat(8n, 24n, Word.and(8n, a, a1), Word.and(24n, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{}))), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{}))))),
    W.and.cat(8n, 24n, a, a1, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{}))), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c1, Sd.Word.cat(8n, 0n, d1, WNil{})))))

def of.eq(-a: Word(8n), -b: Word(8n), -c: Word(8n), -d: Word(8n), -a1: Word(8n), -b1: Word(8n), -c1: Word(8n), -d1: Word(8n), ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}, ec: {c == c1 : Word(8n)}, ed: {d == d1 : Word(8n)}) ->
  {Of(a, b, c, d) == Of(a1, b1, c1, d1) : U32}:
  %ea : {Of(a, b, c, d) == Of(_, b1, c1, d1) : U32}
  %eb : {Of(a, b, c, d) == Of(a, _, c1, d1) : U32}
  %ec : {Of(a, b, c, d) == Of(a, b, _, d1) : U32}
  %ed : {Of(a, b, c, d) == Of(a, b, c, _) : U32}
  {==}

def M() -> Word(8n):
  W.ones(8n)

# the lowest byte; the two lowest ones; the three
def low1(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {U32.and(Of(a, b, c, d), 255) == Of(a, Z(), Z(), Z()) : U32}:
  Equal.trans(U32, U32.and(Of(a, b, c, d), Of(M(), Z(), Z(), Z())), Of(Word.and(8n, a, M()), Word.and(8n, b, Z()), Word.and(8n, c, Z()), Word.and(8n, d, Z())), Of(a, Z(), Z(), Z()), and.of(a, b, c, d, M(), Z(), Z(), Z()),
    of.eq(Word.and(8n, a, M()), Word.and(8n, b, Z()), Word.and(8n, c, Z()), Word.and(8n, d, Z()), a, Z(), Z(), Z(), W.and.ones(8n, a), W.and.zero(8n, b), W.and.zero(8n, c), W.and.zero(8n, d)))

def low2(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {U32.and(Of(a, b, c, d), 65535) == Of(a, b, Z(), Z()) : U32}:
  Equal.trans(U32, U32.and(Of(a, b, c, d), Of(M(), M(), Z(), Z())), Of(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, Z()), Word.and(8n, d, Z())), Of(a, b, Z(), Z()), and.of(a, b, c, d, M(), M(), Z(), Z()),
    of.eq(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, Z()), Word.and(8n, d, Z()), a, b, Z(), Z(), W.and.ones(8n, a), W.and.ones(8n, b), W.and.zero(8n, c), W.and.zero(8n, d)))

def low3(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {U32.and(Of(a, b, c, d), 16777215) == Of(a, b, c, Z()) : U32}:
  Equal.trans(U32, U32.and(Of(a, b, c, d), Of(M(), M(), M(), Z())), Of(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, M()), Word.and(8n, d, Z())), Of(a, b, c, Z()), and.of(a, b, c, d, M(), M(), M(), Z()),
    of.eq(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, M()), Word.and(8n, d, Z()), a, b, c, Z(), W.and.ones(8n, a), W.and.ones(8n, b), W.and.ones(8n, c), W.and.zero(8n, d)))

def up8(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), 8n) == Of(Z(), a, b, c) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up16(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), 16n) == Of(Z(), Z(), a, b) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up24(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), 24n) == Of(Z(), Z(), Z(), a) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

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

def cut4(+u: U32) -> {u == Of(B0(u), B1(u), B2(u), B3(u)) : U32}:
  Equal.sym(U32, Of(B0(u), B1(u), B2(u), B3(u)), u, cut(u))

# One byte more
# -------------

def More1(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 255), U32.shln(b, 8n))

def More2(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 65535), U32.shln(b, 16n))

def More3(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 16777215), U32.shln(b, 24n))

def more1.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +e: Word(8n), +f: Word(8n), +g: Word(8n), +h: Word(8n)) -> {More1(Of(a, b, c, d), Of(e, f, g, h)) == Of(a, e, f, g) : U32}:
  %Equal.sym(U32, U32.and(Of(a, b, c, d), 255), Of(a, Z(), Z(), Z()), low1(a, b, c, d)) : {U32.or(_, U32.shln(Of(e, f, g, h), 8n)) == Of(a, e, f, g) : U32}
  %Equal.sym(U32, U32.shln(Of(e, f, g, h), 8n), Of(Z(), e, f, g), up8(e, f, g, h)) : {U32.or(Of(a, Z(), Z(), Z()), _) == Of(a, e, f, g) : U32}
  Equal.trans(U32, U32.or(Of(a, Z(), Z(), Z()), Of(Z(), e, f, g)), Of(Word.or(8n, a, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f), Word.or(8n, Z(), g)), Of(a, e, f, g), or.of(a, Z(), Z(), Z(), Z(), e, f, g),
    of.eq(Word.or(8n, a, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f), Word.or(8n, Z(), g), a, e, f, g, W.or.zero(8n, a), W.zero.or(8n, e), W.zero.or(8n, f), W.zero.or(8n, g)))

def more1.eq(+w: U32, +b: U32) -> {More1(w, b) == Of(B0(w), B0(b), B1(b), B2(b)) : U32}:
  Equal.trans(U32, More1(w, b), More1(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))), Of(B0(w), B0(b), B1(b), B2(b)),
    (%cut(w) : {More1(_, b) == More1(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}; %cut(b) : {More1(Of(B0(w), B1(w), B2(w), B3(w)), _) == More1(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}; {==} : {More1(w, b) == More1(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}),
    more1.of(B0(w), B1(w), B2(w), B3(w), B0(b), B1(b), B2(b), B3(b)))

def more2.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +e: Word(8n), +f: Word(8n), +g: Word(8n), +h: Word(8n)) -> {More2(Of(a, b, c, d), Of(e, f, g, h)) == Of(a, b, e, f) : U32}:
  %Equal.sym(U32, U32.and(Of(a, b, c, d), 65535), Of(a, b, Z(), Z()), low2(a, b, c, d)) : {U32.or(_, U32.shln(Of(e, f, g, h), 16n)) == Of(a, b, e, f) : U32}
  %Equal.sym(U32, U32.shln(Of(e, f, g, h), 16n), Of(Z(), Z(), e, f), up16(e, f, g, h)) : {U32.or(Of(a, b, Z(), Z()), _) == Of(a, b, e, f) : U32}
  Equal.trans(U32, U32.or(Of(a, b, Z(), Z()), Of(Z(), Z(), e, f)), Of(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f)), Of(a, b, e, f), or.of(a, b, Z(), Z(), Z(), Z(), e, f),
    of.eq(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f), a, b, e, f, W.or.zero(8n, a), W.or.zero(8n, b), W.zero.or(8n, e), W.zero.or(8n, f)))

def more2.eq(+w: U32, +b: U32) -> {More2(w, b) == Of(B0(w), B1(w), B0(b), B1(b)) : U32}:
  Equal.trans(U32, More2(w, b), More2(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))), Of(B0(w), B1(w), B0(b), B1(b)),
    (%cut(w) : {More2(_, b) == More2(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}; %cut(b) : {More2(Of(B0(w), B1(w), B2(w), B3(w)), _) == More2(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}; {==} : {More2(w, b) == More2(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}),
    more2.of(B0(w), B1(w), B2(w), B3(w), B0(b), B1(b), B2(b), B3(b)))

def more3.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +e: Word(8n), +f: Word(8n), +g: Word(8n), +h: Word(8n)) -> {More3(Of(a, b, c, d), Of(e, f, g, h)) == Of(a, b, c, e) : U32}:
  %Equal.sym(U32, U32.and(Of(a, b, c, d), 16777215), Of(a, b, c, Z()), low3(a, b, c, d)) : {U32.or(_, U32.shln(Of(e, f, g, h), 24n)) == Of(a, b, c, e) : U32}
  %Equal.sym(U32, U32.shln(Of(e, f, g, h), 24n), Of(Z(), Z(), Z(), e), up24(e, f, g, h)) : {U32.or(Of(a, b, c, Z()), _) == Of(a, b, c, e) : U32}
  Equal.trans(U32, U32.or(Of(a, b, c, Z()), Of(Z(), Z(), Z(), e)), Of(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, c, Z()), Word.or(8n, Z(), e)), Of(a, b, c, e), or.of(a, b, c, Z(), Z(), Z(), Z(), e),
    of.eq(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, c, Z()), Word.or(8n, Z(), e), a, b, c, e, W.or.zero(8n, a), W.or.zero(8n, b), W.or.zero(8n, c), W.zero.or(8n, e)))

def more3.eq(+w: U32, +b: U32) -> {More3(w, b) == Of(B0(w), B1(w), B2(w), B0(b)) : U32}:
  Equal.trans(U32, More3(w, b), More3(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))), Of(B0(w), B1(w), B2(w), B0(b)),
    (%cut(w) : {More3(_, b) == More3(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}; %cut(b) : {More3(Of(B0(w), B1(w), B2(w), B3(w)), _) == More3(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}; {==} : {More3(w, b) == More3(Of(B0(w), B1(w), B2(w), B3(w)), Of(B0(b), B1(b), B2(b), B3(b))) : U32}),
    more3.of(B0(w), B1(w), B2(w), B3(w), B0(b), B1(b), B2(b), B3(b)))

# the bytes of u, from its parts
def at0(+u: U32) -> {Sd.Byte.from_u32(u) == B0(u) : Word(8n)}:
  Equal.sym(Word(8n), B0(u), Sd.Byte.from_u32(u), byte(u))

def at8(+u: U32) -> {Sd.Byte.from_u32(U32.shrn(u, 8n)) == B1(u) : Word(8n)}:
  %cut(u) : {Sd.Byte.from_u32(U32.shrn(_, 8n)) == B1(u) : Word(8n)}
  %Equal.sym(U32, U32.shrn(Of(B0(u), B1(u), B2(u), B3(u)), 8n), Of(B1(u), B2(u), B3(u), Z()), down8(B0(u), B1(u), B2(u), B3(u))) : {Sd.Byte.from_u32(_) == B1(u) : Word(8n)}
  byte.of(B1(u), B2(u), B3(u), Z())

def at16(+u: U32) -> {Sd.Byte.from_u32(U32.shrn(u, 16n)) == B2(u) : Word(8n)}:
  %cut(u) : {Sd.Byte.from_u32(U32.shrn(_, 16n)) == B2(u) : Word(8n)}
  %Equal.sym(U32, U32.shrn(Of(B0(u), B1(u), B2(u), B3(u)), 16n), Of(B2(u), B3(u), Z(), Z()), down16(B0(u), B1(u), B2(u), B3(u))) : {Sd.Byte.from_u32(_) == B2(u) : Word(8n)}
  byte.of(B2(u), B3(u), Z(), Z())

def con2.eq(-a: Word(8n), -b: Word(8n), -a1: Word(8n), -b1: Word(8n), -r: List<&2, Word(8n)>, ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}) -> {Con{a, Con{b, r}} == Con{a1, Con{b1, r}} : List<&2, Word(8n)>}:
  %ea : {Con{a, Con{b, r}} == Con{_, Con{b1, r}} : List<&2, Word(8n)>}
  %eb : {Con{a, Con{b, r}} == Con{a, Con{_, r}} : List<&2, Word(8n)>}
  {==}

# the bytes of a number, when it has the parts a, b, c, d
def put0(+u: U32, +a: Word(8n), -b: Word(8n), -c: Word(8n), -d: Word(8n), e: {u == Of(a, b, c, d) : U32}) -> {Sd.Byte.from_u32(u) == a : Word(8n)}:
  %Equal.sym(U32, u, Of(a, b, c, d), e) : {Sd.Byte.from_u32(_) == a : Word(8n)}
  byte.of(a, b, c, d)

def put8(+u: U32, +a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), e: {u == Of(a, b, c, d) : U32}) -> {Sd.Byte.from_u32(U32.shrn(u, 8n)) == b : Word(8n)}:
  %Equal.sym(U32, u, Of(a, b, c, d), e) : {Sd.Byte.from_u32(U32.shrn(_, 8n)) == b : Word(8n)}
  %Equal.sym(U32, U32.shrn(Of(a, b, c, d), 8n), Of(b, c, d, Z()), down8(a, b, c, d)) : {Sd.Byte.from_u32(_) == b : Word(8n)}
  byte.of(b, c, d, Z())

def put16(+u: U32, +a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), e: {u == Of(a, b, c, d) : U32}) -> {Sd.Byte.from_u32(U32.shrn(u, 16n)) == c : Word(8n)}:
  %Equal.sym(U32, u, Of(a, b, c, d), e) : {Sd.Byte.from_u32(U32.shrn(_, 16n)) == c : Word(8n)}
  %Equal.sym(U32, U32.shrn(Of(a, b, c, d), 16n), Of(c, d, Z(), Z()), down16(a, b, c, d)) : {Sd.Byte.from_u32(_) == c : Word(8n)}
  byte.of(c, d, Z(), Z())

def same(-x: Word(8n), -y: Word(8n), -z: Word(8n), p: {x == z : Word(8n)}, q: {y == z : Word(8n)}) -> {x == y : Word(8n)}:
  Equal.trans(Word(8n), x, z, y, p, Equal.sym(Word(8n), y, z, q))

def more1(+w: U32, +b: U32, -r: List<&2, Word(8n)>) -> {L.Put(More1(w, b), L.Put(U32.shrn(More1(w, b), 8n), r)) == L.Put(w, L.Put(b, r)) : List<&2, Word(8n)>}:
  +u = More1(w, b)
  con2.eq(Sd.Byte.from_u32(u), Sd.Byte.from_u32(U32.shrn(u, 8n)), Sd.Byte.from_u32(w), Sd.Byte.from_u32(b), r,
    same(Sd.Byte.from_u32(u), Sd.Byte.from_u32(w), B0(w), put0(u, B0(w), B0(b), B1(b), B2(b), more1.eq(w, b)), at0(w)),
    same(Sd.Byte.from_u32(U32.shrn(u, 8n)), Sd.Byte.from_u32(b), B0(b), put8(u, B0(w), B0(b), B1(b), B2(b), more1.eq(w, b)), at0(b)))

def more2(+w: U32, +b: U32, +r: List<&2, Word(8n)>) ->
  {L.Put(More2(w, b), L.Put(U32.shrn(More2(w, b), 8n), L.Put(U32.shrn(More2(w, b), 16n), r))) == L.Put(w, L.Put(U32.shrn(w, 8n), L.Put(b, r))) : List<&2, Word(8n)>}:
  +u = More2(w, b)
  %same(Sd.Byte.from_u32(u), Sd.Byte.from_u32(w), B0(w), put0(u, B0(w), B1(w), B0(b), B1(b), more2.eq(w, b)), at0(w)) :
    {L.Put(u, L.Put(U32.shrn(u, 8n), L.Put(U32.shrn(u, 16n), r))) == Con{_, L.Put(U32.shrn(w, 8n), L.Put(b, r))} : List<&2, Word(8n)>}
  %same(Sd.Byte.from_u32(U32.shrn(u, 8n)), Sd.Byte.from_u32(U32.shrn(w, 8n)), B1(w), put8(u, B0(w), B1(w), B0(b), B1(b), more2.eq(w, b)), at8(w)) :
    {L.Put(u, L.Put(U32.shrn(u, 8n), L.Put(U32.shrn(u, 16n), r))) == L.Put(u, Con{_, L.Put(b, r)}) : List<&2, Word(8n)>}
  %same(Sd.Byte.from_u32(U32.shrn(u, 16n)), Sd.Byte.from_u32(b), B0(b), put16(u, B0(w), B1(w), B0(b), B1(b), more2.eq(w, b)), at0(b)) :
    {L.Put(u, L.Put(U32.shrn(u, 8n), L.Put(U32.shrn(u, 16n), r))) == L.Put(u, L.Put(U32.shrn(u, 8n), Con{_, r})) : List<&2, Word(8n)>}
  {==}

def more3(+w: U32, +b: U32, +r: List<&2, Word(8n)>) ->
  {Four(More3(w, b), r) == L.Put(w, L.Put(U32.shrn(w, 8n), L.Put(U32.shrn(w, 16n), L.Put(b, r)))) : List<&2, Word(8n)>}:
  %Equal.sym(U32, More3(w, b), Of(B0(w), B1(w), B2(w), B0(b)), more3.eq(w, b)) : {Four(_, r) == L.Put(w, L.Put(U32.shrn(w, 8n), L.Put(U32.shrn(w, 16n), L.Put(b, r)))) : List<&2, Word(8n)>}
  Equal.trans(List<&2, Word(8n)>, Four(Of(B0(w), B1(w), B2(w), B0(b)), r), Con{B0(w), Con{B1(w), Con{B2(w), Con{B0(b), r}}}}, L.Put(w, L.Put(U32.shrn(w, 8n), L.Put(U32.shrn(w, 16n), L.Put(b, r)))),
    four.of(B0(w), B1(w), B2(w), B0(b), r),
    bytes.eq(B0(w), B1(w), B2(w), B0(b), Sd.Byte.from_u32(w), Sd.Byte.from_u32(U32.shrn(w, 8n)), Sd.Byte.from_u32(U32.shrn(w, 16n)), Sd.Byte.from_u32(b), r,
      byte(w), Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 8n)), B1(w), at8(w)), Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 16n)), B2(w), at16(w)), byte(b)))

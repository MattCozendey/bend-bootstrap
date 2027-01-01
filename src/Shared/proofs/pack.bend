# Up to four bytes packed in one 32-bit number
# ============================================
#
# Packs up to three bytes in a U32, the lowest first, until the fourth arrives:
# more1, more2 and more3 add one byte after 1, 2 and 3. Four emits all four bytes.

import Base
import ../wire.bend as Wi
import ../shared.bend as Sd
import ./word.bend as W
import ./u32.bend as U321
import ./nums.bend as Nu

def Four(+w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(U32.shrn(w, Nu.n16()), U321.Put(U32.shrn(w, Nu.n24()), r))))

# a number of four bytes
def Of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32{Sd.Word.cat(8n, Nu.n24(), a, Sd.Word.cat(8n, Nu.n16(), b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{}))))}

def Z() -> Word(8n):
  Word.zero(8n)

def M() -> Word(8n):
  W.ones(8n)

def More1(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 255), U32.shln(b, 8n))

def More2(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 65535), U32.shln(b, Nu.n16()))

def More3(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 16777215), U32.shln(b, Nu.n24()))

def of.elim(P: U32 -> Type, f: @+a: Word(8n) -> @+b: Word(8n) -> @+c: Word(8n) -> @+d: Word(8n) -> P(Of(a, b, c, d)), u: U32) -> P(u):
  match u:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7,
             WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7,
             WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7,
             WCon{+d0, WCon{+d1, WCon{+d2, WCon{+d3, WCon{+d4, WCon{+d5, WCon{+d6, WCon{+d7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      f({WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)},
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)},
        {WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WNil{}}}}}}}}} : Word(8n)},
        {WCon{d0, WCon{d1, WCon{d2, WCon{d3, WCon{d4, WCon{d5, WCon{d6, WCon{d7, WNil{}}}}}}}}} : Word(8n)})

def of.eq(-a: Word(8n), -b: Word(8n), -c: Word(8n), -d: Word(8n), -a1: Word(8n), -b1: Word(8n), -c1: Word(8n), -d1: Word(8n), ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}, ec: {c == c1 : Word(8n)}, ed: {d == d1 : Word(8n)}) ->
  {Of(a, b, c, d) == Of(a1, b1, c1, d1) : U32}:
  %ea : {Of(a, b, c, d) == Of(_, b1, c1, d1) : U32}
  %eb : {Of(a, b, c, d) == Of(a, _, c1, d1) : U32}
  %ec : {Of(a, b, c, d) == Of(a, b, _, d1) : U32}
  %ed : {Of(a, b, c, d) == Of(a, b, c, _) : U32}
  {==}

def or.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +b1: Word(8n), +c1: Word(8n), +d1: Word(8n)) ->
  {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == Of(Word.or(8n, a, a1), Word.or(8n, b, b1), Word.or(8n, c, c1), Word.or(8n, d, d1)) : U32}:
  +cd = Sd.Word.cat(8n, 0n, d, WNil{})
  +cd1 = Sd.Word.cat(8n, 0n, d1, WNil{})
  +bc = Sd.Word.cat(8n, 8n, c, cd)
  +bc1 = Sd.Word.cat(8n, 8n, c1, cd1)
  +ab = Sd.Word.cat(8n, Nu.n16(), b, bc)
  +ab1 = Sd.Word.cat(8n, Nu.n16(), b1, bc1)
  %W.or.cat(8n, 0n, d, d1, WNil{}, WNil{}) : {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, Nu.n24(), Word.or(8n, a, a1), Sd.Word.cat(8n, Nu.n16(), Word.or(8n, b, b1), Sd.Word.cat(8n, 8n, Word.or(8n, c, c1), _)))} : U32}
  %W.or.cat(8n, 8n, c, c1, cd, cd1) : {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, Nu.n24(), Word.or(8n, a, a1), Sd.Word.cat(8n, Nu.n16(), Word.or(8n, b, b1), _))} : U32}
  %W.or.cat(8n, Nu.n16(), b, b1, bc, bc1) : {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, Nu.n24(), Word.or(8n, a, a1), _)} : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.or(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), a, ab), Sd.Word.cat(8n, Nu.n24(), a1, ab1)), Sd.Word.cat(8n, Nu.n24(), Word.or(8n, a, a1), Word.or(Nu.n24(), ab, ab1)), W.or.cat(8n, Nu.n24(), a, a1, ab, ab1))

def and.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +b1: Word(8n), +c1: Word(8n), +d1: Word(8n)) ->
  {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == Of(Word.and(8n, a, a1), Word.and(8n, b, b1), Word.and(8n, c, c1), Word.and(8n, d, d1)) : U32}:
  +cd = Sd.Word.cat(8n, 0n, d, WNil{})
  +cd1 = Sd.Word.cat(8n, 0n, d1, WNil{})
  +bc = Sd.Word.cat(8n, 8n, c, cd)
  +bc1 = Sd.Word.cat(8n, 8n, c1, cd1)
  +ab = Sd.Word.cat(8n, Nu.n16(), b, bc)
  +ab1 = Sd.Word.cat(8n, Nu.n16(), b1, bc1)
  %W.and.cat(8n, 0n, d, d1, WNil{}, WNil{}) : {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, Nu.n24(), Word.and(8n, a, a1), Sd.Word.cat(8n, Nu.n16(), Word.and(8n, b, b1), Sd.Word.cat(8n, 8n, Word.and(8n, c, c1), _)))} : U32}
  %W.and.cat(8n, 8n, c, c1, cd, cd1) : {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, Nu.n24(), Word.and(8n, a, a1), Sd.Word.cat(8n, Nu.n16(), Word.and(8n, b, b1), _))} : U32}
  %W.and.cat(8n, Nu.n16(), b, b1, bc, bc1) : {U32.and(Of(a, b, c, d), Of(a1, b1, c1, d1)) == U32{Sd.Word.cat(8n, Nu.n24(), Word.and(8n, a, a1), _)} : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), Sd.Word.cat(8n, Nu.n24(), a, ab), Sd.Word.cat(8n, Nu.n24(), a1, ab1)), Sd.Word.cat(8n, Nu.n24(), Word.and(8n, a, a1), Word.and(Nu.n24(), ab, ab1)), W.and.cat(8n, Nu.n24(), a, a1, ab, ab1))

def up8(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), 8n) == Of(Z(), a, b, c) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up16(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), Nu.n16()) == Of(Z(), Z(), a, b) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up24(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), Nu.n24()) == Of(Z(), Z(), Z(), a) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def byte.of(a: Word(8n), -b: Word(8n), -c: Word(8n), -d: Word(8n)) -> {Sd.Byte.from_u32(Of(a, b, c, d)) == a : Word(8n)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def byte8.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), 8n)) == b : Word(8n)}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def byte16.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), Nu.n16())) == c : Word(8n)}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def byte24.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {Sd.Byte.from_u32(U32.shrn(Of(a, b, c, d), Nu.n24())) == d : Word(8n)}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def Halves(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(Nu.n16(), Nu.n16(), w)
      +h = Sd.Word.high(Nu.n16(), Nu.n16(), w)
      Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), r}}}}

# the bytes that shifts give are those of the halves of halves
def put.u32(x: U32, -r: List<&2, Word(8n)>) -> {Wi.Put.u32(x, r) == Halves(x, r) : List<&2, Word(8n)>}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def more1.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +e: Word(8n), +f: Word(8n), +g: Word(8n), +h: Word(8n)) -> {More1(Of(a, b, c, d), Of(e, f, g, h)) == Of(a, e, f, g) : U32}:
  %Equal.sym(U32, U32.and(Of(a, b, c, d), Of(M(), Z(), Z(), Z())), Of(Word.and(8n, a, M()), Word.and(8n, b, Z()), Word.and(8n, c, Z()), Word.and(8n, d, Z())), and.of(a, b, c, d, M(), Z(), Z(), Z())) : {U32.or(_, U32.shln(Of(e, f, g, h), 8n)) == Of(a, e, f, g) : U32}
  %Equal.sym(U32, Of(Word.and(8n, a, M()), Word.and(8n, b, Z()), Word.and(8n, c, Z()), Word.and(8n, d, Z())), Of(a, Z(), Z(), Z()), of.eq(Word.and(8n, a, M()), Word.and(8n, b, Z()), Word.and(8n, c, Z()), Word.and(8n, d, Z()), a, Z(), Z(), Z(), W.and.ones(8n, a), W.and.zero(8n, b), W.and.zero(8n, c), W.and.zero(8n, d))) : {U32.or(_, U32.shln(Of(e, f, g, h), 8n)) == Of(a, e, f, g) : U32}
  %Equal.sym(U32, U32.shln(Of(e, f, g, h), 8n), Of(Z(), e, f, g), up8(e, f, g, h)) : {U32.or(Of(a, Z(), Z(), Z()), _) == Of(a, e, f, g) : U32}
  %Equal.sym(U32, U32.or(Of(a, Z(), Z(), Z()), Of(Z(), e, f, g)), Of(Word.or(8n, a, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f), Word.or(8n, Z(), g)), or.of(a, Z(), Z(), Z(), Z(), e, f, g)) : {_ == Of(a, e, f, g) : U32}
  of.eq(Word.or(8n, a, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f), Word.or(8n, Z(), g), a, e, f, g, W.or.zero(8n, a), W.zero.or(8n, e), W.zero.or(8n, f), W.zero.or(8n, g))

def more2.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +e: Word(8n), +f: Word(8n), +g: Word(8n), +h: Word(8n)) -> {More2(Of(a, b, c, d), Of(e, f, g, h)) == Of(a, b, e, f) : U32}:
  %Equal.sym(U32, U32.and(Of(a, b, c, d), Of(M(), M(), Z(), Z())), Of(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, Z()), Word.and(8n, d, Z())), and.of(a, b, c, d, M(), M(), Z(), Z())) : {U32.or(_, U32.shln(Of(e, f, g, h), Nu.n16())) == Of(a, b, e, f) : U32}
  %Equal.sym(U32, Of(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, Z()), Word.and(8n, d, Z())), Of(a, b, Z(), Z()), of.eq(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, Z()), Word.and(8n, d, Z()), a, b, Z(), Z(), W.and.ones(8n, a), W.and.ones(8n, b), W.and.zero(8n, c), W.and.zero(8n, d))) : {U32.or(_, U32.shln(Of(e, f, g, h), Nu.n16())) == Of(a, b, e, f) : U32}
  %Equal.sym(U32, U32.shln(Of(e, f, g, h), Nu.n16()), Of(Z(), Z(), e, f), up16(e, f, g, h)) : {U32.or(Of(a, b, Z(), Z()), _) == Of(a, b, e, f) : U32}
  %Equal.sym(U32, U32.or(Of(a, b, Z(), Z()), Of(Z(), Z(), e, f)), Of(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f)), or.of(a, b, Z(), Z(), Z(), Z(), e, f)) : {_ == Of(a, b, e, f) : U32}
  of.eq(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, Z(), e), Word.or(8n, Z(), f), a, b, e, f, W.or.zero(8n, a), W.or.zero(8n, b), W.zero.or(8n, e), W.zero.or(8n, f))

def more3.of(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +e: Word(8n), +f: Word(8n), +g: Word(8n), +h: Word(8n)) -> {More3(Of(a, b, c, d), Of(e, f, g, h)) == Of(a, b, c, e) : U32}:
  %Equal.sym(U32, U32.and(Of(a, b, c, d), Of(M(), M(), M(), Z())), Of(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, M()), Word.and(8n, d, Z())), and.of(a, b, c, d, M(), M(), M(), Z())) : {U32.or(_, U32.shln(Of(e, f, g, h), Nu.n24())) == Of(a, b, c, e) : U32}
  %Equal.sym(U32, Of(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, M()), Word.and(8n, d, Z())), Of(a, b, c, Z()), of.eq(Word.and(8n, a, M()), Word.and(8n, b, M()), Word.and(8n, c, M()), Word.and(8n, d, Z()), a, b, c, Z(), W.and.ones(8n, a), W.and.ones(8n, b), W.and.ones(8n, c), W.and.zero(8n, d))) : {U32.or(_, U32.shln(Of(e, f, g, h), Nu.n24())) == Of(a, b, c, e) : U32}
  %Equal.sym(U32, U32.shln(Of(e, f, g, h), Nu.n24()), Of(Z(), Z(), Z(), e), up24(e, f, g, h)) : {U32.or(Of(a, b, c, Z()), _) == Of(a, b, c, e) : U32}
  %Equal.sym(U32, U32.or(Of(a, b, c, Z()), Of(Z(), Z(), Z(), e)), Of(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, c, Z()), Word.or(8n, Z(), e)), or.of(a, b, c, Z(), Z(), Z(), Z(), e)) : {_ == Of(a, b, c, e) : U32}
  of.eq(Word.or(8n, a, Z()), Word.or(8n, b, Z()), Word.or(8n, c, Z()), Word.or(8n, Z(), e), a, b, c, e, W.or.zero(8n, a), W.or.zero(8n, b), W.or.zero(8n, c), W.zero.or(8n, e))

def more1(+w: U32, +b: U32, -r: List<&2, Word(8n)>) -> {U321.Put(More1(w, b), U321.Put(U32.shrn(More1(w, b), 8n), r)) == U321.Put(w, U321.Put(b, r)) : List<&2, Word(8n)>}:
  of.elim(w0 => {U321.Put(More1(w0, b), U321.Put(U32.shrn(More1(w0, b), 8n), r)) == U321.Put(w0, U321.Put(b, r)) : List<&2, Word(8n)>},
    +a => +b0 => +c => +d => of.elim(b1 => {U321.Put(More1(Of(a, b0, c, d), b1), U321.Put(U32.shrn(More1(Of(a, b0, c, d), b1), 8n), r)) == U321.Put(Of(a, b0, c, d), U321.Put(b1, r)) : List<&2, Word(8n)>},
      +e => +f => +g => +h =>
        (%Equal.sym(U32, More1(Of(a, b0, c, d), Of(e, f, g, h)), Of(a, e, f, g), more1.of(a, b0, c, d, e, f, g, h)) : {U321.Put(_, U321.Put(U32.shrn(_, 8n), r)) == U321.Put(Of(a, b0, c, d), U321.Put(Of(e, f, g, h), r)) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(a, e, f, g)), a, byte.of(a, e, f, g)) : {Con{_, U321.Put(U32.shrn(Of(a, e, f, g), 8n), r)} == U321.Put(Of(a, b0, c, d), U321.Put(Of(e, f, g, h), r)) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, e, f, g), 8n)), e, byte8.of(a, e, f, g)) : {Con{a, Con{_, r}} == U321.Put(Of(a, b0, c, d), U321.Put(Of(e, f, g, h), r)) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(a, b0, c, d)), a, byte.of(a, b0, c, d)) : {Con{a, Con{e, r}} == Con{_, U321.Put(Of(e, f, g, h), r)} : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(e, f, g, h)), e, byte.of(e, f, g, h)) : {Con{a, Con{e, r}} == Con{a, Con{_, r}} : List<&2, Word(8n)>};
         {==}), b), w)

def more2(+w: U32, +b: U32, +r: List<&2, Word(8n)>) ->
  {U321.Put(More2(w, b), U321.Put(U32.shrn(More2(w, b), 8n), U321.Put(U32.shrn(More2(w, b), Nu.n16()), r))) == U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(b, r))) : List<&2, Word(8n)>}:
  of.elim(w0 => {U321.Put(More2(w0, b), U321.Put(U32.shrn(More2(w0, b), 8n), U321.Put(U32.shrn(More2(w0, b), Nu.n16()), r))) == U321.Put(w0, U321.Put(U32.shrn(w0, 8n), U321.Put(b, r))) : List<&2, Word(8n)>},
    +a => +b0 => +c => +d => of.elim(b1 => {U321.Put(More2(Of(a, b0, c, d), b1), U321.Put(U32.shrn(More2(Of(a, b0, c, d), b1), 8n), U321.Put(U32.shrn(More2(Of(a, b0, c, d), b1), Nu.n16()), r))) == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(b1, r))) : List<&2, Word(8n)>},
      +e => +f => +g => +h =>
        (%Equal.sym(U32, More2(Of(a, b0, c, d), Of(e, f, g, h)), Of(a, b0, e, f), more2.of(a, b0, c, d, e, f, g, h)) : {U321.Put(_, U321.Put(U32.shrn(_, 8n), U321.Put(U32.shrn(_, Nu.n16()), r))) == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(Of(e, f, g, h), r))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(a, b0, e, f)), a, byte.of(a, b0, e, f)) : {Con{_, U321.Put(U32.shrn(Of(a, b0, e, f), 8n), U321.Put(U32.shrn(Of(a, b0, e, f), Nu.n16()), r))} == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(Of(e, f, g, h), r))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, e, f), 8n)), b0, byte8.of(a, b0, e, f)) : {Con{a, Con{_, U321.Put(U32.shrn(Of(a, b0, e, f), Nu.n16()), r)}} == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(Of(e, f, g, h), r))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, e, f), Nu.n16())), e, byte16.of(a, b0, e, f)) : {Con{a, Con{b0, Con{_, r}}} == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(Of(e, f, g, h), r))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(a, b0, c, d)), a, byte.of(a, b0, c, d)) : {Con{a, Con{b0, Con{e, r}}} == Con{_, U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(Of(e, f, g, h), r))} : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, c, d), 8n)), b0, byte8.of(a, b0, c, d)) : {Con{a, Con{b0, Con{e, r}}} == Con{a, Con{_, U321.Put(Of(e, f, g, h), r)}} : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(e, f, g, h)), e, byte.of(e, f, g, h)) : {Con{a, Con{b0, Con{e, r}}} == Con{a, Con{b0, Con{_, r}}} : List<&2, Word(8n)>};
         {==}), b), w)

def more3(+w: U32, +b: U32, +r: List<&2, Word(8n)>) ->
  {Four(More3(w, b), r) == U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(U32.shrn(w, Nu.n16()), U321.Put(b, r)))) : List<&2, Word(8n)>}:
  of.elim(w0 => {Four(More3(w0, b), r) == U321.Put(w0, U321.Put(U32.shrn(w0, 8n), U321.Put(U32.shrn(w0, Nu.n16()), U321.Put(b, r)))) : List<&2, Word(8n)>},
    +a => +b0 => +c => +d => of.elim(b1 => {Four(More3(Of(a, b0, c, d), b1), r) == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(b1, r)))) : List<&2, Word(8n)>},
      +e => +f => +g => +h =>
        (%Equal.sym(U32, More3(Of(a, b0, c, d), Of(e, f, g, h)), Of(a, b0, c, e), more3.of(a, b0, c, d, e, f, g, h)) : {Four(_, r) == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(Of(e, f, g, h), r)))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(a, b0, c, e)), a, byte.of(a, b0, c, e)) : {Con{_, U321.Put(U32.shrn(Of(a, b0, c, e), 8n), U321.Put(U32.shrn(Of(a, b0, c, e), Nu.n16()), U321.Put(U32.shrn(Of(a, b0, c, e), Nu.n24()), r)))} == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(Of(e, f, g, h), r)))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, c, e), 8n)), b0, byte8.of(a, b0, c, e)) : {Con{a, Con{_, U321.Put(U32.shrn(Of(a, b0, c, e), Nu.n16()), U321.Put(U32.shrn(Of(a, b0, c, e), Nu.n24()), r))}} == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(Of(e, f, g, h), r)))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, c, e), Nu.n16())), c, byte16.of(a, b0, c, e)) : {Con{a, Con{b0, Con{_, U321.Put(U32.shrn(Of(a, b0, c, e), Nu.n24()), r)}}} == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(Of(e, f, g, h), r)))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, c, e), Nu.n24())), e, byte24.of(a, b0, c, e)) : {Con{a, Con{b0, Con{c, Con{_, r}}}} == U321.Put(Of(a, b0, c, d), U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(Of(e, f, g, h), r)))) : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(a, b0, c, d)), a, byte.of(a, b0, c, d)) : {Con{a, Con{b0, Con{c, Con{e, r}}}} == Con{_, U321.Put(U32.shrn(Of(a, b0, c, d), 8n), U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(Of(e, f, g, h), r)))} : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, c, d), 8n)), b0, byte8.of(a, b0, c, d)) : {Con{a, Con{b0, Con{c, Con{e, r}}}} == Con{a, Con{_, U321.Put(U32.shrn(Of(a, b0, c, d), Nu.n16()), U321.Put(Of(e, f, g, h), r))}} : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(Of(a, b0, c, d), Nu.n16())), c, byte16.of(a, b0, c, d)) : {Con{a, Con{b0, Con{c, Con{e, r}}}} == Con{a, Con{b0, Con{_, U321.Put(Of(e, f, g, h), r)}}} : List<&2, Word(8n)>};
         %Equal.sym(Word(8n), Sd.Byte.from_u32(Of(e, f, g, h)), e, byte.of(e, f, g, h)) : {Con{a, Con{b0, Con{c, Con{e, r}}}} == Con{a, Con{b0, Con{c, Con{_, r}}}} : List<&2, Word(8n)>};
         {==}), b), w)

# Facts about Wasm: how Base counts bits
# ======================================
#
# Base counts the bits of a U32 with sums of its parts: first each 2 bits get their count, then
# each 4, then each 8, and a product adds these. One instruction does the same.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./num.bend as N
import ./numop.bend as Q
import ./half.bend as H

# The count
# ---------

def Ones(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{False{}, t}:
      Ones(p, t)
    case 1n+p WCon{True{}, t}:
      1n+Ones(p, t)

# Shifts
# ------

def Hd(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      False{}
    case 1n+p WCon{b, _}:
      b

def Shr(n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+(+p) WCon{_, +t}:
      WCon{Hd(p, t), Shr(p, t)}

def pad.is(n: Nat, w: Word(n)) -> {Word.shr.pad(n, w) == WCon{Hd(n, w), Shr(n, w)} : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      W.con.eq(1n+p, b, Word.shr.pad(p, t), WCon{Hd(p, t), Shr(p, t)}, pad.is(p, t))

def shr.is(n: Nat, w: Word(n)) -> {Word.shr(n, w) == Shr(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{_, +t}:
      pad.is(p, t)

# Words of parts of 4 bits
# ------------------------

type Few is Data:
  Few.c0{}
  Few.c1{}
  Few.c2{}
  Few.c3{}
  Few.c4{}

type Nine is Data:
  Nine.c0{}
  Nine.c1{}
  Nine.c2{}
  Nine.c3{}
  Nine.c4{}
  Nine.c5{}
  Nine.c6{}
  Nine.c7{}
  Nine.c8{}

def Few.nat(c: Few) -> Nat:
  match c:
    case Few.c0{}:
      0n
    case Few.c1{}:
      1n
    case Few.c2{}:
      2n
    case Few.c3{}:
      3n
    case Few.c4{}:
      4n

def Nine.nat(c: Nine) -> Nat:
  match c:
    case Nine.c0{}:
      0n
    case Nine.c1{}:
      1n
    case Nine.c2{}:
      2n
    case Nine.c3{}:
      3n
    case Nine.c4{}:
      4n
    case Nine.c5{}:
      5n
    case Nine.c6{}:
      6n
    case Nine.c7{}:
      7n
    case Nine.c8{}:
      8n

def Few.add(a: Few, b: Few) -> Nine:
  match a b:
    case Few.c0{} Few.c0{}:
      Nine.c0{}
    case Few.c0{} Few.c1{}:
      Nine.c1{}
    case Few.c0{} Few.c2{}:
      Nine.c2{}
    case Few.c0{} Few.c3{}:
      Nine.c3{}
    case Few.c0{} Few.c4{}:
      Nine.c4{}
    case Few.c1{} Few.c0{}:
      Nine.c1{}
    case Few.c1{} Few.c1{}:
      Nine.c2{}
    case Few.c1{} Few.c2{}:
      Nine.c3{}
    case Few.c1{} Few.c3{}:
      Nine.c4{}
    case Few.c1{} Few.c4{}:
      Nine.c5{}
    case Few.c2{} Few.c0{}:
      Nine.c2{}
    case Few.c2{} Few.c1{}:
      Nine.c3{}
    case Few.c2{} Few.c2{}:
      Nine.c4{}
    case Few.c2{} Few.c3{}:
      Nine.c5{}
    case Few.c2{} Few.c4{}:
      Nine.c6{}
    case Few.c3{} Few.c0{}:
      Nine.c3{}
    case Few.c3{} Few.c1{}:
      Nine.c4{}
    case Few.c3{} Few.c2{}:
      Nine.c5{}
    case Few.c3{} Few.c3{}:
      Nine.c6{}
    case Few.c3{} Few.c4{}:
      Nine.c7{}
    case Few.c4{} Few.c0{}:
      Nine.c4{}
    case Few.c4{} Few.c1{}:
      Nine.c5{}
    case Few.c4{} Few.c2{}:
      Nine.c6{}
    case Few.c4{} Few.c3{}:
      Nine.c7{}
    case Few.c4{} Few.c4{}:
      Nine.c8{}

def Few.of(a: Bool, b: Bool, c: Bool, d: Bool) -> Few:
  match a b c d:
    case False{} False{} False{} False{}:
      Few.c0{}
    case False{} False{} False{} True{}:
      Few.c1{}
    case False{} False{} True{} False{}:
      Few.c1{}
    case False{} False{} True{} True{}:
      Few.c2{}
    case False{} True{} False{} False{}:
      Few.c1{}
    case False{} True{} False{} True{}:
      Few.c2{}
    case False{} True{} True{} False{}:
      Few.c2{}
    case False{} True{} True{} True{}:
      Few.c3{}
    case True{} False{} False{} False{}:
      Few.c1{}
    case True{} False{} False{} True{}:
      Few.c2{}
    case True{} False{} True{} False{}:
      Few.c2{}
    case True{} False{} True{} True{}:
      Few.c3{}
    case True{} True{} False{} False{}:
      Few.c2{}
    case True{} True{} False{} True{}:
      Few.c3{}
    case True{} True{} True{} False{}:
      Few.c3{}
    case True{} True{} True{} True{}:
      Few.c4{}

def Few.b0(c: Few) -> Bool:
  match c:
    case Few.c0{}:
      False{}
    case Few.c1{}:
      True{}
    case Few.c2{}:
      False{}
    case Few.c3{}:
      True{}
    case Few.c4{}:
      False{}

def Few.b1(c: Few) -> Bool:
  match c:
    case Few.c0{}:
      False{}
    case Few.c1{}:
      False{}
    case Few.c2{}:
      True{}
    case Few.c3{}:
      True{}
    case Few.c4{}:
      False{}

def Few.b2(c: Few) -> Bool:
  match c:
    case Few.c0{}:
      False{}
    case Few.c1{}:
      False{}
    case Few.c2{}:
      False{}
    case Few.c3{}:
      False{}
    case Few.c4{}:
      True{}

def Nine.b0(c: Nine) -> Bool:
  match c:
    case Nine.c0{}:
      False{}
    case Nine.c1{}:
      True{}
    case Nine.c2{}:
      False{}
    case Nine.c3{}:
      True{}
    case Nine.c4{}:
      False{}
    case Nine.c5{}:
      True{}
    case Nine.c6{}:
      False{}
    case Nine.c7{}:
      True{}
    case Nine.c8{}:
      False{}

def Nine.b1(c: Nine) -> Bool:
  match c:
    case Nine.c0{}:
      False{}
    case Nine.c1{}:
      False{}
    case Nine.c2{}:
      True{}
    case Nine.c3{}:
      True{}
    case Nine.c4{}:
      False{}
    case Nine.c5{}:
      False{}
    case Nine.c6{}:
      True{}
    case Nine.c7{}:
      True{}
    case Nine.c8{}:
      False{}

def Nine.b2(c: Nine) -> Bool:
  match c:
    case Nine.c0{}:
      False{}
    case Nine.c1{}:
      False{}
    case Nine.c2{}:
      False{}
    case Nine.c3{}:
      False{}
    case Nine.c4{}:
      True{}
    case Nine.c5{}:
      True{}
    case Nine.c6{}:
      True{}
    case Nine.c7{}:
      True{}
    case Nine.c8{}:
      False{}

def Nine.b3(c: Nine) -> Bool:
  match c:
    case Nine.c0{}:
      False{}
    case Nine.c1{}:
      False{}
    case Nine.c2{}:
      False{}
    case Nine.c3{}:
      False{}
    case Nine.c4{}:
      False{}
    case Nine.c5{}:
      False{}
    case Nine.c6{}:
      False{}
    case Nine.c7{}:
      False{}
    case Nine.c8{}:
      True{}

def Quads(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      4n+Quads(p)

def Bytes(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      8n+Bytes(p)

# 4 bits again and again
def Mask(k: Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Word(Quads(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{a, WCon{b, WCon{c, WCon{d, Mask(p, a, b, c, d)}}}}

def M5(+k: Nat) -> Word(Quads(k)):
  Mask(k, True{}, False{}, True{}, False{})

def M3(+k: Nat) -> Word(Quads(k)):
  Mask(k, True{}, True{}, False{}, False{})

def MF(k: Nat) -> Word(Bytes(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, MF(p)}}}}}}}}

# the counts of each 2 bits
def Twos(k: Nat, w: Word(Quads(k))) -> Word(Quads(k)):
  match k w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{+a, WCon{+b, WCon{+c, WCon{+d, t}}}}:
      WCon{Bool.xor(a, b), WCon{Bool.and(a, b), WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Twos(p, t)}}}}

# the counts of each 4 bits
def Fours(k: Nat, w: Word(Quads(k))) -> List<&2, Few>:
  match k w:
    case 0n WNil{}:
      Nil{}
    case 1n+p WCon{a, WCon{b, WCon{c, WCon{d, t}}}}:
      Con{Few.of(a, b, c, d), Fours(p, t)}

def First(cs: List<&2, Few>) -> Few:
  match cs:
    case Nil{}:
      Few.c0{}
    case Con{c, _}:
      c

def Rest(cs: List<&2, Few>) -> List<&2, Few>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def Quad(k: Nat, +cs: List<&2, Few>) -> Word(Quads(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{Few.b0(First(cs)), WCon{Few.b1(First(cs)), WCon{Few.b2(First(cs)), WCon{False{}, Quad(p, Rest(cs))}}}}

def Pairs(k: Nat, +cs: List<&2, Few>) -> Word(Bytes(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{Few.b0(First(cs)), WCon{Few.b1(First(cs)), WCon{Few.b2(First(cs)), WCon{False{}, WCon{Few.b0(First(Rest(cs))), WCon{Few.b1(First(Rest(cs))), WCon{Few.b2(First(Rest(cs))), WCon{False{}, Pairs(p, Rest(Rest(cs)))}}}}}}}}

# the counts of each 8 bits
def Eights(k: Nat, +cs: List<&2, Few>) -> Word(Bytes(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{Nine.b0(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b1(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}}}}}}}

def Sum(k: Nat, +cs: List<&2, Few>) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Few.nat(First(cs)), Sum(p, Rest(cs)))

# Each step, on one part
# ----------------------

def a.step(+a: Bool, +b: Bool, +c: Bool, +d: Bool, x: Bool, +n: Nat, -t: Word(n), -u: Word(n)) ->
  {Word.adc(4n+n, WCon{a, WCon{b, WCon{c, WCon{d, t}}}}, WCon{Bool.and(b, True{}), WCon{Bool.and(c, False{}), WCon{Bool.and(d, True{}), WCon{Bool.and(x, False{}), u}}}}, True{}, True{}) == WCon{Bool.xor(a, b), WCon{Bool.and(a, b), WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Word.adc(n, t, u, True{}, True{})}}}} : Word(4n+n)}:
  match a b c d x:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def b.step(+a: Bool, +b: Bool, +c: Bool, +d: Bool, x: Bool, y: Bool, +n: Nat, -t: Word(n), -u: Word(n)) ->
  {Word.adc(4n+n, WCon{Bool.and(Bool.xor(a, b), True{}), WCon{Bool.and(Bool.and(a, b), True{}), WCon{Bool.and(Bool.xor(c, d), False{}), WCon{Bool.and(Bool.and(c, d), False{}), t}}}}, WCon{Bool.and(Bool.xor(c, d), True{}), WCon{Bool.and(Bool.and(c, d), True{}), WCon{Bool.and(x, False{}), WCon{Bool.and(y, False{}), u}}}}, False{}, False{}) == WCon{Few.b0(Few.of(a, b, c, d)), WCon{Few.b1(Few.of(a, b, c, d)), WCon{Few.b2(Few.of(a, b, c, d)), WCon{False{}, Word.adc(n, t, u, False{}, False{})}}}} : Word(4n+n)}:
  match a b c d x y:
    case False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} True{}:
      {==}

def c.step(+a: Few, +b: Few, +c: Few, +n: Nat, -t: Word(n), -u: Word(n), -m: Word(n)) ->
  {Word.and(8n+n, Word.adc(8n+n, WCon{Few.b0(a), WCon{Few.b1(a), WCon{Few.b2(a), WCon{False{}, WCon{Few.b0(b), WCon{Few.b1(b), WCon{Few.b2(b), WCon{False{}, t}}}}}}}}, WCon{Few.b0(b), WCon{Few.b1(b), WCon{Few.b2(b), WCon{False{}, WCon{Few.b0(c), WCon{Few.b1(c), WCon{Few.b2(c), WCon{False{}, u}}}}}}}}, False{}, False{}), WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, m}}}}}}}}) == WCon{Nine.b0(Few.add(a, b)), WCon{Nine.b1(Few.add(a, b)), WCon{Nine.b2(Few.add(a, b)), WCon{Nine.b3(Few.add(a, b)), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.and(n, Word.adc(n, t, u, False{}, False{}), m)}}}}}}}} : Word(8n+n)}:
  match a b c:
    case Few.c0{} Few.c0{} Few.c0{}:
      {==}
    case Few.c0{} Few.c0{} Few.c1{}:
      {==}
    case Few.c0{} Few.c0{} Few.c2{}:
      {==}
    case Few.c0{} Few.c0{} Few.c3{}:
      {==}
    case Few.c0{} Few.c0{} Few.c4{}:
      {==}
    case Few.c0{} Few.c1{} Few.c0{}:
      {==}
    case Few.c0{} Few.c1{} Few.c1{}:
      {==}
    case Few.c0{} Few.c1{} Few.c2{}:
      {==}
    case Few.c0{} Few.c1{} Few.c3{}:
      {==}
    case Few.c0{} Few.c1{} Few.c4{}:
      {==}
    case Few.c0{} Few.c2{} Few.c0{}:
      {==}
    case Few.c0{} Few.c2{} Few.c1{}:
      {==}
    case Few.c0{} Few.c2{} Few.c2{}:
      {==}
    case Few.c0{} Few.c2{} Few.c3{}:
      {==}
    case Few.c0{} Few.c2{} Few.c4{}:
      {==}
    case Few.c0{} Few.c3{} Few.c0{}:
      {==}
    case Few.c0{} Few.c3{} Few.c1{}:
      {==}
    case Few.c0{} Few.c3{} Few.c2{}:
      {==}
    case Few.c0{} Few.c3{} Few.c3{}:
      {==}
    case Few.c0{} Few.c3{} Few.c4{}:
      {==}
    case Few.c0{} Few.c4{} Few.c0{}:
      {==}
    case Few.c0{} Few.c4{} Few.c1{}:
      {==}
    case Few.c0{} Few.c4{} Few.c2{}:
      {==}
    case Few.c0{} Few.c4{} Few.c3{}:
      {==}
    case Few.c0{} Few.c4{} Few.c4{}:
      {==}
    case Few.c1{} Few.c0{} Few.c0{}:
      {==}
    case Few.c1{} Few.c0{} Few.c1{}:
      {==}
    case Few.c1{} Few.c0{} Few.c2{}:
      {==}
    case Few.c1{} Few.c0{} Few.c3{}:
      {==}
    case Few.c1{} Few.c0{} Few.c4{}:
      {==}
    case Few.c1{} Few.c1{} Few.c0{}:
      {==}
    case Few.c1{} Few.c1{} Few.c1{}:
      {==}
    case Few.c1{} Few.c1{} Few.c2{}:
      {==}
    case Few.c1{} Few.c1{} Few.c3{}:
      {==}
    case Few.c1{} Few.c1{} Few.c4{}:
      {==}
    case Few.c1{} Few.c2{} Few.c0{}:
      {==}
    case Few.c1{} Few.c2{} Few.c1{}:
      {==}
    case Few.c1{} Few.c2{} Few.c2{}:
      {==}
    case Few.c1{} Few.c2{} Few.c3{}:
      {==}
    case Few.c1{} Few.c2{} Few.c4{}:
      {==}
    case Few.c1{} Few.c3{} Few.c0{}:
      {==}
    case Few.c1{} Few.c3{} Few.c1{}:
      {==}
    case Few.c1{} Few.c3{} Few.c2{}:
      {==}
    case Few.c1{} Few.c3{} Few.c3{}:
      {==}
    case Few.c1{} Few.c3{} Few.c4{}:
      {==}
    case Few.c1{} Few.c4{} Few.c0{}:
      {==}
    case Few.c1{} Few.c4{} Few.c1{}:
      {==}
    case Few.c1{} Few.c4{} Few.c2{}:
      {==}
    case Few.c1{} Few.c4{} Few.c3{}:
      {==}
    case Few.c1{} Few.c4{} Few.c4{}:
      {==}
    case Few.c2{} Few.c0{} Few.c0{}:
      {==}
    case Few.c2{} Few.c0{} Few.c1{}:
      {==}
    case Few.c2{} Few.c0{} Few.c2{}:
      {==}
    case Few.c2{} Few.c0{} Few.c3{}:
      {==}
    case Few.c2{} Few.c0{} Few.c4{}:
      {==}
    case Few.c2{} Few.c1{} Few.c0{}:
      {==}
    case Few.c2{} Few.c1{} Few.c1{}:
      {==}
    case Few.c2{} Few.c1{} Few.c2{}:
      {==}
    case Few.c2{} Few.c1{} Few.c3{}:
      {==}
    case Few.c2{} Few.c1{} Few.c4{}:
      {==}
    case Few.c2{} Few.c2{} Few.c0{}:
      {==}
    case Few.c2{} Few.c2{} Few.c1{}:
      {==}
    case Few.c2{} Few.c2{} Few.c2{}:
      {==}
    case Few.c2{} Few.c2{} Few.c3{}:
      {==}
    case Few.c2{} Few.c2{} Few.c4{}:
      {==}
    case Few.c2{} Few.c3{} Few.c0{}:
      {==}
    case Few.c2{} Few.c3{} Few.c1{}:
      {==}
    case Few.c2{} Few.c3{} Few.c2{}:
      {==}
    case Few.c2{} Few.c3{} Few.c3{}:
      {==}
    case Few.c2{} Few.c3{} Few.c4{}:
      {==}
    case Few.c2{} Few.c4{} Few.c0{}:
      {==}
    case Few.c2{} Few.c4{} Few.c1{}:
      {==}
    case Few.c2{} Few.c4{} Few.c2{}:
      {==}
    case Few.c2{} Few.c4{} Few.c3{}:
      {==}
    case Few.c2{} Few.c4{} Few.c4{}:
      {==}
    case Few.c3{} Few.c0{} Few.c0{}:
      {==}
    case Few.c3{} Few.c0{} Few.c1{}:
      {==}
    case Few.c3{} Few.c0{} Few.c2{}:
      {==}
    case Few.c3{} Few.c0{} Few.c3{}:
      {==}
    case Few.c3{} Few.c0{} Few.c4{}:
      {==}
    case Few.c3{} Few.c1{} Few.c0{}:
      {==}
    case Few.c3{} Few.c1{} Few.c1{}:
      {==}
    case Few.c3{} Few.c1{} Few.c2{}:
      {==}
    case Few.c3{} Few.c1{} Few.c3{}:
      {==}
    case Few.c3{} Few.c1{} Few.c4{}:
      {==}
    case Few.c3{} Few.c2{} Few.c0{}:
      {==}
    case Few.c3{} Few.c2{} Few.c1{}:
      {==}
    case Few.c3{} Few.c2{} Few.c2{}:
      {==}
    case Few.c3{} Few.c2{} Few.c3{}:
      {==}
    case Few.c3{} Few.c2{} Few.c4{}:
      {==}
    case Few.c3{} Few.c3{} Few.c0{}:
      {==}
    case Few.c3{} Few.c3{} Few.c1{}:
      {==}
    case Few.c3{} Few.c3{} Few.c2{}:
      {==}
    case Few.c3{} Few.c3{} Few.c3{}:
      {==}
    case Few.c3{} Few.c3{} Few.c4{}:
      {==}
    case Few.c3{} Few.c4{} Few.c0{}:
      {==}
    case Few.c3{} Few.c4{} Few.c1{}:
      {==}
    case Few.c3{} Few.c4{} Few.c2{}:
      {==}
    case Few.c3{} Few.c4{} Few.c3{}:
      {==}
    case Few.c3{} Few.c4{} Few.c4{}:
      {==}
    case Few.c4{} Few.c0{} Few.c0{}:
      {==}
    case Few.c4{} Few.c0{} Few.c1{}:
      {==}
    case Few.c4{} Few.c0{} Few.c2{}:
      {==}
    case Few.c4{} Few.c0{} Few.c3{}:
      {==}
    case Few.c4{} Few.c0{} Few.c4{}:
      {==}
    case Few.c4{} Few.c1{} Few.c0{}:
      {==}
    case Few.c4{} Few.c1{} Few.c1{}:
      {==}
    case Few.c4{} Few.c1{} Few.c2{}:
      {==}
    case Few.c4{} Few.c1{} Few.c3{}:
      {==}
    case Few.c4{} Few.c1{} Few.c4{}:
      {==}
    case Few.c4{} Few.c2{} Few.c0{}:
      {==}
    case Few.c4{} Few.c2{} Few.c1{}:
      {==}
    case Few.c4{} Few.c2{} Few.c2{}:
      {==}
    case Few.c4{} Few.c2{} Few.c3{}:
      {==}
    case Few.c4{} Few.c2{} Few.c4{}:
      {==}
    case Few.c4{} Few.c3{} Few.c0{}:
      {==}
    case Few.c4{} Few.c3{} Few.c1{}:
      {==}
    case Few.c4{} Few.c3{} Few.c2{}:
      {==}
    case Few.c4{} Few.c3{} Few.c3{}:
      {==}
    case Few.c4{} Few.c3{} Few.c4{}:
      {==}
    case Few.c4{} Few.c4{} Few.c0{}:
      {==}
    case Few.c4{} Few.c4{} Few.c1{}:
      {==}
    case Few.c4{} Few.c4{} Few.c2{}:
      {==}
    case Few.c4{} Few.c4{} Few.c3{}:
      {==}
    case Few.c4{} Few.c4{} Few.c4{}:
      {==}

# Each step, on the word
# ----------------------

def a.ok(k: Nat, w: Word(Quads(k))) -> {Word.adc(Quads(k), w, Word.and(Quads(k), Shr(Quads(k), w), M5(k)), True{}, True{}) == Twos(k, w) : Word(Quads(k))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a, WCon{+b, WCon{+c, WCon{+d, +t}}}}:
      +u = Word.and(Quads(p), Shr(Quads(p), t), M5(p))
      Equal.trans(Word(4n+Quads(p)), Word.adc(4n+Quads(p), WCon{a, WCon{b, WCon{c, WCon{d, t}}}}, WCon{Bool.and(b, True{}), WCon{Bool.and(c, False{}), WCon{Bool.and(d, True{}), WCon{Bool.and(Hd(Quads(p), t), False{}), u}}}}, True{}, True{}), WCon{Bool.xor(a, b), WCon{Bool.and(a, b), WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Word.adc(Quads(p), t, u, True{}, True{})}}}}, WCon{Bool.xor(a, b), WCon{Bool.and(a, b), WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Twos(p, t)}}}},
        a.step(a, b, c, d, Hd(Quads(p), t), Quads(p), t, u),
        W.con.eq(3n+Quads(p), Bool.xor(a, b), WCon{Bool.and(a, b), WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Word.adc(Quads(p), t, u, True{}, True{})}}}, WCon{Bool.and(a, b), WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Twos(p, t)}}}, W.con.eq(2n+Quads(p), Bool.and(a, b), WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Word.adc(Quads(p), t, u, True{}, True{})}}, WCon{Bool.xor(c, d), WCon{Bool.and(c, d), Twos(p, t)}}, W.con.eq(1n+Quads(p), Bool.xor(c, d), WCon{Bool.and(c, d), Word.adc(Quads(p), t, u, True{}, True{})}, WCon{Bool.and(c, d), Twos(p, t)}, W.con.eq(Quads(p), Bool.and(c, d), Word.adc(Quads(p), t, u, True{}, True{}), Twos(p, t), a.ok(p, t))))))

def b.ok(k: Nat, w: Word(Quads(k))) ->
  {Word.adc(Quads(k), Word.and(Quads(k), Twos(k, w), M3(k)), Word.and(Quads(k), Shr(Quads(k), Shr(Quads(k), Twos(k, w))), M3(k)), False{}, False{}) == Quad(k, Fours(k, w)) : Word(Quads(k))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a, WCon{+b, WCon{+c, WCon{+d, +t}}}}:
      +a2 = Twos(p, t)
      +t2 = Word.and(Quads(p), a2, M3(p))
      +u2 = Word.and(Quads(p), Shr(Quads(p), Shr(Quads(p), a2)), M3(p))
      Equal.trans(Word(4n+Quads(p)), Word.adc(4n+Quads(p), WCon{Bool.and(Bool.xor(a, b), True{}), WCon{Bool.and(Bool.and(a, b), True{}), WCon{Bool.and(Bool.xor(c, d), False{}), WCon{Bool.and(Bool.and(c, d), False{}), t2}}}}, WCon{Bool.and(Bool.xor(c, d), True{}), WCon{Bool.and(Bool.and(c, d), True{}), WCon{Bool.and(Hd(Quads(p), a2), False{}), WCon{Bool.and(Hd(Quads(p), Shr(Quads(p), a2)), False{}), u2}}}}, False{}, False{}), WCon{Few.b0(Few.of(a, b, c, d)), WCon{Few.b1(Few.of(a, b, c, d)), WCon{Few.b2(Few.of(a, b, c, d)), WCon{False{}, Word.adc(Quads(p), t2, u2, False{}, False{})}}}}, WCon{Few.b0(Few.of(a, b, c, d)), WCon{Few.b1(Few.of(a, b, c, d)), WCon{Few.b2(Few.of(a, b, c, d)), WCon{False{}, Quad(p, Fours(p, t))}}}},
        b.step(a, b, c, d, Hd(Quads(p), a2), Hd(Quads(p), Shr(Quads(p), a2)), Quads(p), t2, u2),
        W.con.eq(3n+Quads(p), Few.b0(Few.of(a, b, c, d)), WCon{Few.b1(Few.of(a, b, c, d)), WCon{Few.b2(Few.of(a, b, c, d)), WCon{False{}, Word.adc(Quads(p), t2, u2, False{}, False{})}}}, WCon{Few.b1(Few.of(a, b, c, d)), WCon{Few.b2(Few.of(a, b, c, d)), WCon{False{}, Quad(p, Fours(p, t))}}}, W.con.eq(2n+Quads(p), Few.b1(Few.of(a, b, c, d)), WCon{Few.b2(Few.of(a, b, c, d)), WCon{False{}, Word.adc(Quads(p), t2, u2, False{}, False{})}}, WCon{Few.b2(Few.of(a, b, c, d)), WCon{False{}, Quad(p, Fours(p, t))}}, W.con.eq(1n+Quads(p), Few.b2(Few.of(a, b, c, d)), WCon{False{}, Word.adc(Quads(p), t2, u2, False{}, False{})}, WCon{False{}, Quad(p, Fours(p, t))}, W.con.eq(Quads(p), False{}, Word.adc(Quads(p), t2, u2, False{}, False{}), Quad(p, Fours(p, t)), b.ok(p, t))))))

def Next(k: Nat, cs: List<&2, Few>) -> Few:
  match k:
    case 0n:
      Few.c0{}
    case 1n+_:
      First(cs)

# a shift by 4 bits
def shifted(k: Nat, +cs: List<&2, Few>) -> {Shr(8n+Bytes(k), Shr(8n+Bytes(k), Shr(8n+Bytes(k), Shr(8n+Bytes(k), WCon{Few.b0(First(cs)), WCon{Few.b1(First(cs)), WCon{Few.b2(First(cs)), WCon{False{}, WCon{Few.b0(First(Rest(cs))), WCon{Few.b1(First(Rest(cs))), WCon{Few.b2(First(Rest(cs))), WCon{False{}, Pairs(k, Rest(Rest(cs)))}}}}}}}})))) == WCon{Few.b0(First(Rest(cs))), WCon{Few.b1(First(Rest(cs))), WCon{Few.b2(First(Rest(cs))), WCon{False{}, WCon{Few.b0(Next(k, Rest(Rest(cs)))), WCon{Few.b1(Next(k, Rest(Rest(cs)))), WCon{Few.b2(Next(k, Rest(Rest(cs)))), WCon{False{}, Shr(Bytes(k), Shr(Bytes(k), Shr(Bytes(k), Shr(Bytes(k), Pairs(k, Rest(Rest(cs)))))))}}}}}}}} : Word(8n+Bytes(k))}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def c.ok(k: Nat, +cs: List<&2, Few>) -> {Word.and(Bytes(k), Word.adc(Bytes(k), Pairs(k, cs), Shr(Bytes(k), Shr(Bytes(k), Shr(Bytes(k), Shr(Bytes(k), Pairs(k, cs))))), False{}, False{}), MF(k)) == Eights(k, cs) : Word(Bytes(k))}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +t = Pairs(p, Rest(Rest(cs)))
      +u = Shr(Bytes(p), Shr(Bytes(p), Shr(Bytes(p), Shr(Bytes(p), t))))
      +c = Next(p, Rest(Rest(cs)))
      +e = Word.and(Bytes(p), Word.adc(Bytes(p), t, u, False{}, False{}), MF(p))
      +x = {WCon{Few.b0(First(cs)), WCon{Few.b1(First(cs)), WCon{Few.b2(First(cs)), WCon{False{}, WCon{Few.b0(First(Rest(cs))), WCon{Few.b1(First(Rest(cs))), WCon{Few.b2(First(Rest(cs))), WCon{False{}, t}}}}}}}} : Word(8n+Bytes(p))}
      +y = {WCon{Few.b0(First(Rest(cs))), WCon{Few.b1(First(Rest(cs))), WCon{Few.b2(First(Rest(cs))), WCon{False{}, WCon{Few.b0(c), WCon{Few.b1(c), WCon{Few.b2(c), WCon{False{}, u}}}}}}}} : Word(8n+Bytes(p))}
      +z = {WCon{Nine.b0(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b1(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}}}}}}} : Word(8n+Bytes(p))}
      %Equal.sym(Word(8n+Bytes(p)), Shr(8n+Bytes(p), Shr(8n+Bytes(p), Shr(8n+Bytes(p), Shr(8n+Bytes(p), x)))), y, shifted(p, cs)) : {Word.and(8n+Bytes(p), Word.adc(8n+Bytes(p), x, _, False{}, False{}), WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, MF(p)}}}}}}}}) == z : Word(8n+Bytes(p))}
      Equal.trans(Word(8n+Bytes(p)), Word.and(8n+Bytes(p), Word.adc(8n+Bytes(p), x, y, False{}, False{}), WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, MF(p)}}}}}}}}), WCon{Nine.b0(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b1(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, e}}}}}}}}, z,
        c.step(First(cs), First(Rest(cs)), c, Bytes(p), t, u, MF(p)),
        W.con.eq(7n+Bytes(p), Nine.b0(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b1(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, e}}}}}}}, WCon{Nine.b1(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}}}}}}, W.con.eq(6n+Bytes(p), Nine.b1(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, e}}}}}}, WCon{Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}}}}}, W.con.eq(5n+Bytes(p), Nine.b2(Few.add(First(cs), First(Rest(cs)))), WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, e}}}}}, WCon{Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}}}}, W.con.eq(4n+Bytes(p), Nine.b3(Few.add(First(cs), First(Rest(cs)))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, e}}}}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}}}, W.con.eq(3n+Bytes(p), False{}, WCon{False{}, WCon{False{}, WCon{False{}, e}}}, WCon{False{}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}}, W.con.eq(2n+Bytes(p), False{}, WCon{False{}, WCon{False{}, e}}, WCon{False{}, WCon{False{}, Eights(p, Rest(Rest(cs)))}}, W.con.eq(1n+Bytes(p), False{}, WCon{False{}, e}, WCon{False{}, Eights(p, Rest(Rest(cs)))}, W.con.eq(Bytes(p), False{}, e, Eights(p, Rest(Rest(cs))), c.ok(p, Rest(Rest(cs))))))))))))

# Their sum
# ---------

def ones.sum(k: Nat, w: Word(Quads(k))) -> {Ones(Quads(k), w) == Sum(k, Fours(k, w)) : Nat}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, +t}}}}:
      ones.sum(p, t)
    case 1n+p WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 1n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 1n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 2n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 1n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 2n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 2n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 3n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 1n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 2n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 2n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 3n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 2n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 3n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 3n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))
    case 1n+p WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, +t}}}}:
      Equal.cong(Nat, Nat, x => 4n+x, Ones(Quads(p), t), Sum(p, Fours(p, t)), ones.sum(p, t))

def add.nat(a: Few, b: Few) -> {Nine.nat(Few.add(a, b)) == Nat.add(Few.nat(a), Few.nat(b)) : Nat}:
  match a b:
    case Few.c0{} Few.c0{}:
      {==}
    case Few.c0{} Few.c1{}:
      {==}
    case Few.c0{} Few.c2{}:
      {==}
    case Few.c0{} Few.c3{}:
      {==}
    case Few.c0{} Few.c4{}:
      {==}
    case Few.c1{} Few.c0{}:
      {==}
    case Few.c1{} Few.c1{}:
      {==}
    case Few.c1{} Few.c2{}:
      {==}
    case Few.c1{} Few.c3{}:
      {==}
    case Few.c1{} Few.c4{}:
      {==}
    case Few.c2{} Few.c0{}:
      {==}
    case Few.c2{} Few.c1{}:
      {==}
    case Few.c2{} Few.c2{}:
      {==}
    case Few.c2{} Few.c3{}:
      {==}
    case Few.c2{} Few.c4{}:
      {==}
    case Few.c3{} Few.c0{}:
      {==}
    case Few.c3{} Few.c1{}:
      {==}
    case Few.c3{} Few.c2{}:
      {==}
    case Few.c3{} Few.c3{}:
      {==}
    case Few.c3{} Few.c4{}:
      {==}
    case Few.c4{} Few.c0{}:
      {==}
    case Few.c4{} Few.c1{}:
      {==}
    case Few.c4{} Few.c2{}:
      {==}
    case Few.c4{} Few.c3{}:
      {==}
    case Few.c4{} Few.c4{}:
      {==}

# half of the 8 bits, twice
def Sums(k: Nat, +cs: List<&2, Few>) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Nine.nat(Few.add(First(cs), First(Rest(cs)))), Sums(p, Rest(Rest(cs))))

def Two(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      2n+Two(p)

def sums(k: Nat, +cs: List<&2, Few>) -> {Sums(k, cs) == Sum(Two(k), cs) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +a = First(cs)
      +b = First(Rest(cs))
      +r = Rest(Rest(cs))
      %Equal.sym(Nat, Nine.nat(Few.add(a, b)), Nat.add(Few.nat(a), Few.nat(b)), add.nat(a, b)) : {Nat.add(_, Sums(p, r)) == Nat.add(Few.nat(a), Nat.add(Few.nat(b), Sum(Two(p), r))) : Nat}
      %sums(p, r) : {Nat.add(Nat.add(Few.nat(a), Few.nat(b)), Sums(p, r)) == Nat.add(Few.nat(a), Nat.add(Few.nat(b), _)) : Nat}
      K.add.assoc(Few.nat(a), Few.nat(b), Sums(p, r))

# The product, 8 bits at a time
# -----------------------------

def Up(+n: Nat, k: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      Up(n, p, Word.shl(n, w))

def mul.cat(+n: Nat, p: Nat, +q: Nat, x: Word(p), +y: Word(q), +b: Word(n), +acc: Word(n)) ->
  {Word.mul.go(n, Nat.add(p, q), W.cat(p, q, x, y), b, acc) == Word.mul.go(n, q, y, Up(n, p, b), Word.mul.go(n, p, x, b, acc)) : Word(n)}:
  match p x:
    case 0n WNil{}:
      {==}
    case 1n+p2 WCon{False{}, t}:
      mul.cat(n, p2, q, t, y, Word.shl(n, b), acc)
    case 1n+p2 WCon{True{}, t}:
      mul.cat(n, p2, q, t, y, Word.shl(n, b), Word.add(n, acc, b))

def put.low(n: Nat, +m: Nat, +b: Word(m)) -> {Word.shl.put(Nat.add(n, m), False{}, W.cat(n, m, Word.zero(n), b)) == W.cat(n, m, Word.zero(n), Word.shl.put(m, False{}, b)) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      W.con.eq(Nat.add(p, m), False{}, Word.shl.put(Nat.add(p, m), False{}, W.cat(p, m, Word.zero(p), b)), W.cat(p, m, Word.zero(p), Word.shl.put(m, False{}, b)), put.low(p, m, b))

def shl.low(+n: Nat, +m: Nat, +b: Word(m)) -> {Word.shl(Nat.add(n, m), W.cat(n, m, Word.zero(n), b)) == W.cat(n, m, Word.zero(n), Word.shl(m, b)) : Word(Nat.add(n, m))}:
  +w = Nat.add(n, m)
  +x = W.cat(n, m, Word.zero(n), b)
  %Equal.sym(Word(w), Word.shl(w, x), Word.shl.put(w, False{}, x), Q.shl.put(w, x)) : {_ == W.cat(n, m, Word.zero(n), Word.shl(m, b)) : Word(w)}
  %Equal.sym(Word(m), Word.shl(m, b), Word.shl.put(m, False{}, b), Q.shl.put(m, b)) : {Word.shl.put(w, False{}, x) == W.cat(n, m, Word.zero(n), _) : Word(w)}
  put.low(n, m, b)

def add.low(+n: Nat, +m: Nat, +x: Word(n), +y: Word(m), +b: Word(m)) -> {Word.add(Nat.add(n, m), W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b)) == W.cat(n, m, x, Word.add(m, y, b)) : Word(Nat.add(n, m))}:
  +w = Nat.add(n, m)
  %Equal.sym(Word(w), Word.adc(w, W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b), False{}, False{}), W.cat(n, m, Word.adc(n, x, Word.zero(n), False{}, False{}), Word.adc(m, y, b, False{}, W.out(n, x, Word.zero(n), False{}, False{}))),
    W.adc.cat(n, m, x, Word.zero(n), y, b, False{}, False{})) : {_ == W.cat(n, m, x, Word.add(m, y, b)) : Word(w)}
  %Equal.sym(Word(n), Word.adc(n, x, Word.zero(n), False{}, False{}), x, W.adc.zero(n, x)) : {W.cat(n, m, _, Word.adc(m, y, b, False{}, W.out(n, x, Word.zero(n), False{}, False{}))) == W.cat(n, m, x, Word.add(m, y, b)) : Word(w)}
  %Equal.sym(Bool, W.out(n, x, Word.zero(n), False{}, False{}), False{}, W.out.zero(n, x)) : {W.cat(n, m, x, Word.adc(m, y, b, False{}, _)) == W.cat(n, m, x, Word.add(m, y, b)) : Word(w)}
  {==}

# the low bits stay when the other number has none there
def hop(+n: Nat, +m: Nat, k: Nat, z: Word(k), +x: Word(n), +y: Word(m), +b: Word(m)) ->
  {Word.mul.go(Nat.add(n, m), k, z, W.cat(n, m, Word.zero(n), b), W.cat(n, m, x, y)) == W.cat(n, m, x, Word.mul.go(m, k, z, b, y)) : Word(Nat.add(n, m))}:
  match k z:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Word(Nat.add(n, m)), Word.shl(Nat.add(n, m), W.cat(n, m, Word.zero(n), b)), W.cat(n, m, Word.zero(n), Word.shl(m, b)), shl.low(n, m, b)) :
        {Word.mul.go(Nat.add(n, m), p, t, _, W.cat(n, m, x, y)) == W.cat(n, m, x, Word.mul.go(m, p, t, Word.shl(m, b), y)) : Word(Nat.add(n, m))}
      hop(n, m, p, t, x, y, Word.shl(m, b))
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(Nat.add(n, m)), Word.shl(Nat.add(n, m), W.cat(n, m, Word.zero(n), b)), W.cat(n, m, Word.zero(n), Word.shl(m, b)), shl.low(n, m, b)) :
        {Word.mul.go(Nat.add(n, m), p, t, _, Word.add(Nat.add(n, m), W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b))) == W.cat(n, m, x, Word.mul.go(m, p, t, Word.shl(m, b), Word.add(m, y, b))) : Word(Nat.add(n, m))}
      %Equal.sym(Word(Nat.add(n, m)), Word.add(Nat.add(n, m), W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b)), W.cat(n, m, x, Word.add(m, y, b)), add.low(n, m, x, y, b)) :
        {Word.mul.go(Nat.add(n, m), p, t, W.cat(n, m, Word.zero(n), Word.shl(m, b)), _) == W.cat(n, m, x, Word.mul.go(m, p, t, Word.shl(m, b), Word.add(m, y, b))) : Word(Nat.add(n, m))}
      hop(n, m, p, t, x, Word.add(m, y, b), Word.shl(m, b))

def Byte(+c: Nine) -> Word(8n):
  WCon{Nine.b0(c), WCon{Nine.b1(c), WCon{Nine.b2(c), WCon{Nine.b3(c), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}

def Ml() -> Word(32n):
  H.bits(16843009)

def V(+n: Nat) -> Word(8n):
  N.from(8n, n)

def C2(+x: Word(8n)) -> Word(16n):
  W.cat(8n, 8n, x, x)

def C3(+x: Word(8n)) -> Word(24n):
  W.cat(8n, 16n, x, C2(x))

def Out(w: Word(32n)) -> Nat:
  U32.to_nat(U32.shrn(U32{w}, 24n))

def s1(a: Nine) -> {Word.mul.go(32n, 8n, Byte(a), Ml(), Word.zero(32n)) == W.cat(8n, 24n, V(Nine.nat(a)), C3(V(Nine.nat(a)))) : Word(32n)}:
  match a:
    case Nine.c0{}:
      {==}
    case Nine.c1{}:
      {==}
    case Nine.c2{}:
      {==}
    case Nine.c3{}:
      {==}
    case Nine.c4{}:
      {==}
    case Nine.c5{}:
      {==}
    case Nine.c6{}:
      {==}
    case Nine.c7{}:
      {==}
    case Nine.c8{}:
      {==}

def s2(s: Nat, c: Nine, h: {Nat.is_le(s, 8n) == True{} : Bool}) ->
  {Word.mul.go(24n, 8n, Byte(c), C3(V(1n)), C3(V(s))) == C3(V(Nat.add(s, Nine.nat(c)))) : Word(24n)}:
  match s c:
    case 0n Nine.c0{}:
      {==}
    case 0n Nine.c1{}:
      {==}
    case 0n Nine.c2{}:
      {==}
    case 0n Nine.c3{}:
      {==}
    case 0n Nine.c4{}:
      {==}
    case 0n Nine.c5{}:
      {==}
    case 0n Nine.c6{}:
      {==}
    case 0n Nine.c7{}:
      {==}
    case 0n Nine.c8{}:
      {==}
    case 1n Nine.c0{}:
      {==}
    case 1n Nine.c1{}:
      {==}
    case 1n Nine.c2{}:
      {==}
    case 1n Nine.c3{}:
      {==}
    case 1n Nine.c4{}:
      {==}
    case 1n Nine.c5{}:
      {==}
    case 1n Nine.c6{}:
      {==}
    case 1n Nine.c7{}:
      {==}
    case 1n Nine.c8{}:
      {==}
    case 2n Nine.c0{}:
      {==}
    case 2n Nine.c1{}:
      {==}
    case 2n Nine.c2{}:
      {==}
    case 2n Nine.c3{}:
      {==}
    case 2n Nine.c4{}:
      {==}
    case 2n Nine.c5{}:
      {==}
    case 2n Nine.c6{}:
      {==}
    case 2n Nine.c7{}:
      {==}
    case 2n Nine.c8{}:
      {==}
    case 3n Nine.c0{}:
      {==}
    case 3n Nine.c1{}:
      {==}
    case 3n Nine.c2{}:
      {==}
    case 3n Nine.c3{}:
      {==}
    case 3n Nine.c4{}:
      {==}
    case 3n Nine.c5{}:
      {==}
    case 3n Nine.c6{}:
      {==}
    case 3n Nine.c7{}:
      {==}
    case 3n Nine.c8{}:
      {==}
    case 4n Nine.c0{}:
      {==}
    case 4n Nine.c1{}:
      {==}
    case 4n Nine.c2{}:
      {==}
    case 4n Nine.c3{}:
      {==}
    case 4n Nine.c4{}:
      {==}
    case 4n Nine.c5{}:
      {==}
    case 4n Nine.c6{}:
      {==}
    case 4n Nine.c7{}:
      {==}
    case 4n Nine.c8{}:
      {==}
    case 5n Nine.c0{}:
      {==}
    case 5n Nine.c1{}:
      {==}
    case 5n Nine.c2{}:
      {==}
    case 5n Nine.c3{}:
      {==}
    case 5n Nine.c4{}:
      {==}
    case 5n Nine.c5{}:
      {==}
    case 5n Nine.c6{}:
      {==}
    case 5n Nine.c7{}:
      {==}
    case 5n Nine.c8{}:
      {==}
    case 6n Nine.c0{}:
      {==}
    case 6n Nine.c1{}:
      {==}
    case 6n Nine.c2{}:
      {==}
    case 6n Nine.c3{}:
      {==}
    case 6n Nine.c4{}:
      {==}
    case 6n Nine.c5{}:
      {==}
    case 6n Nine.c6{}:
      {==}
    case 6n Nine.c7{}:
      {==}
    case 6n Nine.c8{}:
      {==}
    case 7n Nine.c0{}:
      {==}
    case 7n Nine.c1{}:
      {==}
    case 7n Nine.c2{}:
      {==}
    case 7n Nine.c3{}:
      {==}
    case 7n Nine.c4{}:
      {==}
    case 7n Nine.c5{}:
      {==}
    case 7n Nine.c6{}:
      {==}
    case 7n Nine.c7{}:
      {==}
    case 7n Nine.c8{}:
      {==}
    case 8n Nine.c0{}:
      {==}
    case 8n Nine.c1{}:
      {==}
    case 8n Nine.c2{}:
      {==}
    case 8n Nine.c3{}:
      {==}
    case 8n Nine.c4{}:
      {==}
    case 8n Nine.c5{}:
      {==}
    case 8n Nine.c6{}:
      {==}
    case 8n Nine.c7{}:
      {==}
    case 8n Nine.c8{}:
      {==}
    case 9n+(+p) +d:
      K.ff({Word.mul.go(24n, 8n, Byte(d), C3(V(1n)), C3(V(9n+p))) == C3(V(Nat.add(9n+p, Nine.nat(d)))) : Word(24n)}, h)

def s3(s: Nat, c: Nine, h: {Nat.is_le(s, 16n) == True{} : Bool}) ->
  {Word.mul.go(16n, 8n, Byte(c), C2(V(1n)), C2(V(s))) == C2(V(Nat.add(s, Nine.nat(c)))) : Word(16n)}:
  match s c:
    case 0n Nine.c0{}:
      {==}
    case 0n Nine.c1{}:
      {==}
    case 0n Nine.c2{}:
      {==}
    case 0n Nine.c3{}:
      {==}
    case 0n Nine.c4{}:
      {==}
    case 0n Nine.c5{}:
      {==}
    case 0n Nine.c6{}:
      {==}
    case 0n Nine.c7{}:
      {==}
    case 0n Nine.c8{}:
      {==}
    case 1n Nine.c0{}:
      {==}
    case 1n Nine.c1{}:
      {==}
    case 1n Nine.c2{}:
      {==}
    case 1n Nine.c3{}:
      {==}
    case 1n Nine.c4{}:
      {==}
    case 1n Nine.c5{}:
      {==}
    case 1n Nine.c6{}:
      {==}
    case 1n Nine.c7{}:
      {==}
    case 1n Nine.c8{}:
      {==}
    case 2n Nine.c0{}:
      {==}
    case 2n Nine.c1{}:
      {==}
    case 2n Nine.c2{}:
      {==}
    case 2n Nine.c3{}:
      {==}
    case 2n Nine.c4{}:
      {==}
    case 2n Nine.c5{}:
      {==}
    case 2n Nine.c6{}:
      {==}
    case 2n Nine.c7{}:
      {==}
    case 2n Nine.c8{}:
      {==}
    case 3n Nine.c0{}:
      {==}
    case 3n Nine.c1{}:
      {==}
    case 3n Nine.c2{}:
      {==}
    case 3n Nine.c3{}:
      {==}
    case 3n Nine.c4{}:
      {==}
    case 3n Nine.c5{}:
      {==}
    case 3n Nine.c6{}:
      {==}
    case 3n Nine.c7{}:
      {==}
    case 3n Nine.c8{}:
      {==}
    case 4n Nine.c0{}:
      {==}
    case 4n Nine.c1{}:
      {==}
    case 4n Nine.c2{}:
      {==}
    case 4n Nine.c3{}:
      {==}
    case 4n Nine.c4{}:
      {==}
    case 4n Nine.c5{}:
      {==}
    case 4n Nine.c6{}:
      {==}
    case 4n Nine.c7{}:
      {==}
    case 4n Nine.c8{}:
      {==}
    case 5n Nine.c0{}:
      {==}
    case 5n Nine.c1{}:
      {==}
    case 5n Nine.c2{}:
      {==}
    case 5n Nine.c3{}:
      {==}
    case 5n Nine.c4{}:
      {==}
    case 5n Nine.c5{}:
      {==}
    case 5n Nine.c6{}:
      {==}
    case 5n Nine.c7{}:
      {==}
    case 5n Nine.c8{}:
      {==}
    case 6n Nine.c0{}:
      {==}
    case 6n Nine.c1{}:
      {==}
    case 6n Nine.c2{}:
      {==}
    case 6n Nine.c3{}:
      {==}
    case 6n Nine.c4{}:
      {==}
    case 6n Nine.c5{}:
      {==}
    case 6n Nine.c6{}:
      {==}
    case 6n Nine.c7{}:
      {==}
    case 6n Nine.c8{}:
      {==}
    case 7n Nine.c0{}:
      {==}
    case 7n Nine.c1{}:
      {==}
    case 7n Nine.c2{}:
      {==}
    case 7n Nine.c3{}:
      {==}
    case 7n Nine.c4{}:
      {==}
    case 7n Nine.c5{}:
      {==}
    case 7n Nine.c6{}:
      {==}
    case 7n Nine.c7{}:
      {==}
    case 7n Nine.c8{}:
      {==}
    case 8n Nine.c0{}:
      {==}
    case 8n Nine.c1{}:
      {==}
    case 8n Nine.c2{}:
      {==}
    case 8n Nine.c3{}:
      {==}
    case 8n Nine.c4{}:
      {==}
    case 8n Nine.c5{}:
      {==}
    case 8n Nine.c6{}:
      {==}
    case 8n Nine.c7{}:
      {==}
    case 8n Nine.c8{}:
      {==}
    case 9n Nine.c0{}:
      {==}
    case 9n Nine.c1{}:
      {==}
    case 9n Nine.c2{}:
      {==}
    case 9n Nine.c3{}:
      {==}
    case 9n Nine.c4{}:
      {==}
    case 9n Nine.c5{}:
      {==}
    case 9n Nine.c6{}:
      {==}
    case 9n Nine.c7{}:
      {==}
    case 9n Nine.c8{}:
      {==}
    case 10n Nine.c0{}:
      {==}
    case 10n Nine.c1{}:
      {==}
    case 10n Nine.c2{}:
      {==}
    case 10n Nine.c3{}:
      {==}
    case 10n Nine.c4{}:
      {==}
    case 10n Nine.c5{}:
      {==}
    case 10n Nine.c6{}:
      {==}
    case 10n Nine.c7{}:
      {==}
    case 10n Nine.c8{}:
      {==}
    case 11n Nine.c0{}:
      {==}
    case 11n Nine.c1{}:
      {==}
    case 11n Nine.c2{}:
      {==}
    case 11n Nine.c3{}:
      {==}
    case 11n Nine.c4{}:
      {==}
    case 11n Nine.c5{}:
      {==}
    case 11n Nine.c6{}:
      {==}
    case 11n Nine.c7{}:
      {==}
    case 11n Nine.c8{}:
      {==}
    case 12n Nine.c0{}:
      {==}
    case 12n Nine.c1{}:
      {==}
    case 12n Nine.c2{}:
      {==}
    case 12n Nine.c3{}:
      {==}
    case 12n Nine.c4{}:
      {==}
    case 12n Nine.c5{}:
      {==}
    case 12n Nine.c6{}:
      {==}
    case 12n Nine.c7{}:
      {==}
    case 12n Nine.c8{}:
      {==}
    case 13n Nine.c0{}:
      {==}
    case 13n Nine.c1{}:
      {==}
    case 13n Nine.c2{}:
      {==}
    case 13n Nine.c3{}:
      {==}
    case 13n Nine.c4{}:
      {==}
    case 13n Nine.c5{}:
      {==}
    case 13n Nine.c6{}:
      {==}
    case 13n Nine.c7{}:
      {==}
    case 13n Nine.c8{}:
      {==}
    case 14n Nine.c0{}:
      {==}
    case 14n Nine.c1{}:
      {==}
    case 14n Nine.c2{}:
      {==}
    case 14n Nine.c3{}:
      {==}
    case 14n Nine.c4{}:
      {==}
    case 14n Nine.c5{}:
      {==}
    case 14n Nine.c6{}:
      {==}
    case 14n Nine.c7{}:
      {==}
    case 14n Nine.c8{}:
      {==}
    case 15n Nine.c0{}:
      {==}
    case 15n Nine.c1{}:
      {==}
    case 15n Nine.c2{}:
      {==}
    case 15n Nine.c3{}:
      {==}
    case 15n Nine.c4{}:
      {==}
    case 15n Nine.c5{}:
      {==}
    case 15n Nine.c6{}:
      {==}
    case 15n Nine.c7{}:
      {==}
    case 15n Nine.c8{}:
      {==}
    case 16n Nine.c0{}:
      {==}
    case 16n Nine.c1{}:
      {==}
    case 16n Nine.c2{}:
      {==}
    case 16n Nine.c3{}:
      {==}
    case 16n Nine.c4{}:
      {==}
    case 16n Nine.c5{}:
      {==}
    case 16n Nine.c6{}:
      {==}
    case 16n Nine.c7{}:
      {==}
    case 16n Nine.c8{}:
      {==}
    case 17n+(+p) +d:
      K.ff({Word.mul.go(16n, 8n, Byte(d), C2(V(1n)), C2(V(17n+p))) == C2(V(Nat.add(17n+p, Nine.nat(d)))) : Word(16n)}, h)

def s4(s: Nat, c: Nine, h: {Nat.is_le(s, 24n) == True{} : Bool}) ->
  {Word.mul.go(8n, 8n, Byte(c), V(1n), V(s)) == V(Nat.add(s, Nine.nat(c))) : Word(8n)}:
  match s c:
    case 0n Nine.c0{}:
      {==}
    case 0n Nine.c1{}:
      {==}
    case 0n Nine.c2{}:
      {==}
    case 0n Nine.c3{}:
      {==}
    case 0n Nine.c4{}:
      {==}
    case 0n Nine.c5{}:
      {==}
    case 0n Nine.c6{}:
      {==}
    case 0n Nine.c7{}:
      {==}
    case 0n Nine.c8{}:
      {==}
    case 1n Nine.c0{}:
      {==}
    case 1n Nine.c1{}:
      {==}
    case 1n Nine.c2{}:
      {==}
    case 1n Nine.c3{}:
      {==}
    case 1n Nine.c4{}:
      {==}
    case 1n Nine.c5{}:
      {==}
    case 1n Nine.c6{}:
      {==}
    case 1n Nine.c7{}:
      {==}
    case 1n Nine.c8{}:
      {==}
    case 2n Nine.c0{}:
      {==}
    case 2n Nine.c1{}:
      {==}
    case 2n Nine.c2{}:
      {==}
    case 2n Nine.c3{}:
      {==}
    case 2n Nine.c4{}:
      {==}
    case 2n Nine.c5{}:
      {==}
    case 2n Nine.c6{}:
      {==}
    case 2n Nine.c7{}:
      {==}
    case 2n Nine.c8{}:
      {==}
    case 3n Nine.c0{}:
      {==}
    case 3n Nine.c1{}:
      {==}
    case 3n Nine.c2{}:
      {==}
    case 3n Nine.c3{}:
      {==}
    case 3n Nine.c4{}:
      {==}
    case 3n Nine.c5{}:
      {==}
    case 3n Nine.c6{}:
      {==}
    case 3n Nine.c7{}:
      {==}
    case 3n Nine.c8{}:
      {==}
    case 4n Nine.c0{}:
      {==}
    case 4n Nine.c1{}:
      {==}
    case 4n Nine.c2{}:
      {==}
    case 4n Nine.c3{}:
      {==}
    case 4n Nine.c4{}:
      {==}
    case 4n Nine.c5{}:
      {==}
    case 4n Nine.c6{}:
      {==}
    case 4n Nine.c7{}:
      {==}
    case 4n Nine.c8{}:
      {==}
    case 5n Nine.c0{}:
      {==}
    case 5n Nine.c1{}:
      {==}
    case 5n Nine.c2{}:
      {==}
    case 5n Nine.c3{}:
      {==}
    case 5n Nine.c4{}:
      {==}
    case 5n Nine.c5{}:
      {==}
    case 5n Nine.c6{}:
      {==}
    case 5n Nine.c7{}:
      {==}
    case 5n Nine.c8{}:
      {==}
    case 6n Nine.c0{}:
      {==}
    case 6n Nine.c1{}:
      {==}
    case 6n Nine.c2{}:
      {==}
    case 6n Nine.c3{}:
      {==}
    case 6n Nine.c4{}:
      {==}
    case 6n Nine.c5{}:
      {==}
    case 6n Nine.c6{}:
      {==}
    case 6n Nine.c7{}:
      {==}
    case 6n Nine.c8{}:
      {==}
    case 7n Nine.c0{}:
      {==}
    case 7n Nine.c1{}:
      {==}
    case 7n Nine.c2{}:
      {==}
    case 7n Nine.c3{}:
      {==}
    case 7n Nine.c4{}:
      {==}
    case 7n Nine.c5{}:
      {==}
    case 7n Nine.c6{}:
      {==}
    case 7n Nine.c7{}:
      {==}
    case 7n Nine.c8{}:
      {==}
    case 8n Nine.c0{}:
      {==}
    case 8n Nine.c1{}:
      {==}
    case 8n Nine.c2{}:
      {==}
    case 8n Nine.c3{}:
      {==}
    case 8n Nine.c4{}:
      {==}
    case 8n Nine.c5{}:
      {==}
    case 8n Nine.c6{}:
      {==}
    case 8n Nine.c7{}:
      {==}
    case 8n Nine.c8{}:
      {==}
    case 9n Nine.c0{}:
      {==}
    case 9n Nine.c1{}:
      {==}
    case 9n Nine.c2{}:
      {==}
    case 9n Nine.c3{}:
      {==}
    case 9n Nine.c4{}:
      {==}
    case 9n Nine.c5{}:
      {==}
    case 9n Nine.c6{}:
      {==}
    case 9n Nine.c7{}:
      {==}
    case 9n Nine.c8{}:
      {==}
    case 10n Nine.c0{}:
      {==}
    case 10n Nine.c1{}:
      {==}
    case 10n Nine.c2{}:
      {==}
    case 10n Nine.c3{}:
      {==}
    case 10n Nine.c4{}:
      {==}
    case 10n Nine.c5{}:
      {==}
    case 10n Nine.c6{}:
      {==}
    case 10n Nine.c7{}:
      {==}
    case 10n Nine.c8{}:
      {==}
    case 11n Nine.c0{}:
      {==}
    case 11n Nine.c1{}:
      {==}
    case 11n Nine.c2{}:
      {==}
    case 11n Nine.c3{}:
      {==}
    case 11n Nine.c4{}:
      {==}
    case 11n Nine.c5{}:
      {==}
    case 11n Nine.c6{}:
      {==}
    case 11n Nine.c7{}:
      {==}
    case 11n Nine.c8{}:
      {==}
    case 12n Nine.c0{}:
      {==}
    case 12n Nine.c1{}:
      {==}
    case 12n Nine.c2{}:
      {==}
    case 12n Nine.c3{}:
      {==}
    case 12n Nine.c4{}:
      {==}
    case 12n Nine.c5{}:
      {==}
    case 12n Nine.c6{}:
      {==}
    case 12n Nine.c7{}:
      {==}
    case 12n Nine.c8{}:
      {==}
    case 13n Nine.c0{}:
      {==}
    case 13n Nine.c1{}:
      {==}
    case 13n Nine.c2{}:
      {==}
    case 13n Nine.c3{}:
      {==}
    case 13n Nine.c4{}:
      {==}
    case 13n Nine.c5{}:
      {==}
    case 13n Nine.c6{}:
      {==}
    case 13n Nine.c7{}:
      {==}
    case 13n Nine.c8{}:
      {==}
    case 14n Nine.c0{}:
      {==}
    case 14n Nine.c1{}:
      {==}
    case 14n Nine.c2{}:
      {==}
    case 14n Nine.c3{}:
      {==}
    case 14n Nine.c4{}:
      {==}
    case 14n Nine.c5{}:
      {==}
    case 14n Nine.c6{}:
      {==}
    case 14n Nine.c7{}:
      {==}
    case 14n Nine.c8{}:
      {==}
    case 15n Nine.c0{}:
      {==}
    case 15n Nine.c1{}:
      {==}
    case 15n Nine.c2{}:
      {==}
    case 15n Nine.c3{}:
      {==}
    case 15n Nine.c4{}:
      {==}
    case 15n Nine.c5{}:
      {==}
    case 15n Nine.c6{}:
      {==}
    case 15n Nine.c7{}:
      {==}
    case 15n Nine.c8{}:
      {==}
    case 16n Nine.c0{}:
      {==}
    case 16n Nine.c1{}:
      {==}
    case 16n Nine.c2{}:
      {==}
    case 16n Nine.c3{}:
      {==}
    case 16n Nine.c4{}:
      {==}
    case 16n Nine.c5{}:
      {==}
    case 16n Nine.c6{}:
      {==}
    case 16n Nine.c7{}:
      {==}
    case 16n Nine.c8{}:
      {==}
    case 17n Nine.c0{}:
      {==}
    case 17n Nine.c1{}:
      {==}
    case 17n Nine.c2{}:
      {==}
    case 17n Nine.c3{}:
      {==}
    case 17n Nine.c4{}:
      {==}
    case 17n Nine.c5{}:
      {==}
    case 17n Nine.c6{}:
      {==}
    case 17n Nine.c7{}:
      {==}
    case 17n Nine.c8{}:
      {==}
    case 18n Nine.c0{}:
      {==}
    case 18n Nine.c1{}:
      {==}
    case 18n Nine.c2{}:
      {==}
    case 18n Nine.c3{}:
      {==}
    case 18n Nine.c4{}:
      {==}
    case 18n Nine.c5{}:
      {==}
    case 18n Nine.c6{}:
      {==}
    case 18n Nine.c7{}:
      {==}
    case 18n Nine.c8{}:
      {==}
    case 19n Nine.c0{}:
      {==}
    case 19n Nine.c1{}:
      {==}
    case 19n Nine.c2{}:
      {==}
    case 19n Nine.c3{}:
      {==}
    case 19n Nine.c4{}:
      {==}
    case 19n Nine.c5{}:
      {==}
    case 19n Nine.c6{}:
      {==}
    case 19n Nine.c7{}:
      {==}
    case 19n Nine.c8{}:
      {==}
    case 20n Nine.c0{}:
      {==}
    case 20n Nine.c1{}:
      {==}
    case 20n Nine.c2{}:
      {==}
    case 20n Nine.c3{}:
      {==}
    case 20n Nine.c4{}:
      {==}
    case 20n Nine.c5{}:
      {==}
    case 20n Nine.c6{}:
      {==}
    case 20n Nine.c7{}:
      {==}
    case 20n Nine.c8{}:
      {==}
    case 21n Nine.c0{}:
      {==}
    case 21n Nine.c1{}:
      {==}
    case 21n Nine.c2{}:
      {==}
    case 21n Nine.c3{}:
      {==}
    case 21n Nine.c4{}:
      {==}
    case 21n Nine.c5{}:
      {==}
    case 21n Nine.c6{}:
      {==}
    case 21n Nine.c7{}:
      {==}
    case 21n Nine.c8{}:
      {==}
    case 22n Nine.c0{}:
      {==}
    case 22n Nine.c1{}:
      {==}
    case 22n Nine.c2{}:
      {==}
    case 22n Nine.c3{}:
      {==}
    case 22n Nine.c4{}:
      {==}
    case 22n Nine.c5{}:
      {==}
    case 22n Nine.c6{}:
      {==}
    case 22n Nine.c7{}:
      {==}
    case 22n Nine.c8{}:
      {==}
    case 23n Nine.c0{}:
      {==}
    case 23n Nine.c1{}:
      {==}
    case 23n Nine.c2{}:
      {==}
    case 23n Nine.c3{}:
      {==}
    case 23n Nine.c4{}:
      {==}
    case 23n Nine.c5{}:
      {==}
    case 23n Nine.c6{}:
      {==}
    case 23n Nine.c7{}:
      {==}
    case 23n Nine.c8{}:
      {==}
    case 24n Nine.c0{}:
      {==}
    case 24n Nine.c1{}:
      {==}
    case 24n Nine.c2{}:
      {==}
    case 24n Nine.c3{}:
      {==}
    case 24n Nine.c4{}:
      {==}
    case 24n Nine.c5{}:
      {==}
    case 24n Nine.c6{}:
      {==}
    case 24n Nine.c7{}:
      {==}
    case 24n Nine.c8{}:
      {==}
    case 25n+(+p) +d:
      K.ff({Word.mul.go(8n, 8n, Byte(d), V(1n), V(25n+p)) == V(Nat.add(25n+p, Nine.nat(d))) : Word(8n)}, h)

def out.top(s: Nat, x: Word(8n), y: Word(8n), z: Word(8n), h: {Nat.is_le(s, 32n) == True{} : Bool}) ->
  {Out(W.cat(8n, 24n, x, W.cat(8n, 16n, y, W.cat(8n, 8n, z, V(s))))) == s : Nat}:
  match s x y z:
    case 0n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 1n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 2n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 3n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 4n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 5n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 6n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 7n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 8n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 9n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 10n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 11n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 12n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 13n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 14n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 15n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 16n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 17n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 18n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 19n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 20n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 21n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 22n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 23n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 24n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 25n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 26n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 27n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 28n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 29n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 30n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 31n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 32n WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}} WCon{+z0, WCon{+z1, WCon{+z2, WCon{+z3, WCon{+z4, WCon{+z5, WCon{+z6, WCon{+z7, WNil{}}}}}}}}}:
      {==}
    case 33n+(+p) +x +y +z:
      K.ff({Out(W.cat(8n, 24n, x, W.cat(8n, 16n, y, W.cat(8n, 8n, z, V(33n+p))))) == 33n+p : Nat}, h)

def le.nine(c: Nine) -> {Nat.is_le(Nine.nat(c), 8n) == True{} : Bool}:
  match c:
    case Nine.c0{}:
      {==}
    case Nine.c1{}:
      {==}
    case Nine.c2{}:
      {==}
    case Nine.c3{}:
      {==}
    case Nine.c4{}:
      {==}
    case Nine.c5{}:
      {==}
    case Nine.c6{}:
      {==}
    case Nine.c7{}:
      {==}
    case Nine.c8{}:
      {==}

def le.more(+a: Nat, +c: Nine, +t: Nat, +h: {Nat.is_le(a, t) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, Nine.nat(c)), Nat.add(8n, t)) == True{} : Bool}:
  %K.add.comm(t, 8n) : {Nat.is_le(Nat.add(a, Nine.nat(c)), _) == True{} : Bool}
  K.le.trans(Nat.add(a, Nine.nat(c)), Nat.add(a, 8n), Nat.add(t, 8n), K.le.mono(a, Nine.nat(c), 8n, le.nine(c)),
    (%K.add.comm(8n, a) : {Nat.is_le(_, Nat.add(t, 8n)) == True{} : Bool}; %K.add.comm(8n, t) : {Nat.is_le(Nat.add(8n, a), _) == True{} : Bool}; h))

def Four(+a: Nine, +b: Nine, +c: Nine, +d: Nine) -> Word(32n):
  W.cat(8n, 24n, Byte(a), W.cat(8n, 16n, Byte(b), W.cat(8n, 8n, Byte(c), Byte(d))))

def p4(+s: Nat, +c: Nine, +d: Nine, +hs: {Nat.is_le(s, 16n) == True{} : Bool}) ->
  {Word.mul.go(16n, 16n, W.cat(8n, 8n, Byte(c), Byte(d)), C2(V(1n)), C2(V(s))) == W.cat(8n, 8n, V(Nat.add(s, Nine.nat(c))), V(Nat.add(Nat.add(s, Nine.nat(c)), Nine.nat(d)))) : Word(16n)}:
  +t = Nat.add(s, Nine.nat(c))
  +want = W.cat(8n, 8n, V(t), V(Nat.add(t, Nine.nat(d))))
  +b8 = W.cat(8n, 8n, Word.zero(8n), V(1n))
  Equal.trans(Word(16n), Word.mul.go(16n, 16n, W.cat(8n, 8n, Byte(c), Byte(d)), C2(V(1n)), C2(V(s))), Word.mul.go(16n, 8n, Byte(d), b8, Word.mul.go(16n, 8n, Byte(c), C2(V(1n)), C2(V(s)))), want,
    mul.cat(16n, 8n, 8n, Byte(c), Byte(d), C2(V(1n)), C2(V(s))),
    (%Equal.sym(Word(16n), Word.mul.go(16n, 8n, Byte(c), C2(V(1n)), C2(V(s))), C2(V(t)), s3(s, c, hs)) : {Word.mul.go(16n, 8n, Byte(d), b8, _) == want : Word(16n)};
     Equal.trans(Word(16n), Word.mul.go(16n, 8n, Byte(d), b8, C2(V(t))), W.cat(8n, 8n, V(t), Word.mul.go(8n, 8n, Byte(d), V(1n), V(t))), want,
       hop(8n, 8n, 8n, Byte(d), V(t), V(t), V(1n)),
       Equal.cong(Word(8n), Word(16n), v => W.cat(8n, 8n, V(t), v), Word.mul.go(8n, 8n, Byte(d), V(1n), V(t)), V(Nat.add(t, Nine.nat(d))), s4(t, d, le.more(s, c, 16n, hs))))))

def p3(+s: Nat, +b: Nine, +c: Nine, +d: Nine, +hs: {Nat.is_le(s, 8n) == True{} : Bool}) ->
  {Word.mul.go(24n, 24n, W.cat(8n, 16n, Byte(b), W.cat(8n, 8n, Byte(c), Byte(d))), C3(V(1n)), C3(V(s))) ==
    W.cat(8n, 16n, V(Nat.add(s, Nine.nat(b))), W.cat(8n, 8n, V(Nat.add(Nat.add(s, Nine.nat(b)), Nine.nat(c))), V(Nat.add(Nat.add(Nat.add(s, Nine.nat(b)), Nine.nat(c)), Nine.nat(d))))) : Word(24n)}:
  +t = Nat.add(s, Nine.nat(b))
  +cd = W.cat(8n, 8n, Byte(c), Byte(d))
  +low = W.cat(8n, 8n, V(Nat.add(t, Nine.nat(c))), V(Nat.add(Nat.add(t, Nine.nat(c)), Nine.nat(d))))
  +want = W.cat(8n, 16n, V(t), low)
  +b8 = W.cat(8n, 16n, Word.zero(8n), C2(V(1n)))
  Equal.trans(Word(24n), Word.mul.go(24n, 24n, W.cat(8n, 16n, Byte(b), cd), C3(V(1n)), C3(V(s))), Word.mul.go(24n, 16n, cd, b8, Word.mul.go(24n, 8n, Byte(b), C3(V(1n)), C3(V(s)))), want,
    mul.cat(24n, 8n, 16n, Byte(b), cd, C3(V(1n)), C3(V(s))),
    (%Equal.sym(Word(24n), Word.mul.go(24n, 8n, Byte(b), C3(V(1n)), C3(V(s))), C3(V(t)), s2(s, b, hs)) : {Word.mul.go(24n, 16n, cd, b8, _) == want : Word(24n)};
     Equal.trans(Word(24n), Word.mul.go(24n, 16n, cd, b8, C3(V(t))), W.cat(8n, 16n, V(t), Word.mul.go(16n, 16n, cd, C2(V(1n)), C2(V(t)))), want,
       hop(8n, 16n, 16n, cd, V(t), C2(V(t)), C2(V(1n))),
       Equal.cong(Word(16n), Word(24n), v => W.cat(8n, 16n, V(t), v), Word.mul.go(16n, 16n, cd, C2(V(1n)), C2(V(t))), low, p4(t, c, d, le.more(s, b, 8n, hs))))))

def product(+a: Nine, +b: Nine, +c: Nine, +d: Nine) ->
  {Out(Word.mul(32n, Four(a, b, c, d), Ml())) == Nat.add(Nine.nat(a), Nat.add(Nine.nat(b), Nat.add(Nine.nat(c), Nat.add(Nine.nat(d), 0n)))) : Nat}:
  +s = Nine.nat(a)
  +t = Nat.add(s, Nine.nat(b))
  +u = Nat.add(t, Nine.nat(c))
  +v = Nat.add(u, Nine.nat(d))
  +bd = W.cat(8n, 16n, Byte(b), W.cat(8n, 8n, Byte(c), Byte(d)))
  +want = Nat.add(s, Nat.add(Nine.nat(b), Nat.add(Nine.nat(c), Nat.add(Nine.nat(d), 0n))))
  +b8 = W.cat(8n, 24n, Word.zero(8n), C3(V(1n)))
  +g1 = Word.mul.go(32n, 8n, Byte(a), Ml(), Word.zero(32n))
  %Equal.sym(Word(32n), Word.mul.go(32n, 32n, Four(a, b, c, d), Ml(), Word.zero(32n)), Word.mul.go(32n, 24n, bd, b8, g1), mul.cat(32n, 8n, 24n, Byte(a), bd, Ml(), Word.zero(32n))) : {Out(_) == want : Nat}
  %Equal.sym(Word(32n), g1, W.cat(8n, 24n, V(s), C3(V(s))), s1(a)) : {Out(Word.mul.go(32n, 24n, bd, b8, _)) == want : Nat}
  %Equal.sym(Word(32n), Word.mul.go(32n, 24n, bd, b8, W.cat(8n, 24n, V(s), C3(V(s)))), W.cat(8n, 24n, V(s), Word.mul.go(24n, 24n, bd, C3(V(1n)), C3(V(s)))), hop(8n, 24n, 24n, bd, V(s), C3(V(s)), C3(V(1n)))) : {Out(_) == want : Nat}
  %Equal.sym(Word(24n), Word.mul.go(24n, 24n, bd, C3(V(1n)), C3(V(s))), W.cat(8n, 16n, V(t), W.cat(8n, 8n, V(u), V(v))), p3(s, b, c, d, le.nine(a))) : {Out(W.cat(8n, 24n, V(s), _)) == want : Nat}
  %Equal.sym(Nat, Out(W.cat(8n, 24n, V(s), W.cat(8n, 16n, V(t), W.cat(8n, 8n, V(u), V(v))))), v, out.top(v, V(s), V(t), V(u), le.more(u, d, 24n, le.more(t, c, 16n, le.more(s, b, 8n, le.nine(a)))))) : {_ == want : Nat}
  %Equal.sym(Nat, Nat.add(Nine.nat(d), 0n), Nine.nat(d), K.add.zero(Nine.nat(d))) : {v == Nat.add(s, Nat.add(Nine.nat(b), Nat.add(Nine.nat(c), _))) : Nat}
  Equal.trans(Nat, v, Nat.add(t, Nat.add(Nine.nat(c), Nine.nat(d))), Nat.add(s, Nat.add(Nine.nat(b), Nat.add(Nine.nat(c), Nine.nat(d)))),
    K.add.assoc(t, Nine.nat(c), Nine.nat(d)),
    K.add.assoc(s, Nine.nat(b), Nat.add(Nine.nat(c), Nine.nat(d))))

# Base's count
# ------------

def Sa(+w: Word(32n)) -> Word(32n):
  Word.adc(32n, w, Word.and(32n, Word.shr(32n, w), H.bits(1431655765)), True{}, True{})

def Sb(+w: Word(32n)) -> Word(32n):
  Word.adc(32n, Word.and(32n, w, H.bits(858993459)), Word.and(32n, Word.shr(32n, Word.shr(32n, w)), H.bits(858993459)), False{}, False{})

def Sc(+w: Word(32n)) -> Word(32n):
  Word.and(32n, Word.adc(32n, w, Word.shr(32n, Word.shr(32n, Word.shr(32n, Word.shr(32n, w)))), False{}, False{}), H.bits(252645135))

def Sd1(+w: Word(32n)) -> Nat:
  Out(Word.mul(32n, w, Ml()))

def sa(+w: Word(32n)) -> {Sa(w) == Twos(8n, w) : Word(32n)}:
  %Equal.sym(Word(32n), Word.shr(32n, w), Shr(32n, w), shr.is(32n, w)) : {Word.adc(32n, w, Word.and(32n, _, H.bits(1431655765)), True{}, True{}) == Twos(8n, w) : Word(32n)}
  a.ok(8n, w)

def sb(+w: Word(32n)) -> {Sb(Twos(8n, w)) == Quad(8n, Fours(8n, w)) : Word(32n)}:
  +v = Twos(8n, w)
  %Equal.sym(Word(32n), Word.shr(32n, v), Shr(32n, v), shr.is(32n, v)) : {Word.adc(32n, Word.and(32n, v, H.bits(858993459)), Word.and(32n, Word.shr(32n, _), H.bits(858993459)), False{}, False{}) == Quad(8n, Fours(8n, w)) : Word(32n)}
  %Equal.sym(Word(32n), Word.shr(32n, Shr(32n, v)), Shr(32n, Shr(32n, v)), shr.is(32n, Shr(32n, v))) : {Word.adc(32n, Word.and(32n, v, H.bits(858993459)), Word.and(32n, _, H.bits(858993459)), False{}, False{}) == Quad(8n, Fours(8n, w)) : Word(32n)}
  b.ok(8n, w)

def sc(+cs: List<&2, Few>) -> {Sc(Pairs(4n, cs)) == Eights(4n, cs) : Word(32n)}:
  +v = Pairs(4n, cs)
  +v1 = Shr(32n, v)
  +v2 = Shr(32n, v1)
  +v3 = Shr(32n, v2)
  +e = Eights(4n, cs)
  %Equal.sym(Word(32n), Word.shr(32n, v), v1, shr.is(32n, v)) : {Word.and(32n, Word.adc(32n, v, Word.shr(32n, Word.shr(32n, Word.shr(32n, _))), False{}, False{}), H.bits(252645135)) == e : Word(32n)}
  %Equal.sym(Word(32n), Word.shr(32n, v1), v2, shr.is(32n, v1)) : {Word.and(32n, Word.adc(32n, v, Word.shr(32n, Word.shr(32n, _)), False{}, False{}), H.bits(252645135)) == e : Word(32n)}
  %Equal.sym(Word(32n), Word.shr(32n, v2), v3, shr.is(32n, v2)) : {Word.and(32n, Word.adc(32n, v, Word.shr(32n, _), False{}, False{}), H.bits(252645135)) == e : Word(32n)}
  %Equal.sym(Word(32n), Word.shr(32n, v3), Shr(32n, v3), shr.is(32n, v3)) : {Word.and(32n, Word.adc(32n, v, _, False{}, False{}), H.bits(252645135)) == e : Word(32n)}
  c.ok(4n, cs)

def sd(+cs: List<&2, Few>) -> {Sd1(Eights(4n, cs)) == Sums(4n, cs) : Nat}:
  +r1 = Rest(Rest(cs))
  +r2 = Rest(Rest(r1))
  +r3 = Rest(Rest(r2))
  product(Few.add(First(cs), First(Rest(cs))), Few.add(First(r1), First(Rest(r1))), Few.add(First(r2), First(Rest(r2))), Few.add(First(r3), First(Rest(r3))))

def popcount.is(w: Word(32n)) -> {U32.popcount(U32{w}) == Sd1(Sc(Sb(Sa(w)))) : Nat}:
  {==}

def popcount.w(+w: Word(32n)) -> {U32.popcount(U32{w}) == Ones(32n, w) : Nat}:
  +cs = Fours(8n, w)
  %Equal.sym(Nat, U32.popcount(U32{w}), Sd1(Sc(Sb(Sa(w)))), popcount.is(w)) : {_ == Ones(32n, w) : Nat}
  %Equal.sym(Word(32n), Sa(w), Twos(8n, w), sa(w)) : {Sd1(Sc(Sb(_))) == Ones(32n, w) : Nat}
  %Equal.sym(Word(32n), Sb(Twos(8n, w)), Pairs(4n, cs), sb(w)) : {Sd1(Sc(_)) == Ones(32n, w) : Nat}
  %Equal.sym(Word(32n), Sc(Pairs(4n, cs)), Eights(4n, cs), sc(cs)) : {Sd1(_) == Ones(32n, w) : Nat}
  %Equal.sym(Nat, Sd1(Eights(4n, cs)), Sums(4n, cs), sd(cs)) : {_ == Ones(32n, w) : Nat}
  %Equal.sym(Nat, Sums(4n, cs), Sum(8n, cs), sums(4n, cs)) : {_ == Ones(32n, w) : Nat}
  Equal.sym(Nat, Ones(32n, w), Sum(8n, cs), ones.sum(8n, w))

# Numbers up to the width
# -----------------------

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def le.twice(+n: Nat) -> {Nat.is_le(2n+n, Nat.double(1n+n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : {Nat.is_le(n, _) == True{} : Bool}
  K.le.add(n, n)

# n bits hold the number n
def wide(n: Nat) -> {N.fits(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      N.fits.le(2n+p, 2n+p, Nat.double(1n+p), le.twice(p), Q.fits.double(1n+p, 1n+p, wide(1n+p)))

def small(+n: Nat, +m: Nat, +h: {Nat.is_le(m, n) == True{} : Bool}) -> {N.fits(n, m) == True{} : Bool}:
  N.fits.le(n, m, n, h, wide(n))

def ones.le(n: Nat, w: Word(n)) -> {Nat.is_le(Ones(n, w), n) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      K.le.succ(Ones(p, t), p, ones.le(p, t))
    case 1n+p WCon{True{}, t}:
      ones.le(p, t)

def ones.zero(m: Nat) -> {Ones(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      ones.zero(p)

def ones.cat(n: Nat, +m: Nat, x: Word(n)) -> {Ones(Nat.add(n, m), W.cat(n, m, x, Word.zero(m))) == Ones(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      ones.zero(m)
    case 1n+p WCon{False{}, t}:
      ones.cat(p, m, t)
    case 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Ones(Nat.add(p, m), W.cat(p, m, t, Word.zero(m))), Ones(p, t), ones.cat(p, m, t))

def popcnt.is(n: Nat, w: Word(n)) -> {In.Int.popcnt(n, w) == N.from(n, Ones(n, w)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Word(p), In.Int.popcnt(p, t), N.from(p, Ones(p, t)), popcnt.is(p, t)) : {Word.shr.pad(p, _) == N.from(1n+p, Ones(p, t)) : Word(1n+p)}
      Q.pad1(Ones(p, t), p, small(p, Ones(p, t), ones.le(p, t)))
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(p), In.Int.popcnt(p, t), N.from(p, Ones(p, t)), popcnt.is(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, _)) == N.from(1n+p, 1n+Ones(p, t)) : Word(1n+p)}
      Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, x), Word.shr.pad(p, N.from(p, Ones(p, t))), N.from(1n+p, Ones(p, t)), Q.pad1(Ones(p, t), p, small(p, Ones(p, t), ones.le(p, t))))

# The count of the low 0 bits
# ---------------------------

def Tz(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{True{}, _}:
      0n
    case 1n+p WCon{False{}, t}:
      1n+Tz(p, t)

def tz.le(n: Nat, w: Word(n)) -> {Nat.is_le(Tz(n, w), n) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+p WCon{False{}, t}:
      tz.le(p, t)

def ctz.is(n: Nat, w: Word(n)) -> {In.Int.ctz(n, w) == N.from(n, Tz(n, w)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Word(p), In.Int.ctz(p, t), N.from(p, Tz(p, t)), ctz.is(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, _)) == N.from(1n+p, 1n+Tz(p, t)) : Word(1n+p)}
      Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, x), Word.shr.pad(p, N.from(p, Tz(p, t))), N.from(1n+p, Tz(p, t)), Q.pad1(Tz(p, t), p, small(p, Tz(p, t), tz.le(p, t))))

# a 1 bit above
def tz.cat(n: Nat, +m: Nat, x: Word(n)) -> {Tz(Nat.add(n, 1n+m), W.cat(n, 1n+m, x, WCon{True{}, Word.zero(m)})) == Tz(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Tz(Nat.add(p, 1n+m), W.cat(p, 1n+m, t, WCon{True{}, Word.zero(m)})), Tz(p, t), tz.cat(p, m, t))

def none.both(n: Nat, w: Word(n)) -> {Ones(n, Word.and(n, Word.not(n, w), w)) == 0n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, t}:
      none.both(p, t)
    case 1n+p WCon{False{}, t}:
      none.both(p, t)

def below(n: Nat, w: Word(n)) -> {Ones(n, Word.and(n, Word.not(n, w), Word.adc(n, w, Word.zero(n), True{}, False{}))) == Tz(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, W.sbc.zero(p, t)) : {Ones(p, Word.and(p, Word.not(p, t), _)) == 0n : Nat}
      none.both(p, t)
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Ones(p, Word.and(p, Word.not(p, t), Word.adc(p, t, Word.zero(p), True{}, False{}))), Tz(p, t), below(p, t))

def Less(+w: Word(32n)) -> Word(32n):
  Word.and(32n, Word.not(32n, w), Word.adc(32n, w, H.bits(1), True{}, True{}))

def less.ones(w: Word(32n)) -> {Ones(32n, Less(w)) == Tz(32n, w) : Nat}:
  match w:
    case WCon{True{}, +t}:
      %Equal.sym(Word(31n), Word.adc(31n, t, Word.zero(31n), True{}, True{}), t, W.sbc.zero(31n, t)) : {Ones(31n, Word.and(31n, Word.not(31n, t), _)) == 0n : Nat}
      none.both(31n, t)
    case WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Ones(31n, Word.and(31n, Word.not(31n, t), Word.adc(31n, t, Word.zero(31n), True{}, False{}))), Tz(31n, t), below(31n, t))

def ctz.w(+w: Word(32n)) -> {U32.ctz(U32{w}) == Tz(32n, w) : Nat}:
  Equal.trans(Nat, U32.popcount(U32{Less(w)}), Ones(32n, Less(w)), Tz(32n, w), popcount.w(Less(w)), less.ones(w))

# The length of a number
# ----------------------

def Len.if(k: Nat, b: Bool) -> Nat:
  match k b:
    case 0n False{}:
      0n
    case 0n True{}:
      1n
    case 1n+p _:
      2n+p

def Len(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{b, t}:
      Len.if(Len(p, t), b)

def len.if.le(k: Nat, b: Bool, +p: Nat, h: {Nat.is_le(k, p) == True{} : Bool}) -> {Nat.is_le(Len.if(k, b), 1n+p) == True{} : Bool}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      K.le.of_zero(p)
    case 1n+_ _:
      h

def len.le(n: Nat, w: Word(n)) -> {Nat.is_le(Len(n, w), n) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{b, +t}:
      len.if.le(Len(p, t), b, p, len.le(p, t))

def len.pred(k: Nat, b: Bool) -> {pred(Len.if(k, b)) == k : Nat}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ _:
      {==}

def len.back(k: Nat, c: Bool) -> {Len.if(pred(Len.if(k, c)), c) == Len.if(k, c) : Nat}:
  match k c:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ _:
      {==}

def len.hd(n: Nat, t: Word(n)) -> {Len.if(pred(Len(n, t)), Hd(n, t)) == Len(n, t) : Nat}:
  match n t:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+c, +u}:
      len.back(Len(p, u), c)

def len.shr(n: Nat, w: Word(n)) -> {Len(n, Shr(n, w)) == pred(Len(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Nat, Len(p, Shr(p, t)), pred(Len(p, t)), len.shr(p, t)) : {Len.if(_, Hd(p, t)) == pred(Len.if(Len(p, t), b)) : Nat}
      Equal.trans(Nat, Len.if(pred(Len(p, t)), Hd(p, t)), Len(p, t), pred(Len.if(Len(p, t), b)), len.hd(p, t), Equal.sym(Nat, pred(Len.if(Len(p, t), b)), Len(p, t), len.pred(Len(p, t), b)))

def Le32(u: U32) -> Nat:
  Len(32n, H.bits(u))

def Less.by(l: Nat, s: Nat) -> Nat:
  match s:
    case 0n:
      l
    case 1n+p:
      pred(Less.by(l, p))

def len.one(u: U32) -> {Le32(U32.shr(u)) == pred(Le32(u)) : Nat}:
  match u:
    case U32{+w}:
      %Equal.sym(Word(32n), Word.shr(32n, w), Shr(32n, w), shr.is(32n, w)) : {Len(32n, _) == pred(Len(32n, w)) : Nat}
      len.shr(32n, w)

def len.shrn(+u: U32, s: Nat) -> {Le32(U32.shrn(u, s)) == Less.by(Le32(u), s) : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Le32(U32.shr(U32.shrn(u, p))), pred(Le32(U32.shrn(u, p))), pred(Less.by(Le32(u), p)),
        len.one(U32.shrn(u, p)),
        Equal.cong(Nat, Nat, k => pred(k), Le32(U32.shrn(u, p)), Less.by(Le32(u), p), len.shrn(u, p)))

def Sign(k: Nat) -> Cmp:
  match k:
    case 0n:
      EQ{}
    case 1n+_:
      GT{}

def sign.fin(k: Nat, b: Bool) -> {Word.cmp.fin(b, False{}, Sign(k)) == Sign(Len.if(k, b)) : Cmp}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ _:
      {==}

def sign.is(n: Nat, w: Word(n)) -> {Word.cmp(n, w, Word.zero(n)) == Sign(Len(n, w)) : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, Word.zero(p)), Sign(Len(p, t)), sign.is(p, t)) : {Word.cmp.fin(b, False{}, _) == Sign(Len.if(Len(p, t), b)) : Cmp}
      sign.fin(Len(p, t), b)

def Some.bits(k: Nat) -> Bool:
  Bool.not(Cmp.is_eq(Sign(k)))

def ne.is(u: U32) -> {U32.is_ne(u, 0) == Some.bits(Le32(u)) : Bool}:
  match u:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), Word.cmp(32n, w, Word.zero(32n)), Sign(Len(32n, w)), sign.is(32n, w))

# 2^k
def Pow(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+p:
      Nat.double(Pow(p))

def pow.is(p: Nat, h: {Nat.is_le(p, 4n) == True{} : Bool}) -> {U32.to_nat(U32.shln(1, p)) == Pow(p) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n+(+q):
      K.ff({U32.to_nat(U32.shln(1, 5n+q)) == Pow(5n+q) : Nat}, h)

def by.pred(l: Nat, s: Nat) -> {pred(Less.by(l, s)) == Less.by(pred(l), s) : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => pred(k), pred(Less.by(l, p)), Less.by(pred(l), p), by.pred(l, p))

def by.none(l: Nat, s: Nat, e: {Less.by(l, s) == 0n : Nat}) -> {Nat.is_le(l, s) == True{} : Bool}:
  match l s:
    case 0n +p:
      K.le.of_zero(p)
    case 1n+(+q) 0n:
      K.zero.succ({False{} == True{} : Bool}, q, Equal.sym(Nat, 1n+q, 0n, e))
    case 1n+(+q) 1n+(+p):
      by.none(q, p, Equal.trans(Nat, Less.by(q, p), pred(Less.by(1n+q, p)), 0n, Equal.sym(Nat, pred(Less.by(1n+q, p)), Less.by(q, p), by.pred(1n+q, p)), e))

def by.zero(s: Nat) -> {Less.by(0n, s) == 0n : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => pred(k), Less.by(0n, p), 0n, by.zero(p))

def by.some(l: Nat, s: Nat, +k: Nat, e: {Less.by(l, s) == 1n+k : Nat}) -> {l == Nat.add(s, 1n+k) : Nat}:
  match l s:
    case +q 0n:
      e
    case 0n 1n+(+p):
      K.zero.succ({0n == 1n+Nat.add(p, 1n+k) : Nat}, k, Equal.trans(Nat, 0n, Less.by(0n, 1n+p), 1n+k, Equal.sym(Nat, Less.by(0n, 1n+p), 0n, by.zero(1n+p)), e))
    case 1n+(+q) 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, q, Nat.add(p, 1n+k), by.some(q, p, k, Equal.trans(Nat, Less.by(q, p), pred(Less.by(1n+q, p)), 1n+k, Equal.sym(Nat, pred(Less.by(1n+q, p)), Less.by(q, p), by.pred(1n+q, p)), e)))

def mul.one(s: Nat) -> {Nat.mul(s, 1n) == s : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(p, 1n), p, mul.one(p))

def mul.none(s: Nat) -> {Nat.mul(s, 0n) == 0n : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+p:
      mul.none(p)

def le.cut(s: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(Nat.add(s, a), Nat.add(s, b)) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match s:
    case 0n:
      h
    case 1n+p:
      le.cut(p, a, b, h)

def Step(+p: Nat, +u: U32, +b: Nat, +s: Nat, +c: Bool) -> Nat:
  +t = Nat.mul(s, U32.to_nat(Bool.to_u32(c)))
  U32.log2.go(p, U32.shrn(u, t), Nat.add(b, t))

def Prev(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Pow(p)

def step.is(+p: Nat, +u: U32, +b: Nat, +s: Nat, +c: Bool, +d: Nat, +hs: {U32.to_nat(U32.shln(1, p)) == s : Nat}, +e: {Less.by(Le32(u), s) == d : Nat}) -> {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, Some.bits(d)) : Nat}:
  %e : {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, Some.bits(_)) : Nat}
  %len.shrn(u, s) : {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, Some.bits(_)) : Nat}
  %ne.is(U32.shrn(u, s)) : {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, _) : Nat}
  %hs : {U32.log2.go(1n+p, u, b) == Step(p, u, b, _, U32.is_ne(U32.shrn(u, _), 0)) : Nat}
  {==}

def log.last(l: Nat, +b: Nat, h: {Nat.is_le(l, 1n) == True{} : Bool}) -> {b == Nat.add(b, pred(l)) : Nat}:
  match l:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b))
    case 1n:
      Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b))
    case 2n+(+p):
      K.ff({b == Nat.add(b, 1n+p) : Nat}, h)

def log.go(k: Nat, +u: U32, +b: Nat, d: Nat, +e: {Less.by(Le32(u), Prev(k)) == d : Nat}, +h: {Nat.is_le(Le32(u), Pow(k)) == True{} : Bool}, +g: {Nat.is_le(k, 5n) == True{} : Bool}) ->
  {U32.log2.go(k, u, b) == Nat.add(b, pred(Le32(u))) : Nat}:
  match k d:
    case 0n _:
      log.last(Le32(u), b, h)
    case 1n+(+p) 0n:
      +s = Pow(p)
      +want = Nat.add(b, pred(Le32(u)))
      %Equal.sym(Nat, U32.log2.go(1n+p, u, b), Step(p, u, b, s, False{}), step.is(p, u, b, s, False{}, 0n, pow.is(p, g), e)) : {_ == want : Nat}
      %Equal.sym(Nat, Nat.mul(s, 0n), 0n, mul.none(s)) : {U32.log2.go(p, U32.shrn(u, _), Nat.add(b, _)) == want : Nat}
      %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {U32.log2.go(p, u, _) == want : Nat}
      log.go(p, u, b, Less.by(Le32(u), Prev(p)), {==}, by.none(Le32(u), s, e), K.le.succ(p, 4n, g))
    case 1n+(+p) 1n+(+j):
      +s = Pow(p)
      +v = U32.shrn(u, s)
      +want = Nat.add(b, pred(Le32(u)))
      +lv = {Equal.trans(Nat, Le32(v), Less.by(Le32(u), s), 1n+j, len.shrn(u, s), e) : {Le32(v) == 1n+j : Nat}}
      +lu = {by.some(Le32(u), s, j, e) : {Le32(u) == Nat.add(s, 1n+j) : Nat}}
      %Equal.sym(Nat, U32.log2.go(1n+p, u, b), Step(p, u, b, s, True{}), step.is(p, u, b, s, True{}, 1n+j, pow.is(p, g), e)) : {_ == want : Nat}
      %Equal.sym(Nat, Nat.mul(s, 1n), s, mul.one(s)) : {U32.log2.go(p, U32.shrn(u, _), Nat.add(b, _)) == want : Nat}
      Equal.trans(Nat, U32.log2.go(p, v, Nat.add(b, s)), Nat.add(Nat.add(b, s), pred(Le32(v))), want,
        log.go(p, v, Nat.add(b, s), Less.by(Le32(v), Prev(p)), {==},
          (%Equal.sym(Nat, Le32(v), 1n+j, lv) : {Nat.is_le(_, s) == True{} : Bool};
           le.cut(s, 1n+j, s, (%lu : {Nat.is_le(_, Nat.add(s, s)) == True{} : Bool}; %Q.twice(s) : {Nat.is_le(Le32(u), _) == True{} : Bool}; h))),
          K.le.succ(p, 4n, g)),
        (%Equal.sym(Nat, Le32(v), 1n+j, lv) : {Nat.add(Nat.add(b, s), pred(_)) == want : Nat};
         %Equal.sym(Nat, Le32(u), Nat.add(s, 1n+j), lu) : {Nat.add(Nat.add(b, s), j) == Nat.add(b, pred(_)) : Nat};
         %Equal.sym(Nat, Nat.add(s, 1n+j), 1n+Nat.add(s, j), K.add.succ(s, j)) : {Nat.add(Nat.add(b, s), j) == Nat.add(b, pred(_)) : Nat};
         K.add.assoc(b, s, j)))

def log2.is(+u: U32) -> {U32.log2(u) == pred(Le32(u)) : Nat}:
  log.go(5n, u, 0n, Less.by(Le32(u), 16n), {==}, len.le(32n, H.bits(u)), {==})

# The count of the high 0 bits
# ----------------------------

def Aft(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      1n+n

def aft.up(b: Bool, -n: Nat) -> {1n+Aft(b, n) == Aft(b, 1n+n) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def push.none(b: Bool) -> {Tz(1n, Sd.Word.push(0n, b, WNil{})) == Aft(b, 0n) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def aft.len(b: Bool, +p: Nat) -> {Nat.add(Aft(b, p), Len.if(0n, b)) == 1n+p : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, Nat.add(p, 1n), 1n+Nat.add(p, 0n), 1n+p, K.add.succ(p, 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, K.add.zero(p)))
    case False{}:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, K.add.zero(p))

def push.all(n: Nat, +b: Bool, x: Word(n), h: {Tz(n, x) == n : Nat}) -> {Tz(1n+n, Sd.Word.push(n, b, x)) == Aft(b, n) : Nat}:
  match n x:
    case 0n WNil{}:
      push.none(b)
    case 1n+(+p) WCon{True{}, +t}:
      K.zero.succ({0n == Aft(b, 1n+p) : Nat}, p, h)
    case 1n+(+p) WCon{False{}, +t}:
      Equal.trans(Nat, 1n+Tz(1n+p, Sd.Word.push(p, b, t)), 1n+Aft(b, p), Aft(b, 1n+p),
        Equal.cong(Nat, Nat, k => 1n+k, Tz(1n+p, Sd.Word.push(p, b, t)), Aft(b, p), push.all(p, b, t, K.succ.inj(Tz(p, t), p, h))),
        aft.up(b, p))

def push.some(n: Nat, +b: Bool, x: Word(n), +k: Nat, h: {Nat.add(Tz(n, x), 1n+k) == n : Nat}) -> {Tz(1n+n, Sd.Word.push(n, b, x)) == Tz(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      K.zero.succ({Tz(1n, Sd.Word.push(0n, b, WNil{})) == 0n : Nat}, k, Equal.sym(Nat, 1n+k, 0n, h))
    case 1n+_ WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, x => 1n+x, Tz(1n+p, Sd.Word.push(p, b, t)), Tz(p, t), push.some(p, b, t, k, K.succ.inj(Nat.add(Tz(p, t), 1n+k), p, h)))

def rev.con(+p: Nat, +b: Bool, +x: Word(p), l: Nat, +h: {Nat.add(Tz(p, x), l) == p : Nat}) -> {Nat.add(Tz(1n+p, Sd.Word.push(p, b, x)), Len.if(l, b)) == 1n+p : Nat}:
  match l:
    case 0n:
      +h2 = {Equal.trans(Nat, Tz(p, x), Nat.add(Tz(p, x), 0n), p, Equal.sym(Nat, Nat.add(Tz(p, x), 0n), Tz(p, x), K.add.zero(Tz(p, x))), h) : {Tz(p, x) == p : Nat}}
      %Equal.sym(Nat, Tz(1n+p, Sd.Word.push(p, b, x)), Aft(b, p), push.all(p, b, x, h2)) : {Nat.add(_, Len.if(0n, b)) == 1n+p : Nat}
      aft.len(b, p)
    case 1n+(+k):
      %Equal.sym(Nat, Tz(1n+p, Sd.Word.push(p, b, x)), Tz(p, x), push.some(p, b, x, k, h)) : {Nat.add(_, 2n+k) == 1n+p : Nat}
      Equal.trans(Nat, Nat.add(Tz(p, x), 2n+k), 1n+Nat.add(Tz(p, x), 1n+k), 1n+p, K.add.succ(Tz(p, x), 1n+k), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Tz(p, x), 1n+k), p, h))

def rev.sum(n: Nat, w: Word(n)) -> {Nat.add(Tz(n, In.Int.rev(n, w)), Len(n, w)) == n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      rev.con(p, b, In.Int.rev(p, t), Len(p, t), rev.sum(p, t))

# On 64 bits
# ----------

def len.zero(m: Nat) -> {Len(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => Len.if(k, False{}), Len(p, Word.zero(p)), 0n, len.zero(p))

def len.cat(n: Nat, +m: Nat, x: Word(n)) -> {Len(Nat.add(n, m), W.cat(n, m, x, Word.zero(m))) == Len(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      len.zero(m)
    case 1n+(+p) WCon{+b, +t}:
      Equal.cong(Nat, Nat, k => Len.if(k, b), Len(Nat.add(p, m), W.cat(p, m, t, Word.zero(m))), Len(p, t), len.cat(p, m, t))

def len.or(k: Nat, b: Bool) -> {Len.if(k, Bool.or(b, True{})) == 1n+pred(Len.if(k, b)) : Nat}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ False{}:
      {==}
    case 1n+_ True{}:
      {==}

def len.odd(u: U32) -> {Le32(U32.or(u, 1)) == 1n+pred(Le32(u)) : Nat}:
  match u:
    case U32{WCon{+b, +t}}:
      %Equal.sym(Word(31n), Word.or(31n, t, Word.zero(31n)), t, W.or.zero(31n, t)) : {Len.if(Len(31n, _), Bool.or(b, True{})) == 1n+pred(Len.if(Len(31n, t), b)) : Nat}
      len.or(Len(31n, t), b)

def pred.le(l: Nat, h: {Nat.is_le(l, 32n) == True{} : Bool}) -> {Nat.is_le(pred(l), 31n) == True{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+_:
      h

def log2.le(+u: U32) -> {Nat.is_le(U32.log2(u), 31n) == True{} : Bool}:
  %Equal.sym(Nat, U32.log2(u), pred(Le32(u)), log2.is(u)) : {Nat.is_le(_, 31n) == True{} : Bool}
  pred.le(Le32(u), len.le(32n, H.bits(u)))

def popcount.is_ones(u: U32) -> {U32.popcount(u) == Ones(32n, H.bits(u)) : Nat}:
  match u:
    case U32{+w}:
      popcount.w(w)

def ctz.is_tz(u: U32) -> {U32.ctz(u) == Tz(32n, H.bits(u)) : Nat}:
  match u:
    case U32{+w}:
      ctz.w(w)

def popcount.le(+u: U32) -> {Nat.is_le(U32.popcount(u), 32n) == True{} : Bool}:
  %Equal.sym(Nat, U32.popcount(u), Ones(32n, H.bits(u)), popcount.is_ones(u)) : {Nat.is_le(_, 32n) == True{} : Bool}
  ones.le(32n, H.bits(u))

def ctz.le(+u: U32) -> {Nat.is_le(U32.ctz(u), 32n) == True{} : Bool}:
  %Equal.sym(Nat, U32.ctz(u), Tz(32n, H.bits(u)), ctz.is_tz(u)) : {Nat.is_le(_, 32n) == True{} : Bool}
  tz.le(32n, H.bits(u))

def out64(+m: Nat, +h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {N.from(64n, m) == H.W64(0, U32.from_nat(m)) : Word(64n)}:
  Equal.sym(Word(64n), H.W64(0, U32.from_nat(m)), N.from(64n, m), Q.wide(m, small(32n, m, h)))

def popcount(+u: U32) -> {In.Int.popcnt(64n, H.W64(0, u)) == H.W64(0, U32.from_nat(U32.popcount(u))) : Word(64n)}:
  +w = H.bits(u)
  %Equal.sym(Nat, U32.popcount(u), Ones(32n, w), popcount.is_ones(u)) : {In.Int.popcnt(64n, H.W64(0, u)) == H.W64(0, U32.from_nat(_)) : Word(64n)}
  %out64(Ones(32n, w), ones.le(32n, w)) : {In.Int.popcnt(64n, H.W64(0, u)) == _ : Word(64n)}
  %ones.cat(32n, 32n, w) : {In.Int.popcnt(64n, H.W64(0, u)) == N.from(64n, _) : Word(64n)}
  popcnt.is(64n, H.W64(0, u))

def ctz(+u: U32) -> {In.Int.ctz(64n, H.W64(1, u)) == H.W64(0, U32.from_nat(U32.ctz(u))) : Word(64n)}:
  +w = H.bits(u)
  %Equal.sym(Nat, U32.ctz(u), Tz(32n, w), ctz.is_tz(u)) : {In.Int.ctz(64n, H.W64(1, u)) == H.W64(0, U32.from_nat(_)) : Word(64n)}
  %out64(Tz(32n, w), tz.le(32n, w)) : {In.Int.ctz(64n, H.W64(1, u)) == _ : Word(64n)}
  %tz.cat(32n, 31n, w) : {In.Int.ctz(64n, H.W64(1, u)) == N.from(64n, _) : Word(64n)}
  ctz.is(64n, H.W64(1, u))

def flip.of(+a: Nat, +t: Nat, +m: Nat, e: {Nat.add(t, a) == Nat.add(a, m) : Nat}) -> {t == m : Nat}:
  Equal.trans(Nat, t, Nat.sub(Nat.add(a, t), a), m, Equal.sym(Nat, Nat.sub(Nat.add(a, t), a), t, K.sub.add(a, t)),
    (%K.add.comm(t, a) : {Nat.sub(_, a) == m : Nat}; %Equal.sym(Nat, Nat.add(t, a), Nat.add(a, m), e) : {Nat.sub(_, a) == m : Nat}; K.sub.add(a, m)))

def flip(k: Nat, +t: Nat, h: {Nat.is_le(k, 31n) == True{} : Bool}, +e: {Nat.add(t, 1n+k) == 64n : Nat}) -> {N.from(64n, t) == H.W64(0, U32.xor(63, U32.from_nat(k))) : Word(64n)}:
  match k:
    case 0n:
      %Equal.sym(Nat, t, 63n, flip.of(1n, t, 63n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(0n))) : Word(64n)}
      {==}
    case 1n:
      %Equal.sym(Nat, t, 62n, flip.of(2n, t, 62n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(1n))) : Word(64n)}
      {==}
    case 2n:
      %Equal.sym(Nat, t, 61n, flip.of(3n, t, 61n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(2n))) : Word(64n)}
      {==}
    case 3n:
      %Equal.sym(Nat, t, 60n, flip.of(4n, t, 60n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(3n))) : Word(64n)}
      {==}
    case 4n:
      %Equal.sym(Nat, t, 59n, flip.of(5n, t, 59n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(4n))) : Word(64n)}
      {==}
    case 5n:
      %Equal.sym(Nat, t, 58n, flip.of(6n, t, 58n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(5n))) : Word(64n)}
      {==}
    case 6n:
      %Equal.sym(Nat, t, 57n, flip.of(7n, t, 57n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(6n))) : Word(64n)}
      {==}
    case 7n:
      %Equal.sym(Nat, t, 56n, flip.of(8n, t, 56n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(7n))) : Word(64n)}
      {==}
    case 8n:
      %Equal.sym(Nat, t, 55n, flip.of(9n, t, 55n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(8n))) : Word(64n)}
      {==}
    case 9n:
      %Equal.sym(Nat, t, 54n, flip.of(10n, t, 54n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(9n))) : Word(64n)}
      {==}
    case 10n:
      %Equal.sym(Nat, t, 53n, flip.of(11n, t, 53n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(10n))) : Word(64n)}
      {==}
    case 11n:
      %Equal.sym(Nat, t, 52n, flip.of(12n, t, 52n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(11n))) : Word(64n)}
      {==}
    case 12n:
      %Equal.sym(Nat, t, 51n, flip.of(13n, t, 51n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(12n))) : Word(64n)}
      {==}
    case 13n:
      %Equal.sym(Nat, t, 50n, flip.of(14n, t, 50n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(13n))) : Word(64n)}
      {==}
    case 14n:
      %Equal.sym(Nat, t, 49n, flip.of(15n, t, 49n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(14n))) : Word(64n)}
      {==}
    case 15n:
      %Equal.sym(Nat, t, 48n, flip.of(16n, t, 48n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(15n))) : Word(64n)}
      {==}
    case 16n:
      %Equal.sym(Nat, t, 47n, flip.of(17n, t, 47n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(16n))) : Word(64n)}
      {==}
    case 17n:
      %Equal.sym(Nat, t, 46n, flip.of(18n, t, 46n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(17n))) : Word(64n)}
      {==}
    case 18n:
      %Equal.sym(Nat, t, 45n, flip.of(19n, t, 45n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(18n))) : Word(64n)}
      {==}
    case 19n:
      %Equal.sym(Nat, t, 44n, flip.of(20n, t, 44n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(19n))) : Word(64n)}
      {==}
    case 20n:
      %Equal.sym(Nat, t, 43n, flip.of(21n, t, 43n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(20n))) : Word(64n)}
      {==}
    case 21n:
      %Equal.sym(Nat, t, 42n, flip.of(22n, t, 42n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(21n))) : Word(64n)}
      {==}
    case 22n:
      %Equal.sym(Nat, t, 41n, flip.of(23n, t, 41n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(22n))) : Word(64n)}
      {==}
    case 23n:
      %Equal.sym(Nat, t, 40n, flip.of(24n, t, 40n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(23n))) : Word(64n)}
      {==}
    case 24n:
      %Equal.sym(Nat, t, 39n, flip.of(25n, t, 39n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(24n))) : Word(64n)}
      {==}
    case 25n:
      %Equal.sym(Nat, t, 38n, flip.of(26n, t, 38n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(25n))) : Word(64n)}
      {==}
    case 26n:
      %Equal.sym(Nat, t, 37n, flip.of(27n, t, 37n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(26n))) : Word(64n)}
      {==}
    case 27n:
      %Equal.sym(Nat, t, 36n, flip.of(28n, t, 36n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(27n))) : Word(64n)}
      {==}
    case 28n:
      %Equal.sym(Nat, t, 35n, flip.of(29n, t, 35n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(28n))) : Word(64n)}
      {==}
    case 29n:
      %Equal.sym(Nat, t, 34n, flip.of(30n, t, 34n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(29n))) : Word(64n)}
      {==}
    case 30n:
      %Equal.sym(Nat, t, 33n, flip.of(31n, t, 33n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(30n))) : Word(64n)}
      {==}
    case 31n:
      %Equal.sym(Nat, t, 32n, flip.of(32n, t, 32n, e)) : {N.from(64n, _) == H.W64(0, U32.xor(63, U32.from_nat(31n))) : Word(64n)}
      {==}
    case 32n+(+p):
      K.ff({N.from(64n, t) == H.W64(0, U32.xor(63, U32.from_nat(32n+p))) : Word(64n)}, h)

def log2(+u: U32) -> {In.Int.clz(64n, H.W64(0, U32.or(u, 1))) == H.W64(0, U32.xor(63, U32.from_nat(U32.log2(u)))) : Word(64n)}:
  +x = H.W64(0, U32.or(u, 1))
  +k = pred(Le32(u))
  +t = Tz(64n, In.Int.rev(64n, x))
  %Equal.sym(Nat, U32.log2(u), k, log2.is(u)) : {In.Int.clz(64n, x) == H.W64(0, U32.xor(63, U32.from_nat(_))) : Word(64n)}
  Equal.trans(Word(64n), In.Int.clz(64n, x), N.from(64n, t), H.W64(0, U32.xor(63, U32.from_nat(k))),
    ctz.is(64n, In.Int.rev(64n, x)),
    flip(k, t, pred.le(Le32(u), len.le(32n, H.bits(u))),
      (%len.odd(u) : {Nat.add(t, _) == 64n : Nat}; %len.cat(32n, 32n, H.bits(U32.or(u, 1))) : {Nat.add(t, _) == 64n : Nat}; rev.sum(64n, x))))

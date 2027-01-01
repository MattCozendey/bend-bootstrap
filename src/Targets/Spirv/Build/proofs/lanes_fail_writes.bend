# What a turn in which the work fails has written
# ===============================================
#
# GiveUp of ../../Machine/group.bend is the only code of a turn that sets Fail. This file goes through the text of a turn, on all its ways at once: a state says what a way has done so far (St), and Flow gives the states
# after a code. LEMMA sound: a run ends in one of them. So the text alone says this (LEMMA turn.wrote): when a turn of a lane, on its slice, ends from Fail 0 with another Fail, then it wrote no more than one link (87),
# and the variables that the save reads are as before the turn (Clean). The one other way is the end of a collection, a goto with the first word 1920 (Settle): t0 leaves it out, and it is a case of its own.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ./lanes_state.bend as S
import ./lanes_rest_half.bend as H
import ../../Machine/proofs/floats/common.bend as Cf
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Xs() -> Data:
  List<&2, U32>

# What an expression is
# ---------------------

def Is.add(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case Sh.Bin.sub{}:
      False{}
    case Sh.Bin.mul{}:
      False{}
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.and{}:
      False{}
    case Sh.Bin.or{}:
      False{}
    case Sh.Bin.xor{}:
      False{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case Sh.Bin.eq{}:
      False{}
    case Sh.Bin.ne{}:
      False{}
    case Sh.Bin.lt{}:
      False{}
    case Sh.Bin.ge{}:
      False{}

def is.add(o: Sh.Bin, h: Yes(Is.add(o))) -> {o == Sh.Bin.add{} : Sh.Bin}:
  match o h:
    case Sh.Bin.add{} h:
      {==}
    case Sh.Bin.sub{} h:
      K.ff({Sh.Bin.sub{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mul{} h:
      K.ff({Sh.Bin.mul{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.div{} h:
      K.ff({Sh.Bin.div{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mod{} h:
      K.ff({Sh.Bin.mod{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.and{} h:
      K.ff({Sh.Bin.and{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.or{} h:
      K.ff({Sh.Bin.or{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.xor{} h:
      K.ff({Sh.Bin.xor{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shl{} h:
      K.ff({Sh.Bin.shl{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shr{} h:
      K.ff({Sh.Bin.shr{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.eq{} h:
      K.ff({Sh.Bin.eq{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ne{} h:
      K.ff({Sh.Bin.ne{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.lt{} h:
      K.ff({Sh.Bin.lt{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ge{} h:
      K.ff({Sh.Bin.ge{} == Sh.Bin.add{} : Sh.Bin}, h)

def Is.and(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      False{}
    case Sh.Bin.sub{}:
      False{}
    case Sh.Bin.mul{}:
      False{}
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.and{}:
      True{}
    case Sh.Bin.or{}:
      False{}
    case Sh.Bin.xor{}:
      False{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case Sh.Bin.eq{}:
      False{}
    case Sh.Bin.ne{}:
      False{}
    case Sh.Bin.lt{}:
      False{}
    case Sh.Bin.ge{}:
      False{}

def is.and(o: Sh.Bin, h: Yes(Is.and(o))) -> {o == Sh.Bin.and{} : Sh.Bin}:
  match o h:
    case Sh.Bin.add{} h:
      K.ff({Sh.Bin.add{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.sub{} h:
      K.ff({Sh.Bin.sub{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.mul{} h:
      K.ff({Sh.Bin.mul{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.div{} h:
      K.ff({Sh.Bin.div{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.mod{} h:
      K.ff({Sh.Bin.mod{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.and{} h:
      {==}
    case Sh.Bin.or{} h:
      K.ff({Sh.Bin.or{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.xor{} h:
      K.ff({Sh.Bin.xor{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.shl{} h:
      K.ff({Sh.Bin.shl{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.shr{} h:
      K.ff({Sh.Bin.shr{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.eq{} h:
      K.ff({Sh.Bin.eq{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.ne{} h:
      K.ff({Sh.Bin.ne{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.lt{} h:
      K.ff({Sh.Bin.lt{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.ge{} h:
      K.ff({Sh.Bin.ge{} == Sh.Bin.and{} : Sh.Bin}, h)

def Is.eq(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      False{}
    case Sh.Bin.sub{}:
      False{}
    case Sh.Bin.mul{}:
      False{}
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.and{}:
      False{}
    case Sh.Bin.or{}:
      False{}
    case Sh.Bin.xor{}:
      False{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case Sh.Bin.eq{}:
      True{}
    case Sh.Bin.ne{}:
      False{}
    case Sh.Bin.lt{}:
      False{}
    case Sh.Bin.ge{}:
      False{}

def is.eq(o: Sh.Bin, h: Yes(Is.eq(o))) -> {o == Sh.Bin.eq{} : Sh.Bin}:
  match o h:
    case Sh.Bin.add{} h:
      K.ff({Sh.Bin.add{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.sub{} h:
      K.ff({Sh.Bin.sub{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.mul{} h:
      K.ff({Sh.Bin.mul{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.div{} h:
      K.ff({Sh.Bin.div{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.mod{} h:
      K.ff({Sh.Bin.mod{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.and{} h:
      K.ff({Sh.Bin.and{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.or{} h:
      K.ff({Sh.Bin.or{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.xor{} h:
      K.ff({Sh.Bin.xor{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.shl{} h:
      K.ff({Sh.Bin.shl{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.shr{} h:
      K.ff({Sh.Bin.shr{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.eq{} h:
      {==}
    case Sh.Bin.ne{} h:
      K.ff({Sh.Bin.ne{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.lt{} h:
      K.ff({Sh.Bin.lt{} == Sh.Bin.eq{} : Sh.Bin}, h)
    case Sh.Bin.ge{} h:
      K.ff({Sh.Bin.ge{} == Sh.Bin.eq{} : Sh.Bin}, h)

def Is.lt(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      False{}
    case Sh.Bin.sub{}:
      False{}
    case Sh.Bin.mul{}:
      False{}
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.and{}:
      False{}
    case Sh.Bin.or{}:
      False{}
    case Sh.Bin.xor{}:
      False{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case Sh.Bin.eq{}:
      False{}
    case Sh.Bin.ne{}:
      False{}
    case Sh.Bin.lt{}:
      True{}
    case Sh.Bin.ge{}:
      False{}

def is.lt(o: Sh.Bin, h: Yes(Is.lt(o))) -> {o == Sh.Bin.lt{} : Sh.Bin}:
  match o h:
    case Sh.Bin.add{} h:
      K.ff({Sh.Bin.add{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.sub{} h:
      K.ff({Sh.Bin.sub{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.mul{} h:
      K.ff({Sh.Bin.mul{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.div{} h:
      K.ff({Sh.Bin.div{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.mod{} h:
      K.ff({Sh.Bin.mod{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.and{} h:
      K.ff({Sh.Bin.and{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.or{} h:
      K.ff({Sh.Bin.or{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.xor{} h:
      K.ff({Sh.Bin.xor{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.shl{} h:
      K.ff({Sh.Bin.shl{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.shr{} h:
      K.ff({Sh.Bin.shr{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.eq{} h:
      K.ff({Sh.Bin.eq{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.ne{} h:
      K.ff({Sh.Bin.ne{} == Sh.Bin.lt{} : Sh.Bin}, h)
    case Sh.Bin.lt{} h:
      {==}
    case Sh.Bin.ge{} h:
      K.ff({Sh.Bin.ge{} == Sh.Bin.lt{} : Sh.Bin}, h)

def Is.k(e: Sh.Exp, +x: U32) -> Bool:
  match e:
    case Sh.Exp.k{y}:
      U32.is_eq(y, x)
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, _, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Is.var(e: Sh.Exp, +i: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{y}:
      U32.is_eq(y, i)
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, _, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Ev(+e: Sh.Exp, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32) -> Data:
  {Me.Exp.eval(e, n, vs, v) == Some{z} : Mu()}

def is.k(e: Sh.Exp, +x: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, h: Yes(Is.k(e, x)), g: Ev(e, n, vs, v, z)) -> {z == x : U32}:
  match e h g:
    case Sh.Exp.k{+y} h g:
      Equal.trans(U32, z, y, x, Equal.sym(U32, y, z, K.some.inj(U32, y, z, g)), Uu.u32.eq(y, x, h))
    case Sh.Exp.var{_} h g:
      K.ff({z == x : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == x : U32}, h)
    case Sh.Exp.op{_, _, _} h g:
      K.ff({z == x : U32}, h)
    case Sh.Exp.ones{_} h g:
      K.ff({z == x : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == x : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == x : U32}, h)

def is.var(e: Sh.Exp, +i: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +y: U32, +a: S.Vars.has(vs, i, y), h: Yes(Is.var(e, i)), g: Ev(e, n, vs, v, z)) -> {z == y : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == y : U32}, h)
    case Sh.Exp.var{+j} h g:
      K.some.inj(U32, z, y, Equal.trans(Mu(), Some{z}, Me.At(U32, vs, j, 0), Some{y}, Equal.sym(Mu(), Me.At(U32, vs, j, 0), Some{z}, g), (%Equal.sym(U32, j, i, Uu.u32.eq(j, i, h)) : S.Vars.has(vs, _, y); a)))
    case Sh.Exp.at{_, _} h g:
      K.ff({z == y : U32}, h)
    case Sh.Exp.op{_, _, _} h g:
      K.ff({z == y : U32}, h)
    case Sh.Exp.ones{_} h g:
      K.ff({z == y : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == y : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == y : U32}, h)

# both sides of an operation have a value
def both(-P: Type, +o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z), next: @+a: U32 -> @+b: U32 -> Ev(x, n, vs, v, a) -> Ev(y, n, vs, v, b) -> {Me.Bin.eval(o, a, b) == Some{z} : Mu()} -> P) -> P:
  X.given(U32, U32, P, Me.Exp.eval(x, n, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), b => Me.Bin.eval(o, a, b)), z, g, a => p => r => X.given(U32, U32, P, Me.Exp.eval(y, n, vs, v), b => Me.Bin.eval(o, a, b), z, r, b => q => t => next(a)(b)(p)(q)(t)))

# The words that a failing turn may have written
# ----------------------------------------------

def Words(+b: U32, +rl: U32) -> Zo.Zones():
  [Zo.Zone{True{}, 0, U32.to_nat(U32.add(b, U32.add(rl, G.At.full()))), 1n}]

def Is.link(e: Sh.Exp, +i: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.add(o) && (Is.var(x, G.Rel()) && Is.k(y, i))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Is.word(+e: Sh.Exp) -> Bool:
  Is.link(e, G.At.full())

# as the lane finds them, in its slice
def Is.own(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.add(o) && (Is.var(x, G.Base()) && Is.word(y))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def link.sum(+p: U32, +q: U32, +z: U32, +rl: U32, +i: U32, a: {p == rl : U32}, b: {q == i : U32}, t: {Some{U32.add(p, q)} == Some{z} : Mu()}) -> {z == U32.add(rl, i) : U32}:
  %a : {z == U32.add(_, i) : U32}
  %b : {z == U32.add(p, _) : U32}
  Equal.sym(U32, U32.add(p, q), z, K.some.inj(U32, U32.add(p, q), z, t))

def link.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +i: U32, +rl: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Rel(), rl), +h: Yes(Is.add(o) && (Is.var(x, G.Rel()) && Is.k(y, i))), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> {z == U32.add(rl, i) : U32}:
  +h1 = K.and.r(Is.add(o), Is.var(x, G.Rel()) && Is.k(y, i), h)
  both({z == U32.add(rl, i) : U32}, o, x, y, n, vs, v, z, g, p => q => gx => gy => t =>
    link.sum(p, q, z, rl, i, is.var(x, G.Rel(), n, vs, v, p, rl, a, K.and.l(Is.var(x, G.Rel()), Is.k(y, i), h1), gx), is.k(y, i, n, vs, v, q, K.and.r(Is.var(x, G.Rel()), Is.k(y, i), h1), gy),
      (%is.add(o, K.and.l(Is.add(o), Is.var(x, G.Rel()) && Is.k(y, i), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; t)))

def is.link(e: Sh.Exp, +i: U32, +rl: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Rel(), rl), h: Yes(Is.link(e, i)), g: Ev(e, n, vs, v, z)) -> {z == U32.add(rl, i) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == U32.add(rl, i) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == U32.add(rl, i) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == U32.add(rl, i) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      link.op(o, x, y, i, rl, n, vs, v, z, a, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == U32.add(rl, i) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == U32.add(rl, i) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == U32.add(rl, i) : U32}, h)

def or.case(a: Bool, +b: Bool, -P: Type, h: Yes(a || b), f: Yes(a) -> P, g: Yes(b) -> P) -> P:
  match a:
    case True{}:
      f(h)
    case False{}:
      g(h)

def here(+a: Nat) -> Yes(Nat.is_le(a, a) && Nat.is_lt(a, Nat.add(a, 1n))):
  %Equal.sym(Nat, Nat.add(a, 1n), 1n+a, K.add.comm(a, 1n)) : Yes(Nat.is_le(a, a) && Nat.is_lt(a, _))
  K.and.i(Nat.is_le(a, a), Nat.is_lt(a, 1n+a), K.le.refl(a), K.le.lt(a, 1n+a, K.le.refl(1n+a)))

# whether the word j is the one word x
def At(+x: U32, +j: U32) -> Bool:
  Nat.is_le(U32.to_nat(x), U32.to_nat(j)) && Nat.is_lt(U32.to_nat(j), Nat.add(U32.to_nat(x), 1n))

def alone(a: Bool, h: Yes(a)) -> Yes(a || False{}):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def writes.of(+e: Sh.Exp, +b: U32, +rl: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Rel(), rl), h: Yes(Is.word(e)), +g: Ev(e, n, vs, v, z)) -> Yes(Tt.Writes(Words(b, rl), 0, U32.add(b, z))):
  +w = U32.add(b, U32.add(rl, G.At.full()))
  %Equal.sym(U32, z, U32.add(rl, G.At.full()), is.link(e, G.At.full(), rl, n, vs, v, z, a, h, g)) : Yes(Tt.Writes(Words(b, rl), 0, U32.add(b, _)))
  alone(At(w, w), here(U32.to_nat(w)))

def writes.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +b: U32, +rl: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Rel(), rl), +c: S.Vars.has(vs, G.Base(), b), +h: Yes(Is.add(o) && (Is.var(x, G.Base()) && Is.word(y))), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> Yes(Tt.Writes(Words(b, rl), 0, z)):
  +h1 = K.and.r(Is.add(o), Is.var(x, G.Base()) && Is.word(y), h)
  both(Yes(Tt.Writes(Words(b, rl), 0, z)), o, x, y, n, vs, v, z, g, +p => +q => gx => gy => t =>
    (%K.some.inj(U32, U32.add(p, q), z, (%is.add(o, K.and.l(Is.add(o), Is.var(x, G.Base()) && Is.word(y), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; t)) : Yes(Tt.Writes(Words(b, rl), 0, _));
      %Equal.sym(U32, p, b, is.var(x, G.Base(), n, vs, v, p, b, c, K.and.l(Is.var(x, G.Base()), Is.word(y), h1), gx)) : Yes(Tt.Writes(Words(b, rl), 0, U32.add(_, q)));
      writes.of(y, b, rl, n, vs, v, q, a, K.and.r(Is.var(x, G.Base()), Is.word(y), h1), gy)))

def writes(e: Sh.Exp, +b: U32, +rl: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Rel(), rl), +c: S.Vars.has(vs, G.Base(), b), h: Yes(Is.own(e)), g: Ev(e, n, vs, v, z)) -> Yes(Tt.Writes(Words(b, rl), 0, z)):
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff(Yes(Tt.Writes(Words(b, rl), 0, z)), h)
    case Sh.Exp.var{_} h g:
      K.ff(Yes(Tt.Writes(Words(b, rl), 0, z)), h)
    case Sh.Exp.at{_, _} h g:
      K.ff(Yes(Tt.Writes(Words(b, rl), 0, z)), h)
    case Sh.Exp.op{+o, +x, +y} h g:
      writes.op(o, x, y, b, rl, n, vs, v, z, a, c, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff(Yes(Tt.Writes(Words(b, rl), 0, z)), h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff(Yes(Tt.Writes(Words(b, rl), 0, z)), h)
    case Sh.Exp.lane{} h g:
      K.ff(Yes(Tt.Writes(Words(b, rl), 0, z)), h)

# What is known of the variables
# ------------------------------

# a variable, and its value when it is known
type Fact is Data:
  Fact{i: U32, m: Maybe<&2, U32>}

def Facts() -> Data:
  List<&2, Fact>

def Fact.now(x: Fact, +vs: Xs()) -> Data:
  match x:
    case Fact{+i, Some{+y}}:
      S.Vars.has(vs, i, y)
    case Fact{+i, None{}}:
      Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0)))

def Facts.now(fs: Facts(), +vs: Xs()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Fact.now(x, vs), Facts.now(rest, vs))

def Look(fs: Facts(), +i: U32) -> Maybe<&2, U32>:
  match fs:
    case Nil{}:
      None{}
    case Con{Fact{j, m}, rest}:
      Bool.pick(Mu(), U32.is_eq(j, i), m, Look(rest, i))

def Learn(fs: Facts(), +i: U32, +m: Maybe<&2, U32>) -> Facts():
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{+j, k}, rest}:
      Con{Fact{j, Bool.pick(Mu(), U32.is_eq(j, i), m, k)}, Learn(rest, i, m)}

# y has at most one bit
def Small(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, _, y}:
      Is.and(o) && Is.k(y, 1)
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

# Tests that are known on a way
# ----------------------------

# first: whether the turn is the end of a collection, a goto whose first word is 1920. jumps: whether it is a goto at all. phase: whether the phase of the last entry is 3. mode: whether the mode is off. small, which is 1: whether the number of the instruction is below 71, so it is no float. past: whether the frame of the jump is the watched
# one. under says of the last one that it will be 0, once the turn has put the frame of its jump in KL
type Grd is Data:
  Grd.first{}
  Grd.jumps{}
  Grd.phase{}
  Grd.mode{}
  Grd.small{}
  Grd.past{}
  Grd.under{}

def Grds() -> Data:
  List<&2, Grd>

def Goto() -> U32:
  Ma.Op.number(Ma.Op.goto_one{})

def One() -> U32:
  Ma.Op.number(Ma.Op.jump_one{})

def Is.test(e: Sh.Exp, +i: U32, +k: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.eq(o) && (Is.var(x, i) && Is.k(y, k))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Is.first(t: Sh.Exp) -> Bool:
  match t:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.and(o) && (Is.test(x, Ma.Code(), Goto()) && Is.test(y, Ma.XHi(), 1920))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Is.pair(e: Sh.Exp, +i: U32, +j: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.eq(o) && (Is.var(x, i) && Is.var(y, j))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Is.low(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.and(o) && (Is.var(x, Ma.Code()) && Is.k(y, 127))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Is.one(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.eq(o) && (Is.low(x) && Is.k(y, One()))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

# the frame of the jump
def Is.kl(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, _, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{c, x, y}:
      Is.one(c) && (Is.var(x, Ma.XL()) && Is.var(y, Ma.YL()))
    case Sh.Exp.lane{}:
      False{}

def Kl(+c: U32, +xl: U32, +yl: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_eq(U32.and(c, 127), One())), xl, yl)

def Is.small(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.lt(o) && (Is.low(x) && Is.k(y, 71))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Grd.is(g: Grd, +e: Sh.Exp) -> Bool:
  match g:
    case Grd.first{}:
      Is.first(e)
    case Grd.jumps{}:
      Is.test(e, Ma.Code(), Goto())
    case Grd.phase{}:
      Is.test(e, G.Phase(), 3)
    case Grd.mode{}:
      Is.test(e, G.Mode(), G.Mode.off())
    case Grd.small{}:
      Is.small(e)
    case Grd.past{}:
      Is.pair(e, G.KL(), G.Watch())
    case Grd.under{}:
      False{}

# its value
def Grd.val(g: Grd) -> U32:
  match g:
    case Grd.small{}:
      1
    case Grd.first{}:
      0
    case Grd.jumps{}:
      0
    case Grd.phase{}:
      0
    case Grd.mode{}:
      0
    case Grd.past{}:
      0
    case Grd.under{}:
      0

def Grds.find(gs: Grds(), +e: Sh.Exp) -> Maybe<&2, U32>:
  match gs:
    case Nil{}:
      None{}
    case Con{+g, rest}:
      Bool.pick(Mu(), Grd.is(g, e), Some{Grd.val(g)}, Grds.find(rest, e))

def Else(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def There(+us: Xs(), +j: U32) -> Data:
  Yes(Maybe.is_some(&2, U32, Me.At(U32, us, j, 0)))

def Grd.now(g: Grd, +us: Xs()) -> Data:
  match g:
    case Grd.first{}:
      Hp.Ex(U32, c => Hp.Ex(U32, x => Gc.And(S.Vars.has(us, Ma.Code(), c), Gc.And(S.Vars.has(us, Ma.XHi(), x), No(U32.is_eq(c, Goto()) && U32.is_eq(x, 1920))))))
    case Grd.jumps{}:
      Hp.Ex(U32, c => Gc.And(S.Vars.has(us, Ma.Code(), c), No(U32.is_eq(c, Goto()))))
    case Grd.phase{}:
      Hp.Ex(U32, p => Gc.And(S.Vars.has(us, G.Phase(), p), No(U32.is_eq(p, 3))))
    case Grd.mode{}:
      Hp.Ex(U32, p => Gc.And(S.Vars.has(us, G.Mode(), p), No(U32.is_eq(p, G.Mode.off()))))
    case Grd.small{}:
      Hp.Ex(U32, c => Gc.And(S.Vars.has(us, Ma.Code(), c), Yes(U32.is_lt(U32.and(c, 127), 71))))
    case Grd.past{}:
      Hp.Ex(U32, k => Hp.Ex(U32, w => Gc.And(S.Vars.has(us, G.KL(), k), Gc.And(S.Vars.has(us, G.Watch(), w), No(U32.is_eq(k, w))))))
    case Grd.under{}:
      Hp.Ex(U32, c => Hp.Ex(U32, x => Hp.Ex(U32, y => Hp.Ex(U32, w => Gc.And(Gc.And(S.Vars.has(us, Ma.Code(), c), Gc.And(S.Vars.has(us, Ma.XL(), x), S.Vars.has(us, Ma.YL(), y))), Gc.And(S.Vars.has(us, G.Watch(), w), Gc.And(No(U32.is_eq(Kl(c, x, y), w)), There(us, G.KL()))))))))

def Grds.now(gs: Grds(), +us: Xs()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{+g, rest}:
      Gc.And(Grd.now(g, us), Grds.now(rest, us))

def test.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +i: U32, +k: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +w: U32, +a: S.Vars.has(us, i, w), +h: Yes(Is.eq(o) && (Is.var(x, i) && Is.k(y, k))), g: Ev(Sh.Exp.op{o, x, y}, n, us, u, z)) -> {z == Me.Bit(U32.is_eq(w, k)) : U32}:
  +h1 = K.and.r(Is.eq(o), Is.var(x, i) && Is.k(y, k), h)
  both({z == Me.Bit(U32.is_eq(w, k)) : U32}, o, x, y, n, us, u, z, g, +p => +q => gx => gy => t =>
    (%is.var(x, i, n, us, u, p, w, a, K.and.l(Is.var(x, i), Is.k(y, k), h1), gx) : {z == Me.Bit(U32.is_eq(_, k)) : U32}; %is.k(y, k, n, us, u, q, K.and.r(Is.var(x, i), Is.k(y, k), h1), gy) : {z == Me.Bit(U32.is_eq(p, _)) : U32};
      Equal.sym(U32, Me.Bit(U32.is_eq(p, q)), z, K.some.inj(U32, Me.Bit(U32.is_eq(p, q)), z, (%is.eq(o, K.and.l(Is.eq(o), Is.var(x, i) && Is.k(y, k), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; t)))))

def test.is(e: Sh.Exp, +i: U32, +k: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +w: U32, +a: S.Vars.has(us, i, w), h: Yes(Is.test(e, i, k)), g: Ev(e, n, us, u, z)) -> {z == Me.Bit(U32.is_eq(w, k)) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(w, k)) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(w, k)) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Me.Bit(U32.is_eq(w, k)) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      test.op(o, x, y, i, k, n, us, u, z, w, a, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(w, k)) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Me.Bit(U32.is_eq(w, k)) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Me.Bit(U32.is_eq(w, k)) : U32}, h)

def and.bits(a: Bool, b: Bool, h: No(a && b)) -> {U32.and(Me.Bit(a), Me.Bit(b)) == 0 : U32}:
  match a b h:
    case True{} True{} h:
      K.ft({U32.and(Me.Bit(True{}), Me.Bit(True{})) == 0 : U32}, h)
    case True{} False{} _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} _:
      {==}

def bin.eq(+o: Sh.Bin, +a: U32, +b: U32, +z: U32, h: Yes(Is.eq(o)), t: {Me.Bin.eval(o, a, b) == Some{z} : Mu()}) -> {z == Me.Bit(U32.is_eq(a, b)) : U32}:
  Equal.sym(U32, Me.Bit(U32.is_eq(a, b)), z, K.some.inj(U32, Me.Bit(U32.is_eq(a, b)), z, (%is.eq(o, h) : {Me.Bin.eval(_, a, b) == Some{z} : Mu()}; t)))

def bin.and(+o: Sh.Bin, +a: U32, +b: U32, +z: U32, h: Yes(Is.and(o)), t: {Me.Bin.eval(o, a, b) == Some{z} : Mu()}) -> {z == U32.and(a, b) : U32}:
  Equal.sym(U32, U32.and(a, b), z, K.some.inj(U32, U32.and(a, b), z, (%is.and(o, h) : {Me.Bin.eval(_, a, b) == Some{z} : Mu()}; t)))

def bit.no(b: Bool, h: No(b)) -> {Me.Bit(b) == 0 : U32}:
  %Equal.sym(Bool, b, False{}, h) : {Me.Bit(_) == 0 : U32}
  {==}

def first.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +xh: U32, +hc: S.Vars.has(us, Ma.Code(), c), +hx: S.Vars.has(us, Ma.XHi(), xh), +q: No(U32.is_eq(c, Goto()) && U32.is_eq(xh, 1920)), +h: Yes(Is.and(o) && (Is.test(x, Ma.Code(), Goto()) && Is.test(y, Ma.XHi(), 1920))),
  g: Ev(Sh.Exp.op{o, x, y}, n, us, u, z)) -> {z == 0 : U32}:
  +h1 = K.and.r(Is.and(o), Is.test(x, Ma.Code(), Goto()) && Is.test(y, Ma.XHi(), 1920), h)
  both({z == 0 : U32}, o, x, y, n, us, u, z, g, +a => +b => gx => gy => t => Equal.trans(U32, z, U32.and(a, b), 0, bin.and(o, a, b, z, K.and.l(Is.and(o), Is.test(x, Ma.Code(), Goto()) && Is.test(y, Ma.XHi(), 1920), h), t),
    (%Equal.sym(U32, a, Me.Bit(U32.is_eq(c, Goto())), test.is(x, Ma.Code(), Goto(), n, us, u, a, c, hc, K.and.l(Is.test(x, Ma.Code(), Goto()), Is.test(y, Ma.XHi(), 1920), h1), gx)) : {U32.and(_, b) == 0 : U32};
      %Equal.sym(U32, b, Me.Bit(U32.is_eq(xh, 1920)), test.is(y, Ma.XHi(), 1920, n, us, u, b, xh, hx, K.and.r(Is.test(x, Ma.Code(), Goto()), Is.test(y, Ma.XHi(), 1920), h1), gy)) : {U32.and(Me.Bit(U32.is_eq(c, Goto())), _) == 0 : U32};
      and.bits(U32.is_eq(c, Goto()), U32.is_eq(xh, 1920), q))))

def first(t: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +xh: U32, +hc: S.Vars.has(us, Ma.Code(), c), +hx: S.Vars.has(us, Ma.XHi(), xh), +q: No(U32.is_eq(c, Goto()) && U32.is_eq(xh, 1920)), h: Yes(Is.first(t)), g: Ev(t, n, us, u, z)) -> {z == 0 : U32}:
  match t h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == 0 : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == 0 : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == 0 : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      first.op(o, x, y, n, us, u, z, c, xh, hc, hx, q, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == 0 : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == 0 : U32}, h)

def pair.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +i: U32, +j: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +p: U32, +q: U32, +a: S.Vars.has(us, i, p), +b: S.Vars.has(us, j, q), +h: Yes(Is.eq(o) && (Is.var(x, i) && Is.var(y, j))), g: Ev(Sh.Exp.op{o, x, y}, n, us, u, z)) -> {z == Me.Bit(U32.is_eq(p, q)) : U32}:
  +h1 = K.and.r(Is.eq(o), Is.var(x, i) && Is.var(y, j), h)
  both({z == Me.Bit(U32.is_eq(p, q)) : U32}, o, x, y, n, us, u, z, g, +k => +l => gx => gy => t =>
    (%is.var(x, i, n, us, u, k, p, a, K.and.l(Is.var(x, i), Is.var(y, j), h1), gx) : {z == Me.Bit(U32.is_eq(_, q)) : U32}; %is.var(y, j, n, us, u, l, q, b, K.and.r(Is.var(x, i), Is.var(y, j), h1), gy) : {z == Me.Bit(U32.is_eq(k, _)) : U32};
      bin.eq(o, k, l, z, K.and.l(Is.eq(o), Is.var(x, i) && Is.var(y, j), h), t)))

def pair(e: Sh.Exp, +i: U32, +j: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +p: U32, +q: U32, +a: S.Vars.has(us, i, p), +b: S.Vars.has(us, j, q), h: Yes(Is.pair(e, i, j)), g: Ev(e, n, us, u, z)) -> {z == Me.Bit(U32.is_eq(p, q)) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(p, q)) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(p, q)) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Me.Bit(U32.is_eq(p, q)) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      pair.op(o, x, y, i, j, n, us, u, z, p, q, a, b, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(p, q)) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Me.Bit(U32.is_eq(p, q)) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Me.Bit(U32.is_eq(p, q)) : U32}, h)

def low.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +a: S.Vars.has(us, Ma.Code(), c), +h: Yes(Is.and(o) && (Is.var(x, Ma.Code()) && Is.k(y, 127))), g: Ev(Sh.Exp.op{o, x, y}, n, us, u, z)) -> {z == U32.and(c, 127) : U32}:
  +h1 = K.and.r(Is.and(o), Is.var(x, Ma.Code()) && Is.k(y, 127), h)
  both({z == U32.and(c, 127) : U32}, o, x, y, n, us, u, z, g, +k => +l => gx => gy => t =>
    (%is.var(x, Ma.Code(), n, us, u, k, c, a, K.and.l(Is.var(x, Ma.Code()), Is.k(y, 127), h1), gx) : {z == U32.and(_, 127) : U32}; %is.k(y, 127, n, us, u, l, K.and.r(Is.var(x, Ma.Code()), Is.k(y, 127), h1), gy) : {z == U32.and(k, _) : U32};
      bin.and(o, k, l, z, K.and.l(Is.and(o), Is.var(x, Ma.Code()) && Is.k(y, 127), h), t)))

def low(e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +a: S.Vars.has(us, Ma.Code(), c), h: Yes(Is.low(e)), g: Ev(e, n, us, u, z)) -> {z == U32.and(c, 127) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == U32.and(c, 127) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == U32.and(c, 127) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == U32.and(c, 127) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      low.op(o, x, y, n, us, u, z, c, a, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == U32.and(c, 127) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == U32.and(c, 127) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == U32.and(c, 127) : U32}, h)

def small.lt(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +a: S.Vars.has(us, Ma.Code(), c), +q: Yes(U32.is_lt(U32.and(c, 127), 71)), +h: Yes(Is.lt(o) && (Is.low(x) && Is.k(y, 71))), g: Ev(Sh.Exp.op{o, x, y}, n, us, u, z)) -> {z == 1 : U32}:
  +h1 = K.and.r(Is.lt(o), Is.low(x) && Is.k(y, 71), h)
  both({z == 1 : U32}, o, x, y, n, us, u, z, g, +k => +l => gx => gy => t =>
    (+t2 = {(%is.lt(o, K.and.l(Is.lt(o), Is.low(x) && Is.k(y, 71), h)) : {Me.Bin.eval(_, k, l) == Some{z} : Mu()}; t) : {Some{Me.Bit(U32.is_lt(k, l))} == Some{z} : Mu()}};
      Equal.trans(U32, z, Me.Bit(U32.is_lt(k, l)), 1, Equal.sym(U32, Me.Bit(U32.is_lt(k, l)), z, K.some.inj(U32, Me.Bit(U32.is_lt(k, l)), z, t2)),
        (%Equal.sym(U32, k, U32.and(c, 127), low(x, n, us, u, k, c, a, K.and.l(Is.low(x), Is.k(y, 71), h1), gx)) : {Me.Bit(U32.is_lt(_, l)) == 1 : U32}; %Equal.sym(U32, l, 71, is.k(y, 71, n, us, u, l, K.and.r(Is.low(x), Is.k(y, 71), h1), gy)) : {Me.Bit(U32.is_lt(U32.and(c, 127), _)) == 1 : U32};
          %Equal.sym(Bool, U32.is_lt(U32.and(c, 127), 71), True{}, q) : {Me.Bit(_) == 1 : U32}; {==}))))

def small.is(e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +a: S.Vars.has(us, Ma.Code(), c), +q: Yes(U32.is_lt(U32.and(c, 127), 71)), h: Yes(Is.small(e)), g: Ev(e, n, us, u, z)) -> {z == 1 : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == 1 : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == 1 : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == 1 : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      small.lt(o, x, y, n, us, u, z, c, a, q, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == 1 : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == 1 : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == 1 : U32}, h)

# LEMMA: a test of the list has its value
def grd(g: Grd, +e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, w: Grd.now(g, us), h: Yes(Grd.is(g, e)), ev: Ev(e, n, us, u, z)) -> {z == Grd.val(g) : U32}:
  match g w h:
    case Grd.first{} Tuple{+c, Tuple{+x, Tuple{+a, Tuple{+b, +q}}}} h:
      first(e, n, us, u, z, c, x, a, b, q, h, ev)
    case Grd.jumps{} Tuple{+c, Tuple{+a, +q}} h:
      Equal.trans(U32, z, Me.Bit(U32.is_eq(c, Goto())), 0, test.is(e, Ma.Code(), Goto(), n, us, u, z, c, a, h, ev), bit.no(U32.is_eq(c, Goto()), q))
    case Grd.phase{} Tuple{+p, Tuple{+a, +q}} h:
      Equal.trans(U32, z, Me.Bit(U32.is_eq(p, 3)), 0, test.is(e, G.Phase(), 3, n, us, u, z, p, a, h, ev), bit.no(U32.is_eq(p, 3), q))
    case Grd.mode{} Tuple{+p, Tuple{+a, +q}} h:
      Equal.trans(U32, z, Me.Bit(U32.is_eq(p, G.Mode.off())), 0, test.is(e, G.Mode(), G.Mode.off(), n, us, u, z, p, a, h, ev), bit.no(U32.is_eq(p, G.Mode.off()), q))
    case Grd.past{} Tuple{+k, Tuple{+w0, Tuple{+a, Tuple{+b, +q}}}} h:
      Equal.trans(U32, z, Me.Bit(U32.is_eq(k, w0)), 0, pair(e, G.KL(), G.Watch(), n, us, u, z, k, w0, a, b, h, ev), bit.no(U32.is_eq(k, w0), q))
    case Grd.under{} _ h:
      K.ff({z == 0 : U32}, h)
    case Grd.small{} Tuple{+c, Tuple{+a, +q}} h:
      small.is(e, n, us, u, z, c, a, q, h, ev)

def find.pick(b: Bool, m: Maybe<&2, U32>, +x: U32, +z: U32, h: Yes(b) -> {z == x : U32}, g: Right(m, z)) -> Right(Bool.pick(Mu(), b, Some{x}, m), z):
  match b:
    case True{}:
      h({==})
    case False{}:
      g

def grds(gs: Grds(), +e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, w: Grds.now(gs, us), +ev: Ev(e, n, us, u, z)) -> Right(Grds.find(gs, e), z):
  match gs w:
    case Nil{} _:
      Unit{}
    case Con{+g, +rest} Tuple{+a, r}:
      find.pick(Grd.is(g, e), Grds.find(rest, e), Grd.val(g), z, k => grd(g, e, n, us, u, z, a, k, ev), grds(rest, e, n, us, u, z, r, ev))

def else(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +z: U32, h: Right(a, z), g: Right(b, z)) -> Right(Else(a, b), z):
  match a h:
    case Some{_} h:
      h
    case None{} _:
      g

# the value of an operation. An and with 0 is 0, and no number from 1 on is less than one bit
def Val.op(+o: Sh.Bin, +y: Sh.Exp, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a b:
    case Some{p} Some{q}:
      Me.Bin.eval(o, p, q)
    case Some{+p} None{}:
      Bool.pick(Mu(), (Is.and(o) && U32.is_eq(p, 0)) || (Is.lt(o) && (Bool.not(U32.is_eq(p, 0)) && Small(y))), Some{0}, None{})
    case None{} Some{q}:
      Bool.pick(Mu(), Is.and(o) && U32.is_eq(q, 0), Some{0}, None{})
    case None{} None{}:
      None{}

def Val(e: Sh.Exp, +gs: Grds(), +fs: Facts()) -> Maybe<&2, U32>:
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{i}:
      Look(fs, i)
    case Sh.Exp.at{_, _}:
      None{}
    case Sh.Exp.op{+o, +x, +y}:
      Else(Grds.find(gs, Sh.Exp.op{o, x, y}), Val.op(o, y, Val(x, gs, fs), Val(y, gs, fs)))
    case Sh.Exp.ones{_}:
      None{}
    case Sh.Exp.pick{_, _, _}:
      None{}
    case Sh.Exp.lane{}:
      None{}

# the value that is found is right
def Right(m: Maybe<&2, U32>, +z: U32) -> Data:
  match m:
    case Some{x}:
      {z == x : U32}
    case None{}:
      Unit

def look.pick(b: Bool, +j: U32, +i: U32, m: Maybe<&2, U32>, +rest: Facts(), +vs: Xs(), +z: U32, +e: {U32.is_eq(j, i) == b : Bool}, h: Fact.now(Fact{j, m}, vs), g: S.Vars.has(vs, i, z), next: Right(Look(rest, i), z)) -> Right(Bool.pick(Mu(), b, m, Look(rest, i)), z):
  match b m h:
    case True{} None{} _:
      Unit{}
    case True{} Some{+y} h:
      K.some.inj(U32, z, y, Equal.trans(Mu(), Some{z}, Me.At(U32, vs, i, 0), Some{y}, Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{z}, g), (%Uu.u32.eq(j, i, e) : S.Vars.has(vs, _, y); h)))
    case False{} _ _:
      next

def look(fs: Facts(), +i: U32, +vs: Xs(), +z: U32, h: Facts.now(fs, vs), +g: S.Vars.has(vs, i, z)) -> Right(Look(fs, i), z):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Fact{+j, +m}, +rest} Tuple{a, r}:
      look.pick(U32.is_eq(j, i), j, i, m, rest, vs, z, {==}, a, g, look(rest, i, vs, z, r, g))

def one.nat(n: Nat, +p: U32, e: {U32.to_nat(p) == n : Nat}, l: {Nat.is_lt(n, 1n) == True{} : Bool}) -> {p == 0 : U32}:
  match n e l:
    case 0n e _:
      H.u32.same(p, 0, e)
    case 1n++m _ l:
      K.lt.zero({p == 0 : U32}, m, l)

def lt.bit(b: Bool, +p: U32, e: {U32.is_lt(p, Bool.to_u32(b)) == True{} : Bool}) -> {p == 0 : U32}:
  match b e:
    case True{} e:
      one.nat(U32.to_nat(p), p, {==}, Q.lt.nat(p, 1, e))
    case False{} e:
      K.lt.zero({p == 0 : U32}, U32.to_nat(p), Q.lt.nat(p, 0, e))

def lt.no(b: Bool, +p: U32, +b0: Bool, e: {U32.is_lt(p, Bool.to_u32(b0)) == b : Bool}, h: No(U32.is_eq(p, 0))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd(No(True{}), H.u32.self(p, 0, lt.bit(b0, p, e), h))

# a number from 1 on is not less than one bit
def bit.lt(+b: Bool, +p: U32, h: No(U32.is_eq(p, 0))) -> No(U32.is_lt(p, Bool.to_u32(b))):
  lt.no(U32.is_lt(p, Bool.to_u32(b)), p, b, {==}, h)

def zero.if(b: Bool, +z: U32, h: {b == True{} : Bool} -> {z == 0 : U32}) -> Right(Bool.pick(Mu(), b, Some{0}, None{}), z):
  match b:
    case True{}:
      h({==})
    case False{}:
      Unit{}

def not.yes(b: Bool, h: Yes(Bool.not(b))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff(No(True{}), h)

def agree(m: Maybe<&2, U32>, +z: U32, h: {m == Some{z} : Mu()}) -> Right(m, z):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      Equal.sym(U32, x, z, K.some.inj(U32, x, z, h))

def and.left(+o: Sh.Bin, +a: U32, +b: U32, +z: U32, +x: {a == 0 : U32}, o1: Yes(Is.and(o)), t: {Me.Bin.eval(o, a, b) == Some{z} : Mu()}) -> {z == 0 : U32}:
  +t2 = {(%is.and(o, o1) : {Me.Bin.eval(_, a, b) == Some{z} : Mu()}; t) : {Some{U32.and(a, b)} == Some{z} : Mu()}}
  Equal.trans(U32, z, U32.and(a, b), 0, Equal.sym(U32, U32.and(a, b), z, K.some.inj(U32, U32.and(a, b), z, t2)), (%Equal.sym(U32, a, 0, x) : {U32.and(_, b) == 0 : U32}; Cf.zero.and(b)))

def and.right(+o: Sh.Bin, +a: U32, +b: U32, +z: U32, +x: {b == 0 : U32}, o1: Yes(Is.and(o)), t: {Me.Bin.eval(o, a, b) == Some{z} : Mu()}) -> {z == 0 : U32}:
  +t2 = {(%is.and(o, o1) : {Me.Bin.eval(_, a, b) == Some{z} : Mu()}; t) : {Some{U32.and(a, b)} == Some{z} : Mu()}}
  Equal.trans(U32, z, U32.and(a, b), 0, Equal.sym(U32, U32.and(a, b), z, K.some.inj(U32, U32.and(a, b), z, t2)), (%Equal.sym(U32, b, 0, x) : {U32.and(a, _) == 0 : U32}; Hf.u32.and.zero(a)))

# one bit
def small.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +h: Yes(Is.and(o) && Is.k(y, 1)), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32}):
  both((Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32})), o, x, y, n, vs, v, z, g, +a => +b => gx => gy => t => (Uu.Bit(a),
    (+t2 = {(%is.and(o, K.and.l(Is.and(o), Is.k(y, 1), h)) : {Me.Bin.eval(_, a, b) == Some{z} : Mu()}; t) : {Some{U32.and(a, b)} == Some{z} : Mu()}};
      Equal.trans(U32, z, U32.and(a, b), Bool.to_u32(Uu.Bit(a)), Equal.sym(U32, U32.and(a, b), z, K.some.inj(U32, U32.and(a, b), z, t2)),
        (%Equal.sym(U32, b, 1, is.k(y, 1, n, vs, v, b, K.and.r(Is.and(o), Is.k(y, 1), h), gy)) : {U32.and(a, _) == Bool.to_u32(Uu.Bit(a)) : U32}; Uu.and.one(a))))))

def small(e: Sh.Exp, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, h: Yes(Small(e)), g: Ev(e, n, vs, v, z)) -> Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32}):
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff((Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32})), h)
    case Sh.Exp.var{_} h g:
      K.ff((Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32})), h)
    case Sh.Exp.at{_, _} h g:
      K.ff((Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32})), h)
    case Sh.Exp.op{+o, +x, +y} h g:
      small.op(o, x, y, n, vs, v, z, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff((Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32})), h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff((Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32})), h)
    case Sh.Exp.lane{} h g:
      K.ff((Hp.Ex(Bool, b => {z == Bool.to_u32(b) : U32})), h)

def lt.left(+o: Sh.Bin, +p: U32, +a: U32, +b: U32, +z: U32, +x: {a == p : U32}, o1: Yes(Is.lt(o)), +nz: No(U32.is_eq(p, 0)), s: Hp.Ex(Bool, c => {b == Bool.to_u32(c) : U32}), t: {Me.Bin.eval(o, a, b) == Some{z} : Mu()}) -> {z == 0 : U32}:
  match s:
    case Tuple{+c, +e}:
      +t2 = {(%is.lt(o, o1) : {Me.Bin.eval(_, a, b) == Some{z} : Mu()}; t) : {Some{Me.Bit(U32.is_lt(a, b))} == Some{z} : Mu()}}
      Equal.trans(U32, z, Me.Bit(U32.is_lt(a, b)), 0, Equal.sym(U32, Me.Bit(U32.is_lt(a, b)), z, K.some.inj(U32, Me.Bit(U32.is_lt(a, b)), z, t2)),
        (%Equal.sym(U32, a, p, x) : {Me.Bit(U32.is_lt(_, b)) == 0 : U32}; %Equal.sym(U32, b, Bool.to_u32(c), e) : {Me.Bit(U32.is_lt(p, _)) == 0 : U32}; %Equal.sym(Bool, U32.is_lt(p, Bool.to_u32(c)), False{}, bit.lt(c, p, nz)) : {Me.Bit(_) == 0 : U32}; {==}))

def val.op(+o: Sh.Bin, +y: Sh.Exp, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: U32, +b: U32, p: Maybe<&2, U32>, q: Maybe<&2, U32>, hp: Right(p, a), hq: Right(q, b), gy: Ev(y, n, vs, v, b), +t: {Me.Bin.eval(o, a, b) == Some{z} : Mu()}) -> Right(Val.op(o, y, p, q), z):
  match p q hp hq:
    case Some{+p} Some{+q} +hp +hq:
      agree(Me.Bin.eval(o, p, q), z, (%hp : {Me.Bin.eval(o, _, q) == Some{z} : Mu()}; %hq : {Me.Bin.eval(o, a, _) == Some{z} : Mu()}; t))
    case Some{+p} None{} +hp _:
      zero.if((Is.and(o) && U32.is_eq(p, 0)) || (Is.lt(o) && (Bool.not(U32.is_eq(p, 0)) && Small(y))), z, h => or.case(Is.and(o) && U32.is_eq(p, 0), Is.lt(o) && (Bool.not(U32.is_eq(p, 0)) && Small(y)), {z == 0 : U32}, h,
        +i => and.left(o, a, b, z, Equal.trans(U32, a, p, 0, hp, Uu.u32.eq(p, 0, K.and.r(Is.and(o), U32.is_eq(p, 0), i))), K.and.l(Is.and(o), U32.is_eq(p, 0), i), t),
        +i => (+k = {K.and.r(Is.lt(o), Bool.not(U32.is_eq(p, 0)) && Small(y), i) : Yes(Bool.not(U32.is_eq(p, 0)) && Small(y))};
          lt.left(o, p, a, b, z, hp, K.and.l(Is.lt(o), Bool.not(U32.is_eq(p, 0)) && Small(y), i), not.yes(U32.is_eq(p, 0), K.and.l(Bool.not(U32.is_eq(p, 0)), Small(y), k)), small(y, n, vs, v, b, K.and.r(Bool.not(U32.is_eq(p, 0)), Small(y), k), gy), t))))
    case None{} Some{+q} _ +hq:
      zero.if(Is.and(o) && U32.is_eq(q, 0), z, +i => and.right(o, a, b, z, Equal.trans(U32, b, q, 0, hq, Uu.u32.eq(q, 0, K.and.r(Is.and(o), U32.is_eq(q, 0), i))), K.and.l(Is.and(o), U32.is_eq(q, 0), i), t))
    case None{} None{} _ _:
      Unit{}

# LEMMA: a value that is found is the value of the expression
def val(e: Sh.Exp, +gs: Grds(), +fs: Facts(), +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +w: Grds.now(gs, vs), +h: Facts.now(fs, vs), +g: Ev(e, n, vs, v, z)) -> Right(Val(e, gs, fs), z):
  match e g:
    case Sh.Exp.k{+x} g:
      Equal.sym(U32, x, z, K.some.inj(U32, x, z, g))
    case Sh.Exp.var{+i} g:
      look(fs, i, vs, z, h, g)
    case Sh.Exp.at{_, _} g:
      Unit{}
    case Sh.Exp.op{+o, +x, +y} +g:
      else(Grds.find(gs, Sh.Exp.op{o, x, y}), Val.op(o, y, Val(x, gs, fs), Val(y, gs, fs)), z, grds(gs, Sh.Exp.op{o, x, y}, n, vs, v, z, w, g),
        both(Right(Val.op(o, y, Val(x, gs, fs), Val(y, gs, fs)), z), o, x, y, n, vs, v, z, g, +a => +b => +gx => +gy => t => val.op(o, y, n, vs, v, z, a, b, Val(x, gs, fs), Val(y, gs, fs), val(x, gs, fs, n, vs, v, a, w, h, gx), val(y, gs, fs, n, vs, v, b, w, h, gy), gy, t)))
    case Sh.Exp.ones{_} g:
      Unit{}
    case Sh.Exp.pick{_, _, _} g:
      Unit{}
    case Sh.Exp.lane{} g:
      Unit{}

# The states of a way
# -------------------

# clean: it wrote no other words than Words, and it set none of Kept. gs: the tests that are 0; fs: the variables that are known
type St is Data:
  St{clean: Bool, gs: List<&2, Grd>, fs: List<&2, Fact>}

def Sts() -> Data:
  List<&2, St>

# what the save reads, and what Fixed, Words and Lo of ./lanes_lane.bend read and set
def Kept() -> Xs():
  [G.Rel(), G.Base(), G.Fc(), G.Ready(), G.Bank(), G.Me(), G.Aside(), G.Vars(), G.Turns(), Ma.Two(), G.On(), G.Mode(), G.Piece(), G.Lo(), 87]

# where the turn began, behind its head: its variables and buffers, and the place of its links
type Amb is Data:
  Amb{ws: List<&2, U32>, v: Mm.Buffers, b: U32, rl: U32}

def Amb.right(a: Amb) -> Data:
  match a:
    case Amb{+ws, _, +b, +rl}:
      Gc.And(S.Vars.has(ws, G.Rel(), rl), S.Vars.has(ws, G.Base(), b))

def Stay(js: Xs(), +ws: Xs(), +us: Xs()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And({Me.At(U32, us, j, 0) == Me.At(U32, ws, j, 0) : Mu()}, Stay(rest, ws, us))

# the link that a turn may write
def Spot(+b: U32, +rl: U32) -> U32:
  U32.add(b, U32.add(rl, G.At.full()))

# what the turn may leave in this link: what was there, 0, or 1
def Bits(+j: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt({Me.Read(u, 0, j) == Me.Read(v, 0, j) : Mu()}, Gc.Alt({Me.Read(u, 0, j) == Some{0} : Mu()}, {Me.Read(u, 0, j) == Some{1} : Mu()}))

def Clean(+a: Amb, +us: Xs(), +u: Mm.Buffers) -> Data:
  match a:
    case Amb{+ws, +v, +b, +rl}:
      Gc.And(Stay(Kept(), ws, us), Gc.And(Sa.From(Words(b, rl), v, u), Bits(Spot(b, rl), v, u)))

def St.now(+a: Amb, x: St, +us: Xs(), +u: Mm.Buffers) -> Data:
  match x:
    case St{+cl, +gs, +fs}:
      Gc.And(Facts.now(fs, us), Gc.And(Gc.Alt(No(cl), Clean(a, us, u)), Grds.now(gs, us)))

def Now(+a: Amb, xs: Sts(), +us: Xs(), +u: Mm.Buffers) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt(St.now(a, x, us, u), Now(a, rest, us, u))

def app(xs: Sts(), +ys: Sts()) -> Sts():
  List.append(&2, St, xs, ys)

def now.l(xs: Sts(), +ys: Sts(), +a: Amb, +us: Xs(), +u: Mm.Buffers, h: Now(a, xs, us, u)) -> Now(a, app(xs, ys), us, u):
  match xs h:
    case Nil{} e:
      Empty.absurd(Now(a, app(Nil{}, ys), us, u), e)
    case Con{_, _} Inl{x}:
      Inl{x}
    case Con{_, +rest} Inr{r}:
      Inr{now.l(rest, ys, a, us, u, r)}

def now.r(xs: Sts(), +ys: Sts(), +a: Amb, +us: Xs(), +u: Mm.Buffers, h: Now(a, ys, us, u)) -> Now(a, app(xs, ys), us, u):
  match xs:
    case Nil{}:
      h
    case Con{_, +rest}:
      Inr{now.r(rest, ys, a, us, u, h)}

# Each state once
# ---------------

def May.same(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      U32.is_eq(x, y)
    case None{} Some{_}:
      False{}
    case Some{_} None{}:
      False{}

def Facts.same(xs: Facts(), ys: Facts()) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{_, _}:
      False{}
    case Con{_, _} Nil{}:
      False{}
    case Con{Fact{i, m}, r} Con{Fact{j, k}, t}:
      U32.is_eq(i, j) && (May.same(m, k) && Facts.same(r, t))

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case True{} False{}:
      False{}
    case False{} True{}:
      False{}

def Grd.num(g: Grd) -> Nat:
  match g:
    case Grd.first{}:
      0n
    case Grd.jumps{}:
      1n
    case Grd.phase{}:
      2n
    case Grd.past{}:
      3n
    case Grd.under{}:
      4n
    case Grd.mode{}:
      5n
    case Grd.small{}:
      6n

def Grds.same(xs: Grds(), ys: Grds()) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{_, _}:
      False{}
    case Con{_, _} Nil{}:
      False{}
    case Con{x, r} Con{y, t}:
      Nat.is_eq(Grd.num(x), Grd.num(y)) && Grds.same(r, t)

def grd.same(x: Grd, y: Grd, h: Yes(Nat.is_eq(Grd.num(x), Grd.num(y)))) -> {x == y : Grd}:
  match x y h:
    case Grd.first{} Grd.first{} _:
      {==}
    case Grd.first{} Grd.jumps{} h:
      K.ff({Grd.first{} == Grd.jumps{} : Grd}, h)
    case Grd.first{} Grd.phase{} h:
      K.ff({Grd.first{} == Grd.phase{} : Grd}, h)
    case Grd.first{} Grd.past{} h:
      K.ff({Grd.first{} == Grd.past{} : Grd}, h)
    case Grd.first{} Grd.under{} h:
      K.ff({Grd.first{} == Grd.under{} : Grd}, h)
    case Grd.first{} Grd.mode{} h:
      K.ff({Grd.first{} == Grd.mode{} : Grd}, h)
    case Grd.first{} Grd.small{} h:
      K.ff({Grd.first{} == Grd.small{} : Grd}, h)
    case Grd.jumps{} Grd.first{} h:
      K.ff({Grd.jumps{} == Grd.first{} : Grd}, h)
    case Grd.jumps{} Grd.jumps{} _:
      {==}
    case Grd.jumps{} Grd.phase{} h:
      K.ff({Grd.jumps{} == Grd.phase{} : Grd}, h)
    case Grd.jumps{} Grd.past{} h:
      K.ff({Grd.jumps{} == Grd.past{} : Grd}, h)
    case Grd.jumps{} Grd.under{} h:
      K.ff({Grd.jumps{} == Grd.under{} : Grd}, h)
    case Grd.jumps{} Grd.mode{} h:
      K.ff({Grd.jumps{} == Grd.mode{} : Grd}, h)
    case Grd.jumps{} Grd.small{} h:
      K.ff({Grd.jumps{} == Grd.small{} : Grd}, h)
    case Grd.phase{} Grd.first{} h:
      K.ff({Grd.phase{} == Grd.first{} : Grd}, h)
    case Grd.phase{} Grd.jumps{} h:
      K.ff({Grd.phase{} == Grd.jumps{} : Grd}, h)
    case Grd.phase{} Grd.phase{} _:
      {==}
    case Grd.phase{} Grd.past{} h:
      K.ff({Grd.phase{} == Grd.past{} : Grd}, h)
    case Grd.phase{} Grd.under{} h:
      K.ff({Grd.phase{} == Grd.under{} : Grd}, h)
    case Grd.phase{} Grd.mode{} h:
      K.ff({Grd.phase{} == Grd.mode{} : Grd}, h)
    case Grd.phase{} Grd.small{} h:
      K.ff({Grd.phase{} == Grd.small{} : Grd}, h)
    case Grd.past{} Grd.first{} h:
      K.ff({Grd.past{} == Grd.first{} : Grd}, h)
    case Grd.past{} Grd.jumps{} h:
      K.ff({Grd.past{} == Grd.jumps{} : Grd}, h)
    case Grd.past{} Grd.phase{} h:
      K.ff({Grd.past{} == Grd.phase{} : Grd}, h)
    case Grd.past{} Grd.past{} _:
      {==}
    case Grd.past{} Grd.under{} h:
      K.ff({Grd.past{} == Grd.under{} : Grd}, h)
    case Grd.past{} Grd.mode{} h:
      K.ff({Grd.past{} == Grd.mode{} : Grd}, h)
    case Grd.past{} Grd.small{} h:
      K.ff({Grd.past{} == Grd.small{} : Grd}, h)
    case Grd.under{} Grd.first{} h:
      K.ff({Grd.under{} == Grd.first{} : Grd}, h)
    case Grd.under{} Grd.jumps{} h:
      K.ff({Grd.under{} == Grd.jumps{} : Grd}, h)
    case Grd.under{} Grd.phase{} h:
      K.ff({Grd.under{} == Grd.phase{} : Grd}, h)
    case Grd.under{} Grd.past{} h:
      K.ff({Grd.under{} == Grd.past{} : Grd}, h)
    case Grd.under{} Grd.under{} _:
      {==}
    case Grd.under{} Grd.mode{} h:
      K.ff({Grd.under{} == Grd.mode{} : Grd}, h)
    case Grd.under{} Grd.small{} h:
      K.ff({Grd.under{} == Grd.small{} : Grd}, h)
    case Grd.mode{} Grd.first{} h:
      K.ff({Grd.mode{} == Grd.first{} : Grd}, h)
    case Grd.mode{} Grd.jumps{} h:
      K.ff({Grd.mode{} == Grd.jumps{} : Grd}, h)
    case Grd.mode{} Grd.phase{} h:
      K.ff({Grd.mode{} == Grd.phase{} : Grd}, h)
    case Grd.mode{} Grd.past{} h:
      K.ff({Grd.mode{} == Grd.past{} : Grd}, h)
    case Grd.mode{} Grd.under{} h:
      K.ff({Grd.mode{} == Grd.under{} : Grd}, h)
    case Grd.mode{} Grd.mode{} _:
      {==}
    case Grd.mode{} Grd.small{} h:
      K.ff({Grd.mode{} == Grd.small{} : Grd}, h)
    case Grd.small{} Grd.first{} h:
      K.ff({Grd.small{} == Grd.first{} : Grd}, h)
    case Grd.small{} Grd.jumps{} h:
      K.ff({Grd.small{} == Grd.jumps{} : Grd}, h)
    case Grd.small{} Grd.phase{} h:
      K.ff({Grd.small{} == Grd.phase{} : Grd}, h)
    case Grd.small{} Grd.past{} h:
      K.ff({Grd.small{} == Grd.past{} : Grd}, h)
    case Grd.small{} Grd.under{} h:
      K.ff({Grd.small{} == Grd.under{} : Grd}, h)
    case Grd.small{} Grd.mode{} h:
      K.ff({Grd.small{} == Grd.mode{} : Grd}, h)
    case Grd.small{} Grd.small{} _:
      {==}

def grds.same(xs: Grds(), ys: Grds(), h: Yes(Grds.same(xs, ys))) -> {xs == ys : Grds()}:
  match xs ys h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{+y, +t} h:
      K.ff({Nil{} == Con{y, t} : Grds()}, h)
    case Con{+x, +t} Nil{} h:
      K.ff({Con{x, t} == Nil{} : Grds()}, h)
    case Con{+x, +r} Con{+y, +t} +h:
      %grd.same(x, y, K.and.l(Nat.is_eq(Grd.num(x), Grd.num(y)), Grds.same(r, t), h)) : {Con{x, r} == Con{_, t} : Grds()}
      %grds.same(r, t, K.and.r(Nat.is_eq(Grd.num(x), Grd.num(y)), Grds.same(r, t), h)) : {Con{x, r} == Con{x, _} : Grds()}
      {==}

def St.same(x: St, y: St) -> Bool:
  match x y:
    case St{a, b, fs} St{c, d, gs}:
      Bool.same(a, c) && (Grds.same(b, d) && Facts.same(fs, gs))

def may.same(a: Maybe<&2, U32>, b: Maybe<&2, U32>, h: Yes(May.same(a, b))) -> {a == b : Mu()}:
  match a b h:
    case None{} None{} _:
      {==}
    case Some{+x} Some{+y} h:
      Equal.cong(U32, Mu(), z => Some{z}, x, y, Uu.u32.eq(x, y, h))
    case None{} Some{+y} h:
      K.ff({None{} == Some{y} : Mu()}, h)
    case Some{+x} None{} h:
      K.ff({Some{x} == None{} : Mu()}, h)

def facts.same(xs: Facts(), ys: Facts(), h: Yes(Facts.same(xs, ys))) -> {xs == ys : Facts()}:
  match xs ys h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{+y, +t} h:
      K.ff({Nil{} == Con{y, t} : Facts()}, h)
    case Con{+x, +t} Nil{} h:
      K.ff({Con{x, t} == Nil{} : Facts()}, h)
    case Con{Fact{+i, +m}, +r} Con{Fact{+j, +k}, +t} +h:
      +h2 = K.and.r(U32.is_eq(i, j), May.same(m, k) && Facts.same(r, t), h)
      %Uu.u32.eq(i, j, K.and.l(U32.is_eq(i, j), May.same(m, k) && Facts.same(r, t), h)) : {Con{Fact{i, m}, r} == Con{Fact{_, k}, t} : Facts()}
      %may.same(m, k, K.and.l(May.same(m, k), Facts.same(r, t), h2)) : {Con{Fact{i, m}, r} == Con{Fact{i, _}, t} : Facts()}
      %facts.same(r, t, K.and.r(May.same(m, k), Facts.same(r, t), h2)) : {Con{Fact{i, m}, r} == Con{Fact{i, m}, _} : Facts()}
      {==}

def bool.same(a: Bool, b: Bool, h: Yes(Bool.same(a, b))) -> {a == b : Bool}:
  match a b h:
    case True{} True{} _:
      {==}
    case False{} False{} _:
      {==}
    case True{} False{} h:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{} h:
      K.ff({False{} == True{} : Bool}, h)

def st.same(x: St, y: St, h: Yes(St.same(x, y))) -> {x == y : St}:
  match x y h:
    case St{+a, +b, +fs} St{+c, +d, +gs} +h:
      +h2 = K.and.r(Bool.same(a, c), Grds.same(b, d) && Facts.same(fs, gs), h)
      %bool.same(a, c, K.and.l(Bool.same(a, c), Grds.same(b, d) && Facts.same(fs, gs), h)) : {St{a, b, fs} == St{_, d, gs} : St}
      %grds.same(b, d, K.and.l(Grds.same(b, d), Facts.same(fs, gs), h2)) : {St{a, b, fs} == St{a, _, gs} : St}
      %facts.same(fs, gs, K.and.r(Grds.same(b, d), Facts.same(fs, gs), h2)) : {St{a, b, fs} == St{a, b, _} : St}
      {==}

def Among(+x: St, ys: Sts()) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, rest}:
      St.same(x, y) || Among(x, rest)

def Put.in(+x: St, +ys: Sts()) -> Sts():
  Bool.pick(Sts(), Among(x, ys), ys, Con{x, ys})

def Merge(xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      Put.in(x, Merge(rest))

def among(ys: Sts(), +x: St, +a: Amb, +us: Xs(), +u: Mm.Buffers, h: Yes(Among(x, ys)), +g: St.now(a, x, us, u)) -> Now(a, ys, us, u):
  match ys h:
    case Nil{} h:
      K.ff(Now(a, Nil{}, us, u), h)
    case Con{+y, +rest} h:
      or.case(St.same(x, y), Among(x, rest), (Gc.Alt(St.now(a, y, us, u), Now(a, rest, us, u))), h, e => Inl{(%st.same(x, y, e) : St.now(a, _, us, u); g)}, e => Inr{among(rest, x, a, us, u, e, g)})

def put.in(b: Bool, +x: St, +ys: Sts(), +a: Amb, +us: Xs(), +u: Mm.Buffers, +e: {Among(x, ys) == b : Bool}, h: Gc.Alt(St.now(a, x, us, u), Now(a, ys, us, u))) -> Now(a, Bool.pick(Sts(), b, ys, Con{x, ys}), us, u):
  match b h:
    case True{} Inl{g}:
      among(ys, x, a, us, u, e, g)
    case True{} Inr{r}:
      r
    case False{} Inl{g}:
      Inl{g}
    case False{} Inr{r}:
      Inr{r}

def merge(xs: Sts(), +a: Amb, +us: Xs(), +u: Mm.Buffers, h: Now(a, xs, us, u)) -> Now(a, Merge(xs), us, u):
  match xs h:
    case Nil{} e:
      e
    case Con{+x, +rest} Inl{g}:
      put.in(Among(x, Merge(rest)), x, Merge(rest), a, us, u, {==}, Inl{g})
    case Con{+x, +rest} Inr{r}:
      put.in(Among(x, Merge(rest)), x, Merge(rest), a, us, u, {==}, Inr{merge(rest, a, us, u, r)})

# Steps
# -----

# whether the test t is known in this state, and what it is
def Test(+t: Sh.Exp, +x: St) -> Maybe<&2, U32>:
  match x:
    case St{_, +gs, +fs}:
      Val(t, gs, fs)

def Yes.may(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{x}:
      U32.is_ne(x, 0)

def No.may(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{x}:
      Bool.not(U32.is_ne(x, 0))

# when a variable is tested to be a number, and it is, it is known from here on
def Refine.of(+i: U32, y: Sh.Exp, +fs: Facts()) -> Facts():
  match y:
    case Sh.Exp.k{k}:
      Learn(fs, i, Some{k})
    case Sh.Exp.var{_}:
      fs
    case Sh.Exp.at{_, _}:
      fs
    case Sh.Exp.op{_, _, _}:
      fs
    case Sh.Exp.ones{_}:
      fs
    case Sh.Exp.pick{_, _, _}:
      fs
    case Sh.Exp.lane{}:
      fs

def Refine.by(x: Sh.Exp, +y: Sh.Exp, +fs: Facts()) -> Facts():
  match x:
    case Sh.Exp.k{_}:
      fs
    case Sh.Exp.var{i}:
      Refine.of(i, y, fs)
    case Sh.Exp.at{_, _}:
      fs
    case Sh.Exp.op{_, _, _}:
      fs
    case Sh.Exp.ones{_}:
      fs
    case Sh.Exp.pick{_, _, _}:
      fs
    case Sh.Exp.lane{}:
      fs

def Refine(t: Sh.Exp, +fs: Facts()) -> Facts():
  match t:
    case Sh.Exp.k{_}:
      fs
    case Sh.Exp.var{_}:
      fs
    case Sh.Exp.at{_, _}:
      fs
    case Sh.Exp.op{o, x, y}:
      Bool.pick(Facts(), Is.eq(o), Refine.by(x, y, fs), fs)
    case Sh.Exp.ones{_}:
      fs
    case Sh.Exp.pick{_, _, _}:
      fs
    case Sh.Exp.lane{}:
      fs

def Held(+t: Sh.Exp, x: St) -> St:
  match x:
    case St{cl, gs, fs}:
      St{cl, gs, Refine(t, fs)}

def On(+t: Sh.Exp, xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      +r = On(t, rest)
      Bool.pick(Sts(), Yes.may(Test(t, x)), Con{Held(t, x), r}, r)

def Off(+t: Sh.Exp, xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      +r = Off(t, rest)
      Bool.pick(Sts(), No.may(Test(t, x)), Con{x, r}, r)

def Grd.vars(g: Grd) -> Xs():
  match g:
    case Grd.first{}:
      [Ma.Code(), Ma.XHi()]
    case Grd.jumps{}:
      [Ma.Code()]
    case Grd.phase{}:
      [G.Phase()]
    case Grd.mode{}:
      [G.Mode()]
    case Grd.small{}:
      [Ma.Code()]
    case Grd.past{}:
      [G.KL(), G.Watch()]
    case Grd.under{}:
      [Ma.Code(), Ma.XL(), Ma.YL(), G.Watch()]

# a test may change with one of its variables. k: KL gets the frame of the jump now
def Grd.set(g: Grd, +i: U32, +k: Bool, +r: Grds()) -> Grds():
  match g:
    case Grd.under{}:
      Bool.pick(Grds(), Bt.Numbers.has(Grd.vars(Grd.under{}), i), r, Con{Grd.under{}, Bool.pick(Grds(), k, Con{Grd.past{}, r}, r)})
    case Grd.first{}:
      Bool.pick(Grds(), Bt.Numbers.has(Grd.vars(Grd.first{}), i), r, Con{Grd.first{}, r})
    case Grd.jumps{}:
      Bool.pick(Grds(), Bt.Numbers.has(Grd.vars(Grd.jumps{}), i), r, Con{Grd.jumps{}, r})
    case Grd.phase{}:
      Bool.pick(Grds(), Bt.Numbers.has(Grd.vars(Grd.phase{}), i), r, Con{Grd.phase{}, r})
    case Grd.mode{}:
      Bool.pick(Grds(), Bt.Numbers.has(Grd.vars(Grd.mode{}), i), r, Con{Grd.mode{}, r})
    case Grd.small{}:
      Bool.pick(Grds(), Bt.Numbers.has(Grd.vars(Grd.small{}), i), r, Con{Grd.small{}, r})
    case Grd.past{}:
      Bool.pick(Grds(), Bt.Numbers.has(Grd.vars(Grd.past{}), i), r, Con{Grd.past{}, r})

def Grds.set(gs: Grds(), +i: U32, +k: Bool) -> Grds():
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      Grd.set(g, i, k, Grds.set(rest, i, k))

def Let.st(+i: U32, +e: Sh.Exp, x: St) -> St:
  match x:
    case St{cl, +gs, +fs}:
      St{cl && Bool.not(Bt.Numbers.has(Kept(), i)), Grds.set(gs, i, U32.is_eq(i, G.KL()) && Is.kl(e)), Learn(fs, i, Val(e, gs, fs))}

def Lets(+i: U32, +e: Sh.Exp, xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Let.st(i, e, x), Lets(i, e, rest)}

# whether an expression is 0 or 1
def Is.truth(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      False{}
    case Sh.Bin.sub{}:
      False{}
    case Sh.Bin.mul{}:
      False{}
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.and{}:
      False{}
    case Sh.Bin.or{}:
      False{}
    case Sh.Bin.xor{}:
      False{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case Sh.Bin.eq{}:
      True{}
    case Sh.Bin.ne{}:
      True{}
    case Sh.Bin.lt{}:
      True{}
    case Sh.Bin.ge{}:
      True{}

def Is.bit(f: Sh.Exp) -> Bool:
  match f:
    case Sh.Exp.k{+x}:
      U32.is_eq(x, 0) || U32.is_eq(x, 1)
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, _, _}:
      Is.truth(o)
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Put.st(+b: U32, +e: Sh.Exp, +f: Sh.Exp, x: St) -> St:
  match x:
    case St{cl, t0, fs}:
      St{cl && ((U32.is_eq(b, 0) && Is.own(e)) && Is.bit(f)), t0, fs}

def Puts(+b: U32, +e: Sh.Exp, +f: Sh.Exp, xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Put.st(b, e, f, x), Puts(b, e, f, rest)}

def Flow(c: Sh.Code, +xs: Sts()) -> Sts():
  match c:
    case Sh.Code.end{}:
      xs
    case Sh.Code.set{+i, +e, d}:
      Flow(d, Merge(Lets(i, e, xs)))
    case Sh.Code.put{+b, +e, +f, d}:
      Flow(d, Merge(Puts(b, e, f, xs)))
    case Sh.Code.if{+t, a, b, d}:
      Flow(d, Merge(app(Flow(a, On(t, xs)), Flow(b, Off(t, xs)))))
    case Sh.Code.switch{_, cs, d}:
      Flow(d, Merge(Flow(cs, xs)))
    case Sh.Code.case{a, rest}:
      app(Flow(a, xs), Flow(rest, xs))

# Each step is right
# ------------------

def test(+t: Sh.Exp, x: St, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, h: St.now(a, x, us, u), +g: Ev(t, n, us, u, z)) -> Right(Test(t, x), z):
  match x h:
    case St{_, +gs, +fs} Tuple{+hf, Tuple{_, +w}}:
      val(t, gs, fs, n, us, u, z, w, hf, g)

def yes.may(m: Maybe<&2, U32>, +z: U32, h: Right(m, z), +nz: Yes(U32.is_ne(z, 0))) -> Yes(Yes.may(m)):
  match m h:
    case None{} _:
      {==}
    case Some{+x} +e:
      %e : Yes(U32.is_ne(_, 0))
      nz

def no.may(m: Maybe<&2, U32>, +z: U32, h: Right(m, z), +nz: No(U32.is_ne(z, 0))) -> Yes(No.may(m)):
  match m h:
    case None{} _:
      {==}
    case Some{+x} +e:
      %e : Yes(Bool.not(U32.is_ne(_, 0)))
      %Equal.sym(Bool, U32.is_ne(z, 0), False{}, nz) : Yes(Bool.not(_))
      {==}

def keep(b: Bool, +x: St, +ys: Sts(), +a: Amb, +us: Xs(), +u: Mm.Buffers, h: Yes(b), g: St.now(a, x, us, u)) -> Now(a, Bool.pick(Sts(), b, Con{x, ys}, ys), us, u):
  match b:
    case True{}:
      Inl{g}
    case False{}:
      K.ff(Now(a, ys, us, u), h)

def skip(b: Bool, +x: St, +ys: Sts(), +a: Amb, +us: Xs(), +u: Mm.Buffers, g: Now(a, ys, us, u)) -> Now(a, Bool.pick(Sts(), b, Con{x, ys}, ys), us, u):
  match b:
    case True{}:
      Inr{g}
    case False{}:
      g

def fact.known(b: Bool, +j: U32, m: Maybe<&2, U32>, +i: U32, +k: U32, +us: Xs(), +e: {U32.is_eq(j, i) == b : Bool}, +a: S.Vars.has(us, i, k), h: Fact.now(Fact{j, m}, us)) -> Fact.now(Fact{j, Bool.pick(Mu(), b, Some{k}, m)}, us):
  match b:
    case True{}:
      %Equal.sym(U32, j, i, Uu.u32.eq(j, i, e)) : S.Vars.has(us, _, k)
      a
    case False{}:
      h

def known(fs: Facts(), +i: U32, +k: U32, +us: Xs(), +a: S.Vars.has(us, i, k), h: Facts.now(fs, us)) -> Facts.now(Learn(fs, i, Some{k}), us):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Fact{+j, +m}, +rest} Tuple{b, r}:
      (fact.known(U32.is_eq(j, i), j, m, i, k, us, {==}, a, b), known(rest, i, k, us, a, r))

def refine.of(+i: U32, y: Sh.Exp, +fs: Facts(), +n: U32, +us: Xs(), +u: Mm.Buffers, +p: U32, +a: S.Vars.has(us, i, p), gy: Ev(y, n, us, u, p), h: Facts.now(fs, us)) -> Facts.now(Refine.of(i, y, fs), us):
  match y gy:
    case Sh.Exp.k{+k} gy:
      known(fs, i, k, us, (%Equal.sym(U32, k, p, K.some.inj(U32, k, p, gy)) : S.Vars.has(us, i, _); a), h)
    case Sh.Exp.var{_} gy:
      h
    case Sh.Exp.at{_, _} gy:
      h
    case Sh.Exp.op{_, _, _} gy:
      h
    case Sh.Exp.ones{_} gy:
      h
    case Sh.Exp.pick{_, _, _} gy:
      h
    case Sh.Exp.lane{} gy:
      h

def refine.by(x: Sh.Exp, +y: Sh.Exp, +fs: Facts(), +n: U32, +us: Xs(), +u: Mm.Buffers, +p: U32, gx: Ev(x, n, us, u, p), gy: Ev(y, n, us, u, p), h: Facts.now(fs, us)) -> Facts.now(Refine.by(x, y, fs), us):
  match x gx:
    case Sh.Exp.k{_} gx:
      h
    case Sh.Exp.var{+i} gx:
      refine.of(i, y, fs, n, us, u, p, gx, gy, h)
    case Sh.Exp.at{_, _} gx:
      h
    case Sh.Exp.op{_, _, _} gx:
      h
    case Sh.Exp.ones{_} gx:
      h
    case Sh.Exp.pick{_, _, _} gx:
      h
    case Sh.Exp.lane{} gx:
      h

def eq.one(b: Bool, +p: U32, +q: U32, +e: {U32.is_eq(p, q) == b : Bool}, h: Yes(U32.is_ne(Me.Bit(b), 0))) -> {p == q : U32}:
  match b:
    case True{}:
      Uu.u32.eq(p, q, e)
    case False{}:
      K.ff({p == q : U32}, h)

def refine.op(b: Bool, +o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +fs: Facts(), +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +e: {Is.eq(o) == b : Bool}, +nz: Yes(U32.is_ne(z, 0)), g: Ev(Sh.Exp.op{o, x, y}, n, us, u, z), h: Facts.now(fs, us)) -> Facts.now(Bool.pick(Facts(), b, Refine.by(x, y, fs), fs), us):
  match b:
    case False{}:
      h
    case True{}:
      both(Facts.now(Refine.by(x, y, fs), us), o, x, y, n, us, u, z, g, +p => +q => gx => gy => t =>
        (+pq = {eq.one(U32.is_eq(p, q), p, q, {==}, (%bin.eq(o, p, q, z, e, t) : Yes(U32.is_ne(_, 0)); nz)) : {p == q : U32}};
          refine.by(x, y, fs, n, us, u, p, gx, (%Equal.sym(U32, p, q, pq) : Ev(y, n, us, u, _); gy), h)))

def refine(t: Sh.Exp, +fs: Facts(), +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +nz: Yes(U32.is_ne(z, 0)), g: Ev(t, n, us, u, z), h: Facts.now(fs, us)) -> Facts.now(Refine(t, fs), us):
  match t g:
    case Sh.Exp.k{_} g:
      h
    case Sh.Exp.var{_} g:
      h
    case Sh.Exp.at{_, _} g:
      h
    case Sh.Exp.op{+o, +x, +y} g:
      refine.op(Is.eq(o), o, x, y, fs, n, us, u, z, {==}, nz, g, h)
    case Sh.Exp.ones{_} g:
      h
    case Sh.Exp.pick{_, _, _} g:
      h
    case Sh.Exp.lane{} g:
      h

def held(x: St, +t: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +nz: Yes(U32.is_ne(z, 0)), g: Ev(t, n, us, u, z), h: St.now(a, x, us, u)) -> St.now(a, Held(t, x), us, u):
  match x h:
    case St{_, _, +fs} Tuple{f, r}:
      (refine(t, fs, n, us, u, z, nz, g, f), r)

def on(xs: Sts(), +t: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +ar: Amb.right(a), +g: Ev(t, n, us, u, z), +nz: Yes(U32.is_ne(z, 0)), h: Now(a, xs, us, u)) -> Now(a, On(t, xs), us, u):
  match xs h:
    case Nil{} e:
      e
    case Con{+x, +rest} Inl{+q}:
      keep(Yes.may(Test(t, x)), Held(t, x), On(t, rest), a, us, u, yes.may(Test(t, x), z, test(t, x, a, n, us, u, z, q, g), nz), held(x, t, a, n, us, u, z, nz, g, q))
    case Con{+x, +rest} Inr{r}:
      skip(Yes.may(Test(t, x)), Held(t, x), On(t, rest), a, us, u, on(rest, t, a, n, us, u, z, ar, g, nz, r))

def off(xs: Sts(), +t: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +ar: Amb.right(a), +g: Ev(t, n, us, u, z), +nz: No(U32.is_ne(z, 0)), h: Now(a, xs, us, u)) -> Now(a, Off(t, xs), us, u):
  match xs h:
    case Nil{} e:
      e
    case Con{+x, +rest} Inl{+q}:
      keep(No.may(Test(t, x)), x, Off(t, rest), a, us, u, no.may(Test(t, x), z, test(t, x, a, n, us, u, z, q, g), nz), q)
    case Con{+x, +rest} Inr{r}:
      skip(No.may(Test(t, x)), x, Off(t, rest), a, us, u, off(rest, t, a, n, us, u, z, ar, g, nz, r))

# a variable that gets a value
# ----------------------------

def some(+us: Xs(), +j: U32, +x: U32, h: S.Vars.has(us, j, x)) -> Yes(Maybe.is_some(&2, U32, Me.At(U32, us, j, 0))):
  %Equal.sym(Mu(), Me.At(U32, us, j, 0), Some{x}, h) : Yes(Maybe.is_some(&2, U32, _))
  {==}

def or.l(a: Bool, +b: Bool, h: No(a || b)) -> No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, +b: Bool, h: No(a || b)) -> No(b):
  match a:
    case True{}:
      K.ft(No(b), h)
    case False{}:
      h

def fact.set(b: Bool, +j: U32, m: Maybe<&2, U32>, +i: U32, k: Maybe<&2, U32>, +y: U32, +us: Xs(), +e: {U32.is_eq(j, i) == b : Bool}, h: Fact.now(Fact{j, m}, us), g: Right(k, y)) -> Fact.now(Fact{j, Bool.pick(Mu(), b, k, m)}, Me.With(U32, us, i, 0, y)):
  match b m k h g:
    case True{} None{} None{} +h _:
      %Uu.u32.eq(j, i, e) : Yes(Maybe.is_some(&2, U32, Me.At(U32, Me.With(U32, us, _, 0, y), j, 0)))
      %Equal.sym(Mu(), Me.At(U32, Me.With(U32, us, j, 0, y), j, 0), Some{y}, Le.with.same(us, j, 0, y, h)) : Yes(Maybe.is_some(&2, U32, _))
      {==}
    case True{} Some{+x} None{} +h _:
      %Uu.u32.eq(j, i, e) : Yes(Maybe.is_some(&2, U32, Me.At(U32, Me.With(U32, us, _, 0, y), j, 0)))
      %Equal.sym(Mu(), Me.At(U32, Me.With(U32, us, j, 0, y), j, 0), Some{y}, Le.with.same(us, j, 0, y, some(us, j, x, h))) : Yes(Maybe.is_some(&2, U32, _))
      {==}
    case True{} None{} Some{+z} +h +g:
      %Uu.u32.eq(j, i, e) : S.Vars.has(Me.With(U32, us, _, 0, y), j, z)
      %g : {Me.At(U32, Me.With(U32, us, j, 0, y), j, 0) == Some{_} : Mu()}
      Le.with.same(us, j, 0, y, h)
    case True{} Some{+x} Some{+z} +h +g:
      %Uu.u32.eq(j, i, e) : S.Vars.has(Me.With(U32, us, _, 0, y), j, z)
      %g : {Me.At(U32, Me.With(U32, us, j, 0, y), j, 0) == Some{_} : Mu()}
      Le.with.same(us, j, 0, y, some(us, j, x, h))
    case False{} None{} _ +h _:
      %Equal.sym(Mu(), Me.At(U32, Me.With(U32, us, i, 0, y), j, 0), Me.At(U32, us, j, 0), Sc.with.other(us, i, 0, y, j, Q.eq.sym(j, i, False{}, e))) : Yes(Maybe.is_some(&2, U32, _))
      h
    case False{} Some{+x} _ +h _:
      Equal.trans(Mu(), Me.At(U32, Me.With(U32, us, i, 0, y), j, 0), Me.At(U32, us, j, 0), Some{x}, Sc.with.other(us, i, 0, y, j, Q.eq.sym(j, i, False{}, e)), h)

def learn(fs: Facts(), +i: U32, +m: Maybe<&2, U32>, +y: U32, +us: Xs(), h: Facts.now(fs, us), +g: Right(m, y)) -> Facts.now(Learn(fs, i, m), Me.With(U32, us, i, 0, y)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Fact{+j, +k}, +rest} Tuple{a, r}:
      (fact.set(U32.is_eq(j, i), j, k, i, m, y, us, {==}, a, g), learn(rest, i, m, y, us, r, g))

def stay.set(js: Xs(), +i: U32, +y: U32, +ws: Xs(), +us: Xs(), +n: No(Bt.Numbers.has(js, i)), h: Stay(js, ws, us)) -> Stay(js, ws, Me.With(U32, us, i, 0, y)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{a, r}:
      +n1 = {n : No(U32.is_eq(j, i) || Bt.Numbers.has(rest, i))}
      (Equal.trans(Mu(), Me.At(U32, Me.With(U32, us, i, 0, y), j, 0), Me.At(U32, us, j, 0), Me.At(U32, ws, j, 0), Sc.with.other(us, i, 0, y, j, Q.eq.sym(j, i, False{}, or.l(U32.is_eq(j, i), Bt.Numbers.has(rest, i), n1))), a), stay.set(rest, i, y, ws, us, or.r(U32.is_eq(j, i), Bt.Numbers.has(rest, i), n1), r))

# from a yes of both, or no
def still(+a: Bool, b: Bool, -A: Data, -B: Data, h: Gc.Alt(No(a), A), f: No(b) -> A -> B) -> Gc.Alt(No(a && Bool.not(b)), B):
  match b h:
    case _ Inl{e}:
      Inl{(%Equal.sym(Bool, a, False{}, e) : No(_ && Bool.not(b)); {==})}
    case True{} Inr{_}:
      Inl{K.and.f(a)}
    case False{} Inr{x}:
      Inr{f({==})(x)}

def clean.set(+a: Amb, +i: U32, +y: U32, +us: Xs(), +u: Mm.Buffers, +n: No(Bt.Numbers.has(Kept(), i)), h: Clean(a, us, u)) -> Clean(a, Me.With(U32, us, i, 0, y), u):
  match a h:
    case Amb{+ws, _, _, _} Tuple{p, q}:
      (stay.set(Kept(), i, y, ws, us, n, p), q)

def has.set(+us: Xs(), +i: U32, +y: U32, +j: U32, +x: U32, +n: No(U32.is_eq(j, i)), h: S.Vars.has(us, j, x)) -> S.Vars.has(Me.With(U32, us, i, 0, y), j, x):
  Equal.trans(Mu(), Me.At(U32, Me.With(U32, us, i, 0, y), j, 0), Me.At(U32, us, j, 0), Some{x}, Sc.with.other(us, i, 0, y, j, Q.eq.sym(j, i, False{}, n)), h)

def there.set(b: Bool, +us: Xs(), +i: U32, +y: U32, +j: U32, +e: {U32.is_eq(j, i) == b : Bool}, +h: There(us, j)) -> There(Me.With(U32, us, i, 0, y), j):
  match b:
    case True{}:
      %Uu.u32.eq(j, i, e) : There(Me.With(U32, us, _, 0, y), j)
      %Equal.sym(Mu(), Me.At(U32, Me.With(U32, us, j, 0, y), j, 0), Some{y}, Le.with.same(us, j, 0, y, h)) : Yes(Maybe.is_some(&2, U32, _))
      {==}
    case False{}:
      %Equal.sym(Mu(), Me.At(U32, Me.With(U32, us, i, 0, y), j, 0), Me.At(U32, us, j, 0), Sc.with.other(us, i, 0, y, j, Q.eq.sym(j, i, False{}, e))) : Yes(Maybe.is_some(&2, U32, _))
      h

def kl.has(+us: Xs(), +i: U32, +y: U32, e: Yes(U32.is_eq(i, G.KL())), h: There(us, G.KL())) -> S.Vars.has(Me.With(U32, us, i, 0, y), G.KL(), y):
  %Equal.sym(U32, i, G.KL(), Uu.u32.eq(i, G.KL(), e)) : S.Vars.has(Me.With(U32, us, _, 0, y), G.KL(), y)
  Le.with.same(us, G.KL(), 0, y, h)

def out(b: Bool, +g: Grd, +r: Grds(), +ws: Xs(), h: Grds.now(r, ws), f: No(b) -> Grd.now(g, ws)) -> Grds.now(Bool.pick(Grds(), b, r, Con{g, r}), ws):
  match b:
    case True{}:
      h
    case False{}:
      (f({==}), h)

def kl.now(k: Bool, +r: Grds(), +ws: Xs(), h: Grds.now(r, ws), f: Yes(k) -> Grd.now(Grd.past{}, ws)) -> Grds.now(Bool.pick(Grds(), k, Con{Grd.past{}, r}, r), ws):
  match k:
    case True{}:
      (f({==}), h)
    case False{}:
      h

def under.out(b: Bool, +r: Grds(), +q: Grds(), +ws: Xs(), +h: Grds.now(r, ws), f: No(b) -> Grds.now(Con{Grd.under{}, q}, ws)) -> Grds.now(Bool.pick(Grds(), b, r, Con{Grd.under{}, q}), ws):
  match b:
    case True{}:
      h
    case False{}:
      f({==})

def one.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +a: S.Vars.has(us, Ma.Code(), c), +h: Yes(Is.eq(o) && (Is.low(x) && Is.k(y, One()))), g: Ev(Sh.Exp.op{o, x, y}, n, us, u, z)) -> {z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}:
  +h1 = K.and.r(Is.eq(o), Is.low(x) && Is.k(y, One()), h)
  both({z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}, o, x, y, n, us, u, z, g, +k => +l => gx => gy => t =>
    (%low(x, n, us, u, k, c, a, K.and.l(Is.low(x), Is.k(y, One()), h1), gx) : {z == Me.Bit(U32.is_eq(_, One())) : U32}; %is.k(y, One(), n, us, u, l, K.and.r(Is.low(x), Is.k(y, One()), h1), gy) : {z == Me.Bit(U32.is_eq(k, _)) : U32};
      bin.eq(o, k, l, z, K.and.l(Is.eq(o), Is.low(x) && Is.k(y, One()), h), t)))

def one(e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +a: S.Vars.has(us, Ma.Code(), c), h: Yes(Is.one(e)), g: Ev(e, n, us, u, z)) -> {z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      one.op(o, x, y, n, us, u, z, c, a, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Me.Bit(U32.is_eq(U32.and(c, 127), One())) : U32}, h)

def kl.pick(+t: Sh.Exp, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +xl: U32, +yl: U32, +a: S.Vars.has(us, Ma.Code(), c), +b: S.Vars.has(us, Ma.XL(), xl), +d: S.Vars.has(us, Ma.YL(), yl), +h: Yes(Is.one(t) && (Is.var(x, Ma.XL()) && Is.var(y, Ma.YL()))), g: Ev(Sh.Exp.pick{t, x, y}, n, us, u, z)) -> {z == Kl(c, xl, yl) : U32}:
  +h1 = K.and.r(Is.one(t), Is.var(x, Ma.XL()) && Is.var(y, Ma.YL()), h)
  X.given(U32, U32, {z == Kl(c, xl, yl) : U32}, Me.Exp.eval(t, n, us, u), +k => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, us, u), +l => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, us, u), m => Some{Me.Pick(k, l, m)})), z, g, +k => gt => r =>
    X.given(U32, U32, {z == Kl(c, xl, yl) : U32}, Me.Exp.eval(x, n, us, u), +l => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, us, u), m => Some{Me.Pick(k, l, m)}), z, r, +l => gx => r2 =>
      X.given(U32, U32, {z == Kl(c, xl, yl) : U32}, Me.Exp.eval(y, n, us, u), m => Some{Me.Pick(k, l, m)}, z, r2, +m => gy => r3 =>
        (%one(t, n, us, u, k, c, a, K.and.l(Is.one(t), Is.var(x, Ma.XL()) && Is.var(y, Ma.YL()), h), gt) : {z == Me.Pick(_, xl, yl) : U32};
          %is.var(x, Ma.XL(), n, us, u, l, xl, b, K.and.l(Is.var(x, Ma.XL()), Is.var(y, Ma.YL()), h1), gx) : {z == Me.Pick(k, _, yl) : U32};
          %is.var(y, Ma.YL(), n, us, u, m, yl, d, K.and.r(Is.var(x, Ma.XL()), Is.var(y, Ma.YL()), h1), gy) : {z == Me.Pick(k, l, _) : U32};
          Equal.sym(U32, Me.Pick(k, l, m), z, K.some.inj(U32, Me.Pick(k, l, m), z, r3))))))

def kl(e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +c: U32, +xl: U32, +yl: U32, +a: S.Vars.has(us, Ma.Code(), c), +b: S.Vars.has(us, Ma.XL(), xl), +d: S.Vars.has(us, Ma.YL(), yl), h: Yes(Is.kl(e)), g: Ev(e, n, us, u, z)) -> {z == Kl(c, xl, yl) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Kl(c, xl, yl) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Kl(c, xl, yl) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Kl(c, xl, yl) : U32}, h)
    case Sh.Exp.op{_, _, _} h g:
      K.ff({z == Kl(c, xl, yl) : U32}, h)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Kl(c, xl, yl) : U32}, h)
    case Sh.Exp.pick{+t, +x, +y} h g:
      kl.pick(t, x, y, n, us, u, z, c, xl, yl, a, b, d, h, g)
    case Sh.Exp.lane{} h g:
      K.ff({z == Kl(c, xl, yl) : U32}, h)

def grd.set(g: Grd, +i: U32, +e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +y: U32, +r: Grds(), +ev: Ev(e, n, us, u, y), h: Grd.now(g, us), +q: Grds.now(r, Me.With(U32, us, i, 0, y))) -> Grds.now(Grd.set(g, i, U32.is_eq(i, G.KL()) && Is.kl(e), r), Me.With(U32, us, i, 0, y)):
  match g h:
    case Grd.first{} Tuple{+c, Tuple{+x, Tuple{+a, Tuple{+b, +o}}}}:
      out(Bt.Numbers.has(Grd.vars(Grd.first{}), i), Grd.first{}, r, Me.With(U32, us, i, 0, y), q, +w => (c, (x, (has.set(us, i, y, Ma.Code(), c, or.l(U32.is_eq(Ma.Code(), i), U32.is_eq(Ma.XHi(), i) || False{}, w), a), (has.set(us, i, y, Ma.XHi(), x, or.l(U32.is_eq(Ma.XHi(), i), False{}, or.r(U32.is_eq(Ma.Code(), i), U32.is_eq(Ma.XHi(), i) || False{}, w)), b), o)))))
    case Grd.jumps{} Tuple{+c, Tuple{+a, +o}}:
      out(Bt.Numbers.has(Grd.vars(Grd.jumps{}), i), Grd.jumps{}, r, Me.With(U32, us, i, 0, y), q, +w => (c, (has.set(us, i, y, Ma.Code(), c, or.l(U32.is_eq(Ma.Code(), i), False{}, w), a), o)))
    case Grd.phase{} Tuple{+p, Tuple{+a, +o}}:
      out(Bt.Numbers.has(Grd.vars(Grd.phase{}), i), Grd.phase{}, r, Me.With(U32, us, i, 0, y), q, +w => (p, (has.set(us, i, y, G.Phase(), p, or.l(U32.is_eq(G.Phase(), i), False{}, w), a), o)))
    case Grd.mode{} Tuple{+p, Tuple{+a, +o}}:
      out(Bt.Numbers.has(Grd.vars(Grd.mode{}), i), Grd.mode{}, r, Me.With(U32, us, i, 0, y), q, +w => (p, (has.set(us, i, y, G.Mode(), p, or.l(U32.is_eq(G.Mode(), i), False{}, w), a), o)))
    case Grd.small{} Tuple{+c, Tuple{+a, +o}}:
      out(Bt.Numbers.has(Grd.vars(Grd.small{}), i), Grd.small{}, r, Me.With(U32, us, i, 0, y), q, +w => (c, (has.set(us, i, y, Ma.Code(), c, or.l(U32.is_eq(Ma.Code(), i), False{}, w), a), o)))
    case Grd.past{} Tuple{+k, Tuple{+x, Tuple{+a, Tuple{+b, +o}}}}:
      out(Bt.Numbers.has(Grd.vars(Grd.past{}), i), Grd.past{}, r, Me.With(U32, us, i, 0, y), q, +w => (k, (x, (has.set(us, i, y, G.KL(), k, or.l(U32.is_eq(G.KL(), i), U32.is_eq(G.Watch(), i) || False{}, w), a), (has.set(us, i, y, G.Watch(), x, or.l(U32.is_eq(G.Watch(), i), False{}, or.r(U32.is_eq(G.KL(), i), U32.is_eq(G.Watch(), i) || False{}, w)), b), o)))))
    case Grd.under{} Tuple{+c, Tuple{+x, Tuple{+z, Tuple{+w0, Tuple{Tuple{+a, Tuple{+b, +d}}, Tuple{+f, Tuple{+o, +th}}}}}}}:
      +k = U32.is_eq(i, G.KL()) && Is.kl(e)
      under.out(Bt.Numbers.has(Grd.vars(Grd.under{}), i), r, Bool.pick(Grds(), k, Con{Grd.past{}, r}, r), Me.With(U32, us, i, 0, y), q, +w =>
        (+w1 = or.r(U32.is_eq(Ma.Code(), i), U32.is_eq(Ma.XL(), i) || (U32.is_eq(Ma.YL(), i) || (U32.is_eq(G.Watch(), i) || False{})), w);
          +w2 = or.r(U32.is_eq(Ma.XL(), i), U32.is_eq(Ma.YL(), i) || (U32.is_eq(G.Watch(), i) || False{}), w1);
          +w3 = or.r(U32.is_eq(Ma.YL(), i), U32.is_eq(G.Watch(), i) || False{}, w2);
          +hw = {has.set(us, i, y, G.Watch(), w0, or.l(U32.is_eq(G.Watch(), i), False{}, w3), f) : S.Vars.has(Me.With(U32, us, i, 0, y), G.Watch(), w0)};
          ((c, (x, (z, (w0, ((has.set(us, i, y, Ma.Code(), c, or.l(U32.is_eq(Ma.Code(), i), U32.is_eq(Ma.XL(), i) || (U32.is_eq(Ma.YL(), i) || (U32.is_eq(G.Watch(), i) || False{})), w), a), (has.set(us, i, y, Ma.XL(), x, or.l(U32.is_eq(Ma.XL(), i), U32.is_eq(Ma.YL(), i) || (U32.is_eq(G.Watch(), i) || False{}), w1), b),
              has.set(us, i, y, Ma.YL(), z, or.l(U32.is_eq(Ma.YL(), i), U32.is_eq(G.Watch(), i) || False{}, w2), d))), (hw, (o, there.set(U32.is_eq(G.KL(), i), us, i, y, G.KL(), {==}, th)))))))),
            kl.now(k, r, Me.With(U32, us, i, 0, y), q, +t => (y, (w0, (kl.has(us, i, y, K.and.l(U32.is_eq(i, G.KL()), Is.kl(e), t), th), (hw, (%Equal.sym(U32, y, Kl(c, x, z), kl(e, n, us, u, y, c, x, z, a, b, d, K.and.r(U32.is_eq(i, G.KL()), Is.kl(e), t), ev)) : No(U32.is_eq(_, w0)); o)))))))))

def grds.set(gs: Grds(), +i: U32, +e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +y: U32, +ev: Ev(e, n, us, u, y), h: Grds.now(gs, us)) -> Grds.now(Grds.set(gs, i, U32.is_eq(i, G.KL()) && Is.kl(e)), Me.With(U32, us, i, 0, y)):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{+g, +rest} Tuple{a, r}:
      grd.set(g, i, e, n, us, u, y, Grds.set(rest, i, U32.is_eq(i, G.KL()) && Is.kl(e)), ev, a, grds.set(rest, i, e, n, us, u, y, ev, r))

def set.one(x: St, +i: U32, +e: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +y: U32, +g: Ev(e, n, us, u, y), h: St.now(a, x, us, u)) -> St.now(a, Let.st(i, e, x), Me.With(U32, us, i, 0, y), u):
  match x h:
    case St{+cl, +gs, +fs} Tuple{+hf, Tuple{c, +w}}:
      (learn(fs, i, Val(e, gs, fs), y, us, hf, val(e, gs, fs, n, us, u, y, w, hf, g)),
        (still(cl, Bt.Numbers.has(Kept(), i), Clean(a, us, u), Clean(a, Me.With(U32, us, i, 0, y), u), c, +k => q => clean.set(a, i, y, us, u, k, q)),
          grds.set(gs, i, e, n, us, u, y, g, w)))

def sets(xs: Sts(), +i: U32, +e: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +y: U32, +g: Ev(e, n, us, u, y), h: Now(a, xs, us, u)) -> Now(a, Lets(i, e, xs), Me.With(U32, us, i, 0, y), u):
  match xs h:
    case Nil{} e0:
      e0
    case Con{+x, _} Inl{p}:
      Inl{set.one(x, i, e, a, n, us, u, y, g, p)}
    case Con{_, +rest} Inr{r}:
      Inr{sets(rest, i, e, a, n, us, u, y, g, r)}

# a word that is written
# ----------------------

def rel(+ws: Xs(), +us: Xs(), +rl: U32, h: S.Vars.has(ws, G.Rel(), rl), g: Stay(Kept(), ws, us)) -> S.Vars.has(us, G.Rel(), rl):
  match g:
    case Tuple{a, _}:
      Equal.trans(Mu(), Me.At(U32, us, G.Rel(), 0), Me.At(U32, ws, G.Rel(), 0), Some{rl}, a, h)

def base(+ws: Xs(), +us: Xs(), +b: U32, h: S.Vars.has(ws, G.Base(), b), g: Stay(Kept(), ws, us)) -> S.Vars.has(us, G.Base(), b):
  match g:
    case Tuple{_, Tuple{a, _}}:
      Equal.trans(Mu(), Me.At(U32, us, G.Base(), 0), Me.At(U32, ws, G.Base(), 0), Some{b}, a, h)

def Bit.is(+z: U32) -> Data:
  Gc.Alt({z == 0 : U32}, {z == 1 : U32})

def bit.is(b: Bool, +z: U32, t: {Some{Me.Bit(b)} == Some{z} : Mu()}) -> Bit.is(z):
  match b t:
    case True{} t:
      Inr{Equal.sym(U32, 1, z, K.some.inj(U32, 1, z, t))}
    case False{} t:
      Inl{Equal.sym(U32, 0, z, K.some.inj(U32, 0, z, t))}

def test.of(o: Sh.Bin, +a: U32, +b: U32, +z: U32, h: Yes(Is.truth(o)), t: {Me.Bin.eval(o, a, b) == Some{z} : Mu()}) -> Bit.is(z):
  match o h t:
    case Sh.Bin.add{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.sub{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.mul{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.div{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.mod{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.and{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.or{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.xor{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.shl{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.shr{} h _:
      K.ff(Bit.is(z), h)
    case Sh.Bin.eq{} _ t:
      bit.is(U32.is_eq(a, b), z, t)
    case Sh.Bin.ne{} _ t:
      bit.is(U32.is_ne(a, b), z, t)
    case Sh.Bin.lt{} _ t:
      bit.is(U32.is_lt(a, b), z, t)
    case Sh.Bin.ge{} _ t:
      bit.is(U32.is_ge(a, b), z, t)

def bit.k(b: Bool, +x: U32, +e: {U32.is_eq(x, 0) == b : Bool}, h: Yes(b || U32.is_eq(x, 1))) -> Bit.is(x):
  match b e h:
    case True{} e _:
      Inl{Uu.u32.eq(x, 0, e)}
    case False{} _ h:
      Inr{Uu.u32.eq(x, 1, h)}

def bit.of(f: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +y: U32, +h: Yes(Is.bit(f)), g: Ev(f, n, us, u, y)) -> Bit.is(y):
  match f h g:
    case Sh.Exp.k{+x} +h g:
      %K.some.inj(U32, x, y, g) : Bit.is(_)
      bit.k(U32.is_eq(x, 0), x, {==}, h)
    case Sh.Exp.var{_} h _:
      K.ff(Bit.is(y), h)
    case Sh.Exp.at{_, _} h _:
      K.ff(Bit.is(y), h)
    case Sh.Exp.op{+o, +a, +b} +h g:
      both(Bit.is(y), o, a, b, n, us, u, y, g, +p => +q => _ => _ => t => test.of(o, p, q, y, h, t))
    case Sh.Exp.ones{_} h _:
      K.ff(Bit.is(y), h)
    case Sh.Exp.pick{_, _, _} h _:
      K.ff(Bit.is(y), h)
    case Sh.Exp.lane{} h _:
      K.ff(Bit.is(y), h)

def pin(a: Nat, n: Nat, h: Yes(Nat.is_le(a, n) && Nat.is_lt(n, Nat.add(a, 1n)))) -> {a == n : Nat}:
  match a n:
    case 0n 0n:
      {==}
    case 0n 1n+(+m):
      K.ft({0n == 1n+m : Nat}, Equal.sym(Bool, False{}, True{}, K.lt.le(1n+m, 1n, h)))
    case 1n+a 0n:
      K.ft({1n+a == 0n : Nat}, Equal.sym(Bool, False{}, True{}, h))
    case 1n+(+a) 1n+(+m):
      Equal.cong(Nat, Nat, k => 1n+k, a, m, pin(a, m, h))

def or.no(a: Bool, h: Yes(a || False{})) -> Yes(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# the one word of the zone
def spot.is(+b: U32, +rl: U32, +j: U32, h: Yes(Tt.Writes(Words(b, rl), 0, j))) -> {Spot(b, rl) == j : U32}:
  +w = Spot(b, rl)
  +e = pin(U32.to_nat(w), U32.to_nat(j), or.no(Nat.is_le(U32.to_nat(w), U32.to_nat(j)) && Nat.is_lt(U32.to_nat(j), Nat.add(U32.to_nat(w), 1n)), h))
  K.trans3(U32, w, U32.from_nat(U32.to_nat(w)), U32.from_nat(U32.to_nat(j)), j, Equal.sym(U32, U32.from_nat(U32.to_nat(w)), w, Na.from.to(w)), Equal.cong(Nat, U32, k => U32.from_nat(k), U32.to_nat(w), U32.to_nat(j), e), Na.from.to(j))

def bits.put(+v: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, r: {Me.Read(w, 0, j) == Some{x} : Mu()}, h: Bit.is(x)) -> Bits(j, v, w):
  match h:
    case Inl{e}:
      Inr{Inl{(%e : {Me.Read(w, 0, j) == Some{_} : Mu()}; r)}}
    case Inr{e}:
      Inr{Inr{(%e : {Me.Read(w, 0, j) == Some{_} : Mu()}; r)}}

def bits.then(+j: U32, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, h: Bits(j, v, u), g: Bits(j, u, w)) -> Bits(j, v, w):
  match h g:
    case _ Inr{x}:
      Inr{x}
    case Inl{a} Inl{b}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Me.Read(v, 0, j), b, a)}
    case Inr{Inl{a}} Inl{b}:
      Inr{Inl{Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{0}, b, a)}}
    case Inr{Inr{a}} Inl{b}:
      Inr{Inr{Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{1}, b, a)}}

def clean.put(+a: Amb, +b: U32, +e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +j: U32, +x: U32, +w: Mm.Buffers, ar: Amb.right(a), +g: Ev(e, n, us, u, j), bx: Bit.is(x), +wr: {Me.Write(u, b, j, x) == Some{w} : Maybe<&2, Mm.Buffers>}, +o: Yes(U32.is_eq(b, 0) && Is.own(e)), h: Clean(a, us, u)) -> Clean(a, us, w):
  match a ar h:
    case Amb{+ws, +v, +b0, +rl} Tuple{hr, hb} Tuple{+p, Tuple{q, _}}:
      +z = {Uu.u32.eq(b, 0, K.and.l(U32.is_eq(b, 0), Is.own(e), o)) : {b == 0 : U32}}
      +y = {writes(e, b0, rl, n, us, u, j, rel(ws, us, rl, hr, p), base(ws, us, b0, hb, p), K.and.r(U32.is_eq(b, 0), Is.own(e), o), g) : Yes(Tt.Writes(Words(b0, rl), 0, j))}
      (p, (Pl.from.then(Words(b0, rl), v, u, w, q, Pl.from.put(Words(b0, rl), u, b, j, x, w, wr, (%Equal.sym(U32, b, 0, z) : {Tt.Writes(Words(b0, rl), _, j) == True{} : Bool}; y))),
        (%Equal.sym(U32, Spot(b0, rl), j, spot.is(b0, rl, j, y)) : Bits(_, v, w); bits.put(v, w, j, x, (%z : {Me.Read(w, _, j) == Some{x} : Mu()}; Wr.there(u, b, j, x, w, wr)), bx))))

def may(+a: Bool, b: Bool, -A: Data, -B: Data, h: Gc.Alt(No(a), A), f: Yes(b) -> A -> B) -> Gc.Alt(No(a && b), B):
  match b h:
    case _ Inl{e}:
      Inl{(%Equal.sym(Bool, a, False{}, e) : No(_ && b); {==})}
    case False{} Inr{_}:
      Inl{K.and.f(a)}
    case True{} Inr{x}:
      Inr{f({==})(x)}

def put.one(x: St, +b: U32, +e: Sh.Exp, +f: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +j: U32, +y: U32, +w: Mm.Buffers, +ar: Amb.right(a), +g: Ev(e, n, us, u, j), +gf: Ev(f, n, us, u, y), +wr: {Me.Write(u, b, j, y) == Some{w} : Maybe<&2, Mm.Buffers>}, h: St.now(a, x, us, u)) -> St.now(a, Put.st(b, e, f, x), us, w):
  match x h:
    case St{+cl, _, _} Tuple{hf, Tuple{c, l}}:
      (hf, (may(cl, (U32.is_eq(b, 0) && Is.own(e)) && Is.bit(f), Clean(a, us, u), Clean(a, us, w), c, +o => q => clean.put(a, b, e, n, us, u, j, y, w, ar, g, bit.of(f, n, us, u, y, K.and.r(U32.is_eq(b, 0) && Is.own(e), Is.bit(f), o), gf), wr, K.and.l(U32.is_eq(b, 0) && Is.own(e), Is.bit(f), o), q)), l))

def puts(xs: Sts(), +b: U32, +e: Sh.Exp, +f: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +j: U32, +y: U32, +w: Mm.Buffers, +ar: Amb.right(a), +g: Ev(e, n, us, u, j), +gf: Ev(f, n, us, u, y), +wr: {Me.Write(u, b, j, y) == Some{w} : Maybe<&2, Mm.Buffers>}, h: Now(a, xs, us, u)) -> Now(a, Puts(b, e, f, xs), us, w):
  match xs h:
    case Nil{} e0:
      e0
    case Con{+x, _} Inl{p}:
      Inl{put.one(x, b, e, f, a, n, us, u, j, y, w, ar, g, gf, wr, p)}
    case Con{_, +rest} Inr{r}:
      Inr{puts(rest, b, e, f, a, n, us, u, j, y, w, ar, g, gf, wr, r)}

# A run ends in one of the states
# -------------------------------

def End() -> Data:
  Maybe<&2, Me.St>

def Ends(+a: Amb, +xs: Sts(), +s: Me.St) -> Data:
  Now(a, xs, C.St.vs(s), C.St.bs(s))

def fork(b: Bool, +t: Sh.Exp, +z: U32, +xs: Sts(), +ys: Sts(), +a: Amb, +A: End(), +B: End(), +s: Me.St, +e: {U32.is_ne(z, 0) == b : Bool}, r: {Bool.pick(End(), b, A, B) == Some{s} : End()}, f: Yes(U32.is_ne(z, 0)) -> {A == Some{s} : End()} -> Ends(a, xs, s), g: No(U32.is_ne(z, 0)) -> {B == Some{s} : End()} -> Ends(a, ys, s)) -> Ends(a, app(xs, ys), s):
  match b:
    case True{}:
      now.l(xs, ys, a, C.St.vs(s), C.St.bs(s), f(e)(r))
    case False{}:
      now.r(xs, ys, a, C.St.vs(s), C.St.bs(s), g(e)(r))

def cases(b: Bool, +xs: Sts(), +ys: Sts(), +a: Amb, +A: End(), +B: End(), +s: Me.St, r: {Bool.pick(End(), b, A, B) == Some{s} : End()}, f: {A == Some{s} : End()} -> Ends(a, xs, s), g: {B == Some{s} : End()} -> Ends(a, ys, s)) -> Ends(a, app(xs, ys), s):
  match b:
    case True{}:
      now.l(xs, ys, a, C.St.vs(s), C.St.bs(s), f(r))
    case False{}:
      now.r(xs, ys, a, C.St.vs(s), C.St.bs(s), g(r))

# LEMMA
def sound(c: Sh.Code, +xs: Sts(), +a: Amb, +n: U32, +k: U32, +i: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +ar: Amb.right(a), +h: Now(a, xs, us, u), +r0: {Me.Code.run(c, n, k, i, us, u) == Some{s} : End()}) -> Ends(a, Flow(c, xs), s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{us, u}, s, r0) : Ends(a, xs, _)
      h
    case Sh.Code.set{+j, +e, +d}:
      X.given(U32, Me.St, Ends(a, Flow(Sh.Code.set{j, e, d}, xs), s), Me.Exp.eval(e, n, us, u), y => Me.Code.run(d, n, k, i, Me.With(U32, us, j, 0, y), u), s, r0, +y => p => r =>
        sound(d, Merge(Lets(j, e, xs)), a, n, k, i, Me.With(U32, us, j, 0, y), u, s, ar, merge(Lets(j, e, xs), a, Me.With(U32, us, j, 0, y), u, sets(xs, j, e, a, n, us, u, y, p, h)), r))
    case Sh.Code.put{+b, +e, +f, +d}:
      X.given(U32, Me.St, Ends(a, Flow(Sh.Code.put{b, e, f, d}, xs), s), Me.Exp.eval(e, n, us, u), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(f, n, us, u), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), w => Me.Code.run(d, n, k, i, us, w))), s, r0, +j => +p => r =>
        X.given(U32, Me.St, Ends(a, Flow(Sh.Code.put{b, e, f, d}, xs), s), Me.Exp.eval(f, n, us, u), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), w => Me.Code.run(d, n, k, i, us, w)), s, r, +y => +q => r2 =>
          X.given(Mm.Buffers, Me.St, Ends(a, Flow(Sh.Code.put{b, e, f, d}, xs), s), Me.Write(u, b, j, y), w => Me.Code.run(d, n, k, i, us, w), s, r2, +w => t => r3 =>
            sound(d, Merge(Puts(b, e, f, xs)), a, n, k, i, us, w, s, ar, merge(Puts(b, e, f, xs), a, us, w, puts(xs, b, e, f, a, n, us, u, j, y, w, ar, p, q, t, h)), r3))))
    case Sh.Code.if{+t, +p, +q, +d}:
      +ys = Flow(p, On(t, xs))
      +zs = Flow(q, Off(t, xs))
      X.given(U32, Me.St, Ends(a, Flow(Sh.Code.if{t, p, q, d}, xs), s), Me.Exp.eval(t, n, us, u), z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(p, n, k, i, us, u), Me.Code.run(q, n, k, i, us, u)), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), s, r0, +z => +g => r =>
        C.ran(Ends(a, Flow(Sh.Code.if{t, p, q, d}, xs), s), Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(p, n, k, i, us, u), Me.Code.run(q, n, k, i, us, u)), ws => ds => Me.Code.run(d, n, k, i, ws, ds), s, r, +ws => +ds => e => r2 =>
          sound(d, Merge(app(ys, zs)), a, n, k, i, ws, ds, s, ar, merge(app(ys, zs), a, ws, ds, fork(U32.is_ne(z, 0), t, z, ys, zs, a, Me.Code.run(p, n, k, i, us, u), Me.Code.run(q, n, k, i, us, u), Me.St{ws, ds}, {==}, e,
            nz => f => sound(p, On(t, xs), a, n, k, i, us, u, Me.St{ws, ds}, ar, on(xs, t, a, n, us, u, z, ar, g, nz, h), f), nz => f => sound(q, Off(t, xs), a, n, k, i, us, u, Me.St{ws, ds}, ar, off(xs, t, a, n, us, u, z, ar, g, nz, h), f))), r2)))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, Ends(a, Flow(Sh.Code.switch{e, cs, d}, xs), s), Me.Exp.eval(e, n, us, u), z => Me.St.then(Me.Code.run(cs, n, z, 0, us, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), s, r0, +z => g => r =>
        C.ran(Ends(a, Flow(Sh.Code.switch{e, cs, d}, xs), s), Me.Code.run(cs, n, z, 0, us, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds), s, r, +ws => +ds => f => r2 =>
          sound(d, Merge(Flow(cs, xs)), a, n, k, i, ws, ds, s, ar, merge(Flow(cs, xs), a, ws, ds, sound(cs, xs, a, n, z, 0, us, u, Me.St{ws, ds}, ar, h, f)), r2)))
    case Sh.Code.case{+p, +rest}:
      cases(U32.is_eq(i, k), Flow(p, xs), Flow(rest, xs), a, Me.Code.run(p, n, k, i, us, u), Me.Code.run(rest, n, k, U32.inc(i), us, u), s, r0, f => sound(p, xs, a, n, k, i, us, u, s, ar, h, f), f => sound(rest, xs, a, n, k, U32.inc(i), us, u, s, ar, h, f))

# The code of a turn
# ------------------

def Zero(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      U32.is_eq(x, 0)

def Is.one.may(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      U32.is_eq(x, 1)

def Fits(cl: Bool, +m: Maybe<&2, U32>) -> Bool:
  match cl:
    case True{}:
      Zero(m) || Is.one.may(m)
    case False{}:
      Zero(m)

# a way has Fail 0, or it has Fail 1 and did no more than Clean
def Good(xs: Sts()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{St{cl, _, +fs}, rest}:
      Fits(cl, Look(fs, G.Fail())) && Good(rest)

# between two turns, when these tests are 0; j: what is known of Join; me: of the number of the lane, and of the parked place
def Start(+gs: Grds(), +j: Maybe<&2, U32>, +me: Maybe<&2, U32>) -> Sts():
  [St{True{}, gs, [Fact{G.Fail(), Some{0}}, Fact{G.Again(), Some{0}}, Fact{G.Goes(), Some{0}}, Fact{G.Taken(), None{}}, Fact{Ma.Many.var(), Some{0}}, Fact{G.Join(), j}, Fact{G.Me(), me}, Fact{G.Aside(), me}]}]

# LEMMA: Fail is 0, or it is 1 and no more was written
def Fine(+a: Amb, +s: Me.St) -> Data:
  Gc.Alt(S.Vars.has(C.St.vs(s), G.Fail(), 0), Gc.And(S.Vars.has(C.St.vs(s), G.Fail(), 1), Clean(a, C.St.vs(s), C.St.bs(s))))

def zero.may(m: Maybe<&2, U32>, h: Yes(Zero(m))) -> {m == Some{0} : Mu()}:
  match m h:
    case None{} h:
      K.ff({None{} == Some{0} : Mu()}, h)
    case Some{+x} h:
      Equal.cong(U32, Mu(), z => Some{z}, x, 0, Uu.u32.eq(x, 0, h))

def one.may(m: Maybe<&2, U32>, h: Yes(Is.one.may(m))) -> {m == Some{1} : Mu()}:
  match m h:
    case None{} h:
      K.ff({None{} == Some{1} : Mu()}, h)
    case Some{+x} h:
      Equal.cong(U32, Mu(), z => Some{z}, x, 1, Uu.u32.eq(x, 1, h))

def fact.has(+j: U32, m: Maybe<&2, U32>, +x: U32, +us: Xs(), e: {m == Some{x} : Mu()}, h: Fact.now(Fact{j, m}, us)) -> S.Vars.has(us, j, x):
  match m e h:
    case None{} e _:
      K.none.some(U32, S.Vars.has(us, j, x), x, e)
    case Some{+y} e h:
      Equal.trans(Mu(), Me.At(U32, us, j, 0), Some{y}, Some{x}, h, e)

def look.at.if(b: Bool, +j: U32, +m: Maybe<&2, U32>, +i: U32, +x: U32, +us: Xs(), +rest: Facts(), +q: {U32.is_eq(j, i) == b : Bool}, e: {Bool.pick(Mu(), b, m, Look(rest, i)) == Some{x} : Mu()}, h: Fact.now(Fact{j, m}, us), next: {Look(rest, i) == Some{x} : Mu()} -> S.Vars.has(us, i, x)) -> S.Vars.has(us, i, x):
  match b:
    case True{}:
      %Uu.u32.eq(j, i, q) : S.Vars.has(us, _, x)
      fact.has(j, m, x, us, e, h)
    case False{}:
      next(e)

def look.at(fs: Facts(), +i: U32, +x: U32, +us: Xs(), e: {Look(fs, i) == Some{x} : Mu()}, h: Facts.now(fs, us)) -> S.Vars.has(us, i, x):
  match fs e h:
    case Nil{} e _:
      K.none.some(U32, S.Vars.has(us, i, x), x, e)
    case Con{Fact{+j, +m}, +rest} e Tuple{b, r}:
      look.at.if(U32.is_eq(j, i), j, m, i, x, us, rest, {==}, e, b, k => look.at(rest, i, x, us, k, r))

def good.one(cl: Bool, +fs: Facts(), +a: Amb, +s: Me.St, +g: Yes(Fits(cl, Look(fs, G.Fail()))), +f: Facts.now(fs, C.St.vs(s)), c: Gc.Alt(No(cl), Clean(a, C.St.vs(s), C.St.bs(s)))) -> Fine(a, s):
  match cl c:
    case True{} Inl{e}:
      K.ft(Fine(a, s), e)
    case True{} Inr{x}:
      or.case(Zero(Look(fs, G.Fail())), Is.one.may(Look(fs, G.Fail())), Fine(a, s), g, z => Inl{look.at(fs, G.Fail(), 0, C.St.vs(s), zero.may(Look(fs, G.Fail()), z), f)}, o => Inr{(look.at(fs, G.Fail(), 1, C.St.vs(s), one.may(Look(fs, G.Fail()), o), f), x)})
    case False{} _:
      Inl{look.at(fs, G.Fail(), 0, C.St.vs(s), zero.may(Look(fs, G.Fail()), g), f)}

def good(xs: Sts(), +a: Amb, +s: Me.St, g: Yes(Good(xs)), h: Now(a, xs, C.St.vs(s), C.St.bs(s))) -> Fine(a, s):
  match xs g h:
    case Nil{} _ e:
      Empty.absurd(Fine(a, s), e)
    case Con{St{+cl, +gs, +fs}, +rest} +g Inl{Tuple{f, Tuple{c, _}}}:
      good.one(cl, fs, a, s, K.and.l(Fits(cl, Look(fs, G.Fail())), Good(rest), g), f, c)
    case Con{St{+cl, _, +fs}, +rest} +g Inr{r}:
      good(rest, a, s, K.and.r(Fits(cl, Look(fs, G.Fail())), Good(rest), g), r)

# One instruction, and the end of the turn
# ----------------------------------------

# the code as a lane runs it, on its slice
def Tail() -> Sh.Code:
  G.Group.slice(Gt.Group.tail())

def Op(+o: Ma.Op) -> Sh.Code:
  G.Group.slice(G.Group.op(o))

def Cases(+os: List<&2, Ma.Op>) -> Sh.Code:
  G.Group.slice(G.Group.cases(os))

def Whole(+o: Ma.Op, +xs: Sts()) -> Bool:
  Good(Flow(Tail(), Merge(Flow(Op(o), xs))))

def Each(os: List<&2, Ma.Op>, +xs: Sts()) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{+o, rest}:
      Whole(o, xs) && Each(rest, xs)

def one.whole(+o: Ma.Op, +xs: Sts(), +a: Amb, +n: U32, +k: U32, +i: U32, +us: Xs(), +u: Mm.Buffers, +m: Me.St, +s: Me.St, +ar: Amb.right(a), +h: Now(a, xs, us, u), g: Yes(Whole(o, xs)), r: {Me.Code.run(Op(o), n, k, i, us, u) == Some{m} : End()}, t: {Me.Code.run(Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(a, s):
  good(Flow(Tail(), Merge(Flow(Op(o), xs))), a, s, g, sound(Tail(), Merge(Flow(Op(o), xs)), a, n, 0, 0, C.St.vs(m), C.St.bs(m), s, ar, merge(Flow(Op(o), xs), a, C.St.vs(m), C.St.bs(m), sound(Op(o), xs, a, n, k, i, us, u, m, ar, h, r)), t))

def one.if(b: Bool, +A: End(), +B: End(), +m: Me.St, -P: Type, r: {Bool.pick(End(), b, A, B) == Some{m} : End()}, f: {A == Some{m} : End()} -> P, g: {B == Some{m} : End()} -> P) -> P:
  match b:
    case True{}:
      f(r)
    case False{}:
      g(r)

def each(os: List<&2, Ma.Op>, +xs: Sts(), +a: Amb, +n: U32, +k: U32, +i: U32, +us: Xs(), +u: Mm.Buffers, +m: Me.St, +s: Me.St, +ar: Amb.right(a), +h: Now(a, xs, us, u), +g: Yes(Each(os, xs)), +g0: Yes(Good(Flow(Tail(), xs))), r: {Me.Code.run(Cases(os), n, k, i, us, u) == Some{m} : End()}, +t: {Me.Code.run(Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(a, s):
  match os r:
    case Nil{} r:
      good(Flow(Tail(), xs), a, s, g0, sound(Tail(), xs, a, n, 0, 0, us, u, s, ar, h, (%Equal.sym(Me.St, Me.St{us, u}, m, K.some.inj(Me.St, Me.St{us, u}, m, r)) : {Me.Code.run(Tail(), n, 0, 0, C.St.vs(_), C.St.bs(_)) == Some{s} : End()}; t)))
    case Con{+o, +rest} r:
      one.if(U32.is_eq(i, k), Me.Code.run(Op(o), n, k, i, us, u), Me.Code.run(Cases(rest), n, k, U32.inc(i), us, u), m, Fine(a, s), r,
        f => one.whole(o, xs, a, n, k, i, us, u, m, s, ar, h, K.and.l(Whole(o, xs), Each(rest, xs), g), f, t), f => each(rest, xs, a, n, k, U32.inc(i), us, u, m, s, ar, h, K.and.r(Whole(o, xs), Each(rest, xs), g), g0, f, t))

# a float has no case here
def Below(os: List<&2, Ma.Op>, +i: U32) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{_, rest}:
      U32.is_lt(i, 71) && Below(rest, U32.inc(i))

def past.if(b: Bool, +i: U32, +k: U32, e: {U32.is_eq(i, k) == b : Bool}, +l: Yes(U32.is_lt(i, 71)), +g: No(U32.is_lt(k, 71))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      %g : {True{} == _ : Bool}
      %Uu.u32.eq(i, k, e) : {True{} == U32.is_lt(_, 71) : Bool}
      Equal.sym(Bool, U32.is_lt(i, 71), True{}, l)

def past(os: List<&2, Ma.Op>, +n: U32, +k: U32, +i: U32, +us: Xs(), +u: Mm.Buffers, +m: Me.St, +l: Yes(Below(os, i)), +g: No(U32.is_lt(k, 71)), r: {Me.Code.run(Cases(os), n, k, i, us, u) == Some{m} : End()}) -> {Me.St{us, u} == m : Me.St}:
  match os r:
    case Nil{} r:
      K.some.inj(Me.St, Me.St{us, u}, m, r)
    case Con{+o, +rest} r:
      past(rest, n, k, U32.inc(i), us, u, m, K.and.r(U32.is_lt(i, 71), Below(rest, U32.inc(i)), l), g,
        (%past.if(U32.is_eq(i, k), i, k, {==}, K.and.l(U32.is_lt(i, 71), Below(rest, U32.inc(i)), l), g) : {Bool.pick(End(), _, Me.Code.run(Op(o), n, k, i, us, u), Me.Code.run(Cases(rest), n, k, U32.inc(i), us, u)) == Some{m} : End()}; r))

# THE TEXT OF A TURN IS SO, for the five ways in which it may begin
# -----------------------------------------------------------------

def Take(n: Nat, os: List<&2, Ma.Op>) -> List<&2, Ma.Op>:
  match n os:
    case 0n _:
      Nil{}
    case 1n++_ Nil{}:
      Nil{}
    case 1n++p Con{o, rest}:
      Con{o, Take(p, rest)}

def Drop(n: Nat, os: List<&2, Ma.Op>) -> List<&2, Ma.Op>:
  match n os:
    case 0n os:
      os
    case 1n++_ Nil{}:
      Nil{}
    case 1n++p Con{_, rest}:
      Drop(p, rest)

def joined(n: Nat, os: List<&2, Ma.Op>, +xs: Sts(), a: Yes(Each(Take(n, os), xs)), b: Yes(Each(Drop(n, os), xs))) -> Yes(Each(os, xs)):
  match n os a b:
    case 0n _ _ b:
      b
    case 1n++_ Nil{} _ _:
      {==}
    case 1n++p Con{+o, +rest} +a b:
      K.and.i(Whole(o, xs), Each(rest, xs), K.and.l(Whole(o, xs), Each(Take(p, rest), xs), a), joined(p, rest, xs, K.and.r(Whole(o, xs), Each(Take(p, rest), xs), a), b))

def jumps.c0() -> Yes(Each(Take(63n, Drop(0n, Ma.Ops.all())), Start([Grd.small{}, Grd.jumps{}], None{}, None{}))):
  {==}

def jumps.c1() -> Yes(Each(Take(1n, Drop(63n, Ma.Ops.all())), Start([Grd.small{}, Grd.jumps{}], None{}, None{}))):
  {==}

def jumps.c2() -> Yes(Each(Take(1n, Drop(64n, Ma.Ops.all())), Start([Grd.small{}, Grd.jumps{}], None{}, None{}))):
  {==}

def jumps.c3() -> Yes(Each(Take(1n, Drop(65n, Ma.Ops.all())), Start([Grd.small{}, Grd.jumps{}], None{}, None{}))):
  {==}

def jumps.c4() -> Yes(Each(Take(1n, Drop(66n, Ma.Ops.all())), Start([Grd.small{}, Grd.jumps{}], None{}, None{}))):
  {==}

def jumps.c5() -> Yes(Each(Take(4n, Drop(67n, Ma.Ops.all())), Start([Grd.small{}, Grd.jumps{}], None{}, None{}))):
  {==}

def each.jumps() -> Yes(Each(Ma.Ops.all(), Start([Grd.small{}, Grd.jumps{}], None{}, None{}))):
  joined(63n, Drop(0n, Ma.Ops.all()), Start([Grd.small{}, Grd.jumps{}], None{}, None{}), jumps.c0(), joined(1n, Drop(63n, Ma.Ops.all()), Start([Grd.small{}, Grd.jumps{}], None{}, None{}), jumps.c1(), joined(1n, Drop(64n, Ma.Ops.all()), Start([Grd.small{}, Grd.jumps{}], None{}, None{}), jumps.c2(), joined(1n, Drop(65n, Ma.Ops.all()), Start([Grd.small{}, Grd.jumps{}], None{}, None{}), jumps.c3(), joined(1n, Drop(66n, Ma.Ops.all()), Start([Grd.small{}, Grd.jumps{}], None{}, None{}), jumps.c4(), joined(4n, Drop(67n, Ma.Ops.all()), Start([Grd.small{}, Grd.jumps{}], None{}, None{}), jumps.c5(), {==}))))))

def none.jumps() -> Yes(Good(Flow(Tail(), Start([Grd.small{}, Grd.jumps{}], None{}, None{})))):
  {==}

def join.c0() -> Yes(Each(Take(63n, Drop(0n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}], Some{0}, None{}))):
  {==}

def join.c1() -> Yes(Each(Take(1n, Drop(63n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}], Some{0}, None{}))):
  {==}

def join.c2() -> Yes(Each(Take(1n, Drop(64n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}], Some{0}, None{}))):
  {==}

def join.c3() -> Yes(Each(Take(1n, Drop(65n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}], Some{0}, None{}))):
  {==}

def join.c4() -> Yes(Each(Take(1n, Drop(66n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}], Some{0}, None{}))):
  {==}

def join.c5() -> Yes(Each(Take(4n, Drop(67n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}], Some{0}, None{}))):
  {==}

def each.join() -> Yes(Each(Ma.Ops.all(), Start([Grd.small{}, Grd.first{}], Some{0}, None{}))):
  joined(63n, Drop(0n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}], Some{0}, None{}), join.c0(), joined(1n, Drop(63n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}], Some{0}, None{}), join.c1(), joined(1n, Drop(64n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}], Some{0}, None{}), join.c2(), joined(1n, Drop(65n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}], Some{0}, None{}), join.c3(), joined(1n, Drop(66n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}], Some{0}, None{}), join.c4(), joined(4n, Drop(67n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}], Some{0}, None{}), join.c5(), {==}))))))

def none.join() -> Yes(Good(Flow(Tail(), Start([Grd.small{}, Grd.first{}], Some{0}, None{})))):
  {==}

def phase.c0() -> Yes(Each(Take(63n, Drop(0n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}))):
  {==}

def phase.c1() -> Yes(Each(Take(1n, Drop(63n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}))):
  {==}

def phase.c2() -> Yes(Each(Take(1n, Drop(64n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}))):
  {==}

def phase.c3() -> Yes(Each(Take(1n, Drop(65n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}))):
  {==}

def phase.c4() -> Yes(Each(Take(1n, Drop(66n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}))):
  {==}

def phase.c5() -> Yes(Each(Take(4n, Drop(67n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}))):
  {==}

def each.phase() -> Yes(Each(Ma.Ops.all(), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}))):
  joined(63n, Drop(0n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}), phase.c0(), joined(1n, Drop(63n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}), phase.c1(), joined(1n, Drop(64n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}), phase.c2(), joined(1n, Drop(65n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}), phase.c3(), joined(1n, Drop(66n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}), phase.c4(), joined(4n, Drop(67n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}), phase.c5(), {==}))))))

def none.phase() -> Yes(Good(Flow(Tail(), Start([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{})))):
  {==}

def under.c0() -> Yes(Each(Take(63n, Drop(0n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}))):
  {==}

def under.c1() -> Yes(Each(Take(1n, Drop(63n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}))):
  {==}

def under.c2() -> Yes(Each(Take(1n, Drop(64n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}))):
  {==}

def under.c3() -> Yes(Each(Take(1n, Drop(65n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}))):
  {==}

def under.c4() -> Yes(Each(Take(1n, Drop(66n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}))):
  {==}

def under.c5() -> Yes(Each(Take(4n, Drop(67n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}))):
  {==}

def each.under() -> Yes(Each(Ma.Ops.all(), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}))):
  joined(63n, Drop(0n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}), under.c0(), joined(1n, Drop(63n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}), under.c1(), joined(1n, Drop(64n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}), under.c2(), joined(1n, Drop(65n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}), under.c3(), joined(1n, Drop(66n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}), under.c4(), joined(4n, Drop(67n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}), under.c5(), {==}))))))

def none.under() -> Yes(Good(Flow(Tail(), Start([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{})))):
  {==}

def off.c0() -> Yes(Each(Take(63n, Drop(0n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}))):
  {==}

def off.c1() -> Yes(Each(Take(1n, Drop(63n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}))):
  {==}

def off.c2() -> Yes(Each(Take(1n, Drop(64n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}))):
  {==}

def off.c3() -> Yes(Each(Take(1n, Drop(65n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}))):
  {==}

def off.c4() -> Yes(Each(Take(1n, Drop(66n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}))):
  {==}

def off.c5() -> Yes(Each(Take(4n, Drop(67n, Ma.Ops.all())), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}))):
  {==}

def each.off() -> Yes(Each(Ma.Ops.all(), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}))):
  joined(63n, Drop(0n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}), off.c0(), joined(1n, Drop(63n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}), off.c1(), joined(1n, Drop(64n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}), off.c2(), joined(1n, Drop(65n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}), off.c3(), joined(1n, Drop(66n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}), off.c4(), joined(4n, Drop(67n, Ma.Ops.all()), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}), off.c5(), {==}))))))

def none.off() -> Yes(Good(Flow(Tail(), Start([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0})))):
  {==}

def none.big() -> Yes(Good(Flow(Tail(), Start(Nil{}, None{}, None{})))):
  {==}

def below() -> Yes(Below(Ma.Ops.all(), 0)):
  {==}

# A turn behind its head
# ----------------------

# WHAT IS ASKED OF THE LANE. The turn is no goto; or it is not the end of a collection, and one of these holds: the lane does not wait for its call beside; or the last entry is not its own work, or the frame of the jump
# is not the one that it watches, and the mode is not off; or it does its own work alone. So a lane that has just begun an offer does not return to the frame of the offer
def Calm(+xs: Xs()) -> Data:
  Gc.Alt(Grd.now(Grd.jumps{}, xs), Gc.And(Grd.now(Grd.first{}, xs), Gc.Alt(S.Vars.has(xs, G.Join(), 0), Gc.Alt(Gc.And(Gc.Alt(Grd.now(Grd.phase{}, xs), Grd.now(Grd.under{}, xs)), Grd.now(Grd.mode{}, xs)),
    Gc.And(Grd.now(Grd.phase{}, xs), Gc.And(S.Vars.has(xs, G.Me(), 0), S.Vars.has(xs, G.Aside(), 0)))))))

# as between two turns
def Between(+xs: Xs()) -> Data:
  Gc.And(S.Vars.has(xs, G.Fail(), 0), Gc.And(S.Vars.has(xs, G.Again(), 0), Gc.And(S.Vars.has(xs, G.Goes(), 0), Gc.And(There(xs, G.Taken()), Gc.And(S.Vars.has(xs, Ma.Many.var(), 0), Gc.And(There(xs, G.Join()), Gc.And(There(xs, G.Me()), There(xs, G.Aside()))))))))

def stays(js: Xs(), +ws: Xs()) -> Stay(js, ws, ws):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      ({==}, stays(rest, ws))

def starts(+gs: Grds(), j: Maybe<&2, U32>, me: Maybe<&2, U32>, +xs: Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, b: Between(xs), g: Grds.now(gs, xs), hj: Fact.now(Fact{G.Join(), j}, xs), hm: Gc.And(Fact.now(Fact{G.Me(), me}, xs), Fact.now(Fact{G.Aside(), me}, xs))) -> Now(Amb{xs, v, b0, rl}, Start(gs, j, me), xs, v):
  match b hm:
    case Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, Tuple{b5, _}}}}} Tuple{m1, m2}:
      Inl{((b1, (b2, (b3, (b4, (b5, (hj, (m1, (m2, Unit{})))))))), (Inr{(stays(Kept(), xs), (Pl.from.none(Words(b0, rl), v), Inl{{==}}))}, g))}

def thens(+gs: Grds(), +j: Maybe<&2, U32>, +me: Maybe<&2, U32>, +xs: Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +z: U32, +m: Me.St, +s: Me.St, +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +g: Yes(Each(Ma.Ops.all(), Start(gs, j, me))), +g0: Yes(Good(Flow(Tail(), Start(gs, j, me)))), +h: Now(Amb{xs, v, b0, rl}, Start(gs, j, me), xs, v),
  r: {Me.Code.run(Cases(Ma.Ops.all()), n, z, 0, xs, v) == Some{m} : End()}, t: {Me.Code.run(Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(Amb{xs, v, b0, rl}, s):
  each(Ma.Ops.all(), Start(gs, j, me), Amb{xs, v, b0, rl}, n, z, 0, xs, v, m, s, hr, h, g, g0, r, t)

# an instruction that is no float
def ops(+xs: Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +z: U32, +m: Me.St, +s: Me.St, +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Between(xs), +sm: Grd.now(Grd.small{}, xs), c: Calm(xs), +r: {Me.Code.run(Cases(Ma.Ops.all()), n, z, 0, xs, v) == Some{m} : End()}, +t: {Me.Code.run(Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(Amb{xs, v, b0, rl}, s):
  match b c:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, Tuple{+tm, +ta}}}}}}} Inl{g}:
      thens([Grd.small{}, Grd.jumps{}], None{}, None{}, xs, v, b0, rl, n, z, m, s, hr, each.jumps(), none.jumps(), starts([Grd.small{}, Grd.jumps{}], None{}, None{}, xs, v, b0, rl, b, (sm, (g, Unit{})), tj, (tm, ta)), r, t)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tm, +ta}}}}}}} Inr{Tuple{f, Inl{j}}}:
      thens([Grd.small{}, Grd.first{}], Some{0}, None{}, xs, v, b0, rl, n, z, m, s, hr, each.join(), none.join(), starts([Grd.small{}, Grd.first{}], Some{0}, None{}, xs, v, b0, rl, b, (sm, (f, Unit{})), j, (tm, ta)), r, t)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, Tuple{+tm, +ta}}}}}}} Inr{Tuple{f, Inr{Inl{Tuple{Inl{p}, o}}}}}:
      thens([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}, xs, v, b0, rl, n, z, m, s, hr, each.phase(), none.phase(), starts([Grd.small{}, Grd.first{}, Grd.phase{}, Grd.mode{}], None{}, None{}, xs, v, b0, rl, b, (sm, (f, (p, (o, Unit{})))), tj, (tm, ta)), r, t)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, Tuple{+tm, +ta}}}}}}} Inr{Tuple{f, Inr{Inl{Tuple{Inr{p}, o}}}}}:
      thens([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}, xs, v, b0, rl, n, z, m, s, hr, each.under(), none.under(), starts([Grd.small{}, Grd.first{}, Grd.under{}, Grd.mode{}], None{}, None{}, xs, v, b0, rl, b, (sm, (f, (p, (o, Unit{})))), tj, (tm, ta)), r, t)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, _}}}}}} Inr{Tuple{f, Inr{Inr{Tuple{p, Tuple{k, q}}}}}}:
      thens([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}, xs, v, b0, rl, n, z, m, s, hr, each.off(), none.off(), starts([Grd.small{}, Grd.first{}, Grd.phase{}], None{}, Some{0}, xs, v, b0, rl, b, (sm, (f, (p, Unit{}))), tj, (k, q)), r, t)

# a float has no case, and it cannot fail
def floats(+xs: Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +z: U32, +m: Me.St, +s: Me.St, +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Between(xs), +g: No(U32.is_lt(z, 71)), r: {Me.Code.run(Cases(Ma.Ops.all()), n, z, 0, xs, v) == Some{m} : End()}, t: {Me.Code.run(Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(Amb{xs, v, b0, rl}, s):
  match b:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, Tuple{+tm, +ta}}}}}}}:
      good(Flow(Tail(), Start(Nil{}, None{}, None{})), Amb{xs, v, b0, rl}, s, none.big(), sound(Tail(), Start(Nil{}, None{}, None{}), Amb{xs, v, b0, rl}, n, 0, 0, xs, v, s, hr, starts(Nil{}, None{}, None{}, xs, v, b0, rl, b, Unit{}, tj, (tm, ta)),
        (%Equal.sym(Me.St, Me.St{xs, v}, m, past(Ma.Ops.all(), n, z, 0, xs, v, m, below(), g, r)) : {Me.Code.run(Tail(), n, 0, 0, C.St.vs(_), C.St.bs(_)) == Some{s} : End()}; t)))

def by.number(q: Bool, +xs: Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +c: U32, +m: Me.St, +s: Me.St, +e: {U32.is_lt(U32.and(c, 127), 71) == q : Bool}, +hc: S.Vars.has(xs, Ma.Code(), c), +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Between(xs), k: Calm(xs), r: {Me.Code.run(Cases(Ma.Ops.all()), n, U32.and(c, 127), 0, xs, v) == Some{m} : End()}, t: {Me.Code.run(Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(Amb{xs, v, b0, rl}, s):
  match q:
    case True{}:
      ops(xs, v, b0, rl, n, U32.and(c, 127), m, s, hr, b, (c, (hc, e)), k, r, t)
    case False{}:
      floats(xs, v, b0, rl, n, U32.and(c, 127), m, s, hr, b, e, r, t)

# LEMMA WROTE. xs, v: behind the head of the turn, which writes nothing; s: at the end of the turn. Fail is 0 there, or the turn wrote no more than Words, and Kept is as before
def wrote(+xs: Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +c: U32, +s: Me.St, +hc: S.Vars.has(xs, Ma.Code(), c), +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Between(xs), k: Calm(xs), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, xs, v) == Some{s} : End()}) -> Fine(Amb{xs, v, b0, rl}, s):
  C.ran(Fine(Amb{xs, v, b0, rl}, s), Me.Code.run(Cases(Ma.Ops.all()), n, U32.and(c, 127), 0, xs, v), ws => ds => Me.Code.run(Tail(), n, 0, 0, ws, ds), s,
    (%hc : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, a => Some{U32.and(a, 127)}), z => Me.St.then(Me.Code.run(Cases(Ma.Ops.all()), n, z, 0, xs, v), ws => ds => Me.Code.run(Tail(), n, 0, 0, ws, ds))) == Some{s} : End()}; r),
    +ws => +ds => p => q => by.number(U32.is_lt(U32.and(c, 127), 71), xs, v, b0, rl, n, c, Me.St{ws, ds}, s, {==}, hc, hr, b, k, p, q))

# The whole turn
# --------------

def Parts(+c: Sh.Code, +d: Sh.Code, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St) -> Data:
  Hp.Ex(Me.St, m => Gc.And({Me.Code.run(c, n, 0, 0, us, u) == Some{m} : End()}, {Me.Code.run(d, n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}))

def then.of(k: Me.St, +a: Sh.Code, +n: U32, +m: Me.St, g: {Me.Code.run(a, n, 0, 0, C.St.vs(k), C.St.bs(k)) == Some{m} : End()}) -> {Me.St.then(Some{k}, ws => ds => Me.Code.run(a, n, 0, 0, ws, ds)) == Some{m} : End()}:
  match k:
    case Me.St{_, _}:
      g

def set.parts(+j: U32, +e: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +y: U32, +p: {Me.Exp.eval(e, n, us, u) == Some{y} : Mu()}, h: Parts(a, d, n, Me.With(U32, us, j, 0, y), u, s)) -> Parts(Sh.Code.set{j, e, a}, d, n, us, u, s):
  match h:
    case Tuple{+m, Tuple{x, z}}:
      (m, ((%Equal.sym(Mu(), Me.Exp.eval(e, n, us, u), Some{y}, p) : {Maybe.bind(&2, U32, Me.St, _, q => Me.Code.run(a, n, 0, 0, Me.With(U32, us, j, 0, q), u)) == Some{m} : End()}; x), z))

def put.parts(+b: U32, +e: Sh.Exp, +f: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +j: U32, +y: U32, +w: Mm.Buffers, +p: {Me.Exp.eval(e, n, us, u) == Some{j} : Mu()}, +q: {Me.Exp.eval(f, n, us, u) == Some{y} : Mu()}, +t: {Me.Write(u, b, j, y) == Some{w} : Maybe<&2, Mm.Buffers>}, h: Parts(a, d, n, us, w, s)) -> Parts(Sh.Code.put{b, e, f, a}, d, n, us, u, s):
  match h:
    case Tuple{+m, Tuple{x, z}}:
      (m, ((%Equal.sym(Mu(), Me.Exp.eval(e, n, us, u), Some{j}, p) : {Maybe.bind(&2, U32, Me.St, _, +i => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(f, n, us, u), c => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, i, c), l => Me.Code.run(a, n, 0, 0, us, l)))) == Some{m} : End()};
        %Equal.sym(Mu(), Me.Exp.eval(f, n, us, u), Some{y}, q) : {Maybe.bind(&2, U32, Me.St, _, c => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, c), l => Me.Code.run(a, n, 0, 0, us, l))) == Some{m} : End()};
        %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(u, b, j, y), Some{w}, t) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, l => Me.Code.run(a, n, 0, 0, us, l)) == Some{m} : End()}; x), z))

def if.parts(+t: Sh.Exp, +x: Sh.Code, +y: Sh.Code, +a: Sh.Code, +d: Sh.Code, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +z: U32, +k: Me.St, +p: {Me.Exp.eval(t, n, us, u) == Some{z} : Mu()}, +e: {Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(x, n, 0, 0, us, u), Me.Code.run(y, n, 0, 0, us, u)) == Some{k} : End()}, h: Parts(a, d, n, C.St.vs(k), C.St.bs(k), s)) -> Parts(Sh.Code.if{t, x, y, a}, d, n, us, u, s):
  match h:
    case Tuple{+m, Tuple{g, w}}:
      (m, ((%Equal.sym(Mu(), Me.Exp.eval(t, n, us, u), Some{z}, p) : {Maybe.bind(&2, U32, Me.St, _, q => Me.St.then(Bool.pick(End(), U32.is_ne(q, 0), Me.Code.run(x, n, 0, 0, us, u), Me.Code.run(y, n, 0, 0, us, u)), ws => ds => Me.Code.run(a, n, 0, 0, ws, ds))) == Some{m} : End()};
        %Equal.sym(End(), Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(x, n, 0, 0, us, u), Me.Code.run(y, n, 0, 0, us, u)), Some{k}, e) : {Me.St.then(_, ws => ds => Me.Code.run(a, n, 0, 0, ws, ds)) == Some{m} : End()}; then.of(k, a, n, m, g)), w))

def switch.parts(+e: Sh.Exp, +cs: Sh.Code, +a: Sh.Code, +d: Sh.Code, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +z: U32, +k: Me.St, +p: {Me.Exp.eval(e, n, us, u) == Some{z} : Mu()}, +f: {Me.Code.run(cs, n, z, 0, us, u) == Some{k} : End()}, h: Parts(a, d, n, C.St.vs(k), C.St.bs(k), s)) -> Parts(Sh.Code.switch{e, cs, a}, d, n, us, u, s):
  match h:
    case Tuple{+m, Tuple{g, w}}:
      (m, ((%Equal.sym(Mu(), Me.Exp.eval(e, n, us, u), Some{z}, p) : {Maybe.bind(&2, U32, Me.St, _, q => Me.St.then(Me.Code.run(cs, n, q, 0, us, u), ws => ds => Me.Code.run(a, n, 0, 0, ws, ds))) == Some{m} : End()};
        %Equal.sym(End(), Me.Code.run(cs, n, z, 0, us, u), Some{k}, f) : {Me.St.then(_, ws => ds => Me.Code.run(a, n, 0, 0, ws, ds)) == Some{m} : End()}; then.of(k, a, n, m, g)), w))

# LEMMA: a run of two codes, one after the other, has an end of the first one
def parts(c: Sh.Code, +d: Sh.Code, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +ok: Yes(Gt.Code.is_line(c)), +r: {Me.Code.run(Ks.Seq(c, d), n, 0, 0, us, u) == Some{s} : End()}) -> Parts(c, d, n, us, u, s):
  match c:
    case Sh.Code.end{}:
      (Me.St{us, u}, ({==}, r))
    case Sh.Code.set{+j, +e, +a}:
      X.given(U32, Me.St, Parts(Sh.Code.set{j, e, a}, d, n, us, u, s), Me.Exp.eval(e, n, us, u), y => Me.Code.run(Ks.Seq(a, d), n, 0, 0, Me.With(U32, us, j, 0, y), u), s, r, +y => p => q =>
        set.parts(j, e, a, d, n, us, u, s, y, p, parts(a, d, n, Me.With(U32, us, j, 0, y), u, s, ok, q)))
    case Sh.Code.put{+b, +e, +f, +a}:
      X.given(U32, Me.St, Parts(Sh.Code.put{b, e, f, a}, d, n, us, u, s), Me.Exp.eval(e, n, us, u), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(f, n, us, u), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), w => Me.Code.run(Ks.Seq(a, d), n, 0, 0, us, w))), s, r, +j => p => q =>
        X.given(U32, Me.St, Parts(Sh.Code.put{b, e, f, a}, d, n, us, u, s), Me.Exp.eval(f, n, us, u), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), w => Me.Code.run(Ks.Seq(a, d), n, 0, 0, us, w)), s, q, +y => p2 => q2 =>
          X.given(Mm.Buffers, Me.St, Parts(Sh.Code.put{b, e, f, a}, d, n, us, u, s), Me.Write(u, b, j, y), w => Me.Code.run(Ks.Seq(a, d), n, 0, 0, us, w), s, q2, +w => p3 => q3 =>
            put.parts(b, e, f, a, d, n, us, u, s, j, y, w, p, p2, p3, parts(a, d, n, us, w, s, ok, q3)))))
    case Sh.Code.if{+t, +x, +y, +a}:
      X.given(U32, Me.St, Parts(Sh.Code.if{t, x, y, a}, d, n, us, u, s), Me.Exp.eval(t, n, us, u), z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(x, n, 0, 0, us, u), Me.Code.run(y, n, 0, 0, us, u)), ws => ds => Me.Code.run(Ks.Seq(a, d), n, 0, 0, ws, ds)), s, r, +z => p => q =>
        C.ran(Parts(Sh.Code.if{t, x, y, a}, d, n, us, u, s), Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(x, n, 0, 0, us, u), Me.Code.run(y, n, 0, 0, us, u)), ws => ds => Me.Code.run(Ks.Seq(a, d), n, 0, 0, ws, ds), s, q, +ws => +ds => e => q2 =>
          if.parts(t, x, y, a, d, n, us, u, s, z, Me.St{ws, ds}, p, e, parts(a, d, n, ws, ds, s, ok, q2))))
    case Sh.Code.switch{+e, +cs, +a}:
      X.given(U32, Me.St, Parts(Sh.Code.switch{e, cs, a}, d, n, us, u, s), Me.Exp.eval(e, n, us, u), z => Me.St.then(Me.Code.run(cs, n, z, 0, us, u), ws => ds => Me.Code.run(Ks.Seq(a, d), n, 0, 0, ws, ds)), s, r, +z => p => q =>
        C.ran(Parts(Sh.Code.switch{e, cs, a}, d, n, us, u, s), Me.Code.run(cs, n, z, 0, us, u), ws => ds => Me.Code.run(Ks.Seq(a, d), n, 0, 0, ws, ds), s, q, +ws => +ds => f => q2 =>
          switch.parts(e, cs, a, d, n, us, u, s, z, Me.St{ws, ds}, p, f, parts(a, d, n, ws, ds, s, ok, q2))))
    case Sh.Code.case{+a, +rest}:
      K.ff(Parts(Sh.Code.case{a, rest}, d, n, us, u, s), ok)

def Head() -> Sh.Code:
  G.Group.slice(Ks.Turn.head())

def split() -> {G.Group.slice(G.Group.turn()) == Ks.Seq(Head(), G.Group.slice(Gt.Group.sw())) : Sh.Code}:
  {==}

def line() -> Yes(Gt.Code.is_line(Head())):
  {==}

# what the head leaves: it loads the instruction
def Ins(+k: Maybe<&2, U32>) -> Facts():
  [Fact{G.Fail(), Some{0}}, Fact{G.Again(), Some{0}}, Fact{G.Goes(), Some{0}}, Fact{G.Taken(), None{}}, Fact{Ma.Many.var(), k}, Fact{G.Join(), None{}}, Fact{G.Me(), None{}}, Fact{G.Aside(), None{}}, Fact{Ma.Code(), None{}}]

def head.good() -> {Flow(Head(), [St{True{}, Nil{}, Ins(None{})}]) == [St{True{}, Nil{}, Ins(Some{0})}] : Sts()}:
  {==}

def value(m: Maybe<&2, U32>, h: Yes(Maybe.is_some(&2, U32, m))) -> Hp.Ex(U32, c => {m == Some{c} : Mu()}):
  match m h:
    case None{} h:
      K.ff(Hp.Ex(U32, c => {None{} == Some{c} : Mu()}), h)
    case Some{+x} _:
      (x, {==})

def stay.then(js: Xs(), +vs: Xs(), +us: Xs(), +ws: Xs(), h: Stay(js, vs, us), g: Stay(js, us, ws)) -> Stay(js, vs, ws):
  match js h g:
    case Nil{} _ _:
      Unit{}
    case Con{+j, +rest} Tuple{a, h} Tuple{b, g}:
      (Equal.trans(Mu(), Me.At(U32, ws, j, 0), Me.At(U32, us, j, 0), Me.At(U32, vs, j, 0), b, a), stay.then(rest, vs, us, ws, h, g))

def fine.then(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +xs: Xs(), +u: Mm.Buffers, +s: Me.St, c: Clean(Amb{vs, v, b, rl}, xs, u), h: Fine(Amb{xs, u, b, rl}, s)) -> Fine(Amb{vs, v, b, rl}, s):
  match c h:
    case _ Inl{z}:
      Inl{z}
    case Tuple{p, Tuple{q, q1}} Inr{Tuple{o, Tuple{k, Tuple{l, l1}}}}:
      Inr{(o, (stay.then(Kept(), vs, xs, C.St.vs(s), p, k), (Pl.from.then(Words(b, rl), v, u, C.St.bs(s), q, l), bits.then(Spot(b, rl), v, u, C.St.bs(s), q1, l1))))}

# between two turns, before the head
def Rests(+vs: Xs()) -> Data:
  Facts.now(Ins(None{}), vs)

def headed.at(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +n: U32, +xs: Xs(), +u: Mm.Buffers, +s: Me.St, +h1: S.Vars.has(vs, G.Rel(), rl), +h2: S.Vars.has(vs, G.Base(), b), k: Calm(xs), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, xs, u) == Some{s} : End()}, +w: Between(xs), co: Hp.Ex(U32, c => S.Vars.has(xs, Ma.Code(), c)), cl: Clean(Amb{vs, v, b, rl}, xs, u)) -> Fine(Amb{vs, v, b, rl}, s):
  match co cl:
    case Tuple{+c, +hc} Tuple{+p, +q}:
      fine.then(vs, v, b, rl, xs, u, s, (p, q), wrote(xs, u, b, rl, n, c, s, hc, (rel(vs, xs, rl, h1, p), base(vs, xs, b, h2, p)), w, k, r))

def headed(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +n: U32, +xs: Xs(), +u: Mm.Buffers, +s: Me.St, +hr: Gc.And(S.Vars.has(vs, G.Rel(), rl), S.Vars.has(vs, G.Base(), b)), k: Calm(xs), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, xs, u) == Some{s} : End()}, h: Now(Amb{vs, v, b, rl}, [St{True{}, Nil{}, Ins(Some{0})}], xs, u)) -> Fine(Amb{vs, v, b, rl}, s):
  match hr h:
    case _ Inr{e}:
      Empty.absurd(Fine(Amb{vs, v, b, rl}, s), e)
    case _ Inl{Tuple{_, Tuple{Inl{e}, _}}}:
      K.ft(Fine(Amb{vs, v, b, rl}, s), e)
    case Tuple{+h1, +h2} Inl{Tuple{Tuple{+f1, Tuple{+f2, Tuple{+f3, Tuple{+f4, Tuple{+f5, Tuple{+f6, Tuple{+f7, Tuple{+f8, Tuple{f9, _}}}}}}}}}, Tuple{Inr{+c}, _}}}:
      headed.at(vs, v, b, rl, n, xs, u, s, h1, h2, k, r, (f1, (f2, (f3, (f4, (f5, (f6, (f7, f8))))))), value(Me.At(U32, xs, Ma.Code(), 0), f9), c)

# the variables behind the head
def head(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +n: U32, +xs: Xs(), +u: Mm.Buffers, +hr: Gc.And(S.Vars.has(vs, G.Rel(), rl), S.Vars.has(vs, G.Base(), b)), +h: Rests(vs), +e: {Me.Code.run(Head(), n, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}) -> Now(Amb{vs, v, b, rl}, [St{True{}, Nil{}, Ins(Some{0})}], xs, u):
  %head.good() : Now(Amb{vs, v, b, rl}, _, xs, u)
  sound(Head(), [St{True{}, Nil{}, Ins(None{})}], Amb{vs, v, b, rl}, n, 0, 0, vs, v, Me.St{xs, u}, hr, Inl{(h, (Inr{(stays(Kept(), vs), (Pl.from.none(Words(b, rl), v), Inl{{==}}))}, Unit{}))}, e)

def turned(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +n: U32, +s: Me.St, +hr: Gc.And(S.Vars.has(vs, G.Rel(), rl), S.Vars.has(vs, G.Base(), b)), +h: Rests(vs), k: @+xs: Xs() -> @+u: Mm.Buffers -> {Me.Code.run(Head(), n, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()} -> Calm(xs), p: Parts(Head(), G.Group.slice(Gt.Group.sw()), n, vs, v, s)) -> Fine(Amb{vs, v, b, rl}, s):
  match p:
    case Tuple{Me.St{+xs, +u}, Tuple{+e, r}}:
      headed(vs, v, b, rl, n, xs, u, s, hr, k(xs)(u)(e), r, head(vs, v, b, rl, n, xs, u, hr, h, e))

# LEMMA TURN WROTE. vs, v: the variables and the buffers of a lane between two turns; b, rl: where its slice and its links begin; s: after a turn. Fail is 0, or the turn wrote no more than Words, and Kept is as before
def turn.wrote(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +n: U32, +s: Me.St, +hr: Gc.And(S.Vars.has(vs, G.Rel(), rl), S.Vars.has(vs, G.Base(), b)), +h: Rests(vs), +r: {Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, v) == Some{s} : End()}, k: @+xs: Xs() -> @+u: Mm.Buffers -> {Me.Code.run(Head(), n, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()} -> Calm(xs)) -> Fine(Amb{vs, v, b, rl}, s):
  turned(vs, v, b, rl, n, s, hr, h, k, parts(Head(), G.Group.slice(Gt.Group.sw()), n, vs, v, s, line(), (%split() : {Me.Code.run(_, n, 0, 0, vs, v) == Some{s} : End()}; r)))

# What a turn has written in which a helper fails behind a collection
# ====================================================================
#
# As ./lanes_fail_writes.bend, for the other case of Place.law: the instruction is the goto behind a collection, so the turn is Collected of ../../Machine/group.bend, with Settle and Top. A lane that is not the first one fails there when its nursery has no next place.
# LEMMA wrote: Fail is 0, or the turn wrote only the links of full and of the count of collections, and two words of the list of watched frames. The variables that the save reads stay, but for Ready, and Fc, which gets no greater.
# The engine is that of ./lanes_fail_writes.bend with other words, and one more fact: the number of the lane is not 0.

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
import ./lanes_fail_writes.bend as Fw
import ./lanes_end_facts.bend as Ef

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Xs() -> Data:
  List<&2, U32>

def Ev(+e: Sh.Exp, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32) -> Data:
  Fw.Ev(e, n, vs, v, z)

def End() -> Data:
  Maybe<&2, Me.St>

# The words
# ---------

# the word of the list of watched frames that is k words of 32 bits before the base r
def Place(+r: U32, +k: U32) -> U32:
  U32.sub(Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0), k)

def One(+b: U32, +j: U32) -> Zo.Zone:
  Zo.Zone{True{}, b, U32.to_nat(j), 1n}

def Link(+b: U32, +rl: U32, +i: U32) -> U32:
  U32.add(b, U32.add(rl, i))

# the register of the base
def Base(+b: U32) -> U32:
  U32.add(b, G.Reg.base())

def Words(+b: U32, +rl: U32, +r: U32) -> Zo.Zones():
  [One(0, Link(b, rl, G.At.full())), One(0, Link(b, rl, G.At.count())), One(1, Place(r, 1920)), One(1, Place(r, 2))]

def one.in(+b: U32, +j: U32) -> Yes(Nat.is_le(U32.to_nat(j), U32.to_nat(j)) && Nat.is_lt(U32.to_nat(j), Nat.add(U32.to_nat(j), 1n))):
  Fw.here(U32.to_nat(j))

def left(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def right(a: Bool, +b: Bool, h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def in.full(+b: U32, +rl: U32, +r: U32) -> Yes(Tt.Writes(Words(b, rl, r), 0, Link(b, rl, G.At.full()))):
  +w = Link(b, rl, G.At.full())
  left(Fw.At(w, w), Fw.At(Link(b, rl, G.At.count()), w) || False{}, one.in(0, w))

def in.count(+b: U32, +rl: U32, +r: U32) -> Yes(Tt.Writes(Words(b, rl, r), 0, Link(b, rl, G.At.count()))):
  +w = Link(b, rl, G.At.count())
  right(Fw.At(Link(b, rl, G.At.full()), w), Fw.At(w, w) || False{}, left(Fw.At(w, w), False{}, one.in(0, w)))

def in.many(+b: U32, +rl: U32, +r: U32) -> Yes(Tt.Writes(Words(b, rl, r), 1, Place(r, 1920))):
  +w = Place(r, 1920)
  left(Fw.At(w, w), Fw.At(Place(r, 2), w) || False{}, one.in(1, w))

def in.keeps(+b: U32, +rl: U32, +r: U32) -> Yes(Tt.Writes(Words(b, rl, r), 1, Place(r, 2))):
  +w = Place(r, 2)
  right(Fw.At(Place(r, 1920), w), Fw.At(w, w) || False{}, left(Fw.At(w, w), False{}, one.in(1, w)))

def Is.sub(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      False{}
    case Sh.Bin.sub{}:
      True{}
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

def is.sub(o: Sh.Bin, h: Yes(Is.sub(o))) -> {o == Sh.Bin.sub{} : Sh.Bin}:
  match o h:
    case Sh.Bin.add{} h:
      K.ff({Sh.Bin.add{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.sub{} _:
      {==}
    case Sh.Bin.mul{} h:
      K.ff({Sh.Bin.mul{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.div{} h:
      K.ff({Sh.Bin.div{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.mod{} h:
      K.ff({Sh.Bin.mod{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.and{} h:
      K.ff({Sh.Bin.and{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.or{} h:
      K.ff({Sh.Bin.or{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.xor{} h:
      K.ff({Sh.Bin.xor{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.shl{} h:
      K.ff({Sh.Bin.shl{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.shr{} h:
      K.ff({Sh.Bin.shr{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.eq{} h:
      K.ff({Sh.Bin.eq{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.ne{} h:
      K.ff({Sh.Bin.ne{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.lt{} h:
      K.ff({Sh.Bin.lt{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.ge{} h:
      K.ff({Sh.Bin.ge{} == Sh.Bin.sub{} : Sh.Bin}, h)

def Is.shr(o: Sh.Bin) -> Bool:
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
      True{}
    case Sh.Bin.eq{}:
      False{}
    case Sh.Bin.ne{}:
      False{}
    case Sh.Bin.lt{}:
      False{}
    case Sh.Bin.ge{}:
      False{}

def is.shr(o: Sh.Bin, h: Yes(Is.shr(o))) -> {o == Sh.Bin.shr{} : Sh.Bin}:
  match o h:
    case Sh.Bin.add{} h:
      K.ff({Sh.Bin.add{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.sub{} h:
      K.ff({Sh.Bin.sub{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.mul{} h:
      K.ff({Sh.Bin.mul{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.div{} h:
      K.ff({Sh.Bin.div{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.mod{} h:
      K.ff({Sh.Bin.mod{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.and{} h:
      K.ff({Sh.Bin.and{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.or{} h:
      K.ff({Sh.Bin.or{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.xor{} h:
      K.ff({Sh.Bin.xor{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.shl{} h:
      K.ff({Sh.Bin.shl{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.shr{} _:
      {==}
    case Sh.Bin.eq{} h:
      K.ff({Sh.Bin.eq{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.ne{} h:
      K.ff({Sh.Bin.ne{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.lt{} h:
      K.ff({Sh.Bin.lt{} == Sh.Bin.shr{} : Sh.Bin}, h)
    case Sh.Bin.ge{} h:
      K.ff({Sh.Bin.ge{} == Sh.Bin.shr{} : Sh.Bin}, h)

def Is.own(e: Sh.Exp, +i: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Fw.Is.add(o) && (Fw.Is.var(x, G.Base()) && Fw.Is.link(y, i))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def own.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +i: U32, +b: U32, +rl: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Rel(), rl), +c: S.Vars.has(vs, G.Base(), b), +h: Yes(Fw.Is.add(o) && (Fw.Is.var(x, G.Base()) && Fw.Is.link(y, i))), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> {z == Link(b, rl, i) : U32}:
  +h1 = K.and.r(Fw.Is.add(o), Fw.Is.var(x, G.Base()) && Fw.Is.link(y, i), h)
  Fw.both({z == Link(b, rl, i) : U32}, o, x, y, n, vs, v, z, g, +p => +q => gx => gy => t =>
    (%K.some.inj(U32, U32.add(p, q), z, (%Fw.is.add(o, K.and.l(Fw.Is.add(o), Fw.Is.var(x, G.Base()) && Fw.Is.link(y, i), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; t)) : {_ == Link(b, rl, i) : U32};
      %Equal.sym(U32, p, b, Fw.is.var(x, G.Base(), n, vs, v, p, b, c, K.and.l(Fw.Is.var(x, G.Base()), Fw.Is.link(y, i), h1), gx)) : {U32.add(_, q) == Link(b, rl, i) : U32};
      %Equal.sym(U32, q, U32.add(rl, i), Fw.is.link(y, i, rl, n, vs, v, q, a, K.and.r(Fw.Is.var(x, G.Base()), Fw.Is.link(y, i), h1), gy)) : {U32.add(b, _) == Link(b, rl, i) : U32};
      {==}))

def own(e: Sh.Exp, +i: U32, +b: U32, +rl: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Rel(), rl), +c: S.Vars.has(vs, G.Base(), b), h: Yes(Is.own(e, i)), g: Ev(e, n, vs, v, z)) -> {z == Link(b, rl, i) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Link(b, rl, i) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Link(b, rl, i) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Link(b, rl, i) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      own.op(o, x, y, i, b, rl, n, vs, v, z, a, c, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Link(b, rl, i) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Link(b, rl, i) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Link(b, rl, i) : U32}, h)

def Is.based(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Fw.Is.add(o) && (Fw.Is.var(x, G.Base()) && Fw.Is.k(y, G.Reg.base()))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def based.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +b: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), +h: Yes(Fw.Is.add(o) && (Fw.Is.var(x, G.Base()) && Fw.Is.k(y, G.Reg.base()))), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> {z == Base(b) : U32}:
  +h1 = K.and.r(Fw.Is.add(o), Fw.Is.var(x, G.Base()) && Fw.Is.k(y, G.Reg.base()), h)
  Fw.both({z == Base(b) : U32}, o, x, y, n, vs, v, z, g, +p => +q => gx => gy => t =>
    (%K.some.inj(U32, U32.add(p, q), z, (%Fw.is.add(o, K.and.l(Fw.Is.add(o), Fw.Is.var(x, G.Base()) && Fw.Is.k(y, G.Reg.base()), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; t)) : {_ == Base(b) : U32};
      %Equal.sym(U32, p, b, Fw.is.var(x, G.Base(), n, vs, v, p, b, c, K.and.l(Fw.Is.var(x, G.Base()), Fw.Is.k(y, G.Reg.base()), h1), gx)) : {U32.add(_, q) == Base(b) : U32};
      %Equal.sym(U32, q, G.Reg.base(), Fw.is.k(y, G.Reg.base(), n, vs, v, q, K.and.r(Fw.Is.var(x, G.Base()), Fw.Is.k(y, G.Reg.base()), h1), gy)) : {U32.add(b, _) == Base(b) : U32};
      {==}))

def based(e: Sh.Exp, +b: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), h: Yes(Is.based(e)), g: Ev(e, n, vs, v, z)) -> {z == Base(b) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Base(b) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Base(b) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Base(b) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      based.op(o, x, y, b, n, vs, v, z, c, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Base(b) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Base(b) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Base(b) : U32}, h)

def Is.reg(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{c, i}:
      U32.is_eq(c, 0) && Is.based(i)
    case Sh.Exp.op{_, _, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def reg.at(+c0: U32, +i: Sh.Exp, +b: U32, +r: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), +rd: {Me.Read(v, 0, Base(b)) == Some{r} : Mu()}, +h: Yes(U32.is_eq(c0, 0) && Is.based(i)), g: Ev(Sh.Exp.at{c0, i}, n, vs, v, z)) -> {z == r : U32}:
  X.given(U32, U32, {z == r : U32}, Me.Exp.eval(i, n, vs, v), j => Me.Read(v, c0, j), z, g, +j => gi => t =>
    K.some.inj(U32, z, r, Equal.trans(Mu(), Some{z}, Me.Read(v, 0, Base(b)), Some{r}, Equal.sym(Mu(), Me.Read(v, 0, Base(b)), Some{z},
      (%based(i, b, n, vs, v, j, c, K.and.r(U32.is_eq(c0, 0), Is.based(i), h), gi) : {Me.Read(v, 0, _) == Some{z} : Mu()}; %Uu.u32.eq(c0, 0, K.and.l(U32.is_eq(c0, 0), Is.based(i), h)) : {Me.Read(v, _, j) == Some{z} : Mu()}; t)), rd)))

def reg(e: Sh.Exp, +b: U32, +r: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), +rd: {Me.Read(v, 0, Base(b)) == Some{r} : Mu()}, h: Yes(Is.reg(e)), g: Ev(e, n, vs, v, z)) -> {z == r : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == r : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == r : U32}, h)
    case Sh.Exp.at{+c0, +i} h g:
      reg.at(c0, i, b, r, n, vs, v, z, c, rd, h, g)
    case Sh.Exp.op{_, _, _} h g:
      K.ff({z == r : U32}, h)
    case Sh.Exp.ones{_} h g:
      K.ff({z == r : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == r : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == r : U32}, h)

def Is.half(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.shr(o) && (Is.reg(x) && Fw.Is.k(y, 2))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def default.of(+m: Mu(), +z: U32, e: {m == Some{z} : Mu()}) -> {z == Maybe.default(&2, U32, m, 0) : U32}:
  %Equal.sym(Mu(), m, Some{z}, e) : {z == Maybe.default(&2, U32, _, 0) : U32}
  {==}

def half.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +b: U32, +r: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), +rd: {Me.Read(v, 0, Base(b)) == Some{r} : Mu()}, +h: Yes(Is.shr(o) && (Is.reg(x) && Fw.Is.k(y, 2))), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> {z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}:
  +h1 = K.and.r(Is.shr(o), Is.reg(x) && Fw.Is.k(y, 2), h)
  Fw.both({z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}, o, x, y, n, vs, v, z, g, +p => +q => gx => gy => t =>
    default.of(Me.Bin.eval(Sh.Bin.shr{}, r, 2), z, (%reg(x, b, r, n, vs, v, p, c, rd, K.and.l(Is.reg(x), Fw.Is.k(y, 2), h1), gx) : {Me.Bin.eval(Sh.Bin.shr{}, _, 2) == Some{z} : Mu()}; %Fw.is.k(y, 2, n, vs, v, q, K.and.r(Is.reg(x), Fw.Is.k(y, 2), h1), gy) : {Me.Bin.eval(Sh.Bin.shr{}, p, _) == Some{z} : Mu()};
      %is.shr(o, K.and.l(Is.shr(o), Is.reg(x) && Fw.Is.k(y, 2), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; t)))

def half(e: Sh.Exp, +b: U32, +r: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), +rd: {Me.Read(v, 0, Base(b)) == Some{r} : Mu()}, h: Yes(Is.half(e)), g: Ev(e, n, vs, v, z)) -> {z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      half.op(o, x, y, b, r, n, vs, v, z, c, rd, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0) : U32}, h)

def Is.cell(e: Sh.Exp, +k: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Is.sub(o) && (Is.half(x) && Fw.Is.k(y, k))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def cell.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +k: U32, +b: U32, +r: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), +rd: {Me.Read(v, 0, Base(b)) == Some{r} : Mu()}, +h: Yes(Is.sub(o) && (Is.half(x) && Fw.Is.k(y, k))), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> {z == Place(r, k) : U32}:
  +h1 = K.and.r(Is.sub(o), Is.half(x) && Fw.Is.k(y, k), h)
  Fw.both({z == Place(r, k) : U32}, o, x, y, n, vs, v, z, g, +p => +q => gx => gy => t =>
    (%half(x, b, r, n, vs, v, p, c, rd, K.and.l(Is.half(x), Fw.Is.k(y, k), h1), gx) : {z == U32.sub(_, k) : U32}; %Fw.is.k(y, k, n, vs, v, q, K.and.r(Is.half(x), Fw.Is.k(y, k), h1), gy) : {z == U32.sub(p, _) : U32};
      Equal.sym(U32, U32.sub(p, q), z, K.some.inj(U32, U32.sub(p, q), z, (%is.sub(o, K.and.l(Is.sub(o), Is.half(x) && Fw.Is.k(y, k), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; t)))))

def cell(e: Sh.Exp, +k: U32, +b: U32, +r: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +c: S.Vars.has(vs, G.Base(), b), +rd: {Me.Read(v, 0, Base(b)) == Some{r} : Mu()}, h: Yes(Is.cell(e, k)), g: Ev(e, n, vs, v, z)) -> {z == Place(r, k) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Place(r, k) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Place(r, k) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Place(r, k) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      cell.op(o, x, y, k, b, r, n, vs, v, z, c, rd, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Place(r, k) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Place(r, k) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Place(r, k) : U32}, h)

def Is.less(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Fw.Is.lt(o) && (Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def less.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +t: U32, +f: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Ent(), t), +b: S.Vars.has(vs, G.Fc(), f), +h: Yes(Fw.Is.lt(o) && (Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()))), g: Ev(Sh.Exp.op{o, x, y}, n, vs, v, z)) -> {z == Me.Bit(U32.is_lt(t, f)) : U32}:
  +h1 = K.and.r(Fw.Is.lt(o), Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()), h)
  Fw.both({z == Me.Bit(U32.is_lt(t, f)) : U32}, o, x, y, n, vs, v, z, g, +p => +q => gx => gy => w =>
    (%Fw.is.var(x, G.Ent(), n, vs, v, p, t, a, K.and.l(Fw.Is.var(x, G.Ent()), Fw.Is.var(y, G.Fc()), h1), gx) : {z == Me.Bit(U32.is_lt(_, f)) : U32}; %Fw.is.var(y, G.Fc(), n, vs, v, q, f, b, K.and.r(Fw.Is.var(x, G.Ent()), Fw.Is.var(y, G.Fc()), h1), gy) : {z == Me.Bit(U32.is_lt(p, _)) : U32};
      Equal.sym(U32, Me.Bit(U32.is_lt(p, q)), z, K.some.inj(U32, Me.Bit(U32.is_lt(p, q)), z, (%Fw.is.lt(o, K.and.l(Fw.Is.lt(o), Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()), h)) : {Me.Bin.eval(_, p, q) == Some{z} : Mu()}; w)))))

def less(e: Sh.Exp, +t: U32, +f: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Ent(), t), +b: S.Vars.has(vs, G.Fc(), f), h: Yes(Is.less(e)), g: Ev(e, n, vs, v, z)) -> {z == Me.Bit(U32.is_lt(t, f)) : U32}:
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff({z == Me.Bit(U32.is_lt(t, f)) : U32}, h)
    case Sh.Exp.var{_} h g:
      K.ff({z == Me.Bit(U32.is_lt(t, f)) : U32}, h)
    case Sh.Exp.at{_, _} h g:
      K.ff({z == Me.Bit(U32.is_lt(t, f)) : U32}, h)
    case Sh.Exp.op{+o, +x, +y} h g:
      less.op(o, x, y, t, f, n, vs, v, z, a, b, h, g)
    case Sh.Exp.ones{_} h g:
      K.ff({z == Me.Bit(U32.is_lt(t, f)) : U32}, h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff({z == Me.Bit(U32.is_lt(t, f)) : U32}, h)
    case Sh.Exp.lane{} h g:
      K.ff({z == Me.Bit(U32.is_lt(t, f)) : U32}, h)

def Is.min(e: Sh.Exp) -> Bool:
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
      Is.less(c) && (Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()))
    case Sh.Exp.lane{}:
      False{}

def pick.le(b: Bool, +t: U32, +f: U32, +e: {U32.is_lt(t, f) == b : Bool}) -> Gc.Le(U32.to_nat(Me.Pick(Me.Bit(b), t, f)), U32.to_nat(f)):
  match b:
    case True{}:
      K.le.trans(U32.to_nat(t), 1n+U32.to_nat(t), U32.to_nat(f), K.le.succ(U32.to_nat(t), U32.to_nat(t), K.le.refl(U32.to_nat(t))), K.lt.le(U32.to_nat(t), U32.to_nat(f), Q.lt.nat(t, f, e)))
    case False{}:
      K.le.refl(U32.to_nat(f))

def min.pick(+c: Sh.Exp, +x: Sh.Exp, +y: Sh.Exp, +t: U32, +f: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Ent(), t), +b: S.Vars.has(vs, G.Fc(), f), +h: Yes(Is.less(c) && (Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()))), g: Ev(Sh.Exp.pick{c, x, y}, n, vs, v, z)) -> Gc.Le(U32.to_nat(z), U32.to_nat(f)):
  +h1 = K.and.r(Is.less(c), Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()), h)
  X.given(U32, U32, Gc.Le(U32.to_nat(z), U32.to_nat(f)), Me.Exp.eval(c, n, vs, v), +k => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, v), +l => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), m => Some{Me.Pick(k, l, m)})), z, g, +k => gt => r =>
    X.given(U32, U32, Gc.Le(U32.to_nat(z), U32.to_nat(f)), Me.Exp.eval(x, n, vs, v), +l => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), m => Some{Me.Pick(k, l, m)}), z, r, +l => gx => r2 =>
      X.given(U32, U32, Gc.Le(U32.to_nat(z), U32.to_nat(f)), Me.Exp.eval(y, n, vs, v), m => Some{Me.Pick(k, l, m)}, z, r2, +m => gy => r3 =>
        (%K.some.inj(U32, Me.Pick(k, l, m), z, r3) : Gc.Le(U32.to_nat(_), U32.to_nat(f));
          %Equal.sym(U32, k, Me.Bit(U32.is_lt(t, f)), less(c, t, f, n, vs, v, k, a, b, K.and.l(Is.less(c), Fw.Is.var(x, G.Ent()) && Fw.Is.var(y, G.Fc()), h), gt)) : Gc.Le(U32.to_nat(Me.Pick(_, l, m)), U32.to_nat(f));
          %Equal.sym(U32, l, t, Fw.is.var(x, G.Ent(), n, vs, v, l, t, a, K.and.l(Fw.Is.var(x, G.Ent()), Fw.Is.var(y, G.Fc()), h1), gx)) : Gc.Le(U32.to_nat(Me.Pick(Me.Bit(U32.is_lt(t, f)), _, m)), U32.to_nat(f));
          %Equal.sym(U32, m, f, Fw.is.var(y, G.Fc(), n, vs, v, m, f, b, K.and.r(Fw.Is.var(x, G.Ent()), Fw.Is.var(y, G.Fc()), h1), gy)) : Gc.Le(U32.to_nat(Me.Pick(Me.Bit(U32.is_lt(t, f)), t, _)), U32.to_nat(f));
          pick.le(U32.is_lt(t, f), t, f, {==})))))

def min(e: Sh.Exp, +t: U32, +f: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, +a: S.Vars.has(vs, G.Ent(), t), +b: S.Vars.has(vs, G.Fc(), f), h: Yes(Is.min(e)), g: Ev(e, n, vs, v, z)) -> Gc.Le(U32.to_nat(z), U32.to_nat(f)):
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff(Gc.Le(U32.to_nat(z), U32.to_nat(f)), h)
    case Sh.Exp.var{_} h g:
      K.ff(Gc.Le(U32.to_nat(z), U32.to_nat(f)), h)
    case Sh.Exp.at{_, _} h g:
      K.ff(Gc.Le(U32.to_nat(z), U32.to_nat(f)), h)
    case Sh.Exp.op{_, _, _} h g:
      K.ff(Gc.Le(U32.to_nat(z), U32.to_nat(f)), h)
    case Sh.Exp.ones{_} h g:
      K.ff(Gc.Le(U32.to_nat(z), U32.to_nat(f)), h)
    case Sh.Exp.pick{+c, +x, +y} h g:
      min.pick(c, x, y, t, f, n, vs, v, z, a, b, h, g)
    case Sh.Exp.lane{} h g:
      K.ff(Gc.Le(U32.to_nat(z), U32.to_nat(f)), h)

# What is known
# -------------

# what the save reads and keeps
def Kept() -> Xs():
  [G.Rel(), G.Base(), G.Bank(), G.Me(), G.Aside(), G.Vars(), G.Turns(), Ma.Two(), G.On(), G.Mode(), G.Piece(), G.Lo(), 87]

# Fc gets no greater
def Less(+ws: Xs(), +us: Xs()) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, y => Gc.And(S.Vars.has(ws, G.Fc(), x), Gc.And(S.Vars.has(us, G.Fc(), y), Gc.Le(U32.to_nat(y), U32.to_nat(x))))))

# as Amb of ./lanes_fail_writes.bend. r: the base
type Amb is Data:
  Amb{ws: List<&2, U32>, v: Mm.Buffers, b: U32, rl: U32, r: U32}

def Amb.right(a: Amb) -> Data:
  match a:
    case Amb{+ws, +v, +b, +rl, +r}:
      Gc.And(Gc.And(S.Vars.has(ws, G.Rel(), rl), S.Vars.has(ws, G.Base(), b)), Gc.And({Me.Read(v, 0, Base(b)) == Some{r} : Mu()}, Gc.And(No(Tt.Writes(Words(b, rl, r), 0, Base(b))), No(U32.is_eq(Link(b, rl, G.At.count()), Link(b, rl, G.At.full()))))))

def Clean(+a: Amb, +us: Xs(), +u: Mm.Buffers) -> Data:
  match a:
    case Amb{+ws, +v, +b, +rl, +r}:
      Gc.And(Fw.Stay(Kept(), ws, us), Gc.And(Less(ws, us), Gc.And(Sa.From(Words(b, rl, r), v, u), Fw.Bits(Link(b, rl, G.At.full()), v, u))))

# the lane is not the first one
def Helper(+us: Xs()) -> Data:
  Hp.Ex(U32, m => Gc.And(S.Vars.has(us, G.Me(), m), No(U32.is_eq(m, 0))))

# clean: it wrote no more than Clean. me: the number of the lane is known to be not 0. fs: the variables that are known
type St is Data:
  St{clean: Bool, me: Bool, fs: List<&2, Fw.Fact>}

def Sts() -> Data:
  List<&2, St>

def St.now(+a: Amb, x: St, +us: Xs(), +u: Mm.Buffers) -> Data:
  match x:
    case St{+cl, +me, +fs}:
      Gc.And(Fw.Facts.now(fs, us), Gc.And(Gc.Alt(No(cl), Clean(a, us, u)), Gc.Alt(No(me), Helper(us))))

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

def St.same(x: St, y: St) -> Bool:
  match x y:
    case St{a, b, fs} St{c, d, gs}:
      Fw.Bool.same(a, c) && (Fw.Bool.same(b, d) && Fw.Facts.same(fs, gs))

def st.same(x: St, y: St, h: Yes(St.same(x, y))) -> {x == y : St}:
  match x y h:
    case St{+a, +b, +fs} St{+c, +d, +gs} +h:
      +h2 = K.and.r(Fw.Bool.same(a, c), Fw.Bool.same(b, d) && Fw.Facts.same(fs, gs), h)
      %Fw.bool.same(a, c, K.and.l(Fw.Bool.same(a, c), Fw.Bool.same(b, d) && Fw.Facts.same(fs, gs), h)) : {St{a, b, fs} == St{_, d, gs} : St}
      %Fw.bool.same(b, d, K.and.l(Fw.Bool.same(b, d), Fw.Facts.same(fs, gs), h2)) : {St{a, b, fs} == St{a, _, gs} : St}
      %Fw.facts.same(fs, gs, K.and.r(Fw.Bool.same(b, d), Fw.Facts.same(fs, gs), h2)) : {St{a, b, fs} == St{a, b, _} : St}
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
      Fw.or.case(St.same(x, y), Among(x, rest), (Gc.Alt(St.now(a, y, us, u), Now(a, rest, us, u))), h, e => Inl{(%st.same(x, y, e) : St.now(a, _, us, u); g)}, e => Inr{among(rest, x, a, us, u, e, g)})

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

def Val(e: Sh.Exp, +me: Bool, +fs: Fw.Facts()) -> Mu():
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{i}:
      Fw.Look(fs, i)
    case Sh.Exp.at{_, _}:
      None{}
    case Sh.Exp.op{+o, +x, +y}:
      Fw.Else(Bool.pick(Mu(), me && Fw.Is.test(Sh.Exp.op{o, x, y}, G.Me(), 0), Some{0}, None{}), Fw.Val.op(o, y, Val(x, me, fs), Val(y, me, fs)))
    case Sh.Exp.ones{_}:
      None{}
    case Sh.Exp.pick{_, _, _}:
      None{}
    case Sh.Exp.lane{}:
      None{}

def helper.of(+me: Bool, +us: Xs(), +h: Yes(me), w: Gc.Alt(No(me), Helper(us))) -> Helper(us):
  match w:
    case Inl{e}:
      K.ft(Helper(us), (%h : {_ == False{} : Bool}; e))
    case Inr{x}:
      x

def zero(+e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +t: Yes(Fw.Is.test(e, G.Me(), 0)), +g: Ev(e, n, us, u, z), h: Helper(us)) -> {z == 0 : U32}:
  match h:
    case Tuple{+m, Tuple{+a, +q}}:
      Equal.trans(U32, z, Me.Bit(U32.is_eq(m, 0)), 0, Fw.test.is(e, G.Me(), 0, n, us, u, z, m, a, t, g), Fw.bit.no(U32.is_eq(m, 0), q))

# LEMMA: a value that is found is the value of the expression
def val(e: Sh.Exp, +me: Bool, +fs: Fw.Facts(), +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +w: Gc.Alt(No(me), Helper(us)), +h: Fw.Facts.now(fs, us), +g: Ev(e, n, us, u, z)) -> Fw.Right(Val(e, me, fs), z):
  match e g:
    case Sh.Exp.k{+x} g:
      Equal.sym(U32, x, z, K.some.inj(U32, x, z, g))
    case Sh.Exp.var{+i} g:
      Fw.look(fs, i, us, z, h, g)
    case Sh.Exp.at{_, _} g:
      Unit{}
    case Sh.Exp.op{+o, +x, +y} +g:
      +b = {me && Fw.Is.test(Sh.Exp.op{o, x, y}, G.Me(), 0) : Bool}
      Fw.else(Bool.pick(Mu(), b, Some{0}, None{}), Fw.Val.op(o, y, Val(x, me, fs), Val(y, me, fs)), z,
        Fw.zero.if(b, z, +t => zero(Sh.Exp.op{o, x, y}, n, us, u, z, K.and.r(me, Fw.Is.test(Sh.Exp.op{o, x, y}, G.Me(), 0), t), g, helper.of(me, us, K.and.l(me, Fw.Is.test(Sh.Exp.op{o, x, y}, G.Me(), 0), t), w))),
        Fw.both(Fw.Right(Fw.Val.op(o, y, Val(x, me, fs), Val(y, me, fs)), z), o, x, y, n, us, u, z, g, +a => +b2 => +gx => +gy => t => Fw.val.op(o, y, n, us, u, z, a, b2, Val(x, me, fs), Val(y, me, fs), val(x, me, fs, n, us, u, a, w, h, gx), val(y, me, fs, n, us, u, b2, w, h, gy), gy, t)))
    case Sh.Exp.ones{_} g:
      Unit{}
    case Sh.Exp.pick{_, _, _} g:
      Unit{}
    case Sh.Exp.lane{} g:
      Unit{}

def Test(+t: Sh.Exp, +x: St) -> Mu():
  match x:
    case St{_, +me, +fs}:
      Val(t, me, fs)

def Held(+t: Sh.Exp, x: St) -> St:
  match x:
    case St{cl, me, fs}:
      St{cl, me, Fw.Refine(t, fs)}

def On(+t: Sh.Exp, xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      +r = On(t, rest)
      Bool.pick(Sts(), Fw.Yes.may(Test(t, x)), Con{Held(t, x), r}, r)

# the test is the number of the lane itself
def Live(+t: Sh.Exp, x: St) -> Bool:
  match x:
    case St{_, me, _}:
      Bool.not(me && Fw.Is.var(t, G.Me()))

def Off(+t: Sh.Exp, xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      +r = Off(t, rest)
      Bool.pick(Sts(), Fw.No.may(Test(t, x)) && Live(t, x), Con{x, r}, r)

def Let.ok(+i: U32, +e: Sh.Exp) -> Bool:
  Bool.not(Bt.Numbers.has(Kept(), i)) && (Bool.not(U32.is_eq(i, G.Fc())) || Is.min(e))

def Let.st(+i: U32, +e: Sh.Exp, x: St) -> St:
  match x:
    case St{cl, +me, +fs}:
      St{cl && Let.ok(i, e), me && Bool.not(U32.is_eq(G.Me(), i)), Fw.Learn(fs, i, Val(e, me, fs))}

def Lets(+i: U32, +e: Sh.Exp, xs: Sts()) -> Sts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Let.st(i, e, x), Lets(i, e, rest)}

def Put.ok(+b: U32, +e: Sh.Exp, +f: Sh.Exp) -> Bool:
  (U32.is_eq(b, 0) && ((Is.own(e, G.At.full()) && Fw.Is.bit(f)) || Is.own(e, G.At.count()))) || (U32.is_eq(b, 1) && (Is.cell(e, 1920) || Is.cell(e, 2)))

def Put.st(+b: U32, +e: Sh.Exp, +f: Sh.Exp, x: St) -> St:
  match x:
    case St{cl, me, fs}:
      St{cl && Put.ok(b, e, f), me, fs}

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

def test(+t: Sh.Exp, x: St, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, h: St.now(a, x, us, u), +g: Ev(t, n, us, u, z)) -> Fw.Right(Test(t, x), z):
  match x h:
    case St{_, +me, +fs} Tuple{+hf, Tuple{_, +w}}:
      val(t, me, fs, n, us, u, z, w, hf, g)

def live.helper(+t: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +v: Yes(Fw.Is.var(t, G.Me())), +g: Ev(t, n, us, u, z), +nz: No(U32.is_ne(z, 0)), h: Helper(us)) -> Empty:
  match h:
    case Tuple{+m, Tuple{+a, +q}}:
      K.ft(Empty, (%nz : {True{} == _ : Bool}; %Equal.sym(U32, z, m, Fw.is.var(t, G.Me(), n, us, u, z, m, a, v, g)) : {True{} == U32.is_ne(_, 0) : Bool}; %Equal.sym(Bool, U32.is_eq(m, 0), False{}, q) : {True{} == Bool.not(_) : Bool}; {==}))

def live.if(b: Bool, +me: Bool, +t: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +g: Ev(t, n, us, u, z), +nz: No(U32.is_ne(z, 0)), +e: {(me && Fw.Is.var(t, G.Me())) == b : Bool}, w: Gc.Alt(No(me), Helper(us))) -> Yes(Bool.not(b)):
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd(Yes(False{}), live.helper(t, n, us, u, z, K.and.r(me, Fw.Is.var(t, G.Me()), e), g, nz, helper.of(me, us, K.and.l(me, Fw.Is.var(t, G.Me()), e), w)))

def live(+t: Sh.Exp, x: St, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, h: St.now(a, x, us, u), +g: Ev(t, n, us, u, z), +nz: No(U32.is_ne(z, 0))) -> Yes(Live(t, x)):
  match x h:
    case St{_, +me, _} Tuple{_, Tuple{_, w}}:
      live.if(me && Fw.Is.var(t, G.Me()), me, t, n, us, u, z, g, nz, {==}, w)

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

def held(x: St, +t: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +nz: Yes(U32.is_ne(z, 0)), g: Ev(t, n, us, u, z), h: St.now(a, x, us, u)) -> St.now(a, Held(t, x), us, u):
  match x h:
    case St{_, _, +fs} Tuple{f, r}:
      (Fw.refine(t, fs, n, us, u, z, nz, g, f), r)

def on(xs: Sts(), +t: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +ar: Amb.right(a), +g: Ev(t, n, us, u, z), +nz: Yes(U32.is_ne(z, 0)), h: Now(a, xs, us, u)) -> Now(a, On(t, xs), us, u):
  match xs h:
    case Nil{} e:
      e
    case Con{+x, +rest} Inl{+q}:
      keep(Fw.Yes.may(Test(t, x)), Held(t, x), On(t, rest), a, us, u, Fw.yes.may(Test(t, x), z, test(t, x, a, n, us, u, z, q, g), nz), held(x, t, a, n, us, u, z, nz, g, q))
    case Con{+x, +rest} Inr{r}:
      skip(Fw.Yes.may(Test(t, x)), Held(t, x), On(t, rest), a, us, u, on(rest, t, a, n, us, u, z, ar, g, nz, r))

def off(xs: Sts(), +t: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +z: U32, +ar: Amb.right(a), +g: Ev(t, n, us, u, z), +nz: No(U32.is_ne(z, 0)), h: Now(a, xs, us, u)) -> Now(a, Off(t, xs), us, u):
  match xs h:
    case Nil{} e:
      e
    case Con{+x, +rest} Inl{+q}:
      keep(Fw.No.may(Test(t, x)) && Live(t, x), x, Off(t, rest), a, us, u, K.and.i(Fw.No.may(Test(t, x)), Live(t, x), Fw.no.may(Test(t, x), z, test(t, x, a, n, us, u, z, q, g), nz), live(t, x, a, n, us, u, z, q, g, nz)), q)
    case Con{+x, +rest} Inr{r}:
      skip(Fw.No.may(Test(t, x)) && Live(t, x), x, Off(t, rest), a, us, u, off(rest, t, a, n, us, u, z, ar, g, nz, r))

def not.yes(b: Bool, h: Yes(Bool.not(b))) -> No(b):
  Fw.not.yes(b, h)

def less.same(+ws: Xs(), +us: Xs(), +i: U32, +y: U32, +n: No(U32.is_eq(i, G.Fc())), h: Less(ws, us)) -> Less(ws, Me.With(U32, us, i, 0, y)):
  match h:
    case Tuple{+x, Tuple{+w, Tuple{+a, Tuple{+b, +c}}}}:
      (x, (w, (a, (Fw.has.set(us, i, y, G.Fc(), w, Q.eq.sym(i, G.Fc(), False{}, n), b), c))))

def less.min(+ws: Xs(), +us: Xs(), +e: Sh.Exp, +y: U32, +n: U32, +u: Mm.Buffers, +o: Yes(Is.min(e)), +g: Ev(e, n, us, u, y), h: Less(ws, us), t: Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t))) -> Less(ws, Me.With(U32, us, G.Fc(), 0, y)):
  match h t:
    case Tuple{+x, Tuple{+w, Tuple{+a, Tuple{+b, +c}}}} Tuple{+t, +d}:
      (x, (y, (a, (Le.with.same(us, G.Fc(), 0, y, Fw.some(us, G.Fc(), w, b)), K.le.trans(U32.to_nat(y), U32.to_nat(w), U32.to_nat(x), min(e, t, w, n, us, u, y, d, b, o, g), c)))))

def var.has(e: Sh.Exp, +i: U32, +n: U32, +vs: Xs(), +v: Mm.Buffers, +z: U32, h: Yes(Fw.Is.var(e, i)), g: Ev(e, n, vs, v, z)) -> S.Vars.has(vs, i, z):
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff(S.Vars.has(vs, i, z), h)
    case Sh.Exp.var{+j} h g:
      (%Uu.u32.eq(j, i, h) : S.Vars.has(vs, _, z); g)
    case Sh.Exp.at{_, _} h g:
      K.ff(S.Vars.has(vs, i, z), h)
    case Sh.Exp.op{_, _, _} h g:
      K.ff(S.Vars.has(vs, i, z), h)
    case Sh.Exp.ones{_} h g:
      K.ff(S.Vars.has(vs, i, z), h)
    case Sh.Exp.pick{_, _, _} h g:
      K.ff(S.Vars.has(vs, i, z), h)
    case Sh.Exp.lane{} h g:
      K.ff(S.Vars.has(vs, i, z), h)

# the minimum reads Ent, so it is there
def ent.there(e: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +y: U32, h: Yes(Is.min(e)), g: Ev(e, n, us, u, y)) -> Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)):
  match e h g:
    case Sh.Exp.k{_} h g:
      K.ff(Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), h)
    case Sh.Exp.var{_} h g:
      K.ff(Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), h)
    case Sh.Exp.at{_, _} h g:
      K.ff(Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), h)
    case Sh.Exp.op{_, _, _} h g:
      K.ff(Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), h)
    case Sh.Exp.ones{_} h g:
      K.ff(Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), h)
    case Sh.Exp.pick{+c, +x, +y0} +h g:
      X.given(U32, U32, Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), Me.Exp.eval(c, n, us, u), +k => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, us, u), +l => Maybe.bind(&2, U32, U32, Me.Exp.eval(y0, n, us, u), m => Some{Me.Pick(k, l, m)})), y, g, +k => gt => r =>
        X.given(U32, U32, Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), Me.Exp.eval(x, n, us, u), +l => Maybe.bind(&2, U32, U32, Me.Exp.eval(y0, n, us, u), m => Some{Me.Pick(k, l, m)}), y, r, +l => gx => r2 =>
          (l, var.has(x, G.Ent(), n, us, u, l, K.and.l(Fw.Is.var(x, G.Ent()), Fw.Is.var(y0, G.Fc()), K.and.r(Is.less(c), Fw.Is.var(x, G.Ent()) && Fw.Is.var(y0, G.Fc()), h)), gx))))
    case Sh.Exp.lane{} h g:
      K.ff(Hp.Ex(U32, t => S.Vars.has(us, G.Ent(), t)), h)

def less.set(b: Bool, +ws: Xs(), +us: Xs(), +i: U32, +e: Sh.Exp, +y: U32, +n: U32, +u: Mm.Buffers, +q: {U32.is_eq(i, G.Fc()) == b : Bool}, +o: Yes(Bool.not(b) || Is.min(e)), +g: Ev(e, n, us, u, y), h: Less(ws, us)) -> Less(ws, Me.With(U32, us, i, 0, y)):
  match b:
    case False{}:
      less.same(ws, us, i, y, q, h)
    case True{}:
      %Equal.sym(U32, i, G.Fc(), Uu.u32.eq(i, G.Fc(), q)) : Less(ws, Me.With(U32, us, _, 0, y))
      less.min(ws, us, e, y, n, u, o, g, h, ent.there(e, n, us, u, y, o, g))

def clean.set(+a: Amb, +i: U32, +e: Sh.Exp, +y: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +o: Yes(Let.ok(i, e)), +g: Ev(e, n, us, u, y), h: Clean(a, us, u)) -> Clean(a, Me.With(U32, us, i, 0, y), u):
  match a h:
    case Amb{+ws, _, _, _, _} Tuple{p, Tuple{l, q}}:
      (Fw.stay.set(Kept(), i, y, ws, us, Fw.not.yes(Bt.Numbers.has(Kept(), i), K.and.l(Bool.not(Bt.Numbers.has(Kept(), i)), Bool.not(U32.is_eq(i, G.Fc())) || Is.min(e), o)), p),
        (less.set(U32.is_eq(i, G.Fc()), ws, us, i, e, y, n, u, {==}, K.and.r(Bool.not(Bt.Numbers.has(Kept(), i)), Bool.not(U32.is_eq(i, G.Fc())) || Is.min(e), o), g, l), q))

def helper.set(+us: Xs(), +i: U32, +y: U32, +n: No(U32.is_eq(G.Me(), i)), h: Helper(us)) -> Helper(Me.With(U32, us, i, 0, y)):
  match h:
    case Tuple{+m, Tuple{+a, +q}}:
      (m, (Fw.has.set(us, i, y, G.Me(), m, n, a), q))

def set.one(x: St, +i: U32, +e: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +y: U32, +g: Ev(e, n, us, u, y), h: St.now(a, x, us, u)) -> St.now(a, Let.st(i, e, x), Me.With(U32, us, i, 0, y), u):
  match x h:
    case St{+cl, +me, +fs} Tuple{+hf, Tuple{c, +w}}:
      (Fw.learn(fs, i, Val(e, me, fs), y, us, hf, val(e, me, fs, n, us, u, y, w, hf, g)),
        (Fw.may(cl, Let.ok(i, e), Clean(a, us, u), Clean(a, Me.With(U32, us, i, 0, y), u), c, +k => q => clean.set(a, i, e, y, n, us, u, k, g, q)),
          Fw.still(me, U32.is_eq(G.Me(), i), Helper(us), Helper(Me.With(U32, us, i, 0, y)), w, +k => q => helper.set(us, i, y, k, q))))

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

def kept.rel(+ws: Xs(), +us: Xs(), +rl: U32, h: S.Vars.has(ws, G.Rel(), rl), g: Fw.Stay(Kept(), ws, us)) -> S.Vars.has(us, G.Rel(), rl):
  match g:
    case Tuple{a, _}:
      Equal.trans(Mu(), Me.At(U32, us, G.Rel(), 0), Me.At(U32, ws, G.Rel(), 0), Some{rl}, a, h)

def kept.base(+ws: Xs(), +us: Xs(), +b: U32, h: S.Vars.has(ws, G.Base(), b), g: Fw.Stay(Kept(), ws, us)) -> S.Vars.has(us, G.Base(), b):
  match g:
    case Tuple{_, Tuple{a, _}}:
      Equal.trans(Mu(), Me.At(U32, us, G.Base(), 0), Me.At(U32, ws, G.Base(), 0), Some{b}, a, h)

def read.of(+zs: Zo.Zones(), +v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +n: No(Tt.Writes(zs, 0, j)), h: Sa.From(zs, v, u)) -> {Me.Read(u, 0, j) == Me.Read(v, 0, j) : Mu()}:
  match h:
    case Tuple{+ps, Tuple{+e, +i}}:
      K.p2.fst({Me.Read(u, 0, j) == Me.Read(v, 0, j) : Mu()}, {Wr.Size(u, 0) == Wr.Size(v, 0) : Mu()}, Pl.puts(ps, zs, v, u, 0, j, n, e, i))

def apart.of(+i: U32, +j: U32, +n: No(U32.is_eq(i, j))) -> Yes(Wr.Apart(0, i, 0, j)):
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, Q.eq.sym(i, j, False{}, n)) : Yes(Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)))
  {==}

# one write in the words
def wrote.one(+ws: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +r: U32, +us: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: U32, +x: U32, +wr: {Me.Write(u, c, j, x) == Some{w} : Maybe<&2, Mm.Buffers>}, +o: Yes(Tt.Writes(Words(b, rl, r), c, j)), +bt: Fw.Bits(Link(b, rl, G.At.full()), v, w), h: Clean(Amb{ws, v, b, rl, r}, us, u)) -> Clean(Amb{ws, v, b, rl, r}, us, w):
  match h:
    case Tuple{p, Tuple{l, Tuple{q, _}}}:
      (p, (l, (Pl.from.then(Words(b, rl, r), v, u, w, q, Pl.from.put(Words(b, rl, r), u, c, j, x, w, wr, o)), bt)))

def bits.of(+a: Amb, +b: U32, +rl: U32, +r: U32, +ws: Xs(), +v: Mm.Buffers, +us: Xs(), +u: Mm.Buffers, h: Clean(Amb{ws, v, b, rl, r}, us, u)) -> Fw.Bits(Link(b, rl, G.At.full()), v, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, q}}}:
      q

def put.full(+ws: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +r: U32, +us: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +x: U32, +wr: {Me.Write(u, 0, Link(b, rl, G.At.full()), x) == Some{w} : Maybe<&2, Mm.Buffers>}, bx: Fw.Bit.is(x), h: Clean(Amb{ws, v, b, rl, r}, us, u)) -> Clean(Amb{ws, v, b, rl, r}, us, w):
  +j = Link(b, rl, G.At.full())
  wrote.one(ws, v, b, rl, r, us, u, w, 0, j, x, wr, in.full(b, rl, r), Fw.bits.put(v, w, j, x, Wr.there(u, 0, j, x, w, wr), bx), h)

def put.other(+ws: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +r: U32, +us: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: U32, +x: U32, +wr: {Me.Write(u, c, j, x) == Some{w} : Maybe<&2, Mm.Buffers>}, +o: Yes(Tt.Writes(Words(b, rl, r), c, j)), +ap: Yes(Wr.Apart(c, j, 0, Link(b, rl, G.At.full()))), +h: Clean(Amb{ws, v, b, rl, r}, us, u)) -> Clean(Amb{ws, v, b, rl, r}, us, w):
  +f = Link(b, rl, G.At.full())
  wrote.one(ws, v, b, rl, r, us, u, w, c, j, x, wr, o, Fw.bits.then(f, v, u, w, bits.of(Amb{ws, v, b, rl, r}, b, rl, r, ws, v, us, u, h), Inl{Wr.other(u, c, j, x, w, 0, f, wr, ap)}), h)

def Wrote(+u: Mm.Buffers, +c: U32, +j: U32, +x: U32, +w: Mm.Buffers) -> Data:
  {Me.Write(u, c, j, x) == Some{w} : Maybe<&2, Mm.Buffers>}

def put.links(+e: Sh.Exp, +f: Sh.Exp, +ws: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +r: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, +a: S.Vars.has(us, G.Rel(), rl), +c: S.Vars.has(us, G.Base(), b), +ne: No(U32.is_eq(Link(b, rl, G.At.count()), Link(b, rl, G.At.full()))), +g: Ev(e, n, us, u, j), +gf: Ev(f, n, us, u, x), +wr: Wrote(u, 0, j, x, w), +o: Yes((Is.own(e, G.At.full()) && Fw.Is.bit(f)) || Is.own(e, G.At.count())), +h: Clean(Amb{ws, v, b, rl, r}, us, u)) -> Clean(Amb{ws, v, b, rl, r}, us, w):
  Fw.or.case(Is.own(e, G.At.full()) && Fw.Is.bit(f), Is.own(e, G.At.count()), Clean(Amb{ws, v, b, rl, r}, us, w), o,
    +t => put.full(ws, v, b, rl, r, us, u, w, x, (%own(e, G.At.full(), b, rl, n, us, u, j, a, c, K.and.l(Is.own(e, G.At.full()), Fw.Is.bit(f), t), g) : Wrote(u, 0, _, x, w); wr), Fw.bit.of(f, n, us, u, x, K.and.r(Is.own(e, G.At.full()), Fw.Is.bit(f), t), gf), h),
    +t => put.other(ws, v, b, rl, r, us, u, w, 0, Link(b, rl, G.At.count()), x, (%own(e, G.At.count(), b, rl, n, us, u, j, a, c, t, g) : Wrote(u, 0, _, x, w); wr), in.count(b, rl, r), apart.of(Link(b, rl, G.At.count()), Link(b, rl, G.At.full()), ne), h))

def put.cells(+e: Sh.Exp, +ws: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +r: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, +c: S.Vars.has(us, G.Base(), b), +rd: {Me.Read(u, 0, Base(b)) == Some{r} : Mu()}, +g: Ev(e, n, us, u, j), +wr: Wrote(u, 1, j, x, w), +o: Yes(Is.cell(e, 1920) || Is.cell(e, 2)), +h: Clean(Amb{ws, v, b, rl, r}, us, u)) -> Clean(Amb{ws, v, b, rl, r}, us, w):
  Fw.or.case(Is.cell(e, 1920), Is.cell(e, 2), Clean(Amb{ws, v, b, rl, r}, us, w), o,
    +t => put.other(ws, v, b, rl, r, us, u, w, 1, Place(r, 1920), x, (%cell(e, 1920, b, r, n, us, u, j, c, rd, t, g) : Wrote(u, 1, _, x, w); wr), in.many(b, rl, r), {==}, h),
    +t => put.other(ws, v, b, rl, r, us, u, w, 1, Place(r, 2), x, (%cell(e, 2, b, r, n, us, u, j, c, rd, t, g) : Wrote(u, 1, _, x, w); wr), in.keeps(b, rl, r), {==}, h))

def clean.put(+a: Amb, +b: U32, +e: Sh.Exp, +f: Sh.Exp, +n: U32, +us: Xs(), +u: Mm.Buffers, +j: U32, +x: U32, +w: Mm.Buffers, ar: Amb.right(a), +g: Ev(e, n, us, u, j), +gf: Ev(f, n, us, u, x), +wr: Wrote(u, b, j, x, w), +o: Yes(Put.ok(b, e, f)), +h: Clean(a, us, u)) -> Clean(a, us, w):
  match a ar h:
    case Amb{+ws, +v, +b0, +rl, +r} Tuple{Tuple{+hr, +hb}, Tuple{+rd, Tuple{+ap, +ne}}} Tuple{+p, Tuple{+l, Tuple{+q, +t}}}:
      +h0 = {(p, (l, (q, t))) : Clean(Amb{ws, v, b0, rl, r}, us, u)}
      +ca = {kept.rel(ws, us, rl, hr, p) : S.Vars.has(us, G.Rel(), rl)}
      +cb = {kept.base(ws, us, b0, hb, p) : S.Vars.has(us, G.Base(), b0)}
      Fw.or.case(U32.is_eq(b, 0) && ((Is.own(e, G.At.full()) && Fw.Is.bit(f)) || Is.own(e, G.At.count())), U32.is_eq(b, 1) && (Is.cell(e, 1920) || Is.cell(e, 2)), Clean(Amb{ws, v, b0, rl, r}, us, w), o,
        +k => put.links(e, f, ws, v, b0, rl, r, n, us, u, w, j, x, ca, cb, ne, g, gf, (%Uu.u32.eq(b, 0, K.and.l(U32.is_eq(b, 0), (Is.own(e, G.At.full()) && Fw.Is.bit(f)) || Is.own(e, G.At.count()), k)) : Wrote(u, _, j, x, w); wr), K.and.r(U32.is_eq(b, 0), (Is.own(e, G.At.full()) && Fw.Is.bit(f)) || Is.own(e, G.At.count()), k), h0),
        +k => put.cells(e, ws, v, b0, rl, r, n, us, u, w, j, x, cb, Equal.trans(Mu(), Me.Read(u, 0, Base(b0)), Me.Read(v, 0, Base(b0)), Some{r}, read.of(Words(b0, rl, r), v, u, Base(b0), ap, q), rd), g, (%Uu.u32.eq(b, 1, K.and.l(U32.is_eq(b, 1), Is.cell(e, 1920) || Is.cell(e, 2), k)) : Wrote(u, _, j, x, w); wr), K.and.r(U32.is_eq(b, 1), Is.cell(e, 1920) || Is.cell(e, 2), k), h0))

def put.one(x: St, +b: U32, +e: Sh.Exp, +f: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +j: U32, +y: U32, +w: Mm.Buffers, +ar: Amb.right(a), +g: Ev(e, n, us, u, j), +gf: Ev(f, n, us, u, y), +wr: {Me.Write(u, b, j, y) == Some{w} : Maybe<&2, Mm.Buffers>}, h: St.now(a, x, us, u)) -> St.now(a, Put.st(b, e, f, x), us, w):
  match x h:
    case St{+cl, _, _} Tuple{hf, Tuple{c, l}}:
      (hf, (Fw.may(cl, Put.ok(b, e, f), Clean(a, us, u), Clean(a, us, w), c, +o => +q => clean.put(a, b, e, f, n, us, u, j, y, w, ar, g, gf, wr, o, q)), l))

def puts(xs: Sts(), +b: U32, +e: Sh.Exp, +f: Sh.Exp, +a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +j: U32, +y: U32, +w: Mm.Buffers, +ar: Amb.right(a), +g: Ev(e, n, us, u, j), +gf: Ev(f, n, us, u, y), +wr: {Me.Write(u, b, j, y) == Some{w} : Maybe<&2, Mm.Buffers>}, h: Now(a, xs, us, u)) -> Now(a, Puts(b, e, f, xs), us, w):
  match xs h:
    case Nil{} e0:
      e0
    case Con{+x, _} Inl{p}:
      Inl{put.one(x, b, e, f, a, n, us, u, j, y, w, ar, g, gf, wr, p)}
    case Con{_, +rest} Inr{r}:
      Inr{puts(rest, b, e, f, a, n, us, u, j, y, w, ar, g, gf, wr, r)}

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

# The turn
# --------

def Good(xs: Sts()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{St{cl, _, +fs}, rest}:
      Fw.Fits(cl, Fw.Look(fs, G.Fail())) && Good(rest)

def Fine(+a: Amb, +s: Me.St) -> Data:
  Gc.Alt(S.Vars.has(C.St.vs(s), G.Fail(), 0), Gc.And(S.Vars.has(C.St.vs(s), G.Fail(), 1), Clean(a, C.St.vs(s), C.St.bs(s))))

def good.one(cl: Bool, +fs: Fw.Facts(), +a: Amb, +s: Me.St, +g: Yes(Fw.Fits(cl, Fw.Look(fs, G.Fail()))), +f: Fw.Facts.now(fs, C.St.vs(s)), c: Gc.Alt(No(cl), Clean(a, C.St.vs(s), C.St.bs(s)))) -> Fine(a, s):
  match cl c:
    case True{} Inl{e}:
      K.ft(Fine(a, s), e)
    case True{} Inr{x}:
      Fw.or.case(Fw.Zero(Fw.Look(fs, G.Fail())), Fw.Is.one.may(Fw.Look(fs, G.Fail())), Fine(a, s), g, z => Inl{Fw.look.at(fs, G.Fail(), 0, C.St.vs(s), Fw.zero.may(Fw.Look(fs, G.Fail()), z), f)}, o => Inr{(Fw.look.at(fs, G.Fail(), 1, C.St.vs(s), Fw.one.may(Fw.Look(fs, G.Fail()), o), f), x)})
    case False{} _:
      Inl{Fw.look.at(fs, G.Fail(), 0, C.St.vs(s), Fw.zero.may(Fw.Look(fs, G.Fail()), g), f)}

def good(xs: Sts(), +a: Amb, +s: Me.St, g: Yes(Good(xs)), h: Now(a, xs, C.St.vs(s), C.St.bs(s))) -> Fine(a, s):
  match xs g h:
    case Nil{} _ e:
      Empty.absurd(Fine(a, s), e)
    case Con{St{+cl, +me, +fs}, +rest} +g Inl{Tuple{f, Tuple{c, _}}}:
      good.one(cl, fs, a, s, K.and.l(Fw.Fits(cl, Fw.Look(fs, G.Fail())), Good(rest), g), f, c)
    case Con{St{+cl, _, +fs}, +rest} +g Inr{r}:
      good(rest, a, s, K.and.r(Fw.Fits(cl, Fw.Look(fs, G.Fail())), Good(rest), g), r)

# a helper behind the head of the turn, at the goto behind a collection
def Start() -> Sts():
  [St{True{}, True{}, [Fw.Fact{G.Fail(), Some{0}}, Fw.Fact{G.Again(), Some{0}}, Fw.Fact{G.Goes(), Some{0}}, Fw.Fact{G.Taken(), None{}}, Fw.Fact{Ma.Many.var(), Some{0}}, Fw.Fact{Ma.Code(), Some{Fw.Goto()}}, Fw.Fact{Ma.XHi(), Some{1920}}, Fw.Fact{G.Mode(), Some{G.Mode.none()}}]}]

def Jump() -> Sh.Code:
  Fw.Op(Ma.Op.goto_one{})

def turn.good() -> Yes(Good(Flow(Fw.Tail(), Merge(Flow(Jump(), Start()))))):
  {==}

# the switch comes to this instruction
def comes(+n: U32, +us: Xs(), +u: Mm.Buffers) -> {Me.Code.run(Fw.Cases(Ma.Ops.all()), n, U32.and(Fw.Goto(), 127), 0, us, u) == Me.Code.run(Jump(), n, U32.and(Fw.Goto(), 127), U32.and(Fw.Goto(), 127), us, u) : End()}:
  {==}

def ran(+a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +ar: Amb.right(a), +h: Now(a, Start(), us, u), +hc: S.Vars.has(us, Ma.Code(), Fw.Goto()), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, us, u) == Some{s} : End()}) -> Fine(a, s):
  +k = U32.and(Fw.Goto(), 127)
  C.ran(Fine(a, s), Me.Code.run(Fw.Cases(Ma.Ops.all()), n, k, 0, us, u), ws => ds => Me.Code.run(Fw.Tail(), n, 0, 0, ws, ds), s,
    (%hc : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, a => Some{U32.and(a, 127)}), z => Me.St.then(Me.Code.run(Fw.Cases(Ma.Ops.all()), n, z, 0, us, u), ws => ds => Me.Code.run(Fw.Tail(), n, 0, 0, ws, ds))) == Some{s} : End()}; r),
    +ws => +ds => p => q => good(Flow(Fw.Tail(), Merge(Flow(Jump(), Start()))), a, s, turn.good(), sound(Fw.Tail(), Merge(Flow(Jump(), Start())), a, n, 0, 0, ws, ds, s, ar, merge(Flow(Jump(), Start()), a, ws, ds,
      sound(Jump(), Start(), a, n, k, k, us, u, Me.St{ws, ds}, ar, h, (%comes(n, us, u) : {_ == Some{Me.St{ws, ds}} : End()}; p))), q)))

# Before the head of the turn. k: what is known of Many
def Before(+k: Maybe<&2, U32>) -> Sts():
  [St{True{}, True{}, [Fw.Fact{G.Fail(), Some{0}}, Fw.Fact{G.Again(), Some{0}}, Fw.Fact{G.Goes(), Some{0}}, Fw.Fact{G.Taken(), None{}}, Fw.Fact{Ma.Many.var(), k}, Fw.Fact{Ma.Code(), None{}}, Fw.Fact{Ma.XHi(), None{}}, Fw.Fact{G.Mode(), Some{G.Mode.none()}}]}]

def head.good() -> {Flow(Fw.Head(), Before(None{})) == Before(Some{0}) : Sts()}:
  {==}

# the variables of a helper between two turns
def Rests(+vs: Xs()) -> Data:
  Gc.And(Gc.And(S.Vars.has(vs, G.Fail(), 0), Gc.And(S.Vars.has(vs, G.Again(), 0), Gc.And(S.Vars.has(vs, G.Goes(), 0), Gc.And(Fw.There(vs, G.Taken()), Gc.And(Fw.There(vs, Ma.Many.var()), Gc.And(Fw.There(vs, Ma.Code()), Gc.And(Fw.There(vs, Ma.XHi()), S.Vars.has(vs, G.Mode(), G.Mode.none())))))))),
    Gc.And(Helper(vs), Hp.Ex(U32, x => S.Vars.has(vs, G.Fc(), x))))

def begins(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +r: U32, h: Rests(vs)) -> Now(Amb{vs, v, b, rl, r}, Before(None{}), vs, v):
  match h:
    case Tuple{Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, a8}}}}}}}, Tuple{hp, Tuple{+x, +f}}}:
      Inl{((a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, Unit{})))))))), (Inr{(Fw.stays(Kept(), vs), ((x, (x, (f, (f, K.le.refl(U32.to_nat(x)))))), (Pl.from.none(Words(b, rl, r), v), Inl{{==}})))}, Inr{hp}))}

def At(+us: Xs()) -> Data:
  Hp.Ex(U32, c => Hp.Ex(U32, y => Gc.And(S.Vars.has(us, Ma.Code(), c), Gc.And(S.Vars.has(us, Ma.XHi(), y), Yes(U32.is_eq(c, Fw.Goto()) && U32.is_eq(y, 1920))))))

def Two(+us: Xs()) -> Data:
  Gc.And(S.Vars.has(us, Ma.Code(), Fw.Goto()), S.Vars.has(us, Ma.XHi(), 1920))

def two(+us: Xs(), h: At(us)) -> Two(us):
  match h:
    case Tuple{+c, Tuple{+y, Tuple{+a, Tuple{+b, +e}}}}:
      ((%Uu.u32.eq(c, Fw.Goto(), K.and.l(U32.is_eq(c, Fw.Goto()), U32.is_eq(y, 1920), e)) : S.Vars.has(us, Ma.Code(), _); a), (%Uu.u32.eq(y, 1920, K.and.r(U32.is_eq(c, Fw.Goto()), U32.is_eq(y, 1920), e)) : S.Vars.has(us, Ma.XHi(), _); b))

def starts(+a: Amb, +us: Xs(), +u: Mm.Buffers, c: Two(us), h: Now(a, Before(Some{0}), us, u)) -> Now(a, Start(), us, u):
  match c h:
    case _ Inr{e}:
      Empty.absurd(Now(a, Start(), us, u), e)
    case Tuple{c1, c2} Inl{Tuple{Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{_, Tuple{_, Tuple{a8, _}}}}}}}}, r}}:
      Inl{((a1, (a2, (a3, (a4, (a5, (c1, (c2, (a8, Unit{})))))))), r)}

# LEMMA
def wrote(+vs: Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +r: U32, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +ar: Amb.right(Amb{vs, v, b, rl, r}), +h: Rests(vs), +e: {Me.Code.run(Fw.Head(), n, 0, 0, vs, v) == Some{Me.St{us, u}} : End()}, c: At(us), t: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, us, u) == Some{s} : End()}) -> Fine(Amb{vs, v, b, rl, r}, s):
  +a = {Amb{vs, v, b, rl, r} : Amb}
  +k = {two(us, c) : Two(us)}
  ran(a, n, us, u, s, ar, starts(a, us, u, k, (%head.good() : Now(a, _, us, u); sound(Fw.Head(), Before(None{}), a, n, 0, 0, vs, v, Me.St{us, u}, ar, begins(vs, v, b, rl, r, h), e))),
    K.p2.fst(S.Vars.has(us, Ma.Code(), Fw.Goto()), S.Vars.has(us, Ma.XHi(), 1920), k), t)

# The first lane does not fail there
# ----------------------------------

def First.start(+k: Maybe<&2, U32>, +c: Maybe<&2, U32>, +x: Maybe<&2, U32>) -> Sts():
  [St{False{}, False{}, [Fw.Fact{G.Fail(), Some{0}}, Fw.Fact{G.Again(), Some{0}}, Fw.Fact{G.Goes(), Some{0}}, Fw.Fact{G.Taken(), None{}}, Fw.Fact{Ma.Many.var(), k}, Fw.Fact{Ma.Code(), c}, Fw.Fact{Ma.XHi(), x}, Fw.Fact{G.Me(), Some{0}}]}]

def first.head() -> {Flow(Fw.Head(), First.start(None{}, None{}, None{})) == First.start(Some{0}, None{}, None{}) : Sts()}:
  {==}

def None.fails(xs: Sts()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{St{_, _, +fs}, rest}:
      Fw.Zero(Fw.Look(fs, G.Fail())) && None.fails(rest)

def first.good() -> Yes(None.fails(Flow(Fw.Tail(), Merge(Flow(Jump(), First.start(Some{0}, Some{Fw.Goto()}, Some{1920})))))):
  {==}

def none.fails(xs: Sts(), +a: Amb, +s: Me.St, g: Yes(None.fails(xs)), h: Now(a, xs, C.St.vs(s), C.St.bs(s))) -> S.Vars.has(C.St.vs(s), G.Fail(), 0):
  match xs g h:
    case Nil{} _ e:
      Empty.absurd(S.Vars.has(C.St.vs(s), G.Fail(), 0), e)
    case Con{St{_, _, +fs}, +rest} +g Inl{Tuple{f, _}}:
      Fw.look.at(fs, G.Fail(), 0, C.St.vs(s), Fw.zero.may(Fw.Look(fs, G.Fail()), K.and.l(Fw.Zero(Fw.Look(fs, G.Fail())), None.fails(rest), g)), f)
    case Con{St{_, _, +fs}, +rest} +g Inr{r}:
      none.fails(rest, a, s, K.and.r(Fw.Zero(Fw.Look(fs, G.Fail())), None.fails(rest), g), r)

def First.rests(+vs: Xs()) -> Data:
  Gc.And(S.Vars.has(vs, G.Fail(), 0), Gc.And(S.Vars.has(vs, G.Again(), 0), Gc.And(S.Vars.has(vs, G.Goes(), 0), Gc.And(Fw.There(vs, G.Taken()), Gc.And(Fw.There(vs, Ma.Many.var()), Gc.And(Fw.There(vs, Ma.Code()), Gc.And(Fw.There(vs, Ma.XHi()), S.Vars.has(vs, G.Me(), 0))))))))

def first.begins(+a: Amb, +vs: Xs(), +v: Mm.Buffers, h: First.rests(vs)) -> Now(a, First.start(None{}, None{}, None{}), vs, v):
  match h:
    case Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, a8}}}}}}}:
      Inl{((a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, Unit{})))))))), (Inl{{==}}, Inl{{==}}))}

def first.starts(+a: Amb, +us: Xs(), +u: Mm.Buffers, c: Two(us), h: Now(a, First.start(Some{0}, None{}, None{}), us, u)) -> Now(a, First.start(Some{0}, Some{Fw.Goto()}, Some{1920}), us, u):
  match c h:
    case _ Inr{e}:
      Empty.absurd(Now(a, First.start(Some{0}, Some{Fw.Goto()}, Some{1920}), us, u), e)
    case Tuple{c1, c2} Inl{Tuple{Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{_, Tuple{_, Tuple{a8, _}}}}}}}}, r}}:
      Inl{((a1, (a2, (a3, (a4, (a5, (c1, (c2, (a8, Unit{})))))))), r)}

def first.ran(+a: Amb, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +ar: Amb.right(a), +h: Now(a, First.start(Some{0}, Some{Fw.Goto()}, Some{1920}), us, u), +hc: S.Vars.has(us, Ma.Code(), Fw.Goto()), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, us, u) == Some{s} : End()}) -> S.Vars.has(C.St.vs(s), G.Fail(), 0):
  +k = U32.and(Fw.Goto(), 127)
  +st = {First.start(Some{0}, Some{Fw.Goto()}, Some{1920}) : Sts()}
  C.ran(S.Vars.has(C.St.vs(s), G.Fail(), 0), Me.Code.run(Fw.Cases(Ma.Ops.all()), n, k, 0, us, u), ws => ds => Me.Code.run(Fw.Tail(), n, 0, 0, ws, ds), s,
    (%hc : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, a => Some{U32.and(a, 127)}), z => Me.St.then(Me.Code.run(Fw.Cases(Ma.Ops.all()), n, z, 0, us, u), ws => ds => Me.Code.run(Fw.Tail(), n, 0, 0, ws, ds))) == Some{s} : End()}; r),
    +ws => +ds => p => q => none.fails(Flow(Fw.Tail(), Merge(Flow(Jump(), st))), a, s, first.good(), sound(Fw.Tail(), Merge(Flow(Jump(), st)), a, n, 0, 0, ws, ds, s, ar, merge(Flow(Jump(), st), a, ws, ds,
      sound(Jump(), st, a, n, k, k, us, u, Me.St{ws, ds}, ar, h, (%comes(n, us, u) : {_ == Some{Me.St{ws, ds}} : End()}; p))), q)))

# LEMMA
def first(+a: Amb, +vs: Xs(), +v: Mm.Buffers, +n: U32, +us: Xs(), +u: Mm.Buffers, +s: Me.St, +ar: Amb.right(a), +h: First.rests(vs), +e: {Me.Code.run(Fw.Head(), n, 0, 0, vs, v) == Some{Me.St{us, u}} : End()}, c: At(us), t: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, us, u) == Some{s} : End()}) -> S.Vars.has(C.St.vs(s), G.Fail(), 0):
  +k = {two(us, c) : Two(us)}
  first.ran(a, n, us, u, s, ar, first.starts(a, us, u, k, (%first.head() : Now(a, _, us, u); sound(Fw.Head(), First.start(None{}, None{}, None{}), a, n, 0, 0, vs, v, Me.St{us, u}, ar, first.begins(a, vs, v, h), e))),
    K.p2.fst(S.Vars.has(us, Ma.Code(), Fw.Goto()), S.Vars.has(us, Ma.XHi(), 1920), k), t)

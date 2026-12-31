# Codes that have a meaning
# =========================
#
# A code of a lane has a meaning when each word that it reads or writes is there. Calm says it of a code by its text: it reads and writes only the fixed words of its own slice, and the one that says how large the frames are,
# and it shifts by less than 32. A lane may also touch the fixed words of the first lane. A place may also be a sum of numbers and of variables whose value is known (Num). LEMMA calm: then the code runs from each state in which the lane knows its slice (Here), and what it does not set (ks) is as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/value.bend as Vl
import ./park_words.bend as Pw
import ./places.bend as Pl

def Vals() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What the lane knows
# -------------------

# a variable with its number
type Num is Data:
  Num{i: U32, v: Nat}

def Nums() -> Data:
  List<&2, Num>

# rel: whether it knows where its links are; xs: the variables whose value it knows; raw: whether the code speaks of the slice alone, as before Group.slice, and the buffer 0 is the slice
type Env is Data:
  Env{rel: Bool, xs: Nums(), raw: Bool}

def Env.raw(kr: Env) -> Bool:
  match kr:
    case Env{_, _, b}:
      b

def Env.of(kr: Env) -> Bool:
  match kr:
    case Env{b, _, _}:
      b

def Env.xs(kr: Env) -> Nums():
  match kr:
    case Env{_, xs, _}:
      xs

def Names(xs: Nums()) -> Vals():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Num{i, _}, rest}:
      Con{i, Names(rest)}

# it knows its links and nothing more, or not even those
def On() -> Env:
  Env{True{}, Nil{}, False{}}

def Off() -> Env:
  Env{False{}, Nil{}, False{}}

# what a code may write
type Mode is Data:
  # nothing
  Same{}
  # each fixed word
  Free{}
  # and the word i of the memory stays; or the word y of the frames; or the word j of the links
  Mem{i: U32}
  Frame{y: Nat}
  Link{j: Nat}
  # or the register y
  Low{y: Nat}
  # or how many words the buffer b has
  Sized{b: U32}

def Find(xs: Nums(), +i: U32) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      None{}
    case Con{Num{j, v}, rest}:
      Bool.pick(Maybe<&2, Nat>, U32.is_eq(j, i), Some{v}, Find(rest, i))

# The text
# --------

def Is.var(e: Sh.Exp, +i: U32) -> Bool:
  match e:
    case Sh.Exp.var{j}:
      U32.is_eq(j, i)
    case _:
      False{}

def Is.k(e: Sh.Exp, +x: U32) -> Bool:
  match e:
    case Sh.Exp.k{c}:
      U32.is_eq(c, x)
    case _:
      False{}

def Is.one(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{c}:
      U32.is_eq(c, 1)
    case _:
      False{}

def Sum(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match a b:
    case Some{x} Some{y}:
      Some{Nat.add(x, y)}
    case _ _:
      None{}

def Twice(b: Bool, a: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match b a:
    case True{} Some{+x}:
      Some{Ps.Two(x)}
    case _ _:
      None{}

def Joined(o: Sh.Bin, a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, one: Bool) -> Maybe<&2, Nat>:
  match o:
    case Sh.Bin.add{}:
      Sum(a, b)
    case Sh.Bin.shl{}:
      Twice(one, a)
    case _:
      None{}

# the number that an expression is
def Val(e: Sh.Exp, +xs: Nums()) -> Maybe<&2, Nat>:
  match e:
    case Sh.Exp.k{c}:
      Some{U32.to_nat(c)}
    case Sh.Exp.var{i}:
      Find(xs, i)
    case Sh.Exp.op{o, x, +y}:
      Joined(o, Val(x, xs), Val(y, xs), Is.one(y))
    case _:
      None{}

def Less(m: Maybe<&2, Nat>, +n: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      Nat.is_lt(v, n)

def Is.small(e: Sh.Exp, +n: Nat, +xs: Nums()) -> Bool:
  Less(Val(e, xs), n)

def Is.add(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case _:
      False{}

def Is.and(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.and{}:
      True{}
    case _:
      False{}

# a register, or a word of the links
def Is.rest(e: Sh.Exp, +kr: Env) -> Bool:
  match e:
    case Sh.Exp.k{c}:
      Nat.is_lt(U32.to_nat(c), 128n)
    case Sh.Exp.op{o, x, y}:
      Is.add(o) && (Is.var(x, G.Rel()) && (Env.of(kr) && Is.small(y, 128n, Env.xs(kr))))
    case _:
      False{}

def Is.minus(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.sub{}:
      True{}
    case _:
      False{}

def Is.back(e: Sh.Exp, +kr: Env) -> Bool:
  match e:
    case Sh.Exp.op{o, x, y}:
      Is.minus(o) && (Is.var(y, G.Base()) && Is.small(x, 128n, Env.xs(kr)))
    case _:
      False{}

# a word of the links of the first lane
def Is.first(e: Sh.Exp, +kr: Env) -> Bool:
  match e:
    case Sh.Exp.op{o, x, y}:
      Is.add(o) && (Is.var(x, G.Rel()) && (Env.of(kr) && Is.back(y, kr)))
    case _:
      False{}

# a fixed word of the slice of the lane, or of the first one
def Is.sliced(e: Sh.Exp, +kr: Env) -> Bool:
  match e:
    case Sh.Exp.op{o, x, +y}:
      Is.add(o) && (Is.var(x, G.Base()) && (Is.rest(y, kr) || Is.first(y, kr)))
    case _:
      False{}

def Own.by(raw: Bool, +e: Sh.Exp, +kr: Env) -> Bool:
  match raw:
    case True{}:
      Is.rest(e, kr)
    case False{}:
      Is.sliced(e, kr)

def Is.own(+e: Sh.Exp, +kr: Env) -> Bool:
  Own.by(Env.raw(kr), e, kr)

def Writes(w: Mode) -> Bool:
  match w:
    case Same{}:
      False{}
    case _:
      True{}

# what each write to the slice leaves
def Easy(w: Mode) -> Bool:
  match w:
    case Free{}:
      True{}
    case Mem{_}:
      True{}
    case Sized{_}:
      True{}
    case _:
      False{}

# the place is not the word j of the links
def Not(m: Maybe<&2, Nat>, +j: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      Bool.not(Nat.is_eq(v, j))

def Miss(e: Sh.Exp, +xs: Nums(), +j: Nat) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.op{_, _, y}:
      Not(Val(y, xs), j)
    case _:
      False{}

def Miss.low(e: Sh.Exp, +y: Nat) -> Bool:
  match e:
    case Sh.Exp.k{c}:
      Bool.not(Nat.is_eq(U32.to_nat(c), y))
    case _:
      True{}

def May(w: Mode, +a: Sh.Exp, +kr: Env) -> Bool:
  match w:
    case Same{}:
      False{}
    case Free{}:
      True{}
    case Mem{_}:
      True{}
    case Sized{_}:
      True{}
    case Frame{_}:
      Env.raw(kr)
    case Low{+y}:
      Env.raw(kr) && Miss.low(a, y)
    case Link{+j}:
      Env.raw(kr) && Miss(a, Env.xs(kr), j)

# less than 32
def Is.few(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{c}:
      Nat.is_lt(U32.to_nat(c), 32n)
    case Sh.Exp.op{o, _, y}:
      Is.and(o) && Is.k(y, 31)
    case _:
      False{}

def Total(o: Sh.Bin, few: Bool) -> Bool:
  match o:
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.shl{}:
      few
    case Sh.Bin.shr{}:
      few
    case _:
      True{}

def Known(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def Sure(e: Sh.Exp, +kr: Env) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{+i}:
      Bool.or(Le.Ok(i), Known(Find(Env.xs(kr), i)))
    case Sh.Exp.at{+b, +i}:
      Bool.or(U32.is_eq(b, 0) && Is.own(i, kr), U32.is_eq(b, 3) && Is.k(i, 4))
    case Sh.Exp.op{o, x, +y}:
      Sure(x, kr) && (Sure(y, kr) && Total(o, Is.few(y)))
    case Sh.Exp.ones{x}:
      Sure(x, kr)
    case Sh.Exp.pick{c, x, y}:
      Sure(c, kr) && (Sure(x, kr) && Sure(y, kr))
    case Sh.Exp.lane{}:
      True{}

# i is none of ks
def Nin(ks: Vals(), +i: U32) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.not(U32.is_eq(i, k)) && Nin(rest, i)

# kr: whether the lane knows where its links are; w: whether it may write
def Calm(c: Sh.Code, +kr: Env, +w: Mode, +ks: Vals()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, e, d}:
      Sure(e, kr) && ((Nin(Con{G.Base(), Con{G.Rel(), ks}}, i) && Nin(Names(Env.xs(kr)), i)) && Calm(d, kr, w, ks))
    case Sh.Code.put{b, +a, e, d}:
      May(w, a, kr) && ((U32.is_eq(b, 0) && Is.own(a, kr)) && (Sure(e, kr) && Calm(d, kr, w, ks)))
    case Sh.Code.if{t, a, b, d}:
      Sure(t, kr) && (Calm(a, kr, w, ks) && (Calm(b, kr, w, ks) && Calm(d, kr, w, ks)))
    case _:
      False{}

# The state
# ---------

def Need(+two: Nat) -> Nat:
  Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)

# the lane l knows its slice, and control has all of them
# how many words the buffer 0 has
def Top(raw: Bool, +two: Nat) -> Nat:
  match raw:
    case True{}:
      Sl.Slice.size(two)
    case False{}:
      Need(two)

def Base.held(raw: Bool, +l: Nat, +two: Nat, +vs: Vals()) -> Data:
  match raw:
    case True{}:
      Unit
    case False{}:
      Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))))

def Nums.held(xs: Nums(), +vs: Vals()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Num{+i, +v}, rest}:
      K.P2(Ps.Held(vs, i, Gr.U(v)), Nums.held(rest, vs))

def Rel.held(b: Bool, +two: Nat, +vs: Vals()) -> Data:
  match b:
    case True{}:
      Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))
    case False{}:
      Unit

def Here(+kr: Env, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  K.P2(K.P2(Li.Le(1n+l, 64n), Le.Room(vs)), K.P2(K.P2(Base.held(Env.raw(kr), l, two, vs), K.P2(Rel.held(Env.of(kr), two, vs), Nums.held(Env.xs(kr), vs))),
    K.P2(Pw.Room(bs, 0, Top(Env.raw(kr), two)), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>})))

# there is a value
def Some.of(+m: Maybe<&2, U32>) -> Data:
  Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>

# Expressions
# -----------

def is.var(e: Sh.Exp, +i: U32, h: Yes(Is.var(e, i))) -> {e == Sh.Exp.var{i} : Sh.Exp}:
  match e:
    case Sh.Exp.k{+p0}:
      K.ff({Sh.Exp.k{p0} == Sh.Exp.var{i} : Sh.Exp}, h)
    case Sh.Exp.var{+j}:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.var{z}, j, i, Q.eq.of(j, i, h))
    case Sh.Exp.at{+p0, +p1}:
      K.ff({Sh.Exp.at{p0, p1} == Sh.Exp.var{i} : Sh.Exp}, h)
    case Sh.Exp.op{+p0, +p1, +p2}:
      K.ff({Sh.Exp.op{p0, p1, p2} == Sh.Exp.var{i} : Sh.Exp}, h)
    case Sh.Exp.ones{+p0}:
      K.ff({Sh.Exp.ones{p0} == Sh.Exp.var{i} : Sh.Exp}, h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff({Sh.Exp.pick{p0, p1, p2} == Sh.Exp.var{i} : Sh.Exp}, h)
    case Sh.Exp.lane{}:
      K.ff({Sh.Exp.lane{} == Sh.Exp.var{i} : Sh.Exp}, h)

def is.k(e: Sh.Exp, +x: U32, h: Yes(Is.k(e, x))) -> {e == Sh.Exp.k{x} : Sh.Exp}:
  match e:
    case Sh.Exp.k{+c}:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.k{z}, c, x, Q.eq.of(c, x, h))
    case Sh.Exp.var{+p0}:
      K.ff({Sh.Exp.var{p0} == Sh.Exp.k{x} : Sh.Exp}, h)
    case Sh.Exp.at{+p0, +p1}:
      K.ff({Sh.Exp.at{p0, p1} == Sh.Exp.k{x} : Sh.Exp}, h)
    case Sh.Exp.op{+p0, +p1, +p2}:
      K.ff({Sh.Exp.op{p0, p1, p2} == Sh.Exp.k{x} : Sh.Exp}, h)
    case Sh.Exp.ones{+p0}:
      K.ff({Sh.Exp.ones{p0} == Sh.Exp.k{x} : Sh.Exp}, h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff({Sh.Exp.pick{p0, p1, p2} == Sh.Exp.k{x} : Sh.Exp}, h)
    case Sh.Exp.lane{}:
      K.ff({Sh.Exp.lane{} == Sh.Exp.k{x} : Sh.Exp}, h)

def is.one(e: Sh.Exp, h: Yes(Is.one(e))) -> {e == Sh.Exp.k{1} : Sh.Exp}:
  match e:
    case Sh.Exp.k{+c}:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.k{z}, c, 1, Q.eq.of(c, 1, h))
    case Sh.Exp.var{+p0}:
      K.ff({Sh.Exp.var{p0} == Sh.Exp.k{1} : Sh.Exp}, h)
    case Sh.Exp.op{+p0, +p1, +p2}:
      K.ff({Sh.Exp.op{p0, p1, p2} == Sh.Exp.k{1} : Sh.Exp}, h)
    case Sh.Exp.at{+p0, +p1}:
      K.ff({Sh.Exp.at{p0, p1} == Sh.Exp.k{1} : Sh.Exp}, h)
    case Sh.Exp.ones{+p0}:
      K.ff({Sh.Exp.ones{p0} == Sh.Exp.k{1} : Sh.Exp}, h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff({Sh.Exp.pick{p0, p1, p2} == Sh.Exp.k{1} : Sh.Exp}, h)
    case Sh.Exp.lane{}:
      K.ff({Sh.Exp.lane{} == Sh.Exp.k{1} : Sh.Exp}, h)

def find.if(b: Bool, +j: U32, +v: Nat, +i: U32, +m: Maybe<&2, Nat>, +vs: Vals(), +w: Nat, +e: {U32.is_eq(j, i) == b : Bool}, h: Ps.Held(vs, j, Gr.U(v)), q: {Bool.pick(Maybe<&2, Nat>, b, Some{v}, m) == Some{w} : Maybe<&2, Nat>}, next: {m == Some{w} : Maybe<&2, Nat>} -> Ps.Held(vs, i, Gr.U(w))) -> Ps.Held(vs, i, Gr.U(w)):
  match b:
    case True{}:
      %K.some.inj(Nat, v, w, q) : Ps.Held(vs, i, Gr.U(_))
      %Q.eq.of(j, i, e) : Ps.Held(vs, _, Gr.U(v))
      h
    case False{}:
      next(q)

def find(xs: Nums(), +i: U32, +vs: Vals(), +w: Nat, h: Nums.held(xs, vs), q: {Find(xs, i) == Some{w} : Maybe<&2, Nat>}) -> Ps.Held(vs, i, Gr.U(w)):
  match xs h:
    case Nil{} _:
      K.none.some(Nat, Ps.Held(vs, i, Gr.U(w)), w, q)
    case Con{Num{+j, +v}, +rest} Tuple{e, es}:
      find.if(U32.is_eq(j, i), j, v, i, Find(rest, i), vs, w, {==}, e, q, g => find(rest, i, vs, w, es, g))

# the number says what the expression is
def Is.val(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, m: Maybe<&2, Nat>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+v}:
      {Me.Exp.eval(e, n, vs, bs) == Some{Gr.U(v)} : Maybe<&2, U32>}

def val.sum(+x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, ha: Is.val(x, n, vs, bs, a), hb: Is.val(y, n, vs, bs, b)) -> Is.val(Sh.Exp.op{Sh.Bin.add{}, x, y}, n, vs, bs, Sum(a, b)):
  match a b ha hb:
    case Some{+u} Some{+w} ea eb:
      Pw.op(Sh.Bin.add{}, x, y, n, vs, bs, Gr.U(u), Gr.U(w), Gr.U(Nat.add(u, w)), ea, eb, Pw.sum(u, w))
    case Some{+u} None{} _ _:
      Unit{}
    case None{} Some{+w} _ _:
      Unit{}
    case None{} None{} _ _:
      Unit{}

def val.twice(b: Bool, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, a: Maybe<&2, Nat>, ha: Is.val(x, n, vs, bs, a), q: {Is.one(y) == b : Bool}) -> Is.val(Sh.Exp.op{Sh.Bin.shl{}, x, y}, n, vs, bs, Twice(b, a)):
  match b a ha:
    case True{} Some{+u} ea:
      %Equal.sym(Sh.Exp, y, Sh.Exp.k{1}, is.one(y, q)) : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.shl{}, x, _}, n, vs, bs) == Some{Gr.U(Ps.Two(u))} : Maybe<&2, U32>}
      Pw.op(Sh.Bin.shl{}, x, Sh.Exp.k{1}, n, vs, bs, Gr.U(u), 1, Gr.U(Ps.Two(u)), ea, {==}, Pw.twice(u))
    case True{} None{} _:
      Unit{}
    case False{} Some{+u} _:
      Unit{}
    case False{} None{} _:
      Unit{}

def val.op(o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, ha: Is.val(x, n, vs, bs, a), hb: Is.val(y, n, vs, bs, b)) -> Is.val(Sh.Exp.op{o, x, y}, n, vs, bs, Joined(o, a, b, Is.one(y))):
  match o:
    case Sh.Bin.add{}:
      val.sum(x, y, n, vs, bs, a, b, ha, hb)
    case Sh.Bin.sub{}:
      Unit{}
    case Sh.Bin.mul{}:
      Unit{}
    case Sh.Bin.div{}:
      Unit{}
    case Sh.Bin.mod{}:
      Unit{}
    case Sh.Bin.and{}:
      Unit{}
    case Sh.Bin.or{}:
      Unit{}
    case Sh.Bin.xor{}:
      Unit{}
    case Sh.Bin.shl{}:
      val.twice(Is.one(y), x, y, n, vs, bs, a, ha, {==})
    case Sh.Bin.shr{}:
      Unit{}
    case Sh.Bin.eq{}:
      Unit{}
    case Sh.Bin.ne{}:
      Unit{}
    case Sh.Bin.lt{}:
      Unit{}
    case Sh.Bin.ge{}:
      Unit{}

def val.var(m: Maybe<&2, Nat>, +i: U32, +n: U32, +vs: Vals(), +bs: Mm.Buffers, h: @+w: Nat -> {m == Some{w} : Maybe<&2, Nat>} -> Ps.Held(vs, i, Gr.U(w))) -> Is.val(Sh.Exp.var{i}, n, vs, bs, m):
  match m:
    case None{}:
      Unit{}
    case Some{+w}:
      h(w)({==})

def val(e: Sh.Exp, +xs: Nums(), +n: U32, +vs: Vals(), +bs: Mm.Buffers, +h: Nums.held(xs, vs)) -> Is.val(e, n, vs, bs, Val(e, xs)):
  match e:
    case Sh.Exp.k{+c}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, c, Gr.U(U32.to_nat(c)), Equal.sym(U32, Gr.U(U32.to_nat(c)), c, Pc.u.to(c)))
    case Sh.Exp.var{+i}:
      val.var(Find(xs, i), i, n, vs, bs, +w => q => find(xs, i, vs, w, h, q))
    case Sh.Exp.op{+o, +x, +y}:
      val.op(o, x, y, n, vs, bs, Val(x, xs), Val(y, xs), val(x, xs, n, vs, bs, h), val(y, xs, n, vs, bs, h))
    case Sh.Exp.at{+p0, +p1}:
      Unit{}
    case Sh.Exp.ones{+p0}:
      Unit{}
    case Sh.Exp.pick{+p0, +p1, +p2}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

# a number below m
def Small.of(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, i => K.P2({Me.Exp.eval(e, n, vs, bs) == Some{Gr.U(i)} : Maybe<&2, U32>}, Li.Le(1n+i, m))>

def small.val(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +m: Nat, a: Maybe<&2, Nat>, q: Is.val(e, n, vs, bs, a), h: Yes(Less(a, m))) -> Small.of(e, n, vs, bs, m):
  match a q:
    case None{} _:
      K.ff(Small.of(e, n, vs, bs, m), h)
    case Some{+v} g:
      (v, (g, K.lt.le(v, m, h)))

def is.small(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +m: Nat, +xs: Nums(), hx: Nums.held(xs, vs), h: Yes(Is.small(e, m, xs))) -> Small.of(e, n, vs, bs, m):
  small.val(e, n, vs, bs, m, Val(e, xs), val(e, xs, n, vs, bs, hx), h)

def small.k(+c: U32, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +m: Nat, h: Yes(Nat.is_lt(U32.to_nat(c), m))) -> Small.of(Sh.Exp.k{c}, n, vs, bs, m):
  is.small(Sh.Exp.k{c}, n, vs, bs, m, Nil{}, Unit{}, h)

def is.add(o: Sh.Bin, h: Yes(Is.add(o))) -> {o == Sh.Bin.add{} : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      {==}
    case Sh.Bin.sub{}:
      K.ff({Sh.Bin.sub{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mul{}:
      K.ff({Sh.Bin.mul{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.div{}:
      K.ff({Sh.Bin.div{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mod{}:
      K.ff({Sh.Bin.mod{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.and{}:
      K.ff({Sh.Bin.and{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.or{}:
      K.ff({Sh.Bin.or{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.xor{}:
      K.ff({Sh.Bin.xor{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shl{}:
      K.ff({Sh.Bin.shl{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shr{}:
      K.ff({Sh.Bin.shr{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.eq{}:
      K.ff({Sh.Bin.eq{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ne{}:
      K.ff({Sh.Bin.ne{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.lt{}:
      K.ff({Sh.Bin.lt{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ge{}:
      K.ff({Sh.Bin.ge{} == Sh.Bin.add{} : Sh.Bin}, h)

def is.and(o: Sh.Bin, h: Yes(Is.and(o))) -> {o == Sh.Bin.and{} : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      K.ff({Sh.Bin.add{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.sub{}:
      K.ff({Sh.Bin.sub{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.mul{}:
      K.ff({Sh.Bin.mul{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.div{}:
      K.ff({Sh.Bin.div{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.mod{}:
      K.ff({Sh.Bin.mod{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.and{}:
      {==}
    case Sh.Bin.or{}:
      K.ff({Sh.Bin.or{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.xor{}:
      K.ff({Sh.Bin.xor{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.shl{}:
      K.ff({Sh.Bin.shl{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.shr{}:
      K.ff({Sh.Bin.shr{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.eq{}:
      K.ff({Sh.Bin.eq{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.ne{}:
      K.ff({Sh.Bin.ne{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.lt{}:
      K.ff({Sh.Bin.lt{} == Sh.Bin.and{} : Sh.Bin}, h)
    case Sh.Bin.ge{}:
      K.ff({Sh.Bin.ge{} == Sh.Bin.and{} : Sh.Bin}, h)

# the word i of a lane
def rest.k(+two: Nat, +i: Nat, h: Li.Le(1n+i, 128n)) -> Li.Le(1n+i, Sl.Slice.size(two)):
  Li.lin([two, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, (h, {==}))

def Rest.of(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat) -> Data:
  Sigma<&2, &2, Nat, i => K.P2({Me.Exp.eval(e, n, vs, bs) == Some{Gr.U(i)} : Maybe<&2, U32>}, Li.Le(1n+i, Sl.Slice.size(two)))>

def rest.num(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat, s: Small.of(e, n, vs, bs, 128n)) -> Rest.of(e, n, vs, bs, two):
  (+i, (+q, +lt)) = s
  (i, (q, rest.k(two, i, lt)))

def rest.link(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat, eo: {o == Sh.Bin.add{} : Sh.Bin}, ex: {x == Sh.Exp.var{G.Rel()} : Sh.Exp}, s: Small.of(y, n, vs, bs, 128n), +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> Rest.of(Sh.Exp.op{o, x, y}, n, vs, bs, two):
  (+i, (+q, +lt)) = s
  %Equal.sym(Sh.Bin, o, Sh.Bin.add{}, eo) : Rest.of(Sh.Exp.op{_, x, y}, n, vs, bs, two)
  %Equal.sym(Sh.Exp, x, Sh.Exp.var{G.Rel()}, ex) : Rest.of(Sh.Exp.op{Sh.Bin.add{}, _, y}, n, vs, bs, two)
  (Nat.add(Sl.Slice.links(two), i), (Pw.op(Sh.Bin.add{}, Sh.Exp.var{G.Rel()}, y, n, vs, bs, Gr.U(Sl.Slice.links(two)), Gr.U(i), Gr.U(Nat.add(Sl.Slice.links(two), i)), hr, q, Pw.sum(Sl.Slice.links(two), i)), Sl.link.word(two, i, lt)))

def rel.yes(kr: Bool, +two: Nat, +vs: Vals(), h: Rel.held(kr, two, vs), y: Yes(kr)) -> Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))):
  match kr h:
    case True{} g:
      g
    case False{} _:
      K.ff(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), y)

def is.rest(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat, +kr: Env, +hr: Rel.held(Env.of(kr), two, vs), +hx: Nums.held(Env.xs(kr), vs), h: Yes(Is.rest(e, kr))) -> Rest.of(e, n, vs, bs, two):
  match e:
    case Sh.Exp.k{+c}:
      rest.num(Sh.Exp.k{c}, n, vs, bs, two, small.k(c, n, vs, bs, 128n, h))
    case Sh.Exp.var{+p0}:
      K.ff(Rest.of(Sh.Exp.var{p0}, n, vs, bs, two), h)
    case Sh.Exp.at{+p0, +p1}:
      K.ff(Rest.of(Sh.Exp.at{p0, p1}, n, vs, bs, two), h)
    case Sh.Exp.op{+o, +x, +y}:
      +g = h
      +g1 = K.and.r(Is.add(o), Is.var(x, G.Rel()) && (Env.of(kr) && Is.small(y, 128n, Env.xs(kr))), g)
      +sm = Is.small(y, 128n, Env.xs(kr))
      +g2 = K.and.r(Is.var(x, G.Rel()), Env.of(kr) && sm, g1)
      rest.link(o, x, y, n, vs, bs, two, is.add(o, K.and.l(Is.add(o), Is.var(x, G.Rel()) && (Env.of(kr) && sm), g)), is.var(x, G.Rel(), K.and.l(Is.var(x, G.Rel()), Env.of(kr) && sm, g1)), is.small(y, n, vs, bs, 128n, Env.xs(kr), hx, K.and.r(Env.of(kr), sm, g2)), rel.yes(Env.of(kr), two, vs, hr, K.and.l(Env.of(kr), sm, g2)))
    case Sh.Exp.ones{+p0}:
      K.ff(Rest.of(Sh.Exp.ones{p0}, n, vs, bs, two), h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff(Rest.of(Sh.Exp.pick{p0, p1, p2}, n, vs, bs, two), h)
    case Sh.Exp.lane{}:
      K.ff(Rest.of(Sh.Exp.lane{}, n, vs, bs, two), h)

# a word of the slice of l, in control
def Own.of(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, i => K.P2({Me.Exp.eval(e, n, vs, bs) == Some{i} : Maybe<&2, U32>}, W.In(bs, 0, i))>

def is.minus(o: Sh.Bin, h: Yes(Is.minus(o))) -> {o == Sh.Bin.sub{} : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      K.ff({Sh.Bin.add{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.sub{}:
      {==}
    case Sh.Bin.mul{}:
      K.ff({Sh.Bin.mul{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.div{}:
      K.ff({Sh.Bin.div{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.mod{}:
      K.ff({Sh.Bin.mod{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.and{}:
      K.ff({Sh.Bin.and{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.or{}:
      K.ff({Sh.Bin.or{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.xor{}:
      K.ff({Sh.Bin.xor{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.shl{}:
      K.ff({Sh.Bin.shl{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.shr{}:
      K.ff({Sh.Bin.shr{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.eq{}:
      K.ff({Sh.Bin.eq{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.ne{}:
      K.ff({Sh.Bin.ne{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.lt{}:
      K.ff({Sh.Bin.lt{} == Sh.Bin.sub{} : Sh.Bin}, h)
    case Sh.Bin.ge{}:
      K.ff({Sh.Bin.ge{} == Sh.Bin.sub{} : Sh.Bin}, h)

# what is the word v of the first lane, less the start of the own slice
def Back.of(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat) -> Data:
  Sigma<&2, &2, Nat, v => K.P2({Me.Exp.eval(e, n, vs, bs) == Some{U32.sub(Gr.U(v), Gr.U(Nat.mul(l, Sl.Slice.size(two))))} : Maybe<&2, U32>}, Li.Le(1n+v, 128n))>

def back.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat, eo: {o == Sh.Bin.sub{} : Sh.Bin}, ey: {y == Sh.Exp.var{G.Base()} : Sh.Exp}, s: Small.of(x, n, vs, bs, 128n), +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))))) -> Back.of(Sh.Exp.op{o, x, y}, n, vs, bs, l, two):
  (+v, (+q, +lt)) = s
  %Equal.sym(Sh.Bin, o, Sh.Bin.sub{}, eo) : Back.of(Sh.Exp.op{_, x, y}, n, vs, bs, l, two)
  %Equal.sym(Sh.Exp, y, Sh.Exp.var{G.Base()}, ey) : Back.of(Sh.Exp.op{Sh.Bin.sub{}, x, _}, n, vs, bs, l, two)
  +b = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  (v, (Pw.op(Sh.Bin.sub{}, x, Sh.Exp.var{G.Base()}, n, vs, bs, Gr.U(v), b, U32.sub(Gr.U(v), b), q, hb, {==}), lt))

def is.back(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +kr: Env, +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +hx: Nums.held(Env.xs(kr), vs), h: Yes(Is.back(e, kr))) -> Back.of(e, n, vs, bs, l, two):
  match e:
    case Sh.Exp.k{+p0}:
      K.ff(Back.of(Sh.Exp.k{p0}, n, vs, bs, l, two), h)
    case Sh.Exp.var{+p0}:
      K.ff(Back.of(Sh.Exp.var{p0}, n, vs, bs, l, two), h)
    case Sh.Exp.at{+p0, +p1}:
      K.ff(Back.of(Sh.Exp.at{p0, p1}, n, vs, bs, l, two), h)
    case Sh.Exp.op{+o, +x, +y}:
      +g = h
      +sm = Is.small(x, 128n, Env.xs(kr))
      +g1 = K.and.r(Is.minus(o), Is.var(y, G.Base()) && sm, g)
      back.op(o, x, y, n, vs, bs, l, two, is.minus(o, K.and.l(Is.minus(o), Is.var(y, G.Base()) && sm, g)), is.var(y, G.Base(), K.and.l(Is.var(y, G.Base()), sm, g1)), is.small(x, n, vs, bs, 128n, Env.xs(kr), hx, K.and.r(Is.var(y, G.Base()), sm, g1)), hb)
    case Sh.Exp.ones{+p0}:
      K.ff(Back.of(Sh.Exp.ones{p0}, n, vs, bs, l, two), h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff(Back.of(Sh.Exp.pick{p0, p1, p2}, n, vs, bs, l, two), h)
    case Sh.Exp.lane{}:
      K.ff(Back.of(Sh.Exp.lane{}, n, vs, bs, l, two), h)

# behind the start of the own slice: a word of it, or one of the first lane
def First.of(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat) -> Data:
  Sigma<&2, &2, Nat, v => K.P2({Me.Exp.eval(e, n, vs, bs) == Some{U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(Gr.U(v), Gr.U(Nat.mul(l, Sl.Slice.size(two)))))} : Maybe<&2, U32>}, Li.Le(1n+v, 128n))>

def first.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat, eo: {o == Sh.Bin.add{} : Sh.Bin}, ex: {x == Sh.Exp.var{G.Rel()} : Sh.Exp}, s: Back.of(y, n, vs, bs, l, two), +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> First.of(Sh.Exp.op{o, x, y}, n, vs, bs, l, two):
  (+v, (+q, +lt)) = s
  %Equal.sym(Sh.Bin, o, Sh.Bin.add{}, eo) : First.of(Sh.Exp.op{_, x, y}, n, vs, bs, l, two)
  %Equal.sym(Sh.Exp, x, Sh.Exp.var{G.Rel()}, ex) : First.of(Sh.Exp.op{Sh.Bin.add{}, _, y}, n, vs, bs, l, two)
  +w = U32.sub(Gr.U(v), Gr.U(Nat.mul(l, Sl.Slice.size(two))))
  +e = Gr.U(Sl.Slice.links(two))
  (v, (Pw.op(Sh.Bin.add{}, Sh.Exp.var{G.Rel()}, y, n, vs, bs, e, w, U32.add(e, w), hr, q, {==}), lt))

def is.first(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +kr: Env, +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +hr: Rel.held(Env.of(kr), two, vs), +hx: Nums.held(Env.xs(kr), vs), h: Yes(Is.first(e, kr))) -> First.of(e, n, vs, bs, l, two):
  match e:
    case Sh.Exp.k{+p0}:
      K.ff(First.of(Sh.Exp.k{p0}, n, vs, bs, l, two), h)
    case Sh.Exp.var{+p0}:
      K.ff(First.of(Sh.Exp.var{p0}, n, vs, bs, l, two), h)
    case Sh.Exp.at{+p0, +p1}:
      K.ff(First.of(Sh.Exp.at{p0, p1}, n, vs, bs, l, two), h)
    case Sh.Exp.op{+o, +x, +y}:
      +g = h
      +bk = Is.back(y, kr)
      +g1 = K.and.r(Is.add(o), Is.var(x, G.Rel()) && (Env.of(kr) && bk), g)
      +g2 = K.and.r(Is.var(x, G.Rel()), Env.of(kr) && bk, g1)
      first.op(o, x, y, n, vs, bs, l, two, is.add(o, K.and.l(Is.add(o), Is.var(x, G.Rel()) && (Env.of(kr) && bk), g)), is.var(x, G.Rel(), K.and.l(Is.var(x, G.Rel()), Env.of(kr) && bk, g1)), is.back(y, n, vs, bs, l, two, kr, hb, hx, K.and.r(Env.of(kr), bk, g2)), rel.yes(Env.of(kr), two, vs, hr, K.and.l(Env.of(kr), bk, g2)))
    case Sh.Exp.ones{+p0}:
      K.ff(First.of(Sh.Exp.ones{p0}, n, vs, bs, l, two), h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff(First.of(Sh.Exp.pick{p0, p1, p2}, n, vs, bs, l, two), h)
    case Sh.Exp.lane{}:
      K.ff(First.of(Sh.Exp.lane{}, n, vs, bs, l, two), h)

def own.rest(+y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat, s: Rest.of(y, n, vs, bs, two), +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +hl: Li.Le(1n+l, 64n), +r: Pw.Room(bs, 0, Need(two))) -> Own.of(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{G.Base()}, y}, n, vs, bs):
  (+i, (+q, +lt)) = s
  +b = Nat.mul(l, Sl.Slice.size(two))
  (Gr.U(Nat.add(b, i)), (Pw.op(Sh.Bin.add{}, Sh.Exp.var{G.Base()}, y, n, vs, bs, Gr.U(b), Gr.U(i), Gr.U(Nat.add(b, i)), hb, q, Pw.sum(b, i)), Pw.room.in(bs, 0, Need(two), r, Nat.add(b, i), Sl.lanes.inside(l, 64n, two, i, Need(two), hl, lt, K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)))))

def own.first(+y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat, s: First.of(y, n, vs, bs, l, two), +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +r: Pw.Room(bs, 0, Need(two))) -> Own.of(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{G.Base()}, y}, n, vs, bs):
  (+v, (+q, +lt)) = s
  +b = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +i = Nat.add(Nat.mul(0n, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), v))
  (Pl.First(b, two, Gr.U(v)), (Pw.op(Sh.Bin.add{}, Sh.Exp.var{G.Base()}, y, n, vs, bs, b, U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(Gr.U(v), b)), Pl.First(b, two, Gr.U(v)), hb, q, {==}),
    (%Equal.sym(U32, Pl.First(b, two, Gr.U(v)), Pl.At(0n, two, v), Pl.first(b, two, v)) : W.In(bs, 0, _); Pw.room.in(bs, 0, Need(two), r, i, Sl.lanes.inside(0n, 64n, two, Nat.add(Sl.Slice.links(two), v), Need(two), {==}, Sl.link.word(two, v, lt), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n))))))

def own.pick(b: Bool, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +kr: Env, +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +hr: Rel.held(Env.of(kr), two, vs), +hx: Nums.held(Env.xs(kr), vs), +hl: Li.Le(1n+l, 64n), +r: Pw.Room(bs, 0, Need(two)), +e: {Is.rest(y, kr) == b : Bool}, h: Yes(b || Is.first(y, kr))) -> Own.of(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{G.Base()}, y}, n, vs, bs):
  match b:
    case True{}:
      own.rest(y, n, vs, bs, l, two, is.rest(y, n, vs, bs, two, kr, hr, hx, e), hb, hl, r)
    case False{}:
      own.first(y, n, vs, bs, l, two, is.first(y, n, vs, bs, l, two, kr, hb, hr, hx, h), hb, r)

def own.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, eo: {o == Sh.Bin.add{} : Sh.Bin}, ex: {x == Sh.Exp.var{G.Base()} : Sh.Exp}, s: Own.of(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{G.Base()}, y}, n, vs, bs)) -> Own.of(Sh.Exp.op{o, x, y}, n, vs, bs):
  %Equal.sym(Sh.Bin, o, Sh.Bin.add{}, eo) : Own.of(Sh.Exp.op{_, x, y}, n, vs, bs)
  %Equal.sym(Sh.Exp, x, Sh.Exp.var{G.Base()}, ex) : Own.of(Sh.Exp.op{Sh.Bin.add{}, _, y}, n, vs, bs)
  s

def is.sliced(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +l: Nat, +two: Nat, +hl: Li.Le(1n+l, 64n), +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +hr: Rel.held(Env.of(kr), two, vs), +hx: Nums.held(Env.xs(kr), vs), +r: Pw.Room(bs, 0, Need(two)), h: Yes(Is.sliced(e, kr))) -> Own.of(e, n, vs, bs):
  match e:
    case Sh.Exp.k{+p0}:
      K.ff(Own.of(Sh.Exp.k{p0}, n, vs, bs), h)
    case Sh.Exp.var{+p0}:
      K.ff(Own.of(Sh.Exp.var{p0}, n, vs, bs), h)
    case Sh.Exp.at{+p0, +p1}:
      K.ff(Own.of(Sh.Exp.at{p0, p1}, n, vs, bs), h)
    case Sh.Exp.op{+o, +x, +y}:
      +g = h
      +an = Is.rest(y, kr) || Is.first(y, kr)
      +g1 = K.and.r(Is.add(o), Is.var(x, G.Base()) && an, g)
      own.op(o, x, y, n, vs, bs, is.add(o, K.and.l(Is.add(o), Is.var(x, G.Base()) && an, g)), is.var(x, G.Base(), K.and.l(Is.var(x, G.Base()), an, g1)), own.pick(Is.rest(y, kr), y, n, vs, bs, l, two, kr, hb, hr, hx, hl, r, {==}, K.and.r(Is.var(x, G.Base()), an, g1)))
    case Sh.Exp.ones{+p0}:
      K.ff(Own.of(Sh.Exp.ones{p0}, n, vs, bs), h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff(Own.of(Sh.Exp.pick{p0, p1, p2}, n, vs, bs), h)
    case Sh.Exp.lane{}:
      K.ff(Own.of(Sh.Exp.lane{}, n, vs, bs), h)

def own.raw(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat, +r: Pw.Room(bs, 0, Sl.Slice.size(two)), s: Rest.of(e, n, vs, bs, two)) -> Own.of(e, n, vs, bs):
  (+i, (+q, +lt)) = s
  (Gr.U(i), (q, Pw.room.in(bs, 0, Sl.Slice.size(two), r, i, lt)))

def own.by(raw: Bool, +e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +l: Nat, +two: Nat, +hl: Li.Le(1n+l, 64n), hb: Base.held(raw, l, two, vs), +hr: Rel.held(Env.of(kr), two, vs), +hx: Nums.held(Env.xs(kr), vs), r: Pw.Room(bs, 0, Top(raw, two)), h: Yes(Own.by(raw, e, kr))) -> Own.of(e, n, vs, bs):
  match raw hb r:
    case True{} _ +r1:
      own.raw(e, n, vs, bs, two, r1, is.rest(e, n, vs, bs, two, kr, hr, hx, h))
    case False{} +h1 +r1:
      is.sliced(e, n, vs, bs, kr, l, two, hl, h1, hr, hx, r1, h)

def is.own(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +l: Nat, +two: Nat, s: Here(kr, l, two, vs, bs), h: Yes(Is.own(e, kr))) -> Own.of(e, n, vs, bs):
  ((+hl, _), ((hb, (+hr, +hx)), (r, _))) = s
  own.by(Env.raw(kr), e, n, vs, bs, kr, l, two, hl, hb, hr, hx, r, h)

def few.and(+m: Maybe<&2, U32>, +b: U32, h: {Maybe.bind(&2, U32, U32, m, a => Some{U32.and(a, 31)}) == Some{b} : Maybe<&2, U32>}) -> Yes(Nat.is_lt(U32.to_nat(b), 32n)):
  match m:
    case None{}:
      K.none.some(U32, Yes(Nat.is_lt(U32.to_nat(b), 32n)), b, h)
    case Some{+a}:
      %K.some.inj(U32, U32.and(a, 31), b, h) : Yes(Nat.is_lt(U32.to_nat(_), 32n))
      Wo.few(a)

def few.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +b: U32, eo: {o == Sh.Bin.and{} : Sh.Bin}, ey: {y == Sh.Exp.k{31} : Sh.Exp}, h: {Me.Exp.eval(Sh.Exp.op{o, x, y}, n, vs, bs) == Some{b} : Maybe<&2, U32>}) -> Yes(Nat.is_lt(U32.to_nat(b), 32n)):
  +h1 = {(%eo : {Me.Exp.eval(Sh.Exp.op{_, x, y}, n, vs, bs) == Some{b} : Maybe<&2, U32>}; h) : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.and{}, x, y}, n, vs, bs) == Some{b} : Maybe<&2, U32>}}
  few.and(Me.Exp.eval(x, n, vs, bs), b, (%ey : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.and{}, x, _}, n, vs, bs) == Some{b} : Maybe<&2, U32>}; h1))

def few.k(+c: U32, +b: U32, q: {Some{c} == Some{b} : Maybe<&2, U32>}, h: Yes(Nat.is_lt(U32.to_nat(c), 32n))) -> Yes(Nat.is_lt(U32.to_nat(b), 32n)):
  %K.some.inj(U32, c, b, q) : Yes(Nat.is_lt(U32.to_nat(_), 32n))
  h

def few(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +b: U32, q: {Me.Exp.eval(e, n, vs, bs) == Some{b} : Maybe<&2, U32>}, h: Yes(Is.few(e))) -> Yes(Nat.is_lt(U32.to_nat(b), 32n)):
  match e q:
    case Sh.Exp.k{+c} q0:
      few.k(c, b, q0, h)
    case Sh.Exp.var{+p0} _:
      K.ff(Yes(Nat.is_lt(U32.to_nat(b), 32n)), h)
    case Sh.Exp.at{+p0, +p1} _:
      K.ff(Yes(Nat.is_lt(U32.to_nat(b), 32n)), h)
    case Sh.Exp.op{+o, +x, +y} q0:
      +g = h
      few.op(o, x, y, n, vs, bs, b, is.and(o, K.and.l(Is.and(o), Is.k(y, 31), g)), is.k(y, 31, K.and.r(Is.and(o), Is.k(y, 31), g)), q0)
    case Sh.Exp.ones{+p0} _:
      K.ff(Yes(Nat.is_lt(U32.to_nat(b), 32n)), h)
    case Sh.Exp.pick{+p0, +p1, +p2} _:
      K.ff(Yes(Nat.is_lt(U32.to_nat(b), 32n)), h)
    case Sh.Exp.lane{} _:
      K.ff(Yes(Nat.is_lt(U32.to_nat(b), 32n)), h)

def shl.sure(+a: U32, +b: U32, h: Yes(Nat.is_lt(U32.to_nat(b), 32n))) -> Some.of(Me.Bin.eval(Sh.Bin.shl{}, a, b)):
  (O.Left(a, U32.to_nat(b)), (%Equal.sym(Bool, Nat.is_lt(U32.to_nat(b), 32n), True{}, h) : {Me.Of(Vl.Int.shift.if(32n, _, Sx.Opc.ShiftLeftLogical{}, Me.Word.of(a), U32.to_nat(b))) == Some{O.Left(a, U32.to_nat(b))} : Maybe<&2, U32>}; {==}))

def shr.sure(+a: U32, +b: U32, h: Yes(Nat.is_lt(U32.to_nat(b), 32n))) -> Some.of(Me.Bin.eval(Sh.Bin.shr{}, a, b)):
  (O.Right(a, U32.to_nat(b)), (%Equal.sym(Bool, Nat.is_lt(U32.to_nat(b), 32n), True{}, h) : {Me.Of(Vl.Int.shift.if(32n, _, Sx.Opc.ShiftRightLogical{}, Me.Word.of(a), U32.to_nat(b))) == Some{O.Right(a, U32.to_nat(b))} : Maybe<&2, U32>}; {==}))

def total(o: Sh.Bin, +q: Bool, +a: U32, +b: U32, h: Yes(Total(o, q)), fw: Yes(q) -> Yes(Nat.is_lt(U32.to_nat(b), 32n))) -> Some.of(Me.Bin.eval(o, a, b)):
  match o:
    case Sh.Bin.add{}:
      (U32.add(a, b), {==})
    case Sh.Bin.sub{}:
      (U32.sub(a, b), {==})
    case Sh.Bin.mul{}:
      (U32.mul(a, b), {==})
    case Sh.Bin.div{}:
      K.ff(Some.of(Me.Bin.eval(Sh.Bin.div{}, a, b)), h)
    case Sh.Bin.mod{}:
      K.ff(Some.of(Me.Bin.eval(Sh.Bin.mod{}, a, b)), h)
    case Sh.Bin.and{}:
      (U32.and(a, b), {==})
    case Sh.Bin.or{}:
      (U32.or(a, b), {==})
    case Sh.Bin.xor{}:
      (U32.xor(a, b), {==})
    case Sh.Bin.shl{}:
      shl.sure(a, b, fw(h))
    case Sh.Bin.shr{}:
      shr.sure(a, b, fw(h))
    case Sh.Bin.eq{}:
      (Me.Bit(U32.is_eq(a, b)), {==})
    case Sh.Bin.ne{}:
      (Me.Bit(U32.is_ne(a, b)), {==})
    case Sh.Bin.lt{}:
      (Me.Bit(U32.is_lt(a, b)), {==})
    case Sh.Bin.ge{}:
      (Me.Bit(U32.is_ge(a, b)), {==})

def op.end(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +a: U32, +b: U32, +ea: {Me.Exp.eval(x, n, vs, bs) == Some{a} : Maybe<&2, U32>}, +eb: {Me.Exp.eval(y, n, vs, bs) == Some{b} : Maybe<&2, U32>}, t: Some.of(Me.Bin.eval(o, a, b))) -> Some.of(Me.Exp.eval(Sh.Exp.op{o, x, y}, n, vs, bs)):
  (+z, +e) = t
  (z, Pw.op(o, x, y, n, vs, bs, a, b, z, ea, eb, e))

def op.sure(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, sx: Some.of(Me.Exp.eval(x, n, vs, bs)), sy: Some.of(Me.Exp.eval(y, n, vs, bs)), h: Yes(Total(o, Is.few(y)))) -> Some.of(Me.Exp.eval(Sh.Exp.op{o, x, y}, n, vs, bs)):
  (+a, +ea) = sx
  (+b, +eb) = sy
  op.end(o, x, y, n, vs, bs, a, b, ea, eb, total(o, Is.few(y), a, b, h, q => few(y, n, vs, bs, b, eb, q)))

def ones.sure(+x: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, sx: Some.of(Me.Exp.eval(x, n, vs, bs))) -> Some.of(Me.Exp.eval(Sh.Exp.ones{x}, n, vs, bs)):
  (+a, +ea) = sx
  (Me.Ones(a), (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, vs, bs), Some{a}, ea) : {Maybe.bind(&2, U32, U32, _, z => Some{Me.Ones(z)}) == Some{Me.Ones(a)} : Maybe<&2, U32>}; {==}))

def pick.sure(+c: Sh.Exp, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, sc: Some.of(Me.Exp.eval(c, n, vs, bs)), sx: Some.of(Me.Exp.eval(x, n, vs, bs)), sy: Some.of(Me.Exp.eval(y, n, vs, bs))) -> Some.of(Me.Exp.eval(Sh.Exp.pick{c, x, y}, n, vs, bs)):
  (+k, +ek) = sc
  (+a, +ea) = sx
  (+b, +eb) = sy
  (Me.Pick(k, a, b), (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, n, vs, bs), Some{k}, ek) : {Maybe.bind(&2, U32, U32, _, +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, bs), +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), w => Some{Me.Pick(j, u, w)}))) == Some{Me.Pick(k, a, b)} : Maybe<&2, U32>};
    %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, vs, bs), Some{a}, ea) : {Maybe.bind(&2, U32, U32, _, +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), w => Some{Me.Pick(k, u, w)})) == Some{Me.Pick(k, a, b)} : Maybe<&2, U32>};
    %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, bs), Some{b}, eb) : {Maybe.bind(&2, U32, U32, _, w => Some{Me.Pick(k, a, w)}) == Some{Me.Pick(k, a, b)} : Maybe<&2, U32>};
    {==}))

def var.sure(m: Maybe<&2, U32>, h: Yes(Maybe.is_some(&2, U32, m))) -> Some.of(m):
  match m:
    case None{}:
      K.ff(Some.of(None{}), h)
    case Some{+x}:
      (x, {==})

# a word that is read
def read.sure(+i: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, o: Own.of(i, n, vs, bs)) -> Some.of(Me.Exp.eval(Sh.Exp.at{0, i}, n, vs, bs)):
  (+j, (+e, +w)) = o
  +x = Pw.Val(Me.Read(bs, 0, j))
  (x, (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(i, n, vs, bs), Some{j}, e) : {Maybe.bind(&2, U32, U32, _, z => Me.Read(bs, 0, z)) == Some{x} : Maybe<&2, U32>}; Pw.read.some(bs, 0, j, w)))

def two.sure(+i: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat, e: {i == Sh.Exp.k{4} : Sh.Exp}, h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> Some.of(Me.Exp.eval(Sh.Exp.at{3, i}, n, vs, bs)):
  %Equal.sym(Sh.Exp, i, Sh.Exp.k{4}, e) : Some.of(Me.Exp.eval(Sh.Exp.at{3, _}, n, vs, bs))
  (Gr.U(two), h)

def two.is(+kr: Env, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, s: Here(kr, l, two, vs, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  (_, (_, (_, h))) = s
  h

def room.of(+kr: Env, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, s: Here(kr, l, two, vs, bs)) -> Le.Room(vs):
  ((_, h), _) = s
  h

def or.no(p: Bool, h: Yes(Bool.or(p, False{}))) -> Yes(p):
  match p:
    case True{}:
      {==}
    case False{}:
      h

def or.zero(+p: Bool, +b: U32, +q: Bool, eb: {b == 0 : U32}, h: Yes(Bool.or(p, U32.is_eq(b, 3) && q))) -> Yes(p):
  or.no(p, (%eb : Yes(Bool.or(p, U32.is_eq(_, 3) && q)); h))

def at.sure(c: Bool, +b: U32, +i: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +l: Nat, +two: Nat, +s: Here(kr, l, two, vs, bs), +e: {U32.is_eq(b, 0) == c : Bool}, h: Yes(Bool.or(c && Is.own(i, kr), U32.is_eq(b, 3) && Is.k(i, 4)))) -> Some.of(Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, bs)):
  match c:
    case True{}:
      +eb = Q.eq.of(b, 0, e)
      %Equal.sym(U32, b, 0, eb) : Some.of(Me.Exp.eval(Sh.Exp.at{_, i}, n, vs, bs))
      read.sure(i, n, vs, bs, is.own(i, n, vs, bs, kr, l, two, s, or.zero(Is.own(i, kr), b, Is.k(i, 4), eb, h)))
    case False{}:
      +g = h
      %Equal.sym(U32, b, 3, Q.eq.of(b, 3, K.and.l(U32.is_eq(b, 3), Is.k(i, 4), g))) : Some.of(Me.Exp.eval(Sh.Exp.at{_, i}, n, vs, bs))
      two.sure(i, n, vs, bs, two, is.k(i, 4, K.and.r(U32.is_eq(b, 3), Is.k(i, 4), g)), two.is(kr, l, two, vs, bs, s))

def nums.of(+kr: Env, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, s: Here(kr, l, two, vs, bs)) -> Nums.held(Env.xs(kr), vs):
  (_, ((_, (_, h)), _)) = s
  h

def var.num(m: Maybe<&2, Nat>, +i: U32, +vs: Vals(), +xs: Nums(), +hx: Nums.held(xs, vs), +e: {Find(xs, i) == m : Maybe<&2, Nat>}, h: Yes(Known(m))) -> Some.of(Me.At(U32, vs, i, 0)):
  match m:
    case None{}:
      K.ff(Some.of(Me.At(U32, vs, i, 0)), h)
    case Some{+w}:
      (Gr.U(w), find(xs, i, vs, w, hx, e))

def var.any(b: Bool, +i: U32, +vs: Vals(), +xs: Nums(), +r: Le.Room(vs), +hx: Nums.held(xs, vs), +e: {Le.Ok(i) == b : Bool}, h: Yes(Bool.or(b, Known(Find(xs, i))))) -> Some.of(Me.At(U32, vs, i, 0)):
  match b:
    case True{}:
      var.sure(Me.At(U32, vs, i, 0), Le.there(vs, i, r, e))
    case False{}:
      var.num(Find(xs, i), i, vs, xs, hx, {==}, h)

# LEMMA: such an expression has a value
def sure(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +l: Nat, +two: Nat, +s: Here(kr, l, two, vs, bs), h: Yes(Sure(e, kr))) -> Some.of(Me.Exp.eval(e, n, vs, bs)):
  match e:
    case Sh.Exp.k{+x}:
      (x, {==})
    case Sh.Exp.var{+i}:
      var.any(Le.Ok(i), i, vs, Env.xs(kr), room.of(kr, l, two, vs, bs, s), nums.of(kr, l, two, vs, bs, s), {==}, h)
    case Sh.Exp.at{+b, +i}:
      at.sure(U32.is_eq(b, 0), b, i, n, vs, bs, kr, l, two, s, {==}, h)
    case Sh.Exp.op{+o, +x, +y}:
      +g = h
      +g1 = K.and.r(Sure(x, kr), Sure(y, kr) && Total(o, Is.few(y)), g)
      op.sure(o, x, y, n, vs, bs, sure(x, n, vs, bs, kr, l, two, s, K.and.l(Sure(x, kr), Sure(y, kr) && Total(o, Is.few(y)), g)), sure(y, n, vs, bs, kr, l, two, s, K.and.l(Sure(y, kr), Total(o, Is.few(y)), g1)), K.and.r(Sure(y, kr), Total(o, Is.few(y)), g1))
    case Sh.Exp.ones{+x}:
      ones.sure(x, n, vs, bs, sure(x, n, vs, bs, kr, l, two, s, h))
    case Sh.Exp.pick{+c, +x, +y}:
      +g = h
      +g1 = K.and.r(Sure(c, kr), Sure(x, kr) && Sure(y, kr), g)
      pick.sure(c, x, y, n, vs, bs, sure(c, n, vs, bs, kr, l, two, s, K.and.l(Sure(c, kr), Sure(x, kr) && Sure(y, kr), g)), sure(x, n, vs, bs, kr, l, two, s, K.and.l(Sure(x, kr), Sure(y, kr), g1)), sure(y, n, vs, bs, kr, l, two, s, K.and.r(Sure(x, kr), Sure(y, kr), g1)))
    case Sh.Exp.lane{}:
      (n, {==})

# Codes
# -----

# the variables ks are the same
def Same(ks: Vals(), +vs: Vals(), +ws: Vals()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      K.P2({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, Same(rest, vs, ws))

def Wrote(w: Mode, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  match w:
    case Same{}:
      {ds == bs : Mm.Buffers}
    case Free{}:
      Unit
    case Mem{+i}:
      {Me.Read(ds, 1, i) == Me.Read(bs, 1, i) : Maybe<&2, U32>}
    case Sized{+b}:
      {W.Size(ds, b) == W.Size(bs, b) : Maybe<&2, U32>}
    case Frame{+y}:
      {Me.Read(ds, 0, Gr.U(y)) == Me.Read(bs, 0, Gr.U(y)) : Maybe<&2, U32>}
    case Low{+y}:
      {Me.Read(ds, 0, Gr.U(y)) == Me.Read(bs, 0, Gr.U(y)) : Maybe<&2, U32>}
    case Link{+j}:
      {Me.Read(ds, 0, Gr.U(Nat.add(Sl.Slice.links(two), j))) == Me.Read(bs, 0, Gr.U(Nat.add(Sl.Slice.links(two), j))) : Maybe<&2, U32>}

# the word is one of the frames, or of the links
def Side(w: Mode, +two: Nat) -> Data:
  match w:
    case Same{}:
      Unit
    case Free{}:
      Unit
    case Mem{_}:
      Unit
    case Sized{_}:
      Unit
    case Frame{+y}:
      K.P2(Li.Le(128n, y), Li.Le(1n+y, Sl.Slice.links(two)))
    case Low{+y}:
      Li.Le(1n+y, 128n)
    case Link{+j}:
      Li.Le(1n+j, 128n)

# the code runs, and then the lane still knows its slice
def Runs(+c: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2({Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, K.P2(Here(kr, l, two, ws, ds), K.P2(Same(ks, vs, ws), Wrote(w, two, bs, ds))))>>

def same.refl(ks: Vals(), +vs: Vals()) -> Same(ks, vs, vs):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      ({==}, same.refl(rest, vs))

def same.trans(ks: Vals(), +us: Vals(), +vs: Vals(), +ws: Vals(), a: Same(ks, us, vs), b: Same(ks, vs, ws)) -> Same(ks, us, ws):
  match ks a b:
    case Nil{} _ _:
      Unit{}
    case Con{+k, +rest} Tuple{e, es} Tuple{f, fs}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, k, 0), Me.At(U32, vs, k, 0), Me.At(U32, us, k, 0), f, e), same.trans(rest, us, vs, ws, es, fs))

def not.no(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def same.with(ks: Vals(), +vs: Vals(), +i: U32, +x: U32, h: Yes(Nin(ks, i))) -> Same(ks, vs, Me.With(U32, vs, i, 0, x)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +g = h
      (Le.with.other(vs, i, k, 0, x, not.no(U32.is_eq(i, k), K.and.l(Bool.not(U32.is_eq(i, k)), Nin(rest, i), g))), same.with(rest, vs, i, x, K.and.r(Bool.not(U32.is_eq(i, k)), Nin(rest, i), g)))

def wrote.refl(w: Mode, +two: Nat, +bs: Mm.Buffers) -> Wrote(w, two, bs, bs):
  match w:
    case Same{}:
      {==}
    case Free{}:
      Unit{}
    case Mem{_}:
      {==}
    case Sized{_}:
      {==}
    case Frame{_}:
      {==}
    case Low{_}:
      {==}
    case Link{_}:
      {==}

def wrote.trans(w: Mode, +two: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Wrote(w, two, as, bs), b: Wrote(w, two, bs, cs)) -> Wrote(w, two, as, cs):
  match w a b:
    case Same{} e f:
      Equal.trans(Mm.Buffers, cs, bs, as, f, e)
    case Free{} _ _:
      Unit{}
    case Sized{+b} e f:
      Equal.trans(Maybe<&2, U32>, W.Size(cs, b), W.Size(bs, b), W.Size(as, b), f, e)
    case Mem{+i} e f:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 1, i), Me.Read(bs, 1, i), Me.Read(as, 1, i), f, e)
    case Low{+y} e f:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Gr.U(y)), Me.Read(bs, 0, Gr.U(y)), Me.Read(as, 0, Gr.U(y)), f, e)
    case Frame{+y} e f:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Gr.U(y)), Me.Read(bs, 0, Gr.U(y)), Me.Read(as, 0, Gr.U(y)), f, e)
    case Link{+j} e f:
      +y = Gr.U(Nat.add(Sl.Slice.links(two), j))
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, y), Me.Read(bs, 0, y), Me.Read(as, 0, y), f, e)

def nums.with(xs: Nums(), +vs: Vals(), +i: U32, +x: U32, h: Nums.held(xs, vs), o: Yes(Nin(Names(xs), i))) -> Nums.held(xs, Me.With(U32, vs, i, 0, x)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Num{+j, +v}, +rest} Tuple{e, es}:
      +g = o
      (Ps.held.other(vs, i, j, Gr.U(v), x, not.no(U32.is_eq(i, j), K.and.l(Bool.not(U32.is_eq(i, j)), Nin(Names(rest), i), g)), e), nums.with(rest, vs, i, x, es, K.and.r(Bool.not(U32.is_eq(i, j)), Nin(Names(rest), i), g)))

def rel.with(kr: Bool, +two: Nat, +vs: Vals(), +i: U32, +x: U32, h: Rel.held(kr, two, vs), ne: {U32.is_eq(i, G.Rel()) == False{} : Bool}) -> Rel.held(kr, two, Me.With(U32, vs, i, 0, x)):
  match kr h:
    case True{} g:
      Ps.held.other(vs, i, G.Rel(), Gr.U(Sl.Slice.links(two)), x, ne, g)
    case False{} _:
      Unit{}

def base.with(raw: Bool, +l: Nat, +two: Nat, +vs: Vals(), +i: U32, +x: U32, h: Base.held(raw, l, two, vs), ne: {U32.is_eq(i, G.Base()) == False{} : Bool}) -> Base.held(raw, l, two, Me.With(U32, vs, i, 0, x)):
  match raw h:
    case True{} _:
      Unit{}
    case False{} g:
      Ps.held.other(vs, i, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))), x, ne, g)

def here.with(+kr: Env, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +i: U32, +x: U32, s: Here(kr, l, two, vs, bs), h: Yes(Nin([G.Base(), G.Rel()], i)), hn: Yes(Nin(Names(Env.xs(kr)), i))) -> Here(kr, l, two, Me.With(U32, vs, i, 0, x), bs):
  ((hl, r), ((hb, (hr, hx)), hm)) = s
  +g = h
  +g1 = K.and.r(Bool.not(U32.is_eq(i, G.Base())), Nin([G.Rel()], i), g)
  ((hl, Le.room.puts([Le.Known{i, x}], vs, r)), ((base.with(Env.raw(kr), l, two, vs, i, x, hb, not.no(U32.is_eq(i, G.Base()), K.and.l(Bool.not(U32.is_eq(i, G.Base())), Nin([G.Rel()], i), g))),
    (rel.with(Env.of(kr), two, vs, i, x, hr, not.no(U32.is_eq(i, G.Rel()), K.and.l(Bool.not(U32.is_eq(i, G.Rel())), True{}, g1))), nums.with(Env.xs(kr), vs, i, x, hx, hn))), hm))

def other.buf(+bs: Mm.Buffers, +j: U32, +x: U32, hi: W.In(bs, 0, j)) -> {Me.Read(St.Do(bs, 0, j, x), 3, 4) == Me.Read(bs, 3, 4) : Maybe<&2, U32>}:
  St.get.do(bs, 0, j, x, 3, 4, hi)

def here.do(+kr: Env, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +j: U32, +x: U32, s: Here(kr, l, two, vs, bs), +hi: W.In(bs, 0, j)) -> Here(kr, l, two, vs, St.Do(bs, 0, j, x)):
  (hv, (hk, (r, h3))) = s
  (hv, (hk, (Pw.room.do(bs, 0, j, x, 0, Top(Env.raw(kr), two), r, hi), Equal.trans(Maybe<&2, U32>, Me.Read(St.Do(bs, 0, j, x), 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, other.buf(bs, j, x, hi), h3))))

# i is none of the names that must stay
def Free(+kr: Env, +ks: Vals(), +i: U32) -> Data:
  K.P2(Yes(Nin([G.Base(), G.Rel()], i)), K.P2(Yes(Nin(ks, i)), Yes(Nin(Names(Env.xs(kr)), i))))

def nin.two(+kr: Env, +ks: Vals(), +i: U32, h: Yes(Nin(Con{G.Base(), Con{G.Rel(), ks}}, i) && Nin(Names(Env.xs(kr)), i))) -> Free(kr, ks, i):
  +h0 = h
  +o = Nin(Names(Env.xs(kr)), i)
  +a = Bool.not(U32.is_eq(i, G.Base()))
  +b = Bool.not(U32.is_eq(i, G.Rel()))
  +g = K.and.l(a && (b && Nin(ks, i)), o, h0)
  +g1 = K.and.r(a, b && Nin(ks, i), g)
  (K.and.i(a, b && True{}, K.and.l(a, b && Nin(ks, i), g), K.and.i(b, True{}, K.and.l(b, Nin(ks, i), g1), {==})), (K.and.r(b, Nin(ks, i), g1), K.and.r(a && (b && Nin(ks, i)), o, h0)))

# first c1, and then c2 on what it left
def runs.then(+c: Sh.Code, +d: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(c, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}, sm: Same(ks, vs, ws), wr: Wrote(w, two, bs, ds), r: Runs(d, n, kr, l, two, w, ks, ws, ds)) -> Runs(c, n, kr, l, two, w, ks, vs, bs):
  (+us, (+es, (+f, (+h, (sn, wn))))) = r
  (us, (es, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, n, 0, 0, vs, bs), Me.Code.run(d, n, 0, 0, ws, ds), Some{Me.St{us, es}}, e, f), (h, (same.trans(ks, vs, ws, us, sm, sn), wrote.trans(w, two, bs, ds, es, wr, wn))))))

def set.of(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, v) == Some{x} : Maybe<&2, U32>}) -> {Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, vs, v) == Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), v) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, v), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, y), v)) == Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), v) : Maybe<&2, Me.St>}
  {==}

def runs.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, s: Some.of(Me.Exp.eval(e, n, vs, bs)), +h: Here(kr, l, two, vs, bs), nn: Free(kr, ks, i), next: @+ws: Vals() -> Here(kr, l, two, ws, bs) -> Runs(d, n, kr, l, two, w, ks, ws, bs)) -> Runs(Sh.Code.set{i, e, d}, n, kr, l, two, w, ks, vs, bs):
  (+x, +ex) = s
  (n1, (n2, n3)) = nn
  +ws = Me.With(U32, vs, i, 0, x)
  runs.then(Sh.Code.set{i, e, d}, d, n, kr, l, two, w, ks, vs, bs, ws, bs, set.of(i, e, d, n, vs, bs, x, ex), same.with(ks, vs, i, x, n2), wrote.refl(w, two, bs), next(ws)(here.with(kr, l, two, vs, bs, i, x, h, n1, n3)))

def put.of(+at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, +j: U32, +x: U32, ha: {Me.Exp.eval(at, n, vs, v) == Some{j} : Maybe<&2, U32>}, he: {Me.Exp.eval(e, n, vs, v) == Some{x} : Maybe<&2, U32>}, hi: W.In(v, 0, j)) ->
  {Me.Code.run(Sh.Code.put{0, at, e, d}, n, 0, 0, vs, v) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, 0, j, x)) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(at, n, vs, v), Some{j}, ha) : {Maybe.bind(&2, U32, Me.St, _, +y => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, 0, y, z), cs => Me.Code.run(d, n, 0, 0, vs, cs)))) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, 0, j, x)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, v), Some{x}, he) : {Maybe.bind(&2, U32, Me.St, _, z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, 0, j, z), cs => Me.Code.run(d, n, 0, 0, vs, cs))) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, 0, j, x)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(v, 0, j, x), Some{St.Do(v, 0, j, x)}, St.do.is(v, 0, j, x, hi)) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Me.Code.run(d, n, 0, 0, vs, cs)) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, 0, j, x)) : Maybe<&2, Me.St>}
  {==}

# Which word it leaves
# --------------------

def low.links(+two: Nat, +p: Nat, h: Li.Le(1n+p, 128n)) -> Li.Le(1n+p, Sl.Slice.links(two)):
  Li.lin([two, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (h, {==}))

def links.size(+two: Nat, +p: Nat, h: Li.Le(1n+p, Sl.Slice.links(two))) -> Li.Le(1n+p, Sl.Slice.size(two)):
  Li.lin([two, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, (h, {==}))

def lt.ne(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.is_eq(1n+p, 0n) == False{} : Bool}, h)
    case 1n+p 1n+q:
      lt.ne(p, q, h)

def eq.flip(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.flip(p, q, h)

def add.ne(a: Nat, +i: Nat, +j: Nat, +h: {Nat.is_eq(i, j) == False{} : Bool}) -> {Nat.is_eq(Nat.add(a, i), Nat.add(a, j)) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+p):
      add.ne(p, i, j, h)

# the word p of the slice is not the word y
def Misses(w: Mode, +two: Nat, +p: Nat) -> Data:
  match w:
    case Same{}:
      Unit
    case Free{}:
      Unit
    case Mem{_}:
      Unit
    case Sized{_}:
      Unit
    case Frame{+y}:
      {Nat.is_eq(p, y) == False{} : Bool}
    case Low{+y}:
      {Nat.is_eq(p, y) == False{} : Bool}
    case Link{+j}:
      {Nat.is_eq(p, Nat.add(Sl.Slice.links(two), j)) == False{} : Bool}

def miss.low(w: Mode, +two: Nat, +c: U32, +kr: Env, +h: Li.Le(1n+U32.to_nat(c), 128n), sd: Side(w, two), hm: Yes(May(w, Sh.Exp.k{c}, kr))) -> Misses(w, two, U32.to_nat(c)):
  match w sd:
    case Same{} _:
      Unit{}
    case Free{} _:
      Unit{}
    case Mem{_} _:
      Unit{}
    case Sized{_} _:
      Unit{}
    case Low{+y} _:
      not.no(Nat.is_eq(U32.to_nat(c), y), K.and.r(Env.raw(kr), Bool.not(Nat.is_eq(U32.to_nat(c), y)), hm))
    case Frame{+y} Tuple{+a, _}:
      lt.ne(U32.to_nat(c), y, K.le.trans(1n+U32.to_nat(c), 128n, y, h, a))
    case Link{+j} _:
      lt.ne(U32.to_nat(c), Nat.add(Sl.Slice.links(two), j), K.le.trans(1n+U32.to_nat(c), Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), j), low.links(two, U32.to_nat(c), h), K.le.add(Sl.Slice.links(two), j)))

def miss.link(w: Mode, +e: Sh.Exp, +kr: Env, +two: Nat, +v: Nat, +sd: Side(w, two), h: Yes(May(w, e, kr)), k: @+j: Nat -> Yes(Miss(e, Env.xs(kr), j)) -> {Nat.is_eq(v, j) == False{} : Bool}) -> Misses(w, two, Nat.add(Sl.Slice.links(two), v)):
  match w:
    case Same{}:
      Unit{}
    case Free{}:
      Unit{}
    case Mem{_}:
      Unit{}
    case Sized{_}:
      Unit{}
    case Low{+y}:
      eq.flip(y, Nat.add(Sl.Slice.links(two), v), lt.ne(y, Nat.add(Sl.Slice.links(two), v), K.le.trans(1n+y, Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), v), low.links(two, y, sd), K.le.add(Sl.Slice.links(two), v))))
    case Frame{+y}:
      (_, b) = sd
      eq.flip(y, Nat.add(Sl.Slice.links(two), v), lt.ne(y, Nat.add(Sl.Slice.links(two), v), K.le.trans(1n+y, Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), v), b, K.le.add(Sl.Slice.links(two), v))))
    case Link{+j}:
      add.ne(Sl.Slice.links(two), v, j, k(j)(K.and.r(Env.raw(kr), Miss(e, Env.xs(kr), j), h)))

def not.is(m: Maybe<&2, Nat>, +v: Nat, +j: Nat, e: {m == Some{v} : Maybe<&2, Nat>}, h: Yes(Not(m, j))) -> {Nat.is_eq(v, j) == False{} : Bool}:
  match m:
    case None{}:
      K.ff({Nat.is_eq(v, j) == False{} : Bool}, h)
    case Some{+u}:
      %K.some.inj(Nat, u, v, e) : {Nat.is_eq(_, j) == False{} : Bool}
      not.no(Nat.is_eq(u, j), h)

# the place p, and that it is not the word that stays
def Spot.of(+w: Mode, +e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat) -> Data:
  Sigma<&2, &2, Nat, p => K.P2({Me.Exp.eval(e, n, vs, bs) == Some{Gr.U(p)} : Maybe<&2, U32>}, K.P2(Li.Le(1n+p, Sl.Slice.size(two)), Misses(w, two, p)))>

def spot.low(+w: Mode, +c: U32, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +two: Nat, +sd: Side(w, two), +h: Li.Le(1n+U32.to_nat(c), 128n), hm: Yes(May(w, Sh.Exp.k{c}, kr))) -> Spot.of(w, Sh.Exp.k{c}, n, vs, bs, two):
  (U32.to_nat(c), (Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, c, Gr.U(U32.to_nat(c)), Equal.sym(U32, Gr.U(U32.to_nat(c)), c, Pc.u.to(c))), (rest.k(two, U32.to_nat(c), h), miss.low(w, two, c, kr, h, sd, hm))))

def spot.val(+w: Mode, +o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +two: Nat, +sd: Side(w, two), eo: {o == Sh.Bin.add{} : Sh.Bin}, ex: {x == Sh.Exp.var{G.Rel()} : Sh.Exp}, +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), m: Maybe<&2, Nat>, +em: {Val(y, Env.xs(kr)) == m : Maybe<&2, Nat>}, q: Is.val(y, n, vs, bs, m), h: Yes(Less(m, 128n)), hm: Yes(May(w, Sh.Exp.op{o, x, y}, kr))) -> Spot.of(w, Sh.Exp.op{o, x, y}, n, vs, bs, two):
  match m q:
    case None{} _:
      K.ff(Spot.of(w, Sh.Exp.op{o, x, y}, n, vs, bs, two), h)
    case Some{+v} +g:
      +e = Sl.Slice.links(two)
      +lt = K.lt.le(v, 128n, h)
      (Nat.add(e, v), ((%Equal.sym(Sh.Bin, o, Sh.Bin.add{}, eo) : {Me.Exp.eval(Sh.Exp.op{_, x, y}, n, vs, bs) == Some{Gr.U(Nat.add(e, v))} : Maybe<&2, U32>}; %Equal.sym(Sh.Exp, x, Sh.Exp.var{G.Rel()}, ex) : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.add{}, _, y}, n, vs, bs) == Some{Gr.U(Nat.add(e, v))} : Maybe<&2, U32>};
        Pw.op(Sh.Bin.add{}, Sh.Exp.var{G.Rel()}, y, n, vs, bs, Gr.U(e), Gr.U(v), Gr.U(Nat.add(e, v)), hr, g, Pw.sum(e, v))), (Sl.link.word(two, v, lt), miss.link(w, Sh.Exp.op{o, x, y}, kr, two, v, sd, hm, +j => g1 => not.is(Val(y, Env.xs(kr)), v, j, em, g1)))))

def spot(e: Sh.Exp, +w: Mode, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +two: Nat, +sd: Side(w, two), +hr: Rel.held(Env.of(kr), two, vs), +hx: Nums.held(Env.xs(kr), vs), h: Yes(Is.rest(e, kr)), hm: Yes(May(w, e, kr))) -> Spot.of(w, e, n, vs, bs, two):
  match e:
    case Sh.Exp.k{+c}:
      spot.low(w, c, n, vs, bs, kr, two, sd, K.lt.le(U32.to_nat(c), 128n, h), hm)
    case Sh.Exp.op{+o, +x, +y}:
      +g = h
      +sm = Is.small(y, 128n, Env.xs(kr))
      +g1 = K.and.r(Is.add(o), Is.var(x, G.Rel()) && (Env.of(kr) && sm), g)
      +g2 = K.and.r(Is.var(x, G.Rel()), Env.of(kr) && sm, g1)
      spot.val(w, o, x, y, n, vs, bs, kr, two, sd, is.add(o, K.and.l(Is.add(o), Is.var(x, G.Rel()) && (Env.of(kr) && sm), g)), is.var(x, G.Rel(), K.and.l(Is.var(x, G.Rel()), Env.of(kr) && sm, g1)), rel.yes(Env.of(kr), two, vs, hr, K.and.l(Env.of(kr), sm, g2)), Val(y, Env.xs(kr)), {==}, val(y, Env.xs(kr), n, vs, bs, hx), K.and.r(Env.of(kr), sm, g2), hm)
    case Sh.Exp.var{+p0}:
      K.ff(Spot.of(w, Sh.Exp.var{p0}, n, vs, bs, two), h)
    case Sh.Exp.at{+p0, +p1}:
      K.ff(Spot.of(w, Sh.Exp.at{p0, p1}, n, vs, bs, two), h)
    case Sh.Exp.ones{+p0}:
      K.ff(Spot.of(w, Sh.Exp.ones{p0}, n, vs, bs, two), h)
    case Sh.Exp.pick{+p0, +p1, +p2}:
      K.ff(Spot.of(w, Sh.Exp.pick{p0, p1, p2}, n, vs, bs, two), h)
    case Sh.Exp.lane{}:
      K.ff(Spot.of(w, Sh.Exp.lane{}, n, vs, bs, two), h)

def cmp.ne(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Cmp.is_eq(Nat.cmp(a, b)) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cmp.ne(p, q, h)

def other.word(+p: Nat, +y: Nat, +fp: Pc.Fits(p), +fy: Pc.Fits(y), ne: {Nat.is_eq(p, y) == False{} : Bool}) -> {U32.is_eq(Gr.U(p), Gr.U(y)) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(p), Gr.U(y)), Nat.cmp(p, y), Q.cmp(Nu.n32(), p, y, fp, fy)) : {Cmp.is_eq(_) == False{} : Bool}
  cmp.ne(p, y, ne)

def stays(+bs: Mm.Buffers, +p: Nat, +x: U32, +y: Nat, +hi: W.In(bs, 0, Gr.U(p)), ne: {U32.is_eq(Gr.U(p), Gr.U(y)) == False{} : Bool}) -> {Me.Read(St.Do(bs, 0, Gr.U(p), x), 0, Gr.U(y)) == Me.Read(bs, 0, Gr.U(y)) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(St.Do(bs, 0, Gr.U(p), x), 0, Gr.U(y)), Bool.pick(Maybe<&2, U32>, St.Same(0, Gr.U(p), 0, Gr.U(y)), Some{x}, Me.Read(bs, 0, Gr.U(y))), St.get.do(bs, 0, Gr.U(p), x, 0, Gr.U(y), hi)) : {_ == Me.Read(bs, 0, Gr.U(y)) : Maybe<&2, U32>}
  %Equal.sym(Bool, St.Same(0, Gr.U(p), 0, Gr.U(y)), False{}, ne) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.Read(bs, 0, Gr.U(y))) == Me.Read(bs, 0, Gr.U(y)) : Maybe<&2, U32>}
  {==}

def size.fits(+two: Nat, +bs: Mm.Buffers, r: Pw.Room(bs, 0, Sl.Slice.size(two))) -> Pc.Fits(Sl.Slice.size(two)):
  (_, (_, (_, (_, f)))) = r
  f

def fits.lt(+two: Nat, +p: Nat, +f: Pc.Fits(Sl.Slice.size(two)), +lt: Li.Le(1n+p, Sl.Slice.size(two))) -> Pc.Fits(p):
  N.fits.le(Nu.n32(), p, Sl.Slice.size(two), K.lt.weak(p, Sl.Slice.size(two), K.le.lt(p, Sl.Slice.size(two), lt)), f)

def wrote.word(w: Mode, +two: Nat, +bs: Mm.Buffers, +p: Nat, +x: U32, +hi: W.In(bs, 0, Gr.U(p)), +f: Pc.Fits(Sl.Slice.size(two)), +lt: Li.Le(1n+p, Sl.Slice.size(two)), sd: Side(w, two), ne: Misses(w, two, p), nn: Yes(Writes(w))) -> Wrote(w, two, bs, St.Do(bs, 0, Gr.U(p), x)):
  match w sd ne:
    case Same{} _ _:
      K.ff({St.Do(bs, 0, Gr.U(p), x) == bs : Mm.Buffers}, nn)
    case Free{} _ _:
      Unit{}
    case Sized{+b} _ _:
      St.do.size(bs, 0, Gr.U(p), x, b, hi)
    case Mem{+i} _ _:
      St.get.do(bs, 0, Gr.U(p), x, 1, i, hi)
    case Low{+y} +b e:
      stays(bs, p, x, y, hi, other.word(p, y, fits.lt(two, p, f, lt), fits.lt(two, y, f, rest.k(two, y, b)), e))
    case Frame{+y} Tuple{_, +b} e:
      stays(bs, p, x, y, hi, other.word(p, y, fits.lt(two, p, f, lt), fits.lt(two, y, f, links.size(two, y, b)), e))
    case Link{+j} +b e:
      stays(bs, p, x, Nat.add(Sl.Slice.links(two), j), hi, other.word(p, Nat.add(Sl.Slice.links(two), j), fits.lt(two, p, f, lt), fits.lt(two, Nat.add(Sl.Slice.links(two), j), f, Sl.link.word(two, j, b)), e))

def wrote.at(+w: Mode, +two: Nat, +bs: Mm.Buffers, +e: Sh.Exp, +n: U32, +vs: Vals(), +j: U32, +x: U32, +ej: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Maybe<&2, U32>}, +hi: W.In(bs, 0, j), +f: Pc.Fits(Sl.Slice.size(two)), +sd: Side(w, two), nn: Yes(Writes(w)), s: Spot.of(w, e, n, vs, bs, two)) -> Wrote(w, two, bs, St.Do(bs, 0, j, x)):
  (+p, (+ep, (+lt, ne))) = s
  +q = {K.some.inj(U32, Gr.U(p), j, Equal.trans(Maybe<&2, U32>, Some{Gr.U(p)}, Me.Exp.eval(e, n, vs, bs), Some{j}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{Gr.U(p)}, ep), ej)) : {Gr.U(p) == j : U32}}
  %q : Wrote(w, two, bs, St.Do(bs, 0, _, x))
  wrote.word(w, two, bs, p, x, (%Equal.sym(U32, Gr.U(p), j, q) : W.In(bs, 0, _); hi), f, lt, sd, ne, nn)

# the easy ones, of each code
def wrote.easy(w: Mode, +two: Nat, +bs: Mm.Buffers, +j: U32, +x: U32, +hi: W.In(bs, 0, j), nn: Yes(Easy(w))) -> Wrote(w, two, bs, St.Do(bs, 0, j, x)):
  match w:
    case Same{}:
      K.ff({St.Do(bs, 0, j, x) == bs : Mm.Buffers}, nn)
    case Free{}:
      Unit{}
    case Sized{+b}:
      St.do.size(bs, 0, j, x, b, hi)
    case Mem{+i}:
      St.get.do(bs, 0, j, x, 1, i, hi)
    case Low{+y}:
      K.ff({Me.Read(St.Do(bs, 0, j, x), 0, Gr.U(y)) == Me.Read(bs, 0, Gr.U(y)) : Maybe<&2, U32>}, nn)
    case Frame{+y}:
      K.ff({Me.Read(St.Do(bs, 0, j, x), 0, Gr.U(y)) == Me.Read(bs, 0, Gr.U(y)) : Maybe<&2, U32>}, nn)
    case Link{+i}:
      K.ff({Me.Read(St.Do(bs, 0, j, x), 0, Gr.U(Nat.add(Sl.Slice.links(two), i))) == Me.Read(bs, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))) : Maybe<&2, U32>}, nn)

def may.writes(w: Mode, +a: Sh.Exp, +kr: Env, h: Yes(May(w, a, kr))) -> Yes(Writes(w)):
  match w:
    case Same{}:
      h
    case Free{}:
      {==}
    case Mem{_}:
      {==}
    case Sized{_}:
      {==}
    case Frame{_}:
      {==}
    case Low{_}:
      {==}
    case Link{_}:
      {==}

def may.easy(w: Mode, +a: Sh.Exp, +kr: Env, h: Yes(May(w, a, kr)), +e: {Env.raw(kr) == False{} : Bool}) -> Yes(Easy(w)):
  match w:
    case Same{}:
      h
    case Free{}:
      {==}
    case Mem{_}:
      {==}
    case Sized{_}:
      {==}
    case Low{+y}:
      %e : Yes(_)
      K.and.l(Env.raw(kr), Miss.low(a, y), h)
    case Frame{_}:
      %e : Yes(_)
      h
    case Link{+j}:
      %e : Yes(_)
      K.and.l(Env.raw(kr), Miss(a, Env.xs(kr), j), h)

def wrote.by(raw: Bool, +w: Mode, +e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +two: Nat, +j: U32, +x: U32, +ej: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Maybe<&2, U32>}, +hi: W.In(bs, 0, j), +sd: Side(w, two), +er: {Env.raw(kr) == raw : Bool}, +hr: Rel.held(Env.of(kr), two, vs), +hx: Nums.held(Env.xs(kr), vs), r: Pw.Room(bs, 0, Top(raw, two)), h: Yes(Own.by(raw, e, kr)), +hm: Yes(May(w, e, kr))) -> Wrote(w, two, bs, St.Do(bs, 0, j, x)):
  match raw r:
    case True{} +r1:
      wrote.at(w, two, bs, e, n, vs, j, x, ej, hi, size.fits(two, bs, r1), sd, may.writes(w, e, kr, hm), spot(e, w, n, vs, bs, kr, two, sd, hr, hx, h, hm))
    case False{} _:
      wrote.easy(w, two, bs, j, x, hi, may.easy(w, e, kr, hm, er))

# LEMMA: a write leaves the word that must stay
def wrote.put(+w: Mode, +e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +kr: Env, +l: Nat, +two: Nat, +j: U32, +x: U32, +ej: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Maybe<&2, U32>}, +hi: W.In(bs, 0, j), +sd: Side(w, two), s: Here(kr, l, two, vs, bs), h: Yes(Is.own(e, kr)), +hm: Yes(May(w, e, kr))) -> Wrote(w, two, bs, St.Do(bs, 0, j, x)):
  (_, ((_, (+hr, +hx)), (r, _))) = s
  wrote.by(Env.raw(kr), w, e, n, vs, bs, kr, two, j, x, ej, hi, sd, {==}, hr, hx, r, h, hm)

def runs.put(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, eb: {b == 0 : U32}, o: Own.of(a, n, vs, bs), s: Some.of(Me.Exp.eval(e, n, vs, bs)), +h: Here(kr, l, two, vs, bs), +sd: Side(w, two), oa: Yes(Is.own(a, kr)), +yw: Yes(May(w, a, kr)), next: @+ds: Mm.Buffers -> Here(kr, l, two, vs, ds) -> Runs(d, n, kr, l, two, w, ks, vs, ds)) -> Runs(Sh.Code.put{b, a, e, d}, n, kr, l, two, w, ks, vs, bs):
  (+j, (+ea, +hi)) = o
  (+x, +ex) = s
  +ds = St.Do(bs, 0, j, x)
  %Equal.sym(U32, b, 0, eb) : Runs(Sh.Code.put{_, a, e, d}, n, kr, l, two, w, ks, vs, bs)
  runs.then(Sh.Code.put{0, a, e, d}, d, n, kr, l, two, w, ks, vs, bs, vs, ds, put.of(a, e, d, n, vs, bs, j, x, ea, ex, hi), same.refl(ks, vs), wrote.put(w, a, n, vs, bs, kr, l, two, j, x, ea, hi, sd, h, oa, yw), next(ds)(here.do(kr, l, two, vs, bs, j, x, h, hi)))

# the arm c, and then d
def arm.end(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +c: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, +x: U32, ex: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, ec: {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)) == Me.Code.run(c, n, 0, 0, vs, bs) : Maybe<&2, Me.St>},
  r: Runs(c, n, kr, l, two, w, ks, vs, bs), next: @+ws: Vals() -> @+ds: Mm.Buffers -> Here(kr, l, two, ws, ds) -> Runs(d, n, kr, l, two, w, ks, ws, ds)) -> Runs(Sh.Code.if{t, a, b, d}, n, kr, l, two, w, ks, vs, bs):
  (+ws, (+ds, (+e, (h, (sm, wr))))) = r
  runs.then(Sh.Code.if{t, a, b, d}, d, n, kr, l, two, w, ks, vs, bs, ws, ds,
    (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{x}, ex) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)), us => es => Me.Code.run(d, n, 0, 0, us, es))) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>};
      %Equal.sym(Maybe<&2, Me.St>, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)), Me.Code.run(c, n, 0, 0, vs, bs), ec) : {Me.St.then(_, us => es => Me.Code.run(d, n, 0, 0, us, es)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>};
      %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(c, n, 0, 0, vs, bs), Some{Me.St{ws, ds}}, e) : {Me.St.then(_, us => es => Me.Code.run(d, n, 0, 0, us, es)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>};
      {==}), sm, wr, next(ws)(ds)(h))

# one of the two arms, and then d
def runs.arm(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, +x: U32, q: Bool, +ex: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, eq: {U32.is_ne(x, 0) == q : Bool}, r: Runs(Ps.Arm(q, a, b), n, kr, l, two, w, ks, vs, bs), next: @+ws: Vals() -> @+ds: Mm.Buffers -> Here(kr, l, two, ws, ds) -> Runs(d, n, kr, l, two, w, ks, ws, ds)) -> Runs(Sh.Code.if{t, a, b, d}, n, kr, l, two, w, ks, vs, bs):
  match q:
    case True{}:
      arm.end(t, a, b, d, a, n, kr, l, two, w, ks, vs, bs, x, ex, (%Equal.sym(Bool, U32.is_ne(x, 0), True{}, eq) : {Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)) == Me.Code.run(a, n, 0, 0, vs, bs) : Maybe<&2, Me.St>}; {==}), r, next)
    case False{}:
      arm.end(t, a, b, d, b, n, kr, l, two, w, ks, vs, bs, x, ex, (%Equal.sym(Bool, U32.is_ne(x, 0), False{}, eq) : {Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)) == Me.Code.run(b, n, 0, 0, vs, bs) : Maybe<&2, Me.St>}; {==}), r, next)

def arm.pick(q: Bool, +a: Sh.Code, +b: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, ra: Runs(a, n, kr, l, two, w, ks, vs, bs), rb: Runs(b, n, kr, l, two, w, ks, vs, bs)) -> Runs(Ps.Arm(q, a, b), n, kr, l, two, w, ks, vs, bs):
  match q:
    case True{}:
      ra
    case False{}:
      rb

def runs.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, s: Some.of(Me.Exp.eval(t, n, vs, bs)), ra: Runs(a, n, kr, l, two, w, ks, vs, bs), rb: Runs(b, n, kr, l, two, w, ks, vs, bs), next: @+ws: Vals() -> @+ds: Mm.Buffers -> Here(kr, l, two, ws, ds) -> Runs(d, n, kr, l, two, w, ks, ws, ds)) -> Runs(Sh.Code.if{t, a, b, d}, n, kr, l, two, w, ks, vs, bs):
  (+x, +ex) = s
  runs.arm(t, a, b, d, n, kr, l, two, w, ks, vs, bs, x, U32.is_ne(x, 0), ex, {==}, arm.pick(U32.is_ne(x, 0), a, b, n, kr, l, two, w, ks, vs, bs, ra, rb), next)

# LEMMA: a calm code runs, and w stays
def calm(c: Sh.Code, +n: U32, +kr: Env, +l: Nat, +two: Nat, +w: Mode, +ks: Vals(), +vs: Vals(), +bs: Mm.Buffers, +h: Here(kr, l, two, vs, bs), +sd: Side(w, two), o: Yes(Calm(c, kr, w, ks))) -> Runs(c, n, kr, l, two, w, ks, vs, bs):
  match c:
    case Sh.Code.end{}:
      (vs, (bs, ({==}, (h, (same.refl(ks, vs), wrote.refl(w, two, bs))))))
    case Sh.Code.set{+i, +e, +d}:
      +g = o
      +m = (Nin(Con{G.Base(), Con{G.Rel(), ks}}, i) && Nin(Names(Env.xs(kr)), i))
      +g1 = K.and.r(Sure(e, kr), m && Calm(d, kr, w, ks), g)
      +g2 = K.and.r(m, Calm(d, kr, w, ks), g1)
      runs.set(i, e, d, n, kr, l, two, w, ks, vs, bs, sure(e, n, vs, bs, kr, l, two, h, K.and.l(Sure(e, kr), m && Calm(d, kr, w, ks), g)), h, nin.two(kr, ks, i, K.and.l(m, Calm(d, kr, w, ks), g1)), +ws => hw => calm(d, n, kr, l, two, w, ks, ws, bs, hw, sd, g2))
    case Sh.Code.put{+b, +a, +e, +d}:
      +g = o
      +m = U32.is_eq(b, 0) && Is.own(a, kr)
      +g1 = K.and.r(May(w, a, kr), m && (Sure(e, kr) && Calm(d, kr, w, ks)), g)
      +gm = K.and.l(m, Sure(e, kr) && Calm(d, kr, w, ks), g1)
      +g2 = K.and.r(m, Sure(e, kr) && Calm(d, kr, w, ks), g1)
      +g3 = K.and.r(Sure(e, kr), Calm(d, kr, w, ks), g2)
      runs.put(b, a, e, d, n, kr, l, two, w, ks, vs, bs, Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), Is.own(a, kr), gm)), is.own(a, n, vs, bs, kr, l, two, h, K.and.r(U32.is_eq(b, 0), Is.own(a, kr), gm)), sure(e, n, vs, bs, kr, l, two, h, K.and.l(Sure(e, kr), Calm(d, kr, w, ks), g2)), h, sd, K.and.r(U32.is_eq(b, 0), Is.own(a, kr), gm), K.and.l(May(w, a, kr), m && (Sure(e, kr) && Calm(d, kr, w, ks)), g), +ds => hw => calm(d, n, kr, l, two, w, ks, vs, ds, hw, sd, g3))
    case Sh.Code.if{+t, +a, +b, +d}:
      +g = o
      +g1 = K.and.r(Sure(t, kr), Calm(a, kr, w, ks) && (Calm(b, kr, w, ks) && Calm(d, kr, w, ks)), g)
      +g2 = K.and.r(Calm(a, kr, w, ks), Calm(b, kr, w, ks) && Calm(d, kr, w, ks), g1)
      +g3 = K.and.r(Calm(b, kr, w, ks), Calm(d, kr, w, ks), g2)
      runs.if(t, a, b, d, n, kr, l, two, w, ks, vs, bs, sure(t, n, vs, bs, kr, l, two, h, K.and.l(Sure(t, kr), Calm(a, kr, w, ks) && (Calm(b, kr, w, ks) && Calm(d, kr, w, ks)), g)), calm(a, n, kr, l, two, w, ks, vs, bs, h, sd, K.and.l(Calm(a, kr, w, ks), Calm(b, kr, w, ks) && Calm(d, kr, w, ks), g1)), calm(b, n, kr, l, two, w, ks, vs, bs, h, sd, K.and.l(Calm(b, kr, w, ks), Calm(d, kr, w, ks), g2)), +ws => +ds => hw => calm(d, n, kr, l, two, w, ks, ws, ds, hw, sd, g3))
    case Sh.Code.switch{+t, +a, +d}:
      K.ff(Runs(Sh.Code.switch{t, a, d}, n, kr, l, two, w, ks, vs, bs), o)
    case Sh.Code.case{+a, +d}:
      K.ff(Runs(Sh.Code.case{a, d}, n, kr, l, two, w, ks, vs, bs), o)

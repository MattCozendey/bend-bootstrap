# What a turn does to the stage of a lane
# =======================================
#
# The first lane walks down its stack (Learn of ../group.bend: stage 12) only when Late.var is 2, and that is so at most once in a dispatch. modes: when the text of a code is Kept, the stage at its end is 0 or 10, or it is
# 12 and Late.var is 0 or 1 (Fresh); and a code that begins with Late.var 0 or 1 never comes to the stage 12 (Low).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Us
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./touched.bend as To
import ./lets.bend as L
import ../group.bend as G
import ../impl.bend as Ma
import ./passes_code.bend as P
import ../../../../Shared/proofs/nums.bend as Nu

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# what is known of Late.var: nothing; it is 0 or 1; and it was before the code began
type Mode is Data:
  Fresh{}
  Walked{}
  Low{}

def Set.low(m: Mode) -> Mode:
  match m:
    case Fresh{}:
      Walked{}
    case Walked{}:
      Walked{}
    case Low{}:
      Low{}

# the stages that the code may set
def Stages(m: Mode) -> Vals():
  match m:
    case Fresh{}:
      [0, 10]
    case Walked{}:
      [0, 10, 12]
    case Low{}:
      [0, 10]

# st: the stage; lt: Late.var
def Good(m: Mode, +st: MU(), +lt: MU()) -> Bool:
  match m:
    case Fresh{}:
      P.Among([0, 1, 2], lt) && (P.Among([0, 10], st) || (P.Among([0, 1], lt) && P.Among([0, 10, 12], st)))
    case Walked{}:
      P.Among([0, 1], lt) && P.Among([0, 10, 12], st)
    case Low{}:
      P.Among([0, 1], lt) && P.Among([0, 10], st)

def Inv(+m: Mode, +vs: Vals()) -> Data:
  P.Yes(Good(m, Me.At(U32, vs, G.Stage(), 0), Me.At(U32, vs, G.Late.var(), 0)))

# the question of Before of ../group.bend whether to walk
def Is.shift(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.op{Sh.Bin.shr{}, Sh.Exp.var{v}, Sh.Exp.k{x}}:
      U32.is_eq(v, G.Late.var()) && U32.is_eq(x, 1)
    case _:
      False{}

def Is.walk(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.op{Sh.Bin.and{}, a, _}:
      Is.shift(a)
    case _:
      False{}

def Never(m: Mode, +e: Sh.Exp) -> Bool:
  match m:
    case Fresh{}:
      False{}
    case Walked{}:
      False{}
    case Low{}:
      Is.walk(e)

def Kept(c: Sh.Code, +m: Mode) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+u, +e, d}:
      +a = U32.is_eq(u, G.Late.var())
      (Bool.not(a) || P.Lit([0, 1], e)) && ((Bool.not(U32.is_eq(u, G.Stage())) || P.Lit(Stages(m), e)) && Kept(d, Bool.pick(Mode, a, Set.low(m), m)))
    case Sh.Code.put{_, _, _, d}:
      Kept(d, m)
    case Sh.Code.if{e, a, b, d}:
      (Never(m, e) || Kept(a, m)) && (Kept(b, m) && Kept(d, m))
    case Sh.Code.switch{_, cs, d}:
      Kept(cs, m) && Kept(d, m)
    case Sh.Code.case{a, cs}:
      Kept(a, m) && Kept(cs, m)

def turn() -> P.Yes(Kept(G.Group.slice(G.Group.turn()), Fresh{}) && Kept(G.Group.slice(G.Group.turn()), Low{})):
  {==}

# When Late.var is 0 or 1, the lane does not walk
# -----------------------------------------------

def and.zero.l(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, Word.zero(p), t), Word.zero(p), and.zero.l(p, t))

def zero.and(x: U32) -> {U32.and(0, x) == 0 : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.and(Nu.n32(), Word.zero(Nu.n32()), w), Word.zero(Nu.n32()), and.zero.l(Nu.n32(), w))

def shift.mem(+y: U32, +x: U32, c: Bool, d: Bool, +ec: {U32.is_eq(y, 0) == c : Bool}, +ed: {U32.is_eq(y, 1) == d : Bool}, h: P.Yes(c || (d || False{})), p: {Me.Bin.eval(Sh.Bin.shr{}, y, 1) == Some{x} : MU()}) -> {x == 0 : U32}:
  match c d:
    case True{} _:
      +e = {Us.u32.eq(y, 0, ec) : {y == 0 : U32}}
      Equal.sym(U32, 0, x, Tp.some.inj(U32, 0, x, (%e : {Me.Bin.eval(Sh.Bin.shr{}, _, 1) == Some{x} : MU()}; p)))
    case False{} True{}:
      +e = {Us.u32.eq(y, 1, ed) : {y == 1 : U32}}
      Equal.sym(U32, 0, x, Tp.some.inj(U32, 0, x, (%e : {Me.Bin.eval(Sh.Bin.shr{}, _, 1) == Some{x} : MU()}; p)))
    case False{} False{}:
      K.ff({x == 0 : U32}, h)

def shift.some(m: MU(), +x: U32, h: P.Yes(P.Among([0, 1], m)), p: {Maybe.bind(&2, U32, U32, m, y => Me.Bin.eval(Sh.Bin.shr{}, y, 1)) == Some{x} : MU()}) -> {x == 0 : U32}:
  match m:
    case None{}:
      K.ff({x == 0 : U32}, h)
    case Some{+y}:
      shift.mem(y, x, U32.is_eq(y, 0), U32.is_eq(y, 1), {==}, {==}, h, p)

def shift.at(+v: U32, +w: U32, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, +h: P.Yes(U32.is_eq(v, G.Late.var()) && U32.is_eq(w, 1)), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(Sh.Exp.op{Sh.Bin.shr{}, Sh.Exp.var{v}, Sh.Exp.k{w}}, n, vs, bs) == Some{x} : MU()}) -> {x == 0 : U32}:
  +ev = {Us.u32.eq(v, G.Late.var(), K.and.l(U32.is_eq(v, G.Late.var()), U32.is_eq(w, 1), h)) : {v == G.Late.var() : U32}}
  +ew = {Us.u32.eq(w, 1, K.and.r(U32.is_eq(v, G.Late.var()), U32.is_eq(w, 1), h)) : {w == 1 : U32}}
  +p1 = {(%ew : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.shr{}, Sh.Exp.var{v}, Sh.Exp.k{_}}, n, vs, bs) == Some{x} : MU()}; p) : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.shr{}, Sh.Exp.var{v}, Sh.Exp.k{1}}, n, vs, bs) == Some{x} : MU()}}
  shift.some(Me.At(U32, vs, G.Late.var(), 0), x, g, (%ev : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.shr{}, Sh.Exp.var{_}, Sh.Exp.k{1}}, n, vs, bs) == Some{x} : MU()}; p1))

def shift.right(+v: U32, b: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, h: P.Yes(Is.shift(Sh.Exp.op{Sh.Bin.shr{}, Sh.Exp.var{v}, b})), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(Sh.Exp.op{Sh.Bin.shr{}, Sh.Exp.var{v}, b}, n, vs, bs) == Some{x} : MU()}) -> {x == 0 : U32}:
  match b:
    case Sh.Exp.k{+w}:
      shift.at(v, w, n, vs, bs, x, h, g, p)
    case Sh.Exp.var{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.at{_, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.op{_, _, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.ones{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.lane{}:
      K.ff({x == 0 : U32}, h)

def shift.left(a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, h: P.Yes(Is.shift(Sh.Exp.op{Sh.Bin.shr{}, a, b})), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(Sh.Exp.op{Sh.Bin.shr{}, a, b}, n, vs, bs) == Some{x} : MU()}) -> {x == 0 : U32}:
  match a:
    case Sh.Exp.var{+v}:
      shift.right(v, b, n, vs, bs, x, h, g, p)
    case Sh.Exp.k{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.at{_, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.op{_, _, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.ones{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.lane{}:
      K.ff({x == 0 : U32}, h)

def shift.op(o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, h: P.Yes(Is.shift(Sh.Exp.op{o, a, b})), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) == Some{x} : MU()}) -> {x == 0 : U32}:
  match o:
    case Sh.Bin.shr{}:
      shift.left(a, b, n, vs, bs, x, h, g, p)
    case Sh.Bin.add{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.sub{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.mul{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.div{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.mod{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.and{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.or{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.xor{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.shl{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.eq{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.ne{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.lt{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Bin.ge{}:
      K.ff({x == 0 : U32}, h)

def shift.zero(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, h: P.Yes(Is.shift(e)), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(e, n, vs, bs) == Some{x} : MU()}) -> {x == 0 : U32}:
  match e:
    case Sh.Exp.op{+o, +a, +b}:
      shift.op(o, a, b, n, vs, bs, x, h, g, p)
    case Sh.Exp.k{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.var{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.at{_, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.ones{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.lane{}:
      K.ff({x == 0 : U32}, h)

def and.zero(+a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, +h: P.Yes(Is.shift(a)), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(Sh.Exp.op{Sh.Bin.and{}, a, b}, n, vs, bs) == Some{x} : MU()}) -> {U32.is_ne(x, 0) == False{} : Bool}:
  X.given(U32, U32, {U32.is_ne(x, 0) == False{} : Bool}, Me.Exp.eval(a, n, vs, bs), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, bs), z => Me.Bin.eval(Sh.Bin.and{}, y, z)), x, p,
    +y => py => q => X.given(U32, U32, {U32.is_ne(x, 0) == False{} : Bool}, Me.Exp.eval(b, n, vs, bs), z => Me.Bin.eval(Sh.Bin.and{}, y, z), x, q,
      +z => _ => q2 => (%(Equal.trans(U32, 0, U32.and(0, z), x, Equal.sym(U32, U32.and(0, z), 0, zero.and(z)), Tp.some.inj(U32, U32.and(0, z), x, (%shift.zero(a, n, vs, bs, y, h, g, py) : {Me.Bin.eval(Sh.Bin.and{}, _, z) == Some{x} : MU()}; q2)))) : {U32.is_ne(_, 0) == False{} : Bool}; {==})))

def walk.op(o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, h: P.Yes(Is.walk(Sh.Exp.op{o, a, b})), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) == Some{x} : MU()}) -> {U32.is_ne(x, 0) == False{} : Bool}:
  match o:
    case Sh.Bin.and{}:
      and.zero(a, b, n, vs, bs, x, h, g, p)
    case Sh.Bin.add{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.sub{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.mul{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.div{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.mod{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.or{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.xor{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.shl{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.shr{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.eq{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.ne{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.lt{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Bin.ge{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)

def walk.no(e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, h: P.Yes(Is.walk(e)), +g: P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), p: {Me.Exp.eval(e, n, vs, bs) == Some{x} : MU()}) -> {U32.is_ne(x, 0) == False{} : Bool}:
  match e:
    case Sh.Exp.op{+o, +a, +b}:
      walk.op(o, a, b, n, vs, bs, x, h, g, p)
    case Sh.Exp.k{_}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Exp.var{_}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Exp.at{_, _}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Exp.ones{_}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)
    case Sh.Exp.lane{}:
      K.ff({U32.is_ne(x, 0) == False{} : Bool}, h)


# What a set keeps
# ----------------

def wide(a: Bool, b: Bool, c: Bool, h: P.Yes(a || (b || False{}))) -> P.Yes(a || (b || (c || False{}))):
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} _:
      K.ff(P.Yes(c || False{}), h)

# a list of two numbers is a part of one of three
def among.wide(m: MU(), +a: U32, +b: U32, +c: U32, h: P.Yes(P.Among([a, b], m))) -> P.Yes(P.Among([a, b, c], m)):
  match m:
    case None{}:
      K.ff(P.Yes(False{}), h)
    case Some{+x}:
      wide(U32.is_eq(x, a), U32.is_eq(x, b), U32.is_eq(x, c), h)

def or.l(a: Bool, +b: Bool, h: P.Yes(a)) -> P.Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(P.Yes(b), h)

def or.r(a: Bool, +b: Bool, h: P.Yes(b)) -> P.Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# the stage is 0, 10 or 12 with a low Late.var
def or.case(a: Bool, +b: Bool, +c: Bool, i: P.Yes(a) -> P.Yes(c), h: P.Yes(a || (b && c))) -> P.Yes(c):
  match a:
    case True{}:
      i({==})
    case False{}:
      K.and.r(b, c, h)

# a mode knows the more, the more is known of Late.var
def good.low(m: Mode, +st: MU(), +lt: MU(), +x: U32, +hx: P.Yes(P.Mem(x, [0, 1])), +h: P.Yes(Good(m, st, lt))) -> P.Yes(Good(Set.low(m), st, Some{x})):
  match m:
    case Fresh{}:
      +u = P.Among([0, 1], lt)
      +w = P.Among([0, 10, 12], st)
      K.and.i(P.Mem(x, [0, 1]), w, hx, or.case(P.Among([0, 10], st), u, w, g => among.wide(st, 0, 10, 12, g), K.and.r(P.Among([0, 1, 2], lt), P.Among([0, 10], st) || (u && w), h)))
    case Walked{}:
      K.and.i(P.Mem(x, [0, 1]), P.Among([0, 10, 12], st), hx, K.and.r(P.Among([0, 1], lt), P.Among([0, 10, 12], st), h))
    case Low{}:
      K.and.i(P.Mem(x, [0, 1]), P.Among([0, 10], st), hx, K.and.r(P.Among([0, 1], lt), P.Among([0, 10], st), h))

def good.stage(m: Mode, +st: MU(), +lt: MU(), +x: U32, +hx: P.Yes(P.Mem(x, Stages(m))), +h: P.Yes(Good(m, st, lt))) -> P.Yes(Good(m, Some{x}, lt)):
  match m:
    case Fresh{}:
      +r = {P.Among([0, 1], lt) && P.Mem(x, [0, 10, 12]) : Bool}
      K.and.i(P.Among([0, 1, 2], lt), P.Mem(x, [0, 10]) || r, K.and.l(P.Among([0, 1, 2], lt), P.Among([0, 10], st) || (P.Among([0, 1], lt) && P.Among([0, 10, 12], st)), h), or.l(P.Mem(x, [0, 10]), r, hx))
    case Walked{}:
      K.and.i(P.Among([0, 1], lt), P.Mem(x, [0, 10, 12]), K.and.l(P.Among([0, 1], lt), P.Among([0, 10, 12], st), h), hx)
    case Low{}:
      K.and.i(P.Among([0, 1], lt), P.Mem(x, [0, 10]), K.and.l(P.Among([0, 1], lt), P.Among([0, 10], st), h), hx)

# after a set of Late.var, back to the mode before it
def good.back(m: Mode, +st: MU(), +lt: MU(), +h: P.Yes(Good(Set.low(m), st, lt))) -> P.Yes(Good(m, st, lt)):
  match m:
    case Fresh{}:
      +r = {P.Among([0, 1], lt) && P.Among([0, 10, 12], st) : Bool}
      K.and.i(P.Among([0, 1, 2], lt), P.Among([0, 10], st) || r, among.wide(lt, 0, 1, 2, K.and.l(P.Among([0, 1], lt), P.Among([0, 10, 12], st), h)), or.r(P.Among([0, 10], st), r, h))
    case Walked{}:
      h
    case Low{}:
      h

def two.some(m: MU(), +ys: Vals(), h: P.Yes(P.Among(ys, m))) -> P.Yes(Maybe.is_some(&2, U32, m)):
  P.among.some(ys, m, h)

def or.some(+a: MU(), +b: Bool, +q: Bool, i: P.Yes(P.Among([0, 10], a) || (q && P.Among([0, 10, 12], a)))) -> P.Yes(Maybe.is_some(&2, U32, a)):
  two.some(a, [0, 10, 12], or.case(P.Among([0, 10], a), q, P.Among([0, 10, 12], a), g => among.wide(a, 0, 10, 12, g), i))

def good.some(m: Mode, +st: MU(), +lt: MU(), +h: P.Yes(Good(m, st, lt))) -> K.P2(P.Yes(Maybe.is_some(&2, U32, st)), P.Yes(Maybe.is_some(&2, U32, lt))):
  match m:
    case Fresh{}:
      (or.some(st, True{}, P.Among([0, 1], lt), K.and.r(P.Among([0, 1, 2], lt), P.Among([0, 10], st) || (P.Among([0, 1], lt) && P.Among([0, 10, 12], st)), h)), two.some(lt, [0, 1, 2], K.and.l(P.Among([0, 1, 2], lt), P.Among([0, 10], st) || (P.Among([0, 1], lt) && P.Among([0, 10, 12], st)), h)))
    case Walked{}:
      (two.some(st, [0, 10, 12], K.and.r(P.Among([0, 1], lt), P.Among([0, 10, 12], st), h)), two.some(lt, [0, 1], K.and.l(P.Among([0, 1], lt), P.Among([0, 10, 12], st), h)))
    case Low{}:
      (two.some(st, [0, 10], K.and.r(P.Among([0, 1], lt), P.Among([0, 10], st), h)), two.some(lt, [0, 1], K.and.l(P.Among([0, 1], lt), P.Among([0, 10], st), h)))

# the variable u gets the value x of e
def inv.stage(b: Bool, +u: U32, +e: Sh.Exp, +m: Mode, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, +na: {U32.is_eq(u, G.Late.var()) == False{} : Bool}, +eb: {U32.is_eq(u, G.Stage()) == b : Bool}, o: P.Yes(Bool.not(b) || P.Lit(Stages(m), e)), p: {Me.Exp.eval(e, n, vs, bs) == Some{x} : MU()}, +g: Inv(m, vs)) ->
  Inv(m, Me.With(U32, vs, u, 0, x)):
  match b:
    case True{}:
      +st = Me.At(U32, vs, G.Stage(), 0)
      +lt = Me.At(U32, vs, G.Late.var(), 0)
      +ws = Me.With(U32, vs, u, 0, x)
      %Equal.sym(MU(), Me.At(U32, ws, G.Late.var(), 0), lt, L.with.other(vs, u, G.Late.var(), 0, x, na)) : P.Yes(Good(m, Me.At(U32, ws, G.Stage(), 0), _))
      %Equal.sym(U32, u, G.Stage(), Us.u32.eq(u, G.Stage(), eb)) : P.Yes(Good(m, Me.At(U32, Me.With(U32, vs, _, 0, x), G.Stage(), 0), lt))
      %Equal.sym(MU(), Me.At(U32, Me.With(U32, vs, G.Stage(), 0, x), G.Stage(), 0), Some{x}, L.with.same(vs, G.Stage(), 0, x, K.p2.fst(P.Yes(Maybe.is_some(&2, U32, st)), P.Yes(Maybe.is_some(&2, U32, lt)), good.some(m, st, lt, g)))) : P.Yes(Good(m, _, lt))
      good.stage(m, st, lt, x, P.lit(Stages(m), e, n, vs, bs, x, o, p), g)
    case False{}:
      +st = Me.At(U32, vs, G.Stage(), 0)
      +lt = Me.At(U32, vs, G.Late.var(), 0)
      +ws = Me.With(U32, vs, u, 0, x)
      %Equal.sym(MU(), Me.At(U32, ws, G.Late.var(), 0), lt, L.with.other(vs, u, G.Late.var(), 0, x, na)) : P.Yes(Good(m, Me.At(U32, ws, G.Stage(), 0), _))
      %Equal.sym(MU(), Me.At(U32, ws, G.Stage(), 0), st, L.with.other(vs, u, G.Stage(), 0, x, eb)) : P.Yes(Good(m, _, lt))
      g

def inv.set(a: Bool, +u: U32, +e: Sh.Exp, +m: Mode, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, +ea: {U32.is_eq(u, G.Late.var()) == a : Bool}, o: P.Yes(Bool.not(a) || P.Lit([0, 1], e)), o2: P.Yes(Bool.not(U32.is_eq(u, G.Stage())) || P.Lit(Stages(m), e)), +p: {Me.Exp.eval(e, n, vs, bs) == Some{x} : MU()}, +g: Inv(m, vs)) ->
  Inv(Bool.pick(Mode, a, Set.low(m), m), Me.With(U32, vs, u, 0, x)):
  match a:
    case True{}:
      +st = Me.At(U32, vs, G.Stage(), 0)
      +lt = Me.At(U32, vs, G.Late.var(), 0)
      %Equal.sym(U32, u, G.Late.var(), Us.u32.eq(u, G.Late.var(), ea)) : Inv(Set.low(m), Me.With(U32, vs, _, 0, x))
      %Equal.sym(MU(), Me.At(U32, Me.With(U32, vs, G.Late.var(), 0, x), G.Stage(), 0), st, L.with.other(vs, G.Late.var(), G.Stage(), 0, x, {==})) : P.Yes(Good(Set.low(m), _, Me.At(U32, Me.With(U32, vs, G.Late.var(), 0, x), G.Late.var(), 0)))
      %Equal.sym(MU(), Me.At(U32, Me.With(U32, vs, G.Late.var(), 0, x), G.Late.var(), 0), Some{x}, L.with.same(vs, G.Late.var(), 0, x, K.p2.snd(P.Yes(Maybe.is_some(&2, U32, st)), P.Yes(Maybe.is_some(&2, U32, lt)), good.some(m, st, lt, g)))) : P.Yes(Good(Set.low(m), st, _))
      good.low(m, st, lt, x, P.lit([0, 1], e, n, vs, bs, x, o, p), g)
    case False{}:
      inv.stage(U32.is_eq(u, G.Stage()), u, e, m, n, vs, bs, x, ea, {==}, o2, p, g)

def inv.back(a: Bool, +m: Mode, +vs: Vals(), h: Inv(Bool.pick(Mode, a, Set.low(m), m), vs)) -> Inv(m, vs):
  match a:
    case True{}:
      good.back(m, Me.At(U32, vs, G.Stage(), 0), Me.At(U32, vs, G.Late.var(), 0), h)
    case False{}:
      h

# the arm of an if that never runs
def low.of(+m: Mode, +vs: Vals(), +e: Sh.Exp, h: P.Yes(Never(m, e)), g: Inv(m, vs)) -> K.P2(P.Yes(Is.walk(e)), P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0)))):
  match m:
    case Fresh{}:
      K.ff(K.P2(P.Yes(Is.walk(e)), P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0)))), h)
    case Walked{}:
      K.ff(K.P2(P.Yes(Is.walk(e)), P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0)))), h)
    case Low{}:
      (h, K.and.l(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0)), P.Among([0, 10], Me.At(U32, vs, G.Stage(), 0)), g))

def never.no(+m: Mode, +vs: Vals(), +e: Sh.Exp, +n: U32, +bs: Mm.Buffers, +x: U32, +h: P.Yes(Never(m, e)), +g: Inv(m, vs), +p: {Me.Exp.eval(e, n, vs, bs) == Some{x} : MU()}) -> {U32.is_ne(x, 0) == False{} : Bool}:
  +l = {low.of(m, vs, e, h, g) : K.P2(P.Yes(Is.walk(e)), P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))))}
  walk.no(e, n, vs, bs, x, K.p2.fst(P.Yes(Is.walk(e)), P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), l), K.p2.snd(P.Yes(Is.walk(e)), P.Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0))), l), p)

def arm.kept(q: Bool, -A: Type, -k: Bool, o: P.Yes(q || k), no: P.Yes(q) -> A, yes: P.Yes(k) -> A) -> A:
  match q:
    case True{}:
      no({==})
    case False{}:
      yes(o)

def pick.runs(b: Bool, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -T: Type, -s: Me.St, +e: Bool, eb: {e == b : Bool}, h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, x: {e == True{} : Bool} -> @p: {A == Some{s} : Maybe<&2, Me.St>} -> T, y: @p: {B == Some{s} : Maybe<&2, Me.St>} -> T) -> T:
  match b:
    case True{}:
      x(eb)(h)
    case False{}:
      y(h)

# LAW: a code whose text is Kept
def modes(c: Sh.Code, +n: U32, +k: U32, +i: U32, +m: Mode, +ws: Vals(), +bs: Mm.Buffers, +s: Me.St, h: P.Ran(c, n, k, i, ws, bs, s), +o: P.Yes(Kept(c, m)), +g: Inv(m, ws)) -> Inv(m, C.St.vs(s)):
  match c:
    case Sh.Code.end{}:
      %Tp.some.inj(Me.St, Me.St{ws, bs}, s, h) : Inv(m, C.St.vs(_))
      g
    case Sh.Code.set{+u, +e, +d}:
      +a = U32.is_eq(u, G.Late.var())
      +q1 = {Bool.not(a) || P.Lit([0, 1], e) : Bool}
      +q2 = {Bool.not(U32.is_eq(u, G.Stage())) || P.Lit(Stages(m), e) : Bool}
      +m2 = {Bool.pick(Mode, a, Set.low(m), m) : Mode}
      +o2 = {K.and.r(q1, q2 && Kept(d, m2), o) : P.Yes(q2 && Kept(d, m2))}
      X.given(U32, Me.St, Inv(m, C.St.vs(s)), Me.Exp.eval(e, n, ws, bs), x => Me.Code.run(d, n, k, i, Me.With(U32, ws, u, 0, x), bs), s, h,
        +x => +p => q => inv.back(a, m, C.St.vs(s), modes(d, n, k, i, m2, Me.With(U32, ws, u, 0, x), bs, s, q, K.and.r(q2, Kept(d, m2), o2), inv.set(a, u, e, m, n, ws, bs, x, {==}, K.and.l(q1, q2 && Kept(d, m2), o), K.and.l(q2, Kept(d, m2), o2), p, g))))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Inv(m, C.St.vs(s)), Me.Exp.eval(y, n, ws, bs), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, ws, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), z => Me.Code.run(d, n, k, i, ws, z))), s, h,
        j => p => q => X.given(U32, Me.St, Inv(m, C.St.vs(s)), Me.Exp.eval(e, n, ws, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), z => Me.Code.run(d, n, k, i, ws, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Inv(m, C.St.vs(s)), Me.Write(bs, b, j, x), z => Me.Code.run(d, n, k, i, ws, z), s, q2, z => p3 => q3 => modes(d, n, k, i, m, ws, z, s, q3, o, g))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +q1 = {Never(m, e) || Kept(a, m) : Bool}
      +o2 = {K.and.r(q1, Kept(b, m) && Kept(d, m), o) : P.Yes(Kept(b, m) && Kept(d, m))}
      X.given(U32, Me.St, Inv(m, C.St.vs(s)), Me.Exp.eval(e, n, ws, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, bs), Me.Code.run(b, n, k, i, ws, bs)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => +p => q => C.ran(Inv(m, C.St.vs(s)), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, bs), Me.Code.run(b, n, k, i, ws, bs)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          +us => +cs => p2 => q2 => modes(d, n, k, i, m, us, cs, s, q2, K.and.r(Kept(b, m), Kept(d, m), o2),
            pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, bs), Me.Code.run(b, n, k, i, ws, bs), Inv(m, us), Me.St{us, cs}, U32.is_ne(x, 0), {==}, p2,
              t => p3 => arm.kept(Never(m, e), Inv(m, us), Kept(a, m), K.and.l(q1, Kept(b, m) && Kept(d, m), o),
                z => K.ff(Inv(m, us), Equal.trans(Bool, False{}, U32.is_ne(x, 0), True{}, Equal.sym(Bool, U32.is_ne(x, 0), False{}, never.no(m, ws, e, n, bs, x, z, g, p)), t)),
                z => modes(a, n, k, i, m, ws, bs, Me.St{us, cs}, p3, z, g)),
              p3 => modes(b, n, k, i, m, ws, bs, Me.St{us, cs}, p3, K.and.l(Kept(b, m), Kept(d, m), o2), g)))))
    case Sh.Code.switch{+e, +c2, +d}:
      X.given(U32, Me.St, Inv(m, C.St.vs(s)), Me.Exp.eval(e, n, ws, bs), x => Me.St.then(Me.Code.run(c2, n, x, 0, ws, bs), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => p => q => C.ran(Inv(m, C.St.vs(s)), Me.Code.run(c2, n, x, 0, ws, bs), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          +us => +cs => p2 => q2 => modes(d, n, k, i, m, us, cs, s, q2, K.and.r(Kept(c2, m), Kept(d, m), o), modes(c2, n, x, 0, m, ws, bs, Me.St{us, cs}, p2, K.and.l(Kept(c2, m), Kept(d, m), o), g))))
    case Sh.Code.case{+a, +c2}:
      To.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, ws, bs), Me.Code.run(c2, n, k, U32.inc(i), ws, bs), Inv(m, C.St.vs(s)), s, h,
        p => modes(a, n, k, i, m, ws, bs, s, p, K.and.l(Kept(a, m), Kept(c2, m), o), g),
        p => modes(c2, n, k, U32.inc(i), m, ws, bs, s, p, K.and.r(Kept(a, m), Kept(c2, m), o), g))

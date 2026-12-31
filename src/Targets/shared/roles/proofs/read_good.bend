# roles: what a row means can hold only good values
# ================================================
#
# A hole, a call, or a value that is not good stays on the stack of the law, or goes into a value that is not good. So a row
# that means a good value never has one of them, and the reader never comes to the word of an offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B

def Got() -> Data:
  Maybe<&2, B.Got>

def Good(v: Fl.Val) -> Bool:
  Re.Val.is_good(v, Re.Place.value{})

def Held(vs: Fl.Val) -> Bool:
  Re.Val.is_good(vs, Re.Place.held{})

def Fields(vs: Fl.Val) -> Bool:
  Re.Val.is_good(vs, Re.Place.fields{})

def Item.ok(i: B.Item) -> Bool:
  match i:
    case B.Item.val{v}: Good(v)
    case B.Item.hole{}: False{}
    case B.Item.call{_}: False{}

# each of st is a good value
def Stack.ok(st: B.Stack()) -> Bool:
  match st:
    case Nil{}: True{}
    case Con{i, rest}: Item.ok(i) && Stack.ok(rest)

def Bad(st: B.Stack()) -> Data:
  {Stack.ok(st) == False{} : Bool}

# it is nothing, or a stack with something else
def Got.bad(g: Got()) -> Data:
  match g:
    case Some{B.Got{st, _}}: Bad(st)
    case None{}: Unit

def push.bad(+i: B.Item, +st: B.Stack(), +h: Bad(st)) -> Bad(Con{i, st}):
  %Equal.sym(Bool, Stack.ok(st), False{}, h) : {Item.ok(i) && _ == False{} : Bool}
  K.and.f(Item.ok(i))

def val.bad(+st: B.Stack(), +rest: B.Cells(), v: Maybe<&2, Fl.Val>, +h: Bad(st)) -> Got.bad(B.Got.val(st, rest, v)):
  match v:
    case Some{+x}: push.bad(B.Item.val{x}, st, h)
    case None{}: Unit{}

def array.bad(+st: B.Stack(), r: Maybe<&2, B.Read>, +h: Bad(st)) -> Got.bad(B.Got.array(st, r)):
  match r:
    case Some{B.Read{+v, _}}: push.bad(B.Item.val{v}, st, h)
    case None{}: Unit{}

def offer.bad(f: Maybe<&2, Nt.Fn>, +rest: B.Cells(), t: Maybe<&2, B.Took>) -> Got.bad(B.Got.offer(f, rest, t)):
  match f t:
    case Some{_} Some{B.Took{_, _, _}}: {==}
    case Some{_} None{}: Unit{}
    case None{} _: Unit{}

# Values that take some of the stack
# ----------------------------------

def two.bool(ta: Bool, tb: Bool, ga: Bool, gb: Bool, s: Bool, h: {gb && (ga && s) == False{} : Bool}) -> {ta && tb && ga && gb && s == False{} : Bool}:
  match ta tb ga gb s h:
    case True{} True{} True{} True{} True{} e: e
    case True{} True{} True{} True{} False{} _: {==}
    case True{} True{} True{} False{} True{} _: {==}
    case True{} True{} True{} False{} False{} _: {==}
    case True{} True{} False{} True{} True{} _: {==}
    case True{} True{} False{} True{} False{} _: {==}
    case True{} True{} False{} False{} True{} _: {==}
    case True{} True{} False{} False{} False{} _: {==}
    case True{} False{} True{} True{} True{} _: {==}
    case True{} False{} True{} True{} False{} _: {==}
    case True{} False{} True{} False{} True{} _: {==}
    case True{} False{} True{} False{} False{} _: {==}
    case True{} False{} False{} True{} True{} _: {==}
    case True{} False{} False{} True{} False{} _: {==}
    case True{} False{} False{} False{} True{} _: {==}
    case True{} False{} False{} False{} False{} _: {==}
    case False{} True{} True{} True{} True{} _: {==}
    case False{} True{} True{} True{} False{} _: {==}
    case False{} True{} True{} False{} True{} _: {==}
    case False{} True{} True{} False{} False{} _: {==}
    case False{} True{} False{} True{} True{} _: {==}
    case False{} True{} False{} True{} False{} _: {==}
    case False{} True{} False{} False{} True{} _: {==}
    case False{} True{} False{} False{} False{} _: {==}
    case False{} False{} True{} True{} True{} _: {==}
    case False{} False{} True{} True{} False{} _: {==}
    case False{} False{} True{} False{} True{} _: {==}
    case False{} False{} True{} False{} False{} _: {==}
    case False{} False{} False{} True{} True{} _: {==}
    case False{} False{} False{} True{} False{} _: {==}
    case False{} False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} False{} _: {==}

def con.bool(ta: Bool, ga: Bool, gb: Bool, s: Bool, h: {gb && (ga && s) == False{} : Bool}) -> {ta && ga && gb && s == False{} : Bool}:
  match ta ga gb s h:
    case True{} True{} True{} True{} e: e
    case True{} True{} True{} False{} _: {==}
    case True{} True{} False{} True{} _: {==}
    case True{} True{} False{} False{} _: {==}
    case True{} False{} True{} True{} _: {==}
    case True{} False{} True{} False{} _: {==}
    case True{} False{} False{} True{} _: {==}
    case True{} False{} False{} False{} _: {==}
    case False{} True{} True{} True{} _: {==}
    case False{} True{} True{} False{} _: {==}
    case False{} True{} False{} True{} _: {==}
    case False{} True{} False{} False{} _: {==}
    case False{} False{} True{} True{} _: {==}
    case False{} False{} True{} False{} _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} _: {==}

def pair.bad(+q: Bk.Quan, +rest: B.Cells(), st: B.Stack(), h: Bad(st)) -> Got.bad(B.Got.with(rest, vs => B.Pair.made(q, vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))):
  match st h:
    case Con{B.Item.val{+b}, Con{B.Item.val{+a}, +s}} e: two.bool(Fl.Val.is_term(a), Fl.Val.is_term(b), Good(a), Good(b), Stack.ok(s), e)
    case Con{B.Item.val{_}, Con{B.Item.hole{}, _}} _: Unit{}
    case Con{B.Item.val{_}, Con{B.Item.call{_}, _}} _: Unit{}
    case Con{B.Item.val{_}, Nil{}} _: Unit{}
    case Con{B.Item.hole{}, _} _: Unit{}
    case Con{B.Item.call{_}, _} _: Unit{}
    case Nil{} _: Unit{}

def list.bad(+rest: B.Cells(), st: B.Stack(), h: Bad(st)) -> Got.bad(B.Got.with(rest, vs => B.List.made(vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))):
  match st h:
    case Con{B.Item.val{+b}, Con{B.Item.val{+a}, +s}} e: con.bool(Fl.Val.is_term(a), Good(a), Good(b), Stack.ok(s), e)
    case Con{B.Item.val{_}, Con{B.Item.hole{}, _}} _: Unit{}
    case Con{B.Item.val{_}, Con{B.Item.call{_}, _}} _: Unit{}
    case Con{B.Item.val{_}, Nil{}} _: Unit{}
    case Con{B.Item.hole{}, _} _: Unit{}
    case Con{B.Item.call{_}, _} _: Unit{}
    case Nil{} _: Unit{}

# the values that are taken and the rest are not both good
def Took.bad(t: Maybe<&2, B.Took>) -> Data:
  match t:
    case Some{B.Took{vs, _, st}}: {Stack.ok(st) && Held(vs) == False{} : Bool}
    case None{}: Unit

def take.bool(g: Bool, s: Bool, v: Bool, h: {(g && s) && v == False{} : Bool}) -> {s && (g && v) == False{} : Bool}:
  match g s v h:
    case True{} True{} True{} e: e
    case True{} True{} False{} _: {==}
    case True{} False{} True{} _: {==}
    case True{} False{} False{} _: {==}
    case False{} True{} True{} _: {==}
    case False{} True{} False{} _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} _: {==}

def take.bad(n: Nat, st: B.Stack(), +vs: Fl.Val, +hs: List<&2, Nat>, h: {Stack.ok(st) && Held(vs) == False{} : Bool}) -> Took.bad(B.Stack.take(n, st, False{}, vs, hs)):
  match n st h:
    case 0n Nil{} e: e
    case 0n Con{_, _} e: e
    case 1n+_ Nil{} _: Unit{}
    case 1n+(+m) Con{B.Item.val{+v}, +rest} e: take.bad(m, rest, Fl.Val.con{v, vs}, hs, take.bool(Good(v), Stack.ok(rest), Held(vs), e))
    case 1n+_ Con{B.Item.hole{}, _} _: Unit{}
    case 1n+_ Con{B.Item.call{_}, _} _: Unit{}

def held.of(vs: Fl.Val, h: {Fields(vs) == True{} : Bool}) -> {Held(vs) == True{} : Bool}:
  match vs h:
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+a, +b} +e:
      +ga = K.and.r(Fl.Val.is_term(a), Good(a), K.and.l(Fl.Val.is_term(a) && Good(a), Fields(b), e))
      K.and.i(Good(a), Held(b), ga, held.of(b, K.and.r(Fl.Val.is_term(a) && Good(a), Fields(b), e)))
    case Fl.Val.lab{+k} e: K.ff({Held(Fl.Val.lab{k}) == True{} : Bool}, e)
    case Fl.Val.rfl{} e: K.ff({Held(Fl.Val.rfl{}) == True{} : Bool}, e)
    case Fl.Val.opq{} e: K.ff({Held(Fl.Val.opq{}) == True{} : Bool}, e)
    case Fl.Val.tup{+q, +x, +y} e: K.ff({Held(Fl.Val.tup{q, x, y}) == True{} : Bool}, e)
    case Fl.Val.ctor{+k, +ws} e: K.ff({Held(Fl.Val.ctor{k, ws}) == True{} : Bool}, e)
    case Fl.Val.nat{+n} e: K.ff({Held(Fl.Val.nat{n}) == True{} : Bool}, e)
    case Fl.Val.u32{+u} e: K.ff({Held(Fl.Val.u32{u}) == True{} : Bool}, e)
    case Fl.Val.word{+n, +w} e: K.ff({Held(Fl.Val.word{n, w}) == True{} : Bool}, e)
    case Fl.Val.odd{+k} e: K.ff({Held(Fl.Val.odd{k}) == True{} : Bool}, e)
    case Fl.Val.fun{+f, +ws} e: K.ff({Held(Fl.Val.fun{f, ws}) == True{} : Bool}, e)
    case Fl.Val.exp{+f, +ws} e: K.ff({Held(Fl.Val.exp{f, ws}) == True{} : Bool}, e)

def fields.no(t: Bool, +vs: Fl.Val, +e: {Fields(vs) == t : Bool}, +h: {Held(vs) == False{} : Bool}) -> {t == False{} : Bool}:
  match t e:
    case True{} e1: Equal.trans(Bool, True{}, Held(vs), False{}, Equal.sym(Bool, Held(vs), True{}, held.of(vs, e1)), h)
    case False{} _: {==}

def or.bool(s: Bool, v: Bool, -d: Data, a: {s == False{} : Bool} -> d, b: {v == False{} : Bool} -> d, h: {s && v == False{} : Bool}) -> d:
  match s h:
    case True{} e: b(e)
    case False{} e: a(e)

def ctor.bad(+st: B.Stack(), +rest: B.Cells(), +l: Bool, +vs: Fl.Val, +k: List<&2, Word(8n)>, +h: {Stack.ok(st) && Held(vs) == False{} : Bool}) -> Bad(Con{B.Item.val{Fl.Val.ctor{k, vs}}, st}):
  or.bool(Stack.ok(st), Held(vs), Bad(Con{B.Item.val{Fl.Val.ctor{k, vs}}, st}), +e => push.bad(B.Item.val{Fl.Val.ctor{k, vs}}, st, e),
    +e => (%Equal.sym(Bool, Fields(vs), False{}, fields.no(Fields(vs), vs, {==}, e)) : {(Nat.is_lt(Fl.Val.length(vs), 16n) && _) && Stack.ok(st) == False{} : Bool};
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs), 16n) && False{}, False{}, K.and.f(Nat.is_lt(Fl.Val.length(vs), 16n))) : {_ && Stack.ok(st) == False{} : Bool}; {==}), h)

def fun.bad(+st: B.Stack(), +vs: Fl.Val, +f: Nt.Fn, +h: {Stack.ok(st) && Held(vs) == False{} : Bool}) -> Bad(Con{B.Item.val{Fl.Val.fun{f, vs}}, st}):
  or.bool(Stack.ok(st), Held(vs), Bad(Con{B.Item.val{Fl.Val.fun{f, vs}}, st}), +e => push.bad(B.Item.val{Fl.Val.fun{f, vs}}, st, e),
    +e => (%Equal.sym(Bool, Held(vs), False{}, e) : {_ && Stack.ok(st) == False{} : Bool}; {==}), h)

def exp.bad(+st: B.Stack(), +vs: Fl.Val, +f: Nt.Fn, +h: {Stack.ok(st) && Held(vs) == False{} : Bool}) -> Bad(Con{B.Item.val{Fl.Val.exp{f, vs}}, st}):
  or.bool(Stack.ok(st), Held(vs), Bad(Con{B.Item.val{Fl.Val.exp{f, vs}}, st}), +e => push.bad(B.Item.val{Fl.Val.exp{f, vs}}, st, e),
    +e => (%Equal.sym(Bool, Held(vs), False{}, e) : {_ && Stack.ok(st) == False{} : Bool}; {==}), h)

def ctor.with(f: Maybe<&2, List<&2, Word(8n)>>, +rest: B.Cells(), t: Maybe<&2, B.Took>, h: Took.bad(t)) -> Got.bad(B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.ctor{k, vs}, f), t)):
  match f t h:
    case Some{+k} Some{B.Took{+vs, _, +st}} +e: ctor.bad(st, rest, True{}, vs, k, e)
    case None{} Some{B.Took{_, _, _}} _: Unit{}
    case Some{_} None{} _: Unit{}
    case None{} None{} _: Unit{}

def fun.with(f: Maybe<&2, Nt.Fn>, +rest: B.Cells(), t: Maybe<&2, B.Took>, h: Took.bad(t)) -> Got.bad(B.Got.with(rest, vs => Maybe.map(&2, Nt.Fn, Fl.Val, k => Fl.Val.fun{k, vs}, f), t)):
  match f t h:
    case Some{+k} Some{B.Took{+vs, _, +st}} +e: fun.bad(st, vs, k, e)
    case None{} Some{B.Took{_, _, _}} _: Unit{}
    case Some{_} None{} _: Unit{}
    case None{} None{} _: Unit{}

def exp.with(f: Maybe<&2, Nt.Fn>, +rest: B.Cells(), t: Maybe<&2, B.Took>, h: Took.bad(t)) -> Got.bad(B.Got.with(rest, vs => Maybe.map(&2, Nt.Fn, Fl.Val, k => Fl.Val.exp{k, vs}, f), t)):
  match f t h:
    case Some{+k} Some{B.Took{+vs, _, +st}} +e: exp.bad(st, vs, k, e)
    case None{} Some{B.Took{_, _, _}} _: Unit{}
    case Some{_} None{} _: Unit{}
    case None{} None{} _: Unit{}

def start(+st: B.Stack(), +h: Bad(st)) -> {Stack.ok(st) && Held(Fl.Val.nil{}) == False{} : Bool}:
  Equal.trans(Bool, Stack.ok(st) && True{}, Stack.ok(st), False{}, K.and.t(Stack.ok(st)), h)

# FACT: one word more, and it stays so
def read.bad(+bn: B.Names, +kids: B.Vals(), tag: Nat, n: Nat, +lo: U32, +st: B.Stack(), +rest: B.Cells(), +h: Bad(st)) -> Got.bad(B.Word.read(bn, kids, tag, n, lo, st, rest)):
  match tag n:
    case 3n 0n: pair.bad(Bk.Quan.Q0{}, rest, st, h)
    case 4n 0n: pair.bad(Bk.Quan.Q1{}, rest, st, h)
    case 5n 0n: pair.bad(Bk.Quan.Q2{}, rest, st, h)
    case 6n 1n+(+m): ctor.with(B.Names.label(bn, lo), rest, B.Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}), take.bad(1n+m, st, Fl.Val.nil{}, Nil{}, start(st, h)))
    case 10n 1n+(+m): fun.with(B.Names.fn(bn, lo), rest, B.Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}), take.bad(1n+m, st, Fl.Val.nil{}, Nil{}, start(st, h)))
    case 11n 1n+(+m): exp.with(B.Names.fn(bn, lo), rest, B.Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}), take.bad(1n+m, st, Fl.Val.nil{}, Nil{}, start(st, h)))
    case 13n 0n: list.bad(rest, st, h)
    case 15n +m: offer.bad(B.Names.fn(bn, lo), rest, B.Stack.take(m, st, True{}, Fl.Val.nil{}, Nil{}))
    case 16n +c: array.bad(st, B.Array.of(bn, c, lo, rest), h)
    case 17n 0n: val.bad(st, rest, List.get(&2, Fl.Val, kids, U32.to_nat(lo)), h)
    case 18n 0n: {==}
    case 0n +m: val.bad(st, rest, B.Scalar.value(bn, 0n, m, lo), h)
    case 1n +m: val.bad(st, rest, B.Scalar.value(bn, 1n, m, lo), h)
    case 2n +m: val.bad(st, rest, B.Scalar.value(bn, 2n, m, lo), h)
    case 3n 1n+(+m): val.bad(st, rest, B.Scalar.value(bn, 3n, 1n+m, lo), h)
    case 4n 1n+(+m): val.bad(st, rest, B.Scalar.value(bn, 4n, 1n+m, lo), h)
    case 5n 1n+(+m): val.bad(st, rest, B.Scalar.value(bn, 5n, 1n+m, lo), h)
    case 6n 0n: val.bad(st, rest, B.Scalar.value(bn, 6n, 0n, lo), h)
    case 7n +m: val.bad(st, rest, B.Scalar.value(bn, 7n, m, lo), h)
    case 8n +m: val.bad(st, rest, B.Scalar.value(bn, 8n, m, lo), h)
    case 9n +m: val.bad(st, rest, B.Scalar.value(bn, 9n, m, lo), h)
    case 10n 0n: val.bad(st, rest, B.Scalar.value(bn, 10n, 0n, lo), h)
    case 11n 0n: val.bad(st, rest, B.Scalar.value(bn, 11n, 0n, lo), h)
    case 12n +m: val.bad(st, rest, B.Scalar.value(bn, 12n, m, lo), h)
    case 13n 1n+(+m): val.bad(st, rest, B.Scalar.value(bn, 13n, 1n+m, lo), h)
    case 14n +m: val.bad(st, rest, B.Scalar.value(bn, 14n, m, lo), h)
    case 17n 1n+(+m): val.bad(st, rest, B.Scalar.value(bn, 17n, 1n+m, lo), h)
    case 18n 1n+(+m): val.bad(st, rest, B.Scalar.value(bn, 18n, 1n+m, lo), h)
    case 19n+(+t) +m: val.bad(st, rest, B.Scalar.value(bn, 19n+t, m, lo), h)

# The end
# -------

def end.st(g: Maybe<&2, B.Item>) -> Bool:
  match g:
    case Some{B.Item.val{v}}: Good(v)
    case _: False{}

def end.bad(st: B.Stack(), rest: B.Cells(), h: Bad(st)) -> {end.st(B.Got.end(Some{B.Got{st, rest}})) == False{} : Bool}:
  match st rest h:
    case Nil{} _ _: {==}
    case Con{B.Item.val{+v}, Nil{}} Nil{} e: Equal.trans(Bool, Good(v), Good(v) && True{}, False{}, Equal.sym(Bool, Good(v) && True{}, Good(v), K.and.t(Good(v))), e)
    case Con{B.Item.val{_}, Nil{}} Con{_, _} _: {==}
    case Con{B.Item.val{_}, Con{_, _}} _ _: {==}
    case Con{B.Item.call{_}, Nil{}} Nil{} _: {==}
    case Con{B.Item.call{_}, Nil{}} Con{_, _} _: {==}
    case Con{B.Item.call{_}, Con{_, _}} _ _: {==}
    case Con{B.Item.hole{}, _} _ _: {==}

# FACT: such a stack never ends as a good value
def go.bad(left: B.Cells(), +bn: B.Names, +kids: B.Vals(), g: Got(), h: Got.bad(g)) -> {end.st(B.Body.go(left, bn, kids, g)) == False{} : Bool}:
  match left g h:
    case Nil{} Some{B.Got{+st, +rest}} e: end.bad(st, rest, e)
    case Nil{} None{} _: {==}
    case Con{_, _} None{} _: {==}
    case Con{_, _} Some{B.Got{+st, Nil{}}} e: end.bad(st, Nil{}, e)
    case Con{_, +more} Some{B.Got{+st, Con{B.Cell{+lo, +hi}, +rest}}} +e:
      go.bad(more, bn, kids, B.Word.read(bn, kids, B.Word.tag(hi), B.Word.count(hi), lo, st, rest), read.bad(bn, kids, B.Word.tag(hi), B.Word.count(hi), lo, st, rest, e))

def Means(+left: B.Cells(), +bn: B.Names, +kids: B.Vals(), +g: Got(), +x: Fl.Val) -> Data:
  {B.Body.go(left, bn, kids, g) == Some{B.Item.val{x}} : Maybe<&2, B.Item>}

def not.bad(-d: Data, +left: B.Cells(), +bn: B.Names, +kids: B.Vals(), +g: Got(), +x: Fl.Val, +good: {Good(x) == True{} : Bool}, +m: Means(left, bn, kids, g, x), h: Got.bad(g)) -> d:
  K.ft(d, Equal.trans(Bool, True{}, end.st(B.Body.go(left, bn, kids, g)), False{}, Equal.sym(Bool, end.st(B.Body.go(left, bn, kids, g)), True{},
    (%Equal.sym(Maybe<&2, B.Item>, B.Body.go(left, bn, kids, g), Some{B.Item.val{x}}, m) : {end.st(_) == True{} : Bool}; good)), go.bad(left, bn, kids, g, h)))

def ok.if(t: Bool, +left: B.Cells(), +bn: B.Names, +kids: B.Vals(), +st: B.Stack(), +rest: B.Cells(), +x: Fl.Val, +good: {Good(x) == True{} : Bool}, +m: Means(left, bn, kids, Some{B.Got{st, rest}}, x), +e: {Stack.ok(st) == t : Bool}) -> {t == True{} : Bool}:
  match t e:
    case True{} _: {==}
    case False{} +e1: not.bad({False{} == True{} : Bool}, left, bn, kids, Some{B.Got{st, rest}}, x, good, m, e1)

# FACT: so each value on the way to a good value is good
def ok(+left: B.Cells(), +bn: B.Names, +kids: B.Vals(), +st: B.Stack(), +rest: B.Cells(), +x: Fl.Val, +good: {Good(x) == True{} : Bool}, +m: Means(left, bn, kids, Some{B.Got{st, rest}}, x)) -> {Stack.ok(st) == True{} : Bool}:
  ok.if(Stack.ok(st), left, bn, kids, st, rest, x, good, m, {==})

def none.no(-d: Data, left: B.Cells(), +bn: B.Names, +kids: B.Vals(), +x: Fl.Val, h: Means(left, bn, kids, None{}, x)) -> d:
  match left h:
    case Nil{} e: K.none.some(B.Item, d, B.Item.val{x}, e)
    case Con{_, _} e: K.none.some(B.Item, d, B.Item.val{x}, e)

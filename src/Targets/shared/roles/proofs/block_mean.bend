# roles: what a row means, one word after the other
# =================================================
#
# Only the word of an array takes the words after it. Without one, the stack that a word leaves does not depend on them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/body.bend as B
import ./block_spec.bend as S
import ./block_row.bend as R

def Got() -> Data:
  Maybe<&2, B.Got>

# g before the words r
def Lift(r: B.Cells(), g: Got()) -> Got():
  match g:
    case Some{B.Got{st, _}}:
      Some{B.Got{st, r}}
    case None{}:
      None{}

def Push(+bn: B.Names, kids: B.Vals(), c: B.Cell, g: Got()) -> Got():
  match c:
    case B.Cell{lo, +hi}:
      S.Word.push(bn, kids, lo, hi, g)

# the words cs after g
def Runs(cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), g: Got()) -> Got():
  match cs:
    case Nil{}:
      g
    case Con{c, rest}:
      Runs(rest, bn, kids, Push(bn, kids, c, g))

# no array, no function, no thunk and no constructor that fits no test: the writer has no word for these
def Cell.is_plain(c: B.Cell) -> Bool:
  match c:
    case B.Cell{_, +hi}:
      Bool.not(Nat.is_eq(B.Word.tag(hi), 16n)) && (Bool.not(Nat.is_eq(B.Word.tag(hi), 14n)) && Bool.not(Nat.is_eq(B.Word.tag(hi), 10n)) && Bool.not(Nat.is_eq(B.Word.tag(hi), 11n)))

def Plain(cs: B.Cells()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{+c, rest}:
      Gc.And({Cell.is_plain(c) == True{} : Bool}, Plain(rest))

def val.lift(+st: B.Stack(), +q: B.Cells(), +r: B.Cells(), v: Maybe<&2, Fl.Val>) -> {Lift(r, B.Got.val(st, q, v)) == B.Got.val(st, r, v) : Got()}:
  match v:
    case Some{_}:
      {==}
    case None{}:
      {==}

def with.lift(+q: B.Cells(), +r: B.Cells(), f: Fl.Val -> Maybe<&2, Fl.Val>, t: Maybe<&2, B.Took>) -> {Lift(r, B.Got.with(q, f, t)) == B.Got.with(r, f, t) : Got()}:
  match t:
    case Some{B.Took{+vs, _, +st}}:
      val.lift(st, q, r, f(vs))
    case None{}:
      {==}

def offer.lift(f: Maybe<&2, Nt.Fn>, +q: B.Cells(), +r: B.Cells(), t: Maybe<&2, B.Took>) -> {Lift(r, B.Got.offer(f, q, t)) == B.Got.offer(f, r, t) : Got()}:
  match f t:
    case Some{_} Some{B.Took{_, _, _}}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def read.lift(+bn: B.Names, +kids: B.Vals(), tag: Nat, n: Nat, +lo: U32, +st: B.Stack(), +q: B.Cells(), +r: B.Cells(), no: {Bool.not(Nat.is_eq(tag, 16n)) == True{} : Bool}) ->
  {Lift(r, B.Word.read(bn, kids, tag, n, lo, st, q)) == B.Word.read(bn, kids, tag, n, lo, st, r) : Got()}:
  match tag n no:
    case 0n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 0n, m, lo))
    case 1n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 1n, m, lo))
    case 2n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 2n, m, lo))
    case 3n 0n _:
      with.lift(q, r, vs => B.Pair.made(Bk.Quan.Q0{}, vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 3n 1n+(+m) _:
      val.lift(st, q, r, B.Scalar.value(bn, 3n, 1n+m, lo))
    case 4n 0n _:
      with.lift(q, r, vs => B.Pair.made(Bk.Quan.Q1{}, vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 4n 1n+(+m) _:
      val.lift(st, q, r, B.Scalar.value(bn, 4n, 1n+m, lo))
    case 5n 0n _:
      with.lift(q, r, vs => B.Pair.made(Bk.Quan.Q2{}, vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 5n 1n+(+m) _:
      val.lift(st, q, r, B.Scalar.value(bn, 5n, 1n+m, lo))
    case 6n 0n _:
      val.lift(st, q, r, B.Scalar.value(bn, 6n, 0n, lo))
    case 6n 1n+(+m) _:
      with.lift(q, r, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.ctor{k, vs}, B.Names.label(bn, lo)), B.Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}))
    case 7n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 7n, m, lo))
    case 8n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 8n, m, lo))
    case 9n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 9n, m, lo))
    case 10n 0n _:
      val.lift(st, q, r, B.Scalar.value(bn, 10n, 0n, lo))
    case 10n 1n+(+m) _:
      with.lift(q, r, vs => Maybe.map(&2, Nt.Fn, Fl.Val, f => Fl.Val.fun{f, vs}, B.Names.fn(bn, lo)), B.Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}))
    case 11n 0n _:
      val.lift(st, q, r, B.Scalar.value(bn, 11n, 0n, lo))
    case 11n 1n+(+m) _:
      with.lift(q, r, vs => Maybe.map(&2, Nt.Fn, Fl.Val, f => Fl.Val.exp{f, vs}, B.Names.fn(bn, lo)), B.Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}))
    case 12n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 12n, m, lo))
    case 13n 0n _:
      with.lift(q, r, vs => B.List.made(vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 13n 1n+(+m) _:
      val.lift(st, q, r, B.Scalar.value(bn, 13n, 1n+m, lo))
    case 14n +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 14n, m, lo))
    case 15n +m _:
      offer.lift(B.Names.fn(bn, lo), q, r, B.Stack.take(m, st, True{}, Fl.Val.nil{}, Nil{}))
    case 16n +m e:
      K.ff({Lift(r, B.Word.read(bn, kids, 16n, m, lo, st, q)) == B.Word.read(bn, kids, 16n, m, lo, st, r) : Got()}, e)
    case 17n 0n _:
      val.lift(st, q, r, List.get(&2, Fl.Val, kids, U32.to_nat(lo)))
    case 17n 1n+(+m) _:
      val.lift(st, q, r, B.Scalar.value(bn, 17n, 1n+m, lo))
    case 18n 0n _:
      {==}
    case 18n 1n+(+m) _:
      val.lift(st, q, r, B.Scalar.value(bn, 18n, 1n+m, lo))
    case 19n+(+t) +m _:
      val.lift(st, q, r, B.Scalar.value(bn, 19n+t, m, lo))

def push.lift(+bn: B.Names, +kids: B.Vals(), c: B.Cell, g: Got(), +r: B.Cells(), no: {Cell.is_plain(c) == True{} : Bool}) ->
  {Lift(r, Push(bn, kids, c, g)) == Push(bn, kids, c, Lift(r, g)) : Got()}:
  match c g no:
    case B.Cell{+lo, +hi} Some{B.Got{+st, +q}} e:
      read.lift(bn, kids, B.Word.tag(hi), B.Word.count(hi), lo, st, q, r, K.and.l(Bool.not(Nat.is_eq(B.Word.tag(hi), 16n)), Bool.not(Nat.is_eq(B.Word.tag(hi), 14n)) && Bool.not(Nat.is_eq(B.Word.tag(hi), 10n)) && Bool.not(Nat.is_eq(B.Word.tag(hi), 11n)), e))
    case B.Cell{_, _} None{} _:
      {==}

def push.none(+bn: B.Names, +kids: B.Vals(), c: B.Cell) -> {Push(bn, kids, c, None{}) == None{} : Got()}:
  match c:
    case B.Cell{_, _}:
      {==}

def runs.none(cs: B.Cells(), +bn: B.Names, +kids: B.Vals()) -> {Runs(cs, bn, kids, None{}) == None{} : Got()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(Got(), Push(bn, kids, c, None{}), None{}, push.none(bn, kids, c)) : {Runs(rest, bn, kids, _) == None{} : Got()}
      runs.none(rest, bn, kids)

def runs.lift(cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), +g: Got(), +r: B.Cells(), no: Plain(cs)) -> {Lift(r, Runs(cs, bn, kids, g)) == Runs(cs, bn, kids, Lift(r, g)) : Got()}:
  match cs no:
    case Nil{} _:
      {==}
    case Con{+c, +rest} Tuple{a, b}:
      %push.lift(bn, kids, c, g, r, a) : {Lift(r, Runs(rest, bn, kids, Push(bn, kids, c, g))) == Runs(rest, bn, kids, _) : Got()}
      runs.lift(rest, bn, kids, Push(bn, kids, c, g), r, b)

def body.none(cs: B.Cells(), +bn: B.Names, +kids: B.Vals()) -> {B.Body.go(cs, bn, kids, None{}) == None{} : Maybe<&2, B.Item>}:
  match cs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def body.go(cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), g: Got(), no: Plain(cs)) -> {B.Body.go(cs, bn, kids, Lift(cs, g)) == B.Got.end(Lift(Nil{}, Runs(cs, bn, kids, g))) : Maybe<&2, B.Item>}:
  match cs g no:
    case Nil{} Some{B.Got{_, _}} _:
      {==}
    case Nil{} None{} _:
      {==}
    case Con{B.Cell{+lo, +hi}, +rest} Some{B.Got{+st, +q}} Tuple{+a, b}:
      +h = {Some{B.Got{st, q}} : Got()}
      +c = {B.Cell{lo, hi} : B.Cell}
      %push.lift(bn, kids, c, h, rest, a) : {B.Body.go(rest, bn, kids, _) == B.Got.end(Lift(Nil{}, Runs(rest, bn, kids, Push(bn, kids, c, h)))) : Maybe<&2, B.Item>}
      body.go(rest, bn, kids, Push(bn, kids, c, h), b)
    case Con{+c, +rest} None{} _:
      %Equal.sym(Got(), Runs(Con{c, rest}, bn, kids, None{}), None{}, runs.none(Con{c, rest}, bn, kids)) : {B.Body.go(Con{c, rest}, bn, kids, None{}) == B.Got.end(Lift(Nil{}, _)) : Maybe<&2, B.Item>}
      {==}

def Start() -> Got():
  Some{B.Got{Nil{}, Nil{}}}

# FACT: the bytes of a row with no array mean what its words leave
def body.is(+cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), +no: Plain(cs)) -> {B.Body.is(bn, kids, R.Row(cs)) == B.Got.end(Runs(cs, bn, kids, Start())) : Maybe<&2, B.Item>}:
  %Equal.sym(Maybe<&2, B.Cells()>, B.Cells.of(R.Row(cs)), Some{cs}, R.row.back(cs)) : {B.Body.read(bn, kids, _) == B.Got.end(Runs(cs, bn, kids, Start())) : Maybe<&2, B.Item>}
  %runs.lift(cs, bn, kids, Start(), Nil{}, no) : {B.Body.go(cs, bn, kids, Some{B.Got{Nil{}, cs}}) == B.Got.end(_) : Maybe<&2, B.Item>}
  body.go(cs, bn, kids, Start(), no)

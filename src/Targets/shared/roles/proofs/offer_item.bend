# roles: what an offer means
# ==========================
#
# The entries of an offer are read as the call of its frame: each value that goes over, as a row has it, and a hole for each other one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ./slots_table.bend as T
import ./block_spec.bend as S
import ./block_one.bend as O1
import ./offer_levels.bend as Lv
import ./offer_frame.bend as Fr
import ./offer_write.bend as Ow
import ./said_item.bend as Si

# the entries of the frame with the values vs
def Entries(+vs: Fl.Val, +mask: U32, +name: U32, +c: Word(24n)) -> Lv.Es():
  Ow.Stack(Fr.Back(vs, Nil{}), mask, name, c)

# The word of the offer
# ---------------------

def tag.is(+c: Word(24n)) -> {B.Word.tag(S.Offer.high(c)) == 15n : Nat}:
  %Equal.sym(Word(24n), Word.and(24n, c, Word.zero(24n)), Word.zero(24n), O1.zeros(c)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}}}) == 15n : Nat}
  {==}

# a zero as the highest bit
def pad.is(n: Nat, w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, y => Nat.double(y), Word.to_nat(1n+q, Word.shr.pad(q, t)), Word.to_nat(q, t), pad.is(q, t))
    case 1n+(+q) WCon{True{}, +t}:
      Equal.cong(Nat, Nat, y => 1n+Nat.double(y), Word.to_nat(1n+q, Word.shr.pad(q, t)), Word.to_nat(q, t), pad.is(q, t))

def count.is(+c: Word(24n)) -> {B.Word.count(S.Offer.high(c)) == Word.to_nat(24n, c) : Nat}:
  +w24 = {Word.shr.pad(24n, c) : Word(25n)}
  +w25 = {Word.shr.pad(25n, w24) : Word(26n)}
  +w26 = {Word.shr.pad(26n, w25) : Word(27n)}
  +w27 = {Word.shr.pad(27n, w26) : Word(28n)}
  +w28 = {Word.shr.pad(28n, w27) : Word(29n)}
  +w29 = {Word.shr.pad(29n, w28) : Word(30n)}
  +w30 = {Word.shr.pad(30n, w29) : Word(31n)}
  +w31 = {Word.shr.pad(31n, w30) : Word(32n)}
  %Equal.sym(Nat, Word.to_nat(32n, w31), Word.to_nat(31n, w30), pad.is(31n, w30)) : {_ == Word.to_nat(24n, c) : Nat}
  %Equal.sym(Nat, Word.to_nat(31n, w30), Word.to_nat(30n, w29), pad.is(30n, w29)) : {_ == Word.to_nat(24n, c) : Nat}
  %Equal.sym(Nat, Word.to_nat(30n, w29), Word.to_nat(29n, w28), pad.is(29n, w28)) : {_ == Word.to_nat(24n, c) : Nat}
  %Equal.sym(Nat, Word.to_nat(29n, w28), Word.to_nat(28n, w27), pad.is(28n, w27)) : {_ == Word.to_nat(24n, c) : Nat}
  %Equal.sym(Nat, Word.to_nat(28n, w27), Word.to_nat(27n, w26), pad.is(27n, w26)) : {_ == Word.to_nat(24n, c) : Nat}
  %Equal.sym(Nat, Word.to_nat(27n, w26), Word.to_nat(26n, w25), pad.is(26n, w25)) : {_ == Word.to_nat(24n, c) : Nat}
  %Equal.sym(Nat, Word.to_nat(26n, w25), Word.to_nat(25n, w24), pad.is(25n, w24)) : {_ == Word.to_nat(24n, c) : Nat}
  %Equal.sym(Nat, Word.to_nat(25n, w24), Word.to_nat(24n, c), pad.is(24n, c)) : {_ == Word.to_nat(24n, c) : Nat}
  {==}

# The values
# ----------

def It(stays: Bool, x: Fl.Val) -> B.Item:
  match stays:
    case True{}:
      B.Item.hole{}
    case False{}:
      B.Item.val{S.Val.sent(x)}

def Sent(stays: Bool, x: Fl.Val) -> Fl.Val:
  match stays:
    case True{}:
      Fl.Val.opq{}
    case False{}:
      S.Val.sent(x)

def Hole(stays: Bool, i: Nat, hs: List<&2, Nat>) -> List<&2, Nat>:
  match stays:
    case True{}:
      Con{i, hs}
    case False{}:
      hs

# the values from the level i on, before acc, and the levels of the holes, before hs
def Values(vs: Fl.Val, +mask: U32, +i: Nat, acc: Fl.Val) -> Fl.Val:
  match vs:
    case Fl.Val.con{x, rest}:
      Fl.Val.con{Sent(Lv.Stays(mask, i), x), Values(rest, mask, 1n+i, acc)}
    case _:
      acc

def Holes(vs: Fl.Val, +mask: U32, +i: Nat, hs: List<&2, Nat>) -> List<&2, Nat>:
  match vs:
    case Fl.Val.con{_, rest}:
      Hole(Lv.Stays(mask, i), i, Holes(rest, mask, 1n+i, hs))
    case _:
      hs

# the call that the block of an offer of the frame f says
def Call(+f: Nt.Fn, +vs: Fl.Val, +mask: U32) -> B.Item:
  B.Item.call{Pa.Offer{f, Values(vs, mask, 1n, Fl.Val.nil{}), Con{0n, Holes(vs, mask, 1n, Nil{})}}}

# the stack of the reader after the values
def Stack(vs: Fl.Val, +mask: U32, +i: Nat, st: B.Stack()) -> B.Stack():
  match vs:
    case Fl.Val.con{x, rest}:
      Stack(rest, mask, 1n+i, Con{It(Lv.Stays(mask, i), x), st})
    case _:
      st

def Got() -> Data:
  Maybe<&2, B.Got>

def read.one(b: Bool, +x: Fl.Val, +es: Lv.Es(), +bn: B.Names, +kids: B.Vals(), +st: B.Stack()) -> {S.Entries.read(Con{Lv.Level(b, x), es}, bn, kids, Some{B.Got{st, Nil{}}}) == S.Entries.read(es, bn, kids, Some{B.Got{Con{It(b, x), st}, Nil{}}}) : Got()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.all(vs: Fl.Val, +mask: U32, +i: Nat, +es: Lv.Es(), +bn: B.Names, +kids: B.Vals(), +st: B.Stack()) ->
  {S.Entries.read(List.append(&2, S.Entry, Fr.Masked(vs, mask, i), es), bn, kids, Some{B.Got{st, Nil{}}}) == S.Entries.read(es, bn, kids, Some{B.Got{Stack(vs, mask, i, st), Nil{}}}) : Got()}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      +b = Lv.Stays(mask, i)
      +more = {List.append(&2, S.Entry, Fr.Masked(rest, mask, 1n+i), es) : Lv.Es()}
      Equal.trans(Got(), S.Entries.read(Con{Lv.Level(b, x), more}, bn, kids, Some{B.Got{st, Nil{}}}), S.Entries.read(more, bn, kids, Some{B.Got{Con{It(b, x), st}, Nil{}}}), S.Entries.read(es, bn, kids, Some{B.Got{Stack(rest, mask, 1n+i, Con{It(b, x), st}), Nil{}}}),
        read.one(b, x, more, bn, kids, st), read.all(rest, mask, 1n+i, es, bn, kids, Con{It(b, x), st}))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def Took() -> Data:
  Maybe<&2, B.Took>

def take.one(b: Bool, +x: Fl.Val, +i: Nat, +st: B.Stack(), +vs: Fl.Val, +hs: List<&2, Nat>) -> {B.Stack.take(1n+i, Con{It(b, x), st}, True{}, vs, hs) == B.Stack.take(i, st, True{}, Fl.Val.con{Sent(b, x), vs}, Hole(b, 1n+i, hs)) : Took()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def take.all(vs: Fl.Val, +mask: U32, +i: Nat, +st: B.Stack(), +acc: Fl.Val, +hs: List<&2, Nat>) ->
  {B.Stack.take(Nat.add(Fl.Val.length(vs), i), Stack(vs, mask, 1n+i, st), True{}, acc, hs) == B.Stack.take(i, st, True{}, Values(vs, mask, 1n+i, acc), Holes(vs, mask, 1n+i, hs)) : Took()}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      +b = Lv.Stays(mask, 1n+i)
      +st1 = {Con{It(b, x), st} : B.Stack()}
      %K.add.succ(Fl.Val.length(rest), i) : {B.Stack.take(_, Stack(rest, mask, 2n+i, st1), True{}, acc, hs) == B.Stack.take(i, st, True{}, Values(Fl.Val.con{x, rest}, mask, 1n+i, acc), Holes(Fl.Val.con{x, rest}, mask, 1n+i, hs)) : Took()}
      Equal.trans(Took(), B.Stack.take(Nat.add(Fl.Val.length(rest), 1n+i), Stack(rest, mask, 2n+i, st1), True{}, acc, hs), B.Stack.take(1n+i, st1, True{}, Values(rest, mask, 2n+i, acc), Holes(rest, mask, 2n+i, hs)),
        B.Stack.take(i, st, True{}, Fl.Val.con{Sent(b, x), Values(rest, mask, 2n+i, acc)}, Hole(b, 1n+i, Holes(rest, mask, 2n+i, hs))), take.all(rest, mask, 1n+i, st1, acc, hs), take.one(b, x, i, st, Values(rest, mask, 2n+i, acc), Holes(rest, mask, 2n+i, hs)))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def offer.took(-t: Took(), -g: Maybe<&2, Nt.Fn>, +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, ef: {g == Some{f} : Maybe<&2, Nt.Fn>}, h: {t == Some{B.Took{vs, hs, Nil{}}} : Took()}) -> {B.Got.offer(g, Nil{}, t) == Some{B.Got{[B.Item.call{Pa.Offer{f, vs, Con{0n, hs}}}], Nil{}}} : Got()}:
  %Equal.sym(Maybe<&2, Nt.Fn>, g, Some{f}, ef) : {B.Got.offer(_, Nil{}, t) == Some{B.Got{[B.Item.call{Pa.Offer{f, vs, Con{0n, hs}}}], Nil{}}} : Got()}
  %Equal.sym(Took(), t, Some{B.Took{vs, hs, Nil{}}}, h) : {B.Got.offer(Some{f}, Nil{}, _) == Some{B.Got{[B.Item.call{Pa.Offer{f, vs, Con{0n, hs}}}], Nil{}}} : Got()}
  {==}

def offer.end(n: Nat, +bn: B.Names, +kids: B.Vals(), +name: U32, +st: B.Stack(), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +ef: {B.Names.fn(bn, name) == Some{f} : Maybe<&2, Nt.Fn>}, h: {B.Stack.take(n, st, True{}, Fl.Val.nil{}, Nil{}) == Some{B.Took{vs, hs, Nil{}}} : Took()}) ->
  {B.Word.read(bn, kids, 15n, n, name, st, Nil{}) == Some{B.Got{[B.Item.call{Pa.Offer{f, vs, Con{0n, hs}}}], Nil{}}} : Got()}:
  match n h:
    case 0n +h:
      offer.took(B.Stack.take(0n, st, True{}, Fl.Val.nil{}, Nil{}), B.Names.fn(bn, name), f, vs, hs, ef, h)
    case 1n+(+m) +h:
      offer.took(B.Stack.take(1n+m, st, True{}, Fl.Val.nil{}, Nil{}), B.Names.fn(bn, name), f, vs, hs, ef, h)

# FACT: the entries of an offer are the call of its frame f. name: a number of f
def item.is(+vs: Fl.Val, +mask: U32, +name: U32, +c: Word(24n), +ec: {Word.to_nat(24n, c) == Fl.Val.length(vs) : Nat}, +bn: B.Names, +kids: B.Vals(), +f: Nt.Fn, +ef: {B.Names.fn(bn, name) == Some{f} : Maybe<&2, Nt.Fn>}) ->
  {S.Entries.read(Entries(vs, mask, name, c), bn, kids, Some{B.Got{Nil{}, Nil{}}}) == Some{B.Got{[Call(f, vs, mask)], Nil{}}} : Got()}:
  +es = {[S.Entry.offer{name, c}] : Lv.Es()}
  +n = Fl.Val.length(vs)
  +hi = S.Offer.high(c)
  +st = Stack(vs, mask, 1n, Nil{})
  +g = {Some{B.Got{Nil{}, Nil{}}} : Got()}
  +z = {Some{B.Got{[Call(f, vs, mask)], Nil{}}} : Got()}
  %Equal.sym(Lv.Es(), Entries(vs, mask, name, c), List.append(&2, S.Entry, Fr.Masked(vs, mask, 1n), es), Fr.masked.is(vs, Nil{}, mask, es)) : {S.Entries.read(_, bn, kids, g) == z : Got()}
  %Equal.sym(Got(), S.Entries.read(List.append(&2, S.Entry, Fr.Masked(vs, mask, 1n), es), bn, kids, g), S.Entries.read(es, bn, kids, Some{B.Got{st, Nil{}}}), read.all(vs, mask, 1n, es, bn, kids, Nil{})) : {_ == z : Got()}
  %Equal.sym(Nat, B.Word.tag(hi), 15n, tag.is(c)) : {B.Word.read(bn, kids, _, B.Word.count(hi), name, st, Nil{}) == z : Got()}
  %Equal.sym(Nat, B.Word.count(hi), n, Equal.trans(Nat, B.Word.count(hi), Word.to_nat(24n, c), n, count.is(c), ec)) : {B.Word.read(bn, kids, 15n, _, name, st, Nil{}) == z : Got()}
  offer.end(n, bn, kids, name, st, f, Values(vs, mask, 1n, Fl.Val.nil{}), Holes(vs, mask, 1n, Nil{}), ef, (%K.add.zero(n) : {B.Stack.take(_, st, True{}, Fl.Val.nil{}, Nil{}) == Some{B.Took{Values(vs, mask, 1n, Fl.Val.nil{}), Holes(vs, mask, 1n, Nil{}), Nil{}}} : Took()}; take.all(vs, mask, 0n, Nil{}, Fl.Val.nil{}, Nil{})))

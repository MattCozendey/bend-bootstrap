# roles: when a row that the writer makes is good
# ===============================================
#
# The law reads a row only when what it leaves is good (B.Item.is_good). What is on the stack of the law stays good when the
# values that go on it are good as a row has them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../block.bend as Bl
import ./block_spec.bend as S
import ./block_one.bend as One
import ./read_good.bend as Gd
import ./fits_spec.bend as Fs

# A value as a row has it
# -----------------------

def one.good(+v: Fl.Val, +t: {Fl.Val.is_term(v) == True{} : Bool}, +g: {Gd.Good(v) == True{} : Bool}) -> {Gd.Good(Fl.Val.con{v, Fl.Val.nil{}}) == True{} : Bool}:
  K.and.i(Fl.Val.is_term(v) && Gd.Good(v), True{}, K.and.i(Fl.Val.is_term(v), Gd.Good(v), t, g), {==})

def tail.good(b: Fl.Val, f: {Fs.Tail.fits(b) == True{} : Bool}, g: {Gd.Good(b) == True{} : Bool}) -> {Gd.Good(S.Tail.sent(b)) == True{} : Bool}:
  match b f g:
    case Fl.Val.nil{} _ _: {==}
    case Fl.Val.con{+a, +c} +e +g1:
      K.and.i(Fl.Val.is_term(a) && Gd.Good(a), Gd.Good(S.Tail.sent(c)), K.and.l(Fl.Val.is_term(a) && Gd.Good(a), Gd.Good(c), g1), tail.good(c, e, K.and.r(Fl.Val.is_term(a) && Gd.Good(a), Gd.Good(c), g1)))
    case Fl.Val.odd{+k} e _: K.ff({Gd.Good(S.Tail.sent(Fl.Val.odd{k})) == True{} : Bool}, e)
    case Fl.Val.lab{+k} _ +g1: one.good(Fl.Val.lab{k}, {==}, g1)
    case Fl.Val.rfl{} _ +g1: one.good(Fl.Val.rfl{}, {==}, g1)
    case Fl.Val.opq{} _ +g1: one.good(Fl.Val.opq{}, {==}, g1)
    case Fl.Val.tup{+q, +x, +y} _ +g1: one.good(Fl.Val.tup{q, x, y}, {==}, g1)
    case Fl.Val.ctor{+k, +ws} _ +g1: one.good(Fl.Val.ctor{k, ws}, {==}, g1)
    case Fl.Val.nat{+n} _ +g1: one.good(Fl.Val.nat{n}, {==}, g1)
    case Fl.Val.u32{+u} _ +g1: one.good(Fl.Val.u32{u}, {==}, g1)
    case Fl.Val.word{+n, +w} _ +g1: one.good(Fl.Val.word{n, w}, {==}, g1)
    case Fl.Val.fun{+h, +ws} _ +g1: one.good(Fl.Val.fun{h, ws}, {==}, g1)
    case Fl.Val.exp{+h, +ws} _ +g1: one.good(Fl.Val.exp{h, ws}, {==}, g1)

def con.sent(+a: Fl.Val, +b: Fl.Val, +c: Fl.Val, +g: {Gd.Good(Fl.Val.con{a, b}) == True{} : Bool}, +h: {Gd.Good(c) == True{} : Bool}) -> {Gd.Good(Fl.Val.con{a, c}) == True{} : Bool}:
  K.and.i(Fl.Val.is_term(a) && Gd.Good(a), Gd.Good(c), K.and.l(Fl.Val.is_term(a) && Gd.Good(a), Gd.Good(b), g), h)

def con.tail(+a: Fl.Val, +b: Fl.Val, +f: {Fs.Tail.fits(b) == True{} : Bool}, +g: {Gd.Good(Fl.Val.con{a, b}) == True{} : Bool}) -> {Gd.Good(Fl.Val.con{a, S.Tail.sent(b)}) == True{} : Bool}:
  con.sent(a, b, S.Tail.sent(b), g, tail.good(b, f, K.and.r(Fl.Val.is_term(a) && Gd.Good(a), Gd.Good(b), g)))

# FACT: a good value is good as a row has it, too
def sent.good(x: Fl.Val, f: {Fs.Val.fits(x) == True{} : Bool}, g: {Gd.Good(x) == True{} : Bool}) -> {Gd.Good(S.Val.sent(x)) == True{} : Bool}:
  match x f g:
    case Fl.Val.con{+a, Fl.Val.nil{}} _ +g1: K.and.r(Fl.Val.is_term(a), Gd.Good(a), K.and.l(Fl.Val.is_term(a) && Gd.Good(a), True{}, g1))
    case Fl.Val.con{+a, Fl.Val.con{+b, +c}} +e +g1: con.tail(a, Fl.Val.con{b, c}, e, g1)
    case Fl.Val.con{+a, Fl.Val.odd{+k}} e _: K.ff({Gd.Good(S.Val.sent(Fl.Val.con{a, Fl.Val.odd{k}})) == True{} : Bool}, e)
    case Fl.Val.con{+a, Fl.Val.lab{+k}} +e +g1: con.tail(a, Fl.Val.lab{k}, e, g1)
    case Fl.Val.con{+a, Fl.Val.rfl{}} +e +g1: con.tail(a, Fl.Val.rfl{}, e, g1)
    case Fl.Val.con{+a, Fl.Val.opq{}} +e +g1: con.tail(a, Fl.Val.opq{}, e, g1)
    case Fl.Val.con{+a, Fl.Val.tup{+q, +x1, +y}} +e +g1: con.tail(a, Fl.Val.tup{q, x1, y}, e, g1)
    case Fl.Val.con{+a, Fl.Val.ctor{+k, +ws}} +e +g1: con.tail(a, Fl.Val.ctor{k, ws}, e, g1)
    case Fl.Val.con{+a, Fl.Val.nat{+n}} +e +g1: con.tail(a, Fl.Val.nat{n}, e, g1)
    case Fl.Val.con{+a, Fl.Val.u32{+u}} +e +g1: con.tail(a, Fl.Val.u32{u}, e, g1)
    case Fl.Val.con{+a, Fl.Val.word{+n, +w}} +e +g1: con.tail(a, Fl.Val.word{n, w}, e, g1)
    case Fl.Val.con{+a, Fl.Val.fun{+h, +ws}} +e +g1: con.tail(a, Fl.Val.fun{h, ws}, e, g1)
    case Fl.Val.con{+a, Fl.Val.exp{+h, +ws}} +e +g1: con.tail(a, Fl.Val.exp{h, ws}, e, g1)
    case Fl.Val.nil{} _ g1: g1
    case Fl.Val.odd{_} _ g1: g1
    case Fl.Val.lab{_} _ g1: g1
    case Fl.Val.rfl{} _ g1: g1
    case Fl.Val.opq{} _ g1: g1
    case Fl.Val.tup{_, _, _} _ g1: g1
    case Fl.Val.ctor{_, _} _ g1: g1
    case Fl.Val.nat{_} _ g1: g1
    case Fl.Val.u32{_} _ g1: g1
    case Fl.Val.word{_, _} _ g1: g1
    case Fl.Val.fun{_, _} _ g1: g1
    case Fl.Val.exp{_, _} _ g1: g1

# The entries
# -----------

def Got.ok(g: Gd.Got()) -> Data:
  match g:
    case Some{B.Got{st, _}}: {Gd.Stack.ok(st) == True{} : Bool}
    case None{}: Unit

# each value of an entry is good, and fits
def Entries.ok(es: List<&2, S.Entry>) -> Data:
  match es:
    case Nil{}: Unit
    case Con{S.Entry.val{+x}, rest}: Gc.And(Gc.And({Fs.Val.fits(x) == True{} : Bool}, {Gd.Good(x) == True{} : Bool}), Entries.ok(rest))
    case Con{_, rest}: Entries.ok(rest)

def Vals.ok(vs: B.Vals()) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{v, rest}: Gc.And({Gd.Good(v) == True{} : Bool}, Vals.ok(rest))

def push.ok(+i: B.Item, g: Gd.Got(), +i1: {Gd.Item.ok(i) == True{} : Bool}, h: Got.ok(g)) -> Got.ok(S.Item.push(i, g)):
  match g h:
    case Some{B.Got{+st, _}} e: K.and.i(Gd.Item.ok(i), Gd.Stack.ok(st), i1, e)
    case None{} _: Unit{}

def kid.ok(vs: B.Vals(), n: Nat, +st: B.Stack(), +rest: B.Cells(), k: Vals.ok(vs), +h: {Gd.Stack.ok(st) == True{} : Bool}) -> Got.ok(B.Got.val(st, rest, List.get(&2, Fl.Val, vs, n))):
  match vs n k:
    case Nil{} _ _: Unit{}
    case Con{+v, _} 0n Tuple{a, _}: K.and.i(Gd.Good(v), Gd.Stack.ok(st), a, h)
    case Con{_, +r} 1n+(+m) Tuple{_, b}: kid.ok(r, m, st, rest, b, h)

def Took.ok(t: Maybe<&2, B.Took>) -> Data:
  match t:
    case Some{B.Took{vs, _, st}}: Gc.And({Gd.Held(vs) == True{} : Bool}, {Gd.Stack.ok(st) == True{} : Bool})
    case None{}: Unit

def take.ok(n: Nat, st: B.Stack(), hl: Bool, +vs: Fl.Val, +hs: List<&2, Nat>, +hv: {Gd.Held(vs) == True{} : Bool}, h: {Gd.Stack.ok(st) == True{} : Bool}) -> Took.ok(B.Stack.take(n, st, hl, vs, hs)):
  match n st hl h:
    case 0n Nil{} _ e: (hv, e)
    case 0n Con{_, _} _ e: (hv, e)
    case 1n+_ Nil{} _ _: Unit{}
    case 1n+(+m) Con{B.Item.val{+v}, +rest} +l +e: take.ok(m, rest, l, Fl.Val.con{v, vs}, hs, K.and.i(Gd.Good(v), Gd.Held(vs), K.and.l(Gd.Good(v), Gd.Stack.ok(rest), e), hv), K.and.r(Gd.Good(v), Gd.Stack.ok(rest), e))
    case 1n+(+m) Con{B.Item.hole{}, +rest} True{} e: take.ok(m, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+m, hs}, hv, e)
    case 1n+_ Con{B.Item.hole{}, _} False{} _: Unit{}
    case 1n+_ Con{B.Item.call{_}, _} _ _: Unit{}

def offer.ok(f: Maybe<&2, Nt.Fn>, +rest: B.Cells(), t: Maybe<&2, B.Took>, h: Took.ok(t)) -> Got.ok(B.Got.offer(f, rest, t)):
  match f t h:
    case Some{_} Some{B.Took{+vs, _, +st}} Tuple{a, b}: K.and.i(Gd.Held(vs), Gd.Stack.ok(st), a, b)
    case Some{_} None{} _: Unit{}
    case None{} Some{B.Took{_, _, _}} _: Unit{}
    case None{} None{} _: Unit{}

def child.push(+bn: B.Names, +kids: B.Vals(), +i: U32, g: Gd.Got(), +k: Vals.ok(kids), h: Got.ok(g)) -> Got.ok(S.Word.push(bn, kids, i, Bl.Tag.child(), g)):
  match g h:
    case Some{B.Got{+st, +rest}} +e: kid.ok(kids, U32.to_nat(i), st, rest, k, e)
    case None{} _: Unit{}

def tag.is(+k: Word(24n)) -> {B.Word.tag(S.Offer.high(k)) == 15n : Nat}:
  %Equal.sym(Word(24n), Word.and(24n, k, Word.zero(24n)), Word.zero(24n), One.zeros(k)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}}}) == 15n : Nat}
  {==}

def offer.push(+bn: B.Names, +kids: B.Vals(), +t: U32, +n: Word(24n), g: Gd.Got(), h: Got.ok(g)) -> Got.ok(S.Word.push(bn, kids, t, S.Offer.high(n), g)):
  match g h:
    case Some{B.Got{+st, +rest}} +e:
      %Equal.sym(Nat, B.Word.tag(S.Offer.high(n)), 15n, tag.is(n)) : Got.ok(B.Word.read(bn, kids, _, B.Word.count(S.Offer.high(n)), t, st, rest))
      offer.ok(B.Names.fn(bn, t), rest, B.Stack.take(B.Word.count(S.Offer.high(n)), st, True{}, Fl.Val.nil{}, Nil{}), take.ok(B.Word.count(S.Offer.high(n)), st, True{}, Fl.Val.nil{}, Nil{}, {==}, e))
    case None{} _: Unit{}

def read.ok(es: List<&2, S.Entry>, +bn: B.Names, +kids: B.Vals(), +g: Gd.Got(), +k: Vals.ok(kids), o: Entries.ok(es), +h: Got.ok(g)) -> Got.ok(S.Entries.read(es, bn, kids, g)):
  match es o:
    case Nil{} _: h
    case Con{S.Entry.val{+x}, +rest} Tuple{Tuple{+f, +a}, b}: read.ok(rest, bn, kids, S.Item.push(B.Item.val{S.Val.sent(x)}, g), k, b, push.ok(B.Item.val{S.Val.sent(x)}, g, sent.good(x, f, a), h))
    case Con{S.Entry.hole{}, +rest} b: read.ok(rest, bn, kids, S.Item.push(B.Item.hole{}, g), k, b, push.ok(B.Item.hole{}, g, {==}, h))
    case Con{S.Entry.child{+i}, +rest} b: read.ok(rest, bn, kids, S.Word.push(bn, kids, i, Bl.Tag.child(), g), k, b, child.push(bn, kids, i, g, k, h))
    case Con{S.Entry.offer{+t, +n}, +rest} b: read.ok(rest, bn, kids, S.Word.push(bn, kids, t, S.Offer.high(n), g), k, b, offer.push(bn, kids, t, n, g, h))

def Is.item(i: B.Item) -> Data:
  match i:
    case B.Item.hole{}: Empty
    case _: Unit

def one.item(i: B.Item, no: Is.item(i), h: {Gd.Stack.ok([i]) == True{} : Bool}) -> {B.Item.is_good(i) == True{} : Bool}:
  match i no h:
    case B.Item.val{+v} _ e: K.and.l(Gd.Good(v), True{}, e)
    case B.Item.hole{} e _: Empty.absurd({False{} == True{} : Bool}, e)
    case B.Item.call{Pa.Offer{_, +vs, _}} _ e: K.and.l(Gd.Held(vs), True{}, e)

# FACT: when good entries leave one value or one call, the law reads the row as this
def item.is(+es: List<&2, S.Entry>, +bn: B.Names, +kids: B.Vals(), +i: B.Item, +no: Is.item(i), +k: Vals.ok(kids), +o: Entries.ok(es), +e: {S.Entries.read(es, bn, kids, Some{B.Got{Nil{}, Nil{}}}) == Some{B.Got{[i], Nil{}}} : Gd.Got()}) -> {S.Entries.item(es, bn, kids) == Some{i} : Maybe<&2, B.Item>}:
  %Equal.sym(Gd.Got(), S.Entries.read(es, bn, kids, Some{B.Got{Nil{}, Nil{}}}), Some{B.Got{[i], Nil{}}}, e) : {B.Got.end(_) == Some{i} : Maybe<&2, B.Item>}
  +g = {one.item(i, no, (%e : Got.ok(_); read.ok(es, bn, kids, Some{B.Got{Nil{}, Nil{}}}, k, o, {==}))) : {B.Item.is_good(i) == True{} : Bool}}
  %Equal.sym(Bool, B.Item.is_good(i), True{}, g) : {Bool.pick(Maybe<&2, B.Item>, _, Some{i}, None{}) == Some{i} : Maybe<&2, B.Item>}
  {==}

# the entries that the writer got are good (S.Entries.at). fit: what block.fits says
def ok.of(es: List<&2, S.Entry>, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Nat, s: Nat, h: S.Entries.at(es, m, new, old, z, s), fit: Fs.Entries.fit(es)) -> Entries.ok(es):
  match es s h fit:
    case Nil{} _ _ _: Unit{}
    case Con{S.Entry.val{+x}, +rest} 2n+(+t) Tuple{Tuple{Tuple{a, _}, _}, more} Tuple{Tuple{f, _}, after}: ((f, a), ok.of(rest, m, new, old, z, t, more, after))
    case Con{S.Entry.hole{}, +rest} 2n+(+t) Tuple{_, more} after: ok.of(rest, m, new, old, z, t, more, after)
    case Con{S.Entry.child{_}, +rest} 2n+(+t) Tuple{_, more} after: ok.of(rest, m, new, old, z, t, more, after)
    case Con{S.Entry.offer{_, _}, +rest} 2n+(+t) Tuple{_, more} after: ok.of(rest, m, new, old, z, t, more, after)
    case Con{+e, +rest} 0n h1 _: Empty.absurd(Entries.ok(Con{e, rest}), h1)
    case Con{+e, +rest} 1n h1 _: Empty.absurd(Entries.ok(Con{e, rest}), h1)

# FACT: so a row that the writer gave, for entries that leave one value or one call, means this one
def given(+es: List<&2, S.Entry>, +bn: B.Names, +kids: B.Vals(), +i: B.Item, +no: Is.item(i), +k: Vals.ok(kids), +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Nat, +s: Nat, +at: S.Entries.at(es, m, new, old, z, s), +fit: Fs.Entries.fit(es),
  +e: {S.Entries.read(es, bn, kids, Some{B.Got{Nil{}, Nil{}}}) == Some{B.Got{[i], Nil{}}} : Gd.Got()}) -> {S.Entries.item(es, bn, kids) == Some{i} : Maybe<&2, B.Item>}:
  item.is(es, bn, kids, i, no, k, ok.of(es, m, new, old, z, s, at, fit), e)

# roles: a row that the writer gave has only values that fit
# ================================================================
#
# The words of the row (T.Rowed) never have the tag of such a value. So what they leave has none, and the entries leave the same.
# A child of the row can have one; so the entries are read with other children, which have none.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./block_spec.bend as S
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Book/impl.bend as Bk
import ../../../Pair/partner.bend as Pa
import ./block_mean.bend as Me
import ./block_state.bend as T
import ./block_good.bend as Go
import ./block_write.bend as Wr
import ./block_items.bend as I
import ./fits_spec.bend as Fs
import ./fits_laws.bend as Lw

# No such value
# -------------

def Clean(v: Fl.Val) -> Bool:
  Fs.Val.is_own(v)

def Item.clean(i: B.Item) -> Bool:
  match i:
    case B.Item.val{v}: Clean(v)
    case B.Item.hole{}: True{}
    case B.Item.call{Pa.Offer{_, vs, _}}: Clean(vs)

def Stack.clean(st: B.Stack()) -> Bool:
  match st:
    case Nil{}: True{}
    case Con{i, rest}: Item.clean(i) && Stack.clean(rest)

def Got.clean(g: Me.Got()) -> Data:
  match g:
    case Some{B.Got{st, _}}: {Stack.clean(st) == True{} : Bool}
    case None{}: Unit

def Kids.clean(vs: B.Vals()) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{v, rest}: Gc.And({Clean(v) == True{} : Bool}, Kids.clean(rest))

def May.clean(v: Maybe<&2, Fl.Val>) -> Data:
  match v:
    case Some{x}: {Clean(x) == True{} : Bool}
    case None{}: Unit

# The words of a row
# ------------------

def val.clean(+st: B.Stack(), +rest: B.Cells(), v: Maybe<&2, Fl.Val>, +h: {Stack.clean(st) == True{} : Bool}, c: May.clean(v)) -> Got.clean(B.Got.val(st, rest, v)):
  match v c:
    case Some{+x} c1: K.and.i(Clean(x), Stack.clean(st), c1, h)
    case None{} _: Unit{}

def lab.clean(x: Maybe<&2, List<&2, Word(8n)>>) -> May.clean(Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.lab{k}, x)):
  match x:
    case Some{_}: {==}
    case None{}: Unit{}

def ctor.clean(x: Maybe<&2, List<&2, Word(8n)>>) -> May.clean(Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.ctor{k, Fl.Val.nil{}}, x)):
  match x:
    case Some{_}: {==}
    case None{}: Unit{}

def bits.clean(b: Bool, +m: Nat, u: U32) -> May.clean(Bool.pick(Maybe<&2, Fl.Val>, b, Some{B.Val.bits(m, u)}, None{})):
  match b u:
    case True{} U32{_}: {==}
    case False{} _: Unit{}

def Tag.ok(+tag: Nat) -> Data:
  {Bool.not(Nat.is_eq(tag, 16n)) && (Bool.not(Nat.is_eq(tag, 14n)) && Bool.not(Nat.is_eq(tag, 10n)) && Bool.not(Nat.is_eq(tag, 11n))) == True{} : Bool}

def scalar.clean(+bn: B.Names, tag: Nat, n: Nat, +lo: U32, no: Tag.ok(tag)) -> May.clean(B.Scalar.value(bn, tag, n, lo)):
  match tag n no:
    case 0n 0n _: lab.clean(B.Names.label(bn, lo))
    case 0n 1n+_ _: Unit{}
    case 1n 0n _: {==}
    case 1n 1n+_ _: Unit{}
    case 2n 0n _: {==}
    case 2n 1n+_ _: Unit{}
    case 3n _ _: Unit{}
    case 4n _ _: Unit{}
    case 5n _ _: Unit{}
    case 6n 0n _: ctor.clean(B.Names.label(bn, lo))
    case 6n 1n+_ _: Unit{}
    case 7n 0n _: {==}
    case 7n 1n+_ _: Unit{}
    case 8n 0n _: {==}
    case 8n 1n+_ _: Unit{}
    case 9n +m _: bits.clean(Nat.is_le(m, 32n), m, lo)
    case 10n +m e: K.ff(May.clean(B.Scalar.value(bn, 10n, m, lo)), e)
    case 11n +m e: K.ff(May.clean(B.Scalar.value(bn, 11n, m, lo)), e)
    case 12n 0n _: {==}
    case 12n 1n+_ _: Unit{}
    case 13n _ _: Unit{}
    case 14n +m e: K.ff(May.clean(B.Scalar.value(bn, 14n, m, lo)), e)
    case 15n _ _: Unit{}
    case 16n _ _: Unit{}
    case 17n _ _: Unit{}
    case 18n _ _: Unit{}
    case 19n+_ _ _: Unit{}

def Took.clean(t: Maybe<&2, B.Took>) -> Data:
  match t:
    case Some{B.Took{vs, _, st}}: Gc.And({Clean(vs) == True{} : Bool}, {Stack.clean(st) == True{} : Bool})
    case None{}: Unit

def take.clean(n: Nat, st: B.Stack(), hl: Bool, +vs: Fl.Val, +hs: List<&2, Nat>, +hv: {Clean(vs) == True{} : Bool}, h: {Stack.clean(st) == True{} : Bool}) -> Took.clean(B.Stack.take(n, st, hl, vs, hs)):
  match n st hl h:
    case 0n Nil{} _ e: (hv, e)
    case 0n Con{_, _} _ e: (hv, e)
    case 1n+_ Nil{} _ _: Unit{}
    case 1n+(+m) Con{B.Item.val{+v}, +rest} +l +e: take.clean(m, rest, l, Fl.Val.con{v, vs}, hs, K.and.i(Clean(v), Clean(vs), K.and.l(Clean(v), Stack.clean(rest), e), hv), K.and.r(Clean(v), Stack.clean(rest), e))
    case 1n+(+m) Con{B.Item.hole{}, +rest} True{} e: take.clean(m, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+m, hs}, hv, e)
    case 1n+_ Con{B.Item.hole{}, _} False{} _: Unit{}
    case 1n+_ Con{B.Item.call{_}, _} _ _: Unit{}

def ctor.with(f: Maybe<&2, List<&2, Word(8n)>>, +rest: B.Cells(), t: Maybe<&2, B.Took>, h: Took.clean(t)) -> Got.clean(B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.ctor{k, vs}, f), t)):
  match f t h:
    case Some{_} Some{B.Took{+vs, _, +st}} Tuple{a, b}: K.and.i(Clean(vs), Stack.clean(st), a, b)
    case None{} Some{B.Took{_, _, _}} _: Unit{}
    case _ None{} _: Unit{}

def two.clean(a: Bool, b: Bool, s: Bool, h: {b && (a && s) == True{} : Bool}) -> {(a && b) && s == True{} : Bool}:
  match a b s h:
    case True{} True{} True{} _: {==}
    case True{} True{} False{} e: e
    case True{} False{} _ e: K.ff({False{} == True{} : Bool}, e)
    case False{} True{} _ e: e
    case False{} False{} _ e: e

def pair.with(+q: Bk.Quan, +rest: B.Cells(), st: B.Stack(), h: {Stack.clean(st) == True{} : Bool}) -> Got.clean(B.Got.with(rest, vs => B.Pair.made(q, vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))):
  match st h:
    case Con{B.Item.val{+b}, Con{B.Item.val{+a}, +s}} e: two.clean(Clean(a), Clean(b), Stack.clean(s), e)
    case Con{B.Item.val{_}, Con{B.Item.hole{}, _}} _: Unit{}
    case Con{B.Item.val{_}, Con{B.Item.call{_}, _}} _: Unit{}
    case Con{B.Item.val{_}, Nil{}} _: Unit{}
    case Con{B.Item.hole{}, _} _: Unit{}
    case Con{B.Item.call{_}, _} _: Unit{}
    case Nil{} _: Unit{}

def list.with(+rest: B.Cells(), st: B.Stack(), h: {Stack.clean(st) == True{} : Bool}) -> Got.clean(B.Got.with(rest, vs => B.List.made(vs), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))):
  match st h:
    case Con{B.Item.val{+b}, Con{B.Item.val{+a}, +s}} e: two.clean(Clean(a), Clean(b), Stack.clean(s), e)
    case Con{B.Item.val{_}, Con{B.Item.hole{}, _}} _: Unit{}
    case Con{B.Item.val{_}, Con{B.Item.call{_}, _}} _: Unit{}
    case Con{B.Item.val{_}, Nil{}} _: Unit{}
    case Con{B.Item.hole{}, _} _: Unit{}
    case Con{B.Item.call{_}, _} _: Unit{}
    case Nil{} _: Unit{}

def offer.with(f: Maybe<&2, Nt.Fn>, +rest: B.Cells(), t: Maybe<&2, B.Took>, h: Took.clean(t)) -> Got.clean(B.Got.offer(f, rest, t)):
  match f t h:
    case Some{_} Some{B.Took{+vs, _, +st}} Tuple{a, b}: K.and.i(Clean(vs), Stack.clean(st), a, b)
    case Some{_} None{} _: Unit{}
    case None{} Some{B.Took{_, _, _}} _: Unit{}
    case None{} None{} _: Unit{}

def kid.clean(vs: B.Vals(), n: Nat, k: Kids.clean(vs)) -> May.clean(List.get(&2, Fl.Val, vs, n)):
  match vs n k:
    case Nil{} _ _: Unit{}
    case Con{_, _} 0n Tuple{a, _}: a
    case Con{_, +r} 1n+(+m) Tuple{_, b}: kid.clean(r, m, b)

def read.clean(+bn: B.Names, +kids: B.Vals(), tag: Nat, n: Nat, +lo: U32, +st: B.Stack(), +rest: B.Cells(), +k: Kids.clean(kids), +h: {Stack.clean(st) == True{} : Bool}, no: Tag.ok(tag)) -> Got.clean(B.Word.read(bn, kids, tag, n, lo, st, rest)):
  match tag n no:
    case 3n 0n _: pair.with(Bk.Quan.Q0{}, rest, st, h)
    case 4n 0n _: pair.with(Bk.Quan.Q1{}, rest, st, h)
    case 5n 0n _: pair.with(Bk.Quan.Q2{}, rest, st, h)
    case 6n 1n+(+m) _: ctor.with(B.Names.label(bn, lo), rest, B.Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}), take.clean(1n+m, st, False{}, Fl.Val.nil{}, Nil{}, {==}, h))
    case 10n +m e: K.ff(Got.clean(B.Word.read(bn, kids, 10n, m, lo, st, rest)), e)
    case 11n +m e: K.ff(Got.clean(B.Word.read(bn, kids, 11n, m, lo, st, rest)), e)
    case 13n 0n _: list.with(rest, st, h)
    case 15n +m _: offer.with(B.Names.fn(bn, lo), rest, B.Stack.take(m, st, True{}, Fl.Val.nil{}, Nil{}), take.clean(m, st, True{}, Fl.Val.nil{}, Nil{}, {==}, h))
    case 17n 0n _: val.clean(st, rest, List.get(&2, Fl.Val, kids, U32.to_nat(lo)), h, kid.clean(kids, U32.to_nat(lo), k))
    case 18n 0n _: h
    case 16n +m e: K.ff(Got.clean(B.Word.read(bn, kids, 16n, m, lo, st, rest)), e)
    case 14n +m e: K.ff(Got.clean(B.Word.read(bn, kids, 14n, m, lo, st, rest)), e)
    case 0n +m _: val.clean(st, rest, B.Scalar.value(bn, 0n, m, lo), h, scalar.clean(bn, 0n, m, lo, {==}))
    case 1n +m _: val.clean(st, rest, B.Scalar.value(bn, 1n, m, lo), h, scalar.clean(bn, 1n, m, lo, {==}))
    case 2n +m _: val.clean(st, rest, B.Scalar.value(bn, 2n, m, lo), h, scalar.clean(bn, 2n, m, lo, {==}))
    case 3n 1n+(+m) _: val.clean(st, rest, B.Scalar.value(bn, 3n, 1n+m, lo), h, scalar.clean(bn, 3n, 1n+m, lo, {==}))
    case 4n 1n+(+m) _: val.clean(st, rest, B.Scalar.value(bn, 4n, 1n+m, lo), h, scalar.clean(bn, 4n, 1n+m, lo, {==}))
    case 5n 1n+(+m) _: val.clean(st, rest, B.Scalar.value(bn, 5n, 1n+m, lo), h, scalar.clean(bn, 5n, 1n+m, lo, {==}))
    case 6n 0n _: val.clean(st, rest, B.Scalar.value(bn, 6n, 0n, lo), h, scalar.clean(bn, 6n, 0n, lo, {==}))
    case 7n +m _: val.clean(st, rest, B.Scalar.value(bn, 7n, m, lo), h, scalar.clean(bn, 7n, m, lo, {==}))
    case 8n +m _: val.clean(st, rest, B.Scalar.value(bn, 8n, m, lo), h, scalar.clean(bn, 8n, m, lo, {==}))
    case 9n +m _: val.clean(st, rest, B.Scalar.value(bn, 9n, m, lo), h, scalar.clean(bn, 9n, m, lo, {==}))
    case 12n +m _: val.clean(st, rest, B.Scalar.value(bn, 12n, m, lo), h, scalar.clean(bn, 12n, m, lo, {==}))
    case 13n 1n+(+m) _: val.clean(st, rest, B.Scalar.value(bn, 13n, 1n+m, lo), h, scalar.clean(bn, 13n, 1n+m, lo, {==}))
    case 17n 1n+(+m) _: val.clean(st, rest, B.Scalar.value(bn, 17n, 1n+m, lo), h, scalar.clean(bn, 17n, 1n+m, lo, {==}))
    case 18n 1n+(+m) _: val.clean(st, rest, B.Scalar.value(bn, 18n, 1n+m, lo), h, scalar.clean(bn, 18n, 1n+m, lo, {==}))
    case 19n+(+t) +m _: val.clean(st, rest, B.Scalar.value(bn, 19n+t, m, lo), h, scalar.clean(bn, 19n+t, m, lo, {==}))

def push.clean(+bn: B.Names, +kids: B.Vals(), c: B.Cell, g: Me.Got(), +k: Kids.clean(kids), h: Got.clean(g), no: {Me.Cell.is_plain(c) == True{} : Bool}) -> Got.clean(Me.Push(bn, kids, c, g)):
  match c g h no:
    case B.Cell{+lo, +hi} Some{B.Got{+st, +rest}} e n1: read.clean(bn, kids, B.Word.tag(hi), B.Word.count(hi), lo, st, rest, k, e, n1)
    case B.Cell{_, _} None{} _ _: Unit{}

# FACT: a row of plain words leaves no such value
def runs.clean(cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), +g: Me.Got(), +k: Kids.clean(kids), h: Got.clean(g), no: Me.Plain(cs)) -> Got.clean(Me.Runs(cs, bn, kids, g)):
  match cs no:
    case Nil{} _: h
    case Con{+c, +rest} Tuple{a, b}: runs.clean(rest, bn, kids, Me.Push(bn, kids, c, g), k, push.clean(bn, kids, c, g, k, h, a), b)

# The entries
# -----------

# it leaves something, with no such value
def Got.yes(g: Me.Got()) -> Data:
  match g:
    case Some{B.Got{st, _}}: {Stack.clean(st) == True{} : Bool}
    case None{}: Empty

def Took.yes(t: Maybe<&2, B.Took>) -> Data:
  match t:
    case Some{B.Took{vs, _, st}}: Gc.And({Clean(vs) == True{} : Bool}, {Stack.clean(st) == True{} : Bool})
    case None{}: Empty

def Both(+vs: Fl.Val, +st: B.Stack()) -> Data:
  Gc.And({Clean(vs) == True{} : Bool}, {Stack.clean(st) == True{} : Bool})

def back.val(+v: Fl.Val, +vs: Fl.Val, +rest: B.Stack(), h: Both(Fl.Val.con{v, vs}, rest)) -> Both(vs, Con{B.Item.val{v}, rest}):
  (+a, b) = h
  (K.and.r(Clean(v), Clean(vs), a), K.and.i(Clean(v), Stack.clean(rest), K.and.l(Clean(v), Clean(vs), a), b))

def take.back(n: Nat, st: B.Stack(), hl: Bool, +vs: Fl.Val, +hs: List<&2, Nat>, h: Took.yes(B.Stack.take(n, st, hl, vs, hs))) -> Both(vs, st):
  match n st hl h:
    case 0n Nil{} _ e: e
    case 0n Con{_, _} _ e: e
    case 1n+_ Nil{} _ e: Empty.absurd(Both(vs, Nil{}), e)
    case 1n+(+m) Con{B.Item.val{+v}, +rest} +l e: back.val(v, vs, rest, take.back(m, rest, l, Fl.Val.con{v, vs}, hs, e))
    case 1n+(+m) Con{B.Item.hole{}, +rest} True{} e: take.back(m, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+m, hs}, e)
    case 1n+_ Con{B.Item.hole{}, +rest} False{} e: Empty.absurd(Both(vs, Con{B.Item.hole{}, rest}), e)
    case 1n+_ Con{B.Item.call{+t}, +rest} _ e: Empty.absurd(Both(vs, Con{B.Item.call{t}, rest}), e)

def offer.yes(f: Maybe<&2, Nt.Fn>, +rest: B.Cells(), t: Maybe<&2, B.Took>, h: Got.yes(B.Got.offer(f, rest, t))) -> Took.yes(t):
  match f t h:
    case Some{_} Some{B.Took{+vs, _, +st}} +e: (K.and.l(Clean(vs), Stack.clean(st), e), K.and.r(Clean(vs), Stack.clean(st), e))
    case Some{_} None{} e: e
    case None{} Some{B.Took{+vs, +hs, +st}} e: Empty.absurd(Took.yes(Some{B.Took{vs, hs, st}}), e)
    case None{} None{} e: e

def push.yes(+i: B.Item, g: Me.Got(), h: Got.yes(S.Item.push(i, g))) -> Gc.And({Item.clean(i) == True{} : Bool}, Got.yes(g)):
  match g h:
    case Some{B.Got{+st, _}} +e: (K.and.l(Item.clean(i), Stack.clean(st), e), K.and.r(Item.clean(i), Stack.clean(st), e))
    case None{} e: Empty.absurd(Gc.And({Item.clean(i) == True{} : Bool}, Empty), e)

def val.yes(v: Maybe<&2, Fl.Val>, +st: B.Stack(), +rest: B.Cells(), h: Got.yes(B.Got.val(st, rest, v))) -> {Stack.clean(st) == True{} : Bool}:
  match v h:
    case Some{+x} e: K.and.r(Clean(x), Stack.clean(st), e)
    case None{} e: Empty.absurd({Stack.clean(st) == True{} : Bool}, e)

def child.yes(+bn: B.Names, +kids: B.Vals(), +i: U32, g: Me.Got(), h: Got.yes(S.Word.push(bn, kids, i, Bl.Tag.child(), g))) -> Got.yes(g):
  match g h:
    case Some{B.Got{+st, +rest}} e: val.yes(List.get(&2, Fl.Val, kids, U32.to_nat(i)), st, rest, e)
    case None{} e: e

def offer.back(+bn: B.Names, +kids: B.Vals(), +t: U32, +n: Word(24n), g: Me.Got(), h: Got.yes(S.Word.push(bn, kids, t, S.Offer.high(n), g))) -> Got.yes(g):
  match g h:
    case Some{B.Got{+st, +rest}} e:
      +c = B.Word.count(S.Offer.high(n))
      K.p2.snd({Clean(Fl.Val.nil{}) == True{} : Bool}, {Stack.clean(st) == True{} : Bool}, take.back(c, st, True{}, Fl.Val.nil{}, Nil{},
        offer.yes(B.Names.fn(bn, t), rest, B.Stack.take(c, st, True{}, Fl.Val.nil{}, Nil{}), (%Go.tag.is(n) : Got.yes(B.Word.read(bn, kids, _, c, t, st, rest)); e))))
    case None{} e: e

# a value without one, as a row has it, has none at the end of a list
def tail.of(b: Fl.Val, h: {Clean(S.Tail.sent(b)) == True{} : Bool}) -> {Fs.Tail.fits(b) == True{} : Bool}:
  match b h:
    case Fl.Val.con{+a, +c} e: tail.of(c, K.and.r(Clean(a), Clean(S.Tail.sent(c)), e))
    case Fl.Val.odd{_} e: e
    case Fl.Val.nil{} _: {==}
    case Fl.Val.lab{_} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.ctor{_, _} _: {==}
    case Fl.Val.nat{_} _: {==}
    case Fl.Val.u32{_} _: {==}
    case Fl.Val.word{_, _} _: {==}
    case Fl.Val.fun{_, _} _: {==}
    case Fl.Val.exp{_, _} _: {==}

def con.of(b: Fl.Val, +a: Fl.Val, h: {Clean(S.Val.sent(Fl.Val.con{a, b})) == True{} : Bool}) -> {Fs.Tail.fits(b) == True{} : Bool}:
  match b h:
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+c, +d} e: tail.of(Fl.Val.con{c, d}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.con{c, d})), e))
    case Fl.Val.odd{+k} e: tail.of(Fl.Val.odd{k}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.odd{k})), e))
    case Fl.Val.lab{_} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.ctor{_, _} _: {==}
    case Fl.Val.nat{_} _: {==}
    case Fl.Val.u32{_} _: {==}
    case Fl.Val.word{_, _} _: {==}
    case Fl.Val.fun{_, _} _: {==}
    case Fl.Val.exp{_, _} _: {==}

def fits.of(x: Fl.Val, h: {Clean(S.Val.sent(x)) == True{} : Bool}) -> {Fs.Val.fits(x) == True{} : Bool}:
  match x h:
    case Fl.Val.con{+a, +b} e: con.of(b, a, e)
    case Fl.Val.nil{} _: {==}
    case Fl.Val.odd{_} _: {==}
    case Fl.Val.lab{_} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.ctor{_, _} _: {==}
    case Fl.Val.nat{_} _: {==}
    case Fl.Val.u32{_} _: {==}
    case Fl.Val.word{_, _} _: {==}
    case Fl.Val.fun{_, _} _: {==}
    case Fl.Val.exp{_, _} _: {==}

def tail.own(b: Fl.Val, h: {Clean(S.Tail.sent(b)) == True{} : Bool}) -> {Clean(b) == True{} : Bool}:
  match b h:
    case Fl.Val.con{+a, +c} +e: K.and.i(Clean(a), Clean(c), K.and.l(Clean(a), Clean(S.Tail.sent(c)), e), tail.own(c, K.and.r(Clean(a), Clean(S.Tail.sent(c)), e)))
    case Fl.Val.odd{_} e: e
    case Fl.Val.fun{_, _} e: e
    case Fl.Val.exp{_, _} e: e
    case Fl.Val.nil{} _: {==}
    case Fl.Val.lab{_} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{+q, +a, +c} e: K.and.l(Clean(Fl.Val.tup{q, a, c}), True{}, e)
    case Fl.Val.ctor{+k, +vs} e: K.and.l(Clean(Fl.Val.ctor{k, vs}), True{}, e)
    case Fl.Val.nat{_} _: {==}
    case Fl.Val.u32{_} _: {==}
    case Fl.Val.word{_, _} _: {==}

def con.own(b: Fl.Val, +a: Fl.Val, +h: {Clean(S.Val.sent(Fl.Val.con{a, b})) == True{} : Bool}) -> {Clean(Fl.Val.con{a, b}) == True{} : Bool}:
  match b h:
    case Fl.Val.nil{} e: K.and.i(Clean(a), True{}, e, {==})
    case Fl.Val.con{+c, +d} +e: K.and.i(Clean(a), Clean(Fl.Val.con{c, d}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.con{c, d})), e), tail.own(Fl.Val.con{c, d}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.con{c, d})), e)))
    case Fl.Val.odd{+k} +e: K.and.i(Clean(a), Clean(Fl.Val.odd{k}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.odd{k})), e), tail.own(Fl.Val.odd{k}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.odd{k})), e)))
    case Fl.Val.lab{+k} +e: K.and.i(Clean(a), Clean(Fl.Val.lab{k}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.lab{k})), e), tail.own(Fl.Val.lab{k}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.lab{k})), e)))
    case Fl.Val.rfl{} +e: K.and.i(Clean(a), Clean(Fl.Val.rfl{}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.rfl{})), e), tail.own(Fl.Val.rfl{}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.rfl{})), e)))
    case Fl.Val.opq{} +e: K.and.i(Clean(a), Clean(Fl.Val.opq{}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.opq{})), e), tail.own(Fl.Val.opq{}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.opq{})), e)))
    case Fl.Val.tup{+q, +c, +d} +e: K.and.i(Clean(a), Clean(Fl.Val.tup{q, c, d}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.tup{q, c, d})), e), tail.own(Fl.Val.tup{q, c, d}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.tup{q, c, d})), e)))
    case Fl.Val.ctor{+k, +vs} +e: K.and.i(Clean(a), Clean(Fl.Val.ctor{k, vs}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.ctor{k, vs})), e), tail.own(Fl.Val.ctor{k, vs}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.ctor{k, vs})), e)))
    case Fl.Val.nat{+n} +e: K.and.i(Clean(a), Clean(Fl.Val.nat{n}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.nat{n})), e), tail.own(Fl.Val.nat{n}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.nat{n})), e)))
    case Fl.Val.u32{+u} +e: K.and.i(Clean(a), Clean(Fl.Val.u32{u}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.u32{u})), e), tail.own(Fl.Val.u32{u}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.u32{u})), e)))
    case Fl.Val.word{+n, +w} +e: K.and.i(Clean(a), Clean(Fl.Val.word{n, w}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.word{n, w})), e), tail.own(Fl.Val.word{n, w}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.word{n, w})), e)))
    case Fl.Val.fun{+f, +vs} +e: K.and.i(Clean(a), Clean(Fl.Val.fun{f, vs}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.fun{f, vs})), e), tail.own(Fl.Val.fun{f, vs}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.fun{f, vs})), e)))
    case Fl.Val.exp{+f, +vs} +e: K.and.i(Clean(a), Clean(Fl.Val.exp{f, vs}), K.and.l(Clean(a), Clean(S.Tail.sent(Fl.Val.exp{f, vs})), e), tail.own(Fl.Val.exp{f, vs}, K.and.r(Clean(a), Clean(S.Tail.sent(Fl.Val.exp{f, vs})), e)))

def own.of(x: Fl.Val, h: {Clean(S.Val.sent(x)) == True{} : Bool}) -> {Clean(x) == True{} : Bool}:
  match x h:
    case Fl.Val.con{+a, +b} +e: con.own(b, a, e)
    case Fl.Val.nil{} e: e
    case Fl.Val.odd{_} e: e
    case Fl.Val.lab{_} e: e
    case Fl.Val.rfl{} e: e
    case Fl.Val.opq{} e: e
    case Fl.Val.tup{_, _, _} e: e
    case Fl.Val.ctor{_, _} e: e
    case Fl.Val.nat{_} e: e
    case Fl.Val.u32{_} e: e
    case Fl.Val.word{_, _} e: e
    case Fl.Val.fun{_, _} e: e
    case Fl.Val.exp{_, _} e: e

def And.val(+x: Fl.Val, +rest: List<&2, S.Entry>, +g: Me.Got(), h: Gc.And(Got.yes(S.Item.push(B.Item.val{S.Val.sent(x)}, g)), Fs.Entries.fit(rest))) -> Gc.And(Got.yes(g), Gc.And(Gc.And({Fs.Val.fits(x) == True{} : Bool}, {Fs.Val.is_own(x) == True{} : Bool}), Fs.Entries.fit(rest))):
  match h:
    case Tuple{+a, b}:
      +y = push.yes(B.Item.val{S.Val.sent(x)}, g, a)
      +c = {K.p2.fst({Clean(S.Val.sent(x)) == True{} : Bool}, Got.yes(g), y) : {Clean(S.Val.sent(x)) == True{} : Bool}}
      (K.p2.snd({Clean(S.Val.sent(x)) == True{} : Bool}, Got.yes(g), y), ((fits.of(x, c), own.of(x, c)), b))

def And.map(-A: Data, -A2: Data, -B: Data, f: A -> A2, h: Gc.And(A, B)) -> Gc.And(A2, B):
  match h:
    case Tuple{a, b}: (f(a), b)

# FACT: entries that leave something without such a value have none
def entries.back(es: List<&2, S.Entry>, +bn: B.Names, +kids: B.Vals(), +g: Me.Got(), h: Got.yes(S.Entries.read(es, bn, kids, g))) -> Gc.And(Got.yes(g), Fs.Entries.fit(es)):
  match es h:
    case Nil{} e: (e, Unit{})
    case Con{S.Entry.val{+x}, +rest} e: And.val(x, rest, g, entries.back(rest, bn, kids, S.Item.push(B.Item.val{S.Val.sent(x)}, g), e))
    case Con{S.Entry.hole{}, +rest} e: And.map(Got.yes(S.Item.push(B.Item.hole{}, g)), Got.yes(g), Fs.Entries.fit(rest), a => K.p2.snd({Item.clean(B.Item.hole{}) == True{} : Bool}, Got.yes(g), push.yes(B.Item.hole{}, g, a)), entries.back(rest, bn, kids, S.Item.push(B.Item.hole{}, g), e))
    case Con{S.Entry.child{+i}, +rest} e: And.map(Got.yes(S.Word.push(bn, kids, i, Bl.Tag.child(), g)), Got.yes(g), Fs.Entries.fit(rest), a => child.yes(bn, kids, i, g, a), entries.back(rest, bn, kids, S.Word.push(bn, kids, i, Bl.Tag.child(), g), e))
    case Con{S.Entry.offer{+t, +n}, +rest} e: And.map(Got.yes(S.Word.push(bn, kids, t, S.Offer.high(n), g)), Got.yes(g), Fs.Entries.fit(rest), a => offer.back(bn, kids, t, n, g, a), entries.back(rest, bn, kids, S.Word.push(bn, kids, t, S.Offer.high(n), g), e))

# Other children
# --------------

# as many as vs, with nothing in them
def Blank(vs: B.Vals()) -> B.Vals():
  match vs:
    case Nil{}: Nil{}
    case Con{_, rest}: Con{Fl.Val.opq{}, Blank(rest)}

def blank.clean(vs: B.Vals()) -> Kids.clean(Blank(vs)):
  match vs:
    case Nil{}: Unit{}
    case Con{_, +rest}: ({==}, blank.clean(rest))

def Item.like(i: B.Item, j: B.Item) -> Data:
  match i j:
    case B.Item.val{_} B.Item.val{_}: Unit
    case B.Item.hole{} B.Item.hole{}: Unit
    case B.Item.call{_} B.Item.call{_}: Unit
    case _ _: Empty

def Stack.like(st: B.Stack(), su: B.Stack()) -> Data:
  match st su:
    case Nil{} Nil{}: Unit
    case Con{i, rest} Con{j, more}: Gc.And(Item.like(i, j), Stack.like(rest, more))
    case _ _: Empty

# when g leaves something, k leaves as many things of the same kinds
def Got.like(g: Me.Got(), k: Me.Got()) -> Data:
  match g k:
    case Some{B.Got{st, _}} Some{B.Got{su, _}}: Stack.like(st, su)
    case Some{_} None{}: Empty
    case None{} _: Unit

def Took.like(t: Maybe<&2, B.Took>, u: Maybe<&2, B.Took>) -> Data:
  match t u:
    case Some{B.Took{_, _, st}} Some{B.Took{_, _, su}}: Stack.like(st, su)
    case Some{_} None{}: Empty
    case None{} _: Unit

def take.like(n: Nat, st: B.Stack(), su: B.Stack(), hl: Bool, +vs: Fl.Val, +ws: Fl.Val, +hs: List<&2, Nat>, h: Stack.like(st, su)) -> Took.like(B.Stack.take(n, st, hl, vs, hs), B.Stack.take(n, su, hl, ws, hs)):
  match n st su hl h:
    case 0n Nil{} Nil{} _ _: Unit{}
    case 0n Con{_, _} Con{_, _} _ e: e
    case 0n Nil{} Con{_, _} _ e: e
    case 0n Con{_, _} Nil{} _ e: e
    case 1n+_ Nil{} _ _ _: Unit{}
    case 1n+(+m) Con{B.Item.val{+v}, +rest} Con{B.Item.val{+w}, +more} +l Tuple{_, e}: take.like(m, rest, more, l, Fl.Val.con{v, vs}, Fl.Val.con{w, ws}, hs, e)
    case 1n+(+m) Con{B.Item.hole{}, +rest} Con{B.Item.hole{}, +more} True{} Tuple{_, e}: take.like(m, rest, more, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}, Con{1n+m, hs}, e)
    case 1n+_ Con{B.Item.hole{}, _} _ False{} _: Unit{}
    case 1n+_ Con{B.Item.call{_}, _} _ _ _: Unit{}
    case 1n+(+m) Con{B.Item.val{+v}, +rest} Con{B.Item.hole{}, +more} +l Tuple{e, _}: Empty.absurd(Took.like(B.Stack.take(m, rest, l, Fl.Val.con{v, vs}, hs), B.Stack.take(1n+m, Con{B.Item.hole{}, more}, l, ws, hs)), e)
    case 1n+(+m) Con{B.Item.val{+v}, +rest} Con{B.Item.call{+t}, +more} +l Tuple{e, _}: Empty.absurd(Took.like(B.Stack.take(m, rest, l, Fl.Val.con{v, vs}, hs), None{}), e)
    case 1n+(+m) Con{B.Item.val{+v}, +rest} Nil{} +l e: Empty.absurd(Took.like(B.Stack.take(m, rest, l, Fl.Val.con{v, vs}, hs), None{}), e)
    case 1n+(+m) Con{B.Item.hole{}, +rest} Con{B.Item.val{+w}, +more} True{} Tuple{e, _}: Empty.absurd(Took.like(B.Stack.take(m, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+m, hs}), B.Stack.take(m, more, True{}, Fl.Val.con{w, ws}, hs)), e)
    case 1n+(+m) Con{B.Item.hole{}, +rest} Con{B.Item.call{+t}, +more} True{} Tuple{e, _}: Empty.absurd(Took.like(B.Stack.take(m, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+m, hs}), None{}), e)
    case 1n+(+m) Con{B.Item.hole{}, +rest} Nil{} True{} e: Empty.absurd(Took.like(B.Stack.take(m, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+m, hs}), None{}), e)

def item.own(i: B.Item) -> Item.like(i, i):
  match i:
    case B.Item.val{_}: Unit{}
    case B.Item.hole{}: Unit{}
    case B.Item.call{_}: Unit{}

def push.like(+i: B.Item, g: Me.Got(), k: Me.Got(), h: Got.like(g, k)) -> Got.like(S.Item.push(i, g), S.Item.push(i, k)):
  match g k h:
    case Some{B.Got{_, _}} Some{B.Got{_, _}} e: (item.own(i), e)
    case Some{B.Got{_, _}} None{} e: e
    case None{} _ _: Unit{}

def kid.like(vs: B.Vals(), n: Nat, +st: B.Stack(), +su: B.Stack(), +rest: B.Cells(), +more: B.Cells(), h: Stack.like(st, su)) -> Got.like(B.Got.val(st, rest, List.get(&2, Fl.Val, vs, n)), B.Got.val(su, more, List.get(&2, Fl.Val, Blank(vs), n))):
  match vs n:
    case Nil{} _: Unit{}
    case Con{_, _} 0n: (Unit{}, h)
    case Con{_, +r} 1n+(+m): kid.like(r, m, st, su, rest, more, h)

def child.like(+bn: B.Names, +kids: B.Vals(), +i: U32, g: Me.Got(), k: Me.Got(), h: Got.like(g, k)) -> Got.like(S.Word.push(bn, kids, i, Bl.Tag.child(), g), S.Word.push(bn, Blank(kids), i, Bl.Tag.child(), k)):
  match g k h:
    case Some{B.Got{+st, +rest}} Some{B.Got{+su, +more}} e: kid.like(kids, U32.to_nat(i), st, su, rest, more, e)
    case Some{B.Got{+st, +rest}} None{} e: Empty.absurd(Got.like(B.Word.read(bn, kids, 17n, 0n, i, st, rest), None{}), e)
    case None{} _ _: Unit{}

def got.offer(f: Maybe<&2, Nt.Fn>, +rest: B.Cells(), +more: B.Cells(), t: Maybe<&2, B.Took>, u: Maybe<&2, B.Took>, h: Took.like(t, u)) -> Got.like(B.Got.offer(f, rest, t), B.Got.offer(f, more, u)):
  match f t u h:
    case Some{_} Some{B.Took{_, _, _}} Some{B.Took{_, _, _}} e: (Unit{}, e)
    case Some{_} Some{B.Took{_, _, _}} None{} e: e
    case Some{_} None{} _ _: Unit{}
    case None{} Some{B.Took{_, _, _}} _ _: Unit{}
    case None{} None{} _ _: Unit{}

def offer.like(+bn: B.Names, +kids: B.Vals(), +t: U32, +n: Word(24n), g: Me.Got(), k: Me.Got(), h: Got.like(g, k)) -> Got.like(S.Word.push(bn, kids, t, S.Offer.high(n), g), S.Word.push(bn, Blank(kids), t, S.Offer.high(n), k)):
  match g k h:
    case Some{B.Got{+st, +rest}} Some{B.Got{+su, +more}} e:
      +c = B.Word.count(S.Offer.high(n))
      %Equal.sym(Nat, B.Word.tag(S.Offer.high(n)), 15n, Go.tag.is(n)) : Got.like(B.Word.read(bn, kids, _, c, t, st, rest), B.Word.read(bn, Blank(kids), _, c, t, su, more))
      got.offer(B.Names.fn(bn, t), rest, more, B.Stack.take(c, st, True{}, Fl.Val.nil{}, Nil{}), B.Stack.take(c, su, True{}, Fl.Val.nil{}, Nil{}), take.like(c, st, su, True{}, Fl.Val.nil{}, Fl.Val.nil{}, Nil{}, e))
    case Some{B.Got{+st, +rest}} None{} e: Empty.absurd(Got.like(B.Word.read(bn, kids, B.Word.tag(S.Offer.high(n)), B.Word.count(S.Offer.high(n)), t, st, rest), None{}), e)
    case None{} _ _: Unit{}

def entries.like(es: List<&2, S.Entry>, +bn: B.Names, +kids: B.Vals(), +g: Me.Got(), +k: Me.Got(), h: Got.like(g, k)) -> Got.like(S.Entries.read(es, bn, kids, g), S.Entries.read(es, bn, Blank(kids), k)):
  match es:
    case Nil{}: h
    case Con{S.Entry.val{+x}, +rest}: entries.like(rest, bn, kids, S.Item.push(B.Item.val{S.Val.sent(x)}, g), S.Item.push(B.Item.val{S.Val.sent(x)}, k), push.like(B.Item.val{S.Val.sent(x)}, g, k, h))
    case Con{S.Entry.hole{}, +rest}: entries.like(rest, bn, kids, S.Item.push(B.Item.hole{}, g), S.Item.push(B.Item.hole{}, k), push.like(B.Item.hole{}, g, k, h))
    case Con{S.Entry.child{+i}, +rest}: entries.like(rest, bn, kids, S.Word.push(bn, kids, i, Bl.Tag.child(), g), S.Word.push(bn, Blank(kids), i, Bl.Tag.child(), k), child.like(bn, kids, i, g, k, h))
    case Con{S.Entry.offer{+t, +n}, +rest}: entries.like(rest, bn, kids, S.Word.push(bn, kids, t, S.Offer.high(n), g), S.Word.push(bn, Blank(kids), t, S.Offer.high(n), k), offer.like(bn, kids, t, n, g, k, h))

def yes.of(k: Me.Got(), +st: B.Stack(), +rest: B.Cells(), l: Got.like(Some{B.Got{st, rest}}, k), c: Got.clean(k)) -> Got.yes(k):
  match k l c:
    case Some{B.Got{_, _}} _ e: e
    case None{} e _: e

# The law
# -------

def fit.of(+es: List<&2, S.Entry>, +bn: B.Names, +kids: B.Vals(), +st: B.Stack(), +z: Nt.Res, +leave: {S.Entries.read(es, bn, kids, Me.Start()) == Some{B.Got{st, Nil{}}} : Me.Got()}, h: T.Rowed(bn, Blank(kids), S.Entries.read(es, bn, Blank(kids), Me.Start()), z)) ->
  Gc.Alt(Hp.Ex(Nt.State, t => {z == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Fs.Entries.fit(es)):
  match h:
    case Inl{e}: Inl{e}
    case Inr{Tuple{+cs, Tuple{pl, +mean}}}:
      +ks = {Blank(kids) : B.Vals()}
      +g = {S.Entries.read(es, bn, ks, Me.Start()) : Me.Got()}
      +c = {(%mean : Got.clean(_); runs.clean(cs, bn, ks, Me.Start(), blank.clean(kids), {==}, pl)) : Got.clean(g)}
      +l = {(%leave : Got.like(_, g); entries.like(es, bn, kids, Me.Start(), Me.Start(), Unit{})) : Got.like(Some{B.Got{st, Nil{}}}, g)}
      Inr{K.p2.snd(Got.yes(Me.Start()), Fs.Entries.fit(es), entries.back(es, bn, ks, Me.Start(), yes.of(g, st, Nil{}, l, c)))}

def Lw.block.fits(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps, st, leave):
  fit.of(es, Ns.Names.of(ns, us), kids, st, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs), leave, L.snd(Gc.And(S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), Blank(kids)), Ns.Names.of(ns, us), Blank(kids), m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), I.Cond(False{}, S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)))), T.Rowed(Ns.Names.of(ns, us), Blank(kids), S.Entries.read(es, Ns.Names.of(ns, us), Blank(kids), Me.Start()), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), Wr.every(fs, b, ns, o, linked, fine, us, Blank(kids), y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps, False{}, Unit{}, Unit{})))

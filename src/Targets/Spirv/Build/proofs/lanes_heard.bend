# The offers that a lane hears of have their value
# ================================================
#
# Heard of ../../Machine/group.bend sets the bit i of the word Ready when the record of the entry i says that there is a value: Readies of ../../Machine/proofs/decide_text.bend. The state has the values of all offers that somebody
# wants (N.Records.quiet), so N.Ready.now holds after it. This is for a lane that is at no offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/decide_text.bend as D
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_taken.bend as T
import ./lanes_give.bend as Gv

# Bits
# ----

def bit.or(n: Nat, k: Nat, a: Word(n), b: Word(n)) -> {As.Word.bit(n, k, Word.or(n, a, b)) == Bool.or(As.Word.bit(n, k, a), As.Word.bit(n, k, b)) : Bool}:
  match n k a b:
    case 0n _ WNil{} WNil{}:
      {==}
    case 1n+p 0n WCon{x, _} WCon{y, _}:
      {==}
    case 1n+p 1n+q WCon{_, x} WCon{_, y}:
      bit.or(p, q, x, y)

def or.bit(+k: Nat, a: U32, b: U32) -> {As.Bit(k, U32.or(a, b)) == Bool.or(As.Bit(k, a), As.Bit(k, b)) : Bool}:
  match a b:
    case U32{x} U32{y}:
      bit.or(32n, k, x, y)

def or.none(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a word with the one bit j has no other of the first 8
def low.if(k: Nat, j: Nat, +hk: Gc.Le(1n+k, 8n), +hj: Gc.Le(1n+j, 8n), +ne: {Nat.is_eq(k, j) == False{} : Bool}) -> {As.Bit(k, D.Bit(j)) == False{} : Bool}:
  match k j:
    case 0n 0n:
      K.ft({True{} == False{} : Bool}, ne)
    case 0n 1n:
      {==}
    case 0n 2n:
      {==}
    case 0n 3n:
      {==}
    case 0n 4n:
      {==}
    case 0n 5n:
      {==}
    case 0n 6n:
      {==}
    case 0n 7n:
      {==}
    case 1n 0n:
      {==}
    case 1n 1n:
      K.ft({True{} == False{} : Bool}, ne)
    case 1n 2n:
      {==}
    case 1n 3n:
      {==}
    case 1n 4n:
      {==}
    case 1n 5n:
      {==}
    case 1n 6n:
      {==}
    case 1n 7n:
      {==}
    case 2n 0n:
      {==}
    case 2n 1n:
      {==}
    case 2n 2n:
      K.ft({True{} == False{} : Bool}, ne)
    case 2n 3n:
      {==}
    case 2n 4n:
      {==}
    case 2n 5n:
      {==}
    case 2n 6n:
      {==}
    case 2n 7n:
      {==}
    case 3n 0n:
      {==}
    case 3n 1n:
      {==}
    case 3n 2n:
      {==}
    case 3n 3n:
      K.ft({True{} == False{} : Bool}, ne)
    case 3n 4n:
      {==}
    case 3n 5n:
      {==}
    case 3n 6n:
      {==}
    case 3n 7n:
      {==}
    case 4n 0n:
      {==}
    case 4n 1n:
      {==}
    case 4n 2n:
      {==}
    case 4n 3n:
      {==}
    case 4n 4n:
      K.ft({True{} == False{} : Bool}, ne)
    case 4n 5n:
      {==}
    case 4n 6n:
      {==}
    case 4n 7n:
      {==}
    case 5n 0n:
      {==}
    case 5n 1n:
      {==}
    case 5n 2n:
      {==}
    case 5n 3n:
      {==}
    case 5n 4n:
      {==}
    case 5n 5n:
      K.ft({True{} == False{} : Bool}, ne)
    case 5n 6n:
      {==}
    case 5n 7n:
      {==}
    case 6n 0n:
      {==}
    case 6n 1n:
      {==}
    case 6n 2n:
      {==}
    case 6n 3n:
      {==}
    case 6n 4n:
      {==}
    case 6n 5n:
      {==}
    case 6n 6n:
      K.ft({True{} == False{} : Bool}, ne)
    case 6n 7n:
      {==}
    case 7n 0n:
      {==}
    case 7n 1n:
      {==}
    case 7n 2n:
      {==}
    case 7n 3n:
      {==}
    case 7n 4n:
      {==}
    case 7n 5n:
      {==}
    case 7n 6n:
      {==}
    case 7n 7n:
      K.ft({True{} == False{} : Bool}, ne)
    case 0n 8n+(+q):
      K.ff({As.Bit(0n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 1n 8n+(+q):
      K.ff({As.Bit(1n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 2n 8n+(+q):
      K.ff({As.Bit(2n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 3n 8n+(+q):
      K.ff({As.Bit(3n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 4n 8n+(+q):
      K.ff({As.Bit(4n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 5n 8n+(+q):
      K.ff({As.Bit(5n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 6n 8n+(+q):
      K.ff({As.Bit(6n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 7n 8n+(+q):
      K.ff({As.Bit(7n, D.Bit(8n+q)) == False{} : Bool}, hj)
    case 8n+(+q) +j0:
      K.ff({As.Bit(8n+q, D.Bit(j0)) == False{} : Bool}, hk)

def bit.other(+k: Nat, +j: Nat, +x: U32, +hk: Gc.Le(1n+k, 8n), +hj: Gc.Le(1n+j, 8n), +ne: {Nat.is_eq(k, j) == False{} : Bool}) -> {As.Bit(k, U32.or(x, D.Bit(j))) == As.Bit(k, x) : Bool}:
  Equal.trans(Bool, As.Bit(k, U32.or(x, D.Bit(j))), Bool.or(As.Bit(k, x), As.Bit(k, D.Bit(j))), As.Bit(k, x), or.bit(k, x, D.Bit(j)), (%Equal.sym(Bool, As.Bit(k, D.Bit(j)), False{}, low.if(k, j, hk, hj, ne)) : {Bool.or(As.Bit(k, x), _) == As.Bit(k, x) : Bool}; or.none(As.Bit(k, x))))

def pad.or(n: Nat, a: Word(n), b: Word(n)) -> {Word.shr.pad(n, Word.or(n, a, b)) == Word.or(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) : Word(1n+n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, xs} WCon{+y, ys}:
      Equal.cong(Word(1n+p), Word(2n+p), z => WCon{Bool.or(x, y), z}, Word.shr.pad(p, Word.or(p, xs, ys)), Word.or(1n+p, Word.shr.pad(p, xs), Word.shr.pad(p, ys)), pad.or(p, xs, ys))

def shr.or(a: U32, b: U32) -> {U32.shr(U32.or(a, b)) == U32.or(U32.shr(a), U32.shr(b)) : U32}:
  match a b:
    case U32{WCon{_, x}} U32{WCon{_, y}}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.shr.pad(31n, Word.or(31n, x, y)), Word.or(32n, Word.shr.pad(31n, x), Word.shr.pad(31n, y)), pad.or(31n, x, y))

def shrn.or(m: Nat, +a: U32, +b: U32) -> {U32.shrn(U32.or(a, b), m) == U32.or(U32.shrn(a, m), U32.shrn(b, m)) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(U32, U32.shr(U32.shrn(U32.or(a, b), p)), U32.shr(U32.or(U32.shrn(a, p), U32.shrn(b, p))), U32.or(U32.shr(U32.shrn(a, p)), U32.shr(U32.shrn(b, p))),
        Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(U32.or(a, b), p), U32.or(U32.shrn(a, p), U32.shrn(b, p)), shrn.or(p, a, b)), shr.or(U32.shrn(a, p), U32.shrn(b, p)))

def high.if(m: Nat, j: Nat, +hm: Gc.Le(m, 8n), +lt: Gc.Le(1n+j, m)) -> {U32.shrn(D.Bit(j), m) == 0 : U32}:
  match m j:
    case 0n +q:
      K.ff({U32.shrn(D.Bit(q), 0n) == 0 : U32}, lt)
    case 1n 0n:
      {==}
    case 1n 1n+(+q):
      K.ff({U32.shrn(D.Bit(1n+q), 1n) == 0 : U32}, lt)
    case 2n 0n:
      {==}
    case 2n 1n:
      {==}
    case 2n 2n+(+q):
      K.ff({U32.shrn(D.Bit(2n+q), 2n) == 0 : U32}, lt)
    case 3n 0n:
      {==}
    case 3n 1n:
      {==}
    case 3n 2n:
      {==}
    case 3n 3n+(+q):
      K.ff({U32.shrn(D.Bit(3n+q), 3n) == 0 : U32}, lt)
    case 4n 0n:
      {==}
    case 4n 1n:
      {==}
    case 4n 2n:
      {==}
    case 4n 3n:
      {==}
    case 4n 4n+(+q):
      K.ff({U32.shrn(D.Bit(4n+q), 4n) == 0 : U32}, lt)
    case 5n 0n:
      {==}
    case 5n 1n:
      {==}
    case 5n 2n:
      {==}
    case 5n 3n:
      {==}
    case 5n 4n:
      {==}
    case 5n 5n+(+q):
      K.ff({U32.shrn(D.Bit(5n+q), 5n) == 0 : U32}, lt)
    case 6n 0n:
      {==}
    case 6n 1n:
      {==}
    case 6n 2n:
      {==}
    case 6n 3n:
      {==}
    case 6n 4n:
      {==}
    case 6n 5n:
      {==}
    case 6n 6n+(+q):
      K.ff({U32.shrn(D.Bit(6n+q), 6n) == 0 : U32}, lt)
    case 7n 0n:
      {==}
    case 7n 1n:
      {==}
    case 7n 2n:
      {==}
    case 7n 3n:
      {==}
    case 7n 4n:
      {==}
    case 7n 5n:
      {==}
    case 7n 6n:
      {==}
    case 7n 7n+(+q):
      K.ff({U32.shrn(D.Bit(7n+q), 7n) == 0 : U32}, lt)
    case 8n 0n:
      {==}
    case 8n 1n:
      {==}
    case 8n 2n:
      {==}
    case 8n 3n:
      {==}
    case 8n 4n:
      {==}
    case 8n 5n:
      {==}
    case 8n 6n:
      {==}
    case 8n 7n:
      {==}
    case 8n 8n+(+q):
      K.ff({U32.shrn(D.Bit(8n+q), 8n) == 0 : U32}, lt)
    case 9n+(+q) +j0:
      K.ff({U32.shrn(D.Bit(j0), 9n+q) == 0 : U32}, hm)

def or.zero(a: U32) -> {U32.or(a, 0) == a : U32}:
  match a:
    case U32{x}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, x, Word.zero(32n)), x, W.or.zero(32n, x))

def tail.other(+m: Nat, +j: Nat, +x: U32, +hm: Gc.Le(m, 8n), +lt: Gc.Le(1n+j, m)) -> {U32.shrn(U32.or(x, D.Bit(j)), m) == U32.shrn(x, m) : U32}:
  Equal.trans(U32, U32.shrn(U32.or(x, D.Bit(j)), m), U32.or(U32.shrn(x, m), U32.shrn(D.Bit(j), m)), U32.shrn(x, m), shrn.or(m, x, D.Bit(j)), (%Equal.sym(U32, U32.shrn(D.Bit(j), m), 0, high.if(m, j, hm, lt)) : {U32.or(U32.shrn(x, m), _) == U32.shrn(x, m) : U32}; or.zero(U32.shrn(x, m))))

# The entries behind the one that is looked at
# --------------------------------------------

def Len(es: T.Entries()) -> Nat:
  List.length(&2, S.Entry, es)

def up.next(+n: Nat, +i: Nat, h: Gc.Le(Nat.add(1n+n, i), 8n)) -> Gc.Le(Nat.add(n, 1n+i), 8n):
  %Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : Gc.Le(_, 8n)
  h

def here(+n: Nat, +i: Nat, h: Gc.Le(Nat.add(1n+n, i), 8n)) -> Gc.Le(1n+i, 8n):
  K.le.trans(1n+i, 1n+Nat.add(n, i), 8n, K.le.both(i, Nat.add(n, i), K.le.right(n, i)), h)

def gt.ne(j: Nat, k: Nat, h: Gc.Le(1n+j, k)) -> {Nat.is_eq(k, j) == False{} : Bool}:
  match j k:
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+q) 0n:
      K.ff({Nat.is_eq(0n, 1n+q) == False{} : Bool}, h)
    case 1n+(+q) 1n+(+p):
      gt.ne(q, p, h)

def ne.lt(+k: Nat, +j: Nat, h: Gc.Le(1n+j, k)) -> {Nat.is_eq(k, j) == False{} : Bool}:
  gt.ne(j, k, h)

def bit.alt(+k: Nat, +x: U32, +y: U32, -A: Data, +e: {As.Bit(k, y) == As.Bit(k, x) : Bool}, h: Gc.Alt({As.Bit(k, x) == False{} : Bool}, A)) -> Gc.Alt({As.Bit(k, y) == False{} : Bool}, A):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Bool, As.Bit(k, y), As.Bit(k, x), False{}, e, a)}
    case Inr{a}:
      Inr{a}

# to set the bit j changes nothing for the entries from k on, behind j
def later(es: T.Entries(), +k: Nat, +j: Nat, +x: U32, +vs: T.Nats(), +h8: Gc.Le(Nat.add(Len(es), k), 8n), +lt: Gc.Le(1n+j, k), h: N.Ready.bits(es, k, x, vs)) -> N.Ready.bits(es, k, U32.or(x, D.Bit(j)), vs):
  match es h:
    case Nil{} h0:
      Equal.trans(U32, U32.shrn(U32.or(x, D.Bit(j)), k), U32.shrn(x, k), 0, tail.other(k, j, x, h8, lt), h0)
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, b}:
      +hk = {here(Len(rest), k, h8) : Gc.Le(1n+k, 8n)}
      (Equal.trans(Bool, As.Bit(k, U32.or(x, D.Bit(j))), As.Bit(k, x), False{}, bit.other(k, j, x, hk, K.le.trans(1n+j, k, 8n, lt, K.le.trans(k, 1n+k, 8n, K.le.succ(k, k, K.le.refl(k)), hk)), ne.lt(k, j, lt)), a), later(rest, 1n+k, j, x, vs, up.next(Len(rest), k, h8), K.le.succ(1n+j, k, lt), b))
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{a, b}:
      +hk = {here(Len(rest), k, h8) : Gc.Le(1n+k, 8n)}
      (bit.alt(k, x, U32.or(x, D.Bit(j)), S.Yes(S.Nats.has(vs, id)), bit.other(k, j, x, hk, K.le.trans(1n+j, k, 8n, lt, K.le.trans(k, 1n+k, 8n, K.le.succ(k, k, K.le.refl(k)), hk)), ne.lt(k, j, lt)), a), later(rest, 1n+k, j, x, vs, up.next(Len(rest), k, h8), K.le.succ(1n+j, k, lt), b))

# What the lane has read of the entries
# -------------------------------------

def Hits(+i: Nat, +fc: U32, x: D.Seen) -> Bool:
  match x:
    case D.Seen{+r, +p, +v}:
      D.Taken(U32.from_nat(i), fc, r, p) && U32.is_eq(v, 2)

# one more entry: a hit is of an offer with a value
def Fits(e: S.Entry, b: Bool, +vs: T.Nats()) -> Data:
  match e:
    case S.Entry.closed{_, _}:
      {b == False{} : Bool}
    case S.Entry{+id, _, _, _}:
      Gc.Alt({b == False{} : Bool}, S.Yes(S.Nats.has(vs, id)))

# xs: the entries from i on, as the lane has read them; those behind the last one are no hits
def Reads(xs: List<&2, D.Seen>, es: T.Entries(), +i: Nat, +fc: U32, +vs: T.Nats()) -> Data:
  match xs es:
    case Nil{} _:
      Unit
    case Con{x, more} Nil{}:
      Gc.And({Hits(i, fc, x) == False{} : Bool}, Reads(more, Nil{}, 1n+i, fc, vs))
    case Con{x, more} Con{e, rest}:
      Gc.And(Fits(e, Hits(i, fc, x), vs), Reads(more, rest, 1n+i, fc, vs))

def one.is(+i: Nat, +fc: U32, x: D.Seen, +rd: U32) -> {D.One(i, fc, x, rd) == Bool.pick(U32, Hits(i, fc, x), U32.or(rd, D.Bit(i)), rd) : U32}:
  match x:
    case D.Seen{_, _, _}:
      {==}

def Pick(z: Bool, +i: Nat, +rd: U32) -> U32:
  Bool.pick(U32, z, U32.or(rd, D.Bit(i)), rd)

def lt.ne(k: Nat, i: Nat, h: Gc.Le(1n+k, i)) -> {Nat.is_eq(k, i) == False{} : Bool}:
  match k i:
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+q) 0n:
      K.ff({Nat.is_eq(1n+q, 0n) == False{} : Bool}, h)
    case 1n+(+q) 1n+(+p):
      lt.ne(q, p, h)

def pick.other(z: Bool, +k: Nat, +i: Nat, +rd: U32, +hi: Gc.Le(1n+i, 8n), +lt: Gc.Le(1n+k, i)) -> {As.Bit(k, Pick(z, i, rd)) == As.Bit(k, rd) : Bool}:
  match z:
    case True{}:
      bit.other(k, i, rd, K.le.trans(1n+k, i, 8n, lt, K.le.trans(i, 1n+i, 8n, K.le.succ(i, i, K.le.refl(i)), hi)), hi, lt.ne(k, i, lt))
    case False{}:
      {==}

# the bits before the entry i stay
def before(n: Nat, xs: List<&2, D.Seen>, +i: Nat, +k: Nat, +fc: U32, +rd: U32, +h8: Gc.Le(Nat.add(n, i), 8n), +lt: Gc.Le(1n+k, i)) -> {As.Bit(k, D.Readies(n, i, xs, fc, rd)) == As.Bit(k, rd) : Bool}:
  match n xs:
    case 0n _:
      {==}
    case 1n+(+m) Nil{}:
      {==}
    case 1n+(+m) Con{+x, +more}:
      Equal.trans(Bool, As.Bit(k, D.Readies(m, 1n+i, more, fc, D.One(i, fc, x, rd))), As.Bit(k, D.One(i, fc, x, rd)), As.Bit(k, rd), before(m, more, 1n+i, k, fc, D.One(i, fc, x, rd), up.next(m, i, h8), K.le.succ(1n+k, i, lt)),
        (%Equal.sym(U32, D.One(i, fc, x, rd), Pick(Hits(i, fc, x), i, rd), one.is(i, fc, x, rd)) : {As.Bit(k, _) == As.Bit(k, rd) : Bool}; pick.other(Hits(i, fc, x), k, i, rd, here(m, i, h8), lt)))

# without a hit the word stays
def quiet(n: Nat, xs: List<&2, D.Seen>, +i: Nat, +fc: U32, +rd: U32, +vs: T.Nats(), r: Reads(xs, Nil{}, i, fc, vs)) -> {D.Readies(n, i, xs, fc, rd) == rd : U32}:
  match n xs r:
    case 0n _ _:
      {==}
    case 1n+(+m) Nil{} _:
      {==}
    case 1n+(+m) Con{+x, +more} Tuple{+a, b}:
      %Equal.sym(U32, D.One(i, fc, x, rd), Pick(Hits(i, fc, x), i, rd), one.is(i, fc, x, rd)) : {D.Readies(m, 1n+i, more, fc, _) == rd : U32}
      %Equal.sym(Bool, Hits(i, fc, x), False{}, a) : {D.Readies(m, 1n+i, more, fc, Pick(_, i, rd)) == rd : U32}
      quiet(m, more, 1n+i, fc, rd, vs, b)

# the entry i itself, when the word rs has the bit i as Pick gives it
def closed.bit(z: Bool, +i: Nat, +rd: U32, +rs: U32, +e: {As.Bit(i, rs) == As.Bit(i, Pick(z, i, rd)) : Bool}, f: {z == False{} : Bool}, a: {As.Bit(i, rd) == False{} : Bool}) -> {As.Bit(i, rs) == False{} : Bool}:
  match z:
    case True{}:
      K.ft({As.Bit(i, rs) == False{} : Bool}, f)
    case False{}:
      Equal.trans(Bool, As.Bit(i, rs), As.Bit(i, rd), False{}, e, a)

def entry.bit(z: Bool, +i: Nat, +rd: U32, +rs: U32, -A: Data, +e: {As.Bit(i, rs) == As.Bit(i, Pick(z, i, rd)) : Bool}, f: Gc.Alt({z == False{} : Bool}, A), a: Gc.Alt({As.Bit(i, rd) == False{} : Bool}, A)) -> Gc.Alt({As.Bit(i, rs) == False{} : Bool}, A):
  match z f:
    case False{} _:
      bit.alt(i, rd, rs, A, e, a)
    case True{} Inl{b}:
      K.ft(Gc.Alt({As.Bit(i, rs) == False{} : Bool}, A), b)
    case True{} Inr{b}:
      Inr{b}

def pick.later(z: Bool, +es: T.Entries(), +i: Nat, +rd: U32, +vs: T.Nats(), +h8: Gc.Le(Nat.add(Len(es), 1n+i), 8n), h: N.Ready.bits(es, 1n+i, rd, vs)) -> N.Ready.bits(es, 1n+i, Pick(z, i, rd), vs):
  match z:
    case True{}:
      later(es, 1n+i, i, rd, vs, h8, K.le.refl(1n+i), h)
    case False{}:
      h

# LEMMA. n: how many entries the lane looks at, from i on
def readies(n: Nat, xs: List<&2, D.Seen>, es: T.Entries(), +i: Nat, +fc: U32, +rd: U32, +vs: T.Nats(), +hn: Gc.Le(Nat.add(n, i), 8n), +he: Gc.Le(Nat.add(Len(es), i), 8n), r: Reads(xs, es, i, fc, vs), h: N.Ready.bits(es, i, rd, vs)) -> N.Ready.bits(es, i, D.Readies(n, i, xs, fc, rd), vs):
  match n xs es r h:
    case 0n _ _ _ h0:
      h0
    case 1n+(+m) Nil{} _ _ h0:
      h0
    case 1n+(+m) Con{+x, +more} Nil{} +r0 h0:
      %Equal.sym(U32, D.Readies(1n+m, i, Con{x, more}, fc, rd), rd, quiet(1n+m, Con{x, more}, i, fc, rd, vs, r0)) : {U32.shrn(_, i) == 0 : U32}
      h0
    case 1n+(+m) Con{+x, +more} Con{S.Entry.closed{_, _}, +rest} Tuple{f, r1} Tuple{a, b}:
      +z = Hits(i, fc, x)
      +rd1 = Pick(z, i, rd)
      %Equal.sym(U32, D.One(i, fc, x, rd), rd1, one.is(i, fc, x, rd)) : Gc.And({As.Bit(i, D.Readies(m, 1n+i, more, fc, _)) == False{} : Bool}, N.Ready.bits(rest, 1n+i, D.Readies(m, 1n+i, more, fc, _), vs))
      (closed.bit(z, i, rd, D.Readies(m, 1n+i, more, fc, rd1), before(m, more, 1n+i, i, fc, rd1, up.next(m, i, hn), K.le.refl(1n+i)), f, a),
        readies(m, more, rest, 1n+i, fc, rd1, vs, up.next(m, i, hn), up.next(Len(rest), i, he), r1, pick.later(z, rest, i, rd, vs, up.next(Len(rest), i, he), b)))
    case 1n+(+m) Con{+x, +more} Con{S.Entry{+id, _, _, _}, +rest} Tuple{f, r1} Tuple{a, b}:
      +z = Hits(i, fc, x)
      +rd1 = Pick(z, i, rd)
      %Equal.sym(U32, D.One(i, fc, x, rd), rd1, one.is(i, fc, x, rd)) : Gc.And(Gc.Alt({As.Bit(i, D.Readies(m, 1n+i, more, fc, _)) == False{} : Bool}, S.Yes(S.Nats.has(vs, id))), N.Ready.bits(rest, 1n+i, D.Readies(m, 1n+i, more, fc, _), vs))
      (entry.bit(z, i, rd, D.Readies(m, 1n+i, more, fc, rd1), S.Yes(S.Nats.has(vs, id)), before(m, more, 1n+i, i, fc, rd1, up.next(m, i, hn), K.le.refl(1n+i)), f, a),
        readies(m, more, rest, 1n+i, fc, rd1, vs, up.next(m, i, hn), up.next(Len(rest), i, he), r1, pick.later(z, rest, i, rd, vs, up.next(Len(rest), i, he), b)))

# An offer that is given keeps its bit
# ------------------------------------

def give(n: Nat, es: T.Entries(), +i: Nat, +rs: U32, +vs: T.Nats(), h: N.Ready.bits(es, i, rs, vs)) -> N.Ready.bits(Gv.Give(n, es), i, rs, vs):
  match n es h:
    case 0n _ h0:
      h0
    case 1n+_ Nil{} h0:
      h0
    case 1n+(+k) Con{S.Entry{_, _, S.Phase.open{}, _}, +rest} Tuple{a, b}:
      (a, give(k, rest, 1n+i, rs, vs, b))
    case 1n+(+k) Con{S.Entry{_, _, S.Phase.given{}, _}, +rest} Tuple{a, b}:
      (a, give(1n+k, rest, 1n+i, rs, vs, b))
    case 1n+(+k) Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest} Tuple{a, b}:
      (a, give(1n+k, rest, 1n+i, rs, vs, b))
    case 1n+(+k) Con{S.Entry.closed{_, _}, +rest} Tuple{a, b}:
      (a, give(1n+k, rest, 1n+i, rs, vs, b))

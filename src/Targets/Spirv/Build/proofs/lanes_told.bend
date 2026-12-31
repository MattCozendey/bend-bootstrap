# The memory of now, as far as one lane may look
# ===============================================
#
# J.Tracks of ./lanes_jumps.bend, Waiting of ./lanes_waiting.bend and Call.at of ./lanes_now.bend ask for a memory whose words are all in the buffer of the cells. The state gives such a memory only for a walk of the lane; of the
# buffers of now it says what lies in the places that the lane may see (Cells.told of ./lanes_sees.bend). Only(k, ps, m, 0) is m at the places ps, and nothing is known of its other words. LEMMA words: the buffer has all of it, when it has
# the words of m at ps. LEMMA keeps: a word that holds a tree in m, in cells that are among ps, holds it here too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_sees.bend as Se
import ./lanes_watch.bend as Wa

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the place has the word i
def Hit(+a: Nat, +n: Nat, +i: Nat) -> Bool:
  Bool.and(Nat.is_le(a, i), Nat.is_le(1n+i, Nat.add(n, a)))

def Hits(ps: H.Spots(), +i: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Bool.or(Hit(a, n, i), Hits(rest, i))

def Pick(b: Bool, w: Nt.Wd) -> Nt.Wd:
  match b:
    case True{}:
      w
    case False{}:
      Nt.Wd.raw{Nil{}}

# k words from the word i on
def Only(k: Nat, +ps: H.Spots(), +m: H.Mem(), +i: Nat) -> H.Mem():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Pick(Hits(ps, i), Nt.Mem.get(m, i)), Only(p, ps, m, 1n+i)}

# The words are in the buffer
# ---------------------------

def none(+i: Nat, h: Gc.Le(1n+i, i)) -> {False{} == True{} : Bool}:
  Equal.trans(Bool, False{}, Nat.is_eq(i, i), True{}, Equal.sym(Bool, Nat.is_eq(i, i), False{}, K.lt.ne(i, i, K.le.lt(i, i, h))), K.eq.refl(i))

def next(+a: Nat, +i: Nat, l: Gc.Le(a, i), ne: {Nat.is_eq(a, i) == False{} : Bool}) -> Gc.Le(1n+a, i):
  K.lt.le(a, i, K.lt.before(a, i, K.le.lt(a, 1n+i, l), ne))

def told.word(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, no: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), h: Se.Word.told(q, n, ms, v, i)) -> Lw.Has(n, ms, Maybe.default(&2, Nt.Wd, q, Nt.Wd.raw{Nil{}}), v, 1, i):
  match q h:
    case None{} _:
      no
    case Some{_} h:
      h

def told.one(b: Bool, +k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +a: Nat, +i: Nat, +e: {Nat.is_eq(a, i) == b : Bool}, +l: Gc.Le(a, i), no: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), x: Se.Word.told(Nt.Wds.get(m, a), n, ms, v, a),
  more: Gc.Le(1n+a, i) -> Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i)) -> Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i):
  match b:
    case True{}:
      told.word(Nt.Wds.get(m, i), n, ms, v, i, no, (%K.eq.nat(a, i, e) : Se.Word.told(Nt.Wds.get(m, _), n, ms, v, _); x))
    case False{}:
      more(next(a, i, l, e))

def told.go(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +a: Nat, +i: Nat, +l: Gc.Le(a, i), +g: Gc.Le(1n+i, Nat.add(k, a)), +no: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), h: Se.Words.told(k, n, ms, m, v, a)) -> Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i):
  match k h:
    case 0n _:
      K.ff(Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i), none(i, K.le.trans(1n+i, a, i, g, l)))
    case 1n++p Tuple{x, more}:
      told.one(Nat.is_eq(a, i), p, n, ms, m, v, a, i, {==}, l, no, x, t => told.go(p, n, ms, m, v, 1n+a, i, t, Wa.up(z => Gc.Le(1n+i, z), p, a, g), no, more))

# the halves of what says that a place has a word
def hit.low(+a: Nat, +n: Nat, +i: Nat, h: Yes(Hit(a, n, i))) -> Gc.Le(a, i):
  K.and.l(Nat.is_le(a, i), Nat.is_le(1n+i, Nat.add(n, a)), h)

def hit.high(+a: Nat, +n: Nat, +i: Nat, h: Yes(Hit(a, n, i))) -> Gc.Le(1n+i, Nat.add(n, a)):
  K.and.r(Nat.is_le(a, i), Nat.is_le(1n+i, Nat.add(n, a)), h)

def told.if(b: Bool, +a: Nat, +k: Nat, +rest: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +i: Nat, +e: {Hit(a, k, i) == b : Bool}, x: Se.Words.told(k, n, ms, m, v, a), +no: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), h: Yes(Bool.or(b, Hits(rest, i))),
  more: Yes(Hits(rest, i)) -> Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i)) -> Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i):
  match b:
    case True{}:
      told.go(k, n, ms, m, v, a, i, hit.low(a, k, i, e), hit.high(a, k, i, e), no, x)
    case False{}:
      more(h)

# the word i of one of the places
def told(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +i: Nat, +no: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), h: Se.Spots.told(ps, n, ms, m, v), e: Yes(Hits(ps, i))) -> Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i):
  match ps h e:
    case Nil{} _ e:
      K.ff(Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i), e)
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{x, more} e:
      told.if(Hit(a, k, i), a, k, rest, n, ms, m, v, i, {==}, x, no, e, g => told(rest, n, ms, m, v, i, no, more, g))

def pick(b: Bool, +ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +i: Nat, +e: {Hits(ps, i) == b : Bool}, +no: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), h: Se.Spots.told(ps, n, ms, m, v)) -> Lw.Has(n, ms, Pick(b, Nt.Mem.get(m, i)), v, 1, i):
  match b:
    case True{}:
      told(ps, n, ms, m, v, i, no, h, e)
    case False{}:
      no

def words.go(k: Nat, +ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +q: Nat, +i: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(Nat.add(k, i), Q.times2(13n, q)), +h: Se.Spots.told(ps, n, ms, m, v)) -> Lw.Words(Only(k, ps, m, i), n, ms, v, 1, i):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (pick(Hits(ps, i), ps, n, ms, m, v, i, {==}, Wa.blank(n, ms, v, q, i, fq, pg, K.le.trans(1n+i, 1n+Nat.add(p, i), Q.times2(13n, q), K.le.right(p, i), le)), h),
        words.go(p, ps, n, ms, m, v, q, 1n+i, fq, pg, Wa.up(z => Gc.Le(z, Q.times2(13n, q)), p, i, le), h))

# as long as the buffer, which has q pages
def Mem(+q: Nat, +ps: H.Spots(), +m: H.Mem()) -> H.Mem():
  Only(Q.times2(13n, q), ps, m, 0n)

# LEMMA
def words(+ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +h: Se.Spots.told(ps, n, ms, m, v)) -> Lw.Words(Mem(q, ps, m), n, ms, v, 1, 0n):
  words.go(Q.times2(13n, q), ps, n, ms, m, v, q, 0n, fq, pg, Wa.at.zero(z => Gc.Le(z, Q.times2(13n, q)), Q.times2(13n, q), K.le.refl(Q.times2(13n, q))), h)

# What it says at the places
# --------------------------

def get.go(k: Nat, j: Nat, +ps: H.Spots(), +m: H.Mem(), +i: Nat, l: Gc.Le(1n+j, k)) -> {Nt.Mem.get(Only(k, ps, m, i), j) == Pick(Hits(ps, Nat.add(j, i)), Nt.Mem.get(m, Nat.add(j, i))) : Nt.Wd}:
  match k j l:
    case 0n 0n l:
      K.ff({Nt.Mem.get(Nil{}, 0n) == Pick(Hits(ps, i), Nt.Mem.get(m, i)) : Nt.Wd}, l)
    case 0n 1n++r l:
      K.ff({Nt.Mem.get(Nil{}, 1n+r) == Pick(Hits(ps, 1n+Nat.add(r, i)), Nt.Mem.get(m, 1n+Nat.add(r, i))) : Nt.Wd}, l)
    case 1n+_ 0n _:
      {==}
    case 1n++p 1n++r l:
      %K.add.succ(r, i) : {Nt.Mem.get(Only(p, ps, m, 1n+i), r) == Pick(Hits(ps, _), Nt.Mem.get(m, _)) : Nt.Wd}
      get.go(p, r, ps, m, 1n+i, l)

def at.zero2(+q: Nat, +ps: H.Spots(), +m: H.Mem(), +i: Nat, +e: {Nat.add(i, 0n) == i : Nat}, h: {Nt.Mem.get(Mem(q, ps, m), i) == Pick(Hits(ps, Nat.add(i, 0n)), Nt.Mem.get(m, Nat.add(i, 0n))) : Nt.Wd}) -> {Nt.Mem.get(Mem(q, ps, m), i) == Pick(Hits(ps, i), Nt.Mem.get(m, i)) : Nt.Wd}:
  %e : {Nt.Mem.get(Mem(q, ps, m), i) == Pick(Hits(ps, _), Nt.Mem.get(m, _)) : Nt.Wd}
  h

# LEMMA: a word of one of the places is that of m
def get(+q: Nat, +ps: H.Spots(), +m: H.Mem(), +i: Nat, l: Gc.Le(1n+i, Q.times2(13n, q)), e: Yes(Hits(ps, i))) -> {Nt.Mem.get(Mem(q, ps, m), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  %e : {Nt.Mem.get(Mem(q, ps, m), i) == Pick(_, Nt.Mem.get(m, i)) : Nt.Wd}
  at.zero2(q, ps, m, i, K.add.zero(i), get.go(Q.times2(13n, q), i, ps, m, 0n, l))

# the place is one of ps, and ends before the buffer does
def Among(ps: H.Spots(), +a: Nat, +n: Nat) -> Data:
  Gc.Spots.has(ps, a, n)

def Inside(+q: Nat, qs: H.Spots(), +ps: H.Spots()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.And(Among(ps, a, n), Gc.Le(Nat.add(n, a), Q.times2(13n, q))), Inside(q, rest, ps))

def hits.on(b: Bool, +c: Bool, h: Yes(c)) -> Yes(Bool.or(b, c)):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def hits.first(b: Bool, +c: Bool, h: Yes(b)) -> Yes(Bool.or(b, c)):
  match b h:
    case True{} _:
      {==}
    case False{} h:
      K.ff(Yes(c), h)

def hits(ps: H.Spots(), +a: Nat, +n: Nat, +i: Nat, h: Among(ps, a, n), +t: Yes(Hit(a, n, i))) -> Yes(Hits(ps, i)):
  match ps h:
    case Nil{} h:
      Empty.absurd(Yes(Hits(Nil{}, i)), h)
    case Con{Gc.Spot{+b, +k}, +rest} Inl{Tuple{+e, +f}}:
      hits.first(Hit(b, k, i), Hits(rest, i), (%Equal.sym(Nat, b, a, e) : Yes(Hit(_, k, i)); (%Equal.sym(Nat, k, n, f) : Yes(Hit(a, _, i)); t)))
    case Con{Gc.Spot{+b, +k}, +rest} Inr{x}:
      hits.on(Hit(b, k, i), Hits(rest, i), hits(rest, a, n, i, x, t))

# c words from d on, in the place a of n words
def same.go(c: Nat, +q: Nat, +ps: H.Spots(), +m: H.Mem(), +a: Nat, +n: Nat, +d: Nat, +h: Among(ps, a, n), +le: Gc.Le(Nat.add(n, a), Q.times2(13n, q)), +l: Gc.Le(a, d), +g: Gc.Le(Nat.add(c, d), Nat.add(n, a))) -> {Hp.Mem.words(c, Mem(q, ps, m), d) == Hp.Mem.words(c, m, d) : H.Mem()}:
  match c:
    case 0n:
      {==}
    case 1n++p:
      +g1 = {K.le.trans(1n+d, 1n+Nat.add(p, d), Nat.add(n, a), K.le.right(p, d), g) : Gc.Le(1n+d, Nat.add(n, a))}
      %get(q, ps, m, d, K.le.trans(1n+d, Nat.add(n, a), Q.times2(13n, q), g1, le), hits(ps, a, n, d, h, K.and.i(Nat.is_le(a, d), Nat.is_le(1n+d, Nat.add(n, a)), l, g1))) : {Con{Nt.Mem.get(Mem(q, ps, m), d), Hp.Mem.words(p, Mem(q, ps, m), 1n+d)} == Con{_, Hp.Mem.words(p, m, 1n+d)} : H.Mem()}
      Equal.cong(H.Mem(), H.Mem(), z => Con{Nt.Mem.get(Mem(q, ps, m), d), z}, Hp.Mem.words(p, Mem(q, ps, m), 1n+d), Hp.Mem.words(p, m, 1n+d), same.go(p, q, ps, m, a, n, 1n+d, h, le, K.le.succ(a, d, l), Wa.up(z => Gc.Le(z, Nat.add(n, a)), p, d, g)))

def place(+q: Nat, +ps: H.Spots(), +m: H.Mem(), +a: Nat, +n: Nat, +h: Among(ps, a, n), +le: Gc.Le(Nat.add(n, a), Q.times2(13n, q))) -> {Hp.Mem.words(n, Mem(q, ps, m), a) == Hp.Mem.words(n, m, a) : H.Mem()}:
  same.go(n, q, ps, m, a, n, a, h, le, K.le.refl(a), K.le.refl(Nat.add(n, a)))

# LEMMA: the places qs of ps have the words that they have in m
def same(+q: Nat, qs: H.Spots(), +ps: H.Spots(), +m: H.Mem(), h: Inside(q, qs, ps)) -> Hp.Spots.same(qs, m, Mem(q, ps, m)):
  match qs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{+x, +l}, more}:
      (place(q, ps, m, a, n, x, l), same(q, rest, ps, m, more))

# LEMMA: what the shown cells ks hold in m they hold here too, for a lane with no cell of its own
def keeps(+q: Nat, +ks: H.Spots(), +ps: H.Spots(), +m: H.Mem(), h: Inside(q, Con{Se.Bottom(), ks}, ps)) -> H.Keeps(m, S.Lay{Nil{}, Nil{}}, ks, Mem(q, ps, m), S.Lay{Nil{}, Nil{}}, ks):
  match h:
    case Tuple{Tuple{+x, +l}, more}:
      ((Unit{}, (Unit{}, ((Nil{}, {==}), ((Nil{}, {==}), place(q, ps, m, 2n, 2n, x, l))))), (same(q, ks, ps, m, more), (Nil{}, {==})))

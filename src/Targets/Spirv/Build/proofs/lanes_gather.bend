# A whole memory from what the state tells
# ========================================
#
# Cells.told of ./lanes_sees.bend says of the buffer only what more than one lane may see. A lane that begins has a memory of its own, and all its words are those of the buffer (Lw.Words). Here is one: the told places have their words, and
# each other word says nothing. The word of the arrays has the blocks of the state, for the trees that name them; no relation with the buffer comes from it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as Ar
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ./lanes_rest.bend as Re
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Has.i(+a: Nat, +n: Nat, +i: Nat) -> Bool:
  Nat.is_le(a, i) && Nat.is_lt(i, Nat.add(n, a))

# the word i is in one of the places
def Here(ps: H.Spots(), +i: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Has.i(a, n, i) || Here(rest, i)

# only the blocks count
def Arr(+w: Nt.Wd) -> Nt.Wd:
  Nt.Wd.flat{Nt.Flat.ws(w), Nt.Flat.pages(w)}

def Told(b: Bool, +w: Nt.Wd) -> Nt.Wd:
  Bool.pick(Nt.Wd, b, w, Nt.Wd.raw{Nil{}})

def Pick(+m: H.Mem(), +ps: H.Spots(), +i: Nat) -> Nt.Wd:
  Bool.pick(Nt.Wd, Nat.is_eq(i, 1n), Arr(Nt.Mem.get(m, 1n)), Told(Here(ps, i), Nt.Mem.get(m, i)))

# k words from the word a on
def Words(k: Nat, +a: Nat, +m: H.Mem(), +ps: H.Spots()) -> H.Mem():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Pick(m, ps, a), Words(p, 1n+a, m, ps)}

# THE MEMORY, for a buffer of q pages
def Whole(+q: Nat, +m: H.Mem(), +ps: H.Spots()) -> H.Mem():
  Words(Q.times2(13n, q), 0n, m, ps)

# The buffer has them
# -------------------

def told.word(o: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, h: Se.Word.told(o, n, ms, v, i), b: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i)) -> Lw.Has(n, ms, Maybe.default(&2, Nt.Wd, o, Nt.Wd.raw{Nil{}}), v, 1, i):
  match o:
    case None{}:
      b
    case Some{+w}:
      h

# the word j of the k words from a on
def told.words(k: Nat, j: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +a: Nat, h: Se.Words.told(k, n, ms, m, v, a), +lt: Gc.Le(1n+j, k), b: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, Nat.add(j, a))) -> Lw.Has(n, ms, Nt.Mem.get(m, Nat.add(j, a)), v, 1, Nat.add(j, a)):
  match k j h b:
    case 0n +i _ _:
      K.ff(Lw.Has(n, ms, Nt.Mem.get(m, Nat.add(i, a)), v, 1, Nat.add(i, a)), lt)
    case 1n+_ 0n Tuple{x, _} b:
      told.word(Nt.Wds.get(m, a), n, ms, v, a, x, b)
    case 1n+(+p) 1n+(+i) Tuple{_, more} b:
      %K.add.succ(i, a) : Lw.Has(n, ms, Nt.Mem.get(m, _), v, 1, _)
      told.words(p, i, n, ms, m, v, 1n+a, more, lt, (%Equal.sym(Nat, Nat.add(i, 1n+a), 1n+Nat.add(i, a), K.add.succ(i, a)) : Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, _); b))

def off(+a: Nat, +k: Nat, +i: Nat, +h: {Has.i(a, k, i) == True{} : Bool}) -> K.P2({Nat.add(Nat.sub(i, a), a) == i : Nat}, Gc.Le(1n+Nat.sub(i, a), k)):
  +j = Nat.sub(i, a)
  +le = K.and.l(Nat.is_le(a, i), Nat.is_lt(i, Nat.add(k, a)), h)
  +hi = {K.lt.le(i, Nat.add(k, a), K.and.r(Nat.is_le(a, i), Nat.is_lt(i, Nat.add(k, a)), h)) : Gc.Le(1n+i, Nat.add(k, a))}
  +e = {Equal.trans(Nat, Nat.add(j, a), Nat.add(a, j), i, K.add.comm(j, a), K.le.sub(a, i, le)) : {Nat.add(j, a) == i : Nat}}
  (e, Li.le([j, a, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, ((%Equal.sym(Nat, Nat.add(j, a), i, e) : Gc.Le(1n+_, Nat.add(k, a)); hi), Unit{}), {==}))

def told.at(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +a: Nat, +k: Nat, +i: Nat, h: Se.Words.told(k, n, ms, m, v, a), +b: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), o: K.P2({Nat.add(Nat.sub(i, a), a) == i : Nat}, Gc.Le(1n+Nat.sub(i, a), k))) -> Lw.Has(n, ms, Nt.Mem.get(m, i), v, 1, i):
  (+e, +lt) = o
  %e : Lw.Has(n, ms, Nt.Mem.get(m, _), v, 1, _)
  told.words(k, Nat.sub(i, a), n, ms, m, v, a, h, lt, (%Equal.sym(Nat, Nat.add(Nat.sub(i, a), a), i, e) : Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, _); b))

def told.if(q: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +a: Nat, +k: Nat, +rest: H.Spots(), +i: Nat, +e: {Has.i(a, k, i) == q : Bool}, x: Se.Words.told(k, n, ms, m, v, a), +b: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i), r: Lw.Has(n, ms, Told(Here(rest, i), Nt.Mem.get(m, i)), v, 1, i)) -> Lw.Has(n, ms, Told(q || Here(rest, i), Nt.Mem.get(m, i)), v, 1, i):
  match q:
    case True{}:
      told.at(n, ms, m, v, a, k, i, x, b, off(a, k, i, e))
    case False{}:
      r

# each word, by the places
def told(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +i: Nat, h: Se.Spots.told(ps, n, ms, m, v), +b: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i)) -> Lw.Has(n, ms, Told(Here(ps, i), Nt.Mem.get(m, i)), v, 1, i):
  match ps h:
    case Nil{} _:
      b
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{x, more}:
      told.if(Has.i(a, k, i), n, ms, m, v, a, k, rest, i, {==}, x, b, told(rest, n, ms, m, v, i, more, b))

def arr(+w: Nt.Wd, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, b: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, i)) -> Lw.Has(n, ms, Arr(w), v, 1, i):
  (+lo, (+hi, (_, h))) = b
  (lo, (hi, (Unit{}, h)))

def pick(q: Bool, +w: Nt.Wd, +x: Nt.Wd, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, a: Lw.Has(n, ms, w, v, 1, i), b: Lw.Has(n, ms, x, v, 1, i)) -> Lw.Has(n, ms, Bool.pick(Nt.Wd, q, w, x), v, 1, i):
  match q:
    case True{}:
      a
    case False{}:
      b

def words(k: Nat, +a: Nat, +m: H.Mem(), +ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(Nat.add(k, a), Q.times2(13n, q)), +h: Se.Spots.told(ps, n, ms, m, v)) -> Lw.Words(Words(k, a, m, ps), n, ms, v, 1, a):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      +b = {Wa.blank(n, ms, v, q, a, fq, pg, K.le.trans(1n+a, 1n+Nat.add(p, a), Q.times2(13n, q), K.le.right(p, a), le)) : Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, a)}
      (pick(Nat.is_eq(a, 1n), Arr(Nt.Mem.get(m, 1n)), Told(Here(ps, a), Nt.Mem.get(m, a)), n, ms, v, a, arr(Nt.Mem.get(m, 1n), n, ms, v, a, b), told(ps, n, ms, m, v, a, h, b)),
        words(p, 1n+a, m, ps, n, ms, v, q, fq, pg, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, Q.times2(13n, q)); le), h))

# LEMMA: all words of this memory are those of the buffer
def whole(+q: Nat, +m: H.Mem(), +ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +h: Se.Spots.told(ps, n, ms, m, v)) -> Lw.Words(Whole(q, m, ps), n, ms, v, 1, 0n):
  words(Q.times2(13n, q), 0n, m, ps, n, ms, v, q, fq, pg, (%Equal.sym(Nat, Nat.add(Q.times2(13n, q), 0n), Q.times2(13n, q), K.add.zero(Q.times2(13n, q))) : Gc.Le(_, Q.times2(13n, q)); K.le.refl(Q.times2(13n, q))), h)

# It has the words of the places
# ------------------------------

def get(k: Nat, i: Nat, +a: Nat, +m: H.Mem(), +ps: H.Spots(), +lt: Gc.Le(1n+i, k)) -> {Nt.Mem.get(Words(k, a, m, ps), i) == Pick(m, ps, Nat.add(i, a)) : Nt.Wd}:
  match k i:
    case 0n +j:
      K.ff({Nt.Mem.get(Nil{}, j) == Pick(m, ps, Nat.add(j, a)) : Nt.Wd}, lt)
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+j):
      %K.add.succ(j, a) : {Nt.Mem.get(Words(p, 1n+a, m, ps), j) == Pick(m, ps, _) : Nt.Wd}
      get(p, j, 1n+a, m, ps, lt)

def at(+q: Nat, +m: H.Mem(), +ps: H.Spots(), +i: Nat, +lt: Gc.Le(1n+i, Q.times2(13n, q))) -> {Nt.Mem.get(Whole(q, m, ps), i) == Pick(m, ps, i) : Nt.Wd}:
  %K.add.zero(i) : {Nt.Mem.get(Whole(q, m, ps), i) == Pick(m, ps, _) : Nt.Wd}
  get(Q.times2(13n, q), i, 0n, m, ps, lt)

def here.if(+a: Nat, +n: Nat, +i: Nat, +b: Bool, +lo: Gc.Le(a, i), +hi: Gc.Le(1n+i, Nat.add(n, a))) -> {Has.i(a, n, i) || b == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(a, i), True{}, lo) : {(_ && Nat.is_lt(i, Nat.add(n, a))) || b == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(i, Nat.add(n, a)), True{}, K.le.lt(i, Nat.add(n, a), hi)) : {(True{} && _) || b == True{} : Bool}
  {==}

# a word of a place is in it
def here(ps: H.Spots(), +a: Nat, +n: Nat, +i: Nat, h: Gc.Spots.has(ps, a, n), +lo: Gc.Le(a, i), +hi: Gc.Le(1n+i, Nat.add(n, a))) -> {Here(ps, i) == True{} : Bool}:
  match ps h:
    case Nil{} e:
      Empty.absurd({False{} == True{} : Bool}, e)
    case Con{Gc.Spot{+b, +k}, +rest} Inl{Tuple{+e, +f}}:
      here.if(b, k, i, Here(rest, i), (%Equal.sym(Nat, b, a, e) : Gc.Le(_, i); lo), (%Equal.sym(Nat, b, a, e) : Gc.Le(1n+i, Nat.add(k, _)); %Equal.sym(Nat, k, n, f) : Gc.Le(1n+i, Nat.add(_, a)); hi))
    case Con{Gc.Spot{+b, +k}, +rest} Inr{h}:
      %Equal.sym(Bool, Here(rest, i), True{}, here(rest, a, n, i, h, lo, hi)) : {Has.i(b, k, i) || _ == True{} : Bool}
      K.or.t(Has.i(b, k, i))

def not.one(+i: Nat, h: Gc.Le(2n, i)) -> {Nat.is_eq(i, 1n) == False{} : Bool}:
  Wa.ne.above(1n, i, h)

# LEMMA: one word of a place
def place(+q: Nat, +m: H.Mem(), +ps: H.Spots(), +a: Nat, +n: Nat, +i: Nat, +h: Gc.Spots.has(ps, a, n), +lo: Gc.Le(a, i), +hi: Gc.Le(1n+i, Nat.add(n, a)), +low: Gc.Le(2n, i), +lt: Gc.Le(1n+i, Q.times2(13n, q))) -> {Nt.Mem.get(Whole(q, m, ps), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(Whole(q, m, ps), i), Pick(m, ps, i), at(q, m, ps, i, lt)) : {_ == Nt.Mem.get(m, i) : Nt.Wd}
  %Equal.sym(Bool, Nat.is_eq(i, 1n), False{}, not.one(i, low)) : {Bool.pick(Nt.Wd, _, Arr(Nt.Mem.get(m, 1n)), Told(Here(ps, i), Nt.Mem.get(m, i))) == Nt.Mem.get(m, i) : Nt.Wd}
  %Equal.sym(Bool, Here(ps, i), True{}, here(ps, a, n, i, h, lo, hi)) : {Told(_, Nt.Mem.get(m, i)) == Nt.Mem.get(m, i) : Nt.Wd}
  {==}

def run(k: Nat, +j: Nat, +q: Nat, +m: H.Mem(), +ps: H.Spots(), +a: Nat, +n: Nat, +h: Gc.Spots.has(ps, a, n), +lo: Gc.Le(a, j), +hi: Gc.Le(Nat.add(k, j), Nat.add(n, a)), +low: Gc.Le(2n, a), +top: Gc.Le(Nat.add(n, a), Q.times2(13n, q))) -> {Hp.Mem.words(k, Whole(q, m, ps), j) == Hp.Mem.words(k, m, j) : H.Mem()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +one = {K.le.trans(1n+j, 1n+Nat.add(p, j), Nat.add(n, a), K.le.right(p, j), hi) : Gc.Le(1n+j, Nat.add(n, a))}
      %Equal.sym(Nt.Wd, Nt.Mem.get(Whole(q, m, ps), j), Nt.Mem.get(m, j), place(q, m, ps, a, n, j, h, lo, one, K.le.trans(2n, a, j, low, lo), K.le.trans(1n+j, Nat.add(n, a), Q.times2(13n, q), one, top))) : {Con{_, Hp.Mem.words(p, Whole(q, m, ps), 1n+j)} == Con{Nt.Mem.get(m, j), Hp.Mem.words(p, m, 1n+j)} : H.Mem()}
      Equal.cong(H.Mem(), H.Mem(), z => Con{Nt.Mem.get(m, j), z}, Hp.Mem.words(p, Whole(q, m, ps), 1n+j), Hp.Mem.words(p, m, 1n+j),
        run(p, 1n+j, q, m, ps, a, n, h, K.le.trans(a, j, 1n+j, lo, K.le.right(1n, j)), (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : Gc.Le(_, Nat.add(n, a)); hi), low, top))

# LEMMA: the places of ps have the same words in both memories
def same(rs: H.Spots(), +q: Nat, +m: H.Mem(), +ps: H.Spots(), h: Re.All.had(rs, ps), i: Ap.Within(rs, 2n, Q.times2(13n, q))) -> Hp.Spots.same(rs, m, Whole(q, m, ps)):
  match rs h i:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{+x, more} Tuple{Tuple{+lo, +hi}, ins}:
      (run(n, a, q, m, ps, a, n, x, K.le.refl(a), K.le.refl(Nat.add(n, a)), lo, hi), same(rest, q, m, ps, more, ins))

# Trees
# -----

def dir(+q: Nat, +m: H.Mem(), +ps: H.Spots(), +ds: List<&2, Ar.Blk>, +lt: Gc.Le(2n, Q.times2(13n, q)), h: Ah.Dir.of(m, ds)) -> Ah.Dir.of(Whole(q, m, ps), ds):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Whole(q, m, ps), 1n), Arr(Nt.Mem.get(m, 1n)), at(q, m, ps, 1n, lt)) : Hp.Ex(Nat, max => Gc.And(Gc.Upto(max, Gc.Pages.most()), Ar.Flat.is(_, ds, max)))
  h

def tree(+q: Nat, +m: H.Mem(), +ps: H.Spots(), +shown: H.Spots(), +z: Gc.Tree, +w: Nt.Wd, +bo: {Hp.Mem.words(2n, Whole(q, m, ps), Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : H.Mem()}, +ss: Hp.Spots.same(shown, m, Whole(q, m, ps)), h: S.Holds.at(z, m, Nil{}, Nil{}, shown, Gc.At.word{w})) -> S.Holds.at(z, Whole(q, m, ps), Nil{}, Nil{}, shown, Gc.At.word{w}):
  H.keep.at(z, m, Nil{}, Nil{}, shown, Whole(q, m, ps), Nil{}, Nil{}, shown, (Unit{}, (Unit{}, ((Nil{}, {==}), ((Nil{}, {==}), bo)))), ss, (Nil{}, {==}), Gc.At.word{w}, Unit{}, h)

def holds.of(+q: Nat, +m: H.Mem(), +ps: H.Spots(), +shown: H.Spots(), +z: Gc.Tree, +w: Nt.Wd, +lt: Gc.Le(2n, Q.times2(13n, q)), +bo: {Hp.Mem.words(2n, Whole(q, m, ps), Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : H.Mem()}, +ss: Hp.Spots.same(shown, m, Whole(q, m, ps)), h: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, z, w)) -> S.Holds(Whole(q, m, ps), S.Lay{Nil{}, Nil{}}, shown, z, w):
  match h:
    case Inl{p}:
      Inl{tree(q, m, ps, shown, z, w, bo, ss, p)}
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{rep, p}}}}}:
      Inr{(ds, (dir(q, m, ps, ds, lt, d), (y, (rep, tree(q, m, ps, shown, y, w, bo, ss, p)))))}

# LEMMA: what a word holds by the bottom frame and the shown cells alone, it holds in this memory
def holds(+q: Nat, +m: H.Mem(), +ps: H.Spots(), +shown: H.Spots(), +z: Gc.Tree, +w: Nt.Wd, +lt: Gc.Le(4n, Q.times2(13n, q)), +hb: Gc.Spots.has(ps, 2n, 2n), +hs: Re.All.had(shown, ps), +i: Ap.Within(shown, 2n, Q.times2(13n, q)), h: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, z, w)) -> S.Holds(Whole(q, m, ps), S.Lay{Nil{}, Nil{}}, shown, z, w):
  holds.of(q, m, ps, shown, z, w, K.le.trans(2n, 4n, Q.times2(13n, q), {==}, lt), run(2n, 2n, q, m, ps, 2n, 2n, hb, {==}, {==}, {==}, lt), same(shown, q, m, ps, hs, i), h)

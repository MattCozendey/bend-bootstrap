# A stack has no more frames than the memory has words
# ====================================================
#
# From a frame the second word leads to the next one, so a stack that came twice to the same frame would never come to its end. LEMMA fits: the number of frames of a stack in a memory of the machine is a word.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/learn_step.bend as Lt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_watch.bend as Wa
import ./lanes_chain.bend as Ch
import ./lanes_stack.bend as Sk

def Nats() -> Data:
  List<&2, Nat>

# Different numbers under p are at most p
# ---------------------------------------

def Has(xs: Nats(), +x: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Bool.or(Nat.is_eq(y, x), Has(rest, x))

def Once(xs: Nats()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      K.P2({Has(rest, x) == False{} : Bool}, Once(rest))

def Under(xs: Nats(), +p: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(Gc.Le(1n+x, p), Under(rest, p))

def Less.if(b: Bool, +x: Nat, rest: Nats(), more: Nats()) -> Nats():
  match b:
    case True{}:
      rest
    case False{}:
      Con{x, more}

# xs without the first q
def Less(xs: Nats(), +q: Nat) -> Nats():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +rest}:
      Less.if(Nat.is_eq(x, q), x, rest, Less(rest, q))

def or.no(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def same(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      same(p)

def split(x: Nat, q: Nat) -> Gc.Alt(Gc.Le(1n+x, q), Gc.Le(q, x)):
  match x q:
    case 0n 0n:
      Inr{{==}}
    case 0n 1n+(+p):
      Inl{K.le.of_zero(p)}
    case 1n+(+y) 0n:
      Inr{{==}}
    case 1n+(+y) 1n+(+p):
      split(y, p)

def step.under(+x: Nat, +q: Nat, +ne: {Nat.is_eq(x, q) == False{} : Bool}, +l: Gc.Le(1n+x, 1n+q), h: Gc.Alt(Gc.Le(1n+x, q), Gc.Le(q, x))) -> Gc.Le(1n+x, q):
  match h:
    case Inl{a}:
      a
    case Inr{a}:
      K.ft(Gc.Le(1n+x, q), Equal.trans(Bool, True{}, Nat.is_eq(x, q), False{}, Equal.sym(Bool, Nat.is_eq(x, q), True{}, (%Li.le.eq(x, q, l, a) : {Nat.is_eq(x, _) == True{} : Bool}; same(x))), ne))

def under.not(xs: Nats(), +q: Nat, no: {Has(xs, q) == False{} : Bool}, h: Under(xs, 1n+q)) -> Under(xs, q):
  match xs no h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} n0 Tuple{+l, more}:
      +nn = {or.no(Nat.is_eq(x, q), Has(rest, q), n0) : K.P2({Nat.is_eq(x, q) == False{} : Bool}, {Has(rest, q) == False{} : Bool})}
      (step.under(x, q, K.p2.fst({Nat.is_eq(x, q) == False{} : Bool}, {Has(rest, q) == False{} : Bool}, nn), l, split(x, q)), under.not(rest, q, K.p2.snd({Nat.is_eq(x, q) == False{} : Bool}, {Has(rest, q) == False{} : Bool}, nn), more))

def under.if(b: Bool, +x: Nat, +rest: Nats(), +q: Nat, +e: {Nat.is_eq(x, q) == b : Bool}, +no: {Has(rest, x) == False{} : Bool}, +l: Gc.Le(1n+x, 1n+q), +h: Under(rest, 1n+q), +i: Under(Less(rest, q), q)) -> Under(Less.if(b, x, rest, Less(rest, q)), q):
  match b:
    case True{}:
      under.not(rest, q, (%K.eq.nat(x, q, e) : {Has(rest, _) == False{} : Bool}; no), h)
    case False{}:
      (step.under(x, q, e, l, split(x, q)), i)

def under.less(xs: Nats(), +q: Nat, o: Once(xs), h: Under(xs, 1n+q)) -> Under(Less(xs, q), q):
  match xs o h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} Tuple{no, +on} Tuple{l, +more}:
      under.if(Nat.is_eq(x, q), x, rest, q, {==}, no, l, more, under.less(rest, q, on, more))

def has.of(b: Bool, +x: Nat, +rest: Nats(), +more: Nats(), +y: Nat, +a: {Nat.is_eq(x, y) == False{} : Bool}, +r: {Has(rest, y) == False{} : Bool}, +i: {Has(more, y) == False{} : Bool}) -> {Has(Less.if(b, x, rest, more), y) == False{} : Bool}:
  match b:
    case True{}:
      r
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(x, y), False{}, a) : {Bool.or(_, Has(more, y)) == False{} : Bool}
      i

def has.if(b: Bool, +x: Nat, +rest: Nats(), +more: Nats(), +y: Nat, +h: {Bool.or(Nat.is_eq(x, y), Has(rest, y)) == False{} : Bool}, +i: {Has(more, y) == False{} : Bool}) -> {Has(Less.if(b, x, rest, more), y) == False{} : Bool}:
  +n = {or.no(Nat.is_eq(x, y), Has(rest, y), h) : K.P2({Nat.is_eq(x, y) == False{} : Bool}, {Has(rest, y) == False{} : Bool})}
  has.of(b, x, rest, more, y, K.p2.fst({Nat.is_eq(x, y) == False{} : Bool}, {Has(rest, y) == False{} : Bool}, n), K.p2.snd({Nat.is_eq(x, y) == False{} : Bool}, {Has(rest, y) == False{} : Bool}, n), i)

def has.less(xs: Nats(), +q: Nat, +y: Nat, +h: {Has(xs, y) == False{} : Bool}) -> {Has(Less(xs, q), y) == False{} : Bool}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} +h0:
      has.if(Nat.is_eq(x, q), x, rest, Less(rest, q), y, h0, has.less(rest, q, y, K.p2.snd({Nat.is_eq(x, y) == False{} : Bool}, {Has(rest, y) == False{} : Bool}, or.no(Nat.is_eq(x, y), Has(rest, y), h0))))

def once.if(b: Bool, +x: Nat, +rest: Nats(), +more: Nats(), +o: Once(rest), +i: Once(more), +no: {Has(more, x) == False{} : Bool}) -> Once(Less.if(b, x, rest, more)):
  match b:
    case True{}:
      o
    case False{}:
      (no, i)

def once.less(xs: Nats(), +q: Nat, o: Once(xs)) -> Once(Less(xs, q)):
  match xs o:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{+no, +on}:
      once.if(Nat.is_eq(x, q), x, rest, Less(rest, q), on, once.less(rest, q, on), has.less(rest, q, x, no))

def Len(+xs: Nats()) -> Nat:
  List.length(&2, Nat, xs)

def len.if(b: Bool, +x: Nat, +rest: Nats(), +more: Nats(), +i: Gc.Le(Len(rest), 1n+Len(more))) -> Gc.Le(1n+Len(rest), 1n+Len(Less.if(b, x, rest, more))):
  match b:
    case True{}:
      K.le.refl(Len(rest))
    case False{}:
      i

def len.less(xs: Nats(), +q: Nat) -> Gc.Le(Len(xs), 1n+Len(Less(xs, q))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      len.if(Nat.is_eq(x, q), x, rest, Less(rest, q), len.less(rest, q))

def zero.under(xs: Nats(), h: Under(xs, 0n)) -> Gc.Le(Len(xs), 0n):
  match xs h:
    case Nil{} _:
      {==}
    case Con{_, +rest} Tuple{x, _}:
      K.ff(Gc.Le(1n+Len(rest), 0n), x)

# LEMMA
def few(p: Nat, +xs: Nats(), +o: Once(xs), +h: Under(xs, p)) -> Gc.Le(Len(xs), p):
  match p h:
    case 0n h0:
      zero.under(xs, h0)
    case 1n+(+q) h0:
      K.le.trans(Len(xs), 1n+Len(Less(xs, q)), 1n+q, len.less(xs, q), few(q, Less(xs, q), once.less(xs, q, o), under.less(xs, q, o, h0)))

# The frames of a stack
# ---------------------

def Place(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case _:
      0n

def Places(gs: Lt.Frames()) -> Nats():
  match gs:
    case Nil{}:
      Nil{}
    case Con{Lt.Frame{p, _, _}, rest}:
      Con{p, Places(rest)}

# each address leads to the next one, and the last one to the bottom frame, which is at 2
def Chain(xs: Nats(), +m: H.Mem(), +a: Nat) -> Data:
  match xs:
    case Nil{}:
      {a == 2n : Nat}
    case Con{+p, rest}:
      K.P2({a == p : Nat}, K.P2(Gc.Le(4n, p), Chain(rest, m, Place(Nt.Mem.get(m, 1n+p)))))

def low.no(-G: Type, +p: Nat, +a: Nat, h: Gc.Le(4n, p), e: {a == 2n : Nat}, f: {a == p : Nat}) -> G:
  K.ff(G, (%e : Gc.Le(4n, _); %Equal.sym(Nat, a, p, f) : Gc.Le(4n, _); h))

# from the same address the chain is as long
def alike(xs: Nats(), ys: Nats(), +m: H.Mem(), +a: Nat, h: Chain(xs, m, a), g: Chain(ys, m, a)) -> {Len(xs) == Len(ys) : Nat}:
  match xs ys h g:
    case Nil{} Nil{} _ _:
      {==}
    case Nil{} Con{+p, +rest} e Tuple{f, Tuple{l, _}}:
      low.no({0n == 1n+Len(rest) : Nat}, p, a, l, e, f)
    case Con{+p, +rest} Nil{} Tuple{f, Tuple{l, _}} e:
      low.no({1n+Len(rest) == 0n : Nat}, p, a, l, e, f)
    case Con{+p, +us} Con{+q, +vs} Tuple{+e, Tuple{_, more}} Tuple{+f, Tuple{_, less}}:
      Equal.cong(Nat, Nat, z => 1n+z, Len(us), Len(vs), alike(us, vs, m, Place(Nt.Mem.get(m, 1n+p)), more, (%Equal.trans(Nat, q, a, p, Equal.sym(Nat, a, q, f), e) : Chain(vs, m, Place(Nt.Mem.get(m, 1n+_))); less)))

# when p is one of them, a part of the chain starts there
def Part(+xs: Nats(), +m: H.Mem(), +p: Nat) -> Data:
  Sigma<&2, &2, Nats(), ys => K.P2(Chain(ys, m, p), Gc.Le(Len(ys), Len(xs)))>

def part.next(+x: Nat, +rest: Nats(), +m: H.Mem(), +p: Nat, h: Part(rest, m, p)) -> Part(Con{x, rest}, m, p):
  (+ys, (c, l)) = h
  (ys, (c, K.le.succ(Len(ys), Len(rest), l)))

def part.if(b: Bool, +x: Nat, +rest: Nats(), +m: H.Mem(), +p: Nat, +a: Nat, +e: {Nat.is_eq(x, p) == b : Bool}, h: {Bool.or(b, Has(rest, p)) == True{} : Bool}, c: Chain(Con{x, rest}, m, a), more: {Has(rest, p) == True{} : Bool} -> Part(rest, m, p)) -> Part(Con{x, rest}, m, p):
  match b h c:
    case True{} _ Tuple{f, +d}:
      (Con{x, rest}, ((Equal.sym(Nat, x, p, K.eq.nat(x, p, e)), d), K.le.refl(1n+Len(rest))))
    case False{} h0 _:
      part.next(x, rest, m, p, more(h0))

def part(xs: Nats(), +m: H.Mem(), +p: Nat, +a: Nat, h: {Has(xs, p) == True{} : Bool}, +c: Chain(xs, m, a)) -> Part(xs, m, p):
  match xs h c:
    case Nil{} h0 _:
      K.ff(Part(Nil{}, m, p), h0)
    case Con{+x, +rest} h0 +c0:
      part.if(Nat.is_eq(x, p), x, rest, m, p, a, {==}, h0, c0, h1 => part(rest, m, p, Place(Nt.Mem.get(m, 1n+x)), h1, K.p2.snd(Gc.Le(4n, x), Chain(rest, m, Place(Nt.Mem.get(m, 1n+x))), K.p2.snd({a == x : Nat}, K.P2(Gc.Le(4n, x), Chain(rest, m, Place(Nt.Mem.get(m, 1n+x)))), c0))))

def no.part(+p: Nat, +rest: Nats(), +m: H.Mem(), -G: Type, h: Part(rest, m, p), c: Chain(Con{p, rest}, m, p)) -> G:
  (+ys, (d, +l)) = h
  +e = {alike(Con{p, rest}, ys, m, p, c, d) : {1n+Len(rest) == Len(ys) : Nat}}
  K.ff(G, Li.lin([Len(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{0n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, ((%Equal.sym(Nat, 1n+Len(rest), Len(ys), e) : Gc.Le(_, Len(rest)); l), {==})))

def new.if(b: Bool, +p: Nat, +rest: Nats(), +m: H.Mem(), e: {Has(rest, p) == b : Bool}, +c: Chain(Con{p, rest}, m, p)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      no.part(p, rest, m, {True{} == False{} : Bool}, part(rest, m, p, Place(Nt.Mem.get(m, 1n+p)), e, K.p2.snd(Gc.Le(4n, p), Chain(rest, m, Place(Nt.Mem.get(m, 1n+p))), K.p2.snd({p == p : Nat}, K.P2(Gc.Le(4n, p), Chain(rest, m, Place(Nt.Mem.get(m, 1n+p)))), c))), c)
    case False{}:
      {==}

def once(xs: Nats(), +m: H.Mem(), +a: Nat, c: Chain(xs, m, a)) -> Once(xs):
  match xs c:
    case Nil{} _:
      Unit{}
    case Con{+p, +rest} Tuple{_, Tuple{+l, +d}}:
      (new.if(Has(rest, p), p, rest, m, {==}, ({==}, (l, d))), once(rest, m, Place(Nt.Mem.get(m, 1n+p)), d))

def place.of(+w: Nt.Wd, +p: Nat, +m: H.Mem(), h: Sk.Link(p, m, w)) -> K.P2({Place(w) == p : Nat}, K.P2(Gc.Le(4n, p), Gc.Le(1n+p, Nv.Wds.length(m)))):
  ((+o, e), r) = h
  (Equal.cong(Nt.Wd, Nat, z => Place(z), w, Ch.Frame.ptr(p, o), e), r)

def ground.of(+w: Nt.Wd, h: Ch.Ground(w)) -> {Place(w) == 2n : Nat}:
  (+o, e) = h
  Equal.cong(Nt.Wd, Nat, z => Place(z), w, Ch.Frame.ptr(2n, o), e)

def Both(+gs: Lt.Frames(), +m: H.Mem(), +w: Nt.Wd) -> Data:
  K.P2(Chain(Places(gs), m, Place(w)), Under(Places(gs), Nv.Wds.length(m)))

def both.next(+p: Nat, +h: U32, +fork: Bool, +hs: Lt.Frames(), +m: H.Mem(), +w: Nt.Wd, l: K.P2({Place(w) == p : Nat}, K.P2(Gc.Le(4n, p), Gc.Le(1n+p, Nv.Wds.length(m)))), i: Both(hs, m, Nt.Mem.get(m, 1n+p))) -> Both(Con{Lt.Frame{p, h, fork}, hs}, m, w):
  (e, (l4, lm)) = l
  (c, u) = i
  ((e, (l4, c)), (lm, u))

def both(fs: S.Frames(), gs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, fo: Sk.Follows(fs, gs, n, ms, m, y, shown, w)) -> Both(gs, m, w):
  match fs gs fo:
    case Nil{} Nil{} g:
      (ground.of(w, g), Unit{})
    case Con{_, +rest} Con{Lt.Frame{+p, +h, +fork}, +hs} Tuple{Tuple{_, l}, Tuple{_, more}}:
      both.next(p, h, fork, hs, m, w, place.of(w, p, m, l), both(rest, hs, n, ms, m, y, shown, Nt.Mem.get(m, 1n+p), more))
    case Nil{} Con{_, _} x:
      Empty.absurd(Both(gs, m, w), x)
    case Con{_, _} Nil{} x:
      Empty.absurd(Both(gs, m, w), x)

def forks.le(gs: Lt.Frames()) -> Gc.Le(Lt.Forks(gs), Len(Places(gs))):
  match gs:
    case Nil{}:
      {==}
    case Con{Lt.Frame{_, _, True{}}, +rest}:
      forks.le(rest)
    case Con{Lt.Frame{_, _, False{}}, +rest}:
      K.le.succ(Lt.Forks(rest), Len(Places(rest)), forks.le(rest))

# LEMMA
def fits(+fs: S.Frames(), +gs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +fo: Sk.Follows(fs, gs, n, ms, m, y, shown, w)) -> Pc.Fits(Lt.Forks(gs)):
  +xs = Places(gs)
  +len = Nv.Wds.length(m)
  +p = Q.times2(13n, q)
  +b = {both(fs, gs, n, ms, m, y, shown, w, fo) : Both(gs, m, w)}
  +le = {K.le.trans(Lt.Forks(gs), len, p, K.le.trans(Lt.Forks(gs), Len(xs), len, forks.le(gs), few(len, xs, once(xs, m, Place(w), K.p2.fst(Chain(xs, m, Place(w)), Under(xs, len), b)), K.p2.snd(Chain(xs, m, Place(w)), Under(xs, len), b))), Wa.long(m, n, ms, v, q, fq, pg, ws)) : Gc.Le(Lt.Forks(gs), p)}
  N.fits.le(Nu.n32(), Lt.Forks(gs), p, le, N.fits.more(Nu.n29(), 3n, p, D.fits.times2(13n, Nu.n16(), q, fq)))

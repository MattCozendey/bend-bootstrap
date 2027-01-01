# A lane at its call: what it sees is in the memory of that time
# =================================================================
#
# N.Helper.far of ./lanes_now.bend. The state says that all places of now are in the memory of now (N.Cells.real). So a lane that comes to a call has this clause there, and it stays when the host gives more memory and others make places in it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def within.app(ps: Spots(), +qs: Spots(), +hi: Nat, h: Ap.Within(Ap.app(ps, qs), 0n, hi)) -> Gc.And(Ap.Within(ps, 0n, hi), Ap.Within(qs, 0n, hi)):
  match ps h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, t}:
      +r = {within.app(rest, qs, hi, t) : Gc.And(Ap.Within(rest, 0n, hi), Ap.Within(qs, 0n, hi))}
      ((c, L.fst(Ap.Within(rest, 0n, hi), Ap.Within(qs, 0n, hi), r)), L.snd(Ap.Within(rest, 0n, hi), Ap.Within(qs, 0n, hi), r))

def within.join(ps: Spots(), +qs: Spots(), +hi: Nat, a: Ap.Within(ps, 0n, hi), b: Ap.Within(qs, 0n, hi)) -> Ap.Within(Ap.app(ps, qs), 0n, hi):
  match ps a:
    case Nil{} _:
      b
    case Con{Gc.Spot{+x, +n}, +rest} Tuple{c, t}:
      (c, within.join(rest, qs, hi, t, b))

def within.own.if(q: Bool, +rest: Lanes(), +y: Rt.Layout, +l: Nat, +hi: Nat, +s: S.Space, +s2: S.Space, e: Ap.Next(rest, l, s2, s, q), a: Ap.Within(S.Space.spans(y, s2), 0n, hi), go: Ap.Of(rest, l, s) -> Ap.Within(S.Space.spans(y, s), 0n, hi)) -> Ap.Within(S.Space.spans(y, s), 0n, hi):
  match q:
    case True{}:
      %K.some.inj(S.Space, s2, s, e) : Ap.Within(S.Space.spans(y, _), 0n, hi)
      a
    case False{}:
      go(e)

def within.own(ss: Lanes(), +l: Nat, +y: Rt.Layout, +hi: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: Ap.Within(S.Spaces.spans(ss, y), 0n, hi)) -> Ap.Within(S.Space.spans(y, s), 0n, hi):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, Ap.Within(S.Space.spans(y, s), 0n, hi), s, e)
    case Con{S.Lane{+k, +s2}, +rest} +h:
      +r = {within.app(S.Space.spans(y, s2), S.Spaces.spans(rest, y), hi, h) : Gc.And(Ap.Within(S.Space.spans(y, s2), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi))}
      within.own.if(Nat.is_eq(k, l), rest, y, l, hi, s, s2, e, L.fst(Ap.Within(S.Space.spans(y, s2), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi), r), g => within.own(rest, l, y, hi, s, g, L.snd(Ap.Within(S.Space.spans(y, s2), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi), r)))

def within.few(js: Spots(), +qs: Spots(), +hi: Nat, h: Ap.Within(Ap.app(js, qs), 0n, hi)) -> Ap.Within(qs, 0n, hi):
  L.snd(Ap.Within(js, 0n, hi), Ap.Within(qs, 0n, hi), within.app(js, qs, hi, h))

def size.same(+u: Mm.Buffers, +v: Mm.Buffers, +n: U32, +e: Sc.Buffer.same(u, v, 1), h: {W.Size(v, 1) == Some{n} : Maybe<&2, U32>}) -> {W.Size(u, 1) == Some{n} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e) : {Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), _) == Some{n} : Maybe<&2, U32>}
  h

# the memory has whole pages: what the host gives
def Whole(+bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, q => N.Pages.are(bs, 1, q))

def whole.same(+u: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, v, 1), h: Whole(v)) -> Whole(u):
  match h:
    case Tuple{+q, Tuple{a, b}}:
      (q, (a, size.same(u, v, U32.mul(q, 16384), e, b)))

# and the cells of the state are there
def Held(+y: Rt.Layout, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.And(N.Cells.real(y, bs, cs), Whole(bs))

def far.of(l: Nat, +y: Rt.Layout, +u: Mm.Buffers, +ks: Spots(), +s: S.Space, w: Whole(u), h: Hp.Ex(U32, n => Gc.And({W.Size(u, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(Ap.app(ks, S.Space.spans(y, s)), 0n, U32.to_nat(U32.shrn(n, 1n)))))) -> N.Helper.far(l, y, u, ks, s):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      (w, h)

# LEMMA. cs: the cells of the state with the buffers bs, u: what the lane l sees at its call
def far(+y: Rt.Layout, cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +u: Mm.Buffers, +ks: Spots(), +s: S.Space, +e: Sc.Buffer.same(u, bs, 1), mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), +of: Ap.Of(N.Cells.lanes(cs), l, s), re: Held(y, bs, cs)) -> N.Helper.far(l, y, u, ks, s):
  match cs mr of re:
    case S.Cells{_, +shown, +notes, +ss} Tuple{+js, +q} +of Tuple{Tuple{_, Tuple{+n, Tuple{z, +w}}}, wh}:
      +hi = U32.to_nat(U32.shrn(n, 1n))
      +sp = S.Spaces.spans(ss, y)
      +r = {within.app(shown, Ap.app(notes, sp), hi, w) : Gc.And(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, sp), 0n, hi))}
      +t = {within.app(notes, sp, hi, L.snd(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, sp), 0n, hi), r)) : Gc.And(Ap.Within(notes, 0n, hi), Ap.Within(sp, 0n, hi))}
      far.of(l, y, u, ks, s, whole.same(u, bs, e, wh), (n, (size.same(u, bs, n, e, z), within.join(ks, S.Space.spans(y, s), hi, within.few(js, ks, hi, (%q : Ap.Within(_, 0n, hi); L.fst(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, sp), 0n, hi), r))), within.own(ss, l, y, hi, s, of, L.snd(Ap.Within(notes, 0n, hi), Ap.Within(sp, 0n, hi), t))))))

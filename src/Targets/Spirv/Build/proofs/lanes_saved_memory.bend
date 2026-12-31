# The memory of the others is as before, when a lane wrote only its own
# =====================================================================
#
# For Saved.law of ./lanes_saved.bend. LEMMA place: the words of a place that is apart from the spans of the lane are the same in both buffers. LEMMA rest: so it is for what is shown, the notes, and the spans of each other lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Places
# ------

def no.le(x: Nat, y: Nat, h: Gc.Le(1n+y, x)) -> No(Nat.is_le(x, y)):
  match x y h:
    case 0n _ h:
      K.ff(No(Nat.is_le(0n, y)), h)
    case 1n+_ 0n _:
      {==}
    case 1n+a 1n+b h:
      no.le(a, b, h)

def no.lt(x: Nat, y: Nat, h: Gc.Le(y, x)) -> No(Nat.is_lt(x, y)):
  match x y h:
    case 0n 0n _:
      {==}
    case 0n 1n+b h:
      K.ff(No(Nat.is_lt(0n, 1n+b)), h)
    case 1n+_ 0n _:
      {==}
    case 1n+a 1n+b h:
      no.lt(a, b, h)

def and.l(a: Bool, b: Bool, h: No(a)) -> No(a && b):
  match a:
    case False{}:
      {==}
    case True{}:
      K.ft(No(b), h)

def and.r(a: Bool, b: Bool, h: No(b)) -> No(a && b):
  match a:
    case False{}:
      {==}
    case True{}:
      h

def or.no(a: Bool, b: Bool, h: No(a), g: No(b)) -> No(a || b):
  match a:
    case False{}:
      g
    case True{}:
      K.ft(No(True{}), h)

def left(+a: Nat, +n: Nat, +b: Nat, +p: Nat, +l: Gc.Le(1n+p, Nat.double(n)), +e: Gc.Le(Nat.add(n, a), b)) -> Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.double(b)):
  Li.le([a, n, b, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{3n}}, Li.E.d{Li.E.v{1n}}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{3n}}}, Li.E.d{Li.E.v{2n}}, (l, (e, (e, Unit{}))), {==})

def right(+a: Nat, +b: Nat, +k: Nat, +p: Nat, +e: Gc.Le(Nat.add(k, b), a)) -> Gc.Le(Nat.add(Nat.double(b), Nat.double(k)), Nat.add(Nat.double(a), p)):
  Li.le([a, b, k, p], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.d{Li.E.v{2n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{3n}}, (e, (e, Unit{})), {==})

# x: twice a and p more, where p is less than twice n. The place (b, k) is apart from (a, n)
def miss(+a: Nat, +n: Nat, +b: Nat, +k: Nat, +p: Nat, +l: Gc.Le(1n+p, Nat.double(n)), h: Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(k, b), a))) ->
  No(Nat.is_le(Nat.double(b), Nat.add(Nat.double(a), p)) && Nat.is_lt(Nat.add(Nat.double(a), p), Nat.add(Nat.double(b), Nat.double(k)))):
  match h:
    case Inl{+e}:
      and.l(Nat.is_le(Nat.double(b), Nat.add(Nat.double(a), p)), Nat.is_lt(Nat.add(Nat.double(a), p), Nat.add(Nat.double(b), Nat.double(k))), no.le(Nat.double(b), Nat.add(Nat.double(a), p), left(a, n, b, p, l, e)))
    case Inr{+e}:
      and.r(Nat.is_le(Nat.double(b), Nat.add(Nat.double(a), p)), Nat.is_lt(Nat.add(Nat.double(a), p), Nat.add(Nat.double(b), Nat.double(k))), no.lt(Nat.add(Nat.double(a), p), Nat.add(Nat.double(b), Nat.double(k)), right(a, b, k, p, e)))

def free.spots(ls: List<&2, Gc.Spot>, +a: Nat, +n: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.double(a), p) : Nat}, +l: Gc.Le(1n+p, Nat.double(n)), h: Hp.Spots.apart(ls, a, n)) -> No(Zo.Zones.have(Sa.Spots(ls), T.Touch{True{}, 1, j})):
  match ls h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{x, r}:
      or.no(Zo.Zone.has(Zo.Zone{True{}, 1, Nat.double(b), Nat.double(k)}, T.Touch{True{}, 1, j}), Zo.Zones.have(Sa.Spots(rest), T.Touch{True{}, 1, j}),
        (%Equal.sym(Nat, U32.to_nat(j), Nat.add(Nat.double(a), p), e) : No(Nat.is_le(Nat.double(b), _) && Nat.is_lt(_, Nat.add(Nat.double(b), Nat.double(k)))); miss(a, n, b, k, p, l, x)), free.spots(rest, a, n, p, j, e, l, r))

def free.arrays(l: Nat, +ys: Zo.Zones(), +j: U32, h: No(Zo.Zones.have(ys, T.Touch{True{}, 1, j}))) -> No(Zo.Zones.have(List.append(&2, Zo.Zone, Sa.Arrays(l), ys), T.Touch{True{}, 1, j})):
  match l:
    case 0n:
      h
    case 1n+_:
      h

# no word of the place is one that the lane may write
def free(+l: Nat, +y: Rt.Layout, +two: Nat, +s: S.Space, +a: Nat, +n: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.double(a), p) : Nat}, +k: Gc.Le(1n+p, Nat.double(n)), h: Hp.Spots.apart(S.Space.spans(y, s), a, n)) -> No(Tt.Writes(Sa.Mine(l, y, two, s), 1, j)):
  free.arrays(l, Sa.Spots(S.Space.spans(y, s)), j, free.spots(S.Space.spans(y, s), a, n, p, j, e, k, h))

def not.have(b: Bool, +c: Bool, +e: No(c), h: Yes(b) -> Yes(c)) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, c, False{}, Equal.sym(Bool, c, True{}, h({==})), e)

# LEMMA, for one word
def word(+zs: Zo.Zones(), +l: Nat, +y: Rt.Layout, +two: Nat, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +p: Nat, +keep: Sa.Keeps(zs, u, w), +mine: Yes(Tt.Zones.within(zs, Sa.Mine(l, y, two, s))), +f: Pc.Fits(Nat.add(Nat.double(a), p)), +k: Gc.Le(1n+p, Nat.double(n)),
  h: Hp.Spots.apart(S.Space.spans(y, s), a, n)) -> Sp.Same(u, w, 1, Gr.U(Nat.add(Nat.double(a), p))):
  +j = Gr.U(Nat.add(Nat.double(a), p))
  Pl.keeps(zs, u, w, 1, j, not.have(Tt.Writes(zs, 1, j), Tt.Writes(Sa.Mine(l, y, two, s), 1, j), free(l, y, two, s, a, n, p, j, Pc.to.u(Nat.add(Nat.double(a), p), f), k, h), g => Tt.have.within(zs, Sa.Mine(l, y, two, s), T.Touch{True{}, 1, j}, mine, g)), keep, {==})

def flip(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, h: Sp.Same(u, w, 1, j)) -> {Me.Read(u, 1, j) == Me.Read(w, 1, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{a, _}:
      Equal.sym(Maybe<&2, U32>, Me.Read(w, 1, j), Me.Read(u, 1, j), a)

def words(m: Nat, +zs: Zo.Zones(), +l: Nat, +y: Rt.Layout, +two: Nat, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +keep: Sa.Keeps(zs, u, w), +mine: Yes(Tt.Zones.within(zs, Sa.Mine(l, y, two, s))), +f: Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))), +k: Gc.Le(m, Nat.double(n)),
  +h: Hp.Spots.apart(S.Space.spans(y, s), a, n)) -> S.Words.both(m, u, 1, Nat.double(a), w, 1, Nat.double(a)):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      +lp = K.le.trans(p, 1n+p, Nat.double(n), Tt.le.next(p), k)
      (flip(u, w, Gr.U(Nat.add(Nat.double(a), p)), word(zs, l, y, two, s, u, w, a, n, p, keep, mine, Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), p), Nat.add(Nat.double(a), Nat.double(n)), K.le.mono(Nat.double(a), p, Nat.double(n), lp), f), k, h)),
        words(p, zs, l, y, two, s, u, w, a, n, keep, mine, f, lp, h))

# LEMMA. The place is in the memory, whose words have numbers of 32 bits
def place(+zs: Zo.Zones(), +l: Nat, +y: Rt.Layout, +two: Nat, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +keep: Sa.Keeps(zs, u, w), +mine: Yes(Tt.Zones.within(zs, Sa.Mine(l, y, two, s))), +f: Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))), +h: Hp.Spots.apart(S.Space.spans(y, s), a, n)) ->
  S.Words.both(Nat.double(n), u, 1, Nat.double(a), w, 1, Nat.double(a)):
  words(Nat.double(n), zs, l, y, two, s, u, w, a, n, keep, mine, f, Li.le([Nat.double(n)], Nil{}, Li.E.v{0n}, Li.E.v{0n}, Unit{}, {==}), h)

# each place has numbers of 32 bits
def Fit(ps: List<&2, Gc.Spot>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))), Fit(rest))

# LEMMA: all places of a list that is apart from the spans of the lane
def places(ps: List<&2, Gc.Spot>, +zs: Zo.Zones(), +l: Nat, +y: Rt.Layout, +two: Nat, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +keep: Sa.Keeps(zs, u, w), +mine: Yes(Tt.Zones.within(zs, Sa.Mine(l, y, two, s))), f: Fit(ps), h: Ap.Apart(ps, S.Space.spans(y, s))) -> Se.Spots.both(ps, u, w):
  match ps f h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{f1, f2} Tuple{+h1, h2}:
      (place(zs, l, y, two, s, u, w, a, n, keep, mine, f1, h1), places(rest, zs, l, y, two, s, u, w, keep, mine, f2, h2))

def rest.of(+zs: Zo.Zones(), +l: Nat, +y: Rt.Layout, +two: Nat, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +s: S.Space, +t: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +keep: Sa.Keeps(zs, u, w), +mine: Yes(Tt.Zones.within(zs, Sa.Mine(l, y, two, s))), +f1: Fit(shown), +f2: Fit(notes), +f3: Fit(S.Space.spans(y, t)),
  h: Gc.And(Ap.Apart(shown, S.Space.spans(y, s)), Gc.And(Ap.Apart(notes, S.Space.spans(y, s)), Ap.Other(y, s, t)))) -> Gc.And(Se.Spots.both(shown, u, w), Gc.And(Se.Spots.both(notes, u, w), Se.Spots.both(S.Space.spans(y, t), u, w))):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (places(shown, zs, l, y, two, s, u, w, keep, mine, f1, a), (places(notes, zs, l, y, two, s, u, w, keep, mine, f2, b), places(S.Space.spans(y, t), zs, l, y, two, s, u, w, keep, mine, f3, c)))

# LEMMA: what is shown, the notes, and the spans of another lane i with the memory t
def rest(+zs: Zo.Zones(), +l: Nat, +i: Nat, +y: Rt.Layout, +two: Nat, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +s: S.Space, +t: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +keep: Sa.Keeps(zs, u, w), +mine: Yes(Tt.Zones.within(zs, Sa.Mine(l, y, two, s))),
  +ne: {Nat.is_eq(l, i) == False{} : Bool}, +el: Ap.Of(ss, l, s), +ei: Ap.Of(ss, i, t), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +f1: Fit(shown), +f2: Fit(notes), +f3: Fit(S.Space.spans(y, t))) ->
  Gc.And(Se.Spots.both(shown, u, w), Gc.And(Se.Spots.both(notes, u, w), Se.Spots.both(S.Space.spans(y, t), u, w))):
  rest.of(zs, l, y, two, shown, notes, s, t, u, w, keep, mine, f1, f2, f3, Ap.alone(y, m, shown, notes, ss, l, i, s, t, ne, el, ei, fine))

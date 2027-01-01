# Who has a word of the memory in the deal
# ========================================
#
# For the touches of a lane (./lanes_stay_mine.bend). The places of ./lanes_stay_places.bend give each word of the memory to a lane, or to nobody. Here: a word of a place that one lane has alone (Owned) is in the zones of this lane, both halves of it, to read and to
# write (LEMMA zones). And which words these are: those of its space (LEMMA space), a note that it has (LEMMA note), and the free ones of its piece (LEMMA free).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_deal.bend as Ld
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Spots() -> Data:
  List<&2, Gc.Spot>

# the word w of 64 bits is in the place
def Inside(s: Gc.Spot, +w: Nat) -> Data:
  match s:
    case Gc.Spot{+a, +n}:
      Gc.And(Gc.Le(a, w), Gc.Le(1n+w, Nat.add(n, a)))

def Whole(s: Gc.Spot, +l: Nat) -> C.Parts():
  match s:
    case Gc.Spot{_, n}:
      [C.Part{Nat.double(n), 1n+l}]

# the lane l alone has a place with the word w
def Owned(xs: Dd.Places(), +l: Nat, +w: Nat) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{Dd.Place{+s, +ps}, rest}:
      Gc.Alt(Gc.And({ps == Whole(s, l) : C.Parts()}, Inside(s, w)), Owned(rest, l, w))

# the word i of 32 bits is a half of w
def Half(+i: U32, +w: Nat) -> Data:
  Gc.And(Gc.Le(Nat.double(w), U32.to_nat(i)), Gc.Le(1n+U32.to_nat(i), Nat.double(1n+w)))

# The zones
# ---------

def write(v: Bool) -> Yes(Bool.not(v) || True{}):
  match v:
    case True{}:
      {==}
    case False{}:
      {==}

def half.top(+i: U32, +a: Nat, +n: Nat, +w: Nat, +h: Gc.Le(1n+w, Nat.add(n, a)), +g: Gc.Le(1n+U32.to_nat(i), Nat.double(1n+w))) -> Yes(Nat.is_lt(U32.to_nat(i), Nat.add(Nat.double(a), Nat.double(n)))):
  %Db.double.add(a, n) : Yes(Nat.is_lt(U32.to_nat(i), _))
  %K.add.comm(n, a) : Yes(Nat.is_lt(U32.to_nat(i), Nat.double(_)))
  K.le.lt(U32.to_nat(i), Nat.double(Nat.add(n, a)), K.le.trans(1n+U32.to_nat(i), Nat.double(1n+w), Nat.double(Nat.add(n, a)), g, K.double.le(1n+w, Nat.add(n, a), h)))

def half(+v: Bool, +i: U32, +a: Nat, +n: Nat, +w: Nat, p: Gc.And(Gc.Le(a, w), Gc.Le(1n+w, Nat.add(n, a))), h: Half(i, w)) -> Yes(Zo.Zone.has(Zo.Zone{True{}, 1, Nat.double(a), Nat.double(n)}, T.Touch{v, 1, i})):
  match p h:
    case Tuple{+la, +lb} Tuple{+ha, +hb}:
      K.and.i(Bool.not(v) || True{}, Nat.is_le(Nat.double(a), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(Nat.double(a), Nat.double(n))), write(v),
        K.and.i(Nat.is_le(Nat.double(a), U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), Nat.add(Nat.double(a), Nat.double(n))), K.le.trans(Nat.double(a), Nat.double(w), U32.to_nat(i), K.double.le(a, w, la), ha), half.top(i, a, n, w, lb, hb)))

def first(+l: Nat, +f: Bool, +d: D.Deal, +t: T.Touch, +h: Yes(Zo.Zone.has(D.Deal.zone(d, True{}), t))) -> Yes(Zo.Zones.have(D.Give(Nat.is_eq(l, l), f, d, Nil{}), t)):
  %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : Yes(Zo.Zones.have(D.Give(_, f, d, Nil{}), t))
  Bo.or.l(Zo.Zone.has(D.Deal.zone(d, True{}), t), False{}, h)

def one(s: Gc.Spot, +l: Nat, +w: Nat, +v: Bool, +i: U32, +ds: D.Deals(), p: Inside(s, w), +h: Half(i, w)) -> Yes(Zo.Zones.have(D.Zones(l, List.append(&2, D.Deal, Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s)), Whole(s, l)}), ds)), T.Touch{v, 1, i})):
  match s p:
    case Gc.Spot{+a, +n} p:
      Dd.zones.more([D.Deal{1, Nat.double(a), Nat.double(n), 1n+l}], ds, l, T.Touch{v, 1, i}, first(l, False{}, D.Deal{1, Nat.double(a), Nat.double(n), 1n+l}, T.Touch{v, 1, i}, half(v, i, a, n, w, p, h)))

def place(s: Gc.Spot, +ps: C.Parts(), +rest: Dd.Places()) -> {Cu.Dealt(Dd.Mem(Con{Dd.Place{s, ps}, rest})) == List.append(&2, D.Deal, Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s)), ps}), Cu.Dealt(Dd.Mem(rest))) : D.Deals()}:
  match s:
    case Gc.Spot{+a, +n}:
      {==}

def memory(xs: Dd.Places(), +l: Nat, +w: Nat, +v: Bool, +i: U32, o: Owned(xs, l, w), +h: Half(i, w)) -> Yes(Zo.Zones.have(D.Zones(l, Cu.Dealt(Dd.Mem(xs))), T.Touch{v, 1, i})):
  match xs o:
    case Nil{} o:
      Empty.absurd(Yes(False{}), o)
    case Con{Dd.Place{+s, +ps}, +rest} Inl{Tuple{+e, +p}}:
      %Equal.sym(D.Deals(), Cu.Dealt(Dd.Mem(Con{Dd.Place{s, ps}, rest})), List.append(&2, D.Deal, Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s)), ps}), Cu.Dealt(Dd.Mem(rest))), place(s, ps, rest)) : Yes(Zo.Zones.have(D.Zones(l, _), T.Touch{v, 1, i}))
      %Equal.sym(C.Parts(), ps, Whole(s, l), e) : Yes(Zo.Zones.have(D.Zones(l, List.append(&2, D.Deal, Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s)), _}), Cu.Dealt(Dd.Mem(rest)))), T.Touch{v, 1, i}))
      one(s, l, w, v, i, Cu.Dealt(Dd.Mem(rest)), p, h)
    case Con{Dd.Place{+s, +ps}, +rest} Inr{o}:
      %Equal.sym(D.Deals(), Cu.Dealt(Dd.Mem(Con{Dd.Place{s, ps}, rest})), List.append(&2, D.Deal, Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s)), ps}), Cu.Dealt(Dd.Mem(rest))), place(s, ps, rest)) : Yes(Zo.Zones.have(D.Zones(l, _), T.Touch{v, 1, i}))
      De.behind(Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s)), ps}), Cu.Dealt(Dd.Mem(rest)), l, T.Touch{v, 1, i}, memory(rest, l, w, v, i, o, h))

# LEMMA
def zones(+t: N.Turn, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +l: Nat, +w: Nat, +v: Bool, +i: U32, s: De.Shaped(t, code, arr, xs, ds), o: Owned(xs, l, w), +h: Half(i, w)) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{v, 1, i})):
  match s:
    case Tuple{+e, _}:
      %Equal.sym(D.Deals(), ds, Cu.Dealt(De.Cuts(t, code, arr, xs)), e) : Yes(Zo.Zones.have(D.Zones(l, _), T.Touch{v, 1, i}))
      +two = M.Turn.two(t)
      De.behind(C.Row(C.Control(two, De.Bank(t), Gr.U(M.Turn.w(t))), 0, 0n), Con{D.Deal{3, 0n, code, 0n}, Con{D.Deal{2, 0n, arr, 1n}, Cu.Dealt(Dd.Mem(xs))}}, l, T.Touch{v, 1, i},
        De.behind([D.Deal{3, 0n, code, 0n}, D.Deal{2, 0n, arr, 1n}], Cu.Dealt(Dd.Mem(xs)), l, T.Touch{v, 1, i}, memory(xs, l, w, v, i, o, h)))

# Which words
# -----------

def front(xs: Dd.Places(), +ys: Dd.Places(), +l: Nat, +w: Nat, o: Owned(xs, l, w)) -> Owned(Ld.And(xs, ys), l, w):
  match xs o:
    case Nil{} o:
      Empty.absurd(Owned(ys, l, w), o)
    case Con{Dd.Place{+s, +ps}, +rest} Inl{o}:
      Inl{o}
    case Con{Dd.Place{+s, +ps}, +rest} Inr{o}:
      Inr{front(rest, ys, l, w, o)}

def back(xs: Dd.Places(), +ys: Dd.Places(), +l: Nat, +w: Nat, o: Owned(ys, l, w)) -> Owned(Ld.And(xs, ys), l, w):
  match xs:
    case Nil{}:
      o
    case Con{Dd.Place{+s, +ps}, +rest}:
      Inr{back(rest, ys, l, w, o)}

def whole(xs: Spots(), +l: Nat, +w: Nat, h: S.In(xs, w, 1n)) -> Owned(Ld.Whole(xs, 1n+l), l, w):
  match xs h:
    case Nil{} h:
      h
    case Con{Gc.Spot{+a, +n}, +rest} Inl{p}:
      Inl{({==}, p)}
    case Con{Gc.Spot{+a, +n}, +rest} Inr{h}:
      Inr{whole(rest, l, w, h)}

def space.if(q: Bool, +k: Nat, +u: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +w: Nat, +e: {Nat.is_eq(k, l) == q : Bool}, h: {Bool.pick(Maybe<&2, S.Space>, q, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}, +i: S.In(S.Space.spans(y, s), w, 1n),
  go: @g: {S.Spaces.of(rest, l) == Some{s} : Maybe<&2, S.Space>} -> Owned(Ld.Lanes(rest, y), l, w)) -> Owned(Ld.And(Ld.Whole(S.Space.spans(y, u), 1n+k), Ld.Lanes(rest, y)), l, w):
  match q:
    case True{}:
      %Equal.sym(Nat, k, l, K.eq.nat(k, l, e)) : Owned(Ld.And(Ld.Whole(S.Space.spans(y, u), 1n+_), Ld.Lanes(rest, y)), l, w)
      %Equal.sym(S.Space, u, s, K.some.inj(S.Space, u, s, h)) : Owned(Ld.And(Ld.Whole(S.Space.spans(y, _), 1n+l), Ld.Lanes(rest, y)), l, w)
      front(Ld.Whole(S.Space.spans(y, s), 1n+l), Ld.Lanes(rest, y), l, w, whole(S.Space.spans(y, s), l, w, i))
    case False{}:
      back(Ld.Whole(S.Space.spans(y, u), 1n+k), Ld.Lanes(rest, y), l, w, go(h))

# LEMMA: the words of its space
def space(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +w: Nat, h: {S.Spaces.of(ss, l) == Some{s} : Maybe<&2, S.Space>}, +i: S.In(S.Space.spans(y, s), w, 1n)) -> Owned(Ld.Lanes(ss, y), l, w):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Empty, s, h)
    case Con{S.Lane{+k, +u}, +rest}:
      space.if(Nat.is_eq(k, l), k, u, rest, y, l, s, w, {==}, h, i, g => space(rest, y, l, s, w, g, i))

def note.parts(c: Bool, +x: Pl.Notes, +b: Bool, +a: Nat, +n: Nat, +l: Nat, +e: {Nat.is_eq(n, S.Record.words()) == c : Bool}, +ne: {Nat.is_eq(n, S.Record.words()) == False{} : Bool}, +f: {Pl.Alone(x, a) == 1n+l : Nat}) -> {Bool.pick(C.Parts(), c, Pl.Record(x, b, a), [C.Part{Nat.double(n), Pl.Alone(x, a)}]) == [C.Part{Nat.double(n), 1n+l}] : C.Parts()}:
  match c:
    case True{}:
      K.ft({Pl.Record(x, b, a) == [C.Part{Nat.double(n), 1n+l}] : C.Parts()}, Equal.trans(Bool, True{}, Nat.is_eq(n, S.Record.words()), False{}, Equal.sym(Bool, Nat.is_eq(n, S.Record.words()), True{}, e), ne))
    case False{}:
      Equal.cong(Nat, C.Parts(), z => [C.Part{Nat.double(n), z}], Pl.Alone(x, a), 1n+l, f)

# LEMMA: a note that is no record, and that the state gives to this lane
def note(xs: Spots(), +x: Pl.Notes, +b: Bool, +a: Nat, +n: Nat, +l: Nat, +w: Nat, h: N.Notes.have(xs, Gc.Spot{a, n}), +ne: {Nat.is_eq(n, S.Record.words()) == False{} : Bool}, +f: {Pl.Alone(x, a) == 1n+l : Nat}, +p: Inside(Gc.Spot{a, n}, w)) -> Owned(Pl.Noted(xs, x, b), l, w):
  match xs h:
    case Nil{} h:
      h
    case Con{+s, +rest} Inl{+e}:
      %Equal.sym(Gc.Spot, s, Gc.Spot{a, n}, e) : Owned(Pl.Noted(Con{_, rest}, x, b), l, w)
      Inl{(note.parts(Nat.is_eq(n, S.Record.words()), x, b, a, n, l, {==}, ne, f), p)}
    case Con{+s, +rest} Inr{h}:
      Inr{note(rest, x, b, a, n, l, w, h, ne, f, p)}

def free.if(q: Bool, +v: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +l: Nat, +w: Nat, o: Owned(Pl.Free(v, ps, k, p, c), l, w)) -> Owned(Bool.pick(Dd.Places(), q, Con{Dd.Place{Gc.Spot{v, 1n}, [C.Part{2n, Pl.Free.who(k, p, c, v)}]}, Pl.Free(v, ps, k, p, c)}, Pl.Free(v, ps, k, p, c)), l, w):
  match q:
    case True{}:
      Inr{o}
    case False{}:
      o

def free.here(+v: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +l: Nat, +m: Yes(S.Spots.miss(ps, Gc.Spot{v, 1n})), +f: {Pl.Free.who(k, p, c, v) == 1n+l : Nat}) -> Owned(Pl.Free(1n+v, ps, k, p, c), l, v):
  %Equal.sym(Bool, S.Spots.miss(ps, Gc.Spot{v, 1n}), True{}, m) : Owned(Bool.pick(Dd.Places(), _, Con{Dd.Place{Gc.Spot{v, 1n}, [C.Part{2n, Pl.Free.who(k, p, c, v)}]}, Pl.Free(v, ps, k, p, c)}, Pl.Free(v, ps, k, p, c)), l, v)
  Inl{(Equal.cong(Nat, C.Parts(), z => [C.Part{2n, z}], Pl.Free.who(k, p, c, v), 1n+l, f), (K.le.refl(v), K.le.refl(v)))}

def free.at(q: Bool, +v: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +l: Nat, +w: Nat, +e: {Nat.is_eq(w, v) == q : Bool}, +h: Yes(Nat.is_lt(w, 1n+v)), +m: Yes(S.Spots.miss(ps, Gc.Spot{w, 1n})), +f: {Pl.Free.who(k, p, c, w) == 1n+l : Nat}, go: @g: Yes(Nat.is_lt(w, v)) -> Owned(Pl.Free(v, ps, k, p, c), l, w)) -> Owned(Pl.Free(1n+v, ps, k, p, c), l, w):
  match q:
    case True{}:
      %K.eq.nat(w, v, e) : Owned(Pl.Free(1n+_, ps, k, p, c), l, w)
      free.here(w, ps, k, p, c, l, m, f)
    case False{}:
      free.if(S.Spots.miss(ps, Gc.Spot{v, 1n}), v, ps, k, p, c, l, w, go(K.lt.before(w, v, h, e)))

# LEMMA: a word in no place
def free(n: Nat, +ps: Spots(), +k: Nat, +p: U32, +c: U32, +l: Nat, +w: Nat, +h: Yes(Nat.is_lt(w, n)), +m: Yes(S.Spots.miss(ps, Gc.Spot{w, 1n})), +f: {Pl.Free.who(k, p, c, w) == 1n+l : Nat}) -> Owned(Pl.Free(n, ps, k, p, c), l, w):
  match n:
    case 0n:
      K.lt.zero(Owned(Nil{}, l, w), w, h)
    case 1n++v:
      free.at(Nat.is_eq(w, v), v, ps, k, p, c, l, w, {==}, h, m, f, g => free(v, ps, k, p, c, l, w, g, m, f))

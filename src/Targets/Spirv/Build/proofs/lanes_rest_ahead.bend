# AHEAD OF THE FIRST LANE: the word 0 and all from its old space on are apart from what the others have
# =====================================================================================================
#
# Whole of ./lanes_rest.bend. Nothing that is shown, no note and no space of another lane is there, since the state says that all of them are behind the bottom frame and before the old space of the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Model/shared/memory.bend as Mm
import ../../tuning.bend as Tn
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_saved.bend as Sa
import ./lanes_sees.bend as Se

def Ls() -> Data:
  List<&2, S.Lane>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# what lane l has of it
def Of(+ss: Ls(), +l: Nat) -> H.Spots():
  Re.Whole(Re.Lanes.only(ss, l), l)

# The two halves
# --------------

# LEMMA
def join(+ss: Ls(), +l: Nat, +y: Rt.Layout, +a: Nat, +n: Nat, h: Hp.Spots.apart(Re.Own.spans(ss, l, y), a, n), g: Hp.Spots.apart(Of(ss, l), a, n)) -> Hp.Spots.apart(Re.Own.all(ss, l, y), a, n):
  P.apart.join(Of(ss, l), Re.Own.spans(ss, l, y), a, n, g, h)

# LEMMA
def spans(+ss: Ls(), +l: Nat, +y: Rt.Layout, +a: Nat, +n: Nat, h: Hp.Spots.apart(Re.Own.all(ss, l, y), a, n)) -> Hp.Spots.apart(Re.Own.spans(ss, l, y), a, n):
  L.snd(Hp.Spots.apart(Of(ss, l), a, n), Hp.Spots.apart(Re.Own.spans(ss, l, y), a, n), Ap.apart.app(Of(ss, l), Re.Own.spans(ss, l, y), a, n, h))

# LEMMA
def joins(ps: H.Spots(), +ss: Ls(), +l: Nat, +y: Rt.Layout, h: Ap.Apart(ps, Re.Own.spans(ss, l, y)), g: Ap.Apart(ps, Of(ss, l))) -> Ap.Apart(ps, Re.Own.all(ss, l, y)):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r} Tuple{z, q}:
      (join(ss, l, y, a, n, x, z), joins(rest, ss, l, y, r, q))

# LEMMA. Their zones
def spots(ps: H.Spots(), +qs: H.Spots()) -> {Sa.Spots(List.append(&2, Gc.Spot, ps, qs)) == List.append(&2, Zo.Zone, Sa.Spots(ps), Sa.Spots(qs)) : Zo.Zones()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest}:
      +z = {Zo.Zone{True{}, 1, Nat.double(a), Nat.double(n)} : Zo.Zone}
      Equal.cong(Zo.Zones(), Zo.Zones(), k => Con{z, k}, Sa.Spots(List.append(&2, Gc.Spot, rest, qs)), List.append(&2, Zo.Zone, Sa.Spots(rest), Sa.Spots(qs)), spots(rest, qs))

def apart.nil(ps: H.Spots()) -> Ap.Apart(ps, Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, _}, rest}:
      (Unit{}, apart.nil(rest))

def Bare(ps: H.Spots()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# LEMMA. Without a space there is none of it
def nil(+l: Nat, os: Ls(), +y: Rt.Layout, e: {S.Spaces.spans(os, y) == Nil{} : H.Spots()}) -> {List.append(&2, Gc.Spot, Re.Whole(os, l), S.Spaces.spans(os, y)) == Nil{} : H.Spots()}:
  match os e:
    case Nil{} _:
      {==}
    case Con{S.Lane{+k, S.Space{+a, +b, +c, +d, +r, +q}}, +rest} e:
      K.ff({List.append(&2, Gc.Spot, Re.Whole(Con{S.Lane{k, S.Space{a, b, c, d, r, q}}, rest}, l), S.Spaces.spans(Con{S.Lane{k, S.Space{a, b, c, d, r, q}}, rest}, y)) == Nil{} : H.Spots()}, Equal.cong(H.Spots(), Bool, z => Bare(z), S.Spaces.spans(Con{S.Lane{k, S.Space{a, b, c, d, r, q}}, rest}, y), Nil{}, e))

# Another lane has nothing of it
# ------------------------------

def far(+l: Nat, os: Ls()) -> {Re.Whole(os, 1n+l) == Nil{} : H.Spots()}:
  match os:
    case Nil{}:
      {==}
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _}:
      {==}

def fars(+l: Nat, +ss: Ls(), +a: Nat, +n: Nat) -> Hp.Spots.apart(Of(ss, 1n+l), a, n):
  %Equal.sym(H.Spots(), Of(ss, 1n+l), Nil{}, far(l, Re.Lanes.only(ss, 1n+l))) : Hp.Spots.apart(_, a, n)
  Unit{}

def far.all(+l: Nat, +ss: Ls(), +ps: H.Spots()) -> Ap.Apart(ps, Of(ss, 1n+l)):
  %Equal.sym(H.Spots(), Of(ss, 1n+l), Nil{}, far(l, Re.Lanes.only(ss, 1n+l))) : Ap.Apart(ps, _)
  apart.nil(ps)

# LEMMA
def none(l: Nat, +ss: Ls(), +a: Nat, +n: Nat, h: No(Nat.is_eq(0n, l))) -> Hp.Spots.apart(Of(ss, l), a, n):
  match l:
    case 0n:
      K.ft(Hp.Spots.apart(Of(ss, 0n), a, n), h)
    case 1n++i:
      fars(i, ss, a, n)

def nones(l: Nat, +ss: Ls(), +ps: H.Spots(), h: No(Nat.is_eq(0n, l))) -> Ap.Apart(ps, Of(ss, l)):
  match l:
    case 0n:
      K.ft(Ap.Apart(ps, Of(ss, 0n)), h)
    case 1n++i:
      far.all(i, ss, ps)

# Before the old space
# --------------------

def Old(ss: Ls()) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{S.Lane{_, S.Space{_, _, _, old, _, _}}, _}:
      old

# the places ps are above the word 0, and before the old space
def Before(+ps: H.Spots(), +ss: Ls()) -> Data:
  Gc.And(N.Places.real(ps), S.Spots.below(ps, Old(ss)))

def Led(ss: Ls()) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{S.Lane{+k, _}, _}:
      {k == 0n : Nat}

def first(ss: Ls(), +a: Nat, +n: Nat, z: Led(ss), +lo: Gc.Le(1n, a), +hi: Gc.Le(Nat.add(n, a), Old(ss))) -> Hp.Spots.apart(Of(ss, 0n), a, n):
  match ss z:
    case Nil{} z:
      match z:
    case Con{S.Lane{+k, S.Space{+x1, +x2, +x3, +old, +x4, +x5}}, +rest} +z:
      %Equal.sym(Nat, k, 0n, z) : Hp.Spots.apart(Of(Con{S.Lane{_, S.Space{x1, x2, x3, old, x4, x5}}, rest}, 0n), a, n)
      (Inr{lo}, (Inl{hi}, Unit{}))

# LEMMA. A place that is above the word 0 and before the old space
def one(l: Nat, +ss: Ls(), +a: Nat, +n: Nat, +z: Led(ss), +lo: Gc.Le(1n, a), +hi: Gc.Le(Nat.add(n, a), Old(ss))) -> Hp.Spots.apart(Of(ss, l), a, n):
  match l:
    case 0n:
      first(ss, a, n, z, lo, hi)
    case 1n++i:
      fars(i, ss, a, n)

def before(ps: H.Spots(), +ss: Ls(), +l: Nat, +z: Led(ss), h: Before(ps, ss)) -> Ap.Apart(ps, Of(ss, l)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{+x, r}, Tuple{+e, q}}:
      (one(l, ss, a, n, z, K.le.trans(1n, 4n, a, {==}, x), (%K.add.comm(a, n) : Gc.Le(_, Old(ss)); e)), before(rest, ss, l, z, (r, q)))

# What the state says of them
# ---------------------------

# the shown cells, the notes and the spans are real, and the old space of the first lane is the last
def Held(+y: Rt.Layout, +cs: S.Cells) -> Data:
  match cs:
    case S.Cells{_, +shown, +notes, +ss}:
      Gc.And(N.Places.real(List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)))), S.Cells.last(y, shown, notes, ss))

# LEMMA
def held(+y: Rt.Layout, cs: S.Cells, +u: Mm.Buffers, f: S.Cells.fine(y, cs), h: N.Cells.real(y, u, cs)) -> Held(y, cs):
  match cs f h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{l, _}} Tuple{r, _}:
      (r, l)

def real.more(+a: Nat, +n: Nat, +rest: H.Spots(), +ys: H.Spots(), x: Gc.Le(4n, a), h: Gc.And(N.Places.real(rest), N.Places.real(ys))) -> Gc.And(N.Places.real(Con{Gc.Spot{a, n}, rest}), N.Places.real(ys)):
  match h:
    case Tuple{r, q}:
      ((x, r), q)

def real.app(xs: H.Spots(), +ys: H.Spots(), h: N.Places.real(List.append(&2, Gc.Spot, xs, ys))) -> Gc.And(N.Places.real(xs), N.Places.real(ys)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{+x, r}:
      real.more(a, n, rest, ys, x, real.app(rest, ys, r))

def led(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: Ls(), h: S.Cells.last(y, shown, notes, ss)) -> Led(ss):
  match ss h:
    case Nil{} h:
      match h:
    case Con{S.Lane{+k, S.Space{_, _, _, _, _, _}}, _} Tuple{z, _}:
      z

def belows(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: Ls(), h: S.Cells.last(y, shown, notes, ss)) -> Gc.And(S.Spots.below(shown, Old(ss)), S.Spots.below(notes, Old(ss))):
  match ss h:
    case Nil{} h:
      match h:
    case Con{S.Lane{+k, S.Space{_, _, _, _, _, _}}, _} Tuple{_, Tuple{a, Tuple{b, _}}}:
      (a, b)

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

# LEMMA. The shown cells
def shown(+y: Rt.Layout, cs: S.Cells, +l: Nat, h: Held(y, cs)) -> Ap.Apart(Se.Cells.shown(cs), Of(N.Cells.lanes(cs), l)):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{r, +la}:
      +sp = S.Spaces.spans(ss, y)
      before(shown, ss, l, led(y, shown, notes, ss, la), (fst(N.Places.real(shown), N.Places.real(List.append(&2, Gc.Spot, notes, sp)), real.app(shown, List.append(&2, Gc.Spot, notes, sp), r)), fst(S.Spots.below(shown, Old(ss)), S.Spots.below(notes, Old(ss)), belows(y, shown, notes, ss, la))))

# LEMMA. The notes
def notes(+y: Rt.Layout, cs: S.Cells, +l: Nat, h: Held(y, cs)) -> Ap.Apart(N.Cells.notes(cs), Of(N.Cells.lanes(cs), l)):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{r, +la}:
      +sp = S.Spaces.spans(ss, y)
      before(notes, ss, l, led(y, shown, notes, ss, la), (fst(N.Places.real(notes), N.Places.real(sp), real.app(notes, sp, snd(N.Places.real(shown), N.Places.real(List.append(&2, Gc.Spot, notes, sp)), real.app(shown, List.append(&2, Gc.Spot, notes, sp), r)))), snd(S.Spots.below(shown, Old(ss)), S.Spots.below(notes, Old(ss)), belows(y, shown, notes, ss, la))))

def all.real(+y: Rt.Layout, cs: S.Cells, h: Held(y, cs)) -> N.Places.real(S.Spaces.spans(N.Cells.lanes(cs), y)):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{r, _}:
      +sp = S.Spaces.spans(ss, y)
      snd(N.Places.real(notes), N.Places.real(sp), real.app(notes, sp, snd(N.Places.real(shown), N.Places.real(List.append(&2, Gc.Spot, notes, sp)), real.app(shown, List.append(&2, Gc.Spot, notes, sp), r))))

def lanes.last(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +k: Nat, s: S.Space, +rest: Ls(), h: S.Cells.last(y, shown, notes, Con{S.Lane{k, s}, rest})) -> Gc.And({k == 0n : Nat}, S.Spots.below(S.Spaces.spans(rest, y), Old(Con{S.Lane{k, s}, rest}))):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{z, Tuple{_, Tuple{_, b}}}:
      (z, b)

def other.rest(+y: Rt.Layout, +k: Nat, +s: S.Space, +rest: Ls(), +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(0n, i)), ei: Ap.Of(Con{S.Lane{k, s}, rest}, i, t), r: N.Places.real(S.Spaces.spans(Con{S.Lane{k, s}, rest}, y)), h: Gc.And({k == 0n : Nat}, S.Spots.below(S.Spaces.spans(rest, y), Old(Con{S.Lane{k, s}, rest})))) -> Ap.Apart(S.Space.spans(y, t), Of(Con{S.Lane{k, s}, rest}, 0n)):
  match h:
    case Tuple{+z, b}:
      +w = Of(Con{S.Lane{k, s}, rest}, 0n)
      +e = {(%ne : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, S.Spaces.of(rest, i)) == Some{t} : Maybe<&2, S.Space>}; %z : {Bool.pick(Maybe<&2, S.Space>, Nat.is_eq(_, i), Some{s}, S.Spaces.of(rest, i)) == Some{t} : Maybe<&2, S.Space>}; ei) : Ap.Of(rest, i, t)}
      Ap.apart.sym(w, S.Space.spans(y, t), Ap.spans.of(rest, y, i, t, w, e, Ap.apart.sym(S.Spaces.spans(rest, y), w, before(S.Spaces.spans(rest, y), Con{S.Lane{k, s}, rest}, 0n, z, (snd(N.Places.real(S.Space.spans(y, s)), N.Places.real(S.Spaces.spans(rest, y)), real.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), r)), b)))))

def other.first(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: Ls(), +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(0n, i)), ei: Ap.Of(ss, i, t), r: N.Places.real(S.Spaces.spans(ss, y)), h: S.Cells.last(y, shown, notes, ss)) -> Ap.Apart(S.Space.spans(y, t), Of(ss, 0n)):
  match ss ei r h:
    case Nil{} _ _ h:
      match h:
    case Con{S.Lane{+k, +s}, +rest} ei r h:
      other.rest(y, k, s, rest, i, t, ne, ei, r, lanes.last(y, shown, notes, k, s, rest, h))

def held.last(+y: Rt.Layout, cs: S.Cells, h: Held(y, cs)) -> Hp.Ex(H.Spots(), a => Hp.Ex(H.Spots(), b => S.Cells.last(y, a, b, N.Cells.lanes(cs)))):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{_, l}:
      (shown, (notes, l))

def other.held(+y: Rt.Layout, +cs: S.Cells, +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(0n, i)), ei: Ap.Of(N.Cells.lanes(cs), i, t), r: N.Places.real(S.Spaces.spans(N.Cells.lanes(cs), y)), h: Hp.Ex(H.Spots(), a => Hp.Ex(H.Spots(), b => S.Cells.last(y, a, b, N.Cells.lanes(cs))))) -> Ap.Apart(S.Space.spans(y, t), Of(N.Cells.lanes(cs), 0n)):
  match h:
    case Tuple{+a, Tuple{+b, la}}:
      other.first(y, a, b, N.Cells.lanes(cs), i, t, ne, ei, r, la)

# LEMMA. The space of another lane
def other(+y: Rt.Layout, +cs: S.Cells, l: Nat, +i: Nat, +t: S.Space, ne: No(Nat.is_eq(l, i)), ei: Ap.Of(N.Cells.lanes(cs), i, t), +h: Held(y, cs)) -> Ap.Apart(S.Space.spans(y, t), Of(N.Cells.lanes(cs), l)):
  match l ne:
    case 0n +ne:
      other.held(y, cs, i, t, ne, ei, all.real(y, cs, h), held.last(y, cs, h))
    case 1n++j _:
      far.all(j, N.Cells.lanes(cs), S.Space.spans(y, t))

def old.real(+y: Rt.Layout, ss: Ls(), z: Led(ss), h: N.Places.real(S.Spaces.spans(ss, y))) -> Gc.Le(4n, Old(ss)):
  match ss z h:
    case Nil{} z _:
      match z:
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} _ Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def held.led(+y: Rt.Layout, +ss: Ls(), h: Hp.Ex(H.Spots(), a => Hp.Ex(H.Spots(), b => S.Cells.last(y, a, b, ss)))) -> Led(ss):
  match h:
    case Tuple{+a, Tuple{+b, la}}:
      led(y, a, b, ss, la)

# LEMMA. A part of the first four words, without the word 0
def low(+y: Rt.Layout, +cs: S.Cells, +l: Nat, +a: Nat, +n: Nat, +hn: Gc.Le(Nat.add(n, a), 4n), +h: Held(y, cs), q: Gc.Alt(No(Nat.is_eq(0n, l)), Gc.Le(1n, a))) -> Hp.Spots.apart(Of(N.Cells.lanes(cs), l), a, n):
  match q:
    case Inl{x}:
      none(l, N.Cells.lanes(cs), a, n, x)
    case Inr{+x}:
      +z = held.led(y, N.Cells.lanes(cs), held.last(y, cs, h))
      one(l, N.Cells.lanes(cs), a, n, z, x, K.le.trans(Nat.add(n, a), 4n, Old(N.Cells.lanes(cs)), hn, old.real(y, N.Cells.lanes(cs), z, all.real(y, cs, h))))

# LEMMA
def above(+y: Rt.Layout, h: Gc.Layout.fine(y)) -> Gc.Le(1n, Rt.Layout.old(y)):
  match h:
    case Tuple{+a, _}:
      K.le.trans(1n, Rt.Layout.start(y), Rt.Layout.old(y), K.le.trans(1n, Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y), {==}, a), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

def laid(+y: Rt.Layout, +e: {y == Tn.layout() : Rt.Layout}) -> Gc.Le(1n, Rt.Layout.old(y)):
  %Equal.sym(Rt.Layout, y, Tn.layout(), e) : Gc.Le(1n, Rt.Layout.old(_))
  K.le.trans(1n, Rt.Layout.start(Tn.layout()), Rt.Layout.old(Tn.layout()), {==}, K.le.add(Rt.Layout.start(Tn.layout()), Rt.Layout.nursery(Tn.layout())))

# LEMMA
def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +bs: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, wd}, bs)) -> Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))):
  match g h:
    case N.Prog{_, _, +y, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}:
      laid(y, e)

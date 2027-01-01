# All places are in the memory after a turn of one lane
# =====================================================
#
# For Real.law of ./lanes_rest_cells.bend. Each place is before the old space of the first lane, or in it, and this one ends in the memory. No place starts below the word 4: the places before did not, the new shown cells have a word,
# and the three places of a lane start behind the bottom frame since its watched frames do.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/zones.bend as Zo
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_own_view.bend as O
import ./lanes_pieces.bend as P
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_cells.bend as Ce

def Spots() -> Data:
  List<&2, Gc.Spot>

def app(xs: Spots(), ys: Spots()) -> Spots():
  List.append(&2, Gc.Spot, xs, ys)

# the space of the first lane ends in the memory
def First.ends(ss: List<&2, S.Lane>, +w: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{S.Lane{_, +s}, _}:
      Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(Ap.Space.end(s), U32.to_nat(U32.shrn(n, 1n)))))

# each place has a word
def Some.words(ps: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{_, +n}, rest}:
      Gc.And(Gc.Le(1n, n), Some.words(rest))

# Lists
# -----

def within.app(xs: Spots(), +ys: Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(xs, lo, hi), g: Ap.Within(ys, lo, hi)) -> Ap.Within(app(xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{a, r}:
      (a, within.app(rest, ys, lo, hi, r, g))

def real.app(xs: Spots(), +ys: Spots(), h: N.Places.real(xs), g: N.Places.real(ys)) -> N.Places.real(app(xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{a, r}:
      (a, real.app(rest, ys, r, g))

def real.more(+a: Nat, +n: Nat, +rest: Spots(), +ys: Spots(), x: Gc.Le(4n, a), h: Gc.And(N.Places.real(rest), N.Places.real(ys))) -> Gc.And(N.Places.real(Con{Gc.Spot{a, n}, rest}), N.Places.real(ys)):
  match h:
    case Tuple{r, q}:
      ((x, r), q)

def real.split(xs: Spots(), +ys: Spots(), h: N.Places.real(app(xs, ys))) -> Gc.And(N.Places.real(xs), N.Places.real(ys)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{x, r}:
      real.more(a, n, rest, ys, x, real.split(rest, ys, r))

# below the start of the old space, which is not behind hi
def below.within(ps: Spots(), +old: Nat, +hi: Nat, +o: Gc.Le(old, hi), h: S.Spots.below(ps, old)) -> Ap.Within(ps, 0n, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{+b, r}:
      ((K.le.of_zero(a), (%K.add.comm(a, n) : Gc.Le(_, hi); K.le.trans(Nat.add(a, n), old, hi, b, o))), below.within(rest, old, hi, o, r))

def has.real(ps: Spots(), +a: Nat, +n: Nat, h: N.Places.real(ps), g: Gc.Spots.has(ps, a, n)) -> Gc.Le(4n, a):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+b, _}, _} Tuple{x, _} Inl{Tuple{e, _}}:
      (%e : Gc.Le(4n, _); x)
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r} Inr{q}:
      has.real(rest, a, n, r, q)

def had.real(ps: Spots(), +qs: Spots(), +r: N.Places.real(qs), h: Re.All.had(ps, qs)) -> N.Places.real(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, t}:
      (has.real(qs, a, n, r, x), had.real(rest, qs, r, t))

def low.one(+a: Nat, +n: Nat, k: Gc.Le(1n, n), h: Gc.Alt(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), 0n))) -> Gc.Le(4n, a):
  match h:
    case Inl{e}:
      e
    case Inr{e}:
      K.ff(Gc.Le(4n, a), K.le.trans(1n, Nat.add(n, a), 0n, K.le.trans(1n, n, Nat.add(n, a), k, K.le.add(n, a)), e))

def low.real(ps: Spots(), h: Some.words(ps), g: Hp.Spots.apart(ps, 0n, 4n)) -> N.Places.real(ps):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{k, r} Tuple{x, t}:
      (low.one(a, n, k, x), low.real(rest, r, t))

# One lane
# --------

def start.le(+y: Rt.Layout, s: S.Space, h: S.Space.fit(y, s)) -> Gc.Le(Ap.Space.start(s), Ap.Space.near(y, s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inl{Tuple{_, Tuple{fit, Tuple{near, _}}}}}:
      K.le.trans(start, hp, Nat.add(Rt.Layout.spare(y), lim), Ap.fit.le(new, start, hp, fit), near)
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inr{Tuple{_, Tuple{e, _}}}}:
      e

def old.le(+y: Rt.Layout, s: S.Space, h: S.Space.fit(y, s)) -> Gc.Le(Ap.Space.old(s), Ap.Space.end(s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, aged}}, far}}}}}}:
      K.le.trans(old, top, end, Ap.aged.le(olds, old, top, Gc.Wd.place(from), aged), far)
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, aged}}, Tuple{+near, Tuple{+far, _}}}}}}}}}:
      K.le.trans(old, hp, end, Ap.aged.le(olds, old, hp, Gc.Wd.place(from), aged), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, near, far))

def Order(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, +base, +old, _, _}:
      Gc.And(Gc.Le(base, start), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old))

def one.real(+y: Rt.Layout, s: S.Space, st: Gc.Le(Ap.Space.start(s), Ap.Space.near(y, s)), o: Order(y, s), h: Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n)) -> N.Places.real(S.Space.spans(y, s)):
  match s st o h:
    case S.Space{+start, +lim, +base, +old, +r, _} st Tuple{+bs, +no} Tuple{a, _}:
      +w = {low.one(Nat.sub(base, S.Watch.words()), S.Watch.words(), {==}, a) : Gc.Le(4n, Nat.sub(base, S.Watch.words()))}
      +b4 = {K.le.trans(4n, base, start, K.le.trans(4n, Nat.sub(base, S.Watch.words()), base, w, K.sub.le(base, S.Watch.words())), bs) : Gc.Le(4n, start)}
      (w, (b4, (K.le.trans(4n, start, old, b4, K.le.trans(start, Nat.add(Rt.Layout.spare(y), lim), old, st, no)), Unit{})))

def lanes.real(ss: List<&2, S.Lane>, +y: Rt.Layout, f: S.Spaces.fit(ss, y), o: N.Spaces.order(ss, y), h: Hp.Spots.apart(S.Spaces.spans(ss, y), 0n, 4n)) -> N.Places.real(S.Spaces.spans(ss, y)):
  match ss f o h:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, +r, +z}}, +rest} Tuple{f, fs} Tuple{o, os} +h:
      +s = {S.Space{start, lim, base, old, r, z} : S.Space}
      +q = Ap.apart.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), 0n, 4n, h)
      +a1 = L.fst(Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n), Hp.Spots.apart(S.Spaces.spans(rest, y), 0n, 4n), q)
      +a2 = L.snd(Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n), Hp.Spots.apart(S.Spaces.spans(rest, y), 0n, 4n), q)
      real.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), one.real(y, s, start.le(y, s, f), o, a1), lanes.real(rest, y, fs, os, a2))

# The first lane
# --------------

def sum(+a: Nat, +b: Nat, +hi: Nat, +e: Gc.Le(a, b), h: Gc.Le(b, hi)) -> Gc.Le(Nat.add(Nat.sub(b, a), a), hi):
  %K.add.comm(a, Nat.sub(b, a)) : Gc.Le(_, hi)
  %Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, e)) : Gc.Le(_, hi)
  h

# the watched frames start behind the word 4, so there are all of them
def watch.le(+base: Nat, +n: Nat, h: Gc.Le(4n, Nat.sub(base, n))) -> Gc.Le(n, base):
  match base n h:
    case +b 0n _:
      K.le.of_zero(b)
    case 0n 1n+_ h:
      K.ff(Gc.Le(1n, 0n), h)
    case 1n+b 1n+p h:
      watch.le(b, p, h)

def one.within(+y: Rt.Layout, s: S.Space, +hi: Nat, +st: Gc.Le(Ap.Space.start(s), Ap.Space.near(y, s)), +oe: Gc.Le(Ap.Space.old(s), Ap.Space.end(s)), o: Order(y, s), +e: Gc.Le(Ap.Space.end(s), hi), r: N.Places.real(S.Space.spans(y, s))) -> Ap.Within(S.Space.spans(y, s), 0n, hi):
  match s st oe o e r:
    case S.Space{+start, +lim, +base, +old, +r, _} +st +oe Tuple{+bs, +no} +e Tuple{+w, _}:
      +near = Nat.add(Rt.Layout.spare(y), lim)
      +end = Gc.Regs.end(r)
      +nh = {K.le.trans(near, old, hi, no, K.le.trans(old, end, hi, oe, e)) : Gc.Le(near, hi)}
      +wl = watch.le(base, S.Watch.words(), w)
      ((K.le.of_zero(Nat.sub(base, S.Watch.words())), (%Equal.sym(Nat, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, K.le.sub(S.Watch.words(), base, wl)) : Gc.Le(_, hi); K.le.trans(base, start, hi, bs, K.le.trans(start, near, hi, st, nh)))),
        ((K.le.of_zero(start), sum(start, near, hi, st, nh)), ((K.le.of_zero(old), sum(old, end, hi, oe, e)), Unit{})))

def all.within(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +s: S.Space, +rest: List<&2, S.Lane>, +hi: Nat, +f: S.Space.fit(y, s), +o: Order(y, s), +e: Gc.Le(Ap.Space.end(s), hi), +r: N.Places.real(S.Space.spans(y, s)),
  +b1: S.Spots.below(shown, Ap.Space.old(s)), +b2: S.Spots.below(notes, Ap.Space.old(s)), +b3: S.Spots.below(S.Spaces.spans(rest, y), Ap.Space.old(s))) -> Ap.Within(app(shown, app(notes, app(S.Space.spans(y, s), S.Spaces.spans(rest, y)))), 0n, hi):
  +oe = old.le(y, s, f)
  +oh = K.le.trans(Ap.Space.old(s), Ap.Space.end(s), hi, oe, e)
  +own = app(S.Space.spans(y, s), S.Spaces.spans(rest, y))
  within.app(shown, app(notes, own), 0n, hi, below.within(shown, Ap.Space.old(s), hi, oh, b1), within.app(notes, own, 0n, hi, below.within(notes, Ap.Space.old(s), hi, oh, b2),
    within.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), 0n, hi, one.within(y, s, hi, start.le(y, s, f), oe, o, e, r), below.within(S.Spaces.spans(rest, y), Ap.Space.old(s), hi, oh, b3))))

# All of them
# -----------

def ends(ss: List<&2, S.Lane>, +y: Rt.Layout, +shown: Spots(), +notes: Spots(), +w: Mm.Buffers, f: S.Spaces.fit(ss, y), la: S.Cells.last(y, shown, notes, ss), o: N.Spaces.order(ss, y), e: First.ends(ss, w), r: N.Places.real(S.Spaces.spans(ss, y))) ->
  Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(app(shown, app(notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(n, 1n))))):
  match ss f la o e r:
    case Nil{} _ x _ _ _:
      match x:
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, +r, +z}}, +rest} Tuple{f, _} Tuple{_, Tuple{b1, Tuple{b2, b3}}} Tuple{o, _} Tuple{+n, Tuple{sz, e}} rr:
      +s = {S.Space{start, lim, base, old, r, z} : S.Space}
      (n, (sz, all.within(y, shown, notes, s, rest, U32.to_nat(U32.shrn(n, 1n)), f, o, e, L.fst(N.Places.real(S.Space.spans(y, s)), N.Places.real(S.Spaces.spans(rest, y)), real.split(S.Space.spans(y, s), S.Spaces.spans(rest, y), rr)), b1, b2, b3)))

# the new notes have a word, and the others were notes before
def notes.real(+ns: Spots(), +ks: Spots(), +notes: Spots(), k: Some.words(ns), h: Re.All.had(ks, notes), r: N.Places.real(notes), a: Hp.Spots.apart(app(ns, ks), 0n, 4n)) -> N.Places.real(app(ns, ks)):
  real.app(ns, ks, low.real(ns, k, L.fst(Hp.Spots.apart(ns, 0n, 4n), Hp.Spots.apart(ks, 0n, 4n), Ap.apart.app(ns, ks, 0n, 4n, a))), had.real(ks, notes, r, h))

# what Cells.step says of the notes
def Fresh.notes(+notes: Spots(), +notes2: Spots()) -> Data:
  Hp.Ex(Spots(), ns => Hp.Ex(Spots(), ks => Gc.And({notes2 == app(ns, ks) : Spots()}, Gc.And(Some.words(ns), Re.All.had(ks, notes)))))

def fresh.real(+notes: Spots(), +notes2: Spots(), h: Fresh.notes(notes, notes2), +r: N.Places.real(notes), +a: Hp.Spots.apart(notes2, 0n, 4n)) -> N.Places.real(notes2):
  match h:
    case Tuple{+ns, Tuple{+ks, Tuple{+e, Tuple{k, h}}}}:
      %Equal.sym(Spots(), notes2, app(ns, ks), e) : N.Places.real(_)
      notes.real(ns, ks, notes, k, h, r, (%e : Hp.Spots.apart(_, 0n, 4n); a))

# LEMMA. js: the new shown cells
def real.of(+y: Rt.Layout, +js: Spots(), +shown: Spots(), +notes: Spots(), +notes2: Spots(), +ss2: List<&2, S.Lane>, +m2: List<&2, Nt.Wd>, +w: Mm.Buffers, +fine: S.Cells.fine(y, S.Cells{m2, app(js, shown), notes2, ss2}), +had: Fresh.notes(notes, notes2), +o: N.Spaces.order(ss2, y), +k: Some.words(js),
  +e: First.ends(ss2, w), +r1: N.Places.real(shown), +r2: N.Places.real(notes)) -> N.Cells.real(y, w, S.Cells{m2, app(js, shown), notes2, ss2}):
  +all = S.Spaces.spans(ss2, y)
  +lo = Ap.places.low(y, m2, app(js, shown), notes2, ss2, fine)
  +q1 = Ap.apart.app(app(js, shown), app(notes2, all), 0n, 4n, lo)
  +q2 = Ap.apart.app(js, shown, 0n, 4n, L.fst(Hp.Spots.apart(app(js, shown), 0n, 4n), Hp.Spots.apart(app(notes2, all), 0n, 4n), q1))
  +q3 = Ap.apart.app(notes2, all, 0n, 4n, L.snd(Hp.Spots.apart(app(js, shown), 0n, 4n), Hp.Spots.apart(app(notes2, all), 0n, 4n), q1))
  +la = L.snd(S.Spaces.fit(ss2, y), Gc.And(S.Cells.last(y, app(js, shown), notes2, ss2), S.Yes(S.Spots.are_apart(Con{S.Low.words(), app(app(js, shown), app(notes2, all))}))), fine)
  +ft = L.fst(S.Spaces.fit(ss2, y), Gc.And(S.Cells.last(y, app(js, shown), notes2, ss2), S.Yes(S.Spots.are_apart(Con{S.Low.words(), app(app(js, shown), app(notes2, all))}))), fine)
  +rs = lanes.real(ss2, y, ft, o, L.snd(Hp.Spots.apart(notes2, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), q3))
  (real.app(app(js, shown), app(notes2, all), real.app(js, shown, low.real(js, k, L.fst(Hp.Spots.apart(js, 0n, 4n), Hp.Spots.apart(shown, 0n, 4n), q2)), r1), real.app(notes2, all, fresh.real(notes, notes2, had, r2, L.fst(Hp.Spots.apart(notes2, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), q3)), rs)),
    ends(ss2, y, app(js, shown), notes2, w, ft, L.fst(S.Cells.last(y, app(js, shown), notes2, ss2), S.Yes(S.Spots.are_apart(Con{S.Low.words(), app(app(js, shown), app(notes2, all))})), la), o, e, rs))

# The premise
# -----------

def new.some(js: Spots(), +ps: Spots(), h: Re.Shown.new(js, ps)) -> Some.words(js):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{Tuple{k, _}, r}:
      (k, new.some(rest, ps, r))

def new.notes(+notes: Spots(), +notes2: Spots(), +ps: Spots(), h: Re.Notes.step(notes, notes2, ps)) -> Fresh.notes(notes, notes2):
  match h:
    case Tuple{+ns, Tuple{+ks, Tuple{e, Tuple{n, h}}}}:
      (ns, (ks, (e, (new.some(ns, ps, n), h))))

def End.in(+ss: List<&2, S.Lane>, +y: Rt.Layout, +n: U32) -> Data:
  Ap.Within(Re.Own.spans(ss, 0n, y), 0n, U32.to_nat(U32.shrn(n, 1n)))

# the end of a span that starts at old is not before old + (end - old)
def span.end(+old: Nat, +end: Nat, +hi: Nat, +e: Gc.Le(old, end), h: Gc.Le(Nat.add(Nat.sub(end, old), old), hi)) -> Gc.Le(end, hi):
  %K.le.sub(old, end, e) : Gc.Le(_, hi)
  %K.add.comm(Nat.sub(end, old), old) : Gc.Le(_, hi)
  h

def first.of(b: Bool, +y: Rt.Layout, +s: S.Space, +rest: List<&2, S.Lane>, +hi: Nat, +l: Nat, +e: {Nat.is_eq(l, 0n) == b : Bool}, z: {l == 0n : Nat}, o: Gc.Le(Ap.Space.old(s), Ap.Space.end(s)), h: Ap.Within(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, [S.Lane{l, s}], rest), y), 0n, hi)) -> Gc.Le(Ap.Space.end(s), hi):
  match b s e o h:
    case True{} S.Space{+start, +lim, +base, +old, +r, _} _ o Tuple{_, Tuple{_, Tuple{Tuple{_, x}, _}}}:
      span.end(old, Gc.Regs.end(r), hi, o, x)
    case False{} +s +e _ _:
      K.ff(Gc.Le(Ap.Space.end(s), hi), Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Nat.is_eq(l, 0n), False{}, (%Equal.sym(Nat, l, 0n, z) : {True{} == Nat.is_eq(_, 0n) : Bool}; {==}), e)))

# for the first lane: its span ends there
def ends.first(ss: List<&2, S.Lane>, +y: Rt.Layout, +shown: Spots(), +notes: Spots(), +w: Mm.Buffers, f: S.Spaces.fit(ss, y), la: S.Cells.last(y, shown, notes, ss), +n: U32, +sz: {W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, h: End.in(ss, y, n)) -> First.ends(ss, w):
  match ss f la h:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Lane{+l, S.Space{+start, +lim, +base, +old, +r, +z}}, +rest} Tuple{f, _} Tuple{q, _} h:
      +s = {S.Space{start, lim, base, old, r, z} : S.Space}
      (n, (sz, first.of(Nat.is_eq(l, 0n), y, s, Re.Lanes.only(rest, 0n), U32.to_nat(U32.shrn(n, 1n)), l, {==}, q, old.le(y, s, f), h)))

# Another lane
# ------------

def Mu() -> Data:
  Maybe<&2, U32>

def size.mid(m: O.Ms(), +rest: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +e: {Me.Write(z, b, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()},
  next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> {W.Size(u, c) == W.Size(k, c) : Mu()}) -> {W.Size(u, c) == W.Size(z, c) : Mu()}:
  match m e h:
    case None{} _ h:
      K.none.some(Mm.Buffers, {W.Size(u, c) == W.Size(z, c) : Mu()}, u, h)
    case Some{+k} +e h:
      Equal.trans(Mu(), W.Size(u, c), W.Size(k, c), W.Size(z, c), next(k)(h), W.size(z, b, i, x, k, c, e))

def size.puts(ps: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +c: U32, h: {O.Puts(ps, z) == Some{u} : O.Ms()}) -> {W.Size(u, c) == W.Size(z, c) : Mu()}:
  match ps h:
    case Nil{} h:
      %K.some.inj(Mm.Buffers, z, u, h) : {W.Size(_, c) == W.Size(z, c) : Mu()}
      {==}
    case Con{Nc.Note{+b, +i, +x}, +rest} h:
      size.mid(Me.Write(z, b, i, x), rest, z, u, b, i, x, c, {==}, h, +k => q => size.puts(rest, k, u, c, q))

# LEMMA. No write changes how long a buffer is
def size.keeps(+zs: List<&2, Zo.Zone>, +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, h: Sa.Keeps(zs, u, w), +k: Pl.Yes(Sc.Buffer.is_known(c))) -> {W.Size(w, c) == W.Size(u, c) : Mu()}:
  match h:
    case Tuple{+z, Tuple{+y, Tuple{l, Tuple{Tuple{+ps, Tuple{a, _}}, Tuple{+qs, Tuple{d, _}}}}}}:
      Equal.trans(Mu(), W.Size(w, c), W.Size(y, c), W.Size(u, c), size.puts(qs, y, w, c, d), Equal.trans(Mu(), W.Size(y, c), W.Size(z, c), W.Size(u, c), Equal.sym(Mu(), W.Size(z, c), W.Size(y, c), Pl.like.size(zs, z, y, c, Pl.like.pick(zs, z, y, c, k, l))), Equal.sym(Mu(), W.Size(u, c), W.Size(z, c), size.puts(ps, z, u, c, a))))

def Head(ss: List<&2, S.Lane>) -> Maybe<&2, S.Lane>:
  match ss:
    case Nil{}:
      None{}
    case Con{x, _}:
      Some{x}

def Head.ends(h: Maybe<&2, S.Lane>, +w: Mm.Buffers) -> Data:
  match h:
    case None{}:
      Unit
    case Some{x}:
      First.ends([x], w)

def head.to(ss: List<&2, S.Lane>, +w: Mm.Buffers, h: First.ends(ss, w)) -> Head.ends(Head(ss), w):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, _}, _} h:
      h

def head.of(ss: List<&2, S.Lane>, +w: Mm.Buffers, h: Head.ends(Head(ss), w)) -> First.ends(ss, w):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, _}, _} h:
      h

def head.less(ss: List<&2, S.Lane>, +y: Rt.Layout, +shown: Spots(), +notes: Spots(), +i: Nat, la: S.Cells.last(y, shown, notes, ss)) -> {Head(P.Lanes.less(ss, 1n+i)) == Head(ss) : Maybe<&2, S.Lane>}:
  match ss la:
    case Nil{} _:
      {==}
    case Con{S.Lane{+l, S.Space{+start, +lim, +base, +old, +r, +z}}, +rest} Tuple{e, _}:
      +s = {S.Space{start, lim, base, old, r, z} : S.Space}
      %Equal.sym(Nat, l, 0n, e) : {Head(P.Lanes.less(Con{S.Lane{_, s}, rest}, 1n+i)) == Head(Con{S.Lane{_, s}, rest}) : Maybe<&2, S.Lane>}
      {==}

def within.split(xs: Spots(), +ys: Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(app(xs, ys), lo, hi)) -> Ap.Within(ys, lo, hi):
  match xs h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r}:
      within.split(rest, ys, lo, hi, r)

# the first lane ended in the memory before
def ends.were(ss: List<&2, S.Lane>, +y: Rt.Layout, +w: Mm.Buffers, f: S.Spaces.fit(ss, y), +n: U32, +sz: {W.Size(w, 1) == Some{n} : Mu()}, h: Ap.Within(S.Spaces.spans(ss, y), 0n, U32.to_nat(U32.shrn(n, 1n)))) -> First.ends(ss, w):
  match ss f h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, +r, +z}}, +rest} Tuple{f, _} Tuple{_, Tuple{_, Tuple{Tuple{_, x}, _}}}:
      (n, (sz, span.end(old, Gc.Regs.end(r), U32.to_nat(U32.shrn(n, 1n)), old.le(y, S.Space{start, lim, base, old, r, z}, f), x)))

def Real.at(+y: Rt.Layout, +u: Mm.Buffers, +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(u, 1) == Some{n} : Mu()}, Ap.Within(app(shown, app(notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(n, 1n)))))

def ends.other(+y: Rt.Layout, +u: Mm.Buffers, +w: Mm.Buffers, +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +shown2: Spots(), +notes2: Spots(), +ss2: List<&2, S.Lane>, +i: Nat, +f: S.Spaces.fit(ss, y), +l1: S.Cells.last(y, shown, notes, ss), +l2: S.Cells.last(y, shown2, notes2, ss2),
  +e: {P.Lanes.less(ss, 1n+i) == P.Lanes.less(ss2, 1n+i) : List<&2, S.Lane>}, +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: Real.at(y, u, shown, notes, ss)) -> First.ends(ss2, w):
  match h:
    case Tuple{+n, Tuple{a, b}}:
      +c = ends.were(ss, y, w, f, n, Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, sz, a), within.split(notes, S.Spaces.spans(ss, y), 0n, U32.to_nat(U32.shrn(n, 1n)), within.split(shown, app(notes, S.Spaces.spans(ss, y)), 0n, U32.to_nat(U32.shrn(n, 1n)), b)))
      head.of(ss2, w, (%head.less(ss2, y, shown2, notes2, i, l2) : Head.ends(_, w); %e : Head.ends(Head(_), w); %Equal.sym(Maybe<&2, S.Lane>, Head(P.Lanes.less(ss, 1n+i)), Head(ss), head.less(ss, y, shown, notes, i, l1)) : Head.ends(_, w); head.to(ss, w, c)))

# The law
# -------

def fine.last(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Cells.last(y, shown, notes, ss):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def fine.fit(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Spaces.fit(ss, y):
  match h:
    case Tuple{a, _}:
      a

def ends.all(l: Nat, +g: N.Prog, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +m2: List<&2, Nt.Wd>, +shown2: Spots(), +notes2: Spots(), +ss2: List<&2, S.Lane>, +f1: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}),
  +f2: S.Cells.fine(N.Prog.layout(g), S.Cells{m2, shown2, notes2, ss2}), +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: Real.at(N.Prog.layout(g), u, shown, notes, ss), r: Re.Ends.right(l, g, S.Cells{m2, shown2, notes2, ss2}, w)) -> First.ends(ss2, w):
  match l e r:
    case 0n _ Tuple{+n, Tuple{+a, b}}:
      ends.first(ss2, N.Prog.layout(g), shown2, notes2, w, fine.fit(N.Prog.layout(g), m2, shown2, notes2, ss2, f2), fine.last(N.Prog.layout(g), m2, shown2, notes2, ss2, f2), n, a, b)
    case 1n++i +e _:
      ends.other(N.Prog.layout(g), u, w, shown, notes, ss, shown2, notes2, ss2, i, fine.fit(N.Prog.layout(g), m, shown, notes, ss, f1), fine.last(N.Prog.layout(g), m, shown, notes, ss, f1), fine.last(N.Prog.layout(g), m2, shown2, notes2, ss2, f2), e, sz, h)

def shown.is(+js: Spots(), +shown: Spots(), +shown2: Spots(), +y: Rt.Layout, +notes: Spots(), +notes2: Spots(), +ss2: List<&2, S.Lane>, +m2: List<&2, Nt.Wd>, +w: Mm.Buffers, +e: {shown2 == app(js, shown) : Spots()}, +fine: S.Cells.fine(y, S.Cells{m2, shown2, notes2, ss2}), +had: Fresh.notes(notes, notes2), +o: N.Spaces.order(ss2, y), +k: Some.words(js),
  +en: First.ends(ss2, w), +r1: N.Places.real(shown), +r2: N.Places.real(notes)) -> N.Cells.real(y, w, S.Cells{m2, shown2, notes2, ss2}):
  %Equal.sym(Spots(), shown2, app(js, shown), e) : N.Cells.real(y, w, S.Cells{m2, _, notes2, ss2})
  real.of(y, js, shown, notes, notes2, ss2, m2, w, (%e : S.Cells.fine(y, S.Cells{m2, _, notes2, ss2}); fine), had, o, k, en, r1, r2)

def real.cells(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, st: Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), en: Re.Ends.right(l, g, cs2, w), h: N.Cells.real(N.Prog.layout(g), u, cs)) -> N.Cells.real(N.Prog.layout(g), w, cs2):
  match cs cs2 st en h:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{+m2, +shown2, +notes2, +ss2} Tuple{Tuple{+f1, +f2}, Tuple{Tuple{Tuple{+js, Tuple{+e, +nw}}, +le}, Tuple{Tuple{Tuple{+had, _}, _}, Tuple{Tuple{+o, _}, _}}}} +en Tuple{+r, +at}:
      +y = N.Prog.layout(g)
      +q = real.split(shown, app(notes, S.Spaces.spans(ss, y)), r)
      +p = real.split(notes, S.Spaces.spans(ss, y), L.snd(N.Places.real(shown), N.Places.real(app(notes, S.Spaces.spans(ss, y))), q))
      shown.is(js, shown, shown2, y, notes, notes2, ss2, m2, w, e, f2, new.notes(notes, notes2, Re.New.places(ss, l, y, gone), had), o, new.some(js, Re.New.places(ss, l, y, gone), nw), ends.all(l, g, u, w, m, shown, notes, ss, m2, shown2, notes2, ss2, f1, f2, le, sz, at, en),
        L.fst(N.Places.real(shown), N.Places.real(app(notes, S.Spaces.spans(ss, y))), q), L.fst(N.Places.real(notes), N.Places.real(S.Spaces.spans(ss, y)), p))

def real.step(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Cells.real(N.Prog.layout(g), u, cs)) -> N.Cells.real(N.Prog.layout(g), w, cs2):
  match st:
    case Tuple{_, Tuple{k, Tuple{c, Tuple{_, Tuple{_, Tuple{en, _}}}}}}:
      real.cells(g, l, rs, ls, gone, cs, cs2, u, w, size.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, k, {==}), c, en, h)

# LAW
def real() -> Ce.Real.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => h => real.step(g, l, rs, ls, gone, cs, cs2, u, w, st, h)

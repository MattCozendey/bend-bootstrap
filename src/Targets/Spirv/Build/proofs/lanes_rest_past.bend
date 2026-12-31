# The cells of the state before the checkpoint and behind it, after a turn of a lane that is not the first
# ========================================================================================================
#
# For Memory.law of ./lanes_rest_root.bend. The turn takes the place of the lane l in the lanes ss, and what it takes from the notes (gone). What it shows and where its new space starts is in the room of the lane, which is its
# spans without the watched frames, or in gone: so it is behind each word c that all spaces and all of gone are behind.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_rest.bend as Re
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl

# Behind a word
# -------------

def irr(b: Nat, -G: Type, h: Gc.Le(1n+b, b)) -> G:
  match b:
    case 0n:
      K.ff(G, h)
    case 1n+p:
      irr(p, G, h)

def in.past(ps: H.Spots(), +c: Nat, +a: Nat, +n: Nat, p: N.Notes.past(ps, c), h: S.In(ps, a, n)) -> Gc.Le(c, a):
  match ps p h:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, _}, _} Tuple{e, _} Inl{Tuple{l, _}}:
      K.le.trans(c, x, a, e, l)
    case Con{Gc.Spot{_, _}, rest} Tuple{_, t} Inr{g}:
      in.past(rest, c, a, n, t, g)

def cover.past(ps: H.Spots(), +qs: H.Spots(), +c: Nat, h: P.Cover(ps, qs), +p: N.Notes.past(qs, c)) -> N.Notes.past(ps, c):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, t}:
      (in.past(qs, c, a, n, p, i), cover.past(rest, qs, c, t, p))

def app.past(xs: H.Spots(), +ys: H.Spots(), +c: Nat, h: N.Notes.past(xs, c), g: N.Notes.past(ys, c)) -> N.Notes.past(Ap.app(xs, ys), c):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{e, t}:
      (e, app.past(rest, ys, c, t, g))

def had.past(gs: H.Spots(), +ps: H.Spots(), +c: Nat, h: Re.All.had(gs, ps), +p: N.Notes.past(ps, c)) -> N.Notes.past(gs, c):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{e, t}:
      (Tu.note.past(ps, c, a, n, p, e), had.past(rest, ps, c, t, p))

# a place with a word that is behind b and apart from the n words at b is behind them too
def over(+a: Nat, +k: Nat, +b: Nat, +n: Nat, +o: Gc.Le(1n, k), +p: Gc.Le(b, a), h: Gc.Alt(Gc.Le(Nat.add(n, b), a), Gc.Le(Nat.add(k, a), b))) -> Gc.Le(Nat.add(n, b), a):
  match h:
    case Inl{e}:
      e
    case Inr{+e}:
      irr(b, Gc.Le(Nat.add(n, b), a), Li.le([a, k, b], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{2n}, (o, (e, (p, Unit{}))), {==}))

def had.over(gs: H.Spots(), +ps: H.Spots(), +b: Nat, +n: Nat, h: Re.All.had(gs, ps), f: Ro.Some.words(gs), +p: N.Notes.past(ps, b), +c: Hp.Spots.apart(ps, b, n)) -> N.Notes.past(gs, Nat.add(n, b)):
  match gs h f:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{+e, t} Tuple{+o, r}:
      (over(a, k, b, n, o, Tu.note.past(ps, b, a, k, p, e), Tu.has.apart(ps, a, k, b, n, e, c)), had.over(rest, ps, b, n, t, r, p, c))

# The spaces
# ----------

def room.pick(b: Bool, +k: Nat, +s: S.Space, +only: List<&2, S.Lane>, +y: Rt.Layout, +c: Nat, h: N.Spaces.past([S.Lane{k, s}], c), g: N.Notes.past(Re.Places.rest(S.Spaces.spans(only, y)), c)) ->
  N.Notes.past(Re.Places.rest(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only), y)), c):
  match b s h:
    case True{} S.Space{_, _, _, _, _, _} Tuple{Tuple{a, o}, _}:
      (a, (o, Unit{}))
    case False{} _ _:
      g

def room.past(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +c: Nat, h: N.Spaces.past(ss, c)) -> N.Notes.past(Re.Own.room(ss, l, y), c):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{+k, S.Space{+s0, +l0, +b0, +o0, +r0, +y0}}, +rest} Tuple{a, t}:
      room.pick(Nat.is_eq(k, l), k, S.Space{s0, l0, b0, o0, r0, y0}, Re.Lanes.only(rest, l), y, c, (a, Unit{}), room.past(rest, l, y, c, t))

def less.past.pick(b: Bool, +x: S.Lane, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +c: Nat, h: N.Spaces.past([x], c), +g: N.Spaces.past(rest, c), i: N.Spaces.past(less, c)) -> N.Spaces.past(Bool.pick(List<&2, S.Lane>, b, rest, Con{x, less}), c):
  match b x h:
    case True{} _ _:
      g
    case False{} S.Lane{_, S.Space{_, _, _, _, _, _}} Tuple{a, _}:
      (a, i)

def less.past(ss: List<&2, S.Lane>, +l: Nat, +c: Nat, h: N.Spaces.past(ss, c)) -> N.Spaces.past(P.Lanes.less(ss, l), c):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{+k, S.Space{+s0, +l0, +b0, +o0, +r0, +y0}}, +rest} Tuple{a, +t}:
      less.past.pick(Nat.is_eq(k, l), S.Lane{k, S.Space{s0, l0, b0, o0, r0, y0}}, rest, P.Lanes.less(rest, l), c, (a, Unit{}), t, less.past(rest, l, c, t))

def join.pick(b: Bool, +k: Nat, +s: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +only: List<&2, S.Lane>, +y: Rt.Layout, +c: Nat, h: N.Spaces.past(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s}, less}), c),
  g: N.Notes.past(Re.Places.rest(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only), y)), c), i: N.Spaces.past(less, c) -> N.Notes.past(Re.Places.rest(S.Spaces.spans(only, y)), c) -> N.Spaces.past(rest, c)) -> N.Spaces.past(Con{S.Lane{k, s}, rest}, c):
  match b s h g:
    case True{} S.Space{_, _, _, _, _, _} t Tuple{a, Tuple{o, _}}:
      ((a, o), t)
    case False{} S.Space{_, _, _, _, _, _} Tuple{a, t} r:
      (a, i(t, r))

def join.past(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +c: Nat, h: N.Spaces.past(P.Lanes.less(ss, l), c), g: N.Notes.past(Re.Own.room(ss, l, y), c)) -> N.Spaces.past(ss, c):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest}:
      join.pick(Nat.is_eq(k, l), k, s, rest, P.Lanes.less(rest, l), Re.Lanes.only(rest, l), y, c, h, g, t => r => join.past(rest, l, y, c, t, r))

# LEMMA: the spaces after the turn are behind c
def spaces.past(+ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +gone: H.Spots(), +c: Nat, +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, h: P.Cover(Re.Own.room(ss2, l, y), Ap.app(Re.Own.room(ss, l, y), gone)),
  +p: N.Spaces.past(ss, c), g: N.Notes.past(gone, c)) -> N.Spaces.past(ss2, c):
  join.past(ss2, l, y, c, (%e : N.Spaces.past(_, c); less.past(ss, l, c, p)), cover.past(Re.Own.room(ss2, l, y), Ap.app(Re.Own.room(ss, l, y), gone), c, h, app.past(Re.Own.room(ss, l, y), gone, c, room.past(ss, l, y, c, p), g)))

# The lanes from 1 on
# -------------------

def SpansPast(+ss: List<&2, S.Lane>, +y: Rt.Layout, +c: Nat) -> Data:
  N.Notes.past(S.Spaces.spans(ss, y), c)

def spans.less.pick(b: Bool, +k: Nat, s: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +y: Rt.Layout, +c: Nat, h: SpansPast(Con{S.Lane{k, s}, rest}, y, c), i: SpansPast(rest, y, c) -> SpansPast(less, y, c)) -> SpansPast(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s}, less}), y, c):
  match b s h:
    case True{} S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, t}}}:
      t
    case False{} S.Space{_, _, _, _, _, _} Tuple{e, Tuple{f, Tuple{o, t}}}:
      (e, (f, (o, i(t))))

def spans.less(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +c: Nat, h: SpansPast(ss, y, c)) -> SpansPast(P.Lanes.less(ss, l), y, c):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest} h0:
      spans.less.pick(Nat.is_eq(k, l), k, s, rest, P.Lanes.less(rest, l), y, c, h0, t => spans.less(rest, l, y, c, t))

def spans.only.pick(b: Bool, +k: Nat, s: S.Space, +rest: List<&2, S.Lane>, +only: List<&2, S.Lane>, +y: Rt.Layout, +c: Nat, h: SpansPast(Con{S.Lane{k, s}, rest}, y, c), i: SpansPast(rest, y, c) -> SpansPast(only, y, c)) -> SpansPast(Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only), y, c):
  match b s h:
    case True{} S.Space{_, _, _, _, _, _} Tuple{e, Tuple{f, Tuple{o, _}}}:
      (e, (f, (o, Unit{})))
    case False{} S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, t}}}:
      i(t)

def spans.only(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +c: Nat, h: SpansPast(ss, y, c)) -> SpansPast(Re.Lanes.only(ss, l), y, c):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest} h0:
      spans.only.pick(Nat.is_eq(k, l), k, s, rest, Re.Lanes.only(rest, l), y, c, h0, t => spans.only(rest, l, y, c, t))

def spans.join.pick(b: Bool, +k: Nat, s: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +only: List<&2, S.Lane>, +y: Rt.Layout, +c: Nat, h: SpansPast(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s}, less}), y, c), g: SpansPast(Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only), y, c),
  i: SpansPast(less, y, c) -> SpansPast(only, y, c) -> SpansPast(rest, y, c)) -> SpansPast(Con{S.Lane{k, s}, rest}, y, c):
  match b s h g:
    case True{} S.Space{_, _, _, _, _, _} t Tuple{e, Tuple{f, Tuple{o, _}}}:
      (e, (f, (o, t)))
    case False{} S.Space{_, _, _, _, _, _} Tuple{e, Tuple{f, Tuple{o, t}}} r:
      (e, (f, (o, i(t, r))))

def spans.join(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +c: Nat, h: SpansPast(P.Lanes.less(ss, l), y, c), g: SpansPast(Re.Lanes.only(ss, l), y, c)) -> SpansPast(ss, y, c):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest}:
      spans.join.pick(Nat.is_eq(k, l), k, s, rest, P.Lanes.less(rest, l), Re.Lanes.only(rest, l), y, c, h, g, t => r => spans.join(rest, l, y, c, t, r))

def spans.past(+ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +gone: H.Spots(), +c: Nat, +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, h: P.Cover(Re.Own.spans(ss2, l, y), Ap.app(Re.Own.spans(ss, l, y), gone)), +p: SpansPast(ss, y, c), g: N.Notes.past(gone, c)) -> SpansPast(ss2, y, c):
  spans.join(ss2, l, y, c, (%e : SpansPast(_, y, c); spans.less(ss, l, y, c, p)), cover.past(Re.Own.spans(ss2, l, y), Ap.app(Re.Own.spans(ss, l, y), gone), c, h, app.past(Re.Own.spans(ss, l, y), gone, c, spans.only(ss, l, y, c, p), g)))

# the first lane stands first
def Led(ss: List<&2, S.Lane>) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{S.Lane{k, _}, _}:
      {k == 0n : Nat}

def led(+y: Rt.Layout, +shown: H.Spots(), +ns: H.Spots(), ss: List<&2, S.Lane>, h: S.Cells.last(y, shown, ns, ss)) -> Led(ss):
  match ss h:
    case Nil{} e:
      match e:
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Tuple{z, _}:
      z

def lanes.tail(ss: List<&2, S.Lane>) -> List<&2, S.Lane>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# LEMMA: the lanes from 1 on are behind the word b after the turn of such a lane
def others.tail(+i: Nat, +s: S.Space, +s2: S.Space, +rest: List<&2, S.Lane>, +rest2: List<&2, S.Lane>, +y: Rt.Layout, +gone: H.Spots(), +c: Nat, +e: {P.Lanes.less(Con{S.Lane{0n, s}, rest}, 1n+i) == P.Lanes.less(Con{S.Lane{0n, s2}, rest2}, 1n+i) : List<&2, S.Lane>},
  h: P.Cover(Re.Own.spans(Con{S.Lane{0n, s2}, rest2}, 1n+i, y), Ap.app(Re.Own.spans(Con{S.Lane{0n, s}, rest}, 1n+i, y), gone)), +p: SpansPast(rest, y, c), g: N.Notes.past(gone, c)) -> SpansPast(rest2, y, c):
  spans.past(rest, rest2, 1n+i, y, gone, c, Equal.cong(List<&2, S.Lane>, List<&2, S.Lane>, t => lanes.tail(t), Con{S.Lane{0n, s}, P.Lanes.less(rest, 1n+i)}, Con{S.Lane{0n, s2}, P.Lanes.less(rest2, 1n+i)}, e), h, p, g)

def others.past(l: Nat, +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, +y: Rt.Layout, +b: Nat, +gone: H.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), ss2: List<&2, S.Lane>, z1: Led(ss), z2: Led(ss2),
  e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, h: P.Cover(Re.Own.spans(ss2, l, y), Ap.app(Re.Own.spans(ss, l, y), gone)), g: N.Notes.past(gone, b), n: N.Notes.past(ns2, b), o: N.Others.past(y, b, S.Cells{m, shown, ns, ss})) -> N.Others.past(y, b, S.Cells{m2, shown2, ns2, ss2}):
  match l ne ss ss2 z1 z2 e h o:
    case 0n ne _ _ _ _ _ _ _:
      K.ft(N.Others.past(y, b, S.Cells{m2, shown2, ns2, ss2}), ne)
    case 1n++i _ Nil{} _ z _ _ _ _:
      match z:
    case 1n++i _ Con{_, _} Nil{} _ z _ _ _:
      match z:
    case 1n++i _ Con{S.Lane{+k, +s}, +rest} Con{S.Lane{+k2, +s2}, +rest2} +z1 +z2 e h o:
      Tu.past.join(ns2, S.Spaces.spans(rest2, y), b, n, others.tail(i, s, s2, rest, rest2, y, gone, b,
        (%z2 : {P.Lanes.less(Con{S.Lane{0n, s}, rest}, 1n+i) == P.Lanes.less(Con{S.Lane{_, s2}, rest2}, 1n+i) : List<&2, S.Lane>}; %z1 : {P.Lanes.less(Con{S.Lane{_, s}, rest}, 1n+i) == P.Lanes.less(Con{S.Lane{k2, s2}, rest2}, 1n+i) : List<&2, S.Lane>}; e),
        (%z2 : P.Cover(Re.Own.spans(Con{S.Lane{_, s2}, rest2}, 1n+i, y), Ap.app(Re.Own.spans(Con{S.Lane{0n, s}, rest}, 1n+i, y), gone)); %z1 : P.Cover(Re.Own.spans(Con{S.Lane{k2, s2}, rest2}, 1n+i, y), Ap.app(Re.Own.spans(Con{S.Lane{_, s}, rest}, 1n+i, y), gone)); h),
        Tu.past.right(ns, S.Spaces.spans(rest, y), b, o), g))

# Apart from a place
# ------------------

def cover.apart(ps: H.Spots(), +qs: H.Spots(), +x: Nat, +k: Nat, h: P.Cover(ps, qs), +c: Hp.Spots.apart(qs, x, k)) -> Hp.Spots.apart(ps, x, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, t}:
      (E.in.spot(qs, x, k, a, n, c, i), cover.apart(rest, qs, x, k, t, c))

def join.apart.pick(b: Bool, +k: Nat, +s: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +only: List<&2, S.Lane>, +y: Rt.Layout, +a: Nat, +n: Nat, h: Hp.Spots.apart(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s}, less}), y), a, n),
  g: Hp.Spots.apart(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only), y), a, n), i: Hp.Spots.apart(S.Spaces.spans(less, y), a, n) -> Hp.Spots.apart(S.Spaces.spans(only, y), a, n) -> Hp.Spots.apart(S.Spaces.spans(rest, y), a, n)) ->
  Hp.Spots.apart(S.Spaces.spans(Con{S.Lane{k, s}, rest}, y), a, n):
  match b s h g:
    case True{} S.Space{_, _, _, _, _, _} t Tuple{e, Tuple{f, Tuple{o, _}}}:
      (e, (f, (o, t)))
    case False{} S.Space{_, _, _, _, _, _} Tuple{e, Tuple{f, Tuple{o, t}}} r:
      (e, (f, (o, i(t, r))))

def join.apart(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +a: Nat, +n: Nat, h: Hp.Spots.apart(S.Spaces.spans(P.Lanes.less(ss, l), y), a, n), g: Hp.Spots.apart(Re.Own.spans(ss, l, y), a, n)) -> Hp.Spots.apart(S.Spaces.spans(ss, y), a, n):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest}:
      join.apart.pick(Nat.is_eq(k, l), k, s, rest, P.Lanes.less(rest, l), Re.Lanes.only(rest, l), y, a, n, h, g, t => r => join.apart(rest, l, y, a, n, t, r))

def less.apart(+ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +a: Nat, +n: Nat, h: Hp.Spots.apart(S.Spaces.spans(ss, y), a, n)) -> Hp.Spots.apart(S.Spaces.spans(P.Lanes.less(ss, l), y), a, n):
  L.fst(Hp.Spots.apart(S.Spaces.spans(P.Lanes.less(ss, l), y), a, n), Unit, P.less.apart(ss, l, y, [Gc.Spot{a, n}], (h, Unit{})))

# LEMMA: the spans after the turn are apart from a place that was apart from the spans and from gone
def spans.apart(+ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +gone: H.Spots(), +a: Nat, +n: Nat, +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, h: P.Cover(Re.Own.spans(ss2, l, y), Ap.app(Re.Own.spans(ss, l, y), gone)),
  +c: Hp.Spots.apart(S.Spaces.spans(ss, y), a, n), g: Hp.Spots.apart(gone, a, n)) -> Hp.Spots.apart(S.Spaces.spans(ss2, y), a, n):
  join.apart(ss2, l, y, a, n, (%e : Hp.Spots.apart(S.Spaces.spans(_, y), a, n); less.apart(ss, l, y, a, n, c)),
    cover.apart(Re.Own.spans(ss2, l, y), Ap.app(Re.Own.spans(ss, l, y), gone), a, n, h, P.apart.join(Re.Own.spans(ss, l, y), gone, a, n, Cl.own(ss, l, y, a, n, c), g)))

# What the turn shows, and the notes
# ----------------------------------

def news(js: H.Spots(), +ps: H.Spots(), +ss: List<&2, S.Lane>, +c: Nat, h: Re.Shown.new(js, ps), +p: N.Notes.past(ps, c)) -> Tu.News(js, ss, c):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{o, i}, t}:
      ((o, Inl{in.past(ps, c, a, n, p, i)}), news(rest, ps, ss, c, t, p))

def notes.had(ps: H.Spots(), +qs: H.Spots(), +ss: List<&2, S.Lane>, +c: Nat, h: Re.All.had(ps, qs)) -> Tu.Notes.go(ps, qs, ss, c):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{e, t}:
      (Inl{e}, notes.had(rest, qs, ss, c, t))

def notes.app(xs: H.Spots(), +ys: H.Spots(), +qs: H.Spots(), +ss: List<&2, S.Lane>, +c: Nat, h: Tu.News(xs, ss, c), g: Tu.Notes.go(ys, qs, ss, c)) -> Tu.Notes.go(Ap.app(xs, ys), qs, ss, c):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, e}, t}:
      (Inr{e}, notes.app(rest, ys, qs, ss, c, t, g))

def notes(+ns: H.Spots(), +ns2: H.Spots(), +ps: H.Spots(), +ss: List<&2, S.Lane>, +c: Nat, h: Re.Notes.step(ns, ns2, ps), +p: N.Notes.past(ps, c)) -> Tu.Notes.go(ns2, ns, ss, c):
  match h:
    case Tuple{+xs, Tuple{+ks, Tuple{e, Tuple{x, k}}}}:
      %Equal.sym(H.Spots(), ns2, Ap.app(xs, ks), e) : Tu.Notes.go(_, ns, ss, c)
      notes.app(xs, ks, ns, ss, c, news(xs, ps, ss, c, x, p), notes.had(ks, ns, ss, c, k))

# The turn
# --------

# all that the lane writes
def Writes(+y: Rt.Layout, +l: Nat, +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: H.Spots()) -> H.Spots():
  List.append(&2, Gc.Spot, Re.Own.spans(ss, l, y), List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)))

# LEMMA: it is apart from what the notes and the spans are apart from
def writes(+y: Rt.Layout, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +r: Re.Recs.now(rs, S.Cells{m, shown, ns, ss}, u, w), +hg: Re.All.had(gone, ns),
  +hn: Hp.Spots.apart(ns, a, n), hs: Hp.Spots.apart(S.Spaces.spans(ss, y), a, n)) -> Hp.Spots.apart(Writes(y, l, ss, rs, gone), a, n):
  P.apart.join(Re.Own.spans(ss, l, y), List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), a, n, Cl.own(ss, l, y, a, n, hs),
    P.apart.join(gone, Re.Rec.spots(rs), a, n, Cl.had.apart(gone, ns, a, n, hg, hn), Pl.recs.apart(rs, S.Cells{m, shown, ns, ss}, u, w, a, n, r, Cl.recs.far(rs, S.Cells{m, shown, ns, ss}, u, w, a, n, r, hn))))

# the shown cells before b have the words that they had
def low.same(ps: H.Spots(), +y: Rt.Layout, +l: Nat, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +r: Re.Recs.now(rs, S.Cells{m, shown, ns, ss}, u, w), +hg: Re.All.had(gone, ns),
  +wr: S.Wrote(m, m2, Writes(y, l, ss, rs, gone)), hn: Ap.Apart(ps, ns), hs: Ap.Apart(ps, S.Spaces.spans(ss, y))) -> Hp.Spots.same(N.Shown.low(ps, b), m, m2):
  match ps hn hs:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{+an, tn} Tuple{+sp, ts}:
      Tu.low.pick(Nat.is_le(Nat.add(n, a), b), a, n, N.Shown.low(rest, b), b, m, m2, {==}, _ => Pl.wrote.words(m, m2, Writes(y, l, ss, rs, gone), a, n, writes(y, l, m, shown, ns, ss, rs, gone, u, w, a, n, r, hg, an, sp), wr),
        low.same(rest, y, l, m, m2, shown, ns, ss, rs, gone, u, w, b, r, hg, wr, tn, ts))

def ends.refl(+v: Mm.Buffers) -> E.Ends.up(v, v):
  +e => a => i => (e, (a, (i, K.le.refl(e))))

# LEMMA: what the checkpoint of the call c below the word b says of the cells and of the memory
def kept(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +rs: Re.Recs(), +gone: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, +mo: U32,
  +f: Tu.Fine(N.Prog.layout(g), shown, ns, ss), +r: Re.Recs.now(rs, S.Cells{m, shown, ns, ss}, u, w), +hg: Re.All.had(gone, ns), +h2: Re.Notes.step(ns, ns2, Re.New.places(ss, l, N.Prog.layout(g), gone)), +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, +nw: Re.Shown.new(js, Ap.app(Re.Own.room(ss, l, N.Prog.layout(g)), gone)),
  +c1: P.Cover(Re.Own.spans(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.spans(ss, l, N.Prog.layout(g)), gone)), +c2: P.Cover(Re.Own.room(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.room(ss, l, N.Prog.layout(g)), gone)), +wr: S.Wrote(m, m2, Writes(N.Prog.layout(g), l, ss, rs, gone)),
  +li: E.Links.same(E.Marks(), w, w, N.Prog.two(g)), +old: Gc.Le(Rt.Layout.old(N.Prog.layout(g)), b), +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, +z1: Led(ss), +z2: Led(ss2), kp: N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{m, shown, ns, ss}), hd: E.Held(g, q, m, w, c, b)) ->
  Gc.And(N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b)):
  ((+f1, +f2), (_, (+f4, +f5))) = f
  ((+p, +cr), (sd, (cl, (rl, +ot)))) = kp
  +y = N.Prog.layout(g)
  +np = Tu.others.notes(y, b, m, shown, ns, ss, ot)
  +x = Rt.Layout.old(y)
  +j = E.Below(y, b)
  +sp = S.Spaces.spans(ss, y)
  +cc = Ap.apart.app(ns, sp, x, j, cr)
  +cn = L.fst(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc)
  +cs = L.snd(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc)
  +gp = had.past(gone, ns, b, hg, np)
  +rf = K.le.refl(b)
  +pp = app.past(Re.Own.room(ss, l, y), gone, b, room.past(ss, l, y, b, p), gp)
  +nn = news(js, Ap.app(Re.Own.room(ss, l, y), gone), ss, b, nw, pp)
  +ng = notes(ns, ns2, Ap.app(Re.Own.room(ss, l, y), gone), ss, b, h2, pp)
  +up = {E.span.le(x, b, old) : Gc.Le(Nat.add(j, x), b)}
  +hs = low.same(shown, y, l, m, m2, shown, ns, ss, rs, gone, u, w, b, r, hg, wr, f1, f2)
  +low = writes(y, l, m, shown, ns, ss, rs, gone, u, w, Rt.Bottom.frame(), 2n, r, hg, E.low.of(ns, f4), E.low.of(sp, f5))
  +lo = N.Shown.low(shown, b)
  (((spaces.past(ss, ss2, l, y, gone, b, e, c2, p, gp), P.apart.join(ns2, S.Spaces.spans(ss2, y), x, j, Tu.notes.clear(ns2, ns, ss, b, x, j, cn, Tu.past.less(ss, Nat.add(j, x), b, up, p), up, ng), spans.apart(ss, ss2, l, y, gone, x, j, e, c1, cs, Cl.had.apart(gone, ns, x, j, hg, cn)))),
    (Tu.sides.app(js, shown, ss, b, b, p, rf, nn, sd), ((%Equal.sym(H.Spots(), N.Shown.low(Ap.app(js, shown), b), lo, Tu.low.app(js, shown, ss, b, b, p, rf, nn)) : Lh.Closed(_, _, m2);
      Lh.closed.stay(lo, lo, m, m2, (hs, Pl.wrote.words(m, m2, Writes(y, l, ss, rs, gone), Rt.Bottom.frame(), 2n, low, wr)), hs, cl)), (Tu.real.app(js, shown, ss, y, b, b, old, p, rf, nn, rl), others.past(l, ne, y, b, gone, m, shown, ns, ss, m2, Ap.app(js, shown), ns2, ss2, z1, z2, e, c1, gp, Tu.notes.past(ns2, ns, ss, b, b, p, rf, np, ng), ot))))),
    E.stays(g, q, m, m2, w, w, c, b, Writes(y, l, ss, rs, gone), li, ends.refl(w), writes(y, l, m, shown, ns, ss, rs, gone, u, w, x, j, r, hg, cn, cs), low, wr, hd))

# LEMMA: the hole stays empty
def hole(+v: Mm.Buffers, +two: Nat, +y: Rt.Layout, +l: Nat, +b: Nat, +n: Nat, +mo: U32, +shown: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +gone: H.Spots(), +np: N.Notes.past(ns, b), +fu: Ro.Some.words(gone), +hg: Re.All.had(gone, ns), +h2: Re.Notes.step(ns, ns2, Re.New.places(ss, l, y, gone)),
  +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, +nw: Re.Shown.new(js, Ap.app(Re.Own.room(ss, l, y), gone)), +c2: P.Cover(Re.Own.room(ss2, l, y), Ap.app(Re.Own.room(ss, l, y), gone)), h: Tu.Hole(v, two, b, n, mo, shown, ns, ss)) -> Tu.Hole(v, two, b, n, mo, Ap.app(js, shown), ns2, ss2):
  match h:
    case Tuple{k, Inl{z}}:
      (k, Inl{z})
    case Tuple{k, Inr{Tuple{mm, Tuple{+p, +a}}}}:
      +r = Ap.apart.app(shown, ns, b, n, a)
      +cs = L.fst(Hp.Spots.apart(shown, b, n), Hp.Spots.apart(ns, b, n), r)
      +cn = L.snd(Hp.Spots.apart(shown, b, n), Hp.Spots.apart(ns, b, n), r)
      +c = Nat.add(n, b)
      +gp = had.over(gone, ns, b, n, hg, fu, np, cn)
      +pp = app.past(Re.Own.room(ss, l, y), gone, c, room.past(ss, l, y, c, p), gp)
      +nn = news(js, Ap.app(Re.Own.room(ss, l, y), gone), ss, c, nw, pp)
      (k, Inr{(mm, (spaces.past(ss, ss2, l, y, gone, c, e, c2, p, gp), P.apart.join(Ap.app(js, shown), ns2, b, n, P.apart.join(js, shown, b, n, Tu.news.clear(js, ss, c, b, n, p, K.le.refl(c), nn), cs), Tu.notes.clear(ns2, ns, ss, c, b, n, cn, p, K.le.refl(c), notes(ns, ns2, Ap.app(Re.Own.room(ss, l, y), gone), ss, c, h2, pp)))))})

# The first lane
# --------------

def Head(ss: List<&2, S.Lane>) -> Maybe<&2, S.Space>:
  match ss:
    case Nil{}:
      None{}
    case Con{S.Lane{_, s}, _}:
      Some{s}

def head.less(ss: List<&2, S.Lane>, +i: Nat, +y: Rt.Layout, +shown: H.Spots(), +ns: H.Spots(), h: S.Cells.last(y, shown, ns, ss)) -> {Head(P.Lanes.less(ss, 1n+i)) == Head(ss) : Maybe<&2, S.Space>}:
  match ss h:
    case Nil{} e:
      match e:
    case Con{S.Lane{+k, S.Space{+s0, +l0, +b0, +o0, +r0, +y0}}, +rest} Tuple{+z, _}:
      +s = {S.Space{s0, l0, b0, o0, r0, y0} : S.Space}
      %Equal.sym(Nat, k, 0n, z) : {Head(Bool.pick(List<&2, S.Lane>, Nat.is_eq(_, 1n+i), rest, Con{S.Lane{_, s}, P.Lanes.less(rest, 1n+i)})) == Some{s} : Maybe<&2, S.Space>}
      {==}

def head(+ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, l: Nat, +y: Rt.Layout, +shown: H.Spots(), +ns: H.Spots(), +shown2: H.Spots(), +ns2: H.Spots(), +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, h: S.Cells.last(y, shown, ns, ss),
  g: S.Cells.last(y, shown2, ns2, ss2)) -> {Head(ss) == Head(ss2) : Maybe<&2, S.Space>}:
  match l ne e:
    case 0n ne _:
      K.ft({Head(ss) == Head(ss2) : Maybe<&2, S.Space>}, ne)
    case 1n++i _ e:
      Equal.trans(Maybe<&2, S.Space>, Head(ss), Head(P.Lanes.less(ss, 1n+i)), Head(ss2), Equal.sym(Maybe<&2, S.Space>, Head(P.Lanes.less(ss, 1n+i)), Head(ss), head.less(ss, i, y, shown, ns, h)),
        Equal.trans(Maybe<&2, S.Space>, Head(P.Lanes.less(ss, 1n+i)), Head(P.Lanes.less(ss2, 1n+i)), Head(ss2), Equal.cong(List<&2, S.Lane>, Maybe<&2, S.Space>, t => Head(t), P.Lanes.less(ss, 1n+i), P.Lanes.less(ss2, 1n+i), e), head.less(ss2, i, y, shown2, ns2, g)))

# LEMMA: the clauses on its nursery read no more than its space
def rests(ss: List<&2, S.Lane>, ss2: List<&2, S.Lane>, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, e: {Head(ss) == Head(ss2) : Maybe<&2, S.Space>}, h: N.Root.rests(ss, y, two, v, mo, ck, b)) -> N.Root.rests(ss2, y, two, v, mo, ck, b):
  match ss ss2 e h:
    case _ Nil{} _ _:
      Unit{}
    case Nil{} Con{S.Lane{+k, +s}, +more} e _:
      K.none.some(S.Space, N.Root.rests(Con{S.Lane{k, s}, more}, y, two, v, mo, ck, b), s, e)
    case Con{S.Lane{_, +s}, _} Con{S.Lane{+k, +t}, +more} e h:
      %K.some.inj(S.Space, s, t, e) : N.Root.rests(Con{S.Lane{k, _}, more}, y, two, v, mo, ck, b)
      h

def room.one(+k: Nat, +k2: Nat, s: S.Space, +rest: List<&2, S.Lane>, +more: List<&2, S.Lane>, +c: Ss.Call, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +b: Nat, h: N.Root.room(Some{c}, Con{S.Lane{k, s}, rest}, y, two, v, b)) -> N.Root.room(Some{c}, Con{S.Lane{k2, s}, more}, y, two, v, b):
  match s h:
    case S.Space{_, _, _, _, _, _} h:
      h

def room(ss: List<&2, S.Lane>, ss2: List<&2, S.Lane>, +c: Ss.Call, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +b: Nat, e: {Head(ss) == Head(ss2) : Maybe<&2, S.Space>}, h: N.Root.room(Some{c}, ss, y, two, v, b)) -> N.Root.room(Some{c}, ss2, y, two, v, b):
  match ss ss2 e h:
    case _ Nil{} _ _:
      Unit{}
    case Nil{} Con{S.Lane{+k, +s}, +more} e _:
      K.none.some(S.Space, N.Root.room(Some{c}, Con{S.Lane{k, s}, more}, y, two, v, b), s, e)
    case Con{S.Lane{+k, +s}, +rest} Con{S.Lane{+k2, +t}, +more} e h:
      %K.some.inj(S.Space, s, t, e) : N.Root.room(Some{c}, Con{S.Lane{k2, _}, more}, y, two, v, b)
      room.one(k, k2, s, rest, more, c, y, two, v, b, h)

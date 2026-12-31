# A turn of a lane keeps the checkpoint
# =====================================
#
# One lemma for all kinds of turns in which the first lane does not make or leave the checkpoint: what a lane does in a turn changes the cells only so (Goes), and then the text of the checkpoint holds again (Checked).
# Checked is N.Check.now of lanes_now.bend with the word b and the hole n by name, and with what lanes_ground.bend adds.
#
#   it writes     in its own places, in the notes, and from its old space on (its memory may get longer)
#   it shows      new cells, and makes new notes, that start behind the start of a nursery or of an old space, or behind lo
#   its memory    has the watched frames where they were, and its nursery and old space start behind such a place. A lane that comes has all of it behind lo, where the pieces start
#   control       the words of the checkpoint are as before: only the first lane has them in its slice, and only Pieces.make, Halt and Back.go write them

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_ground.bend as E

# The text
# --------

# N.Hole.now, for a hole of n words
def Hole(+v: Mm.Buffers, +two: Nat, +b: Nat, +n: Nat, +m: U32, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>) -> Data:
  Gc.And(S.Link.is(v, two, G.At.hole(), S.Bytes(n)), Gc.Alt({n == 0n : Nat}, Gc.And({m == G.Mode.many() : U32}, Gc.And(N.Spaces.past(ss, Nat.add(n, b)), Hp.Spots.apart(Ap.app(shown, notes), b, n)))))

# what the state of the lanes does not say yet
def More(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +b: Nat) -> Data:
  match ck:
    case None{}:
      Unit
    case Some{+c}:
      Gc.And(E.Held(g, q, m, v, c, b), E.Clear(N.Prog.layout(g), b, notes, ss))

def Checked(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat) -> Data:
  Gc.And(N.Check.at(g, q, S.Cells{m, shown, notes, ss}, v, ck, b), Gc.And(N.Check.kept(ck, b, mo, S.Cells{m, shown, notes, ss}), Gc.And(Hole(v, N.Prog.two(g), b, n, mo, shown, notes, ss), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.last(), 0), More(g, q, m, notes, ss, v, ck, b)))))

# LAW: it says what the state says
def now(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat, h: Checked(g, q, m, shown, notes, ss, v, mo, ck, b, n)) -> N.Check.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck):
  (a, (k, ((hl, hh), (l, _)))) = h
  (b, (a, (k, ((n, (hl, hh)), l))))

# What a turn does with the cells
# -------------------------------

# the word a is behind the start of the nursery or of the old space of one of the lanes
def Behind(ss: List<&2, S.Lane>, +a: Nat) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{S.Lane{_, S.Space{+start, _, _, +old, _, _}}, rest}:
      Gc.Alt(Gc.Alt(Gc.Le(start, a), Gc.Le(old, a)), Behind(rest, a))

# such new places, of one word or more
def News(ps: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.And(Gc.Le(1n, n), Gc.Alt(Gc.Le(lo, a), Behind(ss, a))), News(rest, ss, lo))

# each note was one, or is new
def Notes.go(ps: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Alt(Gc.Spots.has(notes, a, n), Gc.Alt(Gc.Le(lo, a), Behind(ss, a))), Notes.go(rest, notes, ss, lo))

# a lane has its watched frames where one of these lanes has them
def Based(ss: List<&2, S.Lane>, +base: Nat) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{S.Lane{_, S.Space{_, _, +x, _, _, _}}, rest}:
      Gc.Alt({base == x : Nat}, Based(rest, base))

# the memory of each lane
def Lanes.go(ts: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +lo: Nat) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Lane{_, S.Space{+start, _, +base, +old, _, _}}, rest}:
      Gc.And(Gc.And(Gc.Alt(Gc.Le(lo, Nat.sub(base, S.Watch.words())), Based(ss, base)), Gc.And(Gc.Alt(Gc.Le(lo, start), Behind(ss, start)), Gc.Alt(Gc.Le(lo, old), Behind(ss, old)))), Lanes.go(rest, ss, lo))

# where the lane with the memory s writes: E.Own, and k words from its old space on
def Own(+y: Rt.Layout, +l: Nat, +s: S.Space, +notes: H.Spots(), +k: Nat) -> H.Spots():
  Ap.app([Gc.Spot{Ap.Space.old(s), k}], E.Own(y, l, s, notes))

# the turn of the lane l. A lane that comes has no memory yet: it writes in its piece, which is a note, so l is the first lane then
def Goes(+y: Rt.Layout, +l: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>) -> Data:
  Gc.And(Hp.Ex(S.Space, s => Hp.Ex(Nat, k => Gc.And(Ap.Of(ss, l, s), S.Wrote(m, m2, Own(y, l, s, notes, k))))),
    Gc.And(Hp.Ex(H.Spots(), sh => Gc.And({shown2 == Ap.app(sh, shown) : H.Spots()}, News(sh, ss, lo))), Gc.And(Notes.go(notes2, notes, ss, lo), Lanes.go(ss2, ss, lo))))

# all words of the first lane that belong to it
def Marks() -> List<&2, U32>:
  Con{G.At.hole(), Con{G.At.last(), E.Marks()}}

# LAW: a turn that does no more than this keeps the checkpoint. lo: any word behind the hole; with a lane that comes, the word where the pieces start
def Turn.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+l: Nat -> @+lo: Nat -> @+m: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+m2: H.Mem() -> @+shown2: H.Spots() -> @+notes2: H.Spots() -> @+ss2: List<&2, S.Lane> -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @+mo: U32 -> @+ck: Maybe<&2, Ss.Call> -> @+b: Nat -> @+n: Nat ->
    Gc.Layout.fine(N.Prog.layout(g)) -> S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}) -> Gc.Le(Nat.add(n, b), lo) -> Goes(N.Prog.layout(g), l, lo, m, shown, notes, ss, m2, shown2, notes2, ss2) -> E.Links.same(Marks(), v, w, N.Prog.two(g)) ->
      Checked(g, q, m, shown, notes, ss, v, mo, ck, b, n) -> Checked(g, q, m2, shown2, notes2, ss2, w, mo, ck, b, n)

# Places
# ------

def behind.past(ss: List<&2, S.Lane>, +a: Nat, +c: Nat, p: N.Spaces.past(ss, c), h: Behind(ss, a)) -> Gc.Le(c, a):
  match ss p h:
    case Nil{} _ e:
      match e:
    case Con{S.Lane{_, S.Space{+start, _, _, _, _, _}}, _} Tuple{Tuple{+s, _}, _} Inl{Inl{+e}}:
      K.le.trans(c, start, a, s, e)
    case Con{S.Lane{_, S.Space{_, _, _, +old, _, _}}, _} Tuple{Tuple{_, +o}, _} Inl{Inr{+e}}:
      K.le.trans(c, old, a, o, e)
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, rest} Tuple{_, t} Inr{e}:
      behind.past(rest, a, c, t, e)

def new.past(+ss: List<&2, S.Lane>, +lo: Nat, +a: Nat, +c: Nat, +p: N.Spaces.past(ss, c), +l: Gc.Le(c, lo), h: Gc.Alt(Gc.Le(lo, a), Behind(ss, a))) -> Gc.Le(c, a):
  match h:
    case Inl{e}:
      K.le.trans(c, lo, a, l, e)
    case Inr{e}:
      behind.past(ss, a, c, p, e)

def lanes.past(ts: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +lo: Nat, +c: Nat, +p: N.Spaces.past(ss, c), +l: Gc.Le(c, lo), h: Lanes.go(ts, ss, lo)) -> N.Spaces.past(ts, c):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, _, _, +old, _, _}}, rest} Tuple{Tuple{_, Tuple{a, o}}, t}:
      ((new.past(ss, lo, start, c, p, l, a), new.past(ss, lo, old, c, p, l, o)), lanes.past(rest, ss, lo, c, p, l, t))

# the watched frames are clear of the k words from x on
def based(ss: List<&2, S.Lane>, +y: Rt.Layout, +base: Nat, +x: Nat, +k: Nat, h: Based(ss, base), c: Hp.Spots.apart(S.Spaces.spans(ss, y), x, k)) -> Gc.Alt(Gc.Le(Nat.add(k, x), Nat.sub(base, S.Watch.words())), Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), x)):
  match ss h c:
    case Nil{} e _:
      match e:
    case Con{S.Lane{_, S.Space{_, _, +z, _, _, _}}, _} Inl{+e} Tuple{+a, _}:
      %Equal.sym(Nat, base, z, e) : Gc.Alt(Gc.Le(Nat.add(k, x), Nat.sub(_, S.Watch.words())), Gc.Le(Nat.add(S.Watch.words(), Nat.sub(_, S.Watch.words())), x))
      a
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, rest} Inr{e} Tuple{_, Tuple{_, Tuple{_, t}}}:
      based(rest, y, base, x, k, e, t)

def watch.go(+ss: List<&2, S.Lane>, +y: Rt.Layout, +lo: Nat, +base: Nat, +x: Nat, +k: Nat, +l: Gc.Le(Nat.add(k, x), lo), +c: Hp.Spots.apart(S.Spaces.spans(ss, y), x, k), h: Gc.Alt(Gc.Le(lo, Nat.sub(base, S.Watch.words())), Based(ss, base))) ->
  Gc.Alt(Gc.Le(Nat.add(k, x), Nat.sub(base, S.Watch.words())), Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), x)):
  match h:
    case Inl{e}:
      Inl{K.le.trans(Nat.add(k, x), lo, Nat.sub(base, S.Watch.words()), l, e)}
    case Inr{e}:
      based(ss, y, base, x, k, e, c)

def lanes.clear(ts: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +y: Rt.Layout, +lo: Nat, +x: Nat, +k: Nat, +c: Hp.Spots.apart(S.Spaces.spans(ss, y), x, k), +p: N.Spaces.past(ss, Nat.add(k, x)), +l: Gc.Le(Nat.add(k, x), lo), h: Lanes.go(ts, ss, lo)) -> Hp.Spots.apart(S.Spaces.spans(ts, y), x, k):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, +r, _}}, rest} Tuple{Tuple{w, Tuple{a, o}}, t}:
      (watch.go(ss, y, lo, base, x, k, l, c, w), (Inl{new.past(ss, lo, start, Nat.add(k, x), p, l, a)}, (Inl{new.past(ss, lo, old, Nat.add(k, x), p, l, o)}, lanes.clear(rest, ss, y, lo, x, k, c, p, l, t))))

def has.apart(ps: H.Spots(), +a: Nat, +n: Nat, +x: Nat, +k: Nat, h: Gc.Spots.has(ps, a, n), c: Hp.Spots.apart(ps, x, k)) -> Gc.Alt(Gc.Le(Nat.add(k, x), a), Gc.Le(Nat.add(n, a), x)):
  match ps h c:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+z, +j}, _} Inl{Tuple{+e, +f}} Tuple{+d, _}:
      %e : Gc.Alt(Gc.Le(Nat.add(k, x), _), Gc.Le(Nat.add(n, _), x))
      %f : Gc.Alt(Gc.Le(Nat.add(k, x), z), Gc.Le(Nat.add(_, z), x))
      d
    case Con{Gc.Spot{_, _}, rest} Inr{e} Tuple{_, t}:
      has.apart(rest, a, n, x, k, e, t)

def note.go(+notes: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, +a: Nat, +n: Nat, +x: Nat, +k: Nat, c: Hp.Spots.apart(notes, x, k), +p: N.Spaces.past(ss, Nat.add(k, x)), +l: Gc.Le(Nat.add(k, x), lo), h: Gc.Alt(Gc.Spots.has(notes, a, n), Gc.Alt(Gc.Le(lo, a), Behind(ss, a)))) ->
  Gc.Alt(Gc.Le(Nat.add(k, x), a), Gc.Le(Nat.add(n, a), x)):
  match h:
    case Inl{e}:
      has.apart(notes, a, n, x, k, e, c)
    case Inr{e}:
      Inl{new.past(ss, lo, a, Nat.add(k, x), p, l, e)}

def notes.clear(ps: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, +x: Nat, +k: Nat, +c: Hp.Spots.apart(notes, x, k), +p: N.Spaces.past(ss, Nat.add(k, x)), +l: Gc.Le(Nat.add(k, x), lo), h: Notes.go(ps, notes, ss, lo)) -> Hp.Spots.apart(ps, x, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{e, t}:
      (note.go(notes, ss, lo, a, n, x, k, c, p, l, e), notes.clear(rest, notes, ss, lo, x, k, c, p, l, t))

def news.clear(ps: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, +x: Nat, +k: Nat, +p: N.Spaces.past(ss, Nat.add(k, x)), +l: Gc.Le(Nat.add(k, x), lo), h: News(ps, ss, lo)) -> Hp.Spots.apart(ps, x, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, e}, t}:
      (Inl{new.past(ss, lo, a, Nat.add(k, x), p, l, e)}, news.clear(rest, ss, lo, x, k, p, l, t))

def past.less(ss: List<&2, S.Lane>, +c: Nat, +d: Nat, +l: Gc.Le(c, d), h: N.Spaces.past(ss, d)) -> N.Spaces.past(ss, c):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, _, _, +old, _, _}}, rest} Tuple{Tuple{a, o}, t}:
      ((K.le.trans(c, d, start, l, a), K.le.trans(c, d, old, l, o)), past.less(rest, c, d, l, t))

# Shown cells
# -----------

# a new one is behind b, so it is not before it
def low.new(b0: Bool, +a: Nat, +n: Nat, +b: Nat, +e: {Nat.is_le(Nat.add(n, a), b) == b0 : Bool}, +some: Gc.Le(1n, n), +l: Gc.Le(b, a)) -> {b0 == False{} : Bool}:
  match b0:
    case False{}:
      {==}
    case True{}:
      K.ff(({True{} == False{} : Bool}), L.lin([a, n, b], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.V{2n}, L.V{0n}}], (e, (some, (l, Unit{}))), {==}))

def low.app(ps: H.Spots(), +shown: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, +b: Nat, +p: N.Spaces.past(ss, b), +l: Gc.Le(b, lo), h: News(ps, ss, lo)) -> {N.Shown.low(Ap.app(ps, shown), b) == N.Shown.low(shown, b) : H.Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{some, e}, t}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(n, a), b), False{}, low.new(Nat.is_le(Nat.add(n, a), b), a, n, b, {==}, some, new.past(ss, lo, a, b, p, l, e))) : {Bool.pick(H.Spots(), _, Con{Gc.Spot{a, n}, N.Shown.low(Ap.app(rest, shown), b)}, N.Shown.low(Ap.app(rest, shown), b)) == N.Shown.low(shown, b) : H.Spots()}
      low.app(rest, shown, ss, lo, b, p, l, t)

def sides.app(ps: H.Spots(), +shown: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, +b: Nat, +p: N.Spaces.past(ss, b), +l: Gc.Le(b, lo), h: News(ps, ss, lo), s: N.Shown.sides(shown, b)) -> N.Shown.sides(Ap.app(ps, shown), b):
  match ps h:
    case Nil{} _:
      s
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, e}, t}:
      (Inr{new.past(ss, lo, a, b, p, l, e)}, sides.app(rest, shown, ss, lo, b, p, l, t, s))

# where the lane writes
# ---------------------

# a place that is clear of the notes and of all lanes, behind the word of the arrays, and before the old space of the lane, is clear of all that the lane writes
def own.clear(+ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +notes: H.Spots(), +k: Nat, +a: Nat, +n: Nat, e: Ap.Of(ss, l, s), +far: Gc.Le(2n, a), up: Gc.Le(Nat.add(n, a), Ap.Space.old(s)), hn: Hp.Spots.apart(notes, a, n), hs: Hp.Spots.apart(S.Spaces.spans(ss, y), a, n)) -> Hp.Spots.apart(Own(y, l, s, notes, k), a, n):
  (Inl{up}, E.apart.both(S.Lane.spans(l, y, s), notes, a, n, E.lane.apart(l, y, s, a, n, far, E.of.clear(ss, y, l, s, a, n, e, hs)), hn))

def old.of.pick(b: Bool, +rest: List<&2, S.Lane>, +l: Nat, +s0: S.Space, +s: S.Space, +c: Nat, e: Ap.Next(rest, l, s0, s, b), h0: Gc.Le(c, Ap.Space.old(s0)), ih: Ap.Of(rest, l, s) -> Gc.Le(c, Ap.Space.old(s))) -> Gc.Le(c, Ap.Space.old(s)):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Gc.Le(c, Ap.Space.old(_))
      h0
    case False{}:
      ih(e)

def old.of(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +c: Nat, e: Ap.Of(ss, l, s), p: N.Spaces.past(ss, c)) -> Gc.Le(c, Ap.Space.old(s)):
  match ss p:
    case Nil{} _:
      K.none.some(S.Space, Gc.Le(c, Ap.Space.old(s)), s, e)
    case Con{S.Lane{+j, S.Space{+start, +lim, +base, +old, +r, +z}}, +rest} Tuple{Tuple{_, o}, t}:
      old.of.pick(Nat.is_eq(j, l), rest, l, S.Space{start, lim, base, old, r, z}, s, c, e, o, f => old.of(rest, l, s, c, f, t))

# one shown cell before the old space of the lane
def cell.same(+ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +notes: H.Spots(), +k: Nat, +a: Nat, +n: Nat, +m: H.Mem(), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, Own(y, l, s, notes, k)), +e: Ap.Of(ss, l, s), +up: Gc.Le(Nat.add(n, a), Ap.Space.old(s)),
  +hn: Hp.Spots.apart(notes, a, n), +hs: Hp.Spots.apart(S.Spaces.spans(ss, y), a, n), h: Gc.Alt(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), 0n))) -> {Hp.Mem.words(n, S.Puts.on(vs, m), a) == Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}:
  match h:
    case Inl{f}:
      Ap.puts.same(vs, m, Own(y, l, s, notes, k), a, n, own.clear(ss, y, l, s, notes, k, a, n, e, K.le.trans(2n, 4n, a, {==}, f), up, hn, hs), g)
    case Inr{+z}:
      %L.le.anti(0n, n, K.le.of_zero(n), K.le.trans(n, Nat.add(n, a), 0n, K.le.add(n, a), z)) : {Hp.Mem.words(_, S.Puts.on(vs, m), a) == Hp.Mem.words(_, m, a) : List<&2, Nt.Wd>}
      {==}

def low.pick(q: Bool, +a: Nat, +n: Nat, +rest: H.Spots(), +b: Nat, +m: H.Mem(), +k: H.Mem(), e: {Nat.is_le(Nat.add(n, a), b) == q : Bool}, f: Gc.Le(Nat.add(n, a), b) -> {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}, t: Hp.Spots.same(rest, m, k)) ->
  Hp.Spots.same(Bool.pick(H.Spots(), q, Con{Gc.Spot{a, n}, rest}, rest), m, k):
  match q:
    case True{}:
      (f(e), t)
    case False{}:
      t

# the shown cells before b have the words that they had
def low.same(ps: H.Spots(), +ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +notes: H.Spots(), +k: Nat, +b: Nat, +m: H.Mem(), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, Own(y, l, s, notes, k)), +e: Ap.Of(ss, l, s), +bo: Gc.Le(b, Ap.Space.old(s)),
  hn: Ap.Apart(ps, notes), hs: Ap.Apart(ps, S.Spaces.spans(ss, y)), hi: Hp.Spots.apart(ps, 0n, 4n)) -> Hp.Spots.same(N.Shown.low(ps, b), m, S.Puts.on(vs, m)):
  match ps hn hs hi:
    case Nil{} _ _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{+an, tn} Tuple{+sp, ts} Tuple{h, th}:
      low.pick(Nat.is_le(Nat.add(n, a), b), a, n, N.Shown.low(rest, b), b, m, S.Puts.on(vs, m), {==}, c => cell.same(ss, y, l, s, notes, k, a, n, m, vs, g, e, K.le.trans(Nat.add(n, a), b, Ap.Space.old(s), c, bo), an, sp, h),
        low.same(rest, ss, y, l, s, notes, k, b, m, vs, g, e, bo, tn, ts, th))

# The turn
# --------

def Fine(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>) -> Data:
  +sp = S.Spaces.spans(ss, y)
  Gc.And(Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, sp)), Gc.And(Hp.Spots.apart(shown, 0n, 4n), Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(sp, 0n, 4n))))

def fine.of(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +c: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Fine(y, shown, notes, ss):
  +sp = S.Spaces.spans(ss, y)
  +rest = Ap.app(notes, sp)
  +a = Ap.are.app(shown, rest, Ap.places.are(y, m, shown, notes, ss, c))
  +p0 = Ap.apart.app(shown, rest, 0n, 4n, Ap.places.low(y, m, shown, notes, ss, c))
  +p1 = Ap.apart.app(notes, sp, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(rest, 0n, 4n), p0))
  (Ap.apart.right(shown, notes, sp, L.snd(S.Yes(S.Spots.are_apart(rest)), Ap.Apart(shown, rest), a)), (L.fst(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(rest, 0n, 4n), p0), p1))

# the hole stays empty
def hole.go(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +b: Nat, +n: Nat, +mo: U32, +lo: Nat, +sh: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +l: Gc.Le(Nat.add(n, b), lo), +ns: News(sh, ss, lo), +ng: Notes.go(notes2, notes, ss, lo), +lg: Lanes.go(ss2, ss, lo),
  e: {S.Link(w, two, G.At.hole()) == S.Link(v, two, G.At.hole()) : Maybe<&2, U32>}, h: Hole(v, two, b, n, mo, shown, notes, ss)) -> Hole(w, two, b, n, mo, Ap.app(sh, shown), notes2, ss2):
  match h:
    case Tuple{k, Inl{z}}:
      (E.link.move(v, w, two, G.At.hole(), S.Bytes(n), e, k), Inl{z})
    case Tuple{k, Inr{Tuple{mm, Tuple{+p, +a}}}}:
      +r = Ap.apart.app(shown, notes, b, n, a)
      (E.link.move(v, w, two, G.At.hole(), S.Bytes(n), e, k), Inr{(mm, (lanes.past(ss2, ss, lo, Nat.add(n, b), p, l, lg),
        E.apart.both(Ap.app(sh, shown), notes2, b, n, E.apart.both(sh, shown, b, n, news.clear(sh, ss, lo, b, n, p, l, ns), L.fst(Hp.Spots.apart(shown, b, n), Hp.Spots.apart(notes, b, n), r)), notes.clear(notes2, notes, ss, lo, b, n, L.snd(Hp.Spots.apart(shown, b, n), Hp.Spots.apart(notes, b, n), r), p, l, ng))))})

def four(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(4n, Rt.Layout.old(y)):
  (+f, _) = fine
  K.le.trans(4n, Rt.Layout.start(y), Rt.Layout.old(y), K.le.trans(4n, Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y), {==}, f), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

# the checkpoint has its words between the start of the old space of one lane and b
def held.old(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat, h: E.Held(g, q, m, v, c, b)) -> Gc.Le(Rt.Layout.old(N.Prog.layout(g)), b):
  match g h:
    case N.Prog{_, +n, +y, _, +two, _} Tuple{_, Tuple{+a, Tuple{_, Tuple{+ws, Tuple{_, Tuple{Tuple{lo, hi}, _}}}}}}:
      K.le.trans(Rt.Layout.old(y), a, b, lo, K.le.trans(a, Nat.add(List.length(&2, Nt.Wd, ws), a), b, K.le.right(List.length(&2, Nt.Wd, ws), a), hi))

def none.at(g: N.Prog, +q: Ss.Fix, cs: S.Cells, cs2: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers, +b: Nat, e: {S.Link(w, N.Prog.two(g), G.At.ground()) == S.Link(v, N.Prog.two(g), G.At.ground()) : Maybe<&2, U32>}, h: N.Check.at(g, q, cs, v, None{}, b)) -> N.Check.at(g, q, cs2, w, None{}, b):
  match g cs cs2 e h:
    case N.Prog{_, _, _, _, +two, _} S.Cells{_, _, _, _} S.Cells{_, _, _, _} e0 h0:
      E.link.move(v, w, two, G.At.ground(), 0, e0, h0)

# what the text says of the checkpoint of the call c, once the turn is taken apart
def some.go(+g: N.Prog, +q: Ss.Fix, +l: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +sh: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +c: Ss.Call, +b: Nat, +s: S.Space, +k: Nat, +vs: List<&2, S.Put>,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +lb: Gc.Le(b, lo), +e: Ap.Of(ss, l, s), +gv: S.Puts.in(vs, Own(N.Prog.layout(g), l, s, notes, k)), +ns: News(sh, ss, lo), +ng: Notes.go(notes2, notes, ss, lo), +lg: Lanes.go(ss2, ss, lo), +li: E.Links.same(E.Marks(), v, w, N.Prog.two(g)),
  f: Fine(N.Prog.layout(g), shown, notes, ss), kp: N.Check.kept(Some{c}, b, mo, S.Cells{m, shown, notes, ss}), +old: Gc.Le(Rt.Layout.old(N.Prog.layout(g)), b), mm: Gc.And(E.Held(g, q, m, v, c, b), E.Clear(N.Prog.layout(g), b, notes, ss))) ->
  Gc.And(N.Check.kept(Some{c}, b, mo, S.Cells{S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2}), Gc.And(E.Held(g, q, S.Puts.on(vs, m), w, c, b), E.Clear(N.Prog.layout(g), b, notes2, ss2))):
  ((+f1, +f2), (+f3, (+f4, +f5))) = f
  (+p, (sd, cl)) = kp
  (hd, +cr) = mm
  +y = N.Prog.layout(g)
  +m2 = S.Puts.on(vs, m)
  +x = Rt.Layout.old(y)
  +j = E.Below(y, b)
  +sp = S.Spaces.spans(ss, y)
  +up = {E.span.le(x, b, old) : Gc.Le(Nat.add(j, x), b)}
  +cc = Ap.apart.app(notes, sp, x, j, cr)
  +cn = L.fst(Hp.Spots.apart(notes, x, j), Hp.Spots.apart(sp, x, j), cc)
  +cs = L.snd(Hp.Spots.apart(notes, x, j), Hp.Spots.apart(sp, x, j), cc)
  +px = past.less(ss, Nat.add(j, x), b, up, p)
  +xl = K.le.trans(Nat.add(j, x), b, lo, up, lb)
  +os = old.of(ss, l, s, b, e, p)
  +two = E.old.far(y, fine)
  +low = own.clear(ss, y, l, s, notes, k, Rt.Bottom.frame(), 2n, e, {==}, K.le.trans(4n, b, Ap.Space.old(s), K.le.trans(4n, x, b, four(y, fine), old), os), E.low.of(notes, f4), E.low.of(sp, f5))
  +hs = low.same(shown, ss, y, l, s, notes, k, b, m, vs, gv, e, os, f1, f2, f3)
  ((lanes.past(ss2, ss, lo, b, p, lb, lg), (sides.app(sh, shown, ss, lo, b, p, lb, ns, sd), (%Equal.sym(H.Spots(), N.Shown.low(Ap.app(sh, shown), b), N.Shown.low(shown, b), low.app(sh, shown, ss, lo, b, p, lb, ns)) : Lh.Closed(_, _, m2);
      Lh.closed.stay(N.Shown.low(shown, b), N.Shown.low(shown, b), m, m2, (hs, Ap.puts.same(vs, m, Own(y, l, s, notes, k), Rt.Bottom.frame(), 2n, low, gv)), hs, cl)))),
    (E.stays(g, q, m, m2, v, w, c, b, Own(y, l, s, notes, k), li, own.clear(ss, y, l, s, notes, k, x, j, e, two, K.le.trans(Nat.add(j, x), b, Ap.Space.old(s), up, os), cn, cs), low, (vs, ({==}, gv)), hd),
      E.apart.both(notes2, S.Spaces.spans(ss2, y), x, j, notes.clear(notes2, notes, ss, lo, x, j, cn, px, xl, ng), lanes.clear(ss2, ss, y, lo, x, j, cs, px, xl, lg))))

def some.end(+g: N.Prog, +q: Ss.Fix, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +w: Mm.Buffers, +mo: U32, +c: Ss.Call, +b: Nat, +n: Nat, ho: Hole(w, N.Prog.two(g), b, n, mo, shown, notes, ss), la: S.Link.is(w, N.Prog.two(g), G.At.last(), 0),
  h: Gc.And(N.Check.kept(Some{c}, b, mo, S.Cells{m, shown, notes, ss}), Gc.And(E.Held(g, q, m, w, c, b), E.Clear(N.Prog.layout(g), b, notes, ss)))) -> Checked(g, q, m, shown, notes, ss, w, mo, Some{c}, b, n):
  (kp, (+hd, cl)) = h
  (E.check(g, q, m, shown, notes, ss, w, c, b, hd), (kp, (ho, (la, (hd, cl)))))

def turn.of(+g: N.Prog, +q: Ss.Fix, +l: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +sh: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat, +s: S.Space, +k: Nat, +vs: List<&2, S.Put>,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +f: Fine(N.Prog.layout(g), shown, notes, ss), +nl: Gc.Le(Nat.add(n, b), lo), +e: Ap.Of(ss, l, s), +gv: S.Puts.in(vs, Own(N.Prog.layout(g), l, s, notes, k)), +ns: News(sh, ss, lo), +ng: Notes.go(notes2, notes, ss, lo), +lg: Lanes.go(ss2, ss, lo), li: E.Links.same(Marks(), v, w, N.Prog.two(g)),
  h: Checked(g, q, m, shown, notes, ss, v, mo, ck, b, n)) -> Checked(g, q, S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2, w, mo, ck, b, n):
  match ck li h:
    case None{} Tuple{+lh, Tuple{+ll, Tuple{+l0, _}}} Tuple{a, Tuple{kp, Tuple{ho, Tuple{la, _}}}}:
      (none.at(g, q, S.Cells{m, shown, notes, ss}, S.Cells{S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2}, v, w, b, l0, a), (kp, (hole.go(v, w, N.Prog.two(g), b, n, mo, lo, sh, shown, notes, ss, notes2, ss2, nl, ns, ng, lg, lh, ho), (E.link.move(v, w, N.Prog.two(g), G.At.last(), 0, ll, la), Unit{}))))
    case Some{+c} Tuple{+lh, Tuple{+ll, +l0}} Tuple{_, Tuple{kp, Tuple{ho, Tuple{la, Tuple{+hd, +cr}}}}}:
      some.end(g, q, m, S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2, w, mo, c, b, n, hole.go(v, w, N.Prog.two(g), b, n, mo, lo, sh, shown, notes, ss, notes2, ss2, nl, ns, ng, lg, lh, ho), E.link.move(v, w, N.Prog.two(g), G.At.last(), 0, ll, la),
        some.go(g, q, l, lo, m, shown, notes, ss, sh, notes2, ss2, v, w, mo, c, b, s, k, vs, fine, K.le.trans(b, Nat.add(n, b), lo, K.le.right(n, b), nl), e, gv, ns, ng, lg, l0, f, kp, held.old(g, q, m, v, c, b, hd), (hd, cr)))

def turn.go(+g: N.Prog, +q: Ss.Fix, +l: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +f: Fine(N.Prog.layout(g), shown, notes, ss), +nl: Gc.Le(Nat.add(n, b), lo), go: Goes(N.Prog.layout(g), l, lo, m, shown, notes, ss, m2, shown2, notes2, ss2), li: E.Links.same(Marks(), v, w, N.Prog.two(g)),
  h: Checked(g, q, m, shown, notes, ss, v, mo, ck, b, n)) -> Checked(g, q, m2, shown2, notes2, ss2, w, mo, ck, b, n):
  ((+s, (+k, (+e, (+vs, (+em, +gv))))), ((+sh, (+es, +ns)), (+ng, +lg))) = go
  %Equal.sym(H.Mem(), m2, S.Puts.on(vs, m), em) : Checked(g, q, _, shown2, notes2, ss2, w, mo, ck, b, n)
  %Equal.sym(H.Spots(), shown2, Ap.app(sh, shown), es) : Checked(g, q, S.Puts.on(vs, m), _, notes2, ss2, w, mo, ck, b, n)
  turn.of(g, q, l, lo, m, shown, notes, ss, sh, notes2, ss2, v, w, mo, ck, b, n, s, k, vs, fine, f, nl, e, gv, ns, ng, lg, li, h)

def turn() -> Turn.law():
  +g => +q => +l => +lo => +m => +shown => +notes => +ss => +m2 => +shown2 => +notes2 => +ss2 => +v => +w => +mo => +ck => +b => +n => +fine => +cells => +nl => go => li => h =>
    turn.go(g, q, l, lo, m, shown, notes, ss, m2, shown2, notes2, ss2, v, w, mo, ck, b, n, fine, fine.of(N.Prog.layout(g), m, shown, notes, ss, cells), nl, go, li, h)

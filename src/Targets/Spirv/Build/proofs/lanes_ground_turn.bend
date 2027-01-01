# A turn of a lane keeps the checkpoint
# =====================================
#
# One lemma for all kinds of turns in which the first lane does not make or leave the checkpoint: what a lane does in a turn changes the cells only so (Goes), and then the text of the checkpoint holds again (Checked).
# Checked is N.Check.now of lanes_now.bend with the word b and the hole n by name.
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
import ./lanes_words.bend as Lw
import ./lanes_told_words.bend as Tb
import ./lane_here.bend as Lhe
import ./lanes_sees.bend as Se

# The text
# --------

# N.Hole.now, for a hole of n words
def Hole(+v: Mm.Buffers, +two: Nat, +b: Nat, +n: Nat, +m: U32, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>) -> Data:
  Gc.And(S.Link.is(v, two, G.At.hole(), S.Bytes(n)), Gc.Alt({n == 0n : Nat}, Gc.And({m == G.Mode.many() : U32}, Gc.And(N.Spaces.past(ss, Nat.add(n, b)), Hp.Spots.apart(Ap.app(shown, notes), b, n)))))

def Checked(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat) -> Data:
  Gc.And(N.Check.at(g, q, S.Cells{m, shown, notes, ss}, v, ck, b), Gc.And(N.Check.kept(N.Prog.layout(g), ck, b, mo, S.Cells{m, shown, notes, ss}), Gc.And(Hole(v, N.Prog.two(g), b, n, mo, shown, notes, ss),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.last(), 0), Gc.And(N.Root.rests(ss, N.Prog.layout(g), N.Prog.two(g), v, mo, ck, b), Gc.And(N.Root.room(ck, ss, N.Prog.layout(g), N.Prog.two(g), v, b), N.Check.told(ck, g, S.Cells{m, shown, notes, ss}, v, mo, b)))))))

def now(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat, h: Checked(g, q, m, shown, notes, ss, v, mo, ck, b, n)) -> N.Check.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck):
  (a, (k, ((hl, hh), l))) = h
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

# the first lane keeps its nursery and the start of its old space: so it is when there are no pieces
def Still(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>) -> Data:
  match ss ts:
    case Con{S.Lane{_, S.Space{+start, +lim, _, +old, _, _}}, _} Con{S.Lane{_, S.Space{+start2, +lim2, _, +old2, _, _}}, _}:
      Gc.And({start2 == start : Nat}, Gc.And({lim2 == lim : Nat}, {old2 == old : Nat}))
    case _ _:
      Empty

# the end of the first nursery never goes back
def Rises(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>) -> Data:
  match ss ts:
    case Con{S.Lane{_, S.Space{_, +lim, _, _, _, _}}, _} Con{S.Lane{_, S.Space{_, +lim2, _, _, _, _}}, _}:
      Gc.Le(lim, lim2)
    case _ Nil{}:
      Unit
    case Nil{} Con{_, _}:
      Empty

# each of ps is one of the notes
def Had(ps: H.Spots(), +notes: H.Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Spots.has(notes, a, n), Had(rest, notes))

# the same for the lanes behind the first one: what they are after the turn, from what the lanes behind the first one were
def Tails.go(ts: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +lo: Nat) -> Data:
  match ts ss:
    case Nil{} _:
      Unit
    case Con{_, rest} Nil{}:
      Lanes.go(rest, Nil{}, lo)
    case Con{_, rest} Con{_, +old}:
      Lanes.go(rest, old, lo)

# the first lane, what it shows and the notes, without pieces
def Lone(+mo: U32, +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>) -> Data:
  Gc.Alt({mo == G.Mode.many() : U32}, Gc.And(Still(ss, ss2), Gc.And({shown2 == shown : H.Spots()}, Had(notes2, notes))))

# the turn of the lane l. Without pieces it shows no cell and makes no note. A lane that comes has no memory yet: it writes in its piece, which is a note, so l is the first lane then
def Goes(+y: Rt.Layout, +l: Nat, +lo: Nat, +mo: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>) -> Data:
  Gc.And(Hp.Ex(S.Space, s => Hp.Ex(Nat, k => Gc.And(Ap.Of(ss, l, s), S.Wrote(m, m2, Own(y, l, s, notes, k))))),
    Gc.And(Hp.Ex(H.Spots(), sh => Gc.And({shown2 == Ap.app(sh, shown) : H.Spots()}, News(sh, ss, lo))), Gc.And(Notes.go(notes2, notes, ss, lo), Gc.And(Gc.And(Lanes.go(ss2, ss, lo), Tails.go(ss2, ss, lo)), Gc.And(Rises(ss, ss2), Lone(mo, shown, shown2, notes, notes2, ss, ss2))))))

# from v to w no word of the memory changes that is in no place of a lane and in no note, below the word b where these begin: so the buffer still has the words of the checkpoint
def Untouched(+y: Rt.Layout, +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+b: Nat -> N.Spaces.past(ss, b) -> Hp.Spots.apart(Ap.app(notes, S.Spaces.spans(ss, y)), Rt.Layout.old(y), E.Below(y, b)) -> S.Words.both(Nat.double(E.Below(y, b)), v, 1, Nat.double(Rt.Layout.old(y)), w, 1, Nat.double(Rt.Layout.old(y)))

# and the memory of the first lane gets no shorter
def Quiet(+y: Rt.Layout, +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  Untouched(y, notes, ss, v, w) & E.Ends.up(v, w)

# all words of the first lane that belong to it
def Marks() -> List<&2, U32>:
  Con{G.At.class(), Con{G.At.hole(), Con{G.At.last(), E.Marks()}}}

# without a checkpoint the word N.Spare.kept stays. With one the first lane may be at work with the others, and then it is another
def Spares(ck: Maybe<&2, Ss.Call>, +y: Rt.Layout, +m: H.Mem(), +m2: H.Mem()) -> Data:
  match ck:
    case None{}:
      {Nt.Mem.get(m2, Nat.sub(Rt.Layout.start(y), 1n)) == Nt.Mem.get(m, Nat.sub(Rt.Layout.start(y), 1n)) : Nt.Wd}
    case Some{_}:
      Unit

def spares.refl(ck: Maybe<&2, Ss.Call>, +y: Rt.Layout, +m: H.Mem()) -> Spares(ck, y, m, m):
  match ck:
    case None{}:
      {==}
    case Some{_}:
      Unit{}

def spares.told(g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +b: Nat, sp: Spares(None{}, N.Prog.layout(g), m, m2), h: N.Check.told(None{}, g, S.Cells{m, shown, notes, ss}, v, mo, b)) ->
  N.Check.told(None{}, g, S.Cells{m2, shown2, notes2, ss2}, w, mo, b):
  match g sp h:
    case N.Prog{_, _, +y, _, _, _} sp0 h0:
      Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nat.sub(Rt.Layout.start(y), 1n)), Nt.Mem.get(m, Nat.sub(Rt.Layout.start(y), 1n)), Nt.Wd.num{Se.Cap.of(mo)}, sp0, h0)

# LAW: a turn that does no more than this keeps the checkpoint. lo: any word behind the hole; with a lane that comes, the word where the pieces start
def Turn.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+l: Nat -> @+lo: Nat -> @+m: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+m2: H.Mem() -> @+shown2: H.Spots() -> @+notes2: H.Spots() -> @+ss2: List<&2, S.Lane> -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @+mo: U32 -> @+ck: Maybe<&2, Ss.Call> -> @+b: Nat -> @+n: Nat ->
    Gc.Layout.fine(N.Prog.layout(g)) -> S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}) -> Gc.Le(Nat.add(n, b), lo) -> Goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, shown2, notes2, ss2) -> Spares(ck, N.Prog.layout(g), m, m2) -> E.Links.same(Marks(), v, w, N.Prog.two(g)) -> Quiet(N.Prog.layout(g), notes, ss, v, w) ->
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
    case N.Prog{_, +n, +y, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, w}}, _}}}}}}:
      K.le.trans(Rt.Layout.old(y), Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b, K.le.right(Rt.Layout.spare(y), Rt.Layout.old(y)), w)

def none.at(g: N.Prog, +q: Ss.Fix, cs: S.Cells, cs2: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers, +b: Nat, e: {S.Link(w, N.Prog.two(g), G.At.ground()) == S.Link(v, N.Prog.two(g), G.At.ground()) : Maybe<&2, U32>}, h: N.Check.at(g, q, cs, v, None{}, b)) -> N.Check.at(g, q, cs2, w, None{}, b):
  match g cs cs2 e h:
    case N.Prog{_, _, _, _, +two, _} S.Cells{_, _, _, _} S.Cells{_, _, _, _} e0 h0:
      E.link.move(v, w, two, G.At.ground(), 0, e0, h0)

# the shown cells have words and are behind the start of the old space, and the notes are behind the checkpoint
def real.app(ps: H.Spots(), +shown: H.Spots(), +ss: List<&2, S.Lane>, +y: Rt.Layout, +lo: Nat, +b: Nat, +old: Gc.Le(Rt.Layout.old(y), b), +p: N.Spaces.past(ss, b), +l: Gc.Le(b, lo), h: News(ps, ss, lo), s: N.Shown.real(shown, y)) -> N.Shown.real(Ap.app(ps, shown), y):
  match ps h:
    case Nil{} _:
      s
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{o, e}, t}:
      ((o, K.le.trans(Rt.Layout.old(y), b, a, old, new.past(ss, lo, a, b, p, l, e))), real.app(rest, shown, ss, y, lo, b, old, p, l, t, s))

def note.past(notes: H.Spots(), +b: Nat, +a: Nat, +n: Nat, p: N.Notes.past(notes, b), h: Gc.Spots.has(notes, a, n)) -> Gc.Le(b, a):
  match notes p h:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, _}, _} Tuple{l, _} Inl{Tuple{e, _}}:
      %e : Gc.Le(b, _)
      l
    case Con{Gc.Spot{_, _}, rest} Tuple{_, t} Inr{e}:
      note.past(rest, b, a, n, t, e)

def note.behind(+notes: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, +b: Nat, +a: Nat, +n: Nat, +p: N.Spaces.past(ss, b), +l: Gc.Le(b, lo), +np: N.Notes.past(notes, b), h: Gc.Alt(Gc.Spots.has(notes, a, n), Gc.Alt(Gc.Le(lo, a), Behind(ss, a)))) -> Gc.Le(b, a):
  match h:
    case Inl{e}:
      note.past(notes, b, a, n, np, e)
    case Inr{e}:
      new.past(ss, lo, a, b, p, l, e)

def notes.past(ps: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, +b: Nat, +p: N.Spaces.past(ss, b), +l: Gc.Le(b, lo), +np: N.Notes.past(notes, b), h: Notes.go(ps, notes, ss, lo)) -> N.Notes.past(ps, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{e, t}:
      (note.behind(notes, ss, lo, b, a, n, p, l, np, e), notes.past(rest, notes, ss, lo, b, p, l, np, t))

# The lanes from 1 on, behind the checkpoint
# ------------------------------------------

def past.join(xs: H.Spots(), +ys: H.Spots(), +c: Nat, h: N.Notes.past(xs, c), g: N.Notes.past(ys, c)) -> N.Notes.past(Ap.app(xs, ys), c):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{a, t}:
      (a, past.join(rest, ys, c, t, g))

def past.left(xs: H.Spots(), +ys: H.Spots(), +c: Nat, h: N.Notes.past(Ap.app(xs, ys), c)) -> N.Notes.past(xs, c):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{a, t}:
      (a, past.left(rest, ys, c, t))

def past.right(xs: H.Spots(), +ys: H.Spots(), +c: Nat, h: N.Notes.past(Ap.app(xs, ys), c)) -> N.Notes.past(ys, c):
  match xs h:
    case Nil{} h0:
      h0
    case Con{Gc.Spot{_, _}, rest} Tuple{_, t}:
      past.right(rest, ys, c, t)

# LEMMA: the notes are behind the checkpoint
def others.notes(+y: Rt.Layout, +b: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, h: N.Others.past(y, b, S.Cells{m, shown, notes, ss})) -> N.Notes.past(notes, b):
  match ss h:
    case Nil{} h0:
      h0
    case Con{_, +rest} h0:
      past.left(notes, S.Spaces.spans(rest, y), b, h0)

def based.under(ss: List<&2, S.Lane>, +y: Rt.Layout, +base: Nat, +b: Nat, p: N.Notes.past(S.Spaces.spans(ss, y), b), h: Based(ss, base)) -> Gc.Le(b, Nat.sub(base, S.Watch.words())):
  match ss p h:
    case Nil{} _ e:
      match e:
    case Con{S.Lane{_, S.Space{_, _, +x, _, _, _}}, _} Tuple{a, _} Inl{+e}:
      %Equal.sym(Nat, base, x, e) : Gc.Le(b, Nat.sub(_, S.Watch.words()))
      a
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, rest} Tuple{_, Tuple{_, Tuple{_, t}}} Inr{i}:
      based.under(rest, y, base, b, t, i)

def behind.under(ss: List<&2, S.Lane>, +y: Rt.Layout, +a: Nat, +b: Nat, p: N.Notes.past(S.Spaces.spans(ss, y), b), h: Behind(ss, a)) -> Gc.Le(b, a):
  match ss p h:
    case Nil{} _ e:
      match e:
    case Con{S.Lane{_, S.Space{+s, _, _, _, _, _}}, _} Tuple{_, Tuple{c, _}} Inl{Inl{e}}:
      K.le.trans(b, s, a, c, e)
    case Con{S.Lane{_, S.Space{_, _, _, +o, _, _}}, _} Tuple{_, Tuple{_, Tuple{c, _}}} Inl{Inr{e}}:
      K.le.trans(b, o, a, c, e)
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, rest} Tuple{_, Tuple{_, Tuple{_, t}}} Inr{i}:
      behind.under(rest, y, a, b, t, i)

def based.or(+ss: List<&2, S.Lane>, +y: Rt.Layout, +base: Nat, +lo: Nat, +b: Nat, +l: Gc.Le(b, lo), +p: N.Notes.past(S.Spaces.spans(ss, y), b), h: Gc.Alt(Gc.Le(lo, Nat.sub(base, S.Watch.words())), Based(ss, base))) -> Gc.Le(b, Nat.sub(base, S.Watch.words())):
  match h:
    case Inl{e}:
      K.le.trans(b, lo, Nat.sub(base, S.Watch.words()), l, e)
    case Inr{e}:
      based.under(ss, y, base, b, p, e)

def behind.or(+ss: List<&2, S.Lane>, +y: Rt.Layout, +a: Nat, +lo: Nat, +b: Nat, +l: Gc.Le(b, lo), +p: N.Notes.past(S.Spaces.spans(ss, y), b), h: Gc.Alt(Gc.Le(lo, a), Behind(ss, a))) -> Gc.Le(b, a):
  match h:
    case Inl{e}:
      K.le.trans(b, lo, a, l, e)
    case Inr{e}:
      behind.under(ss, y, a, b, p, e)

def spans.past(ts: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +y: Rt.Layout, +lo: Nat, +b: Nat, +l: Gc.Le(b, lo), +p: N.Notes.past(S.Spaces.spans(ss, y), b), h: Lanes.go(ts, ss, lo)) -> N.Notes.past(S.Spaces.spans(ts, y), b):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, _, +base, +old, _, _}}, rest} Tuple{Tuple{w, Tuple{a, o}}, t}:
      (based.or(ss, y, base, lo, b, l, p, w), (behind.or(ss, y, start, lo, b, l, p, a), (behind.or(ss, y, old, lo, b, l, p, o), spans.past(rest, ss, y, lo, b, l, p, t))))

# LEMMA: the lanes from 1 on are behind the checkpoint after the turn
def others.past(+y: Rt.Layout, +b: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), ss2: List<&2, S.Lane>, +l: Gc.Le(b, lo), n: N.Notes.past(notes2, b), g: Tails.go(ss2, ss, lo), h: N.Others.past(y, b, S.Cells{m, shown, notes, ss})) ->
  N.Others.past(y, b, S.Cells{m2, shown2, notes2, ss2}):
  match ss ss2 g h:
    case _ Nil{} _ _:
      n
    case Nil{} Con{_, +rest} t _:
      past.join(notes2, S.Spaces.spans(rest, y), b, n, spans.past(rest, Nil{}, y, lo, b, l, Unit{}, t))
    case Con{_, +old} Con{_, +rest} t h0:
      past.join(notes2, S.Spaces.spans(rest, y), b, n, spans.past(rest, old, y, lo, b, l, past.right(notes, S.Spaces.spans(old, y), b, h0), t))

# what the text says of the checkpoint of the call c, once the turn is taken apart
def some.go(+g: N.Prog, +q: Ss.Fix, +l: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +sh: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +c: Ss.Call, +b: Nat, +s: S.Space, +k: Nat, +vs: List<&2, S.Put>,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +lb: Gc.Le(b, lo), +e: Ap.Of(ss, l, s), +gv: S.Puts.in(vs, Own(N.Prog.layout(g), l, s, notes, k)), +ns: News(sh, ss, lo), +ng: Notes.go(notes2, notes, ss, lo), +lg: Lanes.go(ss2, ss, lo), +tg: Tails.go(ss2, ss, lo), +li: E.Links.same(E.Marks(), v, w, N.Prog.two(g)), rise: E.Ends.up(v, w),
  f: Fine(N.Prog.layout(g), shown, notes, ss), kp: N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{m, shown, notes, ss}), +old: Gc.Le(Rt.Layout.old(N.Prog.layout(g)), b), hd: E.Held(g, q, m, v, c, b)) ->
  Gc.And(N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2}), Gc.And(E.Held(g, q, S.Puts.on(vs, m), w, c, b), {Hp.Mem.words(E.Below(N.Prog.layout(g), b), S.Puts.on(vs, m), Rt.Layout.old(N.Prog.layout(g))) == Hp.Mem.words(E.Below(N.Prog.layout(g), b), m, Rt.Layout.old(N.Prog.layout(g))) : List<&2, Nt.Wd>})):
  ((+f1, +f2), (+f3, (+f4, +f5))) = f
  ((+p, +cr), (sd, (cl, (rl, +ot)))) = kp
  +y = N.Prog.layout(g)
  +m2 = S.Puts.on(vs, m)
  +x = Rt.Layout.old(y)
  +np = others.notes(y, b, m, shown, notes, ss, ot)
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
  (((lanes.past(ss2, ss, lo, b, p, lb, lg), E.apart.both(notes2, S.Spaces.spans(ss2, y), x, j, notes.clear(notes2, notes, ss, lo, x, j, cn, px, xl, ng), lanes.clear(ss2, ss, y, lo, x, j, cs, px, xl, lg))), (sides.app(sh, shown, ss, lo, b, p, lb, ns, sd), ((%Equal.sym(H.Spots(), N.Shown.low(Ap.app(sh, shown), b), N.Shown.low(shown, b), low.app(sh, shown, ss, lo, b, p, lb, ns)) : Lh.Closed(_, _, m2);
      Lh.closed.stay(N.Shown.low(shown, b), N.Shown.low(shown, b), m, m2, (hs, Ap.puts.same(vs, m, Own(y, l, s, notes, k), Rt.Bottom.frame(), 2n, low, gv)), hs, cl)), (real.app(sh, shown, ss, y, lo, b, old, p, lb, ns, rl), others.past(y, b, lo, m, shown, notes, ss, m2, Ap.app(sh, shown), notes2, ss2, lb, notes.past(notes2, notes, ss, lo, b, p, lb, np, ng), tg, ot))))),
    (E.stays(g, q, m, m2, v, w, c, b, Own(y, l, s, notes, k), li, rise, own.clear(ss, y, l, s, notes, k, x, j, e, two, K.le.trans(Nat.add(j, x), b, Ap.Space.old(s), up, os), cn, cs), low, (vs, ({==}, gv)), hd), Ap.puts.same(vs, m, Own(y, l, s, notes, k), x, j, own.clear(ss, y, l, s, notes, k, x, j, e, two, K.le.trans(Nat.add(j, x), b, Ap.Space.old(s), up, os), cn, cs), gv)))

def rest.of(+y: Rt.Layout, ck: Maybe<&2, Ss.Call>, +b: Nat, +c: U32, s: S.Space, s2: S.Space, +l: Nat, +l2: Nat, f: Still([S.Lane{l, s}], [S.Lane{l2, s2}]), h: N.Rested(y, ck, b, c, s)) -> N.Rested(y, ck, b, c, s2):
  match ck s s2 f h:
    case None{} S.Space{+start, +lim, _, +old, _, _} S.Space{+start2, +lim2, _, +old2, _, _} Tuple{e, Tuple{d, o}} Tuple{p, Tuple{r, a}}:
      (Equal.trans(Nat, start2, start, Rt.Layout.start(y), e, p), (Equal.trans(Nat, lim2, lim, Rt.Layout.lim(y), d, r), Equal.trans(Nat, old2, old, Rt.Layout.old(y), o, a)))
    case Some{_} S.Space{+start, +lim, _, _, _, _} S.Space{+start2, +lim2, _, _, _, _} Tuple{e, Tuple{+d, _}} Tuple{p, r}:
      (Equal.trans(Nat, start2, start, b, e, p), (%Equal.sym(Nat, lim2, lim, d) : Gc.Le(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), _)); r))

def still.of(+l: Nat, +l2: Nat, s: S.Space, s2: S.Space, +ss: List<&2, S.Lane>, +ts: List<&2, S.Lane>, h: Still(Con{S.Lane{l, s}, ss}, Con{S.Lane{l2, s2}, ts})) -> Still([S.Lane{l, s}], [S.Lane{l2, s2}]):
  match s s2 h:
    case S.Space{_, _, _, _, _, _} S.Space{_, _, _, _, _, _} h0:
      h0

def rests.some(+y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +l: Nat, +s: S.Space, +l2: Nat, +s2: S.Space, +e: {S.Link(w, two, G.At.class()) == S.Link(v, two, G.At.class()) : Maybe<&2, U32>}, f: Still([S.Lane{l, s}], [S.Lane{l2, s2}]),
  h: Gc.Alt({mo == G.Mode.many() : U32}, Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), N.Rested(y, ck, b, c, s))))) -> Gc.Alt({mo == G.Mode.many() : U32}, Hp.Ex(U32, c => Gc.And(S.Link.is(w, two, G.At.class(), c), N.Rested(y, ck, b, c, s2)))):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+c, Tuple{k, r}}}:
      Inr{(c, (E.link.move(v, w, two, G.At.class(), c, e, k), rest.of(y, ck, b, c, s, s2, l, l2, f, r)))}

# the nursery of the first lane, when there are no pieces
def rests.go(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +e: {S.Link(w, two, G.At.class()) == S.Link(v, two, G.At.class()) : Maybe<&2, U32>}, f: Gc.Alt({mo == G.Mode.many() : U32}, Still(ss, ts)),
  h: N.Root.rests(ss, y, two, v, mo, ck, b)) -> N.Root.rests(ts, y, two, w, mo, ck, b):
  match ss ts f h:
    case _ Nil{} _ _:
      Unit{}
    case _ Con{S.Lane{_, _}, _} Inl{x} _:
      Inl{x}
    case Con{S.Lane{+l, +s}, +rest} Con{S.Lane{+l2, +s2}, +more} Inr{z} h0:
      rests.some(y, two, v, w, mo, ck, b, l, s, l2, s2, e, still.of(l, l2, s, s2, rest, more, z), h0)
    case Nil{} Con{S.Lane{_, _}, _} Inr{z} _:
      match z:

def region(+y: Rt.Layout, +c: Ss.Call, +b: Nat, +mo: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, qu: Untouched(y, notes, ss, v, w), kp: N.Check.kept(y, Some{c}, b, mo, S.Cells{m, shown, notes, ss})) ->
  S.Words.both(Nat.double(E.Below(y, b)), v, 1, Nat.double(Rt.Layout.old(y)), w, 1, Nat.double(Rt.Layout.old(y))):
  ((p, a), _) = kp
  qu(b)(p)(a)

def link.top(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, l: E.Links.same(E.Marks(), v, w, two)) -> {S.Link(w, two, U32.add(G.At.back(), 4)) == S.Link(v, two, U32.add(G.At.back(), 4)) : Maybe<&2, U32>}:
  match l:
    case (_, (_, (_, (_, (_, (e, _)))))):
      e

# the buffer has the words of the checkpoint still
def told.go(g: N.Prog, +c: Ss.Call, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +b: Nat, h: N.Check.told(Some{c}, g, S.Cells{m, shown, notes, ss}, v, mo, b),
  +li: {S.Link(w, N.Prog.two(g), U32.add(G.At.back(), 4)) == S.Link(v, N.Prog.two(g), U32.add(G.At.back(), 4)) : Maybe<&2, U32>}, +r: S.Words.both(Nat.double(E.Below(N.Prog.layout(g), b)), v, 1, Nat.double(Rt.Layout.old(N.Prog.layout(g))), w, 1, Nat.double(Rt.Layout.old(N.Prog.layout(g)))),
  +e: {Hp.Mem.words(E.Below(N.Prog.layout(g), b), k, Rt.Layout.old(N.Prog.layout(g))) == Hp.Mem.words(E.Below(N.Prog.layout(g), b), m, Rt.Layout.old(N.Prog.layout(g))) : List<&2, Nt.Wd>}) -> N.Check.told(Some{c}, g, S.Cells{k, shown2, notes2, ss2}, w, mo, b):
  match g h li r e:
    case N.Prog{_, +n, +y, _, +two, +ms} Tuple{+t, Tuple{lt, Tuple{+le, ws}}} li0 r0 e0:
      +sm = {Tb.sub.mono(t, b, Rt.Layout.old(y), le) : Gc.Le(E.Below(y, t), E.Below(y, b))}
      (t, (E.link.move(v, w, two, U32.add(G.At.back(), 4), S.Bytes(t), li0, lt), (le,
        (%Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(E.Below(y, t), k, Rt.Layout.old(y)), Hp.Mem.words(E.Below(y, t), m, Rt.Layout.old(y)), Lhe.first(E.Below(y, t), E.Below(y, b), m, k, Rt.Layout.old(y), sm, e0)) : Lw.Words(_, n, ms, w, 1, Rt.Layout.old(y));
         Tb.moved(E.Below(y, t), E.Below(y, b), m, Lw.Marked(n, ms), v, w, Rt.Layout.old(y), sm, r0, ws)))))

def some.end(+g: N.Prog, +q: Ss.Fix, +m0: H.Mem(), +shown0: H.Spots(), +notes0: H.Spots(), +ss0: List<&2, S.Lane>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +c: Ss.Call, +b: Nat, +n: Nat, to: N.Check.told(Some{c}, g, S.Cells{m0, shown0, notes0, ss0}, v, mo, b), +l5: {S.Link(w, N.Prog.two(g), U32.add(G.At.back(), 4)) == S.Link(v, N.Prog.two(g), U32.add(G.At.back(), 4)) : Maybe<&2, U32>},
  rg: S.Words.both(Nat.double(E.Below(N.Prog.layout(g), b)), v, 1, Nat.double(Rt.Layout.old(N.Prog.layout(g))), w, 1, Nat.double(Rt.Layout.old(N.Prog.layout(g)))), ho: Hole(w, N.Prog.two(g), b, n, mo, shown, notes, ss),
  la: Gc.And(S.Link.is(w, N.Prog.two(g), G.At.last(), 0), Gc.And(N.Root.rests(ss, N.Prog.layout(g), N.Prog.two(g), w, mo, Some{c}, b), N.Root.room(Some{c}, ss, N.Prog.layout(g), N.Prog.two(g), w, b))),
  h: Gc.And(N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{m, shown, notes, ss}), Gc.And(E.Held(g, q, m, w, c, b), {Hp.Mem.words(E.Below(N.Prog.layout(g), b), m, Rt.Layout.old(N.Prog.layout(g))) == Hp.Mem.words(E.Below(N.Prog.layout(g), b), m0, Rt.Layout.old(N.Prog.layout(g))) : List<&2, Nt.Wd>}))) -> Checked(g, q, m, shown, notes, ss, w, mo, Some{c}, b, n):
  match la h:
    case Tuple{l1, Tuple{l2, l3}} Tuple{kp, Tuple{hd, e}}:
      (E.check(g, q, m, shown, notes, ss, w, c, b, hd), (kp, (ho, (l1, (l2, (l3, told.go(g, c, m0, shown0, notes0, ss0, m, shown, notes, ss, v, w, mo, b, to, l5, rg, e)))))))

def lone.still(+mo: U32, +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, h: Lone(mo, shown, shown2, notes, notes2, ss, ss2)) -> Gc.Alt({mo == G.Mode.many() : U32}, Still(ss, ss2)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{(s, _)}:
      Inr{s}

def had.none(ps: H.Spots(), h: Had(ps, Nil{})) -> {ps == Nil{} : H.Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{_, _}, _} Tuple{e, _}:
      match e:

def Bare(+mo: U32, +shown: H.Spots(), +notes: H.Spots()) -> Data:
  Gc.And({U32.is_eq(mo, G.Mode.many()) == False{} : Bool}, Gc.And({shown == Nil{} : H.Spots()}, {notes == Nil{} : H.Spots()}))

def none.shown(+mo: U32, +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, h: Lone(mo, shown, shown2, notes, notes2, ss, ss2), k: Bare(mo, shown, notes)) -> Bare(mo, shown2, notes2):
  match h k:
    case Inl{e} Tuple{no, _}:
      K.ff(Bare(mo, shown2, notes2), Equal.sym(Bool, True{}, False{}, (%e : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; no)))
    case Inr{Tuple{_, Tuple{e, hd}}} Tuple{no, Tuple{n, +z}}:
      (no, (Equal.trans(H.Spots(), shown2, shown, Nil{}, e, n), had.none(notes2, (%z : Had(notes2, _); hd))))

# the room behind the checkpoint
def room.go(ck: Maybe<&2, Ss.Call>, ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: Nat, e: {S.Link(w, two, G.At.class()) == S.Link(v, two, G.At.class()) : Maybe<&2, U32>}, f: Rises(ss, ts), h: N.Root.room(ck, ss, y, two, v, b)) -> N.Root.room(ck, ts, y, two, w, b):
  match ck ss ts f h:
    case None{} _ _ _ _:
      Unit{}
    case Some{_} _ Nil{} _ _:
      Unit{}
    case Some{_} Nil{} Con{_, _} x _:
      match x:
    case Some{_} Con{S.Lane{_, S.Space{_, +lim, _, _, _, _}}, _} Con{S.Lane{_, S.Space{_, +lim2, _, _, _, _}}, _} l Tuple{+c, Tuple{k, r}}:
      (c, (E.link.move(v, w, two, G.At.class(), c, e, k), K.le.trans(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim), Nat.add(Rt.Layout.spare(y), lim2), r, K.le.mono(Rt.Layout.spare(y), lim, lim2, l))))

def turn.of(+g: N.Prog, +q: Ss.Fix, +l: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +sh: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat, +s: S.Space, +k: Nat, +vs: List<&2, S.Put>,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +f: Fine(N.Prog.layout(g), shown, notes, ss), +nl: Gc.Le(Nat.add(n, b), lo), +e: Ap.Of(ss, l, s), +gv: S.Puts.in(vs, Own(N.Prog.layout(g), l, s, notes, k)), +ns: News(sh, ss, lo), +ng: Notes.go(notes2, notes, ss, lo), +lg: Lanes.go(ss2, ss, lo), +tg: Tails.go(ss2, ss, lo), +ri: Rises(ss, ss2), +st: Lone(mo, shown, Ap.app(sh, shown), notes, notes2, ss, ss2), sp: Spares(ck, N.Prog.layout(g), m, S.Puts.on(vs, m)), li: E.Links.same(Marks(), v, w, N.Prog.two(g)), qu: Quiet(N.Prog.layout(g), notes, ss, v, w),
  h: Checked(g, q, m, shown, notes, ss, v, mo, ck, b, n)) -> Checked(g, q, S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2, w, mo, ck, b, n):
  match ck sp li qu h:
    case None{} sp0 Tuple{+lc, Tuple{+lh, Tuple{+ll, Tuple{+l0, _}}}} _ Tuple{a, Tuple{kp, Tuple{ho, Tuple{la, Tuple{re, Tuple{rm, to}}}}}}:
      (none.at(g, q, S.Cells{m, shown, notes, ss}, S.Cells{S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2}, v, w, b, l0, a), (none.shown(mo, shown, Ap.app(sh, shown), notes, notes2, ss, ss2, st, kp), (hole.go(v, w, N.Prog.two(g), b, n, mo, lo, sh, shown, notes, ss, notes2, ss2, nl, ns, ng, lg, lh, ho),
        (E.link.move(v, w, N.Prog.two(g), G.At.last(), 0, ll, la), (rests.go(ss, ss2, N.Prog.layout(g), N.Prog.two(g), v, w, mo, None{}, b, lc, lone.still(mo, shown, Ap.app(sh, shown), notes, notes2, ss, ss2, st), re), (Unit{}, spares.told(g, m, shown, notes, ss, S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2, v, w, mo, b, sp0, to)))))))
    case Some{+c} _ Tuple{+lc, Tuple{+lh, Tuple{+ll, +l0}}} Tuple{qw, up} Tuple{a, Tuple{+kp, Tuple{ho, Tuple{la, Tuple{re, Tuple{rm, to}}}}}}:
      +hd = E.held(g, q, m, shown, notes, ss, v, c, b, a)
      some.end(g, q, m, shown, notes, ss, S.Puts.on(vs, m), Ap.app(sh, shown), notes2, ss2, v, w, mo, c, b, n, to, link.top(v, w, N.Prog.two(g), l0), region(N.Prog.layout(g), c, b, mo, m, shown, notes, ss, v, w, qw, kp), hole.go(v, w, N.Prog.two(g), b, n, mo, lo, sh, shown, notes, ss, notes2, ss2, nl, ns, ng, lg, lh, ho),
        (E.link.move(v, w, N.Prog.two(g), G.At.last(), 0, ll, la), (rests.go(ss, ss2, N.Prog.layout(g), N.Prog.two(g), v, w, mo, Some{c}, b, lc, lone.still(mo, shown, Ap.app(sh, shown), notes, notes2, ss, ss2, st), re), room.go(Some{c}, ss, ss2, N.Prog.layout(g), N.Prog.two(g), v, w, b, lc, ri, rm))),
        some.go(g, q, l, lo, m, shown, notes, ss, sh, notes2, ss2, v, w, mo, c, b, s, k, vs, fine, K.le.trans(b, Nat.add(n, b), lo, K.le.right(n, b), nl), e, gv, ns, ng, lg, tg, l0, up, f, kp, held.old(g, q, m, v, c, b, hd), hd))

def turn.go(+g: N.Prog, +q: Ss.Fix, +l: Nat, +lo: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +n: Nat,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +f: Fine(N.Prog.layout(g), shown, notes, ss), +nl: Gc.Le(Nat.add(n, b), lo), go: Goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, shown2, notes2, ss2), sp: Spares(ck, N.Prog.layout(g), m, m2), li: E.Links.same(Marks(), v, w, N.Prog.two(g)), qu: Quiet(N.Prog.layout(g), notes, ss, v, w),
  h: Checked(g, q, m, shown, notes, ss, v, mo, ck, b, n)) -> Checked(g, q, m2, shown2, notes2, ss2, w, mo, ck, b, n):
  ((+s, (+k, (+e, (+vs, (+em, +gv))))), ((+sh, (+es, +ns)), (+ng, ((+lg, +tg), (+ri, +st))))) = go
  %Equal.sym(H.Mem(), m2, S.Puts.on(vs, m), em) : Checked(g, q, _, shown2, notes2, ss2, w, mo, ck, b, n)
  %Equal.sym(H.Spots(), shown2, Ap.app(sh, shown), es) : Checked(g, q, S.Puts.on(vs, m), _, notes2, ss2, w, mo, ck, b, n)
  turn.of(g, q, l, lo, m, shown, notes, ss, sh, notes2, ss2, v, w, mo, ck, b, n, s, k, vs, fine, f, nl, e, gv, ns, ng, lg, tg, ri, (%es : Lone(mo, shown, _, notes, notes2, ss, ss2); st), (%em : Spares(ck, N.Prog.layout(g), m, _); sp), li, qu, h)

def turn() -> Turn.law():
  +g => +q => +l => +lo => +m => +shown => +notes => +ss => +m2 => +shown2 => +notes2 => +ss2 => +v => +w => +mo => +ck => +b => +n => +fine => +cells => +nl => go => sp => li => qu => h =>
    turn.go(g, q, l, lo, m, shown, notes, ss, m2, shown2, notes2, ss2, v, w, mo, ck, b, n, fine, fine.of(N.Prog.layout(g), m, shown, notes, ss, cells), nl, go, sp, li, qu, h)

# LAW: the same for the text of the state. No lane comes in this turn: so what it does (Goes) holds for each word lo
def Keeps.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+l: Nat -> @+m: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+m2: H.Mem() -> @+shown2: H.Spots() -> @+notes2: H.Spots() -> @+ss2: List<&2, S.Lane> -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @+mo: U32 -> @+ck: Maybe<&2, Ss.Call> ->
    Gc.Layout.fine(N.Prog.layout(g)) -> S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}) -> (@+lo: Nat -> Goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, shown2, notes2, ss2)) -> Spares(ck, N.Prog.layout(g), m, m2) -> E.Links.same(Marks(), v, w, N.Prog.two(g)) -> Quiet(N.Prog.layout(g), notes, ss, v, w) ->
      N.Check.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck) -> N.Check.now(g, q, S.Cells{m2, shown2, notes2, ss2}, w, mo, ck)

def keeps.go(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +fine: Gc.Layout.fine(N.Prog.layout(g)),
  +cells: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), go: @+lo: Nat -> Goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, shown2, notes2, ss2), sp: Spares(ck, N.Prog.layout(g), m, m2), li: E.Links.same(Marks(), v, w, N.Prog.two(g)), qu: Quiet(N.Prog.layout(g), notes, ss, v, w), h: N.Check.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck)) ->
  N.Check.now(g, q, S.Cells{m2, shown2, notes2, ss2}, w, mo, ck):
  match h:
    case Tuple{+b, Tuple{a, Tuple{k, Tuple{Tuple{+n, Tuple{hl, hh}}, r}}}}:
      now(g, q, m2, shown2, notes2, ss2, w, mo, ck, b, n, turn()(g)(q)(l)(Nat.add(n, b))(m)(shown)(notes)(ss)(m2)(shown2)(notes2)(ss2)(v)(w)(mo)(ck)(b)(n)(fine)(cells)(K.le.refl(Nat.add(n, b)))(go(Nat.add(n, b)))(sp)(li)(qu)((a, (k, ((hl, hh), r)))))

def keeps() -> Keeps.law():
  +g => +q => +l => +m => +shown => +notes => +ss => +m2 => +shown2 => +notes2 => +ss2 => +v => +w => +mo => +ck => +fine => +cells => go => sp => li => qu => h =>
    keeps.go(g, q, l, m, shown, notes, ss, m2, shown2, notes2, ss2, v, w, mo, ck, fine, cells, go, sp, li, qu, h)

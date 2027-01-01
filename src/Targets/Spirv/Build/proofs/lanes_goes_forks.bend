# What the turns with forks write is in the places of their lane
# ==============================================================
#
# The laws of lanes_jumps.bend for a fork that is noted, and for a value that takes the last entry away (pops), say what the lane writes: words of its watched frames, and two words of the record of each entry, which is a note.
# LEMMA noted, LEMMA popped: these are places of the lane (Own of lanes_ground_turn.bend). LEMMA noted.memory, LEMMA popped.memory: so the memory of the state stays as within of lanes_goes.bend says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_jumps.bend as J
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_goes.bend as Go

# Places in places
# ----------------

# each place of ls is a part of one of qs
def Into(ls: H.Spots(), +qs: H.Spots()) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+x, +k}, rest}:
      Gc.And(S.In(qs, x, k), Into(rest, qs))

def in.part(qs: H.Spots(), +x: Nat, +k: Nat, +a: Nat, +l: Gc.Le(x, a), +r: Gc.Le(1n+a, Nat.add(k, x)), h: S.In(qs, x, k)) -> S.In(qs, a, 1n):
  match qs h:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{+z, +j}, _} Inl{Tuple{b, c}}:
      Inl{(K.le.trans(z, x, a, b, l), K.le.trans(1n+a, Nat.add(k, x), Nat.add(j, z), r, c))}
    case Con{Gc.Spot{_, _}, rest} Inr{e}:
      Inr{in.part(rest, x, k, a, l, r, e)}

def in.into(ls: H.Spots(), +qs: H.Spots(), +a: Nat, i: Into(ls, qs), h: S.In(ls, a, 1n)) -> S.In(qs, a, 1n):
  match ls i h:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Tuple{b, _} Inl{Tuple{l, r}}:
      in.part(qs, x, k, a, l, r, b)
    case Con{Gc.Spot{_, _}, rest} Tuple{_, t} Inr{e}:
      in.into(rest, qs, a, t, e)

def puts.into(vs: List<&2, S.Put>, +ls: H.Spots(), +qs: H.Spots(), +i: Into(ls, qs), h: S.Puts.in(vs, ls)) -> S.Puts.in(vs, qs):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{S.Put{+a, _}, rest} Tuple{b, t}:
      (in.into(ls, qs, a, i, b), puts.into(rest, ls, qs, i, t))

# LEMMA
def wrote.into(+m: H.Mem(), +k: H.Mem(), +ls: H.Spots(), +qs: H.Spots(), +i: Into(ls, qs), h: S.Wrote(m, k, ls)) -> S.Wrote(m, k, qs):
  (+vs, (e, g)) = h
  (vs, (e, puts.into(vs, ls, qs, i, g)))

def in.right(ps: H.Spots(), +qs: H.Spots(), +a: Nat, +n: Nat, h: S.In(qs, a, n)) -> S.In(Ap.app(ps, qs), a, n):
  match ps:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, rest}:
      Inr{in.right(rest, qs, a, n, h)}

def in.left(ps: H.Spots(), +qs: H.Spots(), +a: Nat, +n: Nat, h: S.In(ps, a, n)) -> S.In(Ap.app(ps, qs), a, n):
  match ps h:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{_, _}, rest} Inr{e}:
      Inr{in.left(rest, qs, a, n, e)}

# The watched frames
# ------------------

def sub.zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the first word of them, for a lane whose frames are not at the start of the memory
def watch.base(+base: Nat, +h: Gc.Le(960n, base)) -> {Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n) == Nat.sub(base, 960n) : Nat}:
  +d = Nat.sub(base, 960n)
  %K.le.sub(960n, base, h) : {Nat.sub(Nat.add(Nat.sub(_, 959n), 0n), 1n) == d : Nat}
  %Equal.sym(Nat, Nat.add(d, 0n), d, K.add.zero(d)) : {Nat.sub(_, 0n) == d : Nat}
  sub.zero(d)

def sub.none(a: Nat, b: Nat, e: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.sub(b, a) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({1n+q == 0n : Nat}, Equal.sym(Bool, True{}, False{}, e))
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      sub.none(p, q, e)

def far.of(c: Bool, +base: Nat, +e: {Nat.is_le(960n, base) == c : Bool}, h: Gc.Le(4n, Nat.sub(base, 960n))) -> Gc.Le(960n, base):
  match c:
    case True{}:
      e
    case False{}:
      K.ff(Gc.Le(960n, base), (%sub.none(960n, base, e) : Gc.Le(4n, _); h))

# the places of the lane are not at the start of the memory
def far(+base: Nat, h: Gc.Alt(Gc.Le(4n, Nat.sub(base, 960n)), Gc.Le(Nat.add(960n, Nat.sub(base, 960n)), 0n))) -> Gc.Le(960n, base):
  match h:
    case Inl{e}:
      far.of(Nat.is_le(960n, base), base, {==}, e)
    case Inr{e}:
      K.ff(Gc.Le(960n, base), e)

def spans.watch(+y: Rt.Layout, s: S.Space, h: Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n)) -> S.In(S.Space.spans(y, s), Nat.sub(S.Space.watch(s, 0n), 1n), 960n):
  match s h:
    case S.Space{_, _, +base, _, _, _} Tuple{a, _}:
      +fa = {far(base, a) : Gc.Le(960n, base)}
      +e = {watch.base(base, fa) : {Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n) == Nat.sub(base, 960n) : Nat}}
      Inl{((%Equal.sym(Nat, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n), Nat.sub(base, 960n), e) : Gc.Le(Nat.sub(base, 960n), _); K.le.refl(Nat.sub(base, 960n))),
        (%Equal.sym(Nat, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n), Nat.sub(base, 960n), e) : Gc.Le(Nat.add(960n, _), Nat.add(960n, Nat.sub(base, 960n))); K.le.refl(Nat.add(960n, Nat.sub(base, 960n)))))}

def lane.in(l: Nat, +y: Rt.Layout, +s: S.Space, +a: Nat, +n: Nat, h: S.In(S.Space.spans(y, s), a, n)) -> S.In(S.Lane.spans(l, y, s), a, n):
  match l:
    case 0n:
      Inr{h}
    case 1n+_:
      h

def own.in(+y: Rt.Layout, +l: Nat, +s: S.Space, +notes: H.Spots(), +k: Nat, +a: Nat, +n: Nat, h: S.In(S.Lane.spans(l, y, s), a, n)) -> S.In(Tu.Own(y, l, s, notes, k), a, n):
  Inr{in.left(S.Lane.spans(l, y, s), notes, a, n, h)}

def note.in(+y: Rt.Layout, +l: Nat, +s: S.Space, +notes: H.Spots(), +k: Nat, +a: Nat, +n: Nat, h: S.In(notes, a, n)) -> S.In(Tu.Own(y, l, s, notes, k), a, n):
  Inr{in.right(S.Lane.spans(l, y, s), notes, a, n, h)}

def low.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), h: Hp.Spots.apart(S.Spaces.spans(ss, y), 0n, 4n)) -> Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n):
  E.of.clear(ss, y, l, s, 0n, 4n, e, h)

# The records
# -----------

# the last two words of a note of 6 words
def has.in(notes: H.Spots(), +id: Nat, h: Gc.Spots.has(notes, id, 6n)) -> S.In(notes, Nat.add(4n, id), 2n):
  match notes h:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Inl{Tuple{+e, +f}}:
      Inl{((%Equal.sym(Nat, x, id, e) : Gc.Le(_, Nat.add(4n, id)); K.le.right(4n, id)), (%Equal.sym(Nat, x, id, e) : Gc.Le(Nat.add(2n, Nat.add(4n, id)), Nat.add(k, _)); %Equal.sym(Nat, k, 6n, f) : Gc.Le(Nat.add(2n, Nat.add(4n, id)), Nat.add(_, id)); K.le.refl(Nat.add(6n, id))))}
    case Con{Gc.Spot{_, _}, rest} Inr{e}:
      Inr{has.in(rest, id, e)}

def told.into(es: List<&2, S.Entry>, +notes: H.Spots(), +u: Mm.Buffers, +y: Rt.Layout, +l: Nat, +s: S.Space, +k: Nat, h: J.Kept(es, notes, u)) -> Into(J.Told.spots(es), Tu.Own(y, l, s, notes, k)):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, rest} Tuple{_, t}:
      told.into(rest, notes, u, y, l, s, k, t)
    case Con{S.Entry{+id, _, _, _}, rest} Tuple{Tuple{e, _}, t}:
      (note.in(y, l, s, notes, k, Nat.add(4n, id), 2n, has.in(notes, id, e)), told.into(rest, notes, u, y, l, s, k, t))

# The lemmas
# ----------

def spans.low(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +c: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n):
  +sp = S.Spaces.spans(ss, y)
  +rest = Ap.app(notes, sp)
  +p0 = Ap.apart.app(shown, rest, 0n, 4n, Ap.places.low(y, m, shown, notes, ss, c))
  +p1 = Ap.apart.app(notes, sp, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(rest, 0n, 4n), p0))
  low.of(ss, y, l, s, e, L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(sp, 0n, 4n), p1))

def watch.own(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +k: Nat, +e: Ap.Of(ss, l, s), +c: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.In(Tu.Own(y, l, s, notes, k), Nat.sub(S.Space.watch(s, 0n), 1n), 960n):
  own.in(y, l, s, notes, k, Nat.sub(S.Space.watch(s, 0n), 1n), 960n, lane.in(l, y, s, Nat.sub(S.Space.watch(s, 0n), 1n), 960n, spans.watch(y, s, spans.low(y, m, shown, notes, ss, l, s, e, c))))

# LEMMA: what Note.law and Pushed.law write
def noted(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +k: Nat, +m2: H.Mem(), +e: Ap.Of(ss, l, s), +c: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), w: S.Wrote(m, m2, [J.Watch.spot(s)])) -> S.Wrote(m, m2, Tu.Own(y, l, s, notes, k)):
  wrote.into(m, m2, [J.Watch.spot(s)], Tu.Own(y, l, s, notes, k), (watch.own(y, m, shown, notes, ss, l, s, k, e, c), Unit{}), w)

# LEMMA: what Back.pops.law writes. u: the buffers that the records are read from, of which this lemma asks nothing
def popped(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +k: Nat, +m2: H.Mem(), +es: List<&2, S.Entry>, +u: Mm.Buffers, +e: Ap.Of(ss, l, s), +c: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +kp: J.Kept(es, notes, u),
  w: S.Wrote(m, m2, Con{J.Watch.spot(s), J.Told.spots(es)})) -> S.Wrote(m, m2, Tu.Own(y, l, s, notes, k)):
  wrote.into(m, m2, Con{J.Watch.spot(s), J.Told.spots(es)}, Tu.Own(y, l, s, notes, k), (watch.own(y, m, shown, notes, ss, l, s, k, e, c), told.into(es, notes, u, y, l, s, k, kp)), w)

# LEMMA: a turn that notes a fork keeps the memory of the state
def noted.memory(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +s: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +fine: Gc.Layout.fine(N.Prog.layout(g)), +c: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +e: Ap.Of(ss, l, s),
  +wr: S.Wrote(m, m2, [J.Watch.spot(s)]), sp: Tu.Spares(ck, N.Prog.layout(g), m, m2), li: E.Links.same(Tu.Marks(), v, w, N.Prog.two(g)), qu: Tu.Quiet(N.Prog.layout(g), notes, ss, v, w), h: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck)) -> N.Memory.now(g, q, S.Cells{m2, shown, notes, ss}, w, mo, ck):
  Go.within(g, q, l, m, shown, notes, ss, m2, notes, s, 0n, v, w, mo, ck, fine, c, e, noted(N.Prog.layout(g), m, shown, notes, ss, l, s, 0n, m2, e, c, wr), Go.had.refl(notes), sp, li, qu, h)

# LEMMA: a turn in which a value takes the last entry away keeps the memory of the state. notes2: the notes, maybe without the record of this entry
def popped.memory(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +notes2: H.Spots(), +s: S.Space, +es: List<&2, S.Entry>, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +fine: Gc.Layout.fine(N.Prog.layout(g)), +c: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +e: Ap.Of(ss, l, s),
  +kp: J.Kept(es, notes, u), +wr: S.Wrote(m, m2, Con{J.Watch.spot(s), J.Told.spots(es)}), +hn: Tu.Had(notes2, notes), sp: Tu.Spares(ck, N.Prog.layout(g), m, m2), li: E.Links.same(Tu.Marks(), v, w, N.Prog.two(g)), qu: Tu.Quiet(N.Prog.layout(g), notes, ss, v, w), h: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck)) -> N.Memory.now(g, q, S.Cells{m2, shown, notes2, ss}, w, mo, ck):
  Go.within(g, q, l, m, shown, notes, ss, m2, notes2, s, 0n, v, w, mo, ck, fine, c, e, popped(N.Prog.layout(g), m, shown, notes, ss, l, s, 0n, m2, es, u, e, c, kp, wr), hn, sp, li, qu, h)

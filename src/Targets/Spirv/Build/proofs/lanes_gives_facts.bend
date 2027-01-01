# What the state knows of a lane that gives its work up
# =====================================================
#
# A lane that left has its task (Mine of ./lanes_left_case.bend), or none (Gone). Both say what ./lanes_gives_on.bend and ./lanes_gives_off.bend want: Knows, and that the flag which it writes may be written (Right of ./lanes_flag_join.bend).
# And no offer is lost by it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_flag.bend as Fg
import ./lanes_gives_left.bend as Gl2
import ./lanes_gives_on.bend as On
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_right.bend as Gr2
import ./lanes_gives_slice.bend as Gs
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_gives_went.bend as Gw
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_told_only.bend as To
import ./lanes_rest_walk.bend as Wk
import ./lanes_rests_first.bend as F
import ./lanes_shows_views.bend as Sv2
import ./lanes_state.bend as S
import ./lanes_still_task.bend as Sk
import ./lanes_turned.bend as T
import ./lanes_turned_state.bend as Ts
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We

def Far() -> Data:
  Maybe<&2, N.Far>

def Es() -> Data:
  List<&2, S.Entry>

# No offer is lost
# ----------------

def two(b: Bool) -> {U32.is_eq(2, Gp.Later(b)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def three(b: Bool) -> {U32.is_eq(3, Gp.Later(b)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +wr: On.Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rl: N.Cells.real(N.Prog.layout(g), u, cl), +x: Nat, +j: U32, +hj: Gc.Le(1n+U32.to_nat(j), 12n), +ne: {U32.is_eq(j, Gp.Later(b)) == False{} : Bool}, +hm: Gc.Spots.has(N.Cells.notes(cl), x, 6n), +hn: Gc.Spots.has(N.Cells.notes(St.Told(id, b, cl)), x, 6n)) -> {We.Note.at(u, x, j) == We.Note.at(w, x, j) : Nat}:
  Equal.cong(Maybe<&2, U32>, Nat, z => U32.to_nat(Maybe.default(&2, U32, z, 0)), Me.Read(u, 1, U32.add(Ls.At(x), j)), Me.Read(w, 1, U32.add(Ls.At(x), j)),
    Equal.sym(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(x), j)), Me.Read(u, 1, U32.add(Ls.At(x), j)), Fg.same(g, 1n+k, id, Gp.Later(b), [17], Nil{}, cl, St.Told(id, b, cl), u, w, x, j, hj, rl, hm, hn, On.step(g, k, id, b, t, cl, u, bs, ds, w, wr), Inr{ne})))

def lost.one(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +wr: On.Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rl: N.Cells.real(N.Prog.layout(g), u, cl), +x: Nat, +hm: Gc.Spots.has(N.Cells.notes(cl), x, 6n), +hn: Gc.Spots.has(N.Cells.notes(St.Told(id, b, cl)), x, 6n)) -> {We.Is.lost(u, x) == We.Is.lost(w, x) : Bool}:
  %word(g, k, id, b, t, cl, u, bs, ds, w, wr, rl, x, 2, {==}, two(b), hm, hn) : {We.Is.lost(u, x) == Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(We.Note.at(w, x, 3), 3n)) : Bool}
  %word(g, k, id, b, t, cl, u, bs, ds, w, wr, rl, x, 3, {==}, three(b), hm, hn) : {We.Is.lost(u, x) == Bool.or(Nat.is_eq(We.Note.at(u, x, 2), 3n), Nat.is_eq(_, 3n)) : Bool}
  {==}

# LEMMA. ids: offers that are noted
def losts(ids: Re.Nats(), +g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +wr: On.Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rl: N.Cells.real(N.Prog.layout(g), u, cl), n: Rr.Noted(ids, cl), m: Rr.Noted(ids, St.Told(id, b, cl))) -> Gw.Losts(ids, u, w):
  match ids n m:
    case Nil{} _ _:
      {==}
    case Con{+x, +rest} Tuple{+a, n} Tuple{+c, m}:
      %lost.one(g, k, id, b, t, cl, u, bs, ds, w, wr, rl, x, a, c) : {We.Lost.of(Con{x, rest}, u) == Bool.pick(We.Nats(), _, Con{x, We.Lost.of(rest, w)}, We.Lost.of(rest, w)) : We.Nats()}
      Equal.cong(We.Nats(), We.Nats(), z => Bool.pick(We.Nats(), We.Is.lost(u, x), Con{x, z}, z), We.Lost.of(rest, u), We.Lost.of(rest, w), losts(rest, g, k, id, b, t, cl, u, bs, ds, w, wr, rl, n, m))

# The lane has its task
# ---------------------

def at(ts: Re.Tasks(), +u: S.Task, +i: Far(), +t: N.Turn, +o: Nat, +vs: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Tasks.now.far(i, ts, t, o, vs, cs, bs), ih: N.Task.in(ts, u)) -> N.Task.now.far(i, t, o, vs, cs, bs, u):
  match ts h ih:
    case Nil{} _ z:
      Empty.absurd(N.Task.now.far(i, t, o, vs, cs, bs, u), z)
    case Con{+x, rest} Tuple{a, _} Inl{+e}:
      %e : N.Task.now.far(i, t, o, vs, cs, bs, _)
      a
    case Con{_, rest} Tuple{_, r} Inr{z}:
      at(rest, u, i, t, o, vs, cs, bs, r, z)

def Lv(+g: N.Prog, +b: U32, +e: U32, +said: Re.Nats(), +cl: S.Cells, +u: Mm.Buffers, +own: Maybe<&2, S.Own>, +k: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es()) -> Data:
  N.Task.leaves(g, b, e, said, cl, u, Gr2.Waits(own, 1n+k, id, o, r, fs, es))

# the bank in which it said that it goes
def zero(+g: N.Prog, +k: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +id: Nat, +j: U32, y: S.View.of(u, 1n+k, N.Prog.two(g), v), +z: S.Note.is(v, id, j, 0), +one: S.Note.is(u, id, j, 1)) -> Empty:
  match y:
    case Tuple{_, Tuple{_, Tuple{+e, _}}}:
      +p = {U32.add(Ls.At(id), j) : U32}
      +q = {Equal.trans(Maybe<&2, U32>, Some{0}, Me.Read(v, 1, p), Some{1}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 1, p), Some{0}, z), Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, p), Me.Read(u, 1, p), Some{1}, F.read(u, v, 1, p, e), one)) : {Some{0} == Some{1} : Maybe<&2, U32>}}
      K.ff(Empty, Equal.sym(Bool, True{}, False{}, Equal.cong(U32, Bool, n => U32.is_eq(n, 0), 0, 1, K.some.inj(U32, 0, 1, q))))

def not.now(c: Bool, +g: N.Prog, +e: U32, +said: Re.Nats(), +cl: S.Cells, +u: Mm.Buffers, +own: Maybe<&2, S.Own>, +k: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +one: S.Note.is(u, id, U32.add(6, Me.Bit(Bool.not(c))), 1), h: Lv(g, Me.Bit(c), e, said, cl, u, own, k, id, o, r, fs, es)) -> Empty:
  match c h:
    case True{} Tuple{_, Tuple{_, Tuple{+v, Tuple{+y, Tuple{_, Tuple{Tuple{_, +z}, _}}}}}}:
      zero(g, k, u, v, id, 6, y, z, one)
    case False{} Tuple{_, Tuple{_, Tuple{+v, Tuple{+y, Tuple{_, Tuple{Tuple{_, +z}, _}}}}}}:
      zero(g, k, u, v, id, 7, y, z, one)

def said(own: Maybe<&2, S.Own>, +ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +n: Nat, +vs: Re.Nats(), +cl: S.Cells, +u: Mm.Buffers, +k: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +one: S.Note.is(u, id, U32.add(6, Me.Bit(Bool.not(c))), 1), h: N.Task.now.far(ix, O.T(g, q, s, c, e, wd), n, vs, cl, u, Gr2.Waits(own, 1n+k, id, o, r, fs, es))) -> Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es):
  match own h:
    case _ Inl{x}:
      Empty.absurd(Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es), x)
    case None{} Inr{Inl{x}}:
      Empty.absurd(Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, None{}, k, id, o, r, fs, es), x)
    case Some{S.Own{_, _, _}} Inr{Inl{x}}:
      Empty.absurd(Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es), x)
    case _ Inr{Inr{Inl{x}}}:
      Empty.absurd(Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es), not.now(c, g, e, vs, cl, u, own, k, id, o, r, fs, es, one, x))
    case _ Inr{Inr{Inr{Inl{x}}}}:
      x
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{x, _}}}}}}:
      Empty.absurd(Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es), x)
    case None{} Inr{Inr{Inr{Inr{Inr{x}}}}}:
      Empty.absurd(Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, None{}, k, id, o, r, fs, es), x)
    case Some{_} Inr{Inr{Inr{Inr{Inr{x}}}}}:
      Empty.absurd(Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es), x)

# its memory rests
def rest.of(+g: N.Prog, +k: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cl: S.Cells, +z: S.Space, +a: Mm.Buffers, h: N.Lane.leaves(g, 1n+k, own, es, r, fs, id, cl, z, a)) -> N.Room.rests(N.Prog.nums(g), cl, a, z):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}}}}}}}}}:
      x

def room(+g: N.Prog, +b: U32, +e: U32, +vs: Re.Nats(), +cl: S.Cells, +u: Mm.Buffers, +own: Maybe<&2, S.Own>, +k: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +v: Mm.Buffers, +vw: S.View.of(u, 1n+k, N.Prog.two(g), v), h: Lv(g, b, e, vs, cl, u, own, k, id, o, r, fs, es)) -> Gs.Room(g, k, cl, v):
  match h:
    case Tuple{_, Tuple{_, Tuple{+a, Tuple{+y, Tuple{_, Tuple{_, Tuple{+z, Tuple{+ei, +l}}}}}}}}:
      (z, (ei, Sk.rests(N.Prog.nums(g), cl, False{}, False{}, N.Prog.two(g), a, v, z, Sv2.sim(u, 1n+k, N.Prog.two(g), a, v, y, vw), rest.of(g, k, own, es, r, fs, id, cl, z, a, l))))

# the words of the record: what it writes, and what it does not
def words(c: Bool, +id: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +a: Gt.First(id, Bool.not(c), bs, ds), +r: St.Rest(ds, w), +tw: Sv.Twin(u, bs)) -> Gl2.Words(id, N.Other(Me.Bit(c)), Me.Bit(c), u, w):
  match c a:
    case True{} +a:
      ((Gl2.half(id, False{}, 6, u, bs, ds, w, {==}, a, r, tw), Gl2.half(id, False{}, 8, u, bs, ds, w, {==}, a, r, tw)), St.note(id, False{}, bs, ds, w, a, r))
    case False{} +a:
      ((Gl2.half(id, True{}, 7, u, bs, ds, w, {==}, a, r, tw), Gl2.half(id, True{}, 8, u, bs, ds, w, {==}, a, r, tw)), St.note(id, True{}, bs, ds, w, a, r))

def left.at(cl: S.Cells, +ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +n: Nat, +vs: Re.Nats(), +t: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +own: Maybe<&2, S.Own>, +k: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +wr: On.Wrote(g, k, id, Bool.not(c), t, cl, u, bs, ds, w), +rl: N.Cells.real(N.Prog.layout(g), u, cl), +wo: Gl2.Words(id, N.Other(Me.Bit(c)), Me.Bit(c), u, w), +no: {S.Nats.has(S.Entries.ids(es), id) == False{} : Bool}, +lv: Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es)) ->
  N.Task.now.far(ix, O.T(g, q, s, c, e, wd), n, vs, St.Told(id, Bool.not(c), cl), w, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, r, fs}, es}):
  match cl wr rl lv:
    case S.Cells{+m, +shown, +ns, +ss} +wr +rl +lv:
      +k2 = {S.Puts.on(To.Puts(Gt.Rc(id, Bool.not(c))), m) : H.Mem()}
      Inr{Inr{Inr{Inr{Inl{Gl2.left(g, id, Bool.not(c), [17], m, shown, ns, ss, k2, 1n+k, u, w, N.Other(Me.Bit(c)), Me.Bit(c), e, vs, own, o, r, fs, es,
        Wk.setting(g, 1n+k, Gt.Rc(id, Bool.not(c)), [17], Nil{}, m, shown, ns, ss, k2, shown, ns, ss, u, w, On.step(g, k, id, Bool.not(c), t, S.Cells{m, shown, ns, ss}, u, bs, ds, w, wr), rl), no, wo, lv)}}}}}

# LEMMA. vs: the offers that somebody says, xs: the tasks
def mine(+ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +xs: Re.Tasks(), +vs: Re.Nats(), +cl: S.Cells, +t: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +own: Maybe<&2, S.Own>, +k: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +wr: On.Wrote(g, k, id, Bool.not(c), t, cl, u, bs, ds, w), +rl: N.Cells.real(N.Prog.layout(g), u, cl), +wo: Gl2.Words(id, N.Other(Me.Bit(c)), Me.Bit(c), u, w), +vw: S.View.of(u, 1n+k, N.Prog.two(g), v),
  +lv: Lv(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es), +ol: S.Yes(S.Nats.once(S.Tasks.lanes(xs))), +ow: S.Yes(S.Nats.once(S.Tasks.wants(xs))), +i: N.Task.in(xs, Gr2.Waits(own, 1n+k, id, o, r, fs, es))) -> On.Knows(ix, g, q, s, Me.Bit(c), e, wd, k, xs, vs, id, Bool.not(c), cl, v, w):
  +p = {S.Point.waits{id, o, r, fs} : S.Point}
  (T.only(xs, 1n+k, own, p, es, ol, i), (Ts.own.one(xs, ix, 1n+k, O.T(g, q, s, c, e, wd), 2n+k, vs, St.Told(id, Bool.not(c), cl), w, own, p, es, ol, i,
    left.at(cl, ix, g, q, s, c, e, wd, 2n+k, vs, t, u, bs, ds, w, own, k, id, o, r, fs, es, wr, rl, wo, Gl2.alone(xs, own, 1n+k, id, o, r, fs, es, ow, i), lv)), Inr{room(g, N.Other(Me.Bit(c)), e, vs, cl, u, own, k, id, o, r, fs, es, v, vw, lv)}))

# The lane has none
# -----------------

# LEMMA
def gone(+ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +xs: Re.Tasks(), +vs: Re.Nats(), +id: Nat, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers, +no: {T.Busy(xs, 1n+k) == False{} : Bool}) -> On.Knows(ix, g, q, s, r, e, wd, k, xs, vs, id, b, cl, v, w):
  +y = {(%Equal.sym(Bool, T.Busy(xs, 1n+k), False{}, no) : S.Yes(Bool.not(_)); {==}) : S.Yes(Bool.not(T.Busy(xs, 1n+k)))}
  (T.only.none(xs, 1n+k, y), (Ts.own.none(xs, ix, 1n+k, N.Turn{g, q, s, r, e, wd}, 2n+k, vs, St.Told(id, b, cl), w, y), Inl{no}))

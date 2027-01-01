# What one turn of the first lane does
# ====================================
#
# The road (./lanes_solo_road.bend) gives a turn with some variables, its status and its touches (Step.says of ./lanes_says.bend). LEMMA turned: with the variables that the dispatch has now, it is a turn as Turns and Alone of
# ./lanes_solo_call.bend say it. ok: the status is one of the four, when the way ends behind the turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/left.bend as Lf
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/status_turn.bend as Mst
import ../../Machine/proofs/status_frame.bend as Msf
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_behind.bend as Bd
import ./lanes_done_touches.bend as Dt
import ./lanes_inside_turned.bend as It
import ./lanes_rides.bend as Ri
import ./lanes_unasked.bend as Qu
import ./lane_group.bend as Lg
import ./lanes_solo_call.bend as Ca

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def T0(+vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)

def Runs(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, w}} : R.End()}

# A word that no turn touches
# ---------------------------

def not.write(b: Bool, +two: U32, +i: U32, +j: U32, e: {U32.is_eq(j, i) == b : Bool}, +o: Off(Fi.Writes(two, j)), h: Yes(Fi.Writes(two, i))) -> Yes(Bool.not(b)):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, Fi.Writes(two, i), False{}, Equal.sym(Bool, Fi.Writes(two, i), True{}, h), (%Q.eq.of(j, i, e) : Off(Fi.Writes(two, _)); o)))

def not.read(b: Bool, +two: U32, +i: U32, +j: U32, e: {U32.is_eq(j, i) == b : Bool}, +o: Off(Ls.Reads.in(two, j)), h: Yes(Ls.Reads.in(two, i))) -> Yes(Bool.not(b)):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, Ls.Reads.in(two, i), False{}, Equal.sym(Bool, Ls.Reads.in(two, i), True{}, h), (%Q.eq.of(j, i, e) : Off(Ls.Reads.in(two, _)); o)))

def apart.write(c: Bool, +two: U32, +b: U32, +i: U32, +j: U32, +e: {U32.is_eq(0, b) == c : Bool}, +o: Off(Fi.Writes(two, j)), h: Yes(Bool.not(U32.is_eq(b, 0)) || Fi.Writes(two, i))) -> Yes(Bool.or(Bool.not(c), Bool.not(U32.is_eq(j, i)))):
  match c:
    case False{}:
      {==}
    case True{}:
      not.write(U32.is_eq(j, i), two, i, j, {==}, o, (%Q.eq.sym(0, b, True{}, e) : Yes(Bool.not(_) || Fi.Writes(two, i)); h))

def apart.read(c: Bool, +two: U32, +b: U32, +i: U32, +j: U32, +e: {U32.is_eq(0, b) == c : Bool}, +o: Off(Ls.Reads.in(two, j)), h: Yes(Bool.not(U32.is_eq(b, 0)) || Ls.Reads.in(two, i))) -> Yes(Bool.or(Bool.not(c), Bool.not(U32.is_eq(j, i)))):
  match c:
    case False{}:
      {==}
    case True{}:
      not.read(U32.is_eq(j, i), two, i, j, {==}, o, (%Q.eq.sym(0, b, True{}, e) : Yes(Bool.not(_) || Ls.Reads.in(two, i)); h))

def miss(ts: T.Touches(), +two: U32, +j: U32, +o: Off(Fi.Writes(two, j)), +r: Off(Ls.Reads.in(two, j)), +h: Yes(Fi.Touches.may(two, ts))) -> Bl.Miss(ts, 0, j):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{False{}, +b, +i}, +rest}:
      (apart.read(U32.is_eq(0, b), two, b, i, j, {==}, r, K.and.l(Fi.Touch.may(two, T.Touch{False{}, b, i}), Fi.Touches.may(two, rest), h)), miss(rest, two, j, o, r, K.and.r(Fi.Touch.may(two, T.Touch{False{}, b, i}), Fi.Touches.may(two, rest), h)))
    case Con{T.Touch{True{}, +b, +i}, +rest}:
      (apart.write(U32.is_eq(0, b), two, b, i, j, {==}, o, K.and.l(Fi.Touch.may(two, T.Touch{True{}, b, i}), Fi.Touches.may(two, rest), h)), miss(rest, two, j, o, r, K.and.r(Fi.Touch.may(two, T.Touch{True{}, b, i}), Fi.Touches.may(two, rest), h)))

def touch.spares(t: T.Touch, +two: U32, +j: U32, +o: Off(Fi.Writes(two, j)), h: Yes(Fi.Touch.may(two, t))) -> Yes(Sp.Touch.spares(t, 0, j)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      apart.write(U32.is_eq(0, b), two, b, i, j, {==}, o, h0)

def spares(ts: T.Touches(), +two: U32, +j: U32, +o: Off(Fi.Writes(two, j)), +h: Yes(Fi.Touches.may(two, ts))) -> Yes(Sp.Spares(ts, 0, j)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, j), Sp.Spares(rest, 0, j), touch.spares(t, two, j, o, K.and.l(Fi.Touch.may(two, t), Fi.Touches.may(two, rest), h)), spares(rest, two, j, o, K.and.r(Fi.Touch.may(two, t), Fi.Touches.may(two, rest), h)))

# LEMMA
def blind(+two: U32, +vs: Vs(), +v: Mm.Buffers, +h: Yes(Fi.Touches.may(two, T0(vs, v)))) -> Ri.Blind(vs, v):
  ((miss(T0(vs, v), two, 2, {==}, {==}, h), (miss(T0(vs, v), two, 6, {==}, {==}, h), (miss(T0(vs, v), two, 7, {==}, {==}, h), (miss(T0(vs, v), two, 8, {==}, {==}, h), (miss(T0(vs, v), two, 9, {==}, {==}, h), (miss(T0(vs, v), two, 10, {==}, {==}, h), Unit{})))))),
    (miss(T0(vs, v), two, 1, {==}, {==}, h), (miss(T0(vs, v), two, 46, {==}, {==}, h), (miss(T0(vs, v), two, 47, {==}, {==}, h), (miss(T0(vs, v), two, 48, {==}, {==}, h), (miss(T0(vs, v), two, 49, {==}, {==}, h), Unit{}))))))

# LEMMA
def kept(+two: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +run: Runs(vs, v, ws, w), +h: Yes(Fi.Touches.may(two, T0(vs, v))), +j: U32, o: Off(Fi.Writes(two, j))) -> {Me.Read(w, 0, j) == Me.Read(v, 0, j) : Mu()}:
  K.p2.fst({Me.Read(w, 0, j) == Me.Read(v, 0, j) : Mu()}, {W.Size(w, 0) == W.Size(v, 0) : Mu()}, Sp.code(Ma.Turn(), 0, 0, 0, vs, v, Me.St{ws, w}, 0, j, run, spares(T0(vs, v), two, j, o, h)))

def and.off(a: Bool, b: Bool, h: Off(b)) -> Off(a && b):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def two.fits(+two: Nat, +f: Ac.Fits(two)) -> Fn.Fits(two):
  Nm.fits.le(Nu.n32(), two, Sl.Slice.size(two), K.le.trans(two, Nat.mul(32n, two), Sl.Slice.size(two), K.le.add(two, Nat.mul(31n, two)), (%K.add.comm(Nat.mul(32n, two), 256n) : Gc.Le(Nat.mul(32n, two), _); K.le.add(Nat.mul(32n, two), 256n))), Ac.size.fits(two, f))

# a word behind the machine of the lane
def past(+two: Nat, +f: Ac.Fits(two), +p: Nat, +l: {Nat.is_lt(p, 128n) == True{} : Bool}) -> Off(Fi.Writes(Gr.U(two), Gr.U(Nat.add(Sl.Slice.links(two), p)))):
  +i = {Nat.add(Sl.Slice.links(two), p) : Nat}
  and.off(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], Gr.U(i))), Ls.Under(Gr.U(two), Gr.U(i)), (%Nm.u32.from(two) : Lf.Past(_, Gr.U(i)); Bd.past(two, i, two.fits(two, f), Ac.link.fits(p, two, f, l), K.le.add(Sl.Slice.links(two), p))))

def words(n: Nat, +two: Nat, +f: Ac.Fits(two), +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +run: Runs(vs, v, ws, w), +h: Yes(Fi.Touches.may(Gr.U(two), T0(vs, v))), +l: Gc.Le(n, 128n)) -> S.Words.both(n, v, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +j = {Gr.U(Nat.add(Sl.Slice.links(two), p)) : U32}
      (Equal.sym(Mu(), Me.Read(w, 0, j), Me.Read(v, 0, j), kept(Gr.U(two), vs, v, ws, w, run, h, j, past(two, f, p, K.le.lt(p, 128n, l)))), words(p, two, f, vs, v, ws, w, run, h, K.le.trans(p, 1n+p, 128n, K.le.succ(p, p, K.le.refl(p)), l)))

# The variables that count the turns
# ----------------------------------

def Counts(+i: U32, +q: U32, +ws: Vs()) -> Data:
  Gc.Alt(Gc.And(S.Yes(U32.is_eq(q, 0) && U32.is_lt(0, i)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(i, 1)))), S.Vars.has(ws, Ma.Run(), 0))

def on.zero(+q: U32, +ws: Vs(), +r: S.Vars.has(ws, Ma.Run(), 1), h: Sa.Alt(Yes(Mst.Nope(Some{q})), Mst.Stopped(ws))) -> Yes(U32.is_eq(q, 0)):
  match h:
    case Inl{n}:
      n
    case Inr{s}:
      K.ff(Yes(U32.is_eq(q, 0)), Equal.cong(U32, Bool, x => U32.is_eq(x, 0), 1, 0, (%r : {Maybe.default(&2, U32, _, 0) == 0 : U32}; s)))

def counts.on(more: Bool, +i: U32, +q: U32, +ws: Vs(), +e: {U32.is_ne(i, 0) == more : Bool}, st: Sa.Alt(Yes(Mst.Nope(Some{q})), Mst.Stopped(ws)), h: Lg.Ends(more, i, 1, ws)) -> Counts(i, q, ws):
  match more h:
    case True{} Tuple{+r, l}:
      Inl{(K.and.i(U32.is_eq(q, 0), U32.is_lt(0, i), on.zero(q, ws, r, st), Equal.trans(Bool, U32.is_lt(0, i), U32.is_ne(i, 0), True{}, Lg.less(i), e)), (r, l))}
    case False{} r:
      Inr{r}

def counts.of(+i: U32, +q: U32, +ys: Vs(), +y: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +hl: S.Vars.has(ys, Ma.Left(), i), st: Sa.Alt(Yes(Mst.Nope(Some{q})), Mst.Stopped(ws)), f: It.Two(Ma.Run(), 1, ys), +h: {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, y) == Some{Me.St{ws, w}} : R.End()}) -> Counts(i, q, ws):
  match f:
    case Inl{r}:
      counts.on(U32.is_ne(i, 0), i, q, ws, {==}, st, Lg.ends(i, 1, ys, y, Me.St{ws, w}, hl, r, h))
    case Inr{r}:
      Inr{Lg.ends.run(U32.is_ne(i, 0), i, ws, Lg.ends(i, 0, ys, y, Me.St{ws, w}, hl, r, h))}

def counts(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +i: U32, +q: U32, +hr: S.Vars.has(vs, Ma.Run(), 1), +hl: S.Vars.has(vs, Ma.Left(), i), st: Sa.Alt(Yes(Mst.Nope(Some{q})), Mst.Stopped(ws)), +run: Runs(vs, v, ws, w), m: Sigma<&2, &2, Gt.Mid, m => Gt.Mid.is(vs, v, m)>) -> Counts(i, q, ws):
  match m:
    case Tuple{Gt.Mid{+k, +xs, +y, +ys, +z}, Tuple{+h, Tuple{+e, +c}}}:
      +hx = {Lg.left.one(vs, xs, Ma.Left(), i, To.kept(Ks.Turn.head(), 0, 0, 0, [Ma.Left()], vs, vs, v, Me.St{xs, y}, h, {==}, To.kept.all([Ma.Left()], vs)), hl) : S.Vars.has(xs, Ma.Left(), i)}
      counts.of(i, q, ys, z, ws, w, Lg.left.one(xs, ys, Ma.Left(), i, To.kept(Ma.Ops.cases(Ma.Ops.all()), 0, k, 0, [Ma.Left()], xs, xs, y, Me.St{ys, z}, c, {==}, To.kept.all([Ma.Left()], xs)), hx), st,
        It.falls(Ma.Ops.cases(Ma.Ops.all()), 0, k, 0, Ma.Run(), 1, xs, y, Me.St{ys, z}, c, {==}, It.falls(Ks.Turn.head(), 0, 0, 0, Ma.Run(), 1, vs, v, Me.St{xs, y}, h, {==}, Inl{hr})),
        Equal.trans(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z), Gt.turn.last(k, vs, v, xs, y, ys, z, h, e, c)), run))

# The status
# ----------

def Two(+q: U32) -> Data:
  Gc.Alt({q == 0 : U32}, {q == 4 : U32})

def only(q: U32, +asks: Bool, h: Yes(Sy.Status.of(Some{q}, True{}, asks))) -> Two(q):
  match q h:
    case U32{WCon{True{}, +w}} h0:
      K.ff(Two(U32{WCon{True{}, w}}), h0)
    case U32{WCon{False{}, WCon{True{}, +w}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{True{}, w}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      Inl{{==}}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, +w}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, w}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, +w}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, w}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h0:
      K.ff(Two(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), h0)
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      Inr{{==}}

def status.more(+q: U32, h: Gc.Alt({q == 0 : U32}, {q == 4 : U32})) -> Ca.Status(q):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{Inl{e}}

def status(more: Bool, +q: U32, +asks: Bool, h: Yes(Sy.Status.of(Some{q}, more, asks)), ok: Gc.Alt({more == True{} : Bool}, Ca.Status(q))) -> Ca.Status(q):
  match more ok:
    case True{} _:
      status.more(q, only(q, asks, h))
    case False{} Inl{e}:
      K.ff(Ca.Status(q), e)
    case False{} Inr{s}:
      s

def asks(+q: U32, more: Bool, +a: Bool, h: Yes(Sy.Status.of(Some{q}, more, a)), e: Gc.Alt({q == 0 : U32}, {q == 4 : U32})) -> Yes(a):
  match more e:
    case True{} Inl{e}:
      (%e : Yes(Sy.Status.of(Some{_}, True{}, a)); h)
    case False{} Inl{e}:
      (%e : Yes(Sy.Status.of(Some{_}, False{}, a)); h)
    case True{} Inr{e}:
      (%e : Yes(Sy.Status.of(Some{_}, True{}, a)); h)
    case False{} Inr{e}:
      (%e : Yes(Sy.Status.of(Some{_}, False{}, a)); h)

def ne.eq(b: Bool, +x: U32, +e: {U32.is_eq(x, 0) == b : Bool}, h: Yes(U32.is_ne(x, 0))) -> Off(b):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft(Off(True{}), Equal.sym(Bool, False{}, True{}, (%Q.eq.of(x, 0, e) : Yes(U32.is_ne(_, 0)); h)))

def or.two(+x: U32, c: Bool, d: Bool, e: {U32.is_eq(x, 1) == c : Bool}, g: {U32.is_eq(x, 2) == d : Bool}, h: Yes(Bool.or(c, d))) -> Gc.Alt({x == 1 : U32}, {x == 2 : U32}):
  match c d:
    case True{} _:
      Inl{Q.eq.of(x, 1, e)}
    case False{} True{}:
      Inr{Q.eq.of(x, 2, g)}
    case False{} False{}:
      K.ff(Gc.Alt({x == 1 : U32}, {x == 2 : U32}), h)

def pages.of(a: Mu(), b: Mu(), +w: Mm.Buffers, ea: {Me.Read(w, 0, 3) == a : Mu()}, eb: {Me.Read(w, 0, 5) == b : Mu()}, h: Yes(Ru.Asks.pages(a, b))) -> Gc.And(S.Control.is(w, 5, 0), Hp.Ex(U32, x => Gc.And(S.Control.is(w, 3, x), Gc.Alt({x == 1 : U32}, {x == 2 : U32})))):
  match a b:
    case Some{+x} Some{+y}:
      +h0 : Yes(Bool.and(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)), U32.is_eq(y, 0))) = h
      ((%Q.eq.of(y, 0, K.and.r(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)), U32.is_eq(y, 0), h0)) : S.Control.is(w, 5, _); eb), (x, (ea, or.two(x, U32.is_eq(x, 1), U32.is_eq(x, 2), {==}, {==}, K.and.l(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)), U32.is_eq(y, 0), h0)))))
    case None{} _:
      K.ff(Gc.And(S.Control.is(w, 5, 0), Hp.Ex(U32, x => Gc.And(S.Control.is(w, 3, x), Gc.Alt({x == 1 : U32}, {x == 2 : U32})))), h)
    case Some{+x} None{}:
      K.ff(Gc.And(S.Control.is(w, 5, 0), Hp.Ex(U32, x => Gc.And(S.Control.is(w, 3, x), Gc.Alt({x == 1 : U32}, {x == 2 : U32})))), h)

def grows(b: Bool, +q: U32, +more: Bool, +fp: U32, +w: Mm.Buffers, +e: {U32.is_eq(q, 4) == b : Bool}, h: Yes(Sy.Status.of(Some{q}, more, Ru.Asks.of(Some{q}, Some{fp}, Me.Read(w, 0, 3), Me.Read(w, 0, 5))))) -> Gc.Alt(Off(b), Gc.And(S.Control.is(w, 5, 0), Hp.Ex(U32, b => Gc.And(S.Control.is(w, 3, b), Gc.Alt({b == 1 : U32}, {b == 2 : U32}))))):
  match b:
    case False{}:
      Inl{{==}}
    case True{}:
      +eq : {q == 4 : U32} = Q.eq.of(q, 4, e)
      Inr{pages.of(Me.Read(w, 0, 3), Me.Read(w, 0, 5), w, {==}, {==}, K.and.r(Ru.Asks.frame(Some{fp}), Ru.Asks.pages(Me.Read(w, 0, 3), Me.Read(w, 0, 5)),
        (%eq : Yes(Ru.Asks.of(Some{_}, Some{fp}, Me.Read(w, 0, 3), Me.Read(w, 0, 5))); asks(q, more, Ru.Asks.of(Some{q}, Some{fp}, Me.Read(w, 0, 3), Me.Read(w, 0, 5)), h, Inr{eq}))))}

# the frame of the machine is not 0
def placed(y: S.Cpu, z: S.Cpu, +q: U32, +more: Bool, +vs: Vs(), +ws: Vs(), +a: Mu(), +b: Mu(), cz: S.Vars.cpu(vs, z), cy: S.Vars.cpu(ws, y), pl: S.Placed(z), h: Yes(Sy.Status.of(Some{q}, more, Ru.Asks.of(Some{q}, Some{Sy.Cpu.fp(y)}, a, b))), f: Sa.Alt(Yes(Mst.Nope(Some{q})), {Mst.At(ws, Ma.Fp()) == Mst.At(vs, Ma.Fp()) : Mu()})) -> S.Placed(y):
  match y z cz cy f:
    case S.Cpu{_, +fp, _, _, _} S.Cpu{_, +fz, _, _, _} _ _ Inl{n}:
      +eq : {q == 0 : U32} = Q.eq.of(q, 0, n)
      ne.eq(U32.is_eq(fp, 0), fp, {==}, (%eq : Yes(Ru.Asks.of(Some{_}, Some{fp}, a, b)); asks(q, more, Ru.Asks.of(Some{q}, Some{fp}, a, b), h, Inl{eq})))
    case S.Cpu{_, +fp, _, _, _} S.Cpu{_, +fz, _, _, _} Tuple{_, Tuple{hz, _}} Tuple{_, Tuple{hy, _}} Inr{s}:
      (%K.some.inj(U32, fz, fp, K.trans3(Mu(), Some{fz}, Mst.At(vs, Ma.Fp()), Mst.At(ws, Ma.Fp()), Some{fp}, Equal.sym(Mu(), Mst.At(vs, Ma.Fp()), Some{fz}, hz), Equal.sym(Mu(), Mst.At(ws, Ma.Fp()), Mst.At(vs, Ma.Fp()), s), hy)) : Off(U32.is_eq(_, 0)); pl)

# LEMMA
# -----

# ws: the variables behind the turn. q: its status
def Turned(+two: Nat, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(U32, q => Gc.And(Gc.And(Ca.Turns(two, i, vs, v, ws, y, w, q), Ca.Alone(two, z, vs, v)), Mo.Yes(Mo.Touches.may(r, T0(vs, v))))))

# the status when the way ends behind the turn
def Ends(+more: Bool, +w: Mm.Buffers) -> Data:
  Gc.Alt({more == True{} : Bool}, Hp.Ex(U32, q => Gc.And(S.Control.is(w, 0, q), Ca.Status(q))))

def ends.at(+more: Bool, +w: Mm.Buffers, +q: U32, +s: S.Control.is(w, 0, q), h: Ends(more, w)) -> Gc.Alt({more == True{} : Bool}, Ca.Status(q)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+p, Tuple{sp, k}}}:
      Inr{(%K.some.inj(U32, p, q, Equal.trans(Mu(), Some{p}, Me.Read(w, 0, 0), Some{q}, Equal.sym(Mu(), Me.Read(w, 0, 0), Some{p}, sp), s)) : Ca.Status(_); k)}

def turned.q(+q: U32, +two: Nat, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +ws: Vs(), +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, +more: Bool, +f: Ac.Fits(two), +rn: B.Runs(vs, two, z, i), +run: Runs(vs, v, ws, w), +cy: S.Vars.cpu(ws, y), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, two),
  +may: Yes(Fi.Touches.may(Gr.U(two), T0(vs, v))), mo: Mo.Yes(Mo.Touches.may(r, T0(vs, v))), +s: S.Control.is(w, 0, q), +h: Yes(Sy.Status.of(Some{q}, more, Ru.Asks.of(Some{q}, Some{Sy.Cpu.fp(y)}, Me.Read(w, 0, 3), Me.Read(w, 0, 5)))), ok: Ends(more, w)) -> Turned(two, i, vs, z, v, y, w, r):
  (+fu, (+cz, (+t, (+hr, +hl)))) = rn
  (ws, (q, (((run, ((Lg.full.back(ws, Gt.turn.full(vs, v, ws, w, Lg.full.to(vs, fu), run)), (cy, (Wm.two.turn(vs, v, ws, w, Gr.U(two), t, run), counts(vs, v, ws, w, i, q, hr, hl, (%s : Sa.Alt(Yes(Mst.Nope(_)), Mst.Stopped(ws)); Mst.stops(Gr.U(two), vs, v, ws, w, z0, may, run)), run, Gt.mid(vs, v, Me.St{ws, w}, run))))),
      (s, (words(128n, two, f, vs, v, ws, w, run, may, {==}), (placed(y, z, q, more, vs, ws, Me.Read(w, 0, 3), Me.Read(w, 0, 5), cz, cy, pl, h, (%s : Sa.Alt(Yes(Mst.Nope(_)), {Mst.At(ws, Ma.Fp()) == Mst.At(vs, Ma.Fp()) : Mu()}); Msf.stays(Gr.U(two), vs, v, ws, w, z0, may, run))),
        ((status(more, q, Ru.Asks.of(Some{q}, Some{Sy.Cpu.fp(y)}, Me.Read(w, 0, 3), Me.Read(w, 0, 5)), h, ends.at(more, w, q, s, ok)), grows(U32.is_eq(q, 4), q, more, Sy.Cpu.fp(y), w, {==}, h)), (kept(Gr.U(two), vs, v, ws, w, run, may, 52, {==}), kept(Gr.U(two), vs, v, ws, w, run, may, 5, {==})))))))),
    (blind(Gr.U(two), vs, v, may), Inr{sc})), mo)))

def turned.at(a: Mu(), +two: Nat, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +ws: Vs(), +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, +more: Bool, +f: Ac.Fits(two), +rn: B.Runs(vs, two, z, i), +run: Runs(vs, v, ws, w), +cy: S.Vars.cpu(ws, y), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, two),
  +may: Yes(Fi.Touches.may(Gr.U(two), T0(vs, v))), mo: Mo.Yes(Mo.Touches.may(r, T0(vs, v))), +s: {Me.Read(w, 0, 0) == a : Mu()}, h: Yes(Sy.Status.of(a, more, Ru.Asks.of(a, Some{Sy.Cpu.fp(y)}, Me.Read(w, 0, 3), Me.Read(w, 0, 5)))), ok: Ends(more, w)) -> Turned(two, i, vs, z, v, y, w, r):
  match a:
    case None{}:
      K.ff(Turned(two, i, vs, z, v, y, w, r), h)
    case Some{+q}:
      turned.q(q, two, i, vs, z, v, ws, y, w, r, more, f, rn, run, cy, pl, z0, sc, may, mo, s, h, ok)

def turned.of(+two: Nat, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, +more: Bool, +last: Bool, +f: Ac.Fits(two), +rn: B.Runs(vs, two, z, i), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, two), m: Lg.Makes(vs, v, y, w),
  says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, z, v, y, w), ok: Ends(more, w)) -> Turned(two, i, vs, z, v, y, w, r):
  (fu, (cz, (t, _))) = rn
  (+ws, (+run, +cy)) = m
  (h, (+us, ((+fv, (cu, tu)), (+mu, (mo, _))))) = says
  +e = {Equal.sym(T.Touches(), T0(vs, v), T0(us, v), Dt.turn(vs, us, v, Me.St{ws, w}, Wm.agree(vs, us, z, Gr.U(two), Lg.full.to(vs, fu), fv, cz, cu, t, tu), Lg.full.to(vs, fu), fv, run)) : {T0(us, v) == T0(vs, v) : T.Touches()}}
  turned.at(Me.Read(w, 0, 0), two, i, vs, z, v, ws, y, w, r, more, f, rn, run, cy, pl, z0, sc, (%e : Yes(Fi.Touches.may(Gr.U(two), _)); Sy.may.first(Gr.U(two), z, T0(us, v), mu)), (%e : Mo.Yes(Mo.Touches.may(r, _)); mo), {==}, h, ok)

# LEMMA
def turned(+two: Nat, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +r: Ck.Rule, +more: Bool, +last: Bool, +f: Ac.Fits(two), +rn: B.Runs(vs, two, z, i), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, two), st: Tr.Step(Tr.Act.turn{}, two, z, v, y, w, gs),
  says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, z, v, y, w), ok: Ends(more, w)) -> Turned(two, i, vs, z, v, y, w, r):
  turned.of(two, i, vs, z, v, y, w, r, more, last, f, rn, pl, z0, sc, Lg.step(two, i, vs, z, v, y, w, gs, rn, st), says, ok)

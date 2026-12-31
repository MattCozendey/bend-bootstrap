# A value for the frame that waits for a call beside too
# =====================================================
#
# The turn of the kind joins, from its operation on: Jumps of ../../Machine/group.bend, when a return goes to the frame of the last entry, an offer that another lane has (phase 1). LEMMA joins: Before finds that the value
# goes back to the frame, Back sets Join, and then comes the operation as in the plain machine. No word of a buffer is written but by the operation, and the lane tracks its task with the same entries; now it is
# in the frame of the last one, on the way to the call beside.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_before.bend as Bf
import ./lanes_back.bend as Ba
import ./lanes_last_jump.bend as Lj
import ../../../../Shared/proofs/numop.bend as Q

# The lane tracks its task, whatever other variables are set
# ----------------------------------------------------------

def No(+js: List<&2, U32>, +i: U32) -> Data:
  {Bt.Numbers.has(js, i) == False{} : Bool}

# js has none of the variables of Tracks
def Free(+js: List<&2, U32>) -> Data:
  Gc.And(No(js, G.Rel()), Gc.And(No(js, G.On()), Gc.And(No(js, G.Ent()), Gc.And(No(js, G.Fc()), Gc.And(No(js, G.Ripe()), Gc.And(No(js, G.Join()), Gc.And(No(js, G.Watch()), No(js, G.Phase()))))))))

def last(c: Nat, +k: Nat, +vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +r: Le.Room(vs), +a: No(js, G.Watch()), +b: No(js, G.Phase()), +j: J.Sets(vs, ws, js), h: J.Last(c, k, vs, v, two, s)) -> J.Last(c, k, ws, v, two, s):
  match c h:
    case 0n Tuple{x, y}:
      (T.sets.stay(vs, ws, js, G.Watch(), 4294967295, r, a, j, x), T.sets.stay(vs, ws, js, G.Phase(), 0, r, b, j, y))
    case 1n+(+p) Tuple{+w, Tuple{q, Tuple{x, Inl{Tuple{e, Tuple{+f, Tuple{g, y}}}}}}}:
      (w, (q, (T.sets.stay(vs, ws, js, G.Watch(), w, r, a, j, x), Inl{(e, (f, (g, T.sets.stay(vs, ws, js, G.Phase(), f, r, b, j, y))))})))
    case 1n+(+p) Tuple{+w, Tuple{q, Tuple{x, Inr{Tuple{e, y}}}}}:
      (w, (q, (T.sets.stay(vs, ws, js, G.Watch(), w, r, a, j, x), Inr{(e, T.sets.stay(vs, ws, js, G.Phase(), 0, r, b, j, y))})))

# LEMMA
def tracks(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +hole: Bool, +enters: Bool, +vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +r: Le.Room(vs), f: Free(js), +j: J.Sets(vs, ws, js),
  t: J.Tracks(own, es, xs, hole, enters, vs, v, n, ms, two, cs, s)) -> J.Tracks(own, es, xs, hole, enters, ws, v, n, ms, two, cs, s):
  match cs f t:
    case S.Cells{_, _, _, _} Tuple{f1, Tuple{f2, Tuple{f3, Tuple{f4, Tuple{f5, Tuple{f6, Tuple{f7, f8}}}}}}} Tuple{+k, Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{sp, Tuple{d, Tuple{+x, Tuple{e, ri}}}}, i}}}}, Tuple{l, rest}}}:
      +co = {J.Count(own, es, xs) : Nat}
      (k, ((T.sets.stay(vs, ws, js, G.Rel(), Gr.U(Sl.Slice.links(two)), r, f1, j, a), (T.sets.stay(vs, ws, js, G.On(), 1, r, f2, j, b), (T.sets.stay(vs, ws, js, G.Ent(), Gr.U(co), r, f3, j, c),
        ((sp, (T.sets.stay(vs, ws, js, G.Fc(), Gr.U(k), r, f4, j, d), (x, (T.sets.stay(vs, ws, js, G.Ripe(), Gr.U(x), r, f5, j, e), ri)))), T.sets.stay(vs, ws, js, G.Join(), J.Bit(enters), r, f6, j, i))))),
        (last(co, k, vs, ws, js, v, two, s, r, f7, f8, j, l), rest)))

# The way back to a frame
# -----------------------

def Begun() -> List<&2, U32>:
  [G.Taken(), G.Goes()]

def Found() -> List<&2, U32>:
  [G.KL(), G.KH(), G.KF(), G.Goes()]

def start(+vs: List<&2, U32>) -> J.Sets(vs, Lj.Start(vs), Begun()):
  ([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], ({==}, ({==}, {==})))

# What the lane has when the operation of its turn was marked: it is a return (goto) with the value x to the frame y, whose first word is the function to which the return goes. The lane has no call of the machine open, its work
# did not fail, no late value is there, and it does not look now which forks are there
def Returns(+vs: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32) -> Data:
  Gc.And(Gc.And(S.Vars.has(vs, Ma.Code(), J.Goto()), Gc.And(S.Vars.has(vs, Ma.XL(), xl), Gc.And(S.Vars.has(vs, Ma.XHi(), xh), Gc.And(S.Vars.has(vs, Ma.YL(), yl), S.Vars.has(vs, Ma.YHi(), yh))))),
    Gc.And(Gc.And(S.Vars.has(vs, G.Late.var(), q), Gc.And(S.Vars.has(vs, Ma.Left(), k), Gc.And(S.Vars.has(vs, Ma.Sp(), 1), S.Vars.has(vs, G.Fail(), 0)))),
      Gc.And(Gc.And({U32.is_eq(xh, 1920) == False{} : Bool}, Gc.And({U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, {J.Jump.is_frame(yh) == True{} : Bool})),
        Gc.And({Me.Read(v, 1, U32.shrn(yl, 2n)) == Some{xl} : Maybe<&2, U32>}, Gc.And({J.Jump.learns(q, k) == False{} : Bool}, {U32.and(q, 1) == 0 : U32})))))

# the operation goes on from ds as the plain machine does, and no lane is to stop or to show its calls after it
def Moves(+ds: List<&2, U32>, +u: Mm.Buffers, +ws: List<&2, U32>, +w: Mm.Buffers) -> Data:
  Gc.And(J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ds, u, ws, w), Gc.And(S.Vars.has(ws, G.Goes(), 1), Gc.And(R.Is(G.Due(), ws, w, 0), R.Is(G.Soon(), ws, w, 0))))

# js, but for Goes: what Before and Back may set
def Known() -> List<&2, U32>:
  List.append(&2, U32, Begun(), Found())

# what Before says of the variables, for a return
def Before.end(+vs: List<&2, U32>, +v: Mm.Buffers, +yl: U32, +yh: U32) -> Type:
  Sigma<List<&2, U32>, ws => J.Sets(vs, ws, Known()) & S.Vars.has(ws, G.Taken(), 0) & S.Vars.has(ws, G.Goes(), 1) & S.Vars.has(ws, G.KL(), yl) & S.Vars.has(ws, G.KH(), yh) &
    @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(G.Back(), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u)>

def frame.way(b: Bool, +g: U32, +c: Bool, +e: {b == True{} : Bool}, +f: {c == True{} : Bool}) -> {Bool.pick(J.Way, b, Bool.pick(J.Way, Bool.and(True{}, c), J.Way.back{}, J.Way.under{}), J.Way.none{}) == J.Way.back{} : J.Way}:
  %Equal.sym(Bool, b, True{}, e) : {Bool.pick(J.Way, _, Bool.pick(J.Way, Bool.and(True{}, c), J.Way.back{}, J.Way.under{}), J.Way.none{}) == J.Way.back{} : J.Way}
  %Equal.sym(Bool, c, True{}, f) : {Bool.pick(J.Way, Bool.and(True{}, _), J.Way.back{}, J.Way.under{}) == J.Way.back{} : J.Way}
  {==}

def long.sets(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, j: J.Sets(vs, ws, js)) -> {List.length(&2, U32, ws) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  (+us, h) = j
  (e, _) = h
  %Equal.sym(List<&2, U32>, ws, Le.Puts(us, vs), e) : {List.length(&2, U32, _) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}
  Equal.trans(Nat, List.length(&2, U32, Le.Puts(us, vs)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len(us, vs), l)

def taken(+vs: List<&2, U32>, +r: Le.Room(vs)) -> S.Vars.has(Lj.Start(vs), G.Taken(), 0):
  Le.knows([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], vs, G.Taken(), 0, r, {==}, {==})

def before.from(+vs: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +f: {J.Jump.is_frame(yh) == True{} : Bool},
  h: Sigma<List<&2, U32>, ws => J.Sets(Lj.Start(vs), ws, Found()) & S.Vars.has(ws, G.KL(), yl) & S.Vars.has(ws, G.KH(), yh) & S.Vars.has(ws, G.KF(), xl) & S.Vars.has(ws, G.Goes(), 1) &
    @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(J.Way.code(J.Jump.way(J.Goto(), xl, yh, xl)), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u)>) -> Before.end(vs, v, yl, yh):
  (+ws, h1) = h
  (+j, h2) = h1
  (a, h3) = h2
  (b, h4) = h3
  (_, h5) = h4
  (go, run) = h5
  (ws, (T.sets.then(vs, Lj.Start(vs), ws, Begun(), Found(), start(vs), j), (T.sets.stay(Lj.Start(vs), ws, Found(), G.Taken(), 0, T.room(Lj.Start(vs), long.sets(vs, Lj.Start(vs), Begun(), l, start(vs))), {==}, j, taken(vs, T.room(vs, l))), (go, (a, (b,
    +ds => +u => r => run(ds)(u)((%Equal.sym(J.Way, J.Jump.way(J.Goto(), xl, yh, xl), J.Way.back{}, frame.way(J.Jump.is_frame(yh), xl, U32.is_eq(xl, xl), f, Q.eq.same(xl))) : J.Runs(J.Way.code(_), ws, v, ds, u); r))))))))

# LEMMA: Before is Back
def before(+vs: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, h: Returns(vs, v, xl, xh, yl, yh, q, k)) -> Before.end(vs, v, yl, yh):
  match h:
    case Tuple{Tuple{c, Tuple{x, Tuple{x2, Tuple{y, y2}}}}, Tuple{Tuple{lq, Tuple{lk, _}}, Tuple{Tuple{e1, Tuple{e2, +f}}, Tuple{rd, Tuple{nl, _}}}}}:
      +r = T.room(vs, l)
      +j = {start(vs) : J.Sets(vs, Lj.Start(vs), Begun())}
      +d = T.D(Lj.Start(vs), Ma.PD())
      +l2 = {long.sets(vs, Lj.Start(vs), Begun(), l, j) : {List.length(&2, U32, Lj.Start(vs)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
      before.from(vs, v, xl, yl, yh, l, f, Bf.before.law()(Lj.Start(vs))(v)(J.Goto())(xl)(xh)(yl)(yh)(d)(xl)(q)(k)(l2)(T.sets.stay(vs, Lj.Start(vs), Begun(), Ma.Code(), J.Goto(), r, {==}, j, c))(T.sets.stay(vs, Lj.Start(vs), Begun(), Ma.XL(), xl, r, {==}, j, x))(T.sets.stay(vs, Lj.Start(vs), Begun(), Ma.XHi(), xh, r, {==}, j, x2))(T.sets.stay(vs, Lj.Start(vs), Begun(), Ma.YL(), yl, r, {==}, j, y))(T.sets.stay(vs, Lj.Start(vs), Begun(), Ma.YHi(), yh, r, {==}, j, y2))(T.held(Lj.Start(vs), Ma.PD(), T.room(Lj.Start(vs), l2), {==}))(T.sets.stay(vs, Lj.Start(vs), Begun(), G.Late.var(), q, r, {==}, j, lq))(T.sets.stay(vs, Lj.Start(vs), Begun(), Ma.Left(), k, r, {==}, j, lk))(e1)(e2)(Inr{(rd, nl)}))

# The value comes to the frame of an offer
# ----------------------------------------

def Joined.vars() -> List<&2, U32>:
  List.append(&2, U32, Known(), [G.Join()])

# ds: after Before. The lane tracks the same task, and is in the frame of its last entry; and whatever the operation does from ds on, that is what Jumps does
def Joined(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ds => J.Sets(vs, ds, Joined.vars()) & S.Vars.has(ds, G.Goes(), 1) & S.Vars.has(ds, G.Taken(), 0) & J.Runs(G.Before(), Lj.Start(vs), v, ds, v) & J.Tracks(own, es, xs, False{}, True{}, ds, v, n, ms, two, cs, s) &
    @+ws: List<&2, U32> -> @+w: Mm.Buffers -> Moves(ds, v, ws, w) -> J.Runs(G.Jumps(), vs, v, Me.With(U32, ws, G.Goes(), 0, 0), w)>

def whole(+vs: List<&2, U32>, +v: Mm.Buffers, +ds: List<&2, U32>, +ws: List<&2, U32>, +w: Mm.Buffers, +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +j: J.Sets(vs, ds, Joined.vars()), hc: S.Vars.has(vs, Ma.Code(), J.Goto()), hs: S.Vars.has(vs, Ma.Sp(), 1), hf: S.Vars.has(vs, G.Fail(), 0),
  ht: S.Vars.has(ds, G.Taken(), 0), bef: J.Runs(G.Before(), Lj.Start(vs), v, ds, v), m: Moves(ds, v, ws, w)) -> J.Runs(G.Jumps(), vs, v, Me.With(U32, ws, G.Goes(), 0, 0), w):
  (op, m1) = m
  (go, m2) = m1
  (+due, +soon) = m2
  +r = T.room(vs, l)
  Lj.jumps(vs, v, ds, v, ws, w, T.sets.stay(vs, Lj.Start(vs), Begun(), Ma.Sp(), 1, r, {==}, start(vs), hs), bef, ht, T.sets.stay(vs, ds, Joined.vars(), G.Fail(), 0, r, {==}, j, hf), T.sets.stay(vs, ds, Joined.vars(), Ma.Code(), J.Goto(), r, {==}, j, hc), op, go, due, soon)

def join.at(+vs: List<&2, U32>, +ds: List<&2, U32>, +ws: List<&2, U32>, +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +j: J.Sets(vs, ws, Known()), +g: J.Sets(ws, ds, [G.Join()])) -> J.Sets(vs, ds, Joined.vars()):
  T.sets.then(vs, ws, ds, Known(), [G.Join()], j, g)

def joined(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +yl: U32, +yh: U32, +q: U32, +ws: List<&2, U32>, +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +j: J.Sets(vs, ws, Known()), +tk: S.Vars.has(ws, G.Taken(), 0), +go: S.Vars.has(ws, G.Goes(), 1), run: @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(G.Back(), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u),
  +hc: S.Vars.has(vs, Ma.Code(), J.Goto()), +hs: S.Vars.has(vs, Ma.Sp(), 1), +hf: S.Vars.has(vs, G.Fail(), 0), +hq: S.Vars.has(vs, G.Late.var(), q), +ev: {U32.and(q, 1) == 0 : U32},
  b: Sigma<List<&2, U32>, ds => J.Runs(G.Back(), ws, v, ds, v) & J.Tracks(own, es, xs, False{}, True{}, ds, v, n, ms, two, cs, s) & J.Sets(ws, ds, [G.Join()])>) -> Joined(own, es, xs, vs, v, n, ms, two, cs, s):
  (+ds, b1) = b
  (back, b2) = b1
  (t, +g) = b2
  +jj = {join.at(vs, ds, ws, l, j, g) : J.Sets(vs, ds, Joined.vars())}
  +rw = {T.room(ws, long.sets(vs, ws, Known(), l, j)) : Le.Room(ws)}
  +bef = {run(ds)(v)(back)(q)(T.sets.stay(vs, ds, Joined.vars(), G.Late.var(), q, T.room(vs, l), {==}, jj, hq))(ev) : J.Runs(G.Before(), Lj.Start(vs), v, ds, v)}
  +ht = {T.sets.stay(ws, ds, [G.Join()], G.Taken(), 0, rw, {==}, g, tk) : S.Vars.has(ds, G.Taken(), 0)}
  (ds, (jj, (T.sets.stay(ws, ds, [G.Join()], G.Goes(), 1, rw, {==}, g, go), (ht, (bef, (t, +zs => +w => m => whole(vs, v, ds, zs, w, l, jj, hc, hs, hf, ht, bef, m)))))))

def joins.from(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +yl: U32, +yh: U32, +q: U32, +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +la: J.Last.is(vs, 1, yl), +hc: S.Vars.has(vs, Ma.Code(), J.Goto()), +hs: S.Vars.has(vs, Ma.Sp(), 1), +hf: S.Vars.has(vs, G.Fail(), 0), +hq: S.Vars.has(vs, G.Late.var(), q), +ev: {U32.and(q, 1) == 0 : U32}, b: Before.end(vs, v, yl, yh)) -> Joined(own, es, xs, vs, v, n, ms, two, cs, s):
  (+ws, b1) = b
  (+j, b2) = b1
  (+tk, b2a) = b2
  (+go, b3) = b2a
  (kl, b4) = b3
  (kh, run) = b4
  +r = {T.room(vs, l) : Le.Room(vs)}
  joined(own, es, xs, vs, v, n, ms, two, cs, s, yl, yh, q, ws, l, j, tk, go, run, hc, hs, hf, hq, ev, Ba.back.enters.law()(own)(es)(xs)(ws)(v)(n)(ms)(two)(cs)(s)(Fl.Frame{Nt.Fn.rt{0n}, Fl.Val.nil{}})(Nil{})(yl)(yh)(long.sets(vs, ws, Known(), l, j))(tracks(own, es, xs, False{}, False{}, vs, ws, Known(), v, n, ms, two, cs, s, r, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), j, t))(kl)(kh)((T.sets.stay(vs, ws, Known(), G.Phase(), 1, r, {==}, j, K.p2.fst(S.Vars.has(vs, G.Phase(), 1), S.Vars.has(vs, G.Watch(), yl), la)), T.sets.stay(vs, ws, Known(), G.Watch(), yl, r, {==}, j, K.p2.snd(S.Vars.has(vs, G.Phase(), 1), S.Vars.has(vs, G.Watch(), yl), la)))))

# LEMMA
def joins(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32,
  +l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +la: J.Last.is(vs, 1, yl), +h: Returns(vs, v, xl, xh, yl, yh, q, k)) -> Joined(own, es, xs, vs, v, n, ms, two, cs, s):
  match h:
    case Tuple{Tuple{hc, _}, Tuple{Tuple{hq, Tuple{_, Tuple{hs, hf}}}, Tuple{_, Tuple{_, Tuple{_, ev}}}}}:
      joins.from(own, es, xs, vs, v, n, ms, two, cs, s, yl, yh, q, l, t, la, hc, hs, hf, hq, ev, before(vs, v, xl, xh, yl, yh, q, k, l, h))

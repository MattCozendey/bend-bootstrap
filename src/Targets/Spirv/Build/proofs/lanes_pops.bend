# A value for the last watched frame, which nobody else has
# =========================================================
#
# The turn of the kind pops, from its operation on: Jumps of ../../Machine/group.bend and then Top.late, when a return goes to the frame of the last entry, and this one is a fork that was only noted, an offer that nobody took, or
# a call that the lane ran itself. LEMMA pops: Before finds that the value goes back to the frame, Back forgets the entry, then comes the operation as in the plain machine, and Top looks at the entries again. The
# operation sets only variables that Top does not read (Goto.vars), so it may stand between the two: Held of ./lanes_popped.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_last_jump.bend as Lj
import ./lanes_joins.bend as Jo
import ./lanes_popped.bend as P

def Long(+vs: List<&2, U32>) -> Data:
  {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}

# what the return sets, when the function that it goes to takes one value
def Goto.vars() -> List<&2, U32>:
  [Ma.RL(), Ma.RH(), Ma.Next(), Ma.To(), Ma.Alt(), Ma.Fp(), Ma.PD(), Ma.Many.var()]

# the operation goes on from ds. It writes no word of a buffer
def Goes(+ds: List<&2, U32>, +u: Mm.Buffers, +xs: List<&2, U32>) -> Data:
  Gc.And(J.Sets(ds, xs, Goto.vars()), Jo.Moves(ds, u, xs, u))

def Tops.vars() -> List<&2, U32>:
  List.append(&2, U32, [G.Again()], List.append(&2, U32, Goto.vars(), [G.Goes(), G.Again()]))

def Pops.vars() -> List<&2, U32>:
  List.append(&2, U32, List.append(&2, U32, Jo.Known(), [G.Ent()]), List.append(&2, U32, Tops.vars(), J.Top.vars()))

# what is set behind the operation
def Behind.vars() -> List<&2, U32>:
  List.append(&2, U32, [G.Goes(), G.Again()], J.Top.vars())

# no mark is left, and Top does not run once more
def Zeroed(+ws: List<&2, U32>) -> Data:
  Gc.And(S.Vars.has(ws, G.Goes(), 0), S.Vars.has(ws, G.Again(), 0))

# what the lane has after Jumps and Top.late: as J.Pops. ps: after the operation
def Forgot(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +ps: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Seq(G.Jumps(), G.Top.late()), vs, v, ws, w) & J.Popped(es, xs, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, w, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, J.Count(own, as, ys)) &
      S.Wrote(S.Cells.mem(cs), m, Con{J.Watch.spot(s), J.Told.spots(es)}) & J.Sets(vs, ws, Pops.vars()) & J.Sets(ps, ws, Behind.vars()) & Zeroed(ws) & J.Writes(v, w, Nil{}, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s)))>>>>>

# ds, u: after Before
def Pops(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ds => Sigma<Mm.Buffers, u => J.Sets(vs, ds, List.append(&2, U32, Jo.Known(), [G.Ent(), G.Again()])) & S.Vars.has(ds, G.Goes(), 1) & S.Vars.has(ds, G.Taken(), 0) & J.Runs(G.Before(), Lj.Start(vs), v, ds, u) & J.Writes(v, u, Nil{}, J.Dropped(es, b)) & @+zs: List<&2, U32> -> Goes(ds, u, zs) -> Forgot(own, es, xs, vs, v, zs, n, ms, two, cs, s, b)>>

# Again
# -----

def again(+zs: List<&2, U32>) -> J.Sets(zs, Me.With(U32, zs, G.Again(), 0, 1), [G.Again()]):
  ([Le.Known{G.Again(), 1}], ({==}, ({==}, {==})))

# the variables from which Top runs: after the operation and the end of Jumps, with Again 0
def Late(+zs: List<&2, U32>) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, zs, G.Goes(), 0, 0), G.Again(), 0, 0)

def late(+zs: List<&2, U32>) -> J.Sets(zs, Late(zs), [G.Goes(), G.Again()]):
  ([Le.Known{G.Again(), 0}, Le.Known{G.Goes(), 0}], ({==}, ({==}, {==})))

def goes(+zs: List<&2, U32>) -> J.Sets(zs, Me.With(U32, zs, G.Goes(), 0, 0), [G.Goes()]):
  ([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==})))

# all that is set from Back to Top
def between(+zs: List<&2, U32>, +xs: List<&2, U32>, +j: J.Sets(Me.With(U32, zs, G.Again(), 0, 1), xs, Goto.vars())) -> J.Sets(zs, Late(xs), Tops.vars()):
  T.sets.then(zs, Me.With(U32, zs, G.Again(), 0, 1), Late(xs), [G.Again()], List.append(&2, U32, Goto.vars(), [G.Goes(), G.Again()]), again(zs), T.sets.then(Me.With(U32, zs, G.Again(), 0, 1), xs, Late(xs), Goto.vars(), [G.Goes(), G.Again()], j, late(xs)))

# Top.late is Top, from there
def tops(+ys: List<&2, U32>, +u: Mm.Buffers, +r: Le.Room(ys), +h: S.Vars.has(ys, G.Again(), 1)) -> {Me.Code.run(G.Top.late(), 0, 0, 0, ys, u) == Me.Code.run(G.Top(), 0, 0, 0, Me.With(U32, ys, G.Again(), 0, 0), u) : R.End()}:
  +qs = {Me.With(U32, ys, G.Again(), 0, 0) : List<&2, U32>}
  %Nr.undo(ys, G.Again(), 0, 1, h) : {Me.Code.run(G.Top.late(), 0, 0, 0, _, u) == Me.Code.run(G.Top(), 0, 0, 0, qs, u) : R.End()}
  Nr.late(qs, u, Le.knows([Le.Known{G.Again(), 0}], ys, G.Again(), 0, r, {==}, {==}))

# The end of the turn
# -------------------

def zeroed(+ps: List<&2, U32>, +ws: List<&2, U32>, +lp: Long(ps), +js: J.Sets(Late(ps), ws, J.Top.vars())) -> Zeroed(ws):
  +us = {[Le.Known{G.Again(), 0}, Le.Known{G.Goes(), 0}] : Le.Sets()}
  +r = {T.room(ps, lp) : Le.Room(ps)}
  +rl = {T.room(Late(ps), Jo.long.sets(ps, Late(ps), [G.Goes(), G.Again()], lp, late(ps))) : Le.Room(Late(ps))}
  (T.sets.stay(Late(ps), ws, J.Top.vars(), G.Goes(), 0, rl, {==}, js, Le.knows(us, ps, G.Goes(), 0, r, {==}, {==})), T.sets.stay(Late(ps), ws, J.Top.vars(), G.Again(), 0, rl, {==}, js, Le.knows(us, ps, G.Again(), 0, r, {==}, {==})))

def forgot(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +zs: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32, +l: Long(vs), +jz: J.Sets(vs, zs, List.append(&2, U32, Jo.Known(), [G.Ent()])), +j: J.Sets(Me.With(U32, zs, G.Again(), 0, 1), ps, Goto.vars()),
  +run: J.Runs(G.Jumps(), vs, v, Me.With(U32, ps, G.Goes(), 0, 0), u), +ha: S.Vars.has(Me.With(U32, ps, G.Goes(), 0, 0), G.Again(), 1), h: P.Topped(own, es, xs, Late(ps), v, u, n, ms, two, cs, s, b)) -> Forgot(own, es, xs, vs, v, ps, n, ms, two, cs, s, b):
  (+ws, h1) = h
  (+w, h2) = h1
  (+as, h3) = h2
  (+ys, h4) = h3
  (+m, h5) = h4
  (+top, h6) = h5
  (pp, h7) = h6
  (tr, h8) = h7
  (now, h9) = h8
  (wr, h10) = h9
  (+js, wt) = h10
  +ye = {Me.With(U32, ps, G.Goes(), 0, 0) : List<&2, U32>}
  +rp = {Jo.long.sets(Me.With(U32, zs, G.Again(), 0, 1), ps, Goto.vars(), Jo.long.sets(zs, Me.With(U32, zs, G.Again(), 0, 1), [G.Again()], Jo.long.sets(vs, zs, List.append(&2, U32, Jo.Known(), [G.Ent()]), l, jz), again(zs)), j) : Long(ps)}
  (ws, (w, (as, (ys, (m, (Lj.pair(G.Jumps(), G.Top.late(), vs, v, ye, u, ws, w, run, Equal.trans(R.End(), Me.Code.run(G.Top.late(), 0, 0, 0, ye, u), Me.Code.run(G.Top(), 0, 0, 0, Late(ps), u), Some{Me.St{ws, w}}, tops(ye, u, T.room.run(G.Jumps(), vs, v, ye, u, run, l), ha), top)),
    (pp, (tr, (now, (wr, (T.sets.then(vs, zs, ws, List.append(&2, U32, Jo.Known(), [G.Ent()]), List.append(&2, U32, Tops.vars(), J.Top.vars()), jz, T.sets.then(zs, Late(ps), ws, Tops.vars(), J.Top.vars(), between(zs, ps, j), js)), (T.sets.then(ps, Late(ps), ws, [G.Goes(), G.Again()], J.Top.vars(), late(ps), js), (zeroed(ps, ws, rp, js), wt)))))))))))))

def First(+vs: List<&2, U32>, +yl: U32, +q: U32) -> Data:
  Gc.And(S.Vars.has(vs, Ma.Code(), J.Goto()), Gc.And(S.Vars.has(vs, Ma.Sp(), 1), Gc.And(S.Vars.has(vs, G.Fail(), 0), Gc.And(S.Vars.has(vs, G.Late.var(), q), {U32.and(q, 1) == 0 : U32}))))

def First.set() -> List<&2, U32>:
  List.append(&2, U32, Jo.Known(), [G.Ent(), G.Again()])

# the run of Jumps. ds: after Back
def jumps(+vs: List<&2, U32>, +v: Mm.Buffers, +ds: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +yl: U32, +q: U32, +l: Long(vs), +j: J.Sets(vs, ds, First.set()), f: First(vs, yl, q), ht: S.Vars.has(ds, G.Taken(), 0), bef: J.Runs(G.Before(), Lj.Start(vs), v, ds, u), m: Jo.Moves(ds, u, ps, u)) -> J.Runs(G.Jumps(), vs, v, Me.With(U32, ps, G.Goes(), 0, 0), u):
  match f m:
    case Tuple{hc, Tuple{hs, Tuple{hf, _}}} Tuple{op, Tuple{go, Tuple{+due, +soon}}}:
      +r = T.room(vs, l)
      Lj.jumps(vs, v, ds, u, ps, u, T.sets.stay(vs, Lj.Start(vs), Jo.Begun(), Ma.Sp(), 1, r, {==}, Jo.start(vs), hs), bef, ht, T.sets.stay(vs, ds, First.set(), G.Fail(), 0, r, {==}, j, hf), T.sets.stay(vs, ds, First.set(), Ma.Code(), J.Goto(), r, {==}, j, hc), op, go, due, soon)

def idle() -> P.Idle(Tops.vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

# fs: after Before found the frame, zs: after Back, with Again still 0
def after(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +zs: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32, +yl: U32, +q: U32, +l: Long(vs), +jz: J.Sets(vs, zs, List.append(&2, U32, Jo.Known(), [G.Ent()])), +jd: J.Sets(vs, Me.With(U32, zs, G.Again(), 0, 1), First.set()),
  +f: First(vs, yl, q), +ht: S.Vars.has(Me.With(U32, zs, G.Again(), 0, 1), G.Taken(), 0), +hg: S.Vars.has(Me.With(U32, zs, G.Again(), 0, 1), G.Again(), 1), +bef: J.Runs(G.Before(), Lj.Start(vs), v, Me.With(U32, zs, G.Again(), 0, 1), u), next: @+js: List<&2, U32> -> P.Idle(js) -> @+qs: List<&2, U32> -> J.Sets(zs, qs, js) -> P.Topped(own, es, xs, qs, v, u, n, ms, two, cs, s, b),
  g: Goes(Me.With(U32, zs, G.Again(), 0, 1), u, ps)) -> Forgot(own, es, xs, vs, v, ps, n, ms, two, cs, s, b):
  (+j, m) = g
  +ds = {Me.With(U32, zs, G.Again(), 0, 1) : List<&2, U32>}
  +rd = {T.room(ds, Jo.long.sets(vs, ds, First.set(), l, jd)) : Le.Room(ds)}
  +ld = {Jo.long.sets(ds, ps, Goto.vars(), Jo.long.sets(vs, ds, First.set(), l, jd), j) : Long(ps)}
  forgot(own, es, xs, vs, v, zs, u, ps, n, ms, two, cs, s, b, l, jz, j, jumps(vs, v, ds, u, ps, yl, q, l, jd, f, ht, bef, m), T.sets.stay(ps, Me.With(U32, ps, G.Goes(), 0, 0), [G.Goes()], G.Again(), 1, T.room(ps, ld), {==}, goes(ps), T.sets.stay(ds, ps, Goto.vars(), G.Again(), 1, rd, {==}, j, hg)),
    next(Tops.vars())(idle())(Late(ps))(between(zs, ps, j)))

def pops.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +fs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32, +yl: U32, +q: U32, +l: Long(vs), +j: J.Sets(vs, fs, Jo.Known()), +f: First(vs, yl, q), +hq: S.Vars.has(vs, G.Late.var(), q), +ev: {U32.and(q, 1) == 0 : U32}, +tk: S.Vars.has(fs, G.Taken(), 0), +go: S.Vars.has(fs, G.Goes(), 1),
  run: @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(G.Back(), fs, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u), h: P.Held(G.Back(), own, es, xs, fs, v, n, ms, two, cs, s, b)) -> Pops(own, es, xs, vs, v, n, ms, two, cs, s, b):
  (+zs, h1) = h
  (+u, h2) = h1
  (back, h3) = h2
  (+jz, h4) = h3
  (_, h5) = h4
  (wr, next) = h5
  +ds = {Me.With(U32, zs, G.Again(), 0, 1) : List<&2, U32>}
  +r = {T.room(vs, l) : Le.Room(vs)}
  +rf = {T.room(fs, Jo.long.sets(vs, fs, Jo.Known(), l, j)) : Le.Room(fs)}
  +j1 = {T.sets.then(vs, fs, zs, Jo.Known(), [G.Ent()], j, jz) : J.Sets(vs, zs, List.append(&2, U32, Jo.Known(), [G.Ent()]))}
  +rz = {T.room(zs, Jo.long.sets(vs, zs, List.append(&2, U32, Jo.Known(), [G.Ent()]), l, j1)) : Le.Room(zs)}
  +j2 = {T.sets.then(vs, zs, ds, List.append(&2, U32, Jo.Known(), [G.Ent()]), [G.Again()], j1, again(zs)) : J.Sets(vs, ds, First.set())}
  +ht = {T.sets.stay(zs, ds, [G.Again()], G.Taken(), 0, rz, {==}, again(zs), T.sets.stay(fs, zs, [G.Ent()], G.Taken(), 0, rf, {==}, jz, tk)) : S.Vars.has(ds, G.Taken(), 0)}
  +bef = {run(ds)(u)(back)(q)(T.sets.stay(vs, ds, First.set(), G.Late.var(), q, r, {==}, j2, hq))(ev) : J.Runs(G.Before(), Lj.Start(vs), v, ds, u)}
  (ds, (u, (j2, (T.sets.stay(zs, ds, [G.Again()], G.Goes(), 1, rz, {==}, again(zs), T.sets.stay(fs, zs, [G.Ent()], G.Goes(), 1, rf, {==}, jz, go)), (ht, (bef, (wr, +ps => g => after(own, es, xs, vs, v, zs, u, ps, n, ms, two, cs, s, b, yl, q, l, j1, j2, f, ht, Le.knows([Le.Known{G.Again(), 1}], zs, G.Again(), 1, rz, {==}, {==}), bef, next, g))))))))

# The lane before the turn, as Back.pops.law asks it. x: the phase of the last entry
def Last(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +l: U32, +b: U32, +x: U32) -> Data:
  Gc.And(Gc.And(J.Room(own, es, xs), Gc.And(J.Stands(lane, cs, s, v), Gc.And(Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), Gc.And(P.Ne(l), J.Kept.in(es, cs, v))))),
    Gc.And(Gc.And(S.Vars.has(vs, G.Again(), 0), Gc.And(S.Vars.has(vs, G.Bank(), b), Gc.Alt({b == 0 : U32}, {b == 1 : U32}))), Gc.And(J.Last.is(vs, x, l), Gc.And({U32.is_eq(x, 1) == False{} : Bool}, {U32.is_eq(x, 3) == False{} : Bool}))))

def pops.from(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +yl: U32, +yh: U32, +q: U32, +b: U32, +x: U32, +l: Long(vs), +t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), a: Last(lane, own, es, xs, vs, v, cs, s, yl, b, x),
  +fi: First(vs, yl, q), +hq: S.Vars.has(vs, G.Late.var(), q), +ev: {U32.and(q, 1) == 0 : U32}, h: Jo.Before.end(vs, v, yl, yh)) -> Pops(own, es, xs, vs, v, n, ms, two, cs, s, b):
  match a h:
    case Tuple{Tuple{+rm, Tuple{+st, Tuple{+nu, Tuple{+fw, +kp}}}}, Tuple{Tuple{ha, Tuple{hb, bb}}, Tuple{Tuple{hp, hw}, Tuple{+n1, +n3}}}} Tuple{+ws, Tuple{+j, Tuple{+tk, Tuple{+go, Tuple{+kl, Tuple{_, run}}}}}}:
      +r = {T.room(vs, l) : Le.Room(vs)}
      pops.of(own, es, xs, vs, v, ws, n, ms, two, cs, s, b, yl, q, l, j, fi, hq, ev, tk, go, run, P.held(own, es, xs, lane, ws, v, n, ms, two, cs, s, yl, x, T.room(ws, Jo.long.sets(vs, ws, Jo.Known(), l, j)), T.sets.stay(vs, ws, Jo.Known(), G.Again(), 0, r, {==}, j, ha), kl,
        (T.sets.stay(vs, ws, Jo.Known(), G.Phase(), x, r, {==}, j, hp), T.sets.stay(vs, ws, Jo.Known(), G.Watch(), yl, r, {==}, j, hw)), n1, n3, rm, kp, st, Jo.tracks(own, es, xs, False{}, False{}, vs, ws, Jo.Known(), v, n, ms, two, cs, s, r, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), j, t), nu, fw, b, bb)(T.sets.stay(vs, ws, Jo.Known(), G.Bank(), b, r, {==}, j, hb)))

# LEMMA
def pops(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +b: U32, +x: U32,
  +l: Long(vs), +t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), a: Last(lane, own, es, xs, vs, v, cs, s, yl, b, x), +h: Jo.Returns(vs, v, xl, xh, yl, yh, q, k)) -> Pops(own, es, xs, vs, v, n, ms, two, cs, s, b):
  match h:
    case Tuple{Tuple{+hc, _}, Tuple{Tuple{+hq, Tuple{_, Tuple{+hs, +hf}}}, Tuple{_, Tuple{_, Tuple{_, +ev}}}}}:
      pops.from(lane, own, es, xs, vs, v, n, ms, two, cs, s, yl, yh, q, b, x, l, t, a, (hc, (hs, (hf, (hq, ev)))), hq, ev, Jo.before(vs, v, xl, xh, yl, yh, q, k, l, h))

# A turn that notes a fork, up to the operation of its jump
# =========================================================
#
# LEMMA noted: the two steps in one (./lanes_notes_before.bend and ./lanes_notes_held.bend). From what the lane has when its jump is marked, Before has an end: the lane tracks its task as it did, or with one note more after it has
# looked at its last frame again.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_now.bend as Nw
import ./lanes_popped.bend as P
import ./lanes_joins.bend as Jo
import ./lanes_last_jump.bend as Lj
import ./lanes_notes_before.bend as Nb
import ./lanes_notes_held.bend as Nh

def Vars() -> List<&2, U32>:
  List.append(&2, U32, Jo.Known(), [G.Ent(), G.U0()])

# after Before. a: whether the lane has noted the frame. w: whether the jump goes on, kf: the function where it goes on
def Went(a: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +w: U32, +kf: U32) -> Type:
  match a:
    case False{}:
      Sigma<List<&2, U32>, zs => J.Runs(G.Before(), Lj.Start(vs), v, zs, v) & J.Sets(vs, zs, Jo.Known()) & S.Vars.has(zs, G.Taken(), 0) & S.Vars.has(zs, G.Goes(), w) & S.Vars.has(zs, G.KF(), kf) & J.Tracks(own, es, xs, False{}, False{}, zs, v, n, ms, two, cs, s)>
    case True{}:
      Sigma<List<&2, U32>, zs => Sigma<Mm.Buffers, u => J.Runs(G.Before(), Lj.Start(vs), v, Me.With(U32, zs, G.Again(), 0, 1), u) & J.Sets(vs, zs, Vars()) & S.Vars.has(zs, G.Taken(), 0) & S.Vars.has(zs, G.Goes(), w) & S.Vars.has(zs, G.KF(), kf) & S.Vars.has(zs, G.Again(), 0) & J.Writes(v, u, Nil{}, J.Note.words(s, J.Count(own, es, xs))) &
        @+js: List<&2, U32> -> P.Idle(js) -> @+qs: List<&2, U32> -> J.Sets(zs, qs, js) -> Nh.Topped(own, es, xs, qs, v, u, n, ms, two, cs, s, f, fs)>>

def join(a: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +w: U32, +kf: U32, +q: U32, +ws: List<&2, U32>, +r: Le.Room(vs), +j: J.Sets(vs, ws, Jo.Known()), +ht: S.Vars.has(ws, G.Taken(), 0), +hg: S.Vars.has(ws, G.Goes(), w), +hk: S.Vars.has(ws, G.KF(), kf), +hq: S.Vars.has(ws, G.Late.var(), q), +ev: {U32.and(q, 1) == 0 : U32}, +tr: J.Tracks(own, es, xs, False{}, False{}, ws, v, n, ms, two, cs, s),
  run: @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(G.Note(), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u), h: Nh.Held(a, own, es, xs, ws, v, n, ms, two, cs, s, f, fs)) -> Went(a, own, es, xs, vs, v, n, ms, two, cs, s, f, fs, w, kf):
  match a h:
    case False{} h0:
      (ws, (run(ws)(v)(h0)(q)(hq)(ev), (j, (ht, (hg, (hk, tr))))))
    case True{} Tuple{+zs, Tuple{+u, Tuple{+go, Tuple{+jz, Tuple{+ha, Tuple{+wr, next}}}}}}:
      +rw = {P.room.sets(vs, ws, Jo.Known(), r, j) : Le.Room(ws)}
      +js = {[G.Ent(), G.U0()] : List<&2, U32>}
      +hz = {T.sets.stay(ws, zs, js, G.Late.var(), q, rw, {==}, jz, hq) : S.Vars.has(zs, G.Late.var(), q)}
      (zs, (u, (run(Me.With(U32, zs, G.Again(), 0, 1))(u)(go)(q)(Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, zs, G.Again(), 0, 1), G.Late.var(), 0), Me.At(U32, zs, G.Late.var(), 0), Some{q}, Le.with.other(zs, G.Again(), G.Late.var(), 0, 1, {==}), hz))(ev),
        (T.sets.then(vs, ws, zs, Jo.Known(), js, j, jz), (T.sets.stay(ws, zs, js, G.Taken(), 0, rw, {==}, jz, ht), (T.sets.stay(ws, zs, js, G.Goes(), w, rw, {==}, jz, hg), (T.sets.stay(ws, zs, js, G.KF(), kf, rw, {==}, jz, hk), (ha, (wr, next)))))))))

def noted.from(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +w: U32, +kf: U32, +q: U32, +ws: List<&2, U32>, +r: Le.Room(vs), +j: J.Sets(vs, ws, Jo.Known()), +ht: S.Vars.has(ws, G.Taken(), 0), +hg: S.Vars.has(ws, G.Goes(), w), +hk: S.Vars.has(ws, G.KF(), kf), +hq: S.Vars.has(ws, G.Late.var(), q), +ev: {U32.and(q, 1) == 0 : U32}, +tr: J.Tracks(own, es, xs, False{}, False{}, ws, v, n, ms, two, cs, s),
  run: @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Runs(G.Note(), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(vs), v, ds, u), h: Sigma<Bool, a => Nh.Held(a, own, es, xs, ws, v, n, ms, two, cs, s, f, fs)>) -> Sigma<Bool, a => Went(a, own, es, xs, vs, v, n, ms, two, cs, s, f, fs, w, kf)>:
  (+a, h0) = h
  (a, join(a, own, es, xs, vs, v, n, ms, two, cs, s, f, fs, w, kf, q, ws, r, j, ht, hg, hk, hq, ev, tr, run, h0))

def noted.of(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +c: U32, +xl: U32, +l: U32, +h: U32, +d: U32, +q: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hq: S.Vars.has(vs, G.Late.var(), q), +ev: {U32.and(q, 1) == 0 : U32}, +ha: S.Vars.has(vs, G.Again(), 0),
  +rm: J.Room(own, es, xs), +st: J.Stands(lane, cs, s, v), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), +fw: J.Frame.word(n, cs, s, f, fs, l, h), u: Nb.Under(vs, v, c, xl, l, h, d)) ->
  Sigma<Bool, a => Went(a, own, es, xs, vs, v, n, ms, two, cs, s, f, fs, U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n)), Bool.pick(U32, J.Jump.is_goto(c), xl, d))>:
  (+ws, u1) = u
  (+j, u2) = u1
  (+ht, u3) = u2
  (+hg, u4) = u3
  (+hl, u5) = u4
  (+hh, u6) = u5
  (+hk, run) = u6
  +r = {T.room(vs, long) : Le.Room(vs)}
  +ks = {Jo.Known() : List<&2, U32>}
  +tw = {Jo.tracks(own, es, xs, False{}, False{}, vs, ws, ks, v, n, ms, two, cs, s, r, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), j, tr) : J.Tracks(own, es, xs, False{}, False{}, ws, v, n, ms, two, cs, s)}
  noted.from(own, es, xs, vs, v, n, ms, two, cs, s, f, fs, U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n)), Bool.pick(U32, J.Jump.is_goto(c), xl, d), q, ws, r, j, ht, hg, hk, T.sets.stay(vs, ws, ks, G.Late.var(), q, r, {==}, j, hq), ev, tw, run,
    Nh.held(lane, own, es, xs, ws, v, n, ms, two, cs, s, f, fs, l, h, Jo.long.sets(vs, ws, ks, long, j), rm, st, tw, nu, hl, hh, T.sets.stay(vs, ws, ks, G.Again(), 0, r, {==}, j, ha), fw))

def late(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +g: U32, +q: U32, +k: U32, x: Nb.Says(vs, v, c, xl, xh, yl, yh, d, g, q, k)) -> S.Vars.has(vs, G.Late.var(), q):
  match x:
    case (_, ((a, _), _)):
      a

# LEMMA. vs: where Jumps begins, with the instruction and its values in the variables
def noted(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +g: U32, +q: U32, +k: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +ev: {U32.and(q, 1) == 0 : U32}, +ha: S.Vars.has(vs, G.Again(), 0),
  +rm: J.Room(own, es, xs), +st: J.Stands(lane, cs, s, v), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), +fw: J.Frame.word(n, cs, s, f, fs, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh)), +x: Nb.Says(vs, v, c, xl, xh, yl, yh, d, g, q, k)) ->
  Sigma<Bool, a => Went(a, own, es, xs, vs, v, n, ms, two, cs, s, f, fs, U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n)), Bool.pick(U32, J.Jump.is_goto(c), xl, d))>:
  noted.of(lane, own, es, xs, vs, v, n, ms, two, cs, s, f, fs, c, xl, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), d, q, long, late(vs, v, c, xl, xh, yl, yh, d, g, q, k, x), ev, ha, rm, st, tr, nu, fw, Nb.under(vs, v, c, xl, xh, yl, yh, d, g, q, k, long, x))

# The save of a lane that gives its offer back, from what the law of the turns says
# ================================================================================
#
# As ./lanes_quits_saves.bend, but each premise is what L.Knows, Wrote and Lent of ./lanes_fails_law.bend and the state (Mine of ./lanes_quits_task.bend) say.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lens.bend as Ln2
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_atop.bend as At
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_bridge.bend as Br
import ./lanes_counted_proof.bend as Co
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_end_facts.bend as Ef
import ./lanes_end_law.bend as El
import ./lanes_end_run.bend as Ru
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails_law.bend as Fa
import ./lanes_failed.bend as Fd
import ./lanes_steps.bend as Ls
import ./lanes_quits_free.bend as Qf
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_task.bend as Qt
import ./lanes_room_task.bend as Rt
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_zero.bend as Q0

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# the sizes
def size.turn(+l: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, h: Sa.From(Fw.Words(Ln.Start(l, two), Fd.Rl(two)), bs, ds)) -> {W.Size(ds, 1) == W.Size(bs, 1) : Maybe<&2, U32>}:
  match h:
    case Tuple{+ps, Tuple{e, i}}:
      K.p2.snd({Me.Read(ds, 1, 0) == Me.Read(bs, 1, 0) : Maybe<&2, U32>}, {W.Size(ds, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, Pl.puts(ps, Fw.Words(Ln.Start(l, two), Fd.Rl(two)), bs, ds, 1, 0, {==}, e, i))

def size.seen(+l: Nat, +two: Nat, +ds: Mm.Buffers, h: S.View.of(ds, l, two, Qs.At(l, two, ds))) -> {W.Size(Qs.At(l, two, ds), 1) == W.Size(ds, 1) : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{+e, _}}}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(Qs.At(l, two, ds), 1), Mm.Buffers.at(ds, 1), e)

def size.of(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +g0: Et.Longs(two, bs), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +t1: Sa.From(Fw.Words(Ln.Start(l, two), Fd.Rl(two)), bs, ds)) -> {W.Size(Qs.At(l, two, ds), 1) == W.Size(yb, 1) : Maybe<&2, U32>}:
  +g1 = {Et.longs.move(two, bs, ds, Qs.first.size(l, two, bs, ds, hl, ro, t1), g0) : Et.Longs(two, ds)}
  K.trans3(Maybe<&2, U32>, W.Size(Qs.At(l, two, ds), 1), W.Size(ds, 1), W.Size(bs, 1), W.Size(yb, 1), size.seen(l, two, ds, Qs.view(l, two, ds, hl, g1, Et.small(two, ds, g1))), size.turn(l, two, bs, ds, t1),
    Equal.sym(Maybe<&2, U32>, W.Size(yb, 1), W.Size(bs, 1), Sz.sizes(L.Save.code(), 1, {==})(Gr.U(l))(vs)(bs)(yv)(yb)(rn)))

# the places of the words that the turn writes, by number
def from.of(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hb: Ef.Has(vs, G.Base(), Ln.Start(l, two)), +hr: Ef.Has(vs, G.Rel(), Fd.Rl(two)), h: Sa.From(Fw.Words(Ls.D(vs, G.Base()), Ls.D(vs, G.Rel())), bs, ds)) -> Sa.From(Fw.Words(Ln.Start(l, two), Fd.Rl(two)), bs, ds):
  %At.held.is(vs, G.Base(), Ln.Start(l, two), hb) : Sa.From(Fw.Words(_, Fd.Rl(two)), bs, ds)
  %At.held.is(vs, G.Rel(), Fd.Rl(two), hr) : Sa.From(Fw.Words(Ls.D(vs, G.Base()), _), bs, ds)
  h

# Fc is at most the number of the lane's own offer and of its entries
def free.of(+f: U32, +k: U32, +n: Nat, a: Gc.Le(U32.to_nat(k), U32.to_nat(f)), b: Gc.Le(U32.to_nat(f), n)) -> Gc.Le(U32.to_nat(k), n):
  K.le.trans(U32.to_nat(k), U32.to_nat(f), n, a, b)

def Known(+l: Nat, +two: Nat, +r: U32, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Ol.Kept(l, two, r, w, d, vs, bs), Gc.And(Ef.Has(vs, G.Fail(), 0), L.Sound(Gr.U(l), Me.St{vs, bs})))

def free(+l: Nat, +two: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +vu: Mm.Buffers, +own: S.Own, +es: Es(), +fc: U32, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, two, w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +hc: Ef.Has(vs, G.Fc(), fc), +vw: S.View.of(yb, l, two, vu), kn: Known(l, two, r, w, d, vs, bs),
  h: Qt.Finds(two, own, es, vu)) -> Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)):
  match kn h:
    case Tuple{+kp, Tuple{+hf, +so}} Tuple{_, Tuple{+le, Tuple{Tuple{+f, Tuple{+lk, +lf}}, _}}}:
      free.of(f, fc, 1n+List.length(&2, S.Entry, es), Qf.free(l, two, r, hr, w, d, vs, bs, yv, yb, vu, fc, f, hl, ft, rn, hf, so, hc, vw, lk, K.le.trans(U32.to_nat(f), 1n+List.length(&2, S.Entry, es), 8n, lf, le), kp), lf)

def Turned(+vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Fa.Wrote(Me.St{vs, bs}, Me.St{ys, ds})

def with(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +me: U32, +as: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +rmy: Le.Room(ys), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +hc: Ef.Has(vs, G.Fc(), fc), +hd: Ef.Has(vs, G.Ready(), ready), +hm: Ef.Has(vs, G.Me(), me), +ha: Ef.Has(vs, G.Aside(), as),
  +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +lk: Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)),
  has: {W.Size(Qs.At(l, N.Prog.two(g), ds), 1) == W.Size(yb, 1) : Maybe<&2, U32>} -> Qn.Has(Qs.At(l, N.Prog.two(g), ds), id, es, Me.Bit(b)), wr: Turned(vs, bs, ys, ds), va: Gc.And(Ln2.Enough(vs), El.Vars(l, N.Prog.two(g), b, w, vs, bs))) -> Qs.Done(g, l, cs, id, es, Me.Bit(b), yb, ys, ds, Qs.At(l, N.Prog.two(g), ds)):
  match wr va:
    case Tuple{+f1, Tuple{+st, Tuple{+t0, _}}} Tuple{_, Tuple{+rm, Tuple{+g0, Tuple{+fx, _}}}}:
      +two = N.Prog.two(g)
      +t1 = {from.of(l, two, vs, bs, ds, Qv.based(l, two, b, w, vs, fx), Qv.reled(l, two, b, w, vs, fx), t0) : Sa.From(Fw.Words(Ln.Start(l, two), Fd.Rl(two)), bs, ds)}
      Qs.saves(g, l, cs, id, o, fs, es, b, w, vs, bs, yv, yb, ys, ds, vu, fc, ready, me, as, hl, ro, g0, rm, rmy, hf, so, fx, (hc, (hd, (hm, ha))), rn, nz, f1, st, t1, fi, vwu, lk, has(size.of(l, two, vs, bs, yv, yb, ds, hl, ro, g0, rn, t1)))

def whole(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> M.Whole(bs, 1):
  match d f:
    case M.Disp{+n, +size, +k} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}:
      a

def bank(b: Bool) -> Qn.Bank(Me.Bit(b)):
  match b:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

# what the state says of the memory of the notes
def Told(+y0: Rl.Layout, +cs: S.Cells, +id: Nat, +es: Es(), +yb: Mm.Buffers) -> Data:
  Gc.And(N.Cells.real(y0, yb, cs), Gc.And(Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), N.Noted(S.Entries.ids(es), N.Cells.notes(cs))))

def has(+v: Mm.Buffers, +yb: Mm.Buffers, +y0: Rl.Layout, +cs: S.Cells, +id: Nat, +es: Es(), +b: Bool, +wh: M.Whole(yb, 1), +sz: {W.Size(v, 1) == W.Size(yb, 1) : Maybe<&2, U32>}, h: Told(y0, cs, id, es, yb)) -> Qn.Has(v, id, es, Me.Bit(b)):
  match h:
    case Tuple{re, Tuple{a, n}}:
      Qn.there(v, yb, y0, cs, id, es, Me.Bit(b), sz, re, wh, bank(b), a, n)

def at.bit(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +q: Bool, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +hc: Ef.Has(vs, G.Fc(), fc), +hd: Ef.Has(vs, G.Ready(), ready), +ft: M.Fits(d, N.Prog.two(g), w, yb),
  +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +lk: Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)), +wr: Turned(vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), kn: Known(l, N.Prog.two(g), Me.Bit(q), w, d, vs, bs), le: Fa.Lent(vs)) -> Qs.Done(g, l, cs, id, es, N.Other(Me.Bit(q)), yb, ys, ds, Qs.At(l, N.Prog.two(g), ds)):
  match kn le:
    case Tuple{+kp, Tuple{+hf, +so}} Tuple{+me, Tuple{+as, Tuple{+hm, Tuple{+ha, +nz}}}}:
      +two = N.Prog.two(g)
      %Equal.sym(U32, N.Other(Me.Bit(q)), Me.Bit(Bool.not(q)), Co.other.bit(q)) : Qs.Done(g, l, cs, id, es, _, yb, ys, ds, Qs.At(l, two, ds))
      with(g, l, cs, id, o, fs, es, Bool.not(q), w, vs, bs, yv, yb, ys, ds, vu, fc, ready, me, as, hl, Qs.room(d, two, w, yb, ft), rmy, hf, so, hc, hd, hm, ha, rn, nz, vwu, fi, lk, +sz => has(Qs.At(l, two, ds), yb, y0, cs, id, es, Bool.not(q), whole(d, two, w, yb, ft), sz, to), wr, El.vars.of(d, l, two, q, w, vs, bs, yv, yb, hl, rn, ft, kp))

def at(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +hc: Ef.Has(vs, G.Fc(), fc), +hd: Ef.Has(vs, G.Ready(), ready), +ft: M.Fits(d, N.Prog.two(g), w, yb),
  +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +wr: Turned(vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), +kn: Known(l, N.Prog.two(g), r, w, d, vs, bs), +le: Fa.Lent(vs)) -> Qs.Done(g, l, cs, id, es, N.Other(r), yb, ys, ds, Qs.At(l, N.Prog.two(g), ds)):
  +two = N.Prog.two(g)
  +e = {Br.bit.of(r, hr) : {Me.Bit(U32.is_eq(r, 1)) == r : U32}}
  +lk = {free(l, two, r, hr, w, d, vs, bs, yv, yb, vu, S.Own{id, o, fs}, es, fc, hl, ft, rn, hc, vwu, kn, fi) : Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es))}
  +kb = {(%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, e) : Known(l, two, _, w, d, vs, bs); kn) : Known(l, two, Me.Bit(U32.is_eq(r, 1)), w, d, vs, bs)}
  %e : Qs.Done(g, l, cs, id, es, N.Other(_), yb, ys, ds, Qs.At(l, two, ds))
  at.bit(g, l, cs, id, o, fs, es, U32.is_eq(r, 1), w, d, y0, vs, bs, yv, yb, ys, ds, vu, fc, ready, hl, rmy, hc, hd, ft, rn, vwu, fi, lk, wr, to, kb, le)

def pick(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>},
  +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +wr: Turned(vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), +kn: Known(l, N.Prog.two(g), r, w, d, vs, bs), +le: Fa.Lent(vs), a: Hp.Ex(U32, x => Ef.Has(vs, G.Fc(), x)), b: Hp.Ex(U32, x => Ef.Has(vs, G.Ready(), x))) -> Qs.Done(g, l, cs, id, es, N.Other(r), yb, ys, ds, Qs.At(l, N.Prog.two(g), ds)):
  match a b:
    case Tuple{+fc, +hc} Tuple{+ready, +hd}:
      at(g, l, cs, id, o, fs, es, r, hr, w, d, y0, vs, bs, yv, yb, ys, ds, vu, fc, ready, hl, rmy, hc, hd, ft, rn, vwu, fi, wr, to, kn, le)

def room(+l: Nat, +two: Nat, +r: U32, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers, kn: Known(l, two, r, w, d, vs, bs)) -> Le.Room(vs):
  match kn:
    case Tuple{kp, _}:
      Ln2.room(vs, Ol.enough(l, two, r, w, d, vs, bs, kp))

# LEMMA
def done(+ix: Rt.Far(), +g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>},
  +wr: Turned(vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), +kn: Known(l, N.Prog.two(g), r, w, d, vs, bs), +le: Fa.Lent(vs), mi: Qt.Mine(ix, g, l, S.Own{id, o, fs}, c, es, cs, yb)) -> Qs.Done(g, l, cs, id, es, N.Other(r), yb, ys, ds, Qs.At(l, N.Prog.two(g), ds)):
  match mi:
    case Tuple{+vu, Tuple{_, Tuple{+vwu, Tuple{+fi, _}}}}:
      +rm = {room(l, N.Prog.two(g), r, w, d, vs, bs, kn) : Le.Room(vs)}
      pick(g, l, cs, id, o, fs, es, r, hr, w, d, y0, vs, bs, yv, yb, ys, ds, vu, hl, rmy, ft, rn, vwu, fi, wr, to, kn, le, Ru.val(vs, G.Fc(), rm, {==}), Ru.val(vs, G.Ready(), rm, {==}))

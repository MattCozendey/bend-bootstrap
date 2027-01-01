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
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/slice.bend as Sc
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
import ./lanes_joins_keeps.bend as Jk
import ./lanes_joins_slice.bend as Js
import ./lanes_rest_view.bend as V
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_task.bend as Qt
import ./lanes_room_task.bend as Rt
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_zero.bend as Q0
import ./lanes_quits_wide.bend as Wi
import ./lanes_turn_keeps.bend as Tk
import ./lanes_rest_quiet.bend as Rq
import ../../Machine/proofs/turn_touches.bend as Tt

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# the sizes
def size.turn(+l: Nat, +two: Nat, +ps: Wi.Ps(), +bs: Mm.Buffers, +ds: Mm.Buffers, h: Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds)) -> {W.Size(ds, 1) == W.Size(bs, 1) : Maybe<&2, U32>}:
  match h:
    case Tuple{+qs, Tuple{e, i}}:
      Rq.puts.size(qs, bs, ds, 1, e)

def size.seen(+l: Nat, +two: Nat, +ds: Mm.Buffers, h: S.View.of(ds, l, two, Qs.At(l, two, ds))) -> {W.Size(Qs.At(l, two, ds), 1) == W.Size(ds, 1) : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{+e, _}}}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(Qs.At(l, two, ds), 1), Mm.Buffers.at(ds, 1), e)

def size.of(+l: Nat, +two: Nat, +ps: Wi.Ps(), +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +g0: Et.Longs(two, bs), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +t1: Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds)) -> {W.Size(Qs.At(l, two, ds), 1) == W.Size(yb, 1) : Maybe<&2, U32>}:
  +g1 = {Et.longs.move(two, bs, ds, Qs.first.size(l, two, ps, bs, ds, hl, ro, t1), g0) : Et.Longs(two, ds)}
  K.trans3(Maybe<&2, U32>, W.Size(Qs.At(l, two, ds), 1), W.Size(ds, 1), W.Size(bs, 1), W.Size(yb, 1), size.seen(l, two, ds, Qs.view(l, two, ds, hl, g1, Et.small(two, ds, g1))), size.turn(l, two, ps, bs, ds, t1),
    Equal.sym(Maybe<&2, U32>, W.Size(yb, 1), W.Size(bs, 1), Sz.sizes(L.Save.code(), 1, {==})(Gr.U(l))(vs)(bs)(yv)(yb)(rn)))

# the places of the words that the turn writes, by number
def from.of(+l: Nat, +two: Nat, +ps: Wi.Ps(), +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hb: Ef.Has(vs, G.Base(), Ln.Start(l, two)), +hr: Ef.Has(vs, G.Rel(), Fd.Rl(two)), h: Sa.From(Wi.Words(Ls.D(vs, G.Base()), Ls.D(vs, G.Rel()), ps), bs, ds)) -> Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds):
  %At.held.is(vs, G.Base(), Ln.Start(l, two), hb) : Sa.From(Wi.Words(_, Fd.Rl(two), ps), bs, ds)
  %At.held.is(vs, G.Rel(), Fd.Rl(two), hr) : Sa.From(Wi.Words(Ls.D(vs, G.Base()), _, ps), bs, ds)
  h

# The link 87
# -----------

# where the link 87 of the lane is
def Full(+l: Nat, +two: Nat) -> U32:
  Fw.Spot(Ln.Start(l, two), Fd.Rl(two))

# LEMMA: the save keeps it
def save.full(+l: Nat, +two: Nat, +bs: Mm.Buffers, +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), h: Sa.From(Jk.Thin(Jk.Start(l, two), two), bs, yb)) -> {Me.Read(yb, 0, Full(l, two)) == Me.Read(bs, 0, Full(l, two)) : Maybe<&2, U32>}:
  match h:
    case Tuple{+ps, Tuple{e, i}}:
      +a = Jk.Start(l, two)
      V.same.read(bs, yb, 0, Full(l, two), Pl.puts(ps, Jk.Thin(a, two), bs, yb, 0, Full(l, two), Js.high.no(a, two, G.At.full(), Full(l, two), Equal.trans(Nat, U32.to_nat(Full(l, two)), Nat.add(a, Nat.add(Sl.Slice.links(two), 87n)), Nat.add(Nat.add(a, Sl.Slice.links(two)), 87n), Q0.full.at(l, two, hl, ro),
        Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), 87n), Nat.add(a, Nat.add(Sl.Slice.links(two), 87n)), K.add.assoc(a, Sl.Slice.links(two), 87n))), {==}), e, i))

def saved(+l: Nat, +two: Nat, +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +g0: Et.Longs(two, bs), +rm: Le.Room(vs), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +fx: Ef.Fix(l, two, b, wd, vs), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) ->
  Sa.From(Jk.Thin(Jk.Start(l, two), two), bs, yb):
  +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
  +hb = {Qv.based(l, two, b, wd, vs, fx) : Ef.Has(vs, G.Base(), Ln.Start(l, two))}
  +vb = {Qs.At(l, two, bs) : Mm.Buffers}
  +vw = {Qs.view(l, two, bs, hl, g0, sm) : S.View.of(bs, l, two, vb)}
  Jk.one(l, two, Jk.Thin(Jk.Start(l, two), two), vs, bs, Me.St{yv, yb}, vb, Jk.thin.saved(l, two, hl, ro), rm, Qs.sees(l, two, vs, bs, vb, sm, hb, vw), Qv.reled(l, two, b, wd, vs, fx), rn, (hf, Q0.seen(l, two, bs, vb, Q0.before(l, two, vs, bs, rm, hb, so, Et.there(l, two, bs, 0n, hl, {==}, g0)), vw)))

def like.one(+zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +f: V.Free(zs, 1), h: Sa.From(zs, z, u)) -> Sc.Buffer.same(u, z, 1):
  match h:
    case Tuple{+ps, Tuple{e, i}}:
      V.puts(ps, zs, z, u, 1, f, e, i)

# the records behind the pass are those behind the save, but for the cells ps
def Shared(+l: Nat, +two: Nat, +ps: Wi.Ps(), +yb: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, bs => Gc.And(Sc.Buffer.same(bs, yb, 1), Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds)))

def shared(+l: Nat, +two: Nat, +ps: Wi.Ps(), +bs: Mm.Buffers, +yb: Mm.Buffers, +ds: Mm.Buffers, a: Sa.From(Jk.Thin(Jk.Start(l, two), two), bs, yb), b: Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds)) -> Shared(l, two, ps, yb, ds):
  (bs, (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(yb, 1), Mm.Buffers.at(bs, 1), like.one(Jk.Thin(Jk.Start(l, two), two), bs, yb, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), a)), b))

# LEMMA: a word that is none of the cells ps
def shared.word(+l: Nat, +two: Nat, +ps: Wi.Ps(), +yb: Mm.Buffers, +ds: Mm.Buffers, +j: U32, +n: {Tt.Writes(Wi.Cells(ps), 1, j) == False{} : Bool}, h: Shared(l, two, ps, yb, ds)) -> {Me.Read(ds, 1, j) == Me.Read(yb, 1, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{+bs, Tuple{+a, Tuple{+qs, Tuple{e, i}}}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(ds, 1, j), Me.Read(bs, 1, j), Me.Read(yb, 1, j), V.same.read(bs, ds, 1, j, Pl.puts(qs, Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds, 1, j, n, e, i)), Tk.read.one(bs, yb, j, a))

def bits.of(+j: U32, +yb: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, e: {Me.Read(yb, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, h: Fw.Bits(j, bs, ds)) -> Fw.Bits(j, yb, ds):
  match h:
    case Inl{x}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, j), Me.Read(bs, 0, j), Me.Read(yb, 0, j), x, Equal.sym(Maybe<&2, U32>, Me.Read(yb, 0, j), Me.Read(bs, 0, j), e))}
    case Inr{x}:
      Inr{x}

def bits.at(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hb: Ef.Has(vs, G.Base(), Ln.Start(l, two)), +hr: Ef.Has(vs, G.Rel(), Fd.Rl(two)), h: Fw.Bits(Fw.Spot(Ls.D(vs, G.Base()), Ls.D(vs, G.Rel())), bs, ds)) -> Fw.Bits(Full(l, two), bs, ds):
  %At.held.is(vs, G.Base(), Ln.Start(l, two), hb) : Fw.Bits(Fw.Spot(_, Fd.Rl(two)), bs, ds)
  %At.held.is(vs, G.Rel(), Fd.Rl(two), hr) : Fw.Bits(Fw.Spot(Ls.D(vs, G.Base()), _), bs, ds)
  h

# the save of the lane behind the turn, and what the turn left in the link 87
def Done(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Gc.And(Qs.Done(g, l, cs, ps, id, es, b, yb, ys, ds, Qs.At(l, N.Prog.two(g), ds)), Gc.And(Fw.Bits(Full(l, N.Prog.two(g)), yb, ds), Shared(l, N.Prog.two(g), ps, yb, ds)))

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

# WHAT THE TURN DID: Fail is 1; it wrote no more than the link 87, the count and the cells ps, and Fc got no greater
def Turned(+ps: Wi.Ps(), +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Gc.And(S.Vars.has(ys, G.Fail(), 1), Gc.And(Fw.Stay(Wi.Kept(), vs, ys), Gc.And(Wi.Less(vs, ys), Gc.And(Sa.From(Wi.Words(Ls.D(vs, G.Base()), Ls.D(vs, G.Rel()), ps), bs, ds), Fw.Bits(Fw.Spot(Ls.D(vs, G.Base()), Ls.D(vs, G.Rel())), bs, ds)))))

def with(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +me: U32, +as: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +rmy: Le.Room(ys), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +hc: Ef.Has(ys, G.Fc(), fc), +hd: Ef.Has(ys, G.Ready(), ready), +hm: Ef.Has(vs, G.Me(), me), +ha: Ef.Has(vs, G.Aside(), as),
  +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +lk: Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)),
  has: {W.Size(Qs.At(l, N.Prog.two(g), ds), 1) == W.Size(yb, 1) : Maybe<&2, U32>} -> Qn.Has(Qs.At(l, N.Prog.two(g), ds), id, es, Me.Bit(b)), wr: Turned(ps, vs, bs, ys, ds), va: Gc.And(Ln2.Enough(vs), El.Vars(l, N.Prog.two(g), b, w, vs, bs))) -> Done(g, l, cs, ps, id, es, Me.Bit(b), yb, ys, ds):
  match wr va:
    case Tuple{+f1, Tuple{+st, Tuple{_, Tuple{+t0, +fu}}}} Tuple{_, Tuple{+rm, Tuple{+g0, Tuple{+fx, _}}}}:
      +two = N.Prog.two(g)
      +t1 = {from.of(l, two, ps, vs, bs, ds, Qv.based(l, two, b, w, vs, fx), Qv.reled(l, two, b, w, vs, fx), t0) : Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds)}
      (Qs.saves(g, l, cs, ps, id, o, fs, es, b, w, vs, bs, yv, yb, ys, ds, vu, fc, ready, me, as, ip, hl, ro, g0, rm, rmy, hf, so, fx, (hc, (hd, (hm, ha))), rn, nz, f1, st, t1, fi, vwu, lk, has(size.of(l, two, ps, vs, bs, yv, yb, ds, hl, ro, g0, rn, t1))),
        (bits.of(Full(l, two), yb, bs, ds, save.full(l, two, bs, yb, hl, ro, saved(l, two, b, w, vs, bs, yv, yb, hl, ro, g0, rm, hf, so, fx, rn)), bits.at(l, two, vs, bs, ds, Qv.based(l, two, b, w, vs, fx), Qv.reled(l, two, b, w, vs, fx), fu)),
          shared(l, two, ps, bs, yb, ds, saved(l, two, b, w, vs, bs, yv, yb, hl, ro, g0, rm, hf, so, fx, rn), t1)))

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

def at.bit(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +q: Bool, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +hc: Ef.Has(ys, G.Fc(), fc), +hd: Ef.Has(ys, G.Ready(), ready), +ft: M.Fits(d, N.Prog.two(g), w, yb),
  +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +lk: Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)), +wr: Turned(ps, vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), kn: Known(l, N.Prog.two(g), Me.Bit(q), w, d, vs, bs), le: Fa.Lent(vs)) -> Done(g, l, cs, ps, id, es, N.Other(Me.Bit(q)), yb, ys, ds):
  match kn le:
    case Tuple{+kp, Tuple{+hf, +so}} Tuple{+me, Tuple{+as, Tuple{+hm, Tuple{+ha, +nz}}}}:
      +two = N.Prog.two(g)
      %Equal.sym(U32, N.Other(Me.Bit(q)), Me.Bit(Bool.not(q)), Co.other.bit(q)) : Done(g, l, cs, ps, id, es, _, yb, ys, ds)
      with(g, l, cs, ps, ip, id, o, fs, es, Bool.not(q), w, vs, bs, yv, yb, ys, ds, vu, fc, ready, me, as, hl, Qs.room(d, two, w, yb, ft), rmy, hf, so, hc, hd, hm, ha, rn, nz, vwu, fi, lk, +sz => has(Qs.At(l, two, ds), yb, y0, cs, id, es, Bool.not(q), whole(d, two, w, yb, ft), sz, to), wr, El.vars.of(d, l, two, q, w, vs, bs, yv, yb, hl, rn, ft, kp))

def at(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +hc: Ef.Has(ys, G.Fc(), fc), +hd: Ef.Has(ys, G.Ready(), ready), +ft: M.Fits(d, N.Prog.two(g), w, yb),
  +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +wr: Turned(ps, vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), +kn: Known(l, N.Prog.two(g), r, w, d, vs, bs), +le: Fa.Lent(vs), +f0: U32, +h0: Ef.Has(vs, G.Fc(), f0), +l0: Gc.Le(U32.to_nat(fc), U32.to_nat(f0))) -> Done(g, l, cs, ps, id, es, N.Other(r), yb, ys, ds):
  +two = N.Prog.two(g)
  +e = {Br.bit.of(r, hr) : {Me.Bit(U32.is_eq(r, 1)) == r : U32}}
  +lk = {free.of(f0, fc, 1n+List.length(&2, S.Entry, es), l0, free(l, two, r, hr, w, d, vs, bs, yv, yb, vu, S.Own{id, o, fs}, es, f0, hl, ft, rn, h0, vwu, kn, fi)) : Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es))}
  +kb = {(%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, e) : Known(l, two, _, w, d, vs, bs); kn) : Known(l, two, Me.Bit(U32.is_eq(r, 1)), w, d, vs, bs)}
  %e : Done(g, l, cs, ps, id, es, N.Other(_), yb, ys, ds)
  at.bit(g, l, cs, ps, ip, id, o, fs, es, U32.is_eq(r, 1), w, d, y0, vs, bs, yv, yb, ys, ds, vu, fc, ready, hl, rmy, hc, hd, ft, rn, vwu, fi, lk, wr, to, kb, le)

def pick(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>},
  +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +wr: Turned(ps, vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), +kn: Known(l, N.Prog.two(g), r, w, d, vs, bs), +le: Fa.Lent(vs), a: Wi.Less(vs, ys), b: Hp.Ex(U32, x => Ef.Has(ys, G.Ready(), x))) -> Done(g, l, cs, ps, id, es, N.Other(r), yb, ys, ds):
  match a b:
    case Tuple{+f0, Tuple{+fc, Tuple{+h0, Tuple{+hc, +l0}}}} Tuple{+ready, +hd}:
      at(g, l, cs, ps, ip, id, o, fs, es, r, hr, w, d, y0, vs, bs, yv, yb, ys, ds, vu, fc, ready, hl, rmy, hc, hd, ft, rn, vwu, fi, wr, to, kn, le, f0, h0, l0)

def less.of(+ps: Wi.Ps(), +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, h: Turned(ps, vs, bs, ys, ds)) -> Wi.Less(vs, ys):
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def room(+l: Nat, +two: Nat, +r: U32, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers, kn: Known(l, two, r, w, d, vs, bs)) -> Le.Room(vs):
  match kn:
    case Tuple{kp, _}:
      Ln2.room(vs, Ol.enough(l, two, r, w, d, vs, bs, kp))

# LEMMA
def done(+ix: Rt.Far(), +g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +y0: Rl.Layout, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rmy: Le.Room(ys), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>},
  +wr: Turned(ps, vs, bs, ys, ds), +to: Told(y0, cs, id, es, yb), +kn: Known(l, N.Prog.two(g), r, w, d, vs, bs), +le: Fa.Lent(vs), mi: Qt.Mine(ix, g, l, S.Own{id, o, fs}, c, es, cs, yb)) -> Done(g, l, cs, ps, id, es, N.Other(r), yb, ys, ds):
  match mi:
    case Tuple{+vu, Tuple{_, Tuple{+vwu, Tuple{+fi, _}}}}:
      pick(g, l, cs, ps, ip, id, o, fs, es, r, hr, w, d, y0, vs, bs, yv, yb, ys, ds, vu, hl, rmy, ft, rn, vwu, fi, wr, to, kn, le, less.of(ps, vs, bs, ys, ds, wr), Ru.val(ys, G.Ready(), rmy, {==}))

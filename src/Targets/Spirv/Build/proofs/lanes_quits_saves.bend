# The save of a lane that gives its offer back, on the state
# ==========================================================
#
# x is the lane before the turn that fails, (yv, yb) what its save gives there, and the state speaks of yb. Behind the turn the lane is (ys, ds). Its save gives (us, w):
# it writes the record of the lane's own offer and those of its offers, and all that it writes lies in its zones.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Rd
import ./lanes_rest_view.bend as Rv
import ./lanes_on_view.bend as V
import ./lanes_jumps.bend as J
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_known_on.bend as Ko
import ./lanes_joins_keeps.bend as Jk
import ./lanes_turn_keeps.bend as Tk
import ./lanes_end_facts.bend as Ef
import ./lanes_end_rests.bend as Er
import ./lanes_end_there.bend as Et
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails.bend as F
import ./lanes_failed.bend as Fd
import ./lanes_gives_back.bend as B
import ./lanes_saves_writes.bend as Sw2
import ./lanes_quits_keeps.bend as Qk
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_run.bend as Qu
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_words.bend as Qw
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zero.bend as Q0
import ./lanes_quits_zones.bend as Qz

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# what a lane sees
def At(+l: Nat, +two: Nat, +bs: Mm.Buffers) -> Mm.Buffers:
  Sv.Of(bs, Sw.At(l, two), Sl.Slice.size(two))

# the slices of all lanes are in the 30 bits
def room.at(+two: Nat, +size: U32, +f: {Nu.fits(Nm.n30(), U32.to_nat(size)) == True{} : Bool}, +le: Gc.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size))) -> Re.Room(two):
  +z = Nat.mul(64n, Sl.Slice.size(two))
  Nu.fits.le(Nm.n30(), z, U32.to_nat(size), K.le.trans(z, Nat.add(z, 64n), U32.to_nat(size), K.le.add(z, 64n), le), f)

def room(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> Re.Room(two):
  match d f:
    case M.Disp{+n, +size, +k} Tuple{_, Tuple{_, Tuple{Tuple{_, +b}, Tuple{+c, _}}}}:
      room.at(two, size, b, c)

# the lane writes less than its zones say (./lanes_quits_thin.bend)
def Thin(+l: Nat, +two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sa.Keeps(Qh.Zones(l, two, ks), u, w)

# cells without a lane: the save writes no word of the lane's space
def Bare() -> S.Cells:
  S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}

# what the lane sees behind its save: v the slice before it, y the one behind it
def Saves(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Tk.Turn(L.Save.code(), Gr.U(l), ys, v, ds, us, y, w, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), Gc.And(Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b), Gc.And(Gc.And(Sa.Keeps(Qz.Zones(g, l, cs, id, es, b, w), yb, w), Sa.Keeps(Qz.Plus(g, l, Bare(), id, es, b, w, ps), yb, w)), Thin(l, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, b, id)), yb, w))))

def Done(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Saves(g, l, cs, ps, id, es, b, yb, ys, ds, v, us, y, w))))

def first.size(+l: Nat, +two: Nat, +ps: Wi.Ps(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), h: Sa.From(Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds)) -> {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}:
  match h:
    case Tuple{+qs, Tuple{e, i}}:
      K.p2.snd({Me.Read(ds, 0, Q0.At(l, two)) == Me.Read(bs, 0, Q0.At(l, two)) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Pl.puts(qs, Wi.Words(Ln.Start(l, two), Fd.Rl(two), ps), bs, ds, 0, Q0.At(l, two), Q0.apart(l, two, ps, hl, ro), e, i))

def writes.of(+js: List<&2, U32>, +v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +b: U32, h: Sw2.Left(js, v, y, two, id, es, b)) -> J.Writes(v, y, Sw2.Words(js, two), Sw2.Notes(es, b, id)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def ran.on(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +vs: Vs(), +bs: Mm.Buffers, +vb: Mm.Buffers, +u: Me.St, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +ri: Fd.Records.in(es, b, v),
  +r: Le.Room(vs), +s: V.Sees(vs, vb, bs, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +s2: V.Sees(ys, v, ds, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +h: S.Vars.has(vs, G.Rel(), Fd.Rl(N.Prog.two(g))), +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, +c: Jk.Calm(vs, vb),
  +t1: Sa.From(Wi.Words(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g)), ps), bs, ds), +run: J.Runs(L.Save.code(), ys, v, us, y), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b), k: V.Ended(L.Save.code(), Gr.U(l), ys, ds, us, y, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)))) -> Done(g, l, cs, ps, id, es, b, C.St.bs(u), ys, ds, v):
  match k:
    case Tuple{+w, Tuple{+d, _}}:
      +two = N.Prog.two(g)
      +t = {(Qk.local(), (s2, (run, d))) : Tk.Turn(L.Save.code(), Gr.U(l), ys, v, ds, us, y, w, Ln.Start(l, two), Sl.Slice.size(two))}
      (us, (y, (w, (t, (lf, (((%Qz.plus.none(g, l, cs, id, es, b, w) : Sa.Keeps(_, C.St.bs(u), w); Qz.keeps(g, l, cs, id, es, b, ps, Nil{}, vs, bs, vb, u, ys, ds, v, us, y, w, hl, ro, ri, Qz.own(g, l, cs, id, es, b, w, ps, ip), r, s, h, e, c, t1, t, writes.of(Sw2.Calm(two), v, y, two, id, es, b, lf))), Qz.keeps(g, l, Bare(), id, es, b, ps, ps, vs, bs, vb, u, ys, ds, v, us, y, w, hl, ro, ri, Wi.cells.of(ps, Qz.Zones(g, l, Bare(), id, es, b, w)), r, s, h, e, c, t1, t, writes.of(Sw2.Calm(two), v, y, two, id, es, b, lf))), Qh.keeps(l, two, ps, Sw2.Notes(es, b, id), vs, bs, vb, u, ys, ds, v, us, y, w, hl, ro, r, s, h, e, c, t1, t, writes.of(Sw2.Calm(two), v, y, two, id, es, b, lf))))))))

# the save runs on what the lane sees, so it runs
def ran(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +vs: Vs(), +bs: Mm.Buffers, +vb: Mm.Buffers, +u: Me.St, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +ri: Fd.Records.in(es, b, v),
  +r: Le.Room(vs), +s: V.Sees(vs, vb, bs, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +s2: V.Sees(ys, v, ds, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +h: S.Vars.has(vs, G.Rel(), Fd.Rl(N.Prog.two(g))), +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, +c: Jk.Calm(vs, vb),
  +t1: Sa.From(Wi.Words(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g)), ps), bs, ds), h2: Sw2.Ends(Sw2.Calm(N.Prog.two(g)), L.Save.code(), ys, v, us, v, N.Prog.two(g), id, es, b)) -> Done(g, l, cs, ps, id, es, b, C.St.bs(u), ys, ds, v):
  match h2:
    case Tuple{+y, Tuple{+run, +lf}}:
      ran.on(g, l, cs, ps, id, es, b, vs, bs, vb, u, ys, ds, v, us, y, hl, ro, ip, ri, r, s, s2, h, e, c, t1, run, lf, V.does(L.Save.code(), Gr.U(l), ys, v, ds, us, y, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)), Qk.local(), s2, run))

# the words of what the state says, behind the turn
def words(+l: Nat, +two: Nat, +ps: Wi.Ps(), +own: S.Own, +es: Es(), +yb: Mm.Buffers, +ds: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +b: Qw.Both(l, two, ps, yb, ds, vu, v), h: Qt.Finds(two, own, es, vu)) -> Gc.And(S.Own.at(Some{own}, v, two), S.Offers.at(es, v, two, Gr.U(66n))):
  match h:
    case Tuple{Tuple{o, f}, Tuple{+le, _}}:
      (Qw.own(own, l, two, ps, yb, ds, vu, v, b, o), Qw.offers(es, l, two, ps, 2n, yb, ds, vu, v, Qw.twice(List.length(&2, S.Entry, es), le), b, f))

def few(+two: Nat, +own: S.Own, +es: Es(), +vu: Mm.Buffers, h: Qt.Finds(two, own, es, vu)) -> Gc.Le(1n+List.length(&2, S.Entry, es), 8n):
  match h:
    case Tuple{_, Tuple{le, _}}:
      le

def quits(+l: Nat, +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +b: U32, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +fc: U32, +ready: U32, +me: U32, +as: U32, +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +sm: Sw.Small(two), +rm: Le.Room(ys), +vw: S.View.of(ds, l, two, v), +c0: S.Control.is(v, 0, 0), +le: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +lk: Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)), +has: Qn.Has(v, id, es, b),
  kn: F.Known(ys, Fd.Rl(two), b, fc, ready, 1, me, as), h: Gc.And(S.Own.at(Some{S.Own{id, o, fs}}, v, two), S.Offers.at(es, v, two, Gr.U(66n)))) -> Sw2.Ends(Sw2.Calm(two), L.Save.code(), ys, v, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, as, 0), ys)), v, two, id, es, b):
  match h:
    case Tuple{+ow, +of}:
      Qu.run(ys, ds, v, two, l, id, o, fs, es, U32.to_nat(fc), b, ready, me, as, 0, nz, sm, rm, (%Equal.sym(U32, Gr.U(U32.to_nat(fc)), fc, Ar.as.nat(fc)) : F.Known(ys, Fd.Rl(two), b, _, ready, 1, me, as); kn), vw, c0, {==}, ow, of, le, lk, has)

def view(+l: Nat, +two: Nat, +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, bs), sm: Sw.Small(two)) -> S.View.of(bs, l, two, At(l, two, bs)):
  match sm:
    case Tuple{+f, +h}:
      +z = Sl.Slice.size(two)
      Sv.view(bs, Sw.At(l, two), z, f, h, Er.words.there(z, l, two, bs, hl, K.le.refl(z), g))

def sees(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, sm: Sw.Small(two), hb: Ef.Has(vs, G.Base(), Ln.Start(l, two)), h: S.View.of(bs, l, two, v)) -> V.Sees(vs, v, bs, Ln.Start(l, two), Sl.Slice.size(two)):
  match sm:
    case Tuple{f, _}:
      (f, (hb, h))

def saves.of(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +b: Bool, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +me: U32, +as: U32, +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +g0: Et.Longs(N.Prog.two(g), bs), +rm: Le.Room(vs), +rmy: Le.Room(ys), +hf: Ef.Has(vs, G.Fail(), 0),
  +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +t1: Sa.From(Wi.Words(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g)), ps), bs, ds), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +lk: Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)), +has: Qn.Has(At(l, N.Prog.two(g), ds), id, es, Me.Bit(b)),
  +hb: Ef.Has(vs, G.Base(), Ln.Start(l, N.Prog.two(g))), +hr: Ef.Has(vs, G.Rel(), Fd.Rl(N.Prog.two(g))), +zb: Q0.Zero(l, N.Prog.two(g), bs), kn: Qv.Knows(l, N.Prog.two(g), b, ys, fc, ready, me, as)) -> Done(g, l, cs, ps, id, es, Me.Bit(b), yb, ys, ds, At(l, N.Prog.two(g), ds)):
  match has kn:
    case Tuple{+ri, +hi} Tuple{+k, +hby}:
      +two = N.Prog.two(g)
      +sm = {Rd.small(two, ro) : Sw.Small(two)}
      +g1 = {Et.longs.move(two, bs, ds, first.size(l, two, ps, bs, ds, hl, ro, t1), g0) : Et.Longs(two, ds)}
      +vb = {At(l, two, bs) : Mm.Buffers}
      +v = {At(l, two, ds) : Mm.Buffers}
      +vwb = {view(l, two, bs, hl, g0, sm) : S.View.of(bs, l, two, vb)}
      +vw = {view(l, two, ds, hl, g1, sm) : S.View.of(ds, l, two, v)}
      +s = {sees(l, two, vs, bs, vb, sm, hb, vwb) : V.Sees(vs, vb, bs, Ln.Start(l, two), Sl.Slice.size(two))}
      +s2 = {sees(l, two, ys, ds, v, sm, hby, vw) : V.Sees(ys, v, ds, Ln.Start(l, two), Sl.Slice.size(two))}
      +c = {(hf, Q0.seen(l, two, bs, vb, zb, vwb)) : Jk.Calm(vs, vb)}
      +c0 = {Q0.seen(l, two, ds, v, Q0.after(l, two, ps, bs, ds, hl, ro, zb, t1), vw) : S.Control.is(v, 0, 0)}
      +kp = {Qw.keeps(l, two, ps, bs, yb, ds, hl, ro, Jk.one(l, two, Qw.Few(Jk.Start(l, two), two, ps), vs, bs, Me.St{yv, yb}, vb, Qw.spots(l, two, ps, hl, ro), rm, s, hr, rn, c), t1) : Sa.Keeps(Qw.Few(Jk.Start(l, two), two, ps), yb, ds)}
      +bo = {((hl, ro), (kp, (vwu, vw))) : Qw.Both(l, two, ps, yb, ds, vu, v)}
      ran(g, l, cs, ps, id, es, Me.Bit(b), vs, bs, vb, Me.St{yv, yb}, ys, ds, v, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, as, 0), ys)), hl, ro, ip, ri, rm, s, s2, hr, rn, c, t1,
        quits(l, two, id, o, fs, es, Me.Bit(b), ys, ds, v, fc, ready, me, as, nz, sm, rmy, vw, c0, few(two, S.Own{id, o, fs}, es, vu, fi), lk, (ri, hi), k, words(l, two, ps, S.Own{id, o, fs}, es, yb, ds, vu, v, bo, fi)))

# LEMMA
def saves(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +vu: Mm.Buffers, +fc: U32, +ready: U32, +me: U32, +as: U32, +ip: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +g0: Et.Longs(N.Prog.two(g), bs), +rm: Le.Room(vs), +rmy: Le.Room(ys), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +fx: Ef.Fix(l, N.Prog.two(g), b, wd, vs), +hd: Qv.Hads(vs, ys, fc, ready, me, as),
  +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +f1: Ef.Has(ys, G.Fail(), 1), +st: Fw.Stay(Wi.Kept(), vs, ys), +t1: Sa.From(Wi.Words(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g)), ps), bs, ds), +fi: Qt.Finds(N.Prog.two(g), S.Own{id, o, fs}, es, vu), +vwu: S.View.of(yb, l, N.Prog.two(g), vu), +lk: Gc.Le(U32.to_nat(fc), 1n+List.length(&2, S.Entry, es)), +has: Qn.Has(At(l, N.Prog.two(g), ds), id, es, Me.Bit(b))) -> Done(g, l, cs, ps, id, es, Me.Bit(b), yb, ys, ds, At(l, N.Prog.two(g), ds)):
  +two = N.Prog.two(g)
  +hb = {Qv.based(l, two, b, wd, vs, fx) : Ef.Has(vs, G.Base(), Ln.Start(l, two))}
  saves.of(g, l, cs, ps, id, o, fs, es, b, vs, bs, yv, yb, ys, ds, vu, fc, ready, me, as, ip, hl, ro, g0, rm, rmy, hf, rn, nz, t1, fi, vwu, lk, has, hb, Qv.reled(l, two, b, wd, vs, fx), Q0.before(l, two, vs, bs, rm, hb, so, Et.there(l, two, bs, 0n, hl, {==}, g0)), Qv.known(l, two, b, wd, vs, ys, fc, ready, me, as, fx, st, f1, hd))

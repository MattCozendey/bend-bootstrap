# The first lane away at the work of an offer, when it has turns
# ==============================================================
#
# Case 8 of handover/away/table.txt: somebody needs the work, and the lane wishes no stop. Behind the last part of Work.start only Dt.Last is left. It runs Top, which finds the watched frames where ./lanes_away_room.bend says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cs
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/touched.bend as Tc
import ../../Machine/proofs/writes.bend as W
import ./lanes_away_homes.bend as Ho
import ./lanes_away_rests.bend as Ar
import ./lanes_away_room.bend as Ao
import ./lanes_away_same.bend as Sa
import ./lanes_away_wants.bend as Wn
import ./lanes_end_rests.bend as Er
import ./lanes_end_there.bend as Et
import ./lanes_first_ends.bend as Fe
import ./lanes_first_phase.bend as Fp
import ./lanes_first_watches.bend as Fw
import ./lanes_home_kept.bend as Hk
import ./lanes_lane.bend as La
import ./lanes_left_again.bend as Lg
import ./lanes_owner_last.bend as Ol
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Rows() -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{Ma.Run(), 1}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}]

# what there is at the end: the run from v0 and b0 on
def Lives(+v0: Xs(), +b0: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, es => Gc.And(Gc.And({T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, es}} : End()}, L.Has.all(Rows(), ys)), Gc.And(Gc.And(Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), La.Wants(0n, two, Me.St{ys, es})),
    Gc.And({T.Code(G.Top(), 0, ys, es) == Some{Me.St{ys, es}} : End()}, Gc.And(L.Room(ys), Ag.Still(G.Group.slice(La.Phase.code()), 0, ys, es)))))))

# The variables that Top leaves
# -----------------------------

def Zero() -> L.Sets():
  [L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}]

def Rest(+lt: U32) -> L.Sets():
  [L.Known{G.Late.var(), lt}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}]

def known(+ws: Xs(), +x: U32, +lt: U32, +r: L.Room(ws), h: L.Has.all(Zero(), ws)) -> L.Has.all(Rest(lt), L.Puts(Fe.First(x, lt), ws)):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, _}}}:
      L.looks(Rest(lt), Fe.First(x, lt), ws, r, {==}, ({==}, (a, (b, (c, Unit{})))))

def over(+vs: Xs(), +ws: Xs(), +i: U32, +x: U32, +e: {Me.At(U32, vs, i, 0) == Me.At(U32, ws, i, 0) : Maybe<&2, U32>}, +h: Bt.Vars.has(vs, i, x)) -> Bt.Vars.has(ws, i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Me.At(U32, ws, i, 0), e), h)

def rest.of(+lt: U32, +vs: Xs(), +ws: Xs(), k: Tc.Kept([G.Late.var(), G.Fail(), G.Goes(), G.Again()], vs, ws), h: L.Has.all(Rest(lt), vs)) -> L.Has.all(Rest(lt), ws):
  match k h:
    case Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, _}}}} Tuple{+e, Tuple{+f, Tuple{+g, Tuple{+i, _}}}}:
      (over(vs, ws, G.Late.var(), lt, a, e), (over(vs, ws, G.Fail(), 0, b, f), (over(vs, ws, G.Goes(), 0, c, g), (over(vs, ws, G.Again(), 0, d, i), Unit{}))))

def rest(+lt: U32, +vs: Xs(), +cs: Mm.Buffers, +ws: Xs(), +es: Mm.Buffers, +run: {T.Code(G.Top(), 0, vs, cs) == Some{Me.St{ws, es}} : End()}, +h: L.Has.all(Rest(lt), vs)) -> L.Has.all(Rest(lt), ws):
  rest.of(lt, vs, ws, Tc.kept(G.Group.slice(G.Top()), 0, 0, 0, [G.Late.var(), G.Fail(), G.Goes(), G.Again()], vs, vs, cs, Me.St{ws, es}, run, {==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), h)

def rows.of(+two: Nat, +k: Nat, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +lt: U32, +ws: Xs(), e: Fe.Ends(ws, two, k, G.Mode.many(), True{}, b, fc, rv, rp, sp), h: L.Has.all(Rest(lt), ws)) -> Gc.And(Gc.And(L.Has.all(Rows(), ws), Bt.Vars.has(ws, G.Late.var(), lt)), Gc.And(Bt.Vars.has(ws, G.Mode(), G.Mode.many()), L.Room(ws))):
  match e h:
    case Tuple{+r, Tuple{Tuple{+a, Tuple{+c, Tuple{_, Tuple{+m, _}}}}, _}} Tuple{+l, Tuple{+f, Tuple{+g, Tuple{+i, _}}}}:
      (((a, (c, (f, (g, (i, Unit{}))))), l), (m, r))

# The memory that Top leaves
# --------------------------

def rich(+two: Nat, +a: Nat, +gr: U32, +cs: Mm.Buffers, +es: Mm.Buffers, +fi: A.Areas.fine(Ol.Ts(two, a)), +o: Nr.One(Ol.Ts(two, a), 0, Ol.Top.words(), cs, es), h: Ho.Rich(two, cs, gr)) -> Ho.Rich(two, es, gr):
  match h:
    case Tuple{+l, Tuple{+z, +nz}}:
      +rs = Ol.Ts(two, a)
      (Ho.ground(two, a, cs, es, gr, Wn.kept.read(cs, es, 0, A.Addr(rs, 0, 1n, G.At.ground()), Nr.one.kept(rs, 0, Ol.Top.words(), cs, es, fi, 0, A.Addr(rs, 0, 1n, G.At.ground()), Ie.misses(Ol.Top.words(), 1n, G.At.ground(), rs, 0, fi, {==}, {==}), o)), Ar.link(cs, two, a, G.At.ground(), gr, l, {==})),
        (Equal.trans(Maybe<&2, U32>, Me.Read(es, 2, 0), Me.Read(cs, 2, 0), Some{0}, Wn.kept.read(cs, es, 2, 0, Nr.one.kept(rs, 0, Ol.Top.words(), cs, es, fi, 2, 0, ({==}, ({==}, Unit{})), o)), z), nz))

def wants(+two: Nat, +gr: U32, +ys: Xs(), +es: Mm.Buffers, +mo: Bt.Vars.has(ys, G.Mode(), G.Mode.many()), h: Ho.Rich(two, es, gr)) -> La.Wants(0n, two, Me.St{ys, es}):
  match h:
    case Tuple{+l, Tuple{+z, +nz}}:
      (Inr{mo}, (Inr{(gr, (l, nz))}, (Inl{z}, Inl{mo})))

def viewed(+two: Nat, +cs: Mm.Buffers, +es: Mm.Buffers, +e: {W.Size(es, 0) == W.Size(cs, 0) : Maybe<&2, U32>}, +lg: Hk.Long(two, cs)) -> Hp.Ex(Mm.Buffers, v => S.View.of(es, 0n, two, v)):
  Er.view(0n, two, es, {==}, Et.longs.move(two, cs, es, e, lg))

# The end
# -------

def late(+ys: Xs(), +xs: List<&2, D.Seen>, +fc: U32, +rv: U32, +lt: U32, +e: {lt == D.Lates(8n, 0n, xs, fc, rv, 0) : U32}, +h: Bt.Vars.has(ys, G.Late.var(), lt)) -> Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)):
  Lg.late.var(ys, lt, h, (%Equal.sym(U32, lt, D.Lates(8n, 0n, xs, fc, rv, 0), e) : Lg.One.of(_); Lg.late.all(8n, 0n, xs, fc, rv, 0, Inl{{==}})))

def lives.at(+v0: Xs(), +b0: Mm.Buffers, +two: Nat, +lt: U32, +gr: U32, +ys: Xs(), +es: Mm.Buffers, +run: {T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, es}} : End()}, la: Bt.Vars.has(ys, G.Late.var(), lt) -> Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), +tp: {T.Code(G.Top(), 0, ys, es) == Some{Me.St{ys, es}} : End()}, +st: Ag.Still(G.Group.slice(La.Phase.code()), 0, ys, es), +ri: Ho.Rich(two, es, gr),
    h: Gc.And(Gc.And(L.Has.all(Rows(), ys), Bt.Vars.has(ys, G.Late.var(), lt)), Gc.And(Bt.Vars.has(ys, G.Mode(), G.Mode.many()), L.Room(ys)))) -> Lives(v0, b0, two):
  match h:
    case Tuple{Tuple{+ro, +l}, Tuple{+mo, +r}}:
      (ys, (es, ((run, ro), ((la(l), wants(two, gr, ys, es, mo, ri)), (tp, (r, st))))))

def topped(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: A.Val, +k: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +b: Bool, +gr: U32, +sm: Sw.Small(two), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +r: L.Room(ws), +fi: A.Areas.fine(Ol.Ts(two, a)), +lg: Hk.Long(two, cs), +ri: Ho.Rich(two, cs, gr), +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(Dt.Last(), 0, ws, cs) : End()}, +go: {T.Code(Dt.Last(), 0, ws, cs) == Some{Me.St{ws2, es}} : End()},
    +zo: L.Has.all(Zero(), ws), +h: L.Has.all(Ol.Vars(two, k, G.Mode.many(), True{}, fc, rv, 0, rp, sp, 0, b), ws), +t0: Ol.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, 0, k, G.Mode.many(), True{}, fc, rv, 0, rp, sp, 0, b), +en: Fe.Ends(ws2, two, k, G.Mode.many(), True{}, b, fc, rv, rp, sp), vw: Hp.Ex(Mm.Buffers, v => S.View.of(es, 0n, two, v)), t: Ol.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, 0, k, G.Mode.many(), True{}, fc, rv, 0, rp, sp, 0, b)) -> Lives(v0, b0, two):
  match vw t:
    case Tuple{+v, +w} Tuple{+ph, Tuple{+lt1, Tuple{+xs, Tuple{+el, Tuple{+run, Tuple{+e2, Tuple{+al, Tuple{+ac, +o}}}}}}}}:
      lives.at(v0, b0, two, lt1, gr, ws2, es, Equal.trans(End(), T.Code(Dt.Rest(), 0, v0, b0), T.Code(Dt.Last(), 0, ws, cs), Some{Me.St{ws2, es}}, e, go), l => late(ws2, xs, fc, rv, lt1, el, l),
        Fw.tops.of(ws, cs, ws2, es, two, a, o0, o1, wt, 0, k, G.Mode.many(), fc, rv, 0, rp, sp, 0, b, hk, fi, r, lt1, ph, run, e2, al, ac, h),
        Fp.still(ws, cs, ws2, es, two, a, o0, o1, wt, 0, k, G.Mode.many(), fc, rv, 0, rp, sp, 0, b, Tk.Val(v, two, 63), sm, hk, r, Tk.read(es, two, 0n, v, 63n, 63, sm, w, {==}, {==}, {==}), en, t0),
        rich(two, a, gr, cs, es, fi, o, ri), rows.of(two, k, b, fc, rv, rp, sp, lt1, ws2, en, rest(lt1, Dt.Known(ws, 0, lt1), cs, ws2, es, run, known(ws, 0, lt1, r, zo))))

def ended(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: A.Val, +k: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +b: Bool, +gr: U32, +sm: Sw.Small(two), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +r: L.Room(ws), +fi: A.Areas.fine(Ol.Ts(two, a)), +lg: Hk.Long(two, cs), +ri: Ho.Rich(two, cs, gr), +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(Dt.Last(), 0, ws, cs) : End()},
    +zo: L.Has.all(Zero(), ws), +h: L.Has.all(Ol.Vars(two, k, G.Mode.many(), True{}, fc, rv, 0, rp, sp, 0, b), ws), t: Ol.Ended(ws, cs, two, a, o0, o1, wt, 0, k, G.Mode.many(), True{}, fc, rv, 0, rp, sp, 0, b)) -> Lives(v0, b0, two):
  match t:
    case Tuple{+ws2, Tuple{+es, Tuple{+go, Inl{Tuple{+no, _}}}}}:
      K.ft(Lives(v0, b0, two), no)
    case Tuple{+ws2, Tuple{+es, Tuple{+go, Inr{Tuple{_, +tp}}}}}:
      topped(v0, b0, ws, cs, ws2, es, two, a, o0, o1, wt, k, fc, rv, rp, sp, b, gr, sm, hk, r, fi, lg, ri, e, go, zo, h, tp, Fe.tops(ws, cs, ws2, es, two, a, o0, o1, wt, 0, k, G.Mode.many(), fc, rv, 0, rp, sp, 0, b, r, h, tp), viewed(two, cs, es, Sa.size.run(G.Group.slice(Dt.Last()), ws, cs, ws2, es, 0, go), lg), tp)

def zero.in(+two: Nat, +cs: Mm.Buffers, +gr: U32, h: Ho.Rich(two, cs, gr)) -> {Me.Read(cs, 2, 0) == Some{0} : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{+z, _}}:
      z

# LEMMA. ws, cs: behind the last part of Work.start
def lives(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +k: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +b: Bool, +gr: U32, +sm: Sw.Small(two), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +r: L.Room(ws), +lg: Hk.Long(two, cs), +ri: Ho.Rich(two, cs, gr), +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(Dt.Last(), 0, ws, cs) : End()}, +zo: L.Has.all(Zero(), ws), +h: L.Has.all(Ol.Vars(two, k, G.Mode.many(), True{}, fc, rv, 0, rp, sp, 0, b), ws),
    vw: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 0n, two, v)), rd: Ao.Reads(k, two, cs)) -> Lives(v0, b0, two):
  match vw rd:
    case Tuple{+v, +w} Tuple{+sa, Tuple{+a, Tuple{+o0, Tuple{+o1, Tuple{+wt, Tuple{+ph, Tuple{+hs, Tuple{+nz, Tuple{+fi, +al}}}}}}}}}:
      ended(v0, b0, ws, cs, two, a, o0, o1, wt, k, fc, rv, rp, sp, b, gr, sm, hk, r, fi, lg, ri, e, zo, h, Ol.ended(True{}, ws, cs, two, a, o0, o1, wt, 0, k, G.Mode.many(), fc, rv, 0, rp, sp, 0, b, ph, sa, hs, nz, hk, zero.in(two, cs, gr, ri), sm, r, fi, v, w, al, h))

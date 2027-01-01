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
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/left_turns.bend as Lt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_many.bend as Tm
import ../../Machine/proofs/top_many_again.bend as Ta
import ../../Machine/proofs/top_text.bend as To
import ./lanes_away_homes.bend as Ho
import ./lanes_away_rests.bend as Ar
import ./lanes_away_room.bend as Ao
import ./lanes_away_wants.bend as Wn
import ./lanes_lane.bend as La
import ./lanes_left_again.bend as Lg
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk
import ./lanes_works_pass.bend as Wp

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

# The variables
# -------------

# before Dt.Last. m: the entries
def Kn(+two: Nat, +m: Nat, +g: Nat, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{Ma.Run(), 1}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Me(), 0}, L.Known{G.Flat(), 0}, L.Known{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}, L.Known{G.Base(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Fc(), fc}, L.Known{G.Ready(), rv}, L.Known{G.Late.var(), 0}, L.Known{G.Ent(), U32.from_nat(m)}, L.Known{G.Aged(), U32.from_nat(g)}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}]

# what Dt.Last looks at, what Top looks at, and what nobody sets
def Asked(+two: Nat, +b: Bool, +fc: U32, +rv: U32) -> L.Sets():
  V.Un(Con{V.Fact{G.Stage(), A.Num{0}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(True{})}}, Con{V.Fact{G.Me(), A.Num{0}}, Con{V.Fact{G.Flat(), A.Num{0}}, Con{V.Fact{G.Mode(), A.Num{G.Mode.many()}}, D.Facts(0, b, fc, rv, 0)}}}}}, D.Areas(Ln.Halves(two)))

def Topping(+two: Nat, +a: Nat, +m: Nat, +g: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32) -> L.Sets():
  V.Un(To.Facts(0, m, 0, G.Mode.many(), U32.from_nat(g), fc, rp, sp, rv), To.Areas(Ln.Halves(two), a))

def Calm() -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{Ma.Run(), 1}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Mode(), G.Mode.many()}]

def Three(+two: Nat, +a: Nat, +m: Nat, +g: Nat, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +ws: Xs()) -> Data:
  Gc.And(L.Has.all(Calm(), ws), Gc.And(L.Has.all(Asked(two, b, fc, rv), ws), L.Has.all(Topping(two, a, m, g, fc, rv, rp, sp), ws)))

def three(+two: Nat, +a: Nat, +m: Nat, +g: Nat, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +ws: Xs(), h: L.Has.all(Kn(two, m, g, b, fc, rv, rp, sp), ws)) -> Three(two, a, m, g, b, fc, rv, rp, sp, ws):
  match h:
    case Tuple{+st, Tuple{+ru, Tuple{+fa, Tuple{+go, Tuple{+ag, Tuple{+md, Tuple{+me, Tuple{+fl, Tuple{+rl, Tuple{+ba, Tuple{+bk, Tuple{+hf, Tuple{+rd, Tuple{+lt, Tuple{+en, Tuple{+ad, Tuple{+ri, Tuple{+sq, _}}}}}}}}}}}}}}}}}}:
      ((st, (ru, (fa, (go, (ag, (md, Unit{})))))), ((st, (ru, (me, (fl, (md, (rl, (ba, (bk, (hf, (rd, (lt, Unit{}))))))))))), (rl, (ba, (en, (me, (md, (ad, (hf, (ri, (sq, (rd, Unit{}))))))))))))

# What Dt.Last does: it looks at the results, and then Top runs
# -------------------------------------------------------------

def Sn(+v: Mm.Buffers, +two: Nat) -> List<&2, D.Seen>:
  [D.Seen{Tk.Val(v, two, 64), Tk.Val(v, two, 65), 0}, D.Seen{Tk.Val(v, two, 66), Tk.Val(v, two, 67), 0}, D.Seen{Tk.Val(v, two, 68), Tk.Val(v, two, 69), 0}, D.Seen{Tk.Val(v, two, 70), Tk.Val(v, two, 71), 0}, D.Seen{Tk.Val(v, two, 72), Tk.Val(v, two, 73), 0}, D.Seen{Tk.Val(v, two, 74), Tk.Val(v, two, 75), 0}, D.Seen{Tk.Val(v, two, 76), Tk.Val(v, two, 77), 0}, D.Seen{Tk.Val(v, two, 78), Tk.Val(v, two, 79), 0}]

def Late(+v: Mm.Buffers, +two: Nat, +fc: U32, +rv: U32) -> U32:
  D.Lates(8n, 0n, Sn(v, two), fc, rv, 0)

def Lates(+lt: U32) -> L.Sets():
  [L.Known{G.Late.var(), lt}, L.Known{G.Flat(), 0}]

def last(+two: Nat, +b: Bool, +fc: U32, +rv: U32, +sa: U32, +ws: Xs(), +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, 0n, two, v), +r: L.Room(ws), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +reg: S.Control.is(cs, G.Reg.start(), sa), +hx: {Me.Read(cs, 2, 0) == Some{0} : Maybe<&2, U32>}, +ha: L.Has.all(Asked(two, b, fc, rv), ws)) -> {T.Code(Dt.Last(), 0, ws, cs) == T.Code(G.Top(), 0, L.Puts(Lates(Late(v, two, fc, rv)), ws), cs) : End()}:
  +cd = {((reg, {==}), (Tk.read(cs, two, 0n, v, 64n, 64, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 65n, 65, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 66n, 66, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 67n, 67, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 68n, 68, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 69n, 69, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 70n, 70, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 71n, 71, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 72n, 72, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 73n, 73, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 74n, 74, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 75n, 75, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 76n, 76, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 77n, 77, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 78n, 78, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 0n, v, 79n, 79, sm, vw, {==}, {==}, {==}), Unit{}))))))))))))))))) : V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79))}, D.Areas(Ln.Halves(two)), 0, cs)}
  Ds.turn()(ws)(cs)(Ln.Halves(two))(0)(0)(b)(fc)(rv)(0)(Tk.Val(v, two, 64))(Tk.Val(v, two, 65))(Tk.Val(v, two, 66))(Tk.Val(v, two, 67))(Tk.Val(v, two, 68))(Tk.Val(v, two, 69))(Tk.Val(v, two, 70))(Tk.Val(v, two, 71))(Tk.Val(v, two, 72))(Tk.Val(v, two, 73))(Tk.Val(v, two, 74))(Tk.Val(v, two, 75))(Tk.Val(v, two, 76))(Tk.Val(v, two, 77))(Tk.Val(v, two, 78))(Tk.Val(v, two, 79))(0)(0)(0)(0)(0)(0)(0)(0)(0)(True{})(0)(sa)(0)(0)(G.Mode.many())(Lt.busy(sa, hs))(Inr{hx})(Ln.fine(two, sm))(r)(ha)(cd)

# The memory that Top leaves
# --------------------------

def bs.of(+d: Mm.Buffers, m: End()) -> Mm.Buffers:
  match m:
    case None{}:
      d
    case Some{Me.St{_, bs}}:
      bs

def Topped(+two: Nat, +a: Nat, +m: Nat, +g: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +wt: A.Val, +ph: A.Val, +w2: Xs(), +cs: Mm.Buffers, +i: U32, +j: U32) -> Data:
  R.Ends(T.Code(G.Top(), 0, w2, cs), Tm.Topped(m, 0, G.Mode.many(), U32.from_nat(g), fc, rp, sp, rv, wt, ph), w2, To.Facts(0, m, 0, G.Mode.many(), U32.from_nat(g), fc, rp, sp, rv), cs, To.Areas(Ln.Halves(two), a), 0, i, j)

def kept.of(+two: Nat, +a: Nat, +m: Nat, +g: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +wt: A.Val, +ph: A.Val, +w2: Xs(), +cs: Mm.Buffers, +i: U32, +j: U32, +ys: Xs(), +es: Mm.Buffers, +go: {T.Code(G.Top(), 0, w2, cs) == Some{Me.St{ys, es}} : End()}, h: Topped(two, a, m, g, fc, rv, rp, sp, wt, ph, w2, cs, i, j)) -> {Me.Read(es, i, j) == Me.Read(cs, i, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{+ds, Tuple{+g2, Tuple{_, Tuple{_, +kt}}}}:
      +e = {Equal.cong(End(), Mm.Buffers, x => bs.of(cs, x), T.Code(G.Top(), 0, w2, cs), Some{Me.St{ys, es}}, go) : {bs.of(cs, T.Code(G.Top(), 0, w2, cs)) == es : Mm.Buffers}}
      +f = {Equal.cong(End(), Mm.Buffers, x => bs.of(cs, x), T.Code(G.Top(), 0, w2, cs), Some{Me.St{L.Puts(V.Un(Ta.Us(m, U32.is_eq(U32.from_nat(m), To.Less(m, fc)), wt, ph, U32.from_nat(g), fc, rp, sp, rv), To.Areas(Ln.Halves(two), a)), w2), ds}}, g2) : {bs.of(cs, T.Code(G.Top(), 0, w2, cs)) == ds : Mm.Buffers}}
      %Equal.trans(Mm.Buffers, ds, bs.of(cs, T.Code(G.Top(), 0, w2, cs)), es, Equal.sym(Mm.Buffers, bs.of(cs, T.Code(G.Top(), 0, w2, cs)), ds, f), e) : {Me.Read(_, i, j) == Me.Read(cs, i, j) : Maybe<&2, U32>}
      Wn.kept.read(cs, ds, i, j, kt)

def tops(+two: Nat, +a: Nat, +m: Nat, +g: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +o0: U32, +o1: U32, +wt: A.Val, +ph: A.Val, +w2: Xs(), +cs: Mm.Buffers, +i: U32, +j: U32, +hm: {Nat.is_lt(m, 25n) == True{} : Bool}, +fi: A.Areas.fine(To.Areas(Ln.Halves(two), a)), +r: L.Room(w2), +ga: L.Has.all(Topping(two, a, m, g, fc, rv, rp, sp), w2), +al: V.All(To.Words(m, o0, o1, wt, ph), To.Areas(Ln.Halves(two), a), 0, cs), +mi: R.Miss(To.Words(m, o0, o1, wt, ph), To.Areas(Ln.Halves(two), a), 0, i, j)) -> Topped(two, a, m, g, fc, rv, rp, sp, wt, ph, w2, cs, i, j):
  Tm.tops()(w2)(cs)(Ln.Halves(two))(a)(0)(0)(m)(0)(G.Mode.many())(U32.from_nat(g))(fc)(rp)(sp)(rv)(o0)(o1)(wt)(ph)(i)(j)(hm)(fi)(r)(ga)(al)(mi)

# no word that Top reads or writes is the checkpoint
def free(m: Nat, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: A.Val, +ph: A.Val, h: Gc.Le(m, 24n)) -> {Ie.Free(To.Words(m, o0, o1, wt, ph), 1n, G.At.ground(), To.Areas(Ln.Halves(two), a)) == True{} : Bool}:
  match m h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n _:
      {==}
    case 12n _:
      {==}
    case 13n _:
      {==}
    case 14n _:
      {==}
    case 15n _:
      {==}
    case 16n _:
      {==}
    case 17n _:
      {==}
    case 18n _:
      {==}
    case 19n _:
      {==}
    case 20n _:
      {==}
    case 21n _:
      {==}
    case 22n _:
      {==}
    case 23n _:
      {==}
    case 24n _:
      {==}
    case 25n+(+k) h:
      K.ff({Ie.Free(To.Words(25n+k, o0, o1, wt, ph), 1n, G.At.ground(), To.Areas(Ln.Halves(two), a)) == True{} : Bool}, h)

def rich(+two: Nat, +a: Nat, +gr: U32, +cs: Mm.Buffers, +es: Mm.Buffers, +e: {Me.Read(es, 0, A.Addr(To.Areas(Ln.Halves(two), a), 0, 1n, G.At.ground())) == Me.Read(cs, 0, A.Addr(To.Areas(Ln.Halves(two), a), 0, 1n, G.At.ground())) : Maybe<&2, U32>}, +f: {Me.Read(es, 2, 0) == Me.Read(cs, 2, 0) : Maybe<&2, U32>}, h: Ho.Rich(two, cs, gr)) -> Ho.Rich(two, es, gr):
  match h:
    case Tuple{+l, Tuple{+z, +nz}}:
      (Ho.ground(two, a, cs, es, gr, e, Ar.link(cs, two, a, G.At.ground(), gr, l, {==})), (Equal.trans(Maybe<&2, U32>, Me.Read(es, 2, 0), Me.Read(cs, 2, 0), Some{0}, f, z), nz))

def wants(+two: Nat, +gr: U32, +ys: Xs(), +es: Mm.Buffers, +mo: Bt.Vars.has(ys, G.Mode(), G.Mode.many()), h: Ho.Rich(two, es, gr)) -> La.Wants(0n, two, Me.St{ys, es}):
  match h:
    case Tuple{+l, Tuple{+z, +nz}}:
      (Inr{mo}, (Inr{(gr, (l, nz))}, (Inl{z}, Inl{mo})))

# The end
# -------

def Calms(+lt: U32) -> L.Sets():
  Con{L.Known{G.Late.var(), lt}, Calm()}

def calms(+lt: U32, +ws: Xs(), +r: L.Room(ws), h: L.Has.all(Calm(), ws)) -> L.Has.all(Calms(lt), L.Puts(Lates(lt), ws)):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, Tuple{+e, Tuple{+f, _}}}}}}:
      L.looks(Calms(lt), Lates(lt), ws, r, {==}, ({==}, (a, (b, (c, (d, (e, (f, Unit{}))))))))

def late(+ys: Xs(), +xs: List<&2, D.Seen>, +fc: U32, +rv: U32, +h: Bt.Vars.has(ys, G.Late.var(), D.Lates(8n, 0n, xs, fc, rv, 0))) -> Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)):
  Lg.late.var(ys, D.Lates(8n, 0n, xs, fc, rv, 0), h, Lg.late.all(8n, 0n, xs, fc, rv, 0, Inl{{==}}))

def close(+v0: Xs(), +b0: Mm.Buffers, +two: Nat, +gr: U32, +xs: List<&2, D.Seen>, +fc: U32, +rv: U32, +ys: Xs(), +es: Mm.Buffers, +run: {T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, es}} : End()}, +tp: {T.Code(G.Top(), 0, ys, es) == Some{Me.St{ys, es}} : End()}, +st: Ag.Still(G.Group.slice(La.Phase.code()), 0, ys, es), +r: L.Room(ys), +ri: Ho.Rich(two, es, gr), h: L.Has.all(Calms(D.Lates(8n, 0n, xs, fc, rv, 0)), ys)) -> Lives(v0, b0, two):
  match h:
    case Tuple{+l, Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, Tuple{+e, Tuple{+mo, _}}}}}}}:
      (ys, (es, ((run, (a, (b, (c, (d, (e, Unit{})))))), ((late(ys, xs, fc, rv, l), wants(two, gr, ys, es, mo, ri)), (tp, (r, st))))))

def ran(+v0: Xs(), +b0: Mm.Buffers, +two: Nat, +a: Nat, +m: Nat, +g: Nat, +xs: List<&2, D.Seen>, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +o0: U32, +o1: U32, +wt: A.Val, +ph: A.Val, +gr: U32, +cs: Mm.Buffers, +w2: Xs(), +m1: Gc.Le(1n, m), +m24: Gc.Le(m, 24n), +r2: L.Room(w2), +fi: A.Areas.fine(To.Areas(Ln.Halves(two), a)), +al: V.All(To.Words(m, o0, o1, wt, ph), To.Areas(Ln.Halves(two), a), 0, cs), +ri: Ho.Rich(two, cs, gr), +ca: L.Has.all(Calms(D.Lates(8n, 0n, xs, fc, rv, 0)), w2), +g2: L.Has.all(Topping(two, a, m, g, fc, rv, rp, sp), w2),
    +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(G.Top(), 0, w2, cs) : End()}, +t1: Topped(two, a, m, g, fc, rv, rp, sp, wt, ph, w2, cs, 2, 0), +t2: Topped(two, a, m, g, fc, rv, rp, sp, wt, ph, w2, cs, 0, A.Addr(To.Areas(Ln.Halves(two), a), 0, 1n, G.At.ground())), t: Topped(two, a, m, g, fc, rv, rp, sp, wt, ph, w2, cs, 2, 0)) -> Lives(v0, b0, two):
  match t:
    case Tuple{+es, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +ac}}}, _}}}:
      +md = G.Mode.many()
      +ag = U32.from_nat(g)
      +rs = To.Areas(Ln.Halves(two), a)
      +q = {U32.is_eq(U32.from_nat(m), To.Less(m, fc)) : Bool}
      +us = V.Un(Ta.Us(m, q, wt, ph, ag, fc, rp, sp, rv), rs)
      +ys = L.Puts(us, w2)
      +s = Wp.top.sets(m, q, wt, ph, ag, fc, rp, sp, rv, rs)
      +ok = K.p2.fst(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Lg.Tvs())), s)
      +of = K.p2.snd(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Lg.Tvs())), s)
      close(v0, b0, two, gr, xs, fc, rv, ys, es, Equal.trans(End(), T.Code(Dt.Rest(), 0, v0, b0), T.Code(G.Top(), 0, w2, cs), Some{Me.St{ys, es}}, e, go),
        Ta.again(Ln.Halves(two), a, 0, m, 0, md, ag, fc, rp, sp, rv, o0, o1, wt, ph, 0, w2, cs, Lt.nine(m, 24n, m24), fi, r2, g2, al, ys, es, {==}, ac, go),
        Wp.phased(m, Ln.Halves(two), a, 0, 0, md, ag, fc, rp, sp, rv, U32.from_nat(m), To.Keeps(0, md), wt, ph, 0, w2, es, m1, m24, fi, r2, g2, ac), L.room.puts(us, w2, r2),
        rich(two, a, gr, cs, es, kept.of(two, a, m, g, fc, rv, rp, sp, wt, ph, w2, cs, 0, A.Addr(rs, 0, 1n, G.At.ground()), ys, es, go, t2), kept.of(two, a, m, g, fc, rv, rp, sp, wt, ph, w2, cs, 2, 0, ys, es, go, t1), ri),
        L.keep(Calms(D.Lates(8n, 0n, xs, fc, rv, 0)), us, Lg.Tvs(), w2, r2, ok, of, ca, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))

def topped(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +a: Nat, +m: Nat, +g: Nat, +b: Bool, +xs: List<&2, D.Seen>, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +o0: U32, +o1: U32, +wt: A.Val, +ph: A.Val, +gr: U32, +sm: Sw.Small(two), +m1: Gc.Le(1n, m), +m24: Gc.Le(m, 24n), +r: L.Room(ws), +fi: A.Areas.fine(To.Areas(Ln.Halves(two), a)), +al: V.All(To.Words(m, o0, o1, wt, ph), To.Areas(Ln.Halves(two), a), 0, cs), +ri: Ho.Rich(two, cs, gr), +ca: L.Has.all(Calm(), ws), +ga: L.Has.all(Topping(two, a, m, g, fc, rv, rp, sp), ws),
    +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(G.Top(), 0, L.Puts(Lates(D.Lates(8n, 0n, xs, fc, rv, 0)), ws), cs) : End()}) -> Lives(v0, b0, two):
  +lt = D.Lates(8n, 0n, xs, fc, rv, 0)
  +la = Lates(lt)
  +w2 = L.Puts(la, ws)
  +r2 = {L.room.puts(la, ws, r) : L.Room(w2)}
  +rs = To.Areas(Ln.Halves(two), a)
  +g2 = {L.keep(Topping(two, a, m, g, fc, rv, rp, sp), la, [G.Late.var(), G.Flat()], ws, r, {==}, {==}, ga, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))) : L.Has.all(Topping(two, a, m, g, fc, rv, rp, sp), w2)}
  +hm = Lt.nine(m, 24n, m24)
  +t1 = tops(two, a, m, g, fc, rv, rp, sp, o0, o1, wt, ph, w2, cs, 2, 0, hm, fi, r2, g2, al, Sp.misses(To.Words(m, o0, o1, wt, ph), rs, 0))
  +t2 = tops(two, a, m, g, fc, rv, rp, sp, o0, o1, wt, ph, w2, cs, 0, A.Addr(rs, 0, 1n, G.At.ground()), hm, fi, r2, g2, al, Ie.misses(To.Words(m, o0, o1, wt, ph), 1n, G.At.ground(), rs, 0, fi, {==}, free(m, two, a, o0, o1, wt, ph, m24)))
  ran(v0, b0, two, a, m, g, xs, fc, rv, rp, sp, o0, o1, wt, ph, gr, cs, w2, m1, m24, r2, fi, al, ri, calms(lt, ws, r, ca), g2, e, t1, t2, t1)

def zero.in(+two: Nat, +cs: Mm.Buffers, +gr: U32, h: Ho.Rich(two, cs, gr)) -> {Me.Read(cs, 2, 0) == Some{0} : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{+z, _}}:
      z

def lives.of(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +a: Nat, +m: Nat, +g: Nat, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +o0: U32, +o1: U32, +wt: A.Val, +ph: A.Val, +gr: U32, +sa: U32, +v: Mm.Buffers, +vw: S.View.of(cs, 0n, two, v), +sm: Sw.Small(two), +m1: Gc.Le(1n, m), +m24: Gc.Le(m, 24n), +r: L.Room(ws), +hs: S.Control.is(cs, G.Reg.start(), sa), +nz: {U32.is_ne(sa, 0) == True{} : Bool}, +fi: A.Areas.fine(To.Areas(Ln.Halves(two), a)), +al: V.All(To.Words(m, o0, o1, wt, ph), To.Areas(Ln.Halves(two), a), 0, cs), +ri: Ho.Rich(two, cs, gr),
    +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(Dt.Last(), 0, ws, cs) : End()}, h: Three(two, a, m, g, b, fc, rv, rp, sp, ws)) -> Lives(v0, b0, two):
  match h:
    case Tuple{+ca, Tuple{+ak, +ga}}:
      topped(v0, b0, ws, cs, two, a, m, g, b, Sn(v, two), fc, rv, rp, sp, o0, o1, wt, ph, gr, sm, m1, m24, r, fi, al, ri, ca, ga,
        Equal.trans(End(), T.Code(Dt.Rest(), 0, v0, b0), T.Code(Dt.Last(), 0, ws, cs), T.Code(G.Top(), 0, L.Puts(Lates(Late(v, two, fc, rv)), ws), cs), e, last(two, b, fc, rv, sa, ws, cs, v, sm, vw, r, nz, hs, zero.in(two, cs, gr, ri), ak)))

# LEMMA. ws, cs: behind the last part of Work.start. m: the entries
def lives(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +m: Nat, +g: Nat, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +gr: U32, +sm: Sw.Small(two), +m1: Gc.Le(1n, m), +m24: Gc.Le(m, 24n), +r: L.Room(ws), +ri: Ho.Rich(two, cs, gr), +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(Dt.Last(), 0, ws, cs) : End()}, +h: L.Has.all(Kn(two, m, g, b, fc, rv, rp, sp), ws), vw: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 0n, two, v)), rd: Ao.Reads(m, two, cs)) -> Lives(v0, b0, two):
  match vw rd:
    case Tuple{+v, +w} Tuple{+sa, Tuple{+a, Tuple{+o0, Tuple{+o1, Tuple{+wt, Tuple{+ph, Tuple{+hs, Tuple{+nz, Tuple{+fi, +al}}}}}}}}}:
      lives.of(v0, b0, ws, cs, two, a, m, g, b, fc, rv, rp, sp, o0, o1, wt, A.Num{ph}, gr, sa, v, w, sm, m1, m24, r, hs, nz, fi, al, ri, e, three(two, a, m, g, b, fc, rv, rp, sp, ws, h))

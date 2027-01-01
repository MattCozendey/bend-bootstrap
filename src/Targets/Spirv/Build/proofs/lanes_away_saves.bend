# What the first lane saves before it decides
# ===========================================
#
# Kept.code of ./lanes_lane.bend puts the variables of the entries into the links 20 to 22, 44, 45 and the one of the results. So these links say what the variables say, whatever was there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_asks.bend as Aq
import ./lanes_away_loaded.bend as Ad
import ./lanes_away_words.bend as Aw
import ./lanes_call_knows.bend as Ck
import ./lanes_first_vars.bend as Fv
import ./lanes_first_words.bend as Fw
import ./lanes_lane.bend as La
import ./lanes_lane_sets.bend as Ls
import ./lanes_left_given.bend as Lg
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_open_now.bend as On
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# the variables that it reads
def Facts(+m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{0}}, V.Fact{G.Ent(), A.Num{m}}, V.Fact{G.Join(), A.Num{jo}}, V.Fact{G.Spec(), A.Num{se}}, V.Fact{G.Ready(), A.Num{rd}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ripe(), A.Num{rp}}]

def Cells(+m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> V.Cells():
  [V.Cell{1n, 20, A.Num{m}}, V.Cell{1n, 21, A.Num{jo}}, V.Cell{1n, 22, A.Num{se}}, V.Cell{1n, G.At.ready(), A.Num{rd}}, V.Cell{1n, 44, A.Num{fc}}, V.Cell{1n, 45, A.Num{rp}}]

def facts(+two: Nat, +vs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, o: L.Has.all(Fv.Own(two), vs), h: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs)) -> L.Has.all(V.Un(Facts(U32.from_nat(m), jo, se, rd, fc, rp), Y.Areas(two)), vs):
  match o h:
    case Tuple{_, Tuple{+b, Tuple{_, Tuple{+c, _}}}} Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}}:
      (Ck.rel.sum(vs, two, c), (b, (h0, (h1, (h2, (h3, (h4, (h5, Unit{}))))))))

def Same(+two: Nat, +us: Mm.Buffers, +m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> Data:
  Gc.And(Gc.And(S.Link.is(us, two, 20, m), Gc.And(S.Link.is(us, two, 21, jo), S.Link.is(us, two, 22, se))), Gc.And(S.Link.is(us, two, G.At.ready(), rd), Gc.And(S.Link.is(us, two, 44, fc), S.Link.is(us, two, 45, rp))))

def started(+two: Nat, +ds: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Aw.Two(), Fw.Spot.link{q}) == True{} : Bool}, h: S.Link.is(ds, two, q, x)) -> S.Link.is(N.Started(two, ds), two, q, x):
  Equal.trans(Maybe<&2, U32>, S.Link(N.Started(two, ds), two, q), S.Link(ds, two, q), Some{x}, Fw.same(Aw.Two(), Fw.Spot.link{q}, two, 0, ds, N.Started(two, ds), sm, m, Aw.start.of(two, ds, N.Started(two, ds), On.wrote(two, ds))), h)

def links(+two: Nat, +ds: Mm.Buffers, +m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, h: V.All(Cells(m, jo, se, rd, fc, rp), Y.Areas(two), 0, ds)) -> Same(two, ds, m, jo, se, rd, fc, rp):
  match h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}}:
      ((Aq.back(ds, two, 20, m, h0), (Aq.back(ds, two, 21, jo, h1), Aq.back(ds, two, 22, se, h2))), (Aq.back(ds, two, G.At.ready(), rd, h3), (Aq.back(ds, two, 44, fc, h4), Aq.back(ds, two, 45, rp, h5))))

def starts(+two: Nat, +ds: Mm.Buffers, +m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +sm: Sw.Small(two), h: Same(two, ds, m, jo, se, rd, fc, rp)) -> Same(two, N.Started(two, ds), m, jo, se, rd, fc, rp):
  match h:
    case Tuple{Tuple{+h0, Tuple{+h1, +h2}}, Tuple{+h3, Tuple{+h4, +h5}}}:
      ((started(two, ds, 20, m, sm, {==}, h0), (started(two, ds, 21, jo, sm, {==}, h1), started(two, ds, 22, se, sm, {==}, h2))), (started(two, ds, G.At.ready(), rd, sm, {==}, h3), (started(two, ds, 44, fc, sm, {==}, h4), started(two, ds, 45, rp, sm, {==}, h5))))

# the run of Kept.code, from any links
def ran(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +r: L.Room(vs), +sm: Sw.Small(two), +fa: L.Has.all(V.Un(Facts(U32.from_nat(m), jo, se, rd, fc, rp), Y.Areas(two)), vs), +ba: Bt.Vars.has(vs, G.Base(), 0), +al: V.All(Cells(x0, x1, x2, x3, x4, x5), Y.Areas(two), 0, bs)) ->
    R.Ends(R.Run(La.Kept.code(), 0, Nil{}, vs, bs, Y.Areas(two)), R.State{Nil{}, Cells(U32.from_nat(m), jo, se, rd, fc, rp)}, vs, Facts(U32.from_nat(m), jo, se, rd, fc, rp), bs, Y.Areas(two), 0, 9, 0):
  R.go(La.Kept.code(), 0, Nil{}, vs, Facts(U32.from_nat(m), jo, se, rd, fc, rp), Cells(x0, x1, x2, x3, x4, x5), bs, R.State{Nil{}, Cells(U32.from_nat(m), jo, se, rd, fc, rp)}, Y.Areas(two), 0, 9, 0, r, Ln.fine(two, sm), (fa, ({==}, (ba, al))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), {==})

def read(+e: End(), +two: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +fs: V.Facts(), +m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +run: {e == Some{Me.St{ws, ds}} : End()}, h: R.Ends(e, R.State{Nil{}, Cells(m, jo, se, rd, fc, rp)}, vs, fs, bs, Y.Areas(two), 0, 9, 0)) -> Same(two, ds, m, jo, se, rd, fc, rp):
  match h:
    case Tuple{+cs, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +al}}}, _}}}:
      %Equal.cong(Me.St, Mm.Buffers, z => C.St.bs(z), Me.St{vs, cs}, Me.St{ws, ds}, K.some.inj(Me.St, Me.St{vs, cs}, Me.St{ws, ds}, Equal.trans(End(), Some{Me.St{vs, cs}}, e, Some{Me.St{ws, ds}}, Equal.sym(End(), e, Some{Me.St{vs, cs}}, go), run))) : Same(two, _, m, jo, se, rd, fc, rp)
      links(two, cs, m, jo, se, rd, fc, rp, al)

def saves.of(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +r: L.Room(vs), +sm: Sw.Small(two), +fa: L.Has.all(V.Un(Facts(U32.from_nat(m), jo, se, rd, fc, rp), Y.Areas(two)), vs), +ba: Bt.Vars.has(vs, G.Base(), 0), +run: {La.Does(La.Kept.code(), 0, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : End()},
    a: Lg.Known(two, bs, 20), b: Lg.Known(two, bs, 21), c: Lg.Known(two, bs, 22), d: Lg.Known(two, bs, G.At.ready()), e: Lg.Known(two, bs, 44), f: Lg.Known(two, bs, 45)) -> Same(two, N.Started(two, ds), U32.from_nat(m), jo, se, rd, fc, rp):
  match a b c d e f:
    case Tuple{+x0, +l0} Tuple{+x1, +l1} Tuple{+x2, +l2} Tuple{+x3, +l3} Tuple{+x4, +l4} Tuple{+x5, +l5}:
      starts(two, ds, U32.from_nat(m), jo, se, rd, fc, rp, sm, read(La.Does(La.Kept.code(), 0, Me.St{vs, bs}), two, vs, bs, ws, ds, Facts(U32.from_nat(m), jo, se, rd, fc, rp), U32.from_nat(m), jo, se, rd, fc, rp, run,
        ran(two, vs, bs, m, jo, se, rd, fc, rp, x0, x1, x2, x3, x4, x5, r, sm, fa, ba, (Ad.link(two, bs, 20, x0, l0, {==}), (Ad.link(two, bs, 21, x1, l1, {==}), (Ad.link(two, bs, 22, x2, l2, {==}), (Ad.link(two, bs, G.At.ready(), x3, l3, {==}), (Ad.link(two, bs, 44, x4, l4, {==}), (Ad.link(two, bs, 45, x5, l5, {==}), Unit{})))))))))

def base(+two: Nat, +vs: Xs(), h: L.Has.all(Fv.Own(two), vs)) -> Bt.Vars.has(vs, G.Base(), 0):
  match h:
    case Tuple{_, Tuple{+b, _}}:
      b

# LEMMA
def saves(+two: Nat, +w: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +gv: Lg.Given(two, w, bs), +r: L.Room(vs), +sm: Sw.Small(two), +ow: L.Has.all(Fv.Own(two), vs), +lo: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), +run: {La.Does(La.Kept.code(), 0, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : End()}) -> Same(two, N.Started(two, ds), U32.from_nat(m), jo, se, rd, fc, rp):
  saves.of(two, vs, bs, ws, ds, m, jo, se, rd, fc, rp, r, sm, facts(two, vs, m, jo, se, rd, fc, rp, ow, lo), base(two, vs, ow), run, Lg.link(two, w, bs, 20n, 20, {==}, {==}, gv), Lg.link(two, w, bs, 21n, 21, {==}, {==}, gv), Lg.link(two, w, bs, 22n, 22, {==}, {==}, gv), Lg.link(two, w, bs, U32.to_nat(G.At.ready()), G.At.ready(), {==}, {==}, gv), Lg.link(two, w, bs, 44n, 44, {==}, {==}, gv), Lg.link(two, w, bs, 45n, 45, {==}, {==}, gv))

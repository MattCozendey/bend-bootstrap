# The first lane away at the work of an offer, when it goes back to its place
# ===========================================================================
#
# Case 9 of handover/away/table.txt: somebody needs the work, and the lane wishes a stop. Park.look runs behind the last part of Work.start, and the lane always goes back. From At of work_away_pass.bend: its first two parts say how the last
# part runs, and the look follows with the whole memory (looked of ./lanes_away_ends.bend).

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away.bend as Aw
import ../../Machine/proofs/work_away_end.bend as Ae
import ../../Machine/proofs/work_away_left.bend as Lf
import ../../Machine/proofs/work_away_pass.bend as Ap
import ../../Machine/proofs/work_away_record.bend as Wr
import ../../Machine/proofs/work_over.bend as Wo
import ../../Machine/proofs/work_over_text.bend as P
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/work_start_text.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_ends.bend as En
import ./lanes_away_middle.bend as Am
import ./lanes_away_over.bend as Av
import ./lanes_away_rests.bend as Ar
import ./lanes_away_wants.bend as Wn
import ./lanes_lane.bend as La
import ./lanes_links.bend as Ln
import ./lanes_owner_start.bend as Lo
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# the run of the last part, with the work needed
# ----------------------------------------------

def Keep() -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{G.Base(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Late.var(), 0}, L.Known{G.Mode(), G.Mode.many()}]

def keep.aged(+two: Nat, +b: Bool, +p: U32, +k: Nat, +g: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +us: Xs(), h: Am.Aged(two, b, p, k, g, 0, ea, rv, q, fr, pc, us)) -> L.Has.all(Keep(), us):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{+bb, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+lt, Tuple{_, Tuple{+fa, Tuple{+go, Tuple{+ag, _}}}}}}}}}}}}, Tuple{+sg, Tuple{_, Tuple{+mo, _}}}}}:
      (sg, (bb, (fa, (go, (ag, (lt, (mo, Unit{})))))))

def keep.of(+two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +us: Xs(), h: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> L.Has.all(Keep(), us):
  keep.aged(two, b, p, k, k, ea, rv, q, fr, pc, us, h)

def keep.runs(o: Bool, +e: {o == False{} : Bool}, +links: Nat, +own: Nat, +us: Xs(), +r: L.Room(us), +h: L.Has.all(Keep(), us)) -> L.Has.all(Keep(), L.Puts(V.Un(P.Sets(o), P.Areas(links, own)), us)):
  match o e:
    case True{} e:
      K.ft(L.Has.all(Keep(), L.Puts(V.Un(P.Sets(True{}), P.Areas(links, own)), us)), e)
    case False{} _:
      L.keep(Keep(), V.Un(P.Sets(False{}), P.Areas(links, own)), [Ma.Run()], us, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def stage(+ws: Xs(), h: L.Has.all(Keep(), ws)) -> Gc.And(Bt.Vars.has(ws, G.Stage(), 0), Bt.Vars.has(ws, G.Base(), 0)):
  match h:
    case Tuple{+s, Tuple{+b, _}}:
      (s, b)

def rest(+ea: U32, +ws: Xs(), h: L.Has.all(Keep(), ws)) -> L.Has.all(Av.Keep(ea), ws):
  match h:
    case Tuple{_, Tuple{_, +a}}:
      a

# the facts of the look
def sees(o: Bool, +e: {o == False{} : Bool}, +b: Bool, +p: U32, +links: Nat, +own: Nat, +rec: Nat, +us: Xs(), +r: L.Room(us), +h: L.Has.all(Aw.Facts(0, b, p, True{}, links, rec), us)) -> L.Has.all(V.Un(Lk.Facts(0, b, 1), Lk.Areas(links, rec)), L.Puts(V.Un(P.Sets(o), P.Areas(links, own)), us)):
  match o e:
    case True{} e:
      K.ft(L.Has.all(V.Un(Lk.Facts(0, b, 1), Lk.Areas(links, rec)), L.Puts(V.Un(P.Sets(True{}), P.Areas(links, own)), us)), e)
    case False{} _:
      L.keep(V.Un(Lk.Facts(0, b, 1), Lk.Areas(links, rec)), V.Un(P.Sets(False{}), P.Areas(links, own)), [Ma.Run()], us, r, {==}, {==}, Aw.facts.look(0, b, p, True{}, links, rec, us, h), ({==}, ({==}, ({==}, ({==}, Unit{})))))

def asks(o: Bool, +e: {o == False{} : Bool}, +p: U32, +pz: {U32.is_ne(p, 0) == True{} : Bool}) -> {U32.is_ne(P.Look.after(o, p, 0, 1), 0) == True{} : Bool}:
  match o e:
    case True{} e:
      K.ft({U32.is_ne(P.Look.after(True{}, p, 0, 1), 0) == True{} : Bool}, e)
    case False{} _:
      Aw.goes(False{}, p, True{}, pz)

# The look, with a wish
# ---------------------

def last(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +fi: A.Areas.fine(Lk.Areas(links, rec)), +r: L.Room(ws), +hb: Bt.Vars.has(ws, G.Base(), 0), +hs: Bt.Vars.has(ws, G.Stage(), 0), +aw: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), 0, cs), +rg: {Me.Read(cs, 0, Ae.Reg(0)) == Some{sa} : Maybe<&2, U32>},
    +e: {T.Code(G.Work.start(), 0, v0, b0) == T.Code(G.Park.look(), 0, ws, cs) : End()}, h: En.Looked(ws, cs, links, rec, b, x, 1, idle, solo, parked)) -> Hp.Ex(Mm.Buffers, ds => En.Ends(v0, b0, ws, cs, links, rec, b, x, 1, idle, solo, parked, ds)):
  match h:
    case Tuple{+ds, Tuple{+run, Tuple{+o, +al}}}:
      +go = Ae.Go(x, 1, idle)
      +t = Lk.Tired(1, U32.add(idle, 1))
      +rs = Lk.Areas(links, rec)
      +ys = En.Vars(x, 1, idle, rs, ws)
      +ld = {Ae.lands(go, ws, rs, t, r, hs, Ae.may.wish(ws, x, idle)) : Ae.Lands(go, ys)}
      +mi = {En.miss(links, rec, b, x, idle, solo, parked, Ae.missed(b, x, idle, solo, parked, links, rec, 0, cs, fi, aw)) : R.Miss(En.Two(), rs, 0, 0, Ae.Reg(0))}
      +reg = {Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Ae.Reg(0)), Me.Read(cs, 0, Ae.Reg(0)), Some{sa}, Wn.kept.read(cs, ds, 0, Ae.Reg(0), Nr.one.kept(rs, 0, En.Two(), cs, ds, fi, 0, Ae.Reg(0), mi, o)), rg) : {Me.Read(ds, 0, Ae.Reg(0)) == Some{sa} : Maybe<&2, U32>}}
      (ds, (Equal.trans(End(), T.Code(Dt.Rest(), 0, v0, b0), T.Code(Dt.Last(), 0, ys, ds), Some{Me.St{ys, ds}}, Equal.cong(End(), End(), m => T.Goes(m, Dt.Last(), 0), T.Code(G.Work.start(), 0, v0, b0), Some{Me.St{ys, ds}}, Equal.trans(End(), T.Code(G.Work.start(), 0, v0, b0), T.Code(G.Park.look(), 0, ws, cs), Some{Me.St{ys, ds}}, e, run)), Ae.over(go, 0, ys, ds, 0, sa, ld, En.base(go, t, links, rec, ws, r, hb), reg)), (ld, (o, al))))

# what Wants asks of the memory
# -----------------------------

def Rich(+two: Nat, +cs: Mm.Buffers, +gr: U32) -> Data:
  Gc.And(S.Link.is(cs, two, G.At.ground(), gr), Wn.Has(cs, gr))

def free(b: Bool, +two: Nat, +own: Nat, +y: U32) -> {Ie.Free(P.Words(b, y, 1), 1n, G.At.ground(), P.Areas(Ar.Half(two), own)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ground(+two: Nat, +own: Nat, +ds: Mm.Buffers, +cs: Mm.Buffers, +gr: U32, +e: {Me.Read(cs, 0, A.Addr(Ar.Rs(two, own), 0, 1n, G.At.ground())) == Me.Read(ds, 0, A.Addr(Ar.Rs(two, own), 0, 1n, G.At.ground())) : Maybe<&2, U32>}, h: V.Holds(1n, G.At.ground(), gr, Ar.Rs(two, own), 0, ds)) -> S.Link.is(cs, two, G.At.ground(), gr):
  match h:
    case Tuple{+a, +g3}:
      +j = A.Addr(Ar.Rs(two, own), 0, 1n, G.At.ground())
      Wn.back(cs, two, own, G.At.ground(), gr, {==}, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(ds, 0, j), Some{gr}, e, a), g3))

def rich.runs(+two: Nat, +own: Nat, +b: Bool, +y: U32, +p: U32, +q: Bool, +us: Xs(), +ds: Mm.Buffers, +cs: Mm.Buffers, +gr: U32, +sm: Sw.Small(two), +fo: A.Areas.fine(P.Areas(Ar.Half(two), own)), +r: L.Room(us), +ha: L.Has.all(V.Un(P.Facts(0, b, p, 0, Me.Bit(q)), P.Areas(Ar.Half(two), own)), us), +ao: V.All(P.Words(b, y, 1), P.Areas(Ar.Half(two), own), 0, ds), +run: Aw.Ran(us, ds, cs, Ar.Half(two), own, y, 0), h: Rich(two, ds, gr)) -> Rich(two, cs, gr):
  match h:
    case Tuple{+l, Tuple{+z, +nz}}:
      +rs = P.Areas(Ar.Half(two), own)
      +j = A.Addr(rs, 0, 1n, G.At.ground())
      +kg = {Wn.kept.read(ds, cs, 0, j, Aw.stays(us, ds, cs, Ar.Half(two), own, 0, 0, b, y, p, Me.Bit(q), 0, j, fo, r, ha, ao, run, Ie.misses(P.Words(b, y, 1), 1n, G.At.ground(), rs, 0, fo, {==}, free(b, two, own, y)))) : {Me.Read(cs, 0, j) == Me.Read(ds, 0, j) : Maybe<&2, U32>}}
      (ground(two, own, ds, cs, gr, kg, Ar.link(ds, two, own, G.At.ground(), gr, l, {==})),
        (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 0), Me.Read(ds, 2, 0), Some{0}, Wn.kept.read(ds, cs, 2, 0, Aw.stays(us, ds, cs, Ar.Half(two), own, 0, 0, b, y, p, Me.Bit(q), 2, 0, fo, r, ha, ao, run, ({==}, ({==}, ({==}, Unit{}))))), z), nz))

def rich.look(+two: Nat, +id: Nat, +gr: U32, +ys: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: A.Areas.fine(Ar.Rs(two, id)), +o: Wn.One(two, id, cs, ds), +mo: Bt.Vars.has(ys, G.Mode(), G.Mode.many()), h: Rich(two, cs, gr)) -> La.Wants(0n, two, Me.St{ys, ds}):
  match h:
    case Tuple{+l, Tuple{+z, +nz}}:
      (Inr{mo}, (Inr{(gr, (Wn.link(two, id, G.At.ground(), gr, cs, ds, fi, {==}, {==}, {==}, o, l), nz))},
        (Inl{Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(cs, 2, 0), Some{0}, Wn.memory(two, id, 2, 0, cs, ds, fi, ({==}, ({==}, Unit{})), o), z)}, Inl{mo})))

# The way home
# ------------

# what there is at the end: the run from v0 and b0 on
def Comes(+v0: Xs(), +b0: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, ds => Gc.And({T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, ds}} : End()}, Gc.And(L.Has.all(Av.Rows(), ys), Gc.And(Bt.Vars.has(ys, G.Late.var(), 0), Gc.And(La.Wants(0n, two, Me.St{ys, ds}), Bt.Vars.has(ys, G.CH(), 0)))))))

def comes.of(go: Bool, +e: {go == True{} : Bool}, +two: Nat, +v0: Xs(), +b0: Mm.Buffers, +ys: Xs(), +ds: Mm.Buffers, +run: {T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, ds}} : End()}, +wa: La.Wants(0n, two, Me.St{ys, ds}), h: Ae.Lands(go, ys), k: L.Has.all(Av.Keep(0), ys)) -> Comes(v0, b0, two):
  match go e h k:
    case True{} _ Tuple{+st, Tuple{+ch, +rn}} Tuple{+fa, Tuple{+gs, Tuple{+ag, Tuple{+lt, _}}}}:
      (ys, (ds, (run, ((st, (rn, (fa, (gs, (ag, Unit{}))))), (lt, (wa, ch))))))
    case False{} e _ _:
      K.ff(Comes(v0, b0, two), e)

def comes(+two: Nat, +id: Nat, +v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +b: Bool, +x: U32, +idle: U32, +solo: U32, +pk: U32, +gr: U32, +fi: A.Areas.fine(Ar.Rs(two, id)), +r: L.Room(ws), +kp: L.Has.all(Keep(), ws), +ri: Rich(two, cs, gr), h: Hp.Ex(Mm.Buffers, ds => En.Ends(v0, b0, ws, cs, Ar.Half(two), id, b, x, 1, idle, solo, pk, ds))) -> Comes(v0, b0, two):
  match h:
    case Tuple{+ds, Tuple{+run, Tuple{+ld, Tuple{+o, _}}}}:
      +ys = {En.Vars(x, 1, idle, Ar.Rs(two, id), ws) : Xs()}
      +ks = {Av.keep.sets(Ae.Go(x, 1, idle), 0, Lk.Tired(1, U32.add(idle, 1)), Ar.Half(two), id, ws, r, rest(0, ws, kp)) : L.Has.all(Av.Keep(0), ys)}
      comes.of(Ae.Go(x, 1, idle), Ae.wishes(x, idle), two, v0, b0, ys, ds, run, rich.look(two, id, gr, ys, cs, ds, fi, o, Av.mode(0, ys, ks), ri), ld, ks)

def homes.at(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +p: U32, +own: Nat, +id: Nat, +x: U32, +idle: U32, +solo: U32, +y: U32, +sa: U32, +gr: U32, +sm: Sw.Small(two), +ny: {U32.is_ne(y, 0) == False{} : Bool}, +e0: {T.Code(G.Work.start(), 0, v0, b0) == T.Code(P.Part(), 0, us, ds) : End()}, +pz: {U32.is_ne(p, 0) == True{} : Bool}, +fo: A.Areas.fine(P.Areas(Ar.Half(two), own)), +fr: A.Areas.fine(Lk.Areas(Ar.Half(two), id)), +ki: Wr.Kin(Ar.Half(two), own, id), +r: L.Room(us), +kp: L.Has.all(Keep(), us), +ha: L.Has.all(Aw.Facts(0, b, p, True{}, Ar.Half(two), id), us),
    +ao: V.All(P.Words(b, y, 1), P.Areas(Ar.Half(two), own), 0, ds), +al: V.All(Lk.Words(b, x, idle, solo, p), Lk.Areas(Ar.Half(two), id), 0, ds), +rg: {Me.Read(ds, 0, Ae.Reg(0)) == Some{sa} : Maybe<&2, U32>}, +ri: Rich(two, ds, gr), h: Ap.At(0, v0, b0, us, ds, Ar.Half(two), own, id, 0, b, y, p, True{}, x, idle, solo, p)) -> Comes(v0, b0, two):
  match h:
    case Tuple{+cs, Tuple{+run, Tuple{+su, Tuple{+kt, _}}}}:
      +links = Ar.Half(two)
      +ws = {Ap.Runs(us, y, links, own) : Xs()}
      +r1 = {L.room.puts(Aw.Sets(y, links, own), us, r) : L.Room(ws)}
      +k1 = {keep.runs(U32.is_ne(y, 0), ny, links, own, us, r, kp) : L.Has.all(Keep(), ws)}
      +sb = {stage(ws, k1) : Gc.And(Bt.Vars.has(ws, G.Stage(), 0), Bt.Vars.has(ws, G.Base(), 0))}
      +a1 = {Wr.words(us, ds, cs, links, own, id, 0, 0, b, y, p, 1, x, idle, solo, p, fr, ki, r, ha, ao, run, al) : V.All(Lk.Words(b, x, idle, solo, p), Lk.Areas(links, id), 0, cs)}
      +look = P.Look.after(U32.is_ne(y, 0), p, 0, 1)
      +e1 = {Wo.next(us, ds, cs, links, own, 0, 0, b, y, p, 0, 1, fo, r, run, su) : {T.Code(P.Part(), 0, us, ds) == T.Code(P.Next(look), 0, ws, cs) : End()}}
      +e2 = {En.next(look, ws, cs, asks(U32.is_ne(y, 0), ny, p, pz)) : {T.Code(P.Next(look), 0, ws, cs) == T.Code(G.Park.look(), 0, ws, cs) : End()}}
      comes(two, id, v0, b0, ws, cs, b, x, idle, solo, p, gr, fr, r1, k1, rich.runs(two, own, b, y, p, True{}, us, ds, cs, gr, sm, fo, r, ha, ao, run, ri),
        last(v0, b0, ws, cs, links, id, b, x, idle, solo, p, sa, fr, r1, K.p2.snd(Bt.Vars.has(ws, G.Stage(), 0), Bt.Vars.has(ws, G.Base(), 0), sb), K.p2.fst(Bt.Vars.has(ws, G.Stage(), 0), Bt.Vars.has(ws, G.Base(), 0), sb), a1,
          Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ae.Reg(0)), Me.Read(ds, 0, Ae.Reg(0)), Some{sa}, Wn.kept.read(ds, cs, 0, Ae.Reg(0), kt), rg),
          Equal.trans(End(), T.Code(G.Work.start(), 0, v0, b0), T.Code(P.Part(), 0, us, ds), T.Code(G.Park.look(), 0, ws, cs), e0, Equal.trans(End(), T.Code(P.Part(), 0, us, ds), T.Code(P.Next(look), 0, ws, cs), T.Code(G.Park.look(), 0, ws, cs), e1, e2)),
          En.looked(ws, cs, links, id, b, x, 1, idle, solo, p, fr, r1, sees(U32.is_ne(y, 0), ny, b, p, links, own, id, us, r, ha), a1)))

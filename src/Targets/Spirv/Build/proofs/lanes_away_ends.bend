# The first lane away without work: the end of its pass, with each other word of the memory
# =========================================================================================
#
# As `rests` of ./lanes_away_rests.bend, and the look at the place writes two words only: how often it looked, and whether nobody else works.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/park_look.bend as Pk
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away.bend as Aw
import ../../Machine/proofs/work_away_end.bend as Ae
import ../../Machine/proofs/work_away_pass.bend as Ap
import ../../Machine/proofs/work_over.bend as Wo
import ../../Machine/proofs/work_over_text.bend as Po
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/work_start_text.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_look.bend as Al
import ./lanes_away_middle.bend as Am
import ./lanes_away_rests.bend as Ar
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# the words that it writes
def Two() -> V.Cells():
  [V.Cell{1n, G.At.idle(), A.Num{0}}, V.Cell{1n, G.At.solo(), A.Num{0}}]

# the look
# --------

# the words after it, and the variables
def Words(+b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32) -> V.Cells():
  Lk.Words(b, x, U32.add(idle, 1), Bool.pick(U32, Ae.Go(x, wish, idle), Lk.Alone(x, Lk.Tired(wish, U32.add(idle, 1))), solo), parked)

def Vars(+x: U32, +wish: U32, +idle: U32, +rs: A.Areas(), +ws: Xs()) -> Xs():
  L.Puts(V.Un(Lk.Sets(Ae.Go(x, wish, idle), Lk.Tired(wish, U32.add(idle, 1))), rs), ws)

def Looked(+ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32) -> Data:
  Hp.Ex(Mm.Buffers, ds => Gc.And({T.Code(G.Park.look(), 0, ws, cs) == Some{Me.St{Vars(x, wish, idle, Lk.Areas(links, rec), ws), ds}} : End()}, Gc.And(Nr.One(Lk.Areas(links, rec), 0, Two(), cs, ds), V.All(Words(b, x, wish, idle, solo, parked), Lk.Areas(links, rec), 0, ds))))

def looked.of(+ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32,
    h: Nr.Runs(G.Park.look(), Ma.End(), 0, Lk.Sets(Ae.Go(x, wish, idle), Lk.Tired(wish, U32.add(idle, 1))), ws, Words(b, x, wish, idle, solo, parked), Lk.Areas(links, rec), 0, Two(), cs)) -> Looked(ws, cs, links, rec, b, x, wish, idle, solo, parked):
  match h:
    case Tuple{+ds, Tuple{+o, Tuple{+run, Tuple{_, +al}}}}:
      (ds, (run, (o, al)))

def looked(+ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32, +fi: A.Areas.fine(Lk.Areas(links, rec)), +r: L.Room(ws), +ha: L.Has.all(V.Un(Lk.Facts(0, b, wish), Lk.Areas(links, rec)), ws), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), 0, cs)) -> Looked(ws, cs, links, rec, b, x, wish, idle, solo, parked):
  looked.of(ws, cs, links, rec, b, x, wish, idle, solo, parked, Nr.runs(G.Park.look(), Ma.End(), 0, Lk.Sets(Ae.Go(x, wish, idle), Lk.Tired(wish, U32.add(idle, 1))), ws, Lk.Facts(0, b, wish), Lk.Words(b, x, idle, solo, parked), Words(b, x, wish, idle, solo, parked), Lk.Areas(links, rec), 0, Two(), cs, r, fi,
    (ha, ({==}, (V.known(Lk.Facts(0, b, wish), ws, G.Base(), A.Num{0}, Lk.Areas(links, rec), ha, {==}), al))), {==}, {==}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))))), Pk.goes(b, 0, links, rec, x, wish, idle, solo, parked)))

# the pass
# --------

def next(+v: U32, +ws: Xs(), +cs: Mm.Buffers, +hv: {U32.is_ne(v, 0) == True{} : Bool}) -> {T.Code(Po.Next(v), 0, ws, cs) == T.Code(G.Park.look(), 0, ws, cs) : End()}:
  %Equal.sym(Bool, U32.is_ne(v, 0), True{}, hv) : {T.Code(Bool.pick(Sh.Code, _, G.Park.look(), Ma.End()), 0, ws, cs) == T.Code(G.Park.look(), 0, ws, cs) : End()}
  {==}

# THE END OF THE PASS. ws: the variables at the second half of Work.start, Run put to 0
def Ends(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32, +ds: Mm.Buffers) -> Data:
  +ys = Vars(x, wish, idle, Lk.Areas(links, rec), ws)
  Gc.And({T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, ds}} : End()}, Gc.And(Ae.Lands(Ae.Go(x, wish, idle), ys), Gc.And(Nr.One(Lk.Areas(links, rec), 0, Two(), cs, ds), V.All(Words(b, x, wish, idle, solo, parked), Lk.Areas(links, rec), 0, ds))))

def kept.read(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, h: C.Kept(bs, cs, b, j)) -> {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{+a, _}:
      a

def base(go: Bool, +t: U32, +links: Nat, +rec: Nat, +ws: Xs(), +r: L.Room(ws), +h: Bt.Vars.has(ws, G.Base(), 0)) -> Bt.Vars.has(L.Puts(V.Un(Lk.Sets(go, t), Lk.Areas(links, rec)), ws), G.Base(), 0):
  match go:
    case True{}:
      L.knows(V.Un(Lk.Sets(True{}, t), Lk.Areas(links, rec)), ws, G.Base(), 0, r, {==}, h)
    case False{}:
      L.knows(V.Un(Lk.Sets(False{}, t), Lk.Areas(links, rec)), ws, G.Base(), 0, r, {==}, h)

# its two words are none of the start of the room
def miss(+links: Nat, +rec: Nat, +b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, h: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), 0, 0, Ae.Reg(0))) -> R.Miss(Two(), Lk.Areas(links, rec), 0, 0, Ae.Reg(0)):
  match h:
    case Tuple{_, Tuple{+a, Tuple{+c, _}}}:
      (a, (c, Unit{}))

def last(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +fi: A.Areas.fine(Lk.Areas(links, rec)), +r: L.Room(ws), +hb: Bt.Vars.has(ws, G.Base(), 0), +hs: Bt.Vars.has(ws, G.Stage(), 0), +hr: Bt.Vars.has(ws, Ma.Run(), 0), +aw: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), 0, cs), +rg: {Me.Read(cs, 0, Ae.Reg(0)) == Some{sa} : Maybe<&2, U32>},
    +e: {T.Code(G.Work.start(), 0, v0, b0) == T.Code(G.Park.look(), 0, ws, cs) : End()}, h: Looked(ws, cs, links, rec, b, x, wish, idle, solo, parked)) -> Hp.Ex(Mm.Buffers, ds => Ends(v0, b0, ws, cs, links, rec, b, x, wish, idle, solo, parked, ds)):
  match h:
    case Tuple{+ds, Tuple{+run, Tuple{+o, +al}}}:
      +go = Ae.Go(x, wish, idle)
      +t = Lk.Tired(wish, U32.add(idle, 1))
      +rs = Lk.Areas(links, rec)
      +ys = Vars(x, wish, idle, rs, ws)
      +ld = {Ae.lands(go, ws, rs, t, r, hs, Ae.may.rest(go, ws, hr)) : Ae.Lands(go, ys)}
      +mi = {miss(links, rec, b, x, idle, solo, parked, Ae.missed(b, x, idle, solo, parked, links, rec, 0, cs, fi, aw)) : R.Miss(Two(), rs, 0, 0, Ae.Reg(0))}
      +reg = {Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Ae.Reg(0)), Me.Read(cs, 0, Ae.Reg(0)), Some{sa}, kept.read(cs, ds, 0, Ae.Reg(0), Nr.one.kept(rs, 0, Two(), cs, ds, fi, 0, Ae.Reg(0), mi, o)), rg) : {Me.Read(ds, 0, Ae.Reg(0)) == Some{sa} : Maybe<&2, U32>}}
      (ds, (Equal.trans(End(), T.Code(Dt.Rest(), 0, v0, b0), T.Code(Dt.Last(), 0, ys, ds), Some{Me.St{ys, ds}}, Equal.cong(End(), End(), m => T.Goes(m, Dt.Last(), 0), T.Code(G.Work.start(), 0, v0, b0), Some{Me.St{ys, ds}}, Equal.trans(End(), T.Code(G.Work.start(), 0, v0, b0), T.Code(G.Park.look(), 0, ws, cs), Some{Me.St{ys, ds}}, e, run)), Ae.over(go, 0, ys, ds, 0, sa, ld, base(go, t, links, rec, ws, r, hb), reg)), (ld, (o, al))))

# LEMMA. Of a lane that has no work, as `rests`
def ends(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +d: U32, +sa: U32, +id: Nat, +x: U32, +idle: U32, +solo: U32, +sm: Sw.Small(two), +e0: Ap.Seconds(0, v0, b0, ws, cs), +d1: {U32.is_eq(d, 1) == False{} : Bool}, +d4: {U32.is_eq(d, 4) == False{} : Bool}, +pz: {U32.is_ne(p, 0) == True{} : Bool},
    +l17: S.Link.is(cs, two, 17, d), +rg: {Me.Read(cs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, h: Am.Ready(two, b, p, k, lt, ea, rv, q, fr, pc, ws), +lk: Al.Look(two, cs, b, id, x, idle, solo, p)) -> Hp.Ex(Mm.Buffers, ds => Ends(v0, b0, L.Puts(Aw.Off(), ws), cs, Ar.Half(two), id, b, x, Me.Bit(q), idle, solo, p, ds)):
  match h:
    case (+r, (Tuple{+me, Tuple{+bb, +st}}, Tuple{+sg, +la})):
      +links = Ar.Half(two)
      +rs = {Lk.Areas(links, id) : A.Areas()}
      +w1 = {L.Puts(Aw.Off(), ws) : Xs()}
      +fa = {Ar.facts(ws, two, id, b, p, k, lt, ea, rv, q, fr, pc, (me, (bb, st)), (sg, la)) : L.Has.all(Aw.Facts(0, b, p, q, links, id), ws)}
      +al = {Ar.words(two, cs, b, id, x, idle, solo, p, lk) : V.All(Lk.Words(b, x, idle, solo, p), rs, 0, cs)}
      +a17 = {Ar.link(cs, two, id, 17, d, l17, {==}) : V.Holds(1n, 17, d, rs, 0, cs)}
      +fi = {Ar.fits(two, cs, b, id, x, idle, solo, p, sm, lk) : A.Areas.fine(rs)}
      +r1 = {L.room.puts(Aw.Off(), ws, r) : L.Room(w1)}
      +e1 = {Ws.stays()(ws)(cs)(links)(0)(0)(0)(p)(d)(Ar.lent(p, pz))(d4)(Ln.fine(two, sm))(r)(Ap.facts.start(0, b, p, q, links, id, 0, ws, me, fa))((a17, Unit{})) : {T.Code(W.Second(), 0, ws, cs) == T.Code(Po.Part(), 0, ws, cs) : End()}}
      +e2 = {Wo.idles()(ws)(cs)(links)(0)(0)(b)(d)(p)(0)(Me.Bit(q))(d1)(Ln.fine(two, sm))(r)(fa)((a17, Unit{})) : {T.Code(Po.Part(), 0, ws, cs) == T.Code(Po.Next(Po.Look(p, 0, 0, Me.Bit(q))), 0, w1, cs) : End()}}
      +e3 = {next(Po.Look(p, 0, 0, Me.Bit(q)), w1, cs, Aw.looks.rest(p, q, pz)) : {T.Code(Po.Next(Po.Look(p, 0, 0, Me.Bit(q))), 0, w1, cs) == T.Code(G.Park.look(), 0, w1, cs) : End()}}
      last(v0, b0, w1, cs, links, id, b, x, Me.Bit(q), idle, solo, p, sa, fi, r1, L.knows(Aw.Off(), ws, G.Base(), 0, r, {==}, bb), L.knows(Aw.Off(), ws, G.Stage(), 0, r, {==}, sg), L.knows(Aw.Off(), ws, Ma.Run(), 0, r, {==}, {==}), al, rg,
        Equal.trans(End(), T.Code(G.Work.start(), 0, v0, b0), T.Code(W.Second(), 0, ws, cs), T.Code(G.Park.look(), 0, w1, cs), e0, Equal.trans(End(), T.Code(W.Second(), 0, ws, cs), T.Code(Po.Part(), 0, ws, cs), T.Code(G.Park.look(), 0, w1, cs), e1, Equal.trans(End(), T.Code(Po.Part(), 0, ws, cs), T.Code(Po.Next(Po.Look(p, 0, 0, Me.Bit(q))), 0, w1, cs), T.Code(G.Park.look(), 0, w1, cs), e2, e3))),
        looked(w1, cs, links, id, b, x, Me.Bit(q), idle, solo, p, fi, r1, L.keep(V.Un(Lk.Facts(0, b, Me.Bit(q)), rs), Aw.Off(), [Ma.Run()], ws, r, {==}, {==}, Aw.facts.look(0, b, p, q, links, id, ws, fa), ({==}, ({==}, ({==}, ({==}, Unit{}))))), al))

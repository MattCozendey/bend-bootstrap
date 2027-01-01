# The first lane away at the work that its program waits for
# ==========================================================
#
# As works of ./work_away.bend and ./work_away_pass.bend. There the record of the own work and the one that the program waits for are two places. Here they may also be one (Kin): the work of a lane that left may be what the program
# waits for, and the first lane goes on with it. LEMMA works.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./park_look_text.bend as Lk
import ./spares.bend as Sp
import ./work_over.bend as Wo
import ./work_over_text.bend as P
import ./work_whole.bend as Ww
import ./board_text.bend as Bt
import ./work_away.bend as Aw
import ./work_away_end.bend as Ae
import ./work_away_left.bend as Al
import ./work_start.bend as Ws
import ./work_start_text.bend as W
import ./work_away_pass.bend as Ap
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc

def Xs() -> Data:
  List<&2, U32>

def Off3(+links: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +r: Nat, +q: U32) -> Data:
  R.Miss(P.Words(b, y, 1), P.Areas(links, rec), s, A.Buf(Lk.Areas(links, rec), r), A.Addr(Lk.Areas(links, rec), s, r, q))

def link(+links: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +q: U32, +fi: A.Areas.fine(Lk.Areas(links, rec)), +hq: {A.Has(Lk.Areas(links, rec), 1n, q) == True{} : Bool}, +h9: {A.Has(Lk.Areas(links, rec), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}, +e17: {V.Same(1n, 17, 1n, q) == False{} : Bool}, +eo: {V.Same(1n, G.At.own(), 1n, q) == False{} : Bool}) ->
    Off3(links, rec, s, b, y, 1n, q):
  +rs = Lk.Areas(links, rec)
  (R.apart(rs, s, 1n, 17, 1n, q, fi, {==}, hq, e17), (R.apart(rs, s, 1n, G.At.own(), 1n, q, fi, {==}, hq, eo), (R.apart(rs, s, 2n, U32.add(9, Me.Bit(b)), 1n, q, fi, h9, hq, {==}), Unit{})))

def nine(+links: Nat, +rec: Nat, b: Bool) -> {A.Has(Lk.Areas(links, rec), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def two(+links: Nat, +rec: Nat, b: Bool) -> {A.Has(Lk.Areas(links, rec), 2n, U32.add(2, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def far(b: Bool) -> {V.Same(2n, U32.add(9, Me.Bit(b)), 2n, U32.add(2, Me.Bit(b))) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def record(+links: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +fi: A.Areas.fine(Lk.Areas(links, rec))) -> Off3(links, rec, s, b, y, 2n, U32.add(2, Me.Bit(b))):
  +rs = Lk.Areas(links, rec)
  +q = U32.add(2, Me.Bit(b))
  +hq = {two(links, rec, b) : {A.Has(rs, 2n, q) == True{} : Bool}}
  (R.apart(rs, s, 1n, 17, 2n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 1n, G.At.own(), 2n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, U32.add(9, Me.Bit(b)), 2n, q, fi, nine(links, rec, b), hq, far(b)), Unit{})))

# all that Park.look reads is as before
def words.same(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +wish: U32, +x: U32, +idle: U32, +solo: U32, +parked: U32, +fi: A.Areas.fine(Lk.Areas(links, rec)), +r: L.Room(vs), +ha: L.Has.all(V.Un(P.Facts(s, b, sd, 0, wish), P.Areas(links, rec)), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, rec), s, bs), +e: Aw.Ran(vs, bs, cs, links, rec, y, n), al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs)) ->
    V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs):
  match al:
    case (+a1, (+a2, (+a3, (+a4, (+a5, _))))):
      +rs = Lk.Areas(links, rec)
      +ls = Lk.Areas(links, rec)
      +f2 = {fi : A.Areas.fine(P.Areas(links, rec))}
      +h9 = nine(links, rec, b)
      +ws = U32.add(2, Me.Bit(b))
      (Ww.on(ls, s, 1n, G.At.wait(), A.Real(A.Ptr{2n, 0}, ls), bs, cs, Aw.stays(vs, bs, cs, links, rec, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.wait()), f2, r, ha, ao, e, link(links, rec, s, b, y, G.At.wait(), fi, {==}, h9, {==}, {==})), a1),
        (Ww.on(ls, s, 1n, G.At.idle(), idle, bs, cs, Aw.stays(vs, bs, cs, links, rec, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.idle()), f2, r, ha, ao, e, link(links, rec, s, b, y, G.At.idle(), fi, {==}, h9, {==}, {==})), a2),
          (Ww.on(ls, s, 1n, G.At.solo(), solo, bs, cs, Aw.stays(vs, bs, cs, links, rec, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.solo()), f2, r, ha, ao, e, link(links, rec, s, b, y, G.At.solo(), fi, {==}, h9, {==}, {==})), a3),
            (Ww.on(ls, s, 1n, G.At.park(), parked, bs, cs, Aw.stays(vs, bs, cs, links, rec, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.park()), f2, r, ha, ao, e, link(links, rec, s, b, y, G.At.park(), fi, {==}, h9, {==}, {==})), a4),
              (Ww.on(ls, s, 2n, ws, x, bs, cs, Aw.stays(vs, bs, cs, links, rec, s, n, b, y, sd, wish, A.Buf(rs, 2n), A.Addr(rs, s, 2n, ws), f2, r, ha, ao, e, record(links, rec, s, b, y, fi)), a5), Unit{})))))

# the two records
def Kin(+links: Nat, +own: Nat, +rec: Nat) -> Data:
  Gc.Alt(A.Areas.fine(Aw.Four(links, own, rec)), {own == rec : Nat})

def words(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +wish: U32, +x: U32, +idle: U32, +solo: U32, +parked: U32, +fr: A.Areas.fine(Lk.Areas(links, rec)), k: Kin(links, own, rec), +r: L.Room(vs), +ha: L.Has.all(V.Un(P.Facts(s, b, sd, 0, wish), P.Areas(links, own)), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs), +e: Aw.Ran(vs, bs, cs, links, own, y, n), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs)) ->
    V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs):
  match k:
    case Inl{+fi}:
      Aw.words(vs, bs, cs, links, own, rec, s, n, b, y, sd, wish, x, idle, solo, parked, fi, r, ha, ao, e, al)
    case Inr{+h}:
      words.same(vs, bs, cs, links, rec, s, n, b, y, sd, wish, x, idle, solo, parked, fr, r, (%h : L.Has.all(V.Un(P.Facts(s, b, sd, 0, wish), P.Areas(links, _)), vs); ha), (%h : V.All(P.Words(b, y, 1), P.Areas(links, _), s, bs); ao), (%h : Aw.Ran(vs, bs, cs, links, _, y, n); e), al)

def works.from(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fo: A.Areas.fine(P.Areas(links, own)), +fr: A.Areas.fine(Lk.Areas(links, rec)), +k: Kin(links, own, rec), +r: L.Room(vs), +ha: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs),
    +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j), u: R.Ends(R.Run(P.Runs(), n, Nil{}, vs, bs, P.Areas(links, own)), P.After(b, y, U32.is_ne(y, 0)), vs, P.Facts(s, b, sd, 0, Me.Bit(q)), bs, P.Areas(links, own), s, 2, 0)) -> Aw.Works(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, i, j):
  match u:
    case (+cs, (+run, (+su, _))):
      +o = U32.is_ne(y, 0)
      +ws = L.Puts(Aw.Sets(y, links, own), vs)
      (cs, (run, (su, Aw.land(Aw.Goes(y, q), T.Code(P.Part(), n, vs, bs), P.Look.after(o, sd, 0, Me.Bit(q)), n, ws, cs, links, rec, s, b, x, q, idle, solo, parked, i, j,
        Wo.next(vs, bs, cs, links, own, s, n, b, y, sd, 0, Me.Bit(q), fo, r, run, su), Aw.goes(o, sd, q, hs), fr, L.room.puts(Aw.Sets(y, links, own), vs, r), Aw.facts.after(o, s, b, sd, q, links, own, rec, vs, r, ha),
        words(vs, bs, cs, links, own, rec, s, n, b, y, sd, Me.Bit(q), x, idle, solo, parked, fr, k, r, ha, ao, run, al), mi))))

def machine(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fo: A.Areas.fine(P.Areas(links, own)), +fr: A.Areas.fine(Lk.Areas(links, rec)), +k: Kin(links, own, rec), +r: L.Room(vs), +ha: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs),
    +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j)) -> Aw.Works(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, i, j):
  works.from(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, i, j, hs, fo, fr, k, r, ha, ao, al, mi,
    Wo.runs(vs, bs, links, own, s, n, b, y, sd, 0, Me.Bit(q), 2, 0, fo, r, ha, ao, Sp.misses(P.Words(b, y, 1), P.Areas(links, own), s)))


def at(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: {T.Code(G.Work.start(), n, v0, b0) == T.Code(P.Part(), n, vs, bs) : Maybe<&2, Me.St>}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fo: A.Areas.fine(P.Areas(links, own)), +fr: A.Areas.fine(Lk.Areas(links, rec)), +k: Kin(links, own, rec), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +ha: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs),
    +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) -> Ap.At(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked):
  Ap.at.from(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked, sa, e0, fo, r, h0, ha, ao, hg,
    machine(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, 0, Ae.Reg(s), hs, fo, fr, k, r, ha, ao, al, Ae.missed(b, x, idle, solo, parked, links, rec, s, bs, fr, al)))

# LEMMA. Cases 8, 9 and 10
def works(+v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +me: U32, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: Ap.Seconds(n, v0, b0, vs, bs), +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fo: A.Areas.fine(P.Areas(links, own)), +fr: A.Areas.fine(Lk.Areas(links, rec)), +k: Kin(links, own, rec), +fw: A.Areas.fine(P.Areas.few(links)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +hm: Bt.Vars.has(vs, G.Me(), me),
    +ha: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs), +a17: V.Holds(1n, 17, 1, P.Areas(links, own), s, bs), +ao: V.All(Al.Own(b, y), P.Areas(links, own), s, bs), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) -> Ap.At(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked):
  at(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked, sa, Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), n, v0, b0), T.Code(W.Second(), n, vs, bs), T.Code(P.Part(), n, vs, bs), e0, Ws.stays()(vs)(bs)(links)(s)(n)(me)(sd)(1)(hz)({==})(fw)(r)(Ap.facts.start(s, b, sd, q, links, rec, me, vs, hm, ha))((a17, Unit{}))), hs, fo, fr, k, r, h0, ha, (a17, ao), al, hg)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./cells.bend as C
import ./decides_text.bend as Dt
import ./leave_end_text.bend as Y
import ./left_rests.bend as Lr
import ./lets.bend as L
import ./ones.bend as On
import ./park_look_text.bend as Lk
import ./work_away.bend as Aw
import ./work_away_end.bend as Ae
import ./work_away_left.bend as Al
import ./work_over_text.bend as P
import ./work_start.bend as Ws
import ./work_whole.bend as Ww
import ./work_start_text.bend as W
import ./writes.bend as Wr

# The first lane, away from its place, from the second half of Work.start to the end of the pass
# ==============================================================================================
#
# ./work_away.bend and ./work_away_left.bend up to the end of Work.start, and then ./work_away_end.bend. v0, b0: before the first half of Work.start, which ends in vs and bs (Seconds). sa: the start of its room.

def Xs() -> Data:
  List<&2, U32>

def Seconds(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  {T.Code(G.Work.start(), n, v0, b0) == T.Code(W.Second(), n, vs, bs) : Maybe<&2, Me.St>}

def ends.to(+m: Maybe<&2, Me.St>, +q: Maybe<&2, Me.St>, +z: R.State, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +i: U32, +j: U32, e: {m == q : Maybe<&2, Me.St>}, h: R.Ends(q, z, vs, fs, bs, rs, s, i, j)) -> R.Ends(m, z, vs, fs, bs, rs, s, i, j):
  %Equal.sym(Maybe<&2, Me.St>, m, q, e) : R.Ends(_, z, vs, fs, bs, rs, s, i, j)
  h

# Without work
# ------------

def facts.start(+s: U32, +b: Bool, +sd: U32, +q: Bool, +links: Nat, +rec: Nat, +me: U32, +vs: Xs(), +hm: Bt.Vars.has(vs, G.Me(), me), h: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs)) -> L.Has.all(V.Un(W.Facts(s, me, sd), W.Areas(links)), vs):
  match h:
    case (+a, (+c, (_, (+d, _)))):
      (a, (c, (hm, (d, Unit{}))))

# LEMMA. Cases 1 and 2. d: what the link 17 says, neither 1 nor 4
def idles(+v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +me: U32, +d: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: Seconds(n, v0, b0, vs, bs), +hd: {U32.is_eq(d, 1) == False{} : Bool}, +h4: {U32.is_eq(d, 4) == False{} : Bool}, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool},
    +fi: A.Areas.fine(Lk.Areas(links, rec)), +fw: A.Areas.fine(P.Areas.few(links)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +hm: Bt.Vars.has(vs, G.Me(), me), +ha: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs), +a17: V.Holds(1n, 17, d, Lk.Areas(links, rec), s, bs), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) ->
      Ae.Done(n, v0, b0, L.Puts(Aw.Off(), vs), bs, links, rec, s, b, x, Me.Bit(q), idle, solo, parked):
  +ws = L.Puts(Aw.Off(), vs)
  +e1 = Ws.stays()(vs)(bs)(links)(s)(n)(me)(sd)(d)(hz)(h4)(fw)(r)(facts.start(s, b, sd, q, links, rec, me, vs, hm, ha))((a17, Unit{}))
  Ae.done(n, v0, b0, ws, bs, links, rec, s, b, x, Me.Bit(q), idle, solo, parked, sa, L.room.puts(Aw.Off(), vs, r), L.knows(Aw.Off(), vs, G.Stage(), 0, r, {==}, h0), Ae.may.rest(Ae.Go(x, Me.Bit(q), idle), ws, L.knows(Aw.Off(), vs, Ma.Run(), 0, r, {==}, {==})), hg,
    ends.to(T.Code(G.Work.start(), n, v0, b0), T.Code(P.Part(), n, vs, bs), Lk.After(b, x, Me.Bit(q), U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, Me.Bit(q)), bs, Lk.Areas(links, rec), s, 0, Ae.Reg(s),
      Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), n, v0, b0), T.Code(W.Second(), n, vs, bs), T.Code(P.Part(), n, vs, bs), e0, e1),
      Aw.rests(vs, bs, links, rec, s, n, b, d, sd, q, x, idle, solo, parked, 0, Ae.Reg(s), hd, hs, fi, fw, r, ha, a17, al, Ae.missed(b, x, idle, solo, parked, links, rec, s, bs, fi, al))))

# At work
# -------

def Runs(+vs: Xs(), +y: U32, +links: Nat, +own: Nat) -> Xs():
  L.Puts(Aw.Sets(y, links, own), vs)

# o: nobody needs the work. q: the lane wishes a stop. cs: the memory after the question whether somebody needs it
def Lands(o: Bool, q: Bool, +n: U32, +v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32) -> Data:
  match o q:
    # it is done, and its work failed
    case True{} _:
      K.P2({T.Code(Dt.Rest(), n, v0, b0) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, K.P2(Bt.Vars.has(ws, G.Fail(), 1), K.P2(Bt.Vars.has(ws, G.Stage(), 0), Bt.Vars.has(ws, Ma.Run(), 0))))
    # it goes back to its place
    case False{} True{}:
      Ae.Done(n, v0, b0, ws, cs, links, rec, s, b, x, 1, idle, solo, parked)
    # it has turns: what is left is Dt.Last
    case False{} False{}:
      K.P2({T.Code(Dt.Rest(), n, v0, b0) == T.Code(Dt.Last(), n, ws, cs) : Maybe<&2, Me.St>}, K.P2(Bt.Vars.has(ws, G.Stage(), 0), Bt.Vars.has(ws, Ma.Run(), 1)))

def At(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(Aw.Ran(vs, bs, cs, links, own, y, n), K.P2(R.Sure(P.Sets(U32.is_ne(y, 0)), vs, P.Facts(s, b, sd, 0, Me.Bit(q)), P.Words(b, y, Bool.pick(U32, U32.is_ne(y, 0), 5, 1)), cs, P.Areas(links, own), s),
    K.P2(C.Kept(bs, cs, 0, Ae.Reg(s)), Lands(U32.is_ne(y, 0), q, n, v0, b0, Runs(vs, y, links, own), cs, links, rec, s, b, x, idle, solo, parked))))>

def rest.of(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +e0: {T.Code(G.Work.start(), n, v0, b0) == T.Code(P.Part(), n, vs, bs) : Maybe<&2, Me.St>}, +e1: {T.Code(P.Part(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {T.Code(Dt.Rest(), n, v0, b0) == T.Code(Dt.Last(), n, ws, cs) : Maybe<&2, Me.St>}:
  Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Dt.Last(), n), T.Code(G.Work.start(), n, v0, b0), Some{Me.St{ws, cs}}, Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), n, v0, b0), T.Code(P.Part(), n, vs, bs), Some{Me.St{ws, cs}}, e0, e1))

def home(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: {T.Code(G.Work.start(), n, v0, b0) == T.Code(P.Part(), n, vs, bs) : Maybe<&2, Me.St>}, +ew: {ws == L.Puts(V.Un(P.Sets(False{}), P.Areas(links, own)), vs) : Xs()}, +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +hg: {Me.Read(cs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>},
    +h: R.Ends(T.Code(P.Part(), n, vs, bs), Lk.After(b, x, 1, U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, 1), cs, Lk.Areas(links, rec), s, 0, Ae.Reg(s))) -> Ae.Done(n, v0, b0, ws, cs, links, rec, s, b, x, 1, idle, solo, parked):
  +us = {V.Un(P.Sets(False{}), P.Areas(links, own)) : L.Sets()}
  +st = {(%Equal.sym(Xs(), ws, L.Puts(us, vs), ew) : Bt.Vars.has(_, G.Stage(), 0); L.knows(us, vs, G.Stage(), 0, r, {==}, h0)) : Bt.Vars.has(ws, G.Stage(), 0)}
  +rw = {(%Equal.sym(Xs(), ws, L.Puts(us, vs), ew) : L.Room(_); L.room.puts(us, vs, r)) : L.Room(ws)}
  Ae.done(n, v0, b0, ws, cs, links, rec, s, b, x, 1, idle, solo, parked, sa, rw, st, Ae.may.wish(ws, x, idle), hg, ends.to(T.Code(G.Work.start(), n, v0, b0), T.Code(P.Part(), n, vs, bs), Lk.After(b, x, 1, U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, 1), cs, Lk.Areas(links, rec), s, 0, Ae.Reg(s), e0, h))

def land(o: Bool, q: Bool, +n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: {T.Code(G.Work.start(), n, v0, b0) == T.Code(P.Part(), n, vs, bs) : Maybe<&2, Me.St>}, +ew: {ws == L.Puts(V.Un(P.Sets(o), P.Areas(links, own)), vs) : Xs()}, +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +hb: Bt.Vars.has(ws, G.Base(), s), +hg: {Me.Read(cs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>},
    u: Aw.Land(Bool.not(o) && q, T.Code(P.Part(), n, vs, bs), ws, cs, links, rec, s, b, x, q, idle, solo, parked, 0, Ae.Reg(s))) -> Lands(o, q, n, v0, b0, ws, cs, links, rec, s, b, x, idle, solo, parked):
  match o q ew u:
    case True{} _ +ew +e1:
      +us = {V.Un(P.Sets(True{}), P.Areas(links, own)) : L.Sets()}
      +st = {(%Equal.sym(Xs(), ws, L.Puts(us, vs), ew) : Bt.Vars.has(_, G.Stage(), 0); L.knows(us, vs, G.Stage(), 0, r, {==}, h0)) : Bt.Vars.has(ws, G.Stage(), 0)}
      +ru = {(%Equal.sym(Xs(), ws, L.Puts(us, vs), ew) : Bt.Vars.has(_, Ma.Run(), 0); L.knows(us, vs, Ma.Run(), 0, r, {==}, {==})) : Bt.Vars.has(ws, Ma.Run(), 0)}
      +fa = {(%Equal.sym(Xs(), ws, L.Puts(us, vs), ew) : Bt.Vars.has(_, G.Fail(), 1); L.knows(us, vs, G.Fail(), 1, r, {==}, {==})) : Bt.Vars.has(ws, G.Fail(), 1)}
      (Equal.trans(Maybe<&2, Me.St>, T.Code(Dt.Rest(), n, v0, b0), T.Code(Dt.Last(), n, ws, cs), Some{Me.St{ws, cs}}, rest.of(n, v0, b0, vs, bs, ws, cs, e0, e1), Lr.over(n, ws, cs, s, sa, st, ru, hb, hg)), (fa, (st, ru)))
    case False{} True{} +ew +h:
      home(n, v0, b0, vs, bs, ws, cs, links, own, rec, s, b, x, idle, solo, parked, sa, e0, ew, r, h0, hg, h)
    case False{} False{} +ew +e1:
      +us = {V.Un(P.Sets(False{}), P.Areas(links, own)) : L.Sets()}
      +st = {(%Equal.sym(Xs(), ws, L.Puts(us, vs), ew) : Bt.Vars.has(_, G.Stage(), 0); L.knows(us, vs, G.Stage(), 0, r, {==}, h0)) : Bt.Vars.has(ws, G.Stage(), 0)}
      +ru = {(%Equal.sym(Xs(), ws, L.Puts(us, vs), ew) : Bt.Vars.has(_, Ma.Run(), 1); L.knows(us, vs, Ma.Run(), 1, r, {==}, {==})) : Bt.Vars.has(ws, Ma.Run(), 1)}
      (rest.of(n, v0, b0, vs, bs, ws, cs, e0, e1), (st, ru))

def own.missed(+b: Bool, +y: U32, +links: Nat, +own: Nat, +s: U32, +bs: Mm.Buffers, +fi: A.Areas.fine(P.Areas(links, own)), +al: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs)) -> R.Miss(P.Words(b, y, 1), P.Areas(links, own), s, 0, Ae.Reg(s)):
  Lr.missed(P.Words(b, y, 1), P.Areas(links, own), s, bs, fi, {==}, al, ({==}, ({==}, ({==}, Unit{}))))

def at.from(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: {T.Code(G.Work.start(), n, v0, b0) == T.Code(P.Part(), n, vs, bs) : Maybe<&2, Me.St>}, +fo: A.Areas.fine(P.Areas(links, own)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +ha: L.Has.all(V.Un(P.Facts(s, b, sd, 0, Me.Bit(q)), P.Areas(links, own)), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>},
    u: Aw.Works(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, 0, Ae.Reg(s))) -> At(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked):
  match u:
    case (+cs, (+run, (+su, l))):
      +o = U32.is_ne(y, 0)
      +ws = Runs(vs, y, links, own)
      +kp = Aw.stays(vs, bs, cs, links, own, s, n, b, y, sd, Me.Bit(q), 0, Ae.Reg(s), fo, r, ha, ao, run, own.missed(b, y, links, own, s, bs, fo, ao))
      +hc = Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ae.Reg(s)), Me.Read(bs, 0, Ae.Reg(s)), Some{sa}, K.p2.fst({Me.Read(cs, 0, Ae.Reg(s)) == Me.Read(bs, 0, Ae.Reg(s)) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, kp), hg)
      (cs, (run, (su, (kp, land(o, q, n, v0, b0, vs, bs, ws, cs, links, own, rec, s, b, x, idle, solo, parked, sa, e0, {==}, r, h0, R.base(P.Sets(o), vs, P.Facts(s, b, sd, 0, Me.Bit(q)), P.Words(b, y, Bool.pick(U32, o, 5, 1)), cs, P.Areas(links, own), s, r, su), hc, l)))))

# LEMMA. From the last part of Work.start on, for a lane at work
def at(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: {T.Code(G.Work.start(), n, v0, b0) == T.Code(P.Part(), n, vs, bs) : Maybe<&2, Me.St>}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Aw.Four(links, own, rec)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +ha: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs),
    +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) -> At(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked):
  at.from(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked, sa, e0, Aw.fine.own(links, own, rec, fi), r, h0, ha, ao, hg,
    Aw.works(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, 0, Ae.Reg(s), hs, fi, r, ha, ao, al, Ae.missed(b, x, idle, solo, parked, links, rec, s, bs, Aw.fine.rec(links, own, rec, fi), al)))

# LEMMA. Cases 8, 9 and 10: the link 17 says 1
def works(+v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +me: U32, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: Seconds(n, v0, b0, vs, bs), +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Aw.Four(links, own, rec)), +fw: A.Areas.fine(P.Areas.few(links)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +hm: Bt.Vars.has(vs, G.Me(), me),
    +ha: L.Has.all(Aw.Facts(s, b, sd, q, links, rec), vs), +a17: V.Holds(1n, 17, 1, P.Areas(links, own), s, bs), +ao: V.All(Al.Own(b, y), P.Areas(links, own), s, bs), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) -> At(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked):
  at(n, v0, b0, vs, bs, links, own, rec, s, b, y, sd, q, x, idle, solo, parked, sa, Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), n, v0, b0), T.Code(W.Second(), n, vs, bs), T.Code(P.Part(), n, vs, bs), e0, Ws.stays()(vs)(bs)(links)(s)(n)(me)(sd)(1)(hz)({==})(fw)(r)(facts.start(s, b, sd, q, links, rec, me, vs, hm, ha))((a17, Unit{}))), hs, fi, r, h0, ha, (a17, ao), al, hg)

# A lane that left
# ----------------

def left.missed(+n: Nat, +b: Bool, +h: Y.Heard, +y: U32, +lf: Bool, +t: U32, +links: Nat, +o: Nat, +s: U32, +bs: Mm.Buffers, +fi: A.Areas.fine(Y.Areas(links, o)), +al: V.All(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs)) -> R.Miss(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, 0, Ae.Reg(s)):
  Lr.missed(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs, fi, {==}, al, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def left.words(+vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, a: Al.Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t)) -> K.P2(L.Room(vs), V.All(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs)):
  match a:
    case Tuple{_, Tuple{_, Tuple{r, Tuple{_, al}}}}:
      (r, al)

def stage(q: Bool, +vs: Xs(), +links: Nat, +o: Nat, +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0)) -> Bt.Vars.has(Al.After(vs, q, links, o), G.Stage(), 0):
  match q:
    case True{}:
      L.knows(V.Un(Al.Us(True{}), Y.Areas(links, o)), vs, G.Stage(), 0, r, {==}, h0)
    case False{}:
      L.knows(V.Un(Al.Us(False{}), Y.Areas(links, o)), vs, G.Stage(), 0, r, {==}, h0)

# the start of the room stays in Leave.end
def left.reg(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +us: V.Facts(), +ps: V.Cells(), +sa: U32, +e: {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{us, ps} : R.State}, +fi: A.Areas.fine(Y.Areas(links, o)), +a: Al.Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t), +run: Al.Ran(vs, bs, cs, links, o, l, us), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}:
  +al = K.p2.snd(L.Room(vs), V.All(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), left.words(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t, a))
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ae.Reg(s)), Me.Read(bs, 0, Ae.Reg(s)), Some{sa}, K.p2.fst({Me.Read(cs, 0, Ae.Reg(s)) == Me.Read(bs, 0, Ae.Reg(s)) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>},
    Al.stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, 0, Ae.Reg(s), e, fi, a, run, left.missed(n, b, h, y, lf, t, links, o, s, bs, fi, al))), hg)

# cs: the memory after Leave.end. The lane is free now, or it waits on
def Waits(+l: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32) -> Data:
  +q = Al.Free(me, w, lf)
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(Al.Ran(vs, bs, cs, links, o, l, Al.Us(q)), K.P2(V.All(Y.Words(n, b, Al.Does(q), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t)), Y.Areas(links, o), s, cs), Ae.Done(l, v0, b0, L.Puts(Aw.Off(), Al.After(vs, q, links, o)), cs, links, rec, s, b, x, Me.Bit(wq), idle, solo, parked)))>

def waits.from(+l: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: Seconds(l, v0, b0, vs, bs), +fi: A.Areas.fine(Y.Areas(links, o)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +a: Al.Asks(vs, bs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>},
    u: Al.None(vs, bs, links, o, rec, s, l, n, b, me, w, lf, y, t, wq, x, idle, solo, parked, 0, Ae.Reg(s))) -> Waits(l, v0, b0, vs, bs, links, o, rec, s, n, b, me, w, lf, y, t, wq, x, idle, solo, parked):
  match u:
    case (+cs, (+run, (+ap, h))):
      +q = Al.Free(me, w, lf)
      +w1 = Al.After(vs, q, links, o)
      +r1 = Al.room(q, vs, links, o, r)
      +ws = L.Puts(Aw.Off(), w1)
      +ps = Y.Words(n, b, Al.Does(q), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t))
      (cs, (run, (ap, Ae.done(l, v0, b0, ws, cs, links, rec, s, b, x, Me.Bit(wq), idle, solo, parked, sa, L.room.puts(Aw.Off(), w1, r1), L.knows(Aw.Off(), w1, G.Stage(), 0, r1, {==}, stage(q, vs, links, o, r, h0)), Ae.may.rest(Ae.Go(x, Me.Bit(wq), idle), ws, L.knows(Aw.Off(), w1, Ma.Run(), 0, r1, {==}, {==})),
        left.reg(vs, bs, cs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t, Al.Us(q), ps, sa, {==}, fi, a, run, hg),
        ends.to(T.Code(G.Work.start(), l, v0, b0), T.Code(W.Second(), l, vs, bs), Lk.After(b, x, Me.Bit(wq), U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, Me.Bit(wq)), cs, Lk.Areas(links, rec), s, 0, Ae.Reg(s), e0, h)))))

# LEMMA. Cases 6 and 7: no result
def waits(+l: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e0: Seconds(l, v0, b0, vs, bs), +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Ww.Rs4(links, o, rec)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +hm: Bt.Vars.has(vs, G.Me(), me),
    +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs), +a: Al.Asks(vs, bs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) -> Waits(l, v0, b0, vs, bs, links, o, rec, s, n, b, me, w, lf, y, t, wq, x, idle, solo, parked):
  waits.from(l, v0, b0, vs, bs, links, o, rec, s, n, b, me, w, lf, y, t, wq, x, idle, solo, parked, sa, e0, Ww.fine.y(links, o, rec, fi), r, h0, a, hg,
    Al.none(vs, bs, links, o, rec, s, l, n, b, me, w, lf, y, t, sd, wq, x, idle, solo, parked, 0, Ae.Reg(s), hz, hs, fi, hm, ha, a, al, Ae.missed(b, x, idle, solo, parked, links, rec, s, bs, Aw.fine.rec(links, o, rec, fi), al)))

# cs: the memory after Leave.end. Then the lane is at work. u: what the record of its own work says
def Again(+l: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +rec: Nat, +s: U32, +n: Nat, +b: Bool, +h: Y.Heard, +lf: Bool, +y: U32, +t: U32, +u: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(Al.Ran(vs, bs, cs, links, o, l, Al.Us(False{})), K.P2(V.All(Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, cs), At(l, v0, b0, Al.After(vs, False{}, links, o), cs, links, own, rec, s, b, u, sd, wq, x, idle, solo, parked)))>

def again.from(+l: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +rec: Nat, +s: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +u: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +e: {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{Al.Us(False{}), Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t)} : R.State}, +e0: Seconds(l, v0, b0, vs, bs),
    +fo: A.Areas.fine(Ww.Rs4(links, o, own)), +f4: A.Areas.fine(Aw.Four(links, own, rec)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs), +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +a: Al.Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t), +ao: V.All(Al.Own(b, u), P.Areas(links, own), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>},
    v: Al.Value(vs, bs, links, o, own, rec, s, l, n, b, h, lf, y, t, u, sd, wq, x, idle, solo, parked, 0, Ae.Reg(s))) -> Again(l, v0, b0, vs, bs, links, o, own, rec, s, n, b, h, lf, y, t, u, sd, wq, x, idle, solo, parked):
  match v:
    case (+cs, (+run, (+ap, (+up, k)))):
      +w1 = Al.After(vs, False{}, links, o)
      +ps = Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t)
      +fy = Ww.fine.y(links, o, own, fo)
      +rs = P.Areas(links, own)
      (cs, (run, (ap, at.from(l, v0, b0, w1, cs, links, own, rec, s, b, u, sd, wq, x, idle, solo, parked, sa, Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), l, v0, b0), T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, w1, cs), e0, up), Aw.fine.own(links, own, rec, f4), Al.room(False{}, vs, links, o, r), stage(False{}, vs, links, o, r, h0), Al.facts(False{}, vs, links, o, rec, s, b, sd, wq, r, ha),
        (K.p2.fst(V.Holds(1n, 17, 1, rs, s, cs), V.All(Al.Tail(n, b, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, cs), ap), Al.owns(vs, bs, cs, links, o, own, s, l, n, b, h, me, w, lf, y, t, Al.Us(False{}), ps, u, e, fo, a, run, Al.entry.of(vs, bs, links, o, own, s, l, n, b, h, me, w, lf, y, t, a), Al.links.no(n, h1, h8), ao)),
        left.reg(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, Al.Us(False{}), ps, sa, e, fy, a, run, hg), k))))

# LEMMA. Cases 3, 4 and 5: there is a result, or there will never be one
def again(+l: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +rec: Nat, +s: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +u: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +hh: {Al.Told(h) == True{} : Bool}, +e0: Seconds(l, v0, b0, vs, bs), +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool},
    +fr: A.Areas.fine(Ww.Rs4(links, o, rec)), +fo: A.Areas.fine(Ww.Rs4(links, o, own)), +f4: A.Areas.fine(Aw.Four(links, own, rec)), +r: L.Room(vs), +h0: Bt.Vars.has(vs, G.Stage(), 0), +hm: Bt.Vars.has(vs, G.Me(), me), +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs), +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +a: Al.Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t),
    +ao: V.All(Al.Own(b, u), P.Areas(links, own), s, bs), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +hg: {Me.Read(bs, 0, Ae.Reg(s)) == Some{sa} : Maybe<&2, U32>}) -> Again(l, v0, b0, vs, bs, links, o, own, rec, s, n, b, h, lf, y, t, u, sd, wq, x, idle, solo, parked):
  again.from(l, v0, b0, vs, bs, links, o, own, rec, s, n, b, h, me, w, lf, y, t, u, sd, wq, x, idle, solo, parked, sa, Al.told(h, n, b, me, w, lf, y, t, hh), e0, fo, f4, r, h0, ha, h1, h8, a, ao, hg,
    Al.value(vs, bs, links, o, own, rec, s, l, n, b, h, me, w, lf, y, t, u, sd, wq, x, idle, solo, parked, 0, Ae.Reg(s), hh, hz, hs, fr, fo, f4, hm, ha, a, ao, al, Ae.missed(b, x, idle, solo, parked, links, rec, s, bs, Aw.fine.rec(links, own, rec, f4), al)))

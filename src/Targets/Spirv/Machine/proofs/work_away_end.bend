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
import ./floats/common.bend as Fc
import ./left_rests.bend as Lr
import ./lets.bend as L
import ./park_look_text.bend as Lk
import ./still.bend as St
import ./work_start.bend as Ws

# The first lane, away from its place, has decided
# ================================================
#
# The end of the pass (Dt.Last) behind Park.look: nothing more happens. The lane has no turn (Stage 0, Run 0), or it goes back to its place (Stage 11, Run 1), and the last question is no in both cases.

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# go: the lane goes back
def Lands(go: Bool, +vs: Xs()) -> Data:
  match go:
    case True{}:
      K.P2(Bt.Vars.has(vs, G.Stage(), 11), K.P2(Bt.Vars.has(vs, G.CH(), 0), Bt.Vars.has(vs, Ma.Run(), 1)))
    case False{}:
      K.P2(Bt.Vars.has(vs, G.Stage(), 0), Bt.Vars.has(vs, Ma.Run(), 0))

# The last question
# -----------------

def zero(b: Bool) -> {U32.and(0, U32.and(1, Me.Bit(b))) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def home.test(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +s: U32, +sa: U32, +hs: Bt.Vars.has(vs, G.Stage(), 11), +hr: Bt.Vars.has(vs, Ma.Run(), 1), +hb: Bt.Vars.has(vs, G.Base(), s), +ha: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> {V.Num(Lr.Test(), n, vs, bs) == Some{0} : Maybe<&2, U32>}:
  +reg = Equal.trans(Maybe<&2, U32>, V.Num(G.Reg(G.Reg.start()), n, vs, bs), Me.Read(bs, 0, U32.add(s, G.Reg.start())), Some{sa}, St.word(G.K(G.Reg.start()), n, vs, bs, s, G.Reg.start(), hb, {==}), ha)
  +ne = St.two(Sh.Bin.ne{}, G.Reg(G.Reg.start()), G.K(0), n, vs, bs, sa, 0, reg, {==})
  +in = St.two(Sh.Bin.and{}, G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0)), n, vs, bs, 1, Me.Bit(U32.is_ne(sa, 0)), hr, ne)
  +eq = St.two(Sh.Bin.eq{}, G.V(G.Stage()), G.K(0), n, vs, bs, 11, 0, hs, {==})
  Equal.trans(Maybe<&2, U32>, V.Num(Lr.Test(), n, vs, bs), Some{U32.and(0, U32.and(1, Me.Bit(U32.is_ne(sa, 0))))}, Some{0}, St.two(Sh.Bin.and{}, Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0))), n, vs, bs, 0, U32.and(1, Me.Bit(U32.is_ne(sa, 0))), eq, in),
    Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(0, U32.and(1, Me.Bit(U32.is_ne(sa, 0)))), 0, zero(U32.is_ne(sa, 0))))

# LEMMA. Nothing more happens. sa: the start of its room
def over(go: Bool, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +s: U32, +sa: U32, h: Lands(go, vs), +hb: Bt.Vars.has(vs, G.Base(), s), +ha: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> {T.Code(Dt.Last(), n, vs, bs) == Some{Me.St{vs, bs}} : End()}:
  match go h:
    case True{} Tuple{+hs, Tuple{_, +hr}}:
      %Equal.sym(Sh.Code, Dt.Last(), G.When(Lr.Test(), Lr.Turns()), Lr.last.is()) : {T.Code(_, n, vs, bs) == Some{Me.St{vs, bs}} : End()}
      Ws.when(Lr.Test(), Lr.Turns(), n, vs, bs, 0, False{}, home.test(n, vs, bs, s, sa, hs, hr, hb, ha), {==})
    case False{} Tuple{+hs, +hr}:
      Lr.over(n, vs, bs, s, sa, hs, hr, hb, ha)

# After the look
# --------------

def Lands.may(go: Bool, +ws: Xs()) -> Data:
  match go:
    case True{}:
      Unit
    case False{}:
      Bt.Vars.has(ws, Ma.Run(), 0)

# ro: the lane has no work, so Run is 0 before the look, or it wishes a stop
def lands(go: Bool, +ws: Xs(), +rs: A.Areas(), +t: U32, +r: L.Room(ws), +hs: Bt.Vars.has(ws, G.Stage(), 0), +ro: Lands.may(go, ws)) -> Lands(go, L.Puts(V.Un(Lk.Sets(go, t), rs), ws)):
  match go ro:
    case True{} _:
      +us = {V.Un(Lk.Sets(True{}, t), rs) : L.Sets()}
      (L.knows(us, ws, G.Stage(), 11, r, {==}, {==}), (L.knows(us, ws, G.CH(), 0, r, {==}, {==}), L.knows(us, ws, Ma.Run(), 1, r, {==}, {==})))
    case False{} +h:
      +us = {V.Un(Lk.Sets(False{}, t), rs) : L.Sets()}
      (L.knows(us, ws, G.Stage(), 0, r, {==}, hs), L.knows(us, ws, Ma.Run(), 0, r, {==}, h))

# whether it goes back
def Go(+x: U32, +wish: U32, +idle: U32) -> Bool:
  Lk.Is.back(x, Lk.Tired(wish, U32.add(idle, 1)))

def tired(b: Bool, +x: U32) -> {U32.is_ne(U32.or(x, U32.or(1, Me.Bit(b))), 0) == True{} : Bool}:
  match b:
    case True{}:
      Fc.or.one.r(x)
    case False{}:
      Fc.or.one.r(x)

# LEMMA. With a wish it always does
def wishes(+x: U32, +idle: U32) -> {Go(x, 1, idle) == True{} : Bool}:
  tired(U32.is_lt(G.Patience(), U32.add(idle, 1)), x)

def may.rest(go: Bool, +ws: Xs(), +h: Bt.Vars.has(ws, Ma.Run(), 0)) -> Lands.may(go, ws):
  match go:
    case True{}:
      Unit{}
    case False{}:
      h

def may.wish(+ws: Xs(), +x: U32, +idle: U32) -> Lands.may(Go(x, 1, idle), ws):
  %Equal.sym(Bool, Go(x, 1, idle), True{}, wishes(x, idle)) : Lands.may(_, ws)
  Unit{}

def off(b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32) -> Lr.Off(Lk.Words(b, x, idle, solo, parked)):
  ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))

# the word of the start of the room
def Reg(+s: U32) -> U32:
  U32.add(s, G.Reg.start())

# LEMMA. No word that Park.look knows is that one
def missed(+b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +links: Nat, +rec: Nat, +s: U32, +cs: Mm.Buffers, +fi: A.Areas.fine(Lk.Areas(links, rec)), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs)) -> R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, 0, Reg(s)):
  Lr.missed(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs, fi, {==}, al, off(b, x, idle, solo, parked))

# THE END OF THE PASS. The variables and the memory after it, whether it goes back, and what became of the words
def Done(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32) -> Data:
  +go = Go(x, wish, idle)
  +t = Lk.Tired(wish, U32.add(idle, 1))
  +ys = L.Puts(V.Un(Lk.Sets(go, t), Lk.Areas(links, rec)), ws)
  Sigma<&2, &2, Mm.Buffers, ds => K.P2({T.Code(Dt.Rest(), n, v0, b0) == Some{Me.St{ys, ds}} : End()}, K.P2(Lands(go, ys), K.P2(V.All(Lk.Words(b, x, U32.add(idle, 1), Bool.pick(U32, go, Lk.Alone(x, t), solo), parked), Lk.Areas(links, rec), s, ds), C.Kept(cs, ds, 0, Reg(s)))))>

# LEMMA. From the run of Work.start with its look (./work_away.bend, ./work_away_left.bend) to the end of the pass
def done(+n: U32, +v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32, +sa: U32, +r: L.Room(ws), +hs: Bt.Vars.has(ws, G.Stage(), 0), +ro: Lands.may(Go(x, wish, idle), ws), +ha: {Me.Read(cs, 0, Reg(s)) == Some{sa} : Maybe<&2, U32>},
    u: R.Ends(T.Code(G.Work.start(), n, v0, b0), Lk.After(b, x, wish, U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, wish), cs, Lk.Areas(links, rec), s, 0, Reg(s))) -> Done(n, v0, b0, ws, cs, links, rec, s, b, x, wish, idle, solo, parked):
  match u:
    case (+ds, (+run, (+su, (_, (+k1, +k2))))):
      +go = Go(x, wish, idle)
      +t = Lk.Tired(wish, U32.add(idle, 1))
      +rs = Lk.Areas(links, rec)
      +us = Lk.Sets(go, t)
      +ps = Lk.Words(b, x, U32.add(idle, 1), Bool.pick(U32, go, Lk.Alone(x, t), solo), parked)
      +ys = L.Puts(V.Un(us, rs), ws)
      +ld = lands(go, ws, rs, t, r, hs, ro)
      +reg = Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Reg(s)), Me.Read(cs, 0, Reg(s)), Some{sa}, k1, ha)
      (ds, (Equal.trans(End(), T.Code(Dt.Rest(), n, v0, b0), T.Code(Dt.Last(), n, ys, ds), Some{Me.St{ys, ds}}, Equal.cong(End(), End(), m => T.Goes(m, Dt.Last(), n), T.Code(G.Work.start(), n, v0, b0), Some{Me.St{ys, ds}}, run), over(go, n, ys, ds, s, sa, ld, R.base(us, ws, Lk.Facts(s, b, wish), ps, ds, rs, s, r, su), reg)),
        (ld, (R.all.of(us, ws, Lk.Facts(s, b, wish), ps, ds, rs, s, su), (k1, k2)))))

# The state behind a lane that comes to another call
# ==================================================
#
# For each kind of jump. The lane has the space s2 then, with its places as before; for the first lane the end of the memory may be higher. The state keeps the words of its own memory: what the lane wrote in its places
# is only in the memory that the lane sees (Start.now of ./lanes_lane_call.bend).
#
#   Shift         from the space s to the space s2
#   Moves         what the lane did in the buffers: it wrote its own places and the links ls of its slice
#   rest          LEMMA: all that is not of the lane stays, by Rest.law of ./lanes_rest_all.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_lane.bend as La
import ./lanes_goes.bend as Go
import ./lanes_goes_skips.bend as Gs
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_enter_step.bend as Es
import ./lanes_first_step.bend as Fz
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Ahe
import ./lanes_rest_all.bend as Al
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_memory.bend as Rm
import ./lanes_rest_told_only.bend as To
import ./lanes_enter_first.bend as Ef
import ./lanes_room_state.bend as Rs
import ./lanes_room_rest.bend as Rr2

def Lanes() -> Data:
  List<&2, S.Lane>

def Now(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s2: S.Space) -> S.Cells:
  S.Cells{m, shown, notes, P.Lanes.put(ss, l, s2)}

def Shift(+g: N.Prog, +q: Ss.Fix, +l: Nat, +ck: Maybe<&2, Ss.Call>, +s: S.Space, +s2: S.Space) -> Data:
  Gc.And(Go.Same(s, s2), Gc.And(Go.Regs.go(N.Prog.layout(g), q, ck, l, Go.Space.regs(s), Go.Space.regs(s2)), Gc.Alt({l == 0n : Nat}, {N.Space.last(s2) == N.Space.last(s) : Nat})))

# The places
# ----------

def spans.same(+y: Rt.Layout, s: S.Space, s2: S.Space, a: Go.Same(s, s2), e: {N.Space.last(s2) == N.Space.last(s) : Nat}) -> {S.Space.spans(y, s2) == S.Space.spans(y, s) : H.Spots()}:
  match s s2 a e:
    case S.Space{+start, +lim, +base, +old, +r, +w} S.Space{+start2, +lim2, +base2, +old2, +r2, +w2} Tuple{e1, Tuple{e2, Tuple{e3, e4}}} +e:
      %Equal.sym(Nat, start2, start, e1) : {S.Space.spans(y, S.Space{_, lim2, base2, old2, r2, w2}) == S.Space.spans(y, S.Space{start, lim, base, old, r, w}) : H.Spots()}
      %Equal.sym(Nat, lim2, lim, e2) : {S.Space.spans(y, S.Space{start, _, base2, old2, r2, w2}) == S.Space.spans(y, S.Space{start, lim, base, old, r, w}) : H.Spots()}
      %Equal.sym(Nat, base2, base, e3) : {S.Space.spans(y, S.Space{start, lim, _, old2, r2, w2}) == S.Space.spans(y, S.Space{start, lim, base, old, r, w}) : H.Spots()}
      %Equal.sym(Nat, old2, old, e4) : {S.Space.spans(y, S.Space{start, lim, base, _, r2, w2}) == S.Space.spans(y, S.Space{start, lim, base, old, r, w}) : H.Spots()}
      Equal.cong(Nat, H.Spots(), z => [Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old, Nat.sub(z, old)}], Gc.Regs.end(r2), Gc.Regs.end(r), e)

def last.same(+j: Nat, +a: Nat, +b: Nat, h: Gc.Alt({1n+j == 0n : Nat}, {a == b : Nat})) -> {a == b : Nat}:
  match h:
    case Inl{z}:
      K.zero.succ({a == b : Nat}, j, Equal.sym(Nat, 1n+j, 0n, z))
    case Inr{e}:
      e

def own.same(+y: Rt.Layout, +ss: Lanes(), +j: Nat, +s: S.Space, +s2: S.Space, of: Ap.Of(ss, 1n+j, s), a: Go.Same(s, s2), e: Gc.Alt({1n+j == 0n : Nat}, {N.Space.last(s2) == N.Space.last(s) : Nat})) -> {Re.Own.spans(P.Lanes.put(ss, 1n+j, s2), 1n+j, y) == Re.Own.spans(ss, 1n+j, y) : H.Spots()}:
  Rs.own.same(ss, y, 1n+j, s, s2, of, spans.same(y, s, s2, a, last.same(j, N.Space.last(s2), N.Space.last(s), e)))

def order.go(+y: Rt.Layout, s: S.Space, s2: S.Space, a: Go.Same(s, s2), h: Es.Order(y, s)) -> Es.Order(y, s2):
  match s s2 a h:
    case S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, +r2, +lay2} Tuple{e1, Tuple{e2, Tuple{e3, e4}}} h:
      %Equal.sym(Nat, start2, start, e1) : Es.Order(y, S.Space{_, lim2, base2, old2, r2, lay2})
      %Equal.sym(Nat, lim2, lim, e2) : Es.Order(y, S.Space{start, _, base2, old2, r2, lay2})
      %Equal.sym(Nat, base2, base, e3) : Es.Order(y, S.Space{start, lim, _, old2, r2, lay2})
      %Equal.sym(Nat, old2, old, e4) : Es.Order(y, S.Space{start, lim, base, _, r2, lay2})
      h

# The step
# --------

def wrote.none(+m: H.Mem(), +ls: H.Spots()) -> S.Wrote(m, m, ls):
  (Nil{}, ({==}, Unit{}))

def cells(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +le: Gc.Le(1n+l, 64n), +of: Ap.Of(ss, l, s), sa: Go.Same(s, s2), +h: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), h2: S.Cells.fine(y, Now(m, shown, notes, ss, l, s2)), +od: N.Spaces.order(ss, y), +fw: N.Spaces.few(ss)) ->
  Re.Cells.step(y, l, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, Now(m, shown, notes, ss, l, s2)):
  +o0 = {Rr2.space.order(y, ss, l, s, of, od) : Es.Order(y, s)}
  ((h, h2), (((Nil{}, ({==}, Unit{})), Equal.sym(Lanes(), P.Lanes.less(P.Lanes.put(ss, l, s2), l), P.Lanes.less(ss, l), Es.put.less(ss, l, s2))),
    ((((Nil{}, (notes, ({==}, (Unit{}, To.had.self(notes))))), (%Equal.sym(H.Spots(), List.append(&2, Gc.Spot, notes, Nil{}), notes, To.nil.app(notes)) : Re.All.had(notes, _); To.had.self(notes))), (Unit{}, Unit{})), ((Es.put.order(ss, y, l, s2, order.go(y, s, s2, sa, o0), od), Es.put.few(ss, l, s2, le, fw)),
      wrote.none(m, List.append(&2, Gc.Spot, Re.Own.spans(ss, l, y), Nil{}))))))

def step(+g: N.Prog, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +of: Ap.Of(ss, l, s), sa: Go.Same(s, s2), +kp: Sa.Keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, Nil{}, ls, Nil{}), u, w), +lf: Re.Links.fine(ls),
  en: Re.Ends.right(l, g, Now(m, shown, notes, ss, l, s2), w), +mf: Re.Memory.fits(u), +h: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), h2: S.Cells.fine(N.Prog.layout(g), Now(m, shown, notes, ss, l, s2)), +od: N.Spaces.order(ss, N.Prog.layout(g)), +fw: N.Spaces.few(ss)) ->
    Re.Step(g, l, Nil{}, ls, Nil{}, S.Cells{m, shown, notes, ss}, Now(m, shown, notes, ss, l, s2), u, w):
  +sz = {Rr.size.keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, Nil{}, ls, Nil{}), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
  ((hl, ro), (kp, (cells(N.Prog.layout(g), m, shown, notes, ss, l, s, s2, hl, of, sa, h, h2, od, fw), ((Inl{{==}}, Unit{}), (lf, (en, Fz.fits.of(u, w, sz, mf)))))))

# The memory of the first lane
# ----------------------------

# LEMMA: the clause on the memory, for the cells behind the turn, in the same buffers
def memory(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +lay: Gc.Layout.fine(N.Prog.layout(g)), +of: Ap.Of(ss, l, s), sh: Shift(g, q, l, ck, s, s2), +h: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}),
  now: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, bs, mo, ck)) -> N.Memory.now(g, q, Now(m, shown, notes, ss, l, s2), bs, mo, ck):
  match sh:
    case Tuple{+sa, Tuple{+rg, _}}:
      Go.called(g, q, l, m, shown, notes, ss, m, notes, s, s2, 0n, bs, bs, mo, ck, lay, h, of, sa, rg, wrote.none(m, Tu.Own(N.Prog.layout(g), l, s, notes, 0n)), Go.had.refl(notes), Tu.spares.refl(ck, N.Prog.layout(g), m), Gs.links.refl(Tu.Marks(), bs, N.Prog.two(g)), Gs.quiet.refl(N.Prog.layout(g), notes, ss, bs), now)

# a lane with a place of its own is there in the mode of the checkpoint only
def Called(l: Nat, +ck: Maybe<&2, Ss.Call>) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Rs.Some.call(ck)

def grows.lane(l: Nat, +g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +ck: Maybe<&2, Ss.Call>, of: Ap.Of(ss, l, s), sh: Shift(g, q, l, ck, s, s2), hk: Called(l, ck)) -> Ro.Grows.lane(l, g, q, Nil{}, S.Cells{m, shown, notes, ss}, Now(m, shown, notes, ss, l, s2), ck):
  match l of sh hk:
    case 0n _ _ _:
      Unit{}
    case 1n++j of Tuple{sa, Tuple{_, e}} hk:
      +y = N.Prog.layout(g)
      +os = {Re.Own.spans(ss, 1n+j, y) : H.Spots()}
      +oe = {own.same(y, ss, j, s, s2, of, sa, e) : {Re.Own.spans(P.Lanes.put(ss, 1n+j, s2), 1n+j, y) == os : H.Spots()}}
      (hk, ((%Equal.sym(H.Spots(), Re.Own.spans(P.Lanes.put(ss, 1n+j, s2), 1n+j, y), os, oe) : P.Cover(_, List.append(&2, Gc.Spot, os, Nil{})); Rs.cover.app(os, Nil{})),
        ((%Equal.sym(H.Spots(), Re.Own.spans(P.Lanes.put(ss, 1n+j, s2), 1n+j, y), os, oe) : P.Cover(Re.Places.rest(_), List.append(&2, Gc.Spot, Re.Places.rest(os), Nil{})); Rs.cover.app(Re.Places.rest(os), Nil{})), Unit{})))

# as moved of ./lanes_rest_memory.bend, for the first lane and without a checkpoint too
def moved(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, Nil{}, ls, Nil{}, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), up: E.Ends.up(u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +q: Ss.Fix, +mo: U32, ck: Maybe<&2, Ss.Call>,
  h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, ck)) -> N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, ck):
  match ck h:
    case None{} Tuple{+b, Tuple{+a, Tuple{k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{_, to}}}}}}}:
      +cs = {S.Cells{m, shown, ns, ss} : S.Cells}
      (b, (Tu.none.at(g, q, cs, cs, u, w, b, Rm.same(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.ground(), 0, {==}, Rm.none.link(g, q, cs, u, b, a)), a), (k, ((n, (Wo.first(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)),
        (Wo.first(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (Rm.rests.link(ss, g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, mo, None{}, b, rs1), (Unit{}, Tu.spares.told(g, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, Tu.spares.refl(None{}, N.Prog.layout(g), m), to))))))))
    case Some{+c} h:
      Rs.moved(g, l, Nil{}, ls, m, shown, ns, ss, cs2, u, w, st, mi, re, up, lo, q, mo, c, h)

def check(l: Nat, +g: N.Prog, +q: Ss.Fix, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +lay: Gc.Layout.fine(N.Prog.layout(g)), +of: Ap.Of(ss, l, s), sh: Shift(g, q, l, ck, s, s2), +h: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}),
  +st: Re.Step(g, l, Nil{}, ls, Nil{}, S.Cells{m, shown, notes, ss}, Now(m, shown, notes, ss, l, s2), u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), up: E.Ends.up(u, w), +now: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, u, mo, ck)) -> Ro.Check.right(l, g, q, Now(m, shown, notes, ss, l, s2), w, mo, ck):
  match l of sh st:
    case 0n +of sh +st:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +c2 = {Now(m, shown, notes, ss, 0n, s2) : S.Cells}
      Rs.check.of(g, q, c2, w, mo, ck, memory(g, q, m, shown, notes, ss, 0n, s, s2, w, mo, ck, lay, of, sh, h, (moved(g, 0n, ls, m, shown, notes, ss, c2, u, w, st, mi, re, up, Ahe.above(N.Prog.layout(g), lay), q, mo, ck, Rs.check.of(g, q, cs, u, mo, ck, now)), Rs.pages.of(g, q, cs, u, mo, ck, now))))
    case 1n+_ _ _ _:
      Unit{}

def alone(l: Nat, +g: N.Prog, +r: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s2: S.Space, +u: Mm.Buffers) -> Ro.Alone.right(l, g, r, Nil{}, S.Cells{m, shown, notes, ss}, Now(m, shown, notes, ss, l, s2), u):
  match l:
    case 0n:
      (s2, Ef.of(ss, 0n, s2))
    case 1n+_:
      Inl{{==}}

# The state
# ---------

def Moves(+g: N.Prog, +q: Ss.Fix, +l: Nat, +ls: List<&2, U32>, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ap.Of(ss, l, s), Gc.And(Shift(g, q, l, ck, s, s2), Gc.And(Called(l, ck), S.Cells.fine(N.Prog.layout(g), Now(m, shown, notes, ss, l, s2))))),
    Gc.And(Gc.And(Sa.Keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, Nil{}, ls, Nil{}), u, w), Gc.And(Re.Links.fine(ls), Re.Links.miss(ls))), Gc.And(Re.Ends.right(l, g, Now(m, shown, notes, ss, l, s2), w), Gc.And(Re.Echo.over(g, l, Nil{}, ls, u, w), Gc.And(Re.Back.fine(l, g, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, u), Re.Memory.fits(u))))))

def shift.same(+g: N.Prog, +q: Ss.Fix, +l: Nat, +ck: Maybe<&2, Ss.Call>, +s: S.Space, +s2: S.Space, h: Shift(g, q, l, ck, s, s2)) -> Go.Same(s, s2):
  (a, _) = h
  a

def rest.of(rule: Al.Rest.law(), +nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +w0: Nat, +mo: U32, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lay: Gc.Layout.fine(N.Prog.layout(g)), up: E.Ends.up(u, w), mv: Moves(g, q, l, ls, N.All.check(a), m, shown, notes, ss, s, s2, u, w),
  has: Rr2.Has(g, q, a, S.Cells{m, shown, notes, ss}, u, mo), +body: La.Body.far(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c), reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c)) ->
    Gc.And(Al.Body.but(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, Now(m, shown, notes, ss, l, s2), w, mo, p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, Now(m, shown, notes, ss, l, s2), w, mo, p, k, c)):
  ((+of, (+sh, (+hk, +f2))), ((+kp, (+lf, +mi)), (+en, (+ov, (+ba, +mf))))) = mv
  (+h, (+re, (+od, (+fw, (_, (+no, +me)))))) = has
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  +c2 = {Now(m, shown, notes, ss, l, s2) : S.Cells}
  +ck = N.All.check(a)
  +sz = {Rr.size.keeps(Re.Zones(g, l, cs, Nil{}, ls, Nil{}), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
  +st = {step(g, ls, m, shown, notes, ss, l, s, s2, u, w, hl, ro, of, shift.same(g, q, l, ck, s, s2, sh), kp, lf, en, mf, h, f2, od, fw) : Re.Step(g, l, Nil{}, ls, Nil{}, cs, c2, u, w)}
  rule(nr)(g)(q)(s0)(r)(e0)(wd)(l)(Nil{})(ls)(Nil{})(cs)(c2)(u)(w)(a)(w0)(mo)(p)(k)(c)(hw)(h0)(hr)(st)(mi)(ba)(ov)((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(Rr2.ids(a, cs, no))(Rr2.ids(a, c2, no))(To.new(g, Nil{}, cs, u, w, sz, re, Unit{}, Fz.fits.of(u, w, sz, mf)))(
    Inr{(Rs.pages.of(g, q, c2, u, mo, ck, memory(g, q, m, shown, notes, ss, l, s, s2, u, mo, ck, lay, of, sh, h, me)), grows.lane(l, g, q, m, shown, notes, ss, s, s2, ck, of, sh, hk))})(alone(l, g, r, m, shown, notes, ss, s2, u))(
      check(l, g, q, ls, m, shown, notes, ss, s, s2, u, w, mo, ck, lay, of, sh, h, st, mi, re, up, me))(body)(reads)

# LEMMA
def rest(rule: Al.Rest.law(), +nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +w0: Nat, +mo: U32, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lay: Gc.Layout.fine(N.Prog.layout(g)), up: E.Ends.up(u, w), mv: Moves(g, q, l, ls, N.All.check(a), m, shown, notes, ss, s, s2, u, w),
  +body: La.Body.far(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c), reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c)) ->
    Gc.And(Al.Body.but(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, Now(m, shown, notes, ss, l, s2), w, mo, p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, Now(m, shown, notes, ss, l, s2), w, mo, p, k, c)):
  rest.of(rule, nr, g, q, s0, r, e0, wd, l, ls, m, shown, notes, ss, s, s2, u, w, a, w0, mo, p, k, c, hw, h0, hr, hl, ro, lay, up, mv, Rr2.has(nr, g, q, s0, r, e0, wd, l, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c, body), body, reads)

# End.law of ./lanes_lane.bend, but for the measure
# =================================================
#
# A lane saved its words, and the state is Open. When it ends, the state after it holds: N.Within, M.Fits and the lengths of the buffers. How far the first lane is in its call (Since) and what the lane did (Went) of ./lanes_went.bend speak
# of the words at the end too: that they stay is the named premise Still.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/assign.bend as A
import ./lanes_owner.bend as Ob
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_end_vars.bend as Va
import ./lanes_end_lanes.bend as La
import ./lanes_end_shown.bend as Shn
import ./lanes_end_first.bend as Fw
import ./lanes_end_near.bend as Ne
import ./lanes_end_count.bend as Co
import ./lanes_end_code.bend as Cc
import ./lanes_end_banks.bend as Ba
import ./lanes_end_one.bend as On
import ./lanes_end_says.bend as Sa
import ./lanes_still_state.bend as As
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_end_ran.bend as Ra
import ./lanes_end_host.bend as Ho
import ./lanes_end_ids.bend as Id
import ./lanes_end_stay.bend as Stay
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_end_rests.bend as Re
import ./lanes_end_pages.bend as Pg
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/banks.bend as Bk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_end_from.bend as Fm
import ./lanes_end_few.bend as Few
import ./lanes_end_helper.bend as He
import ./lanes_end_root.bend as Root
import ./lanes_still_end.bend as E
import ./lanes_end_other.bend as Ot
import ./lanes_boots.bend as Boots
import ./lanes_end_join.bend as J
import ./lanes_end_joins.bend as J1
import ./lanes_went.bend as We

def Vs() -> Data:
  List<&2, U32>

# What the lane has in its variables
# ----------------------------------

def Vars(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(L.Room(vs), Gc.And(Et.Longs(two, bs), Gc.And(Ef.Fix(l, two, b, w, vs), Gc.And(Fm.Stays(Lane.Words.code(l), Gr.U(l), vs, bs), Fm.Stays(Lane.Lo.code(l), Gr.U(l), vs, bs)))))

def two.read(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a

def whole(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> M.Whole(bs, 1):
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}:
      a

def wide(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> Ba.Pow2(w):
  match d h:
    case M.Disp{+n, _, _} Tuple{+e, _}:
      %Equal.sym(Nat, w, M.Wide(n), e) : Ba.Pow2(_)
      Ba.width(U32.log2(Gr.U(n)))

def pow.low(c: Nat, h: Gc.Le(c, 6n)) -> Gc.Le(Bn.Pow(c), 64n):
  match c h:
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
    case 7n+(+p) h:
      K.ff(Gc.Le(Bn.Pow(7n+p), 64n), h)

def read.back(+k: U32, +i: U32, +x: Maybe<&2, U32>, +bs: Mm.Buffers, +yb: Mm.Buffers, +e: Sc.Buffer.same(yb, bs, k), h: {Me.Read(yb, k, i) == x : Maybe<&2, U32>}) -> {Me.Read(bs, k, i) == x : Maybe<&2, U32>}:
  (%e : {Maybe.bind(&2, Mm.Buffer, U32, _, m => Me.Read.of(m, i)) == x : Maybe<&2, U32>}; h)

def vars.of(+d: M.Disp, +l: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rn: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +ft: M.Fits(d, two, w, yb),
  h: Gc.And(Gc.And({Me.Code.run(Lane.Fixed.code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, Gc.And(Fm.Stays(Lane.Words.code(l), Gr.U(l), vs, bs), Gc.And(Ef.Has(vs, G.Bank(), N.Other(Me.Bit(r))), Gc.And(Ef.Has(vs, G.Vars(), Gr.U(w)), {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat})))), Fm.Stays(Lane.Lo.code(l), Gr.U(l), vs, bs))) -> Gc.And(Le.Enough(vs), Vars(l, two, Bool.not(r), w, vs, bs)):
  match h:
    case ((+fx, (+wo, (+hb, (+hw, +ln)))), +lc):
      +en = {Fm.enough(d, vs, ln) : Le.Enough(vs)}
      +rm = {Le.room(vs, en) : L.Room(vs)}
      +h3 = {read.back(3, 4, Some{Gr.U(two)}, bs, yb, Dr.dry(Lane.Save.code(), 3, {==})(Gr.U(l))(vs)(bs)(yv)(yb)(rn), two.read(d, two, w, yb, ft)) : {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}}
      (en, (rm, (Et.longs.move(two, yb, bs, Equal.sym(Maybe<&2, U32>, W.Size(yb, 0), W.Size(bs, 0), Sz.sizes(Lane.Save.code(), 0, {==})(Gr.U(l))(vs)(bs)(yv)(yb)(rn)), Et.longs(d, two, w, yb, ft)),
        (Fm.fix.of(l, two, Bool.not(r), w, vs, (%Bk.other(r) : Ef.Has(vs, G.Bank(), _); hb), hw, Ef.four(l, two, vs, bs, rm, hl, h3, fx)), (wo, lc)))))

# The state after the lane
# ------------------------

def Done(+t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +r: Bool, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(Vs(), xv => {Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}), Gc.And(As.Ended(l, r, N.Turn.two(t), yb, z), N.Within(t, 1n+l, w0, a, z)))

def lane.lt(+l: Nat, +c: Nat, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c))) -> {U32.is_lt(Gr.U(l), Gr.U(Bn.Pow(c))) == True{} : Bool}:
  +w = {Bn.Pow(c) : Nat}
  +hw = {pow.low(c, hc) : Gc.Le(w, 64n)}
  Sv.u.lt(l, w, Nu.fits.le(Nm.n32(), l, 64n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, w, 64n, hl, hw)), {==}), Nu.fits.le(Nm.n32(), w, 64n, hw, {==}), K.le.lt(l, w, hl))

def helper.done(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +i: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+i, Bn.Pow(c)), +op: Lane.Open(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => J.Helped(i, N.Prog.two(g), r, Bn.Pow(c), vs, bs, yb, z))) -> Hp.Ex(Mm.Buffers, z => Done(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, r, vs, bs, yb, z)):
  match h:
    case (+z, ((+run, (+an, +tk)), (+q, (+en, (+jo, (+rd, (+cs, +kn))))))):
      +w = {Bn.Pow(c) : Nat}
      +two = {N.Prog.two(g) : Nat}
      +bk = {Ba.banks(1n+i, r, Me.Bit(r), two, w, yb, z, hl, (c, (hc, {==})), an, J.banks.open(g, q0, s, Me.Bit(r), e, w, 1n+i, w0, a, yb, op), tk) : N.Banks.now(z, two, Me.Bit(r), 2n+i, w)}
      (z, (run, (an, E.within(g, q0, s, r, e, w, 1n+i, w0, a, yb, z, an, hl, pow.low(c, hc), J.helper.tells(g, q0, s, r, e, w, i, w0, a, yb, z, q, en, jo, rd, cs, bk, J.epoch.open(E.Turn(g, q0, s, r, e, w), i, w0, a, yb, op), kn), op))))

def question(+t: N.Turn, +w0: Nat, +a: S.All, +yb: Mm.Buffers, h: Lane.Open(t, 0n, w0, a, yb)) -> Lane.Question.open(yb, N.Turn.two(t)):
  match h:
    case ((_, x), _):
      x

def first.done(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n, Bn.Pow(c)), +sm: Sw.Small(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +op: Lane.Open(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => J1.Led(N.Prog.two(g), r, c, vs, bs, yb, z))) -> Hp.Ex(Mm.Buffers, z => Done(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, a, r, vs, bs, yb, z)):
  match h:
    case (+z, ((+run, (+an, +tk)), (+q, (+en, (+jo, (+rd, (+cs, (+wo, (+v, (+kn, +ho)))))))))):
      +w = {Bn.Pow(c) : Nat}
      +two = {N.Prog.two(g) : Nat}
      +bk = {Ba.banks(0n, r, Me.Bit(r), two, w, yb, z, hl, (c, (hc, {==})), an, J.banks.open(g, q0, s, Me.Bit(r), e, w, 0n, w0, a, yb, op), tk) : N.Banks.now(z, two, Me.Bit(r), 1n, w)}
      (z, (run, (an, E.within(g, q0, s, r, e, w, 0n, w0, a, yb, z, an, hl, pow.low(c, hc), J1.first.tells(g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, wo, v, sm, vw, bk, question(E.Turn(g, q0, s, r, e, w), w0, a, yb, op), kn, ho), op))))

def fix.vars(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, h: Vars(l, two, b, w, vs, bs)) -> Ef.Fix(l, two, b, w, vs):
  match h:
    case (_, (_, (a, _))):
      a

def width.has(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), h: Ef.Fix(l, two, b, w, vs)) -> Ef.Has(vs, G.Vars(), Gr.U(w)):
  match h:
    case (_, (_, (_, (_, (_, (_, a)))))):
      a

def first.vars(+two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, h: Vars(0n, two, b, Bn.Pow(c), vs, bs)) -> J1.Vars.first(two, b, c, vs, bs):
  match h:
    case (a, (d, (f, (k, _)))):
      (a, (d, (f, k)))

# LEMMA. For each lane
def done(l: Nat, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +wh: M.Whole(yb, 1), +rn: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +en: Le.Enough(vs), +va: Vars(l, N.Prog.two(g), Bool.not(r), Bn.Pow(c), vs, bs),
  +op: Lane.Open(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, a, yb)) -> Hp.Ex(Mm.Buffers, z => Done(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, a, r, vs, bs, yb, z)):
  match l:
    case 0n:
      +two = {N.Prog.two(g) : Nat}
      +sm = {Et.small(two, yb, g0) : Sw.Small(two)}
      +vw = {Re.view(0n, two, yb, {==}, g0) : Root.View(two, yb)}
      +fx = {fix.vars(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, va) : Ef.Fix(0n, two, Bool.not(r), Bn.Pow(c), vs)}
      first.done(g, q0, s, r, e, c, w0, a, vs, bs, yb, hc, hl, sm, vw, op, J1.led(two, r, c, vs, bs, yb, hc, g0, wh, first.vars(two, Bool.not(r), c, vs, bs, va),
        Ra.half(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, yv, yb, {==}, lane.lt(0n, c, hc, hl), width.has(0n, two, Bool.not(r), Bn.Pow(c), vs, fx), Few.first(g, q0, s, Me.Bit(r), e, Bn.Pow(c), w0, a, yb, sm, vw, op), en, fx, g0, rn)))
    case 1n++i:
      +two = {N.Prog.two(g) : Nat}
      +w = {Bn.Pow(c) : Nat}
      +hi = {K.le.trans(2n+i, w, 64n, hl, pow.low(c, hc)) : Gc.Le(2n+i, 64n)}
      +sm = {Et.small(two, yb, g0) : Sw.Small(two)}
      +fx = {fix.vars(1n+i, two, Bool.not(r), w, vs, bs, va) : Ef.Fix(1n+i, two, Bool.not(r), w, vs)}
      helper.done(g, q0, s, r, e, c, i, w0, a, vs, bs, yb, hc, hl, op, J.helped(i, two, r, w, vs, bs, yb, hi, g0, wh, va,
        Ra.half(1n+i, two, Bool.not(r), w, vs, bs, yv, yb, hi, lane.lt(1n+i, c, hc, hl), width.has(1n+i, two, Bool.not(r), w, vs, fx), Few.other(g, q0, s, Me.Bit(r), e, w, i, w0, a, yb, hi, sm, op), en, fx, g0, rn)))

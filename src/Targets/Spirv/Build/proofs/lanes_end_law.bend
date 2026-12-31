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

# Only the first lane writes At.short at its end: 2 when it was 1, and it asks the host for memory then
def Short(+l: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Link.is(yb, two, G.At.short(), p), S.Link.is(z, two, G.At.short(), q)), Gc.Alt({p == q : U32}, Gc.And({l == 0n : Nat}, Gc.And({p == 1 : U32}, {q == 2 : U32}))))))

def short.pick(b: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +st: U32, +q: U32, +e: {Ho.Ask(st, q) == b : Bool}, +a: S.Link.is(yb, two, G.At.short(), q), +d: S.Link.is(z, two, G.At.short(), Bool.pick(U32, b, 2, q))) -> Short(0n, two, yb, z):
  match b:
    case True{}:
      (q, (2, ((a, d), Inr{({==}, (No.eq.of(q, 1, K.and.l(U32.is_eq(q, 1), U32.is_eq(st, 0), e)), {==}))})))
    case False{}:
      (q, (q, ((a, d), Inl{{==}})))

def short.first(+r: Bool, +two: Nat, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, w: Fw.Words, v: Fw.Vals, +z: Mm.Buffers, h: J1.Hosts(two, r, c, yb, cs, w, v, z)) -> Short(0n, two, yb, z):
  match w v h:
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m2, +tn, +lf, +ag, +en} Tuple{Tuple{Tuple{+c0, Tuple{+c3, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l47, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l54, Tuple{+l55, Tuple{_, Tuple{+l100, Tuple{+l89, _}}}}}}}}}}}}}}}}}}}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+h89, _}}}}}, _}}, _}:
      short.pick(Ho.Ask(st, q), two, yb, z, st, q, {==}, Ob.link(yb, two, G.At.short(), q, l89), h89)

def short.other.at(+i: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +an: As.Ended(1n+i, r, two, yb, z), h: Et.There(0n, two, yb, Nat.add(Sl.Slice.links(two), 89n))) -> Short(1n+i, two, yb, z):
  match h:
    case (+x, a):
      +l = {Fm.link.to(two, yb, 89n, x, a) : S.Link.is(yb, two, G.At.short(), x)}
      (x, (x, ((l, Q.link.at(Nat.is_eq(0n, 1n+i), r, two, yb, z, 89n, x, As.first(1n+i, r, two, yb, z, an), {==}, {==}, l)), Inl{{==}})))

def short.other(+i: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +g: Et.Longs(two, yb), +an: As.Ended(1n+i, r, two, yb, z)) -> Short(1n+i, two, yb, z):
  short.other.at(i, r, two, yb, z, an, Et.there(0n, two, yb, Nat.add(Sl.Slice.links(two), 89n), {==}, Sl.link.word(two, 89n, {==}), g))

def Done(+t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +r: Bool, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(Vs(), xv => {Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}), Gc.And(As.Ended(l, r, N.Turn.two(t), yb, z), Gc.And(Short(l, N.Turn.two(t), yb, z), N.Within(t, 1n+l, w0, a, z))))

def lane.lt(+l: Nat, +c: Nat, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c))) -> {U32.is_lt(Gr.U(l), Gr.U(Bn.Pow(c))) == True{} : Bool}:
  +w = {Bn.Pow(c) : Nat}
  +hw = {pow.low(c, hc) : Gc.Le(w, 64n)}
  Sv.u.lt(l, w, Nu.fits.le(Nm.n32(), l, 64n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, w, 64n, hl, hw)), {==}), Nu.fits.le(Nm.n32(), w, 64n, hw, {==}), K.le.lt(l, w, hl))

def helper.done(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +i: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+i, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +op: Lane.Open(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => J.Helped(i, N.Prog.two(g), r, Bn.Pow(c), vs, bs, yb, z))) -> Hp.Ex(Mm.Buffers, z => Done(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+i, w0, a, r, vs, bs, yb, z)):
  match h:
    case (+z, ((+run, (+an, +tk)), (+q, (+en, (+jo, (+rd, (+cs, +kn))))))):
      +w = {Bn.Pow(c) : Nat}
      +two = {N.Prog.two(g) : Nat}
      +bk = {Ba.banks(1n+i, r, Me.Bit(r), two, w, yb, z, hl, (c, (hc, {==})), an, J.banks.open(g, q0, s, Me.Bit(r), e, w, 1n+i, w0, a, yb, op), tk) : N.Banks.now(z, two, Me.Bit(r), 2n+i, w)}
      (z, (run, (an, (short.other(i, r, two, yb, z, g0, an), E.within(g, q0, s, r, e, w, 1n+i, w0, a, yb, z, an, hl, pow.low(c, hc), J.helper.tells(g, q0, s, r, e, w, i, w0, a, yb, z, q, en, jo, rd, cs, bk, J.epoch.open(E.Turn(g, q0, s, r, e, w), i, w0, a, yb, op), kn), op)))))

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
      (z, (run, (an, (short.first(r, two, c, yb, cs, wo, v, z, ho), E.within(g, q0, s, r, e, w, 0n, w0, a, yb, z, an, hl, pow.low(c, hc), J1.first.tells(g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, wo, v, sm, vw, bk, question(E.Turn(g, q0, s, r, e, w), w0, a, yb, op), kn, ho), op)))))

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
      helper.done(g, q0, s, r, e, c, i, w0, a, vs, bs, yb, hc, hl, g0, op, J.helped(i, two, r, w, vs, bs, yb, hi, g0, wh, va,
        Ra.half(1n+i, two, Bool.not(r), w, vs, bs, yv, yb, hi, lane.lt(1n+i, c, hc, hl), width.has(1n+i, two, Bool.not(r), w, vs, fx), Few.other(g, q0, s, Me.Bit(r), e, w, i, w0, a, yb, hi, sm, op), en, fx, g0, rn)))

# The other parts of the state
# ----------------------------

def size.move(+k: U32, +yb: Mm.Buffers, +z: Mm.Buffers, +e: Sc.Buffer.same(z, yb, k)) -> {W.Size(z, k) == W.Size(yb, k) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, b => W.Size.of(b), Mm.Buffers.at(z, k), Mm.Buffers.at(yb, k), e)

def whole.move(+k: U32, +yb: Mm.Buffers, +z: Mm.Buffers, +e: Sc.Buffer.same(z, yb, k), h: M.Whole(yb, k)) -> M.Whole(z, k):
  match h:
    case (+n, (a, b)):
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(z, k), W.Size(yb, k), Some{n}, size.move(k, yb, z, e), a), b))

def fits(d: M.Disp, +two: Nat, +w: Nat, +l: Nat, +r: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +an: As.Ended(l, r, two, yb, z), +e: {W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, sh: Sc.Shared.same(z, yb), h: M.Fits(d, two, w, yb)) -> M.Fits(d, two, w, z):
  match d sh h:
    case M.Disp{+n, +size, +k} Tuple{s1, Tuple{s2, s3}} Tuple{h1, Tuple{h2, Tuple{Tuple{a, b}, Tuple{h3, Tuple{h4, Tuple{Tuple{+t, Tuple{x, y}}, Tuple{w1, w2}}}}}}}:
      (h1, (h2, ((Equal.trans(Maybe<&2, U32>, W.Size(z, 0), W.Size(yb, 0), Some{size}, e, a), b), (h3, (read.back(3, 4, Some{Gr.U(two)}, z, yb, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 3), Mm.Buffers.at(yb, 3), s3), h4),
        ((t, (Q.control(Nat.is_eq(0n, l), r, two, yb, z, 2n, t, As.first(l, r, two, yb, z, an), {==}, {==}, x), y)), (whole.move(1, yb, z, s1, w1), whole.move(2, yb, z, s2, w2))))))))

def sizes(+b0: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +e: {W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, sh: Sc.Shared.same(z, yb), h: Boots.Sizes(b0, yb)) -> Boots.Sizes(b0, z):
  match sh h:
    case Tuple{s1, Tuple{s2, s3}} Tuple{h0, Tuple{h1, Tuple{h2, h3}}}:
      (Equal.trans(Maybe<&2, U32>, W.Size(z, 0), W.Size(yb, 0), W.Size(b0, 0), e, h0), (Equal.trans(Maybe<&2, U32>, W.Size(z, 1), W.Size(yb, 1), W.Size(b0, 1), size.move(1, yb, z, s1), h1),
        (Equal.trans(Maybe<&2, U32>, W.Size(z, 2), W.Size(yb, 2), W.Size(b0, 2), size.move(2, yb, z, s2), h2), Equal.trans(Maybe<&2, U32>, W.Size(z, 3), W.Size(yb, 3), W.Size(b0, 3), size.move(3, yb, z, s3), h3))))

def near.shared(+l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, h: As.Ended(l, r, two, yb, z)) -> Gc.And({W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, Sc.Shared.same(z, yb)):
  match h:
    case (_, (a, (b, _))):
      (a, b)

def Hr(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers) -> Lane.Here:
  Lane.Here{N.Turn{g, q0, s, r, e, w}, d, l, w0, most, a, j, b0}

# PREMISE, named. What a lane writes at its end changes neither how far the first lane is nor what the lane did. When the first lane asks for memory at its end, the answer of the host is one more thing before its next call, and At.short counts
# more than the turns: so k is another number than i then
def Still(+h: Lane.Here) -> Type:
  @+b: S.All -> @+i: Nat -> @+yb: Mm.Buffers -> @+z: Mm.Buffers -> As.Ended(Lane.Here.l(h), U32.is_eq(Lane.Turn.r(Lane.Here.t(h)), 1), Lane.Here.two(h), yb, z) -> Short(Lane.Here.l(h), Lane.Here.two(h), yb, z) ->
    Lane.Open(Lane.Here.t(h), Lane.Here.l(h), Lane.Here.w0(h), b, yb) -> N.Within(Lane.Here.t(h), 1n+Lane.Here.l(h), Lane.Here.w0(h), b, z) ->
      We.Since(Lane.Here.t(h), Lane.Here.most(h), b, i, yb) -> We.Went(Lane.Here.t(h), Lane.Here.l(h), Lane.Here.a(h), Lane.Here.j(h), Lane.Here.bs(h), b, i, yb) ->
        Hp.Ex(Nat, k => Gc.And(We.Since(Lane.Here.t(h), Lane.Here.most(h), b, k, z), We.Went(Lane.Here.t(h), Lane.Here.l(h), Lane.Here.a(h), Lane.Here.j(h), Lane.Here.bs(h), b, k, z)))

# Saved, in its parts
def Known(+h: Lane.Here, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Lane.Known(h, Me.St{vs, bs}), Lane.Stays(Lane.Lo.code(Lane.Here.l(h)), Lane.Here.n(h), Me.St{vs, bs}))

def Parts(+h: Lane.Here, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat) -> Data:
  Gc.And(Known(h, vs, bs), Gc.And({Lane.Does(Lane.Save.code(), Lane.Here.n(h), Me.St{vs, bs}) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, Gc.And(Lane.Open(Lane.Here.t(h), Lane.Here.l(h), Lane.Here.w0(h), b, yb), Gc.And(M.Fits(Lane.Here.d(h), Lane.Here.two(h), M.Turn.w(Lane.Here.t(h)), yb),
    Gc.And(Boots.Sizes(Lane.Here.bs(h), yb), Gc.And(We.Since(Lane.Here.t(h), Lane.Here.most(h), b, i, yb), We.Went(Lane.Here.t(h), Lane.Here.l(h), Lane.Here.a(h), Lane.Here.j(h), Lane.Here.bs(h), b, i, yb)))))))

def Goal(+h: Lane.Here, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat) -> Type:
  Parts(h, vs, bs, yv, yb, b, i) -> N.Means(Lane.Here.t(h), b) -> Still(h) -> Lane.Rests(h, Me.St{vs, bs})

def bit.eq(r: Bool) -> {U32.is_eq(Me.Bit(r), 1) == r : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def rests.both(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +xv: Vs(), +z: Mm.Buffers, +b: S.All, +run: {Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}, +wi: N.Within(E.Turn(g, q0, s, r, e, Bn.Pow(c)), 1n+l, w0, b, z), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), z), +sz: Boots.Sizes(b0, z),
  me: N.Means(E.Turn(g, q0, s, r, e, Bn.Pow(c)), b), h: Hp.Ex(Nat, k => Gc.And(We.Since(E.Turn(g, q0, s, r, e, Bn.Pow(c)), most, b, k, z), We.Went(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, a, j, b0, b, k, z)))) -> Lane.Rests(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0), Me.St{vs, bs}):
  match h:
    case (+k, (si, we)):
      (Me.St{xv, z}, (run, (b, (k, (me, (wi, (ft, (sz, (si, we)))))))))

def rests.of(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +b: S.All, +i: Nat, +op: Lane.Open(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, b, yb), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), yb), +sz: Boots.Sizes(b0, yb), +si: We.Since(E.Turn(g, q0, s, r, e, Bn.Pow(c)), most, b, i, yb), +we: We.Went(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, a, j, b0, b, i, yb),
  me: N.Means(E.Turn(g, q0, s, r, e, Bn.Pow(c)), b), st: Still(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0)), h: Hp.Ex(Mm.Buffers, z => Done(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, b, r, vs, bs, yb, z))) -> Lane.Rests(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0), Me.St{vs, bs}):
  match h:
    case (+z, ((+xv, +run), (+an, (+sh, +wi)))):
      +two = {N.Prog.two(g) : Nat}
      +sm = {near.shared(l, r, two, yb, z, an) : Gc.And({W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, Sc.Shared.same(z, yb))}
      +e0 = {K.p2.fst({W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, Sc.Shared.same(z, yb), sm) : {W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}}
      +e1 = {K.p2.snd({W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, Sc.Shared.same(z, yb), sm) : Sc.Shared.same(z, yb)}
      rests.both(g, q0, s, r, e, c, d, l, w0, most, a, j, b0, vs, bs, xv, z, b, run, wi, fits(d, two, Bn.Pow(c), l, r, yb, z, an, e0, e1, ft), sizes(b0, yb, z, e0, e1, sz), me, st(b)(i)(yb)(z)((%Equal.sym(Bool, U32.is_eq(Me.Bit(r), 1), r, bit.eq(r)) : As.Ended(l, _, two, yb, z); an))(sh)(op)(wi)(si)(we))

def core.of(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), +rn: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +op: Lane.Open(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, w0, b, yb), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), yb), +sz: Boots.Sizes(b0, yb),
  +si: We.Since(E.Turn(g, q0, s, r, e, Bn.Pow(c)), most, b, i, yb), +we: We.Went(E.Turn(g, q0, s, r, e, Bn.Pow(c)), l, a, j, b0, b, i, yb), me: N.Means(E.Turn(g, q0, s, r, e, Bn.Pow(c)), b), st: Still(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0)), va: Gc.And(Le.Enough(vs), Vars(l, N.Prog.two(g), Bool.not(r), Bn.Pow(c), vs, bs))) -> Lane.Rests(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0), Me.St{vs, bs}):
  match va:
    case (+en, +va):
      rests.of(g, q0, s, r, e, c, d, l, w0, most, a, j, b0, vs, bs, yb, b, i, op, ft, sz, si, we, me, st, done(l, g, q0, s, r, e, c, w0, b, vs, bs, yv, yb, hc, hl, Et.longs(d, N.Prog.two(g), Bn.Pow(c), yb, ft), whole(d, N.Prog.two(g), Bn.Pow(c), yb, ft), rn, en, va, op))

def core.parts(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), me: N.Means(E.Turn(g, q0, s, r, e, Bn.Pow(c)), b), st: Still(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0)), h: Parts(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0), vs, bs, yv, yb, b, i)) -> Lane.Rests(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0), Me.St{vs, bs}):
  match h:
    case (+kn, (+rn, (+op, (+ft, (+sz, (+si, +we)))))):
      core.of(g, q0, s, r, e, c, d, l, w0, most, a, j, b0, vs, bs, yv, yb, b, i, hc, hl, rn, op, ft, sz, si, we, me, st, vars.of(d, l, N.Prog.two(g), r, Bn.Pow(c), vs, bs, yv, yb, K.le.trans(1n+l, Bn.Pow(c), 64n, hl, pow.low(c, hc)), rn, ft, kn))

def core(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c))) -> Goal(Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, l, w0, most, a, j, b0), vs, bs, yv, yb, b, i):
  h => me => st => core.parts(g, q0, s, r, e, c, d, l, w0, most, a, j, b0, vs, bs, yv, yb, b, i, hc, hl, me, st, h)

# the bank and the width have these forms
def with.bank(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), +hr: {U32.is_lt(r, 2) == True{} : Bool}) -> Goal(Hr(g, q0, s, r, e, Bn.Pow(c), d, l, w0, most, a, j, b0), vs, bs, yv, yb, b, i):
  %Br.bit.of(r, hr) : Goal(Hr(g, q0, s, _, e, Bn.Pow(c), d, l, w0, most, a, j, b0), vs, bs, yv, yb, b, i)
  core(g, q0, s, U32.is_eq(r, 1), e, c, d, l, w0, most, a, j, b0, vs, bs, yv, yb, b, i, hc, hl)

def with.width(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +hl: Gc.Le(1n+l, w), h: Ba.Pow2(w)) -> Goal(Hr(g, q0, s, r, e, w, d, l, w0, most, a, j, b0), vs, bs, yv, yb, b, i):
  match h:
    case (+c, (+hc, +ew)):
      %ew : Goal(Hr(g, q0, s, r, e, _, d, l, w0, most, a, j, b0), vs, bs, yv, yb, b, i)
      with.bank(g, q0, s, r, e, c, d, l, w0, most, a, j, b0, vs, bs, yv, yb, b, i, hc, (%Equal.sym(Nat, Bn.Pow(c), w, ew) : Gc.Le(1n+l, _); hl), hr)

def bank.low(+bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, h: N.Banks.now(bs, two, r, o, w)) -> {U32.is_lt(r, 2) == True{} : Bool}:
  match h:
    case (a, _):
      a

def with.parts(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: Nat, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: Nat, +hl: Gc.Le(1n+l, w), me: N.Means(N.Turn{g, q0, s, r, e, w}, b), st: Still(Hr(g, q0, s, r, e, w, d, l, w0, most, a, j, b0)), h: Parts(Hr(g, q0, s, r, e, w, d, l, w0, most, a, j, b0), vs, bs, yv, yb, b, i)) -> Lane.Rests(Hr(g, q0, s, r, e, w, d, l, w0, most, a, j, b0), Me.St{vs, bs}):
  match h:
    case (+kn, (+rn, (+op, (+ft, (+sz, (+si, +we)))))):
      with.width(g, q0, s, r, e, w, d, l, w0, most, a, j, b0, vs, bs, yv, yb, b, i, bank.low(yb, N.Prog.two(g), r, l, w, J.banks.open(g, q0, s, r, e, w, l, w0, b, yb, op)), hl, wide(d, N.Prog.two(g), w, yb, ft))((kn, (rn, (op, (ft, (sz, (si, we)))))))(me)(st)

# THE END OF A LANE GIVES THE STATE: End.law of ./lanes_lane.bend with the premise Still
def end(h: Lane.Here, x: Me.St, +hl: Gc.Le(1n+Lane.Here.l(h), M.Turn.w(Lane.Here.t(h))), st: Still(h), s: Lane.Saved(True{}, h, x)) -> Lane.Rests(h, x):
  match h x hl st s:
    case Lane.Here{N.Turn{+g, +q0, +s0, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} +hl st Tuple{+kn, Tuple{Me.St{+yv, +yb}, Tuple{+rn, Tuple{+b, Tuple{+i, Tuple{me, +pa}}}}}}:
      with.parts(g, q0, s0, r, e, w, d, l, w0, most, a, j, b0, vs, bs, yv, yb, b, i, hl, me, st, (kn, (rn, pa)))

# so the law itself holds as soon as Still does
def law.from(st: @+h: Lane.Here -> Still(h)) -> Lane.End.law():
  +h => +x => +hl => s => end(h, x, hl, st(h), s)

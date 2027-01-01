# The end of a lane gives the state
# =================================
#
# The join of the two halves: what the code of the end leaves (./lanes_end_rests.bend) is what the state asks for (Tells of ./lanes_still_end.bend).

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
import ./lanes_far_plain.bend as Pl
import ./lanes_still_stood.bend as Sd

def Vs() -> Data:
  List<&2, U32>

def Tn(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(r), e, w}

# The word of the pieces
# ----------------------

def Place(b: Bool) -> Nat:
  match b:
    case True{}:
      53n
    case False{}:
      52n

def place.is(b: Bool) -> {U32.add(G.At.pieces(), Me.Bit(b)) == Gr.U(Place(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def place.low(b: Bool) -> Gc.Le(1n+Place(b), 128n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a word of the first slice stays when another lane writes only its own
def away(+i: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: Ew.But(1n+i, xs, two, bs, cs)) -> Em.Same(0n, two, p, bs, cs):
  Ew.word.same(False{}, xs, Sl.Slice.links(two), Sw.At(0n, two), bs, cs, p, {==}, Ew.slice.at(Sl.Slice.size(two), p, False{}, xs, Sl.Slice.links(two), Sw.At(0n, two), bs, cs, K.le.lt(p, Sl.Slice.size(two), hp), Ew.slices.at(64n, 0n, 1n+i, xs, two, bs, cs, {==}, h)))

def me.is(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), h: Ef.Fix(l, two, b, w, vs)) -> Ef.Has(vs, G.Me(), Gr.U(l)):
  match h:
    case (a, _):
      a

# where a helper has its cells, by the word that it read
def lo.is(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +p: U32, +y: U32, +hi: Gc.Le(2n+i, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +fx: Ef.Fix(1n+i, two, b, w, vs), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +hy: Ef.Has(us, G.Lo(), y), +lk: S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p),
  +wo: Fm.Stays(Lane.Words.code(1n+i), Gr.U(1n+i), vs, bs), +lc: Fm.Stays(Lane.Lo.code(1n+i), Gr.U(1n+i), vs, bs)) -> {y == Pg.Lo.of(p, i) : U32}:
  +k = {Place(b) : Nat}
  +st = {Stay.first(i, two, b, w, vs, bs, us, ds, Nat.add(Sl.Slice.links(two), k), hi, Sl.link.word(two, k, place.low(b)), Et.all.fits(two, bs, g), fx, e) : Em.Same(0n, two, Nat.add(Sl.Slice.links(two), k), bs, ds)}
  +j = {Em.At.word(0n, two, Nat.add(Sl.Slice.links(two), k)) : U32}
  +lb = {(%Equal.sym(U32, U32.add(G.At.pieces(), Me.Bit(b)), Gr.U(k), place.is(b)) : S.Link.is(bs, two, _, p); Ho.stay(two, ds, bs, k, p, Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, j), Me.Read(bs, 0, j), st), (%place.is(b) : S.Link.is(ds, two, _, p); lk))) : S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p)}
  +h = {Ru.keep(G.Lo(), Pg.Lo.of(p, i), Gr.U(1n+i), vs, bs, us, ds, {==}, e, Fm.lo(i, two, b, w, vs, bs, p, rm, g, fx, me.is(1n+i, two, b, w, vs, fx), lb, wo, lc)) : Ef.Has(us, G.Lo(), Pg.Lo.of(p, i))}
  K.some.inj(U32, y, Pg.Lo.of(p, i), Equal.trans(Maybe<&2, U32>, Some{y}, Me.At(U32, us, G.Lo(), 0), Some{Pg.Lo.of(p, i)}, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, G.Lo(), 0), Some{y}, hy), h))

# The state without the place of the first lane
# --------------------------------------------

def plain.body(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Lane.Body.far(i, t, l, a, cs, bs, m, p, k, c)) -> Lane.Body(t, l, a, cs, bs, m, p, k, c):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, y}:
      (Pl.others(i, N.Turn{g, q, s, r, e, w}, 1n+l, a, N.All.tasks(a), cs, bs, p, k, c, x), y)

def plain.stood(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, h: Lane.Root.stood.far(i, g, q, e, a, cs, bs)) -> Lane.Root.stood.far(None{}, g, q, e, a, cs, bs):
  match h:
    case Tuple{+b, Tuple{p, Inl{Tuple{+c, Tuple{x, Tuple{Tuple{+v, Tuple{y, z}}, u}}}}}}:
      (b, (p, Inl{(c, (x, ((v, (y, Pl.halts.first(i, g, q, c, N.All.check(a), b, cs, v, z))), u)))}))
    case Tuple{+b, Tuple{p, Inr{Tuple{+c, Tuple{x, Tuple{y, Tuple{z, u}}}}}}}:
      (b, (p, Inr{(c, (x, (y, (Pl.aside(i, g, q, U32.inc(e), c, b, bs, z), u))))}))

def plain.new(l: Nat, +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, -A: Data, h: Lane.Either.lane(l, Lane.Root.stood.far(i, g, q, e, a, cs, bs), Gc.And(N.Root.stood.far(i, g, q, r, e, a, cs, bs), A))) -> Lane.Either.lane(l, Lane.Root.stood.far(None{}, g, q, e, a, cs, bs), Gc.And(N.Root.stood.far(None{}, g, q, r, e, a, cs, bs), A)):
  match l h:
    case 0n h:
      plain.stood(i, g, q, e, a, cs, bs, h)
    case 1n+_ Tuple{x, y}:
      (Pl.stood(i, g, q, r, e, a, cs, bs, x), y)

def plain.off(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: Lane.Open.off.far(i, t, l, w0, a, bs)) -> Lane.Open.off(t, l, w0, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x1, Tuple{x2, Tuple{x3, x4}}}}}}}:
      (cs, (p, (k, (c, (x1, (x2, (plain.new(l, i, g, q, r, e, a, cs, bs, Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0)), x3), x4)))))))

def plain.stop(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: Lane.Open.stop.far(i, t, l, w0, a, bs)) -> Lane.Open.stop(t, l, w0, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{Tuple{+c, Tuple{+ck, Tuple{x, Tuple{+v, Tuple{y, z}}}}}, rest}:
      ((c, (ck, (x, (v, (y, Pl.halts(i, g, q, c, ck, v, z)))))), rest)

# A lane from 1 on
# ----------------

# what each kind of state asks of the variables of the lane
def Vars.helper(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(L.Room(vs), Gc.And(Et.Longs(two, bs), Gc.And(Ef.Fix(1n+i, two, b, w, vs), Gc.And(Fm.Stays(Lane.Words.code(1n+i), Gr.U(1n+i), vs, bs), Fm.Stays(Lane.Lo.code(1n+i), Gr.U(1n+i), vs, bs)))))

def knows.reads(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +hi: Gc.Le(2n+i, 64n), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +b6: Ew.But(1n+i, St.Six.xs(), two, ds, yb), +sv: La.Saved(r, en, jo, rd, 1n+i, two, yb), nu: Ra.Numbers(r, 1n+i, two, b, us, ds), va: Vars.helper(i, two, b, w, vs, bs)) -> Ot.Reads(r, en, jo, rd, i, two, yb):
  match nu va:
    case Tuple{Tuple{+eb, +me}, Tuple{Tuple{_, +hy}, +lk}} Tuple{+rm, Tuple{+g, Tuple{+fx, Tuple{+wo, +lc}}}}:
      +k = {Place(b) : Nat}
      +p = {La.Rep.p(r) : U32}
      (sv, (me, (lo.is(i, two, b, w, vs, bs, us, ds, p, La.Rep.lo(r), hi, rm, g, fx, e, hy, lk, wo, lc),
        (%Equal.sym(Bool, Er.Rep.bank(r), b, eb) : S.Link.is(yb, two, U32.add(G.At.pieces(), Me.Bit(_)), p); %Equal.sym(U32, U32.add(G.At.pieces(), Me.Bit(b)), Gr.U(k), place.is(b)) : S.Link.is(yb, two, _, p);
          Ho.stay(two, ds, yb, k, p, away(i, St.Six.xs(), two, ds, yb, Nat.add(Sl.Slice.links(two), k), Sl.link.word(two, k, place.low(b)), b6), (%place.is(b) : S.Link.is(ds, two, _, p); lk))))))

# what the end of the lane leaves, as the join uses it
def Leaves(+l: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(Vs(), xv => {Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}), Gc.And(As.Ended(l, r, two, yb, z), Gc.And(X.Took(yb, z, two, l, w), Re.Answers(l, two, yb, z))))

def Helped(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Leaves(1n+i, two, r, w, vs, bs, yb, z), Hp.Ex(Er.Rep, q => Hp.Ex(U32, en => Hp.Ex(U32, jo => Hp.Ex(U32, rd => Hp.Ex(Mm.Buffers, cs => He.Knows(q, en, jo, rd, i, two, r, yb, cs, z)))))))

def helped.of(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(two), +wh: M.Whole(yb, 1), +va: Vars.helper(i, two, Bool.not(r), w, vs, bs), h: Re.Ends(1n+i, two, Bool.not(r), w, vs, bs, yb, us, ds, q, en, jo, rd, cs, z)) -> Helped(i, two, r, w, vs, bs, yb, z):
  match h:
    case (run, ((+e, +b6), ((+sv, +nu), ((+af, +mv), (an, tk))))):
      ((run, ((%He.twice(r) : As.Ended(1n+i, _, two, yb, z); an), tk)), (q, (en, (jo, (rd, (cs, ((sm, (hi, (wh, Re.bank.of(q, 1n+i, two, Bool.not(r), us, ds, nu)))), (knows.reads(i, two, Bool.not(r), w, vs, bs, yb, us, ds, q, en, jo, rd, hi, e, b6, sv, nu, va), (af, mv)))))))))

def helped.half(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(two), +wh: M.Whole(yb, 1), +va: Vars.helper(i, two, Bool.not(r), w, vs, bs), h: Hp.Ex(Mm.Buffers, z => Re.Ends(1n+i, two, Bool.not(r), w, vs, bs, yb, us, ds, q, en, jo, rd, cs, z))) -> Hp.Ex(Mm.Buffers, z => Helped(i, two, r, w, vs, bs, yb, z)):
  match h:
    case (+z, x):
      (z, helped.of(i, two, r, w, vs, bs, yb, us, ds, q, en, jo, rd, cs, z, hi, sm, wh, va, x))

def helped(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +g: Et.Longs(two, yb), +wh: M.Whole(yb, 1), +va: Vars.helper(i, two, Bool.not(r), w, vs, bs), h: Ra.Halves(1n+i, two, Bool.not(r), w, vs, bs, yb)) -> Hp.Ex(Mm.Buffers, z => Helped(i, two, r, w, vs, bs, yb, z)):
  match h:
    case (+us, (+ds, (+q, (+en, (+jo, (+rd, (+cs, (+x, y)))))))):
      helped.half(i, two, r, w, vs, bs, yb, us, ds, q, en, jo, rd, cs, hi, Et.small(two, yb, g), wh, va, Re.helper(i, two, Bool.not(r), w, vs, bs, yb, us, ds, q, en, jo, rd, cs, x, hi, g, y))

# the bank that the lane read, from each kind of state
def banks.open(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, h: Lane.Open.far(ix, N.Turn{g, q, s, r, e, w}, l, w0, a, yb)) -> N.Banks.now(yb, N.Prog.two(g), r, l, w):
  match h:
    case Tuple{Tuple{Inl{Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, x}}}}}}}}}, _}, _}:
      x
    case Tuple{Tuple{Inr{Inl{Tuple{+cs, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}}}, _}, _}:
      x
    case Tuple{Tuple{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}}}}}, _}, _}:
      x

def epoch.open(+ix: Maybe<&2, N.Far>, +t: N.Turn, +i: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, h: Lane.Open.far(ix, t, 1n+i, w0, a, yb)) -> N.Lane.link(yb, N.Turn.two(t), 1n+i, G.At.epoch(), Lane.Turn.e(t)):
  match h:
    case (_, (x, _)):
      x

def helper.tells(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +bk: N.Banks.now(z, N.Prog.two(g), Me.Bit(r), 2n+i, w), +an: As.Ended(1n+i, r, N.Prog.two(g), yb, z), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), +kn: He.Knows(q, en, jo, rd, i, N.Prog.two(g), r, yb, cs, z)) -> E.Tells(ix, g, q0, s, r, e, w, 1n+i, w0, a, yb, z):
  (+ks => +m => +p => +k => +c => h => rp => He.on.epoch(g, q0, s, r, e, w, q, en, jo, rd, i, a, yb, cs, z, ks, m, p, k, c, kn, an, ep, plain.body(ix, Tn(g, q0, s, r, e, w), 1n+i, a, ks, yb, m, p, k, c, h), rp),
    (h => He.off.epoch(g, q0, s, r, e, w, q, en, jo, rd, i, w0, a, yb, cs, z, kn, ep, plain.off(ix, Tn(g, q0, s, r, e, w), 1n+i, w0, a, yb, h)),
      (+c => _ => _ => no => K.zero.succ(Sd.Boarded(g, r, e, c, z), i, Equal.sym(Nat, 1n+i, 0n, no)),
        (h => He.in.stop(g, q0, s, r, e, w, q, en, jo, rd, i, w0, a, yb, cs, z, kn, ep, plain.stop(ix, Tn(g, q0, s, r, e, w), 1n+i, w0, a, yb, h)), (bk, Inl{K.le.of_zero(i)})))))

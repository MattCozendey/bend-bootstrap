# The run of the last code of a lane
# ==================================
#
# From the state x of a lane that is done: the code of its end has a meaning. yb: the buffers when it has saved its words (Save.code of ./lanes_lane.bend), cs: when it has said its board and turned its bank, z: at the end. With what each
# piece leaves, for ./lanes_end_helper.bend and ./lanes_end_root.bend.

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

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# Up to the last piece
# --------------------

def Rep.as(r: Er.Rep) -> U32:
  La.Rep.as(r)

# the numbers of Report are variables of the lane, and the word of the pieces that it read
def Numbers(+r: Er.Rep, +l: Nat, +two: Nat, +b: Bool, +us: Vs(), +ds: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Er.Rep.bank(r) == b : Bool}, {La.Rep.me(r) == Gr.U(l) : U32}), Gc.And(Gc.And(Ef.Has(us, G.Aside(), La.Rep.as(r)), Ef.Has(us, G.Lo(), La.Rep.lo(r))), S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), La.Rep.p(r))))

# the lane has told the others all but its last words
def Half(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And(Gc.And({T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, Gc.And({Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == T.Code(Ef.Last(), Gr.U(l), Er.Vars(r, Ln.Halves(two), us), cs) : Maybe<&2, Me.St>}, Ew.But(l, St.Six.xs(), two, ds, yb))),
    Gc.And(Gc.And(Ef.Fix(l, two, b, w, us), Gc.And(L.Room(us), Et.Longs(two, ds))), Gc.And(Gc.And(Gc.Le(Shn.Rep.k(r), 8n), Numbers(r, l, two, b, us, ds)), Tl.Left(r, Shn.Rep.own(r, en, jo, rd), l, two, yb, cs, q))))

def Halves(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Hp.Ex(Er.Rep, r => Hp.Ex(U32, en => Hp.Ex(U32, jo => Hp.Ex(U32, rd => Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Half(l, two, b, w, vs, bs, yb, us, ds, r, en, jo, rd, cs, q)))))))))

def own.same(r: Er.Rep, +en: U32, +jo: U32, +rd: U32) -> {Tl.Own.new(r, en, jo, rd) == Shn.Rep.own(r, en, jo, rd) : St.Own}:
  match r:
    case Er.Rep{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def more(t: Et.Tail, +l: Nat, +two: Nat, +b: Bool, +w: Nat, v: Ru.Vals, +us: Vs(), +p: U32, +c: Y.Recs, f: Ef.Fix(l, two, b, w, us), h: Ru.Vals.has(v, us)) -> L.Has.all(V.Un(Tl.More(Tl.Rep(l, b, v, p, c, t), Ln.Start(l, two), Tl.Vals.en(v), Tl.Vals.jo(v), Tl.Vals.rd(v)), Areas(two)), us):
  match t v f h:
    case Et.Tail{_, _, _, _, _, _, _, _, _} Ru.Vals{_, _, _, _, _, _, _, _} Tuple{_, Tuple{h1, Tuple{_, Tuple{h3, _}}}} Tuple{_, Tuple{a2, Tuple{_, Tuple{a4, Tuple{_, Tuple{a6, Tuple{a7, a8}}}}}}}:
      (h3, (h1, (a2, (a6, (a7, (a4, (a8, Unit{})))))))

def numbers(t: Et.Tail, +l: Nat, +two: Nat, +b: Bool, v: Ru.Vals, +us: Vs(), +ds: Mm.Buffers, +p: U32, +c: Y.Recs, h: Ru.Vals.has(v, us), a: S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p)) -> Numbers(Tl.Rep(l, b, v, p, c, t), l, two, b, us, ds):
  match t v h:
    case Et.Tail{_, _, _, _, _, _, _, _, _} Ru.Vals{_, _, _, _, _, _, _, _} Tuple{a1, Tuple{_, Tuple{_, Tuple{_, Tuple{a5, _}}}}}:
      (({==}, {==}), ((a1, a5), a))

def most(t: Et.Tail, +l: Nat, +b: Bool, v: Ru.Vals, +p: U32, +c: Y.Recs, h: Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n)) -> Gc.Le(Shn.Rep.k(Tl.Rep(l, b, v, p, c, t)), 8n):
  match t v h:
    case Et.Tail{_, _, _, _, _, _, _, _, _} Ru.Vals{_, _, _, _, _, _, _, _} h:
      h

def Tells.more(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And(V.All(R.State.ps(Er.Rep.after(r)), Areas(two), Ln.Start(l, two), cs), Gc.And(V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), [V.Cell{1n, G.At.parity(), Ar.Num{U32.xor(q, 1)}}]), Areas(two), Ln.Start(l, two), cs), Gc.And(V.Holds(1n, G.At.parity(), q, Areas(two), Ln.Start(l, two), ds), Gc.And(Ew.But(l, Tl.All.xs(Er.Rep.bank(r)), two, ds, cs),
    Gc.And({W.Size(cs, 0) == W.Size(ds, 0) : Maybe<&2, U32>}, Sc.Shared.same(cs, ds))))))

def half.told(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +hl: Gc.Le(1n+l, 64n), +lt: {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}, +hv: Ef.Has(vs, G.Vars(), Gr.U(w)), +e: {T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +f: Ef.Fix(l, two, b, w, us), +on: Ef.Has(us, G.On(), 1), +rm: L.Room(us), +g: Et.Longs(two, ds),
  +hk: Gc.Le(Shn.Rep.k(r), 8n), +nu: Numbers(r, l, two, b, us, ds), +hr: Er.Has(r, l, two, Ln.Halves(two), Gr.U(l), us, ds), +sv: Tl.Saves(r, en, jo, rd, l, two, us, ds, yb), t: Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Tl.Tells(r, en, jo, rd, l, two, us, ds, cs, q)))) -> Halves(l, two, b, w, vs, bs, yb):
  match t:
    case (+cs, (+q, +t)):
      +n = Gr.U(l)
      +el = {K.p2.fst({T.Code(Ef.Tell(), n, us, ds) == T.Code(Ef.Last(), n, Er.Vars(r, Ln.Halves(two), us), cs) : Maybe<&2, Me.St>}, Tells.more(r, en, jo, rd, l, two, us, ds, cs, q), t) : {T.Code(Ef.Tell(), n, us, ds) == T.Code(Ef.Last(), n, Er.Vars(r, Ln.Halves(two), us), cs) : Maybe<&2, Me.St>}}
      (us, (ds, (r, (en, (jo, (rd, (cs, (q, ((e, (Equal.trans(Maybe<&2, Me.St>, Lane.Run(Lane.End(), n, Me.St{vs, bs}), T.Code(Ef.Tell(), n, us, ds), T.Code(Ef.Last(), n, Er.Vars(r, Ln.Halves(two), us), cs), Ru.told(l, two, b, w, vs, bs, yv, yb, us, ds, lt, hv, e, on), el), K.p2.snd(V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb), Ew.But(l, St.Six.xs(), two, ds, yb), sv))),
        ((f, (rm, g)), ((hk, nu), (%own.same(r, en, jo, rd) : Tl.Left(r, _, l, two, yb, cs, q); Tl.left(r, en, jo, rd, l, two, us, ds, yv, yb, cs, q, hl, hr, e2, sv, t)))))))))))))

def half.reads(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Ru.Vals, +hl: Gc.Le(1n+l, 64n), +lt: {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}, +hv: Ef.Has(vs, G.Vars(), Gr.U(w)), +e: {T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +f: Ef.Fix(l, two, b, w, us), +on: Ef.Has(us, G.On(), 1), +rm: L.Room(us), +g: Et.Longs(two, ds),
  +has: Ru.Vals.has(v, us), +le: Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n), x: Hp.Ex(U32, p => Tl.Reads(l, two, b, v, us, ds, p))) -> Halves(l, two, b, w, vs, bs, yb):
  match x:
    case (+p, (+a, (+c, (+t, +hr)))):
      +r = {Tl.Rep(l, b, v, p, c, t) : Er.Rep}
      +en = Tl.Vals.en(v)
      +jo = Tl.Vals.jo(v)
      +rd = Tl.Vals.rd(v)
      +hm = {more(t, l, two, b, w, v, us, p, c, f, has) : L.Has.all(V.Un(Tl.More(r, Ln.Start(l, two), en, jo, rd), Areas(two)), us)}
      half.told(l, two, b, w, vs, bs, yv, yb, us, ds, r, en, jo, rd, hl, lt, hv, e, e2, f, on, rm, g, most(t, l, b, v, p, c, le), numbers(t, l, two, b, v, us, ds, p, c, has, a), hr, Tl.saves(r, en, jo, rd, l, two, us, ds, yv, yb, hl, g, rm, hr, hm, e2), Tl.tells(r, en, jo, rd, l, two, us, ds, hl, g, rm, hr, hm))

def half.vals(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +lt: {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}, +hv: Ef.Has(vs, G.Vars(), Gr.U(w)), +e: {T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +f: Ef.Fix(l, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +few: Ru.Few(l, two, yb),
  x: Hp.Ex(Ru.Vals, v => Ru.Vals.has(v, us)), y: Ef.Fix(l, two, b, w, us)) -> Halves(l, two, b, w, vs, bs, yb):
  match x y:
    case Tuple{+v, +has} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+on, _}}}}}:
      +le = {Ru.few(l, two, b, w, v, us, ds, yv, yb, hl, g, rm, f, e2, few, has) : Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n)}
      half.reads(l, two, b, w, vs, bs, yv, yb, us, ds, v, hl, lt, hv, e, e2, f, on, rm, g, has, le, Tl.reads(l, two, b, w, v, us, ds, hl, g, rm, f, has, le))

def half.of(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +lt: {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}, +hv: Ef.Has(vs, G.Vars(), Gr.U(w)), +few: Ru.Few(l, two, yb), x: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Ru.Middle(l, two, b, w, vs, bs, yv, yb, us, ds)))) -> Halves(l, two, b, w, vs, bs, yb):
  match x:
    case (+us, (+ds, (+e, (+e2, (+f, (+rm, +g)))))):
      half.vals(l, two, b, w, vs, bs, yv, yb, us, ds, hl, lt, hv, e, e2, f, rm, g, few, Ru.vals(us, rm), f)

# LEMMA. All pieces but the last one
def half(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +lt: {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}, +hv: Ef.Has(vs, G.Vars(), Gr.U(w)), +few: Ru.Few(l, two, yb), +en: Le.Enough(vs), +f: Ef.Fix(l, two, b, w, vs), +g: Et.Longs(two, yb), +r: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) -> Halves(l, two, b, w, vs, bs, yb):
  half.of(l, two, b, w, vs, bs, yv, yb, hl, lt, hv, few, Ru.middle(l, two, b, w, vs, bs, yv, yb, en, f, g, r))

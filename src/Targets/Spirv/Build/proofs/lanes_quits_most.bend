# How many entries come before the first one that a lane may offer
# ==============================================================
#
# Fc, the variable, is at most the number that Save.code writes (44), for a lane with no failure: the end may only go over one entry more (Skip). So the state behind the save bounds the variable before it.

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
import ./lanes_end_from.bend as Fm
import ../../Machine/proofs/keeps.bend as Ke
import ./lanes_enter_way.bend as En
import ./lanes_own_vars.bend as Ov

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

def next.le(k: Nat, q: Bool, h: Gc.Le(k, 8n)) -> Gc.Le(k, U32.to_nat(U32.from_nat(Bool.pick(Nat, q, 1n+k, k)))):
  match k q:
    case 0n _:
      K.le.of_zero(U32.to_nat(U32.from_nat(Bool.pick(Nat, q, 1n, 0n))))
    case 1n+(+m) +q:
      Ov.next.some(m, q, h)

def skips.le(t: Et.Tail, +l: Nat, +b: Bool, +v: Ru.Vals, +p: U32, +c: Y.Recs, +h: Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n)) -> Gc.Le(U32.to_nat(Ru.Vals.fc(v)), U32.to_nat(U32.from_nat(Ov.Skips(Tl.Rep(l, b, v, p, c, t))))):
  match t:
    case Et.Tail{_, _, _, _, _, _, _, _, _}:
      +rp = Tl.Vals.rp(v)
      +k = U32.to_nat(Ru.Vals.fc(v))
      next.le(k, (U32.is_lt(U32.from_nat(k), rp) && U32.is_lt(U32.from_nat(k), 8)) && U32.is_eq(Y.Rec(c, k), 0), h)

def Most(+l: Nat, +two: Nat, +yb: Mm.Buffers, +fc: U32) -> Data:
  Hp.Ex(U32, f => Gc.And(Gc.Le(U32.to_nat(fc), U32.to_nat(f)), Ov.Slot(l, two, 44n, f, yb)))

def reads(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +v: Ru.Vals, +hl: Gc.Le(1n+l, 64n), +f: Ef.Fix(l, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +has: Ru.Vals.has(v, us), +h8: Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n),
  +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, x: Hp.Ex(U32, p => Tl.Reads(l, two, b, v, us, ds, p))) -> Most(l, two, yb, Ru.Vals.fc(v)):
  match x:
    case (+p, (+a, (+c, (+t, +hr)))):
      +r = {Tl.Rep(l, b, v, p, c, t) : Er.Rep}
      +en = Tl.Vals.en(v)
      +jo = Tl.Vals.jo(v)
      +rd = Tl.Vals.rd(v)
      +hm = {Ra.more(t, l, two, b, w, v, us, p, c, f, has) : L.Has.all(V.Un(Tl.More(r, Ln.Start(l, two), en, jo, rd), Areas(two)), us)}
      +sv = {Tl.saves(r, en, jo, rd, l, two, us, ds, yv, yb, hl, g, rm, hr, hm, e2) : Tl.Saves(r, en, jo, rd, l, two, us, ds, yb)}
      +al = {K.p2.fst(V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb), Ew.But(l, St.Six.xs(), two, ds, yb), sv) : V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb)}
      (U32.from_nat(Ov.Skips(r)), (skips.le(t, l, b, v, p, c, h8), K.p2.snd(Ov.Slot(l, two, 20n, en, yb), Ov.Slot(l, two, 44n, U32.from_nat(Ov.Skips(r)), yb), Ov.two.slots(r, en, jo, rd, l, two, yb, al))))

def fc.is(v: Ru.Vals, +us: Vs(), +fc: U32, h2: Ef.Has(us, G.Fc(), fc), h: Ru.Vals.has(v, us)) -> {Ru.Vals.fc(v) == fc : U32}:
  match v h:
    case Ru.Vals{+as, +rp, +f, +sp, +lo, +en, +jo, +rd} Tuple{_, Tuple{_, Tuple{+a, _}}}:
      Ov.at.one(us, G.Fc(), f, fc, a, h2)

def pick(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +fc: U32, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +few: Ru.Few(l, two, yb), +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +f: Ef.Fix(l, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +h2: Ef.Has(us, G.Fc(), fc), x: Hp.Ex(Ru.Vals, v => Ru.Vals.has(v, us))) -> Most(l, two, yb, fc):
  match x:
    case (+v, +has):
      +le = {Ru.few(l, two, b, w, v, us, ds, yv, yb, hl, g, rm, f, e2, few, has) : Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n)}
      %fc.is(v, us, fc, h2, has) : Most(l, two, yb, _)
      reads(l, two, b, w, us, ds, yv, yb, v, hl, f, rm, g, has, le, e2, Tl.reads(l, two, b, w, v, us, ds, hl, g, rm, f, has, le))

def mid(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +fc: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g0: Et.Longs(two, bs), +rm0: L.Room(vs), +few: Ru.Few(l, two, yb), +fx: Ef.Fix(l, two, b, w, vs), +h2: Ef.Has(vs, G.Fc(), fc), +hf: Ef.Has(vs, G.Fail(), 0), +so: Lane.Sound(Gr.U(l), Me.St{vs, bs}),
  x: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Ru.Middle(l, two, b, w, vs, bs, yv, yb, us, ds)))) -> Most(l, two, yb, fc):
  match x:
    case (+us, (+ds, (+e, (+e2, (+f, (+rm, +g)))))):
      +n = Gr.U(l)
      +fr = {Ov.front(l, two, b, w, vs, bs, us, ds, hl, rm0, fx, g0, hf, so, e) : {Ov.Code(Ov.Kept.rest(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}}
      pick(l, two, b, w, fc, us, ds, yv, yb, hl, few, e2, f, rm, g, Ov.stay(G.Fc(), fc, n, vs, bs, us, ds, {==}, fr, h2), Ru.vals(us, rm))

# LEMMA. vs, bs: the lane before it saves; yb: behind it
def most(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +enough: Le.Enough(vs), +g0: Et.Longs(two, bs), +g1: Et.Longs(two, yb), +rm0: L.Room(vs), +few: Ru.Few(l, two, yb), +fx: Ef.Fix(l, two, b, w, vs), +hf: Ef.Has(vs, G.Fail(), 0), +so: Lane.Sound(Gr.U(l), Me.St{vs, bs}), +fc: U32, +h2: Ef.Has(vs, G.Fc(), fc),
  +r: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) -> Most(l, two, yb, fc):
  mid(l, two, b, w, fc, vs, bs, yv, yb, hl, g0, rm0, few, fx, h2, hf, so, Ru.middle(l, two, b, w, vs, bs, yv, yb, enough, fx, g1, r))

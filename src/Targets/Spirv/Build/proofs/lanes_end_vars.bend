# The variables that the board leaves as they were
# ================================================
#
# After Report (./lanes_end_report.bend) the last piece reads some variables of the lane. None of them is set there.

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
import ./lanes_end_first.bend as Fw
import ./lanes_still_lane.bend as L0
import ./lanes_still_state.bend as As
import ./lanes_end_near.bend as Ne
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_bridge.bend as Br
import ./lanes_now.bend as N

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

def Fixes(+l: Nat, +two: Nat, +b: Bool, +w: Nat) -> V.Facts():
  [V.Fact{G.Me(), Ar.Num{Gr.U(l)}}, V.Fact{G.Base(), Ar.Num{Ln.Start(l, two)}}, V.Fact{Ma.Two(), Ar.Num{Gr.U(two)}}, V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.On(), Ar.Num{1}}, V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, V.Fact{G.Vars(), Ar.Num{Gr.U(w)}}]

def fixes(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +us: Vs(), h: Ef.Fix(l, two, b, w, us)) -> L.Has.all(V.Un(Fixes(l, two, b, w), Areas(two)), us):
  match h:
    case (h0, (h1, (h2, (h3, (h4, (h5, h6)))))):
      (h0, (h1, (h2, (h3, (h4, (h5, (h6, Unit{})))))))

# LEMMA
def fix(r: Er.Rep, +l: Nat, +two: Nat, +b: Bool, +w: Nat, +us: Vs(), +rm: L.Room(us), +h: L.Has.all(V.Un(Fixes(l, two, b, w), Areas(two)), us)) -> Ef.Fix(l, two, b, w, Er.Vars(r, Ln.Halves(two), us)):
  match r h:
    case Er.Rep{+b1, +me, +as, +rp, +k, +sp, +lo, +rs, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h:
      +q = {Er.Rep{b1, me, as, rp, k, sp, lo, rs, wk, fl, ep, old, o0, o1, o2, o3, o4, p} : Er.Rep}
      (Es.got(R.State.us(Er.Rep.after(q)), Fixes(l, two, b, w), us, Areas(two), G.Me(), Ar.Num{Gr.U(l)}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), Fixes(l, two, b, w), us, Areas(two), G.Base(), Ar.Num{Ln.Start(l, two)}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), Fixes(l, two, b, w), us, Areas(two), Ma.Two(), Ar.Num{Gr.U(two)}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), Fixes(l, two, b, w), us, Areas(two), G.Rel(), Ar.Wrd{1n, 0}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), Fixes(l, two, b, w), us, Areas(two), G.On(), Ar.Num{1}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), Fixes(l, two, b, w), us, Areas(two), G.Bank(), Ar.Num{Me.Bit(b)}, rm, {==}, h, {==}), Es.got(R.State.us(Er.Rep.after(q)), Fixes(l, two, b, w), us, Areas(two), G.Vars(), Ar.Num{Gr.U(w)}, rm, {==}, h, {==})))))))

# those of the first lane
type Own is Data:
  Own{m: U32, tn: U32, lf: U32, ag: U32, en: U32}

def Own.facts(o: Own) -> V.Facts():
  match o:
    case Own{+m, +tn, +lf, +ag, +en}:
      [V.Fact{G.Mode(), Ar.Num{m}}, V.Fact{G.Turns(), Ar.Num{tn}}, V.Fact{Ma.Left(), Ar.Num{lf}}, V.Fact{G.Aged(), Ar.Num{ag}}, V.Fact{G.Ent(), Ar.Num{en}}]

def Own.vals(o: Own) -> Fw.Vals:
  match o:
    case Own{m, tn, lf, ag, en}:
      Fw.Vals{m, tn, lf, ag, en}

def owns.of(+us: Vs(), +rs: Ar.Areas(), a: Hp.Ex(U32, x => Ef.Has(us, G.Mode(), x)), b: Hp.Ex(U32, x => Ef.Has(us, G.Turns(), x)), c: Hp.Ex(U32, x => Ef.Has(us, Ma.Left(), x)), d: Hp.Ex(U32, x => Ef.Has(us, G.Aged(), x)), e: Hp.Ex(U32, x => Ef.Has(us, G.Ent(), x))) -> Hp.Ex(Own, o => L.Has.all(V.Un(Own.facts(o), rs), us)):
  match a b c d e:
    case Tuple{+a, a1} Tuple{+b, b1} Tuple{+c, c1} Tuple{+d, d1} Tuple{+e, e1}:
      (Own{a, b, c, d, e}, (a1, (b1, (c1, (d1, (e1, Unit{}))))))

def owns(+us: Vs(), +rs: Ar.Areas(), +rm: L.Room(us)) -> Hp.Ex(Own, o => L.Has.all(V.Un(Own.facts(o), rs), us)):
  owns.of(us, rs, Ru.val(us, G.Mode(), rm, {==}), Ru.val(us, G.Turns(), rm, {==}), Ru.val(us, Ma.Left(), rm, {==}), Ru.val(us, G.Aged(), rm, {==}), Ru.val(us, G.Ent(), rm, {==}))

def rel(+two: Nat) -> {Ar.Real(Ar.Wrd{1n, 0}, Areas(two)) == Fw.Links(two) : U32}:
  Equal.trans(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0), Gr.U(Nat.double(Ln.Halves(two))), Fw.Links(two), Gr.zero(Gr.U(Nat.double(Ln.Halves(two)))), Equal.cong(Nat, U32, x => Gr.U(x), Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)))

def own.of(r: Er.Rep, o: Own, +two: Nat, +b: Bool, +c: Nat, +us: Vs(), +rm: L.Room(us), f: Ef.Fix(0n, two, b, Bn.Pow(c), Er.Vars(r, Ln.Halves(two), us)), +h: L.Has.all(V.Un(Own.facts(o), Areas(two)), us)) -> L.Has.all(Fw.Facts(Own.vals(o), two, b, c), Er.Vars(r, Ln.Halves(two), us)):
  match r o f h:
    case Er.Rep{+b1, +me, +as, +rp, +k, +sp, +lo, +rs, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Own{+m, +tn, +lf, +ag, +en} Tuple{_, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{_, Tuple{h5, h6}}}}}} +h:
      +q = {Er.Rep{b1, me, as, rp, k, sp, lo, rs, wk, fl, ep, old, o0, o1, o2, o3, o4, p} : Er.Rep}
      +fs = {Own.facts(Own{m, tn, lf, ag, en}) : V.Facts()}
      ((%rel(two) : Ef.Has(Er.Vars(q, Ln.Halves(two), us), G.Rel(), _); h3), (h1, (h5, (Es.got(R.State.us(Er.Rep.after(q)), fs, us, Areas(two), G.Mode(), Ar.Num{m}, rm, {==}, h, {==}), (h6, (h2, (Es.got(R.State.us(Er.Rep.after(q)), fs, us, Areas(two), G.Turns(), Ar.Num{tn}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), fs, us, Areas(two), Ma.Left(), Ar.Num{lf}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), fs, us, Areas(two), G.Aged(), Ar.Num{ag}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), fs, us, Areas(two), G.Ent(), Ar.Num{en}, rm, {==}, h, {==}), Unit{}))))))))))

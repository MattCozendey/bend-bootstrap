# The last code, and all that the end leaves
# ==========================================
#
# After Half of ./lanes_end_ran.bend a helper writes how many collections it did, and the first lane its words for the others and for the host. Then z is what ./lanes_still_end.bend asks for (As.Ended), the banks have one lane more
# (X.Took), and the five words of the board are those that Report wrote (On.Moves).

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
import ../../Machine/proofs/slice_view.bend as Sv

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# A view of each slice
# --------------------

def words.there(n: Nat, +l: Nat, +two: Nat, +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +g: Et.Longs(two, bs)) -> Sv.Words.there(n, bs, Sw.At(l, two)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Et.there(l, two, bs, p, hl, hn, g), words.there(p, l, two, bs, hl, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), g))

def view.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, bs), sm: Sw.Small(two)) -> Sigma<&2, &2, Mm.Buffers, u => S.View.of(bs, l, two, u)>:
  match sm:
    case (+f, +h):
      +z = Sl.Slice.size(two)
      (Sv.Of(bs, Sw.At(l, two), z), Sv.view(bs, Sw.At(l, two), z, f, h, words.there(z, l, two, bs, hl, K.le.refl(z), g)))

def view(+l: Nat, +two: Nat, +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, bs)) -> Sigma<&2, &2, Mm.Buffers, u => S.View.of(bs, l, two, u)>:
  view.of(l, two, bs, hl, g, Et.small(two, bs, g))

# What each lane leaves
# ---------------------

# x: the state x at the end. c: the bank of the next dispatch is Bool.not(b)
def Ends(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(Vs(), xv => {Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}), Gc.And(Gc.And({T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, Ew.But(l, St.Six.xs(), two, ds, yb)),
    Gc.And(Gc.And(La.Saved(r, en, jo, rd, l, two, yb), Ra.Numbers(r, l, two, b, us, ds)), Gc.And(Gc.And(Sa.After(r, l, two, cs), On.Moves(l, two, Bool.not(b), cs, z)), Gc.And(As.Ended(l, Bool.not(b), two, yb, z), X.Took(yb, z, two, l, w))))))

# From the bank to the end
# ------------------------

def slot.keep(+l: Nat, +two: Nat, +i: Nat, +x: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +e: Em.Same(l, two, Nat.add(Sl.Slice.links(two), i), cs, z), h: Bt.Slot.is(cs, two, l, i, x)) -> Bt.Slot.is(z, two, l, i, x):
  +j = {Em.At.word(l, two, Nat.add(Sl.Slice.links(two), i)) : U32}
  Equal.trans(Maybe<&2, U32>, Bt.Slot(z, two, l, i), Me.Read(z, 0, j), Some{x}, Ba.slot(z, two, l, i), Equal.trans(Maybe<&2, U32>, Me.Read(z, 0, j), Me.Read(cs, 0, j), Some{x}, e, Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Bt.Slot(cs, two, l, i), Some{x}, Equal.sym(Maybe<&2, U32>, Bt.Slot(cs, two, l, i), Me.Read(cs, 0, j), Ba.slot(cs, two, l, i)), h)))

# the bank is the seventh word
def seventh(o: St.Own, +l: Nat, +two: Nat, +x: U32, +cs: Mm.Buffers, h: V.All(St.Own.cells(o, [V.Cell{1n, G.At.parity(), Ar.Num{x}}]), Areas(two), Ln.Start(l, two), cs)) -> Bt.Slot.is(cs, two, l, 48n, x):
  match o h:
    case St.Own{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}:
      Ln.slot(cs, two, l, Ln.Halves(two), 48n, x, Ln.halves(two), a)

def in.two(b: Bool) -> S.Yes(Ew.All.in(Ne.Two(b), Ne.Two(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def none.in(b: Bool) -> S.Yes(Ew.All.in(Nil{}, Ne.Two(b))):
  {==}

# A helper
# --------

def shared.trans(+cs: Mm.Buffers, +ds: Mm.Buffers, +yb: Mm.Buffers, a: Sc.Shared.same(cs, ds), c: Sc.Shared.same(ds, yb)) -> Sc.Shared.same(cs, yb):
  match a c:
    case Tuple{a1, Tuple{a2, a3}} Tuple{c1, Tuple{c2, c3}}:
      (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 1), Mm.Buffers.at(ds, 1), Mm.Buffers.at(yb, 1), a1, c1), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 2), Mm.Buffers.at(ds, 2), Mm.Buffers.at(yb, 2), a2, c2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 3), Mm.Buffers.at(ds, 3), Mm.Buffers.at(yb, 3), a3, c3)))

# Left of ./lanes_end_told.bend, with the bank b in its list
def Left(+r: Er.Rep, +o: St.Own, +l: Nat, +two: Nat, +b: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And(V.All(Er.Rep.cells(r), Areas(two), Ln.Start(l, two), yb), Gc.And(Sa.After(r, l, two, cs), Gc.And(Bt.Slot.is(cs, two, l, 48n, U32.xor(q, 1)), Gc.And(V.All(St.Own.cells(o, Nil{}), Areas(two), Ln.Start(l, two), yb), Gc.And(Bt.Slot.is(yb, two, l, 48n, q), Gc.And(Ew.But(l, Ne.Two(b), two, yb, cs),
    Gc.And({W.Size(cs, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, Sc.Shared.same(cs, yb))))))))

def left(+r: Er.Rep, +o: St.Own, +l: Nat, +two: Nat, +b: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +eb: {Er.Rep.bank(r) == b : Bool}, h: Tl.Left(r, o, l, two, yb, cs, q)) -> Left(r, o, l, two, b, yb, cs, q):
  match h:
    case (a, (c, (d, (e, (f, (i, (j, k))))))):
      (a, (c, (seventh(o, l, two, U32.xor(q, 1), cs, d), (e, (Ln.slot(yb, two, l, Ln.Halves(two), 48n, q, Ln.halves(two), f), ((%eb : Ew.But(l, Ne.Two(_), two, yb, cs); i), (j, k)))))))

def helper.of(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32, +hl: Gc.Le(2n+i, 64n), +g: Et.Longs(two, yb), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +run: {Lane.Run(Lane.End(), Gr.U(1n+i), Me.St{vs, bs}) == T.Code(Ef.Last(), Gr.U(1n+i), Er.Vars(r, Ln.Halves(two), us), cs) : Maybe<&2, Me.St>}, +b6: Ew.But(1n+i, St.Six.xs(), two, ds, yb),
  +hk: Gc.Le(Shn.Rep.k(r), 8n), +nu: Ra.Numbers(r, 1n+i, two, b, us, ds), h: Left(r, Shn.Rep.own(r, en, jo, rd), 1n+i, two, b, yb, cs, q), x: Hp.Ex(Mm.Buffers, z => Co.Counted(1n+i, two, Er.Vars(r, Ln.Halves(two), us), cs, z))) -> Hp.Ex(Mm.Buffers, z => Ends(1n+i, two, b, w, vs, bs, yb, us, ds, r, en, jo, rd, cs, z)):
  match h x:
    case Tuple{+ce, Tuple{+af, Tuple{+s1, Tuple{+ow, Tuple{+s0, Tuple{+bt, Tuple{+sz, +sh}}}}}}} Tuple{+z, Tuple{+f, Tuple{+bn, Tuple{+sz2, +sh2}}}}:
      +l = {1n+i : Nat}
      +sm = {Et.small(two, yb, g) : Sw.Small(two)}
      +gc = {Et.longs.move(two, yb, cs, sz, g) : Et.Longs(two, cs)}
      +sy = {Equal.trans(Maybe<&2, U32>, W.Size(z, 0), W.Size(cs, 0), W.Size(yb, 0), sz2, sz) : {W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}}
      +an = {Ne.other(l, b, two, yb, z, sm, sy, shared.trans(z, cs, yb, sh2, sh), Ew.join(l, Ne.Two(b), Nil{}, Ne.Two(b), two, yb, cs, z, in.two(b), none.in(b), bt, bn)) : As.Ended(l, Bool.not(b), two, yb, z)}
      +sl = {slot.keep(l, two, 48n, U32.xor(q, 1), cs, z, Em.same(l, Nil{}, two, cs, z, Nat.add(Sl.Slice.links(two), 48n), hl, Sl.link.word(two, 48n, {==}), {==}, bn), s1) : Bt.Slot.is(z, two, l, 48n, U32.xor(q, 1))}
      (z, ((Er.Vars(r, Ln.Halves(two), us), Equal.trans(Maybe<&2, Me.St>, Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}), T.Code(Ef.Last(), Gr.U(l), Er.Vars(r, Ln.Halves(two), us), cs), Some{Me.St{Er.Vars(r, Ln.Halves(two), us), z}}, run, f)), ((e, b6), (((hk, (ce, ow)), nu),
        ((af, (sz2, (Cc.five.other(5n, l, two, Bool.not(b), cs, z, hl, {==}, bn), view(l, two, cs, hl, gc)))), (an, (Ba.own(64n, l, Bool.not(b), two, q, yb, z, {==}, an, s0, sl), Ba.classes(6n, i, Bool.not(b), two, w, yb, z, {==}, an))))))))

def bank.of(+r: Er.Rep, +l: Nat, +two: Nat, +b: Bool, +us: Vs(), +ds: Mm.Buffers, h: Ra.Numbers(r, l, two, b, us, ds)) -> {Er.Rep.bank(r) == b : Bool}:
  match h:
    case ((a, _), _):
      a

def size.of(+r: Er.Rep, +o: St.Own, +l: Nat, +two: Nat, +b: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +q: U32, h: Left(r, o, l, two, b, yb, cs, q)) -> {W.Size(cs, 0) == W.Size(yb, 0) : Maybe<&2, U32>}:
  match h:
    case (_, (_, (_, (_, (_, (_, (a, _))))))):
      a

# LEMMA
def helper(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32, +hl: Gc.Le(2n+i, 64n), +g: Et.Longs(two, yb), h: Ra.Half(1n+i, two, b, w, vs, bs, yb, us, ds, r, en, jo, rd, cs, q)) -> Hp.Ex(Mm.Buffers, z => Ends(1n+i, two, b, w, vs, bs, yb, us, ds, r, en, jo, rd, cs, z)):
  match h:
    case ((+e, (+run, +b6)), ((+f, (+rm, _)), ((+hk, +nu), +le))):
      +eb = {bank.of(r, 1n+i, two, b, us, ds, nu) : {Er.Rep.bank(r) == b : Bool}}
      +lt = {left(r, Shn.Rep.own(r, en, jo, rd), 1n+i, two, b, yb, cs, q, eb, le) : Left(r, Shn.Rep.own(r, en, jo, rd), 1n+i, two, b, yb, cs, q)}
      helper.of(i, two, b, w, vs, bs, yb, us, ds, r, en, jo, rd, cs, q, hl, g, e, run, b6, hk, nu, lt, Co.counted(1n+i, two, b, w, Er.Vars(r, Ln.Halves(two), us), cs, K.le.of_zero(i), hl, Et.longs.move(two, yb, cs, size.of(r, Shn.Rep.own(r, en, jo, rd), 1n+i, two, b, yb, cs, q, lt), g), L.room.puts(V.Un(R.State.us(Er.Rep.after(r)), Areas(two)), us, rm), Va.fix(r, 1n+i, two, b, w, us, rm, Va.fixes(1n+i, two, b, w, us, f))))

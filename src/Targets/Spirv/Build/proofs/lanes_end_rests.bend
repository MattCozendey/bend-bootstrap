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
import ./lanes_end_ids.bend as Id
import ./lanes_end_stay.bend as Stay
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

# the answer of the machine in its own words 3 to 5 stays, when it is not the first lane
def none.zero(b: Bool) -> {Q.Has(Ne.Two(b), 0n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def three.word(+l: Nat, +two: Nat, +b: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +p: Nat, +hp: Gc.Le(1n+p, 128n), +h: Ew.But(l, Ne.Two(b), two, yb, z)) -> As.Kept.word(l, two, yb, z, p):
  Em.same(l, Ne.Two(b), two, yb, z, p, hl, K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==}), (%Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 0n, Em.sub.word(two, p, K.le.trans(p, 1n+p, 128n, K.le.succ(p, p, K.le.refl(p)), hp))) : {Q.Has(Ne.Two(b), _) == False{} : Bool}; none.zero(b)), h)

def threes(+l: Nat, +two: Nat, +b: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +h: Ew.But(l, Ne.Two(b), two, yb, z)) -> As.Threes(l, two, yb, z):
  ((three.word(l, two, b, yb, z, hl, 5n, {==}, h), (three.word(l, two, b, yb, z, hl, 4n, {==}, h), three.word(l, two, b, yb, z, hl, 3n, {==}, h))), three.word(l, two, b, yb, z, hl, 0n, {==}, h))

def Answers(+l: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.Alt({l == 0n : Nat}, As.Threes(l, two, yb, z))

# x: the state x at the end. c: the bank of the next dispatch is Bool.not(b)
def Ends(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(Vs(), xv => {Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}), Gc.And(Gc.And({T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, Ew.But(l, St.Six.xs(), two, ds, yb)),
    Gc.And(Gc.And(La.Saved(r, en, jo, rd, l, two, yb), Ra.Numbers(r, l, two, b, us, ds)), Gc.And(Gc.And(Sa.After(r, l, two, cs), On.Moves(l, two, Bool.not(b), cs, z)), Gc.And(As.Ended(l, Bool.not(b), two, yb, z), Gc.And(X.Took(yb, z, two, l, w), Answers(l, two, yb, z)))))))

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
      +bz = {Ew.join(l, Ne.Two(b), Nil{}, Ne.Two(b), two, yb, cs, z, in.two(b), none.in(b), bt, bn) : Ew.But(l, Ne.Two(b), two, yb, z)}
      +an = {Ne.other(l, b, two, yb, z, sm, sy, shared.trans(z, cs, yb, sh2, sh), bz) : As.Ended(l, Bool.not(b), two, yb, z)}
      +sl = {slot.keep(l, two, 48n, U32.xor(q, 1), cs, z, Em.same(l, Nil{}, two, cs, z, Nat.add(Sl.Slice.links(two), 48n), hl, Sl.link.word(two, 48n, {==}), {==}, bn), s1) : Bt.Slot.is(z, two, l, 48n, U32.xor(q, 1))}
      (z, ((Er.Vars(r, Ln.Halves(two), us), Equal.trans(Maybe<&2, Me.St>, Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}), T.Code(Ef.Last(), Gr.U(l), Er.Vars(r, Ln.Halves(two), us), cs), Some{Me.St{Er.Vars(r, Ln.Halves(two), us), z}}, run, f)), ((e, b6), (((hk, (ce, ow)), nu),
        ((af, (sz2, (Cc.five.other(5n, l, two, Bool.not(b), cs, z, hl, {==}, bn), view(l, two, cs, hl, gc)))), (an, ((Ba.own(64n, l, Bool.not(b), two, q, yb, z, {==}, an, s0, sl), Ba.classes(6n, i, Bool.not(b), two, w, yb, z, {==}, an)), Inr{threes(l, two, b, yb, z, hl, bz)})))))))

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

# The first lane
# --------------

# with the words w and the variables v that Owner.end reads. 2^c lanes take part. x: the state at the end
def Firsts(+two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers) -> Data:
  Gc.And(Ends(0n, two, b, Bn.Pow(c), vs, bs, yb, us, ds, r, en, jo, rd, cs, z), Gc.And(Ho.Tells(w, v, two, b, c, yb, cs, z), Gc.And(Ho.Stays(two, yb, z, 123n), Gc.And(Ho.Stays(two, yb, z, 49n), Ho.Stays(two, yb, z, 20n)))))

# the last code of the first lane
def last(+vs: Vs(), +cs: Mm.Buffers, +hm: Ef.Has(vs, G.Me(), Gr.U(0n))) -> {T.Code(Ef.Last(), Gr.U(0n), vs, cs) == T.Code(G.Owner.end(), Gr.U(0n), vs, cs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Me(), 0), Some{0}, hm) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(Co.Own.put(), 0, vs, cs), T.Code(G.Owner.end(), 0, vs, cs)), us => ds => Some{Me.St{us, ds}})) == T.Code(G.Owner.end(), 0, vs, cs) : Maybe<&2, Me.St>}
  T.whole(T.Code(G.Owner.end(), 0, vs, cs))

# the other words of a link, from the state that the lane saved
def ended.classes(w: Fw.Words, v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Fw.Ended(w, v, two, b, c, bs, cs, 2, 0)) -> X.Classes.turned(6n, bs, cs, two, 0n, Bn.Pow(c)):
  match w v h:
    case Fw.Words{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} Fw.Vals{_, _, _, _, _} Tuple{_, Tuple{t, _}}:
      t

# a link that neither the end of the board nor the words for the others change
def stays(+two: Nat, +b: Bool, +q: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +hq: Gc.Le(1n+q, 128n), +n1: {Q.Has(Ne.Two(b), q) == False{} : Bool}, +n2: {Q.Has(Fw.Own.xs(b), q) == False{} : Bool}, +bt: Ew.But(0n, Ne.Two(b), two, yb, cs), +m: Fw.Mine(Sl.Slice.size(two), 0n, two, b, cs, z)) -> Ho.Stays(two, yb, z, q):
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  +j = {Em.At.word(0n, two, n) : U32}
  Equal.trans(Maybe<&2, U32>, Me.Read(z, 0, j), Me.Read(cs, 0, j), Me.Read(yb, 0, j), Cc.same.link(q, two, b, cs, z, hq, n2, m), Em.same(0n, Ne.Two(b), two, yb, cs, n, {==}, Sl.link.word(two, q, hq), Em.sub.link(two, q, Ne.Two(b), n1), bt))

def Three(b: Bool) -> Data:
  Gc.And(Gc.And({Q.Has(Ne.Two(b), 123n) == False{} : Bool}, {Q.Has(Fw.Own.xs(b), 123n) == False{} : Bool}), Gc.And(Gc.And({Q.Has(Ne.Two(b), 49n) == False{} : Bool}, {Q.Has(Fw.Own.xs(b), 49n) == False{} : Bool}), Gc.And(Gc.And({Q.Has(Ne.Two(b), 20n) == False{} : Bool}, {Q.Has(Fw.Own.xs(b), 20n) == False{} : Bool}), {Q.Has(Fw.Own.xs(b), 48n) == False{} : Bool})))

def three(b: Bool) -> Three(b):
  match b:
    case True{}:
      (({==}, {==}), (({==}, {==}), (({==}, {==}), {==})))
    case False{}:
      (({==}, {==}), (({==}, {==}), (({==}, {==}), {==})))

# The mode of the variable is the word of the mode
# -----------------------------------------------

def Mode(+two: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, m => Gc.And(Ef.Has(vs, G.Mode(), m), S.Link.is(bs, two, G.At.mode(), m)))

def own.mode(o: Va.Own, +two: Nat, +us: Vs(), +m: U32, a: Ef.Has(us, G.Mode(), m), h: L.Has.all(V.Un(Va.Own.facts(o), Areas(two)), us)) -> {m == Ho.Vals.m(Va.Own.vals(o)) : U32}:
  match o h:
    case Va.Own{+m1, _, _, _, _} Tuple{x, _}:
      K.some.inj(U32, m, m1, Equal.trans(Maybe<&2, U32>, Some{m}, Me.At(U32, us, G.Mode(), 0), Some{m1}, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, G.Mode(), 0), Some{m}, a), x))

def mode(+o: Va.Own, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, +fx: Ef.Fix(0n, two, b, w, vs), +gb: Et.Longs(two, bs), +e: {T.Code(Ef.Front(), Gr.U(0n), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +b6: Ew.But(0n, St.Six.xs(), two, ds, yb), +h: L.Has.all(V.Un(Va.Own.facts(o), Areas(two)), us), x: Mode(two, vs, bs)) -> S.Link.is(yb, two, G.At.mode(), Ho.Vals.m(Va.Own.vals(o))):
  match x:
    case Tuple{+m, Tuple{+a, +l}}:
      +hu = {Ru.keep(G.Mode(), m, Gr.U(0n), vs, bs, us, ds, {==}, e, a) : Ef.Has(us, G.Mode(), m)}
      +s1 = {Stay.own(two, b, w, vs, bs, us, ds, 49n, {==}, {==}, Et.all.fits(two, bs, gb), fx, e) : Ho.Stays(two, bs, ds, 49n)}
      +s2 = {Em.same(0n, St.Six.xs(), two, ds, yb, Nat.add(Sl.Slice.links(two), 49n), {==}, Sl.link.word(two, 49n, {==}), Em.sub.link(two, 49n, St.Six.xs(), {==}), b6) : Ho.Stays(two, ds, yb, 49n)}
      %own.mode(o, two, us, m, hu, h) : S.Link.is(yb, two, G.At.mode(), _)
      Ho.stay(two, ds, yb, 49n, m, s2, Ho.stay(two, bs, ds, 49n, m, s1, l))

def shared.last(+n: U32, +vs: Vs(), +cs: Mm.Buffers, +us: Vs(), +z: Mm.Buffers, +e: {T.Code(G.Owner.end(), n, vs, cs) == Some{Me.St{us, z}} : Maybe<&2, Me.St>}) -> Sc.Shared.same(z, cs):
  (Dr.dry(G.Owner.end(), 1, {==})(n)(vs)(cs)(us)(z)(e), (Dr.dry(G.Owner.end(), 2, {==})(n)(vs)(cs)(us)(z)(e), Dr.dry(G.Owner.end(), 3, {==})(n)(vs)(cs)(us)(z)(e)))

def first.of(+o: Va.Own, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32, +w: Fw.Words, +hc: Gc.Le(c, 6n), +g: Et.Longs(two, yb), +rm: L.Room(Er.Vars(r, Ln.Halves(two), us)), +e: {T.Code(Ef.Front(), Gr.U(0n), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +run: {Lane.Run(Lane.End(), Gr.U(0n), Me.St{vs, bs}) == T.Code(Ef.Last(), Gr.U(0n), Er.Vars(r, Ln.Halves(two), us), cs) : Maybe<&2, Me.St>}, +b6: Ew.But(0n, St.Six.xs(), two, ds, yb),
  +hk: Gc.Le(Shn.Rep.k(r), 8n), +nu: Ra.Numbers(r, 0n, two, b, us, ds), +hm: Ef.Has(Er.Vars(r, Ln.Halves(two), us), G.Me(), Gr.U(0n)), +ha: L.Has.all(Fw.Facts(Va.Own.vals(o), two, b, c), Er.Vars(r, Ln.Halves(two), us)), +al: C.All(Fw.Cells(w), 0, Fw.Links(two), cs), +mo: S.Link.is(yb, two, G.At.mode(), Ho.Vals.m(Va.Own.vals(o))), h: Left(r, Shn.Rep.own(r, en, jo, rd), 0n, two, b, yb, cs, q), +t3: Three(b),
    x: Hp.Ex(Mm.Buffers, z => Fw.Ran(w, Va.Own.vals(o), two, b, c, Er.Vars(r, Ln.Halves(two), us), cs, z))) -> Hp.Ex(Mm.Buffers, z => Firsts(two, b, c, vs, bs, yb, us, ds, r, en, jo, rd, cs, w, Va.Own.vals(o), z)):
  match h t3 x:
    case Tuple{+ce, Tuple{+af, Tuple{+s1, Tuple{+ow, Tuple{+s0, Tuple{+bt, Tuple{+sz, +sh}}}}}}} Tuple{Tuple{+p1, +p2}, Tuple{Tuple{+p3, +p4}, Tuple{Tuple{+p5, +p6}, +p7}}} Tuple{+z, +ra}:
      +vv = {Va.Own.vals(o) : Fw.Vals}
      +ws = {Er.Vars(r, Ln.Halves(two), us) : Vs()}
      +sm = {Et.small(two, yb, g) : Sw.Small(two)}
      +gc = {Et.longs.move(two, yb, cs, sz, g) : Et.Longs(two, cs)}
      +xv = {L.Puts(Tx.Told(b), ws) : Vs()}
      +rn = {K.p2.fst({Fw.Run(ws, cs) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}, Gc.And(C.All(Fw.After(w, vv, two, b, c), 0, Fw.Links(two), z), Fw.Ended(w, vv, two, b, c, cs, z, 2, 0)), ra) : {T.Code(G.Owner.end(), Gr.U(0n), ws, cs) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}}
      +ed = {K.p2.snd(C.All(Fw.After(w, vv, two, b, c), 0, Fw.Links(two), z), Fw.Ended(w, vv, two, b, c, cs, z, 2, 0), K.p2.snd({Fw.Run(ws, cs) == Some{Me.St{xv, z}} : Maybe<&2, Me.St>}, Gc.And(C.All(Fw.After(w, vv, two, b, c), 0, Fw.Links(two), z), Fw.Ended(w, vv, two, b, c, cs, z, 2, 0)), ra)) : Fw.Ended(w, vv, two, b, c, cs, z, 2, 0)}
      +sz2 = {Sz.sizes(G.Owner.end(), 0, {==})(Gr.U(0n))(ws)(cs)(xv)(z)(rn) : {W.Size(z, 0) == W.Size(cs, 0) : Maybe<&2, U32>}}
      +sy = {Equal.trans(Maybe<&2, U32>, W.Size(z, 0), W.Size(cs, 0), W.Size(yb, 0), sz2, sz) : {W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}}
      +mi = {Fw.mine(w, vv, 0n, two, b, c, ws, cs, z, hc, rm, gc, ha, al, {==}, ra) : Fw.Mine(Sl.Slice.size(two), 0n, two, b, cs, z)}
      +an = {Ne.first(w, vv, two, b, c, ws, yb, cs, z, sm, sy, shared.trans(z, cs, yb, shared.last(Gr.U(0n), ws, cs, xv, z, rn), sh), bt, (hc, (rm, (gc, (ha, (al, ra)))))) : As.Ended(0n, Bool.not(b), two, yb, z)}
      +sl = {slot.keep(0n, two, 48n, U32.xor(q, 1), cs, z, Cc.same.link(48n, two, b, cs, z, {==}, p7, mi), s1) : Bt.Slot.is(z, two, 0n, 48n, U32.xor(q, 1))}
      (z, (((xv, Equal.trans(Maybe<&2, Me.St>, Lane.Run(Lane.End(), Gr.U(0n), Me.St{vs, bs}), T.Code(Ef.Last(), Gr.U(0n), ws, cs), Some{Me.St{xv, z}}, run, Equal.trans(Maybe<&2, Me.St>, T.Code(Ef.Last(), Gr.U(0n), ws, cs), T.Code(G.Owner.end(), Gr.U(0n), ws, cs), Some{Me.St{xv, z}}, last(ws, cs, hm), rn))), ((e, b6), (((hk, (ce, ow)), nu),
        ((af, (sz2, (Cc.five.first(5n, two, b, cs, z, {==}, mi), view(0n, two, cs, {==}, gc)))), (an, ((Ba.own(64n, 0n, Bool.not(b), two, q, yb, z, {==}, an, s0, sl), Ba.classes.first(6n, b, two, Bn.Pow(c), yb, cs, z, {==}, bt, ended.classes(w, vv, two, b, c, cs, z, ed))), Inl{{==}})))))),
          ((Cc.far(Fw.Cells(w), two, b, yb, cs, Cc.clear.far(w, b), Ew.back(0n, Ne.Two(b), two, yb, cs, bt), al), (ed, mo)), (stays(two, b, 123n, yb, cs, z, {==}, p1, p2, bt, mi), (stays(two, b, 49n, yb, cs, z, {==}, p3, p4, bt, mi), stays(two, b, 20n, yb, cs, z, {==}, p5, p6, bt, mi))))))

def me.of(+two: Nat, +b: Bool, +w: Nat, +ws: Vs(), h: Ef.Fix(0n, two, b, w, ws)) -> Ef.Has(ws, G.Me(), Gr.U(0n)):
  match h:
    case (a, _):
      a

def first.run(+two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32, +hc: Gc.Le(c, 6n), +g: Et.Longs(two, yb), +gb: Et.Longs(two, bs), +fx: Ef.Fix(0n, two, b, Bn.Pow(c), vs), +mo: Mode(two, vs, bs), +h: Ra.Half(0n, two, b, Bn.Pow(c), vs, bs, yb, us, ds, r, en, jo, rd, cs, q), x: Hp.Ex(Fw.Words, w => C.All(Fw.Cells(w), 0, Fw.Links(two), cs)), y: Hp.Ex(Va.Own, o => L.Has.all(V.Un(Va.Own.facts(o), Areas(two)), us))) -> Hp.Ex(Fw.Words, w => Hp.Ex(Fw.Vals, v => Hp.Ex(Mm.Buffers, z => Firsts(two, b, c, vs, bs, yb, us, ds, r, en, jo, rd, cs, w, v, z)))):
  match h x y:
    case Tuple{Tuple{+e, Tuple{+run, +b6}}, Tuple{Tuple{+f, Tuple{+rm, _}}, Tuple{Tuple{+hk, +nu}, +le}}} Tuple{+w, +al} Tuple{+o, +ho}:
      +ws = {Er.Vars(r, Ln.Halves(two), us) : Vs()}
      +lt = {left(r, Shn.Rep.own(r, en, jo, rd), 0n, two, b, yb, cs, q, bank.of(r, 0n, two, b, us, ds, nu), le) : Left(r, Shn.Rep.own(r, en, jo, rd), 0n, two, b, yb, cs, q)}
      +gc = {Et.longs.move(two, yb, cs, size.of(r, Shn.Rep.own(r, en, jo, rd), 0n, two, b, yb, cs, q, lt), g) : Et.Longs(two, cs)}
      +rm2 = {L.room.puts(V.Un(R.State.us(Er.Rep.after(r)), Areas(two)), us, rm) : L.Room(ws)}
      +fi = {Va.fix(r, 0n, two, b, Bn.Pow(c), us, rm, Va.fixes(0n, two, b, Bn.Pow(c), us, f)) : Ef.Fix(0n, two, b, Bn.Pow(c), ws)}
      +ha = {Va.own.of(r, o, two, b, c, us, rm, fi, ho) : L.Has.all(Fw.Facts(Va.Own.vals(o), two, b, c), ws)}
      (w, (Va.Own.vals(o), first.of(o, two, b, c, vs, bs, yb, us, ds, r, en, jo, rd, cs, q, w, hc, g, rm2, e, run, b6, hk, nu, me.of(two, b, Bn.Pow(c), ws, fi), ha, al, mode(o, two, b, Bn.Pow(c), vs, bs, us, ds, yb, fx, gb, e, b6, ho, mo), lt, three(b),
        Fw.ran(w, Va.Own.vals(o), two, b, c, ws, cs, hc, Et.small(two, yb, g), rm2, ha, al))))

# LEMMA
def first(+two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32, +hc: Gc.Le(c, 6n), +g: Et.Longs(two, yb), +gb: Et.Longs(two, bs), +fx: Ef.Fix(0n, two, b, Bn.Pow(c), vs), +mo: Mode(two, vs, bs), h: Ra.Half(0n, two, b, Bn.Pow(c), vs, bs, yb, us, ds, r, en, jo, rd, cs, q)) -> Hp.Ex(Fw.Words, w => Hp.Ex(Fw.Vals, v => Hp.Ex(Mm.Buffers, z => Firsts(two, b, c, vs, bs, yb, us, ds, r, en, jo, rd, cs, w, v, z)))):
  match h:
    case ((+e, (+run, +b6)), ((+f, (+rm, +gd)), ((+hk, +nu), +le))):
      +lt = {left(r, Shn.Rep.own(r, en, jo, rd), 0n, two, b, yb, cs, q, bank.of(r, 0n, two, b, us, ds, nu), le) : Left(r, Shn.Rep.own(r, en, jo, rd), 0n, two, b, yb, cs, q)}
      first.run(two, b, c, vs, bs, yb, us, ds, r, en, jo, rd, cs, q, hc, g, gb, fx, mo, ((e, (run, b6)), ((f, (rm, gd)), ((hk, nu), le))), Fw.words(two, cs, Et.longs.move(two, yb, cs, size.of(r, Shn.Rep.own(r, en, jo, rd), 0n, two, b, yb, cs, q, lt), g)), Va.owns(us, Areas(two), rm))

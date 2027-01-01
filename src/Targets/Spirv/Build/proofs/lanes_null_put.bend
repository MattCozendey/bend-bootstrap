# A helper that ends, with another word 17
# ========================================
#
# A helper that finds the value that it waited for keeps its state as it was when it saves, with the word 17 (Left.code of ./lanes_lane.bend). No run of the lane ends with this word. But the state is there: what the end of the lane leaves, with the same word
# put in. Put: the buffers cs are bs with the 4 in the word 17 of the lane l.
#
#   LEMMA ended, took, answers, knows   what ./lanes_end_join.bend gives of an end from yb to z holds from yb2 to z2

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
import ./lanes_end_join.bend as J

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Xs() -> Ew.Nats():
  [17n]

# The word
# --------

def put.step(+a: U32, +s: U32) -> St.Step:
  St.Step{G.Hold(G.K(17), G.K(4), Ma.End()), Nil{}, [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{s}}], [V.Cell{1n, 17, Ar.Num{a}}], [V.Cell{1n, 17, Ar.Num{4}}], Xs()}

def put.goes(+a: U32, +s: U32, +half: Nat) -> St.Goes(put.step(a, s), half):
  ({==}, ((Inr{{==}}, Unit{}), {==}))

def Put(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Size(cs, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(cs, bs)), Gc.And(V.All([V.Cell{1n, 17, Ar.Num{4}}], Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs), Ew.But(l, Xs(), two, bs, cs)))

def Hold() -> Sh.Code:
  G.Hold(G.K(17), G.K(4), Ma.End())

def Did(+l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({T.Code(Hold(), n, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Put(l, two, bs, cs))

def put.end(+l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +su: St.Has(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs), +r: St.Ran(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs)) -> Did(l, two, n, vs, bs, cs):
  match r:
    case (+e, +al):
      (e, ((Sz.sizes(Hold(), 0, {==})(n)(vs)(bs)(vs)(cs)(e), (Dr.dry(Hold(), 1, {==})(n)(vs)(bs)(vs)(cs)(e), (Dr.dry(Hold(), 2, {==})(n)(vs)(bs)(vs)(cs)(e), Dr.dry(Hold(), 3, {==})(n)(vs)(bs)(vs)(cs)(e)))),
        (al, St.but(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs, Ln.halves(two), Et.all.fits(two, bs, g), hl, Ln.fine(two, Et.small(two, bs, g)), rm, put.goes(a, Ln.Start(l, two), Ln.Halves(two)), su, r))))

def put.ran(+l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +a: U32, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +su: St.Has(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs), x: Sigma<&2, &2, Mm.Buffers, cs => St.Ran(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs)>) -> Hp.Ex(Mm.Buffers, cs => Did(l, two, n, vs, bs, cs)):
  match x:
    case (+cs, +r):
      (cs, put.end(l, two, n, vs, bs, cs, a, hl, rm, g, su, r))

def put.of(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), f: Ef.Fix(l, two, b, w, vs), c: Et.Cell(l, two, Ln.Halves(two), bs, 1n, 17)) -> Hp.Ex(Mm.Buffers, cs => Did(l, two, n, vs, bs, cs)):
  match f c:
    case Tuple{_, Tuple{+hb, Tuple{_, Tuple{+hr, _}}}} Tuple{+a, +h}:
      +su = {((hr, (hb, Unit{})), ({==}, (hb, (h, Unit{})))) : St.Has(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs)}
      put.ran(l, two, n, vs, bs, a, hl, rm, g, su, St.ran(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, Ln.fine(two, Et.small(two, bs, g)), rm, put.goes(a, Ln.Start(l, two), Ln.Halves(two)), su))

# LEMMA. The code puts the word, and it has a meaning
def put(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +f: Ef.Fix(l, two, b, w, vs)) -> Hp.Ex(Mm.Buffers, cs => Did(l, two, n, vs, bs, cs)):
  put.of(l, two, b, w, n, vs, bs, hl, rm, g, f, Et.link(l, two, Ln.Halves(two), bs, 17n, Ln.halves(two), hl, {==}, {==}, g))

# THE FOUR BUFFERS
# ----------------

# from yb to z, and both with the word: yb2, z2
def Square(+l: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers) -> Data:
  Gc.And(Put(l, two, yb, yb2), Put(l, two, z, z2))

def but.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(l, two, bs, cs)) -> Ew.But(l, Xs(), two, bs, cs):
  match h:
    case (_, (_, b)):
      b

def four.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(l, two, bs, cs)) -> V.Holds(1n, 17, 4, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs):
  match h:
    case (_, ((a, _), _)):
      a

def four.same(+l: Nat, +two: Nat, +cs: Mm.Buffers, +es: Mm.Buffers, a: V.Holds(1n, 17, 4, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs), c: V.Holds(1n, 17, 4, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), es)) -> Em.Same(l, two, Nat.add(Sl.Slice.links(two), 17n), cs, es):
  match a c:
    case Tuple{+a, _} Tuple{+c, _}:
      %Em.place(l, two, Ln.Halves(two), 17n, Ln.halves(two)) : {Me.Read(es, 0, _) == Me.Read(cs, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(es, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, 17)), Some{4}, Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, 17)), c, Equal.sym(Mu(), Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, 17)), Some{4}, a))

def chain(+b: Mm.Buffers, +c: Mm.Buffers, +b2: Mm.Buffers, +c2: Mm.Buffers, +k: U32, e1: {Me.Read(b2, 0, k) == Me.Read(b, 0, k) : Mu()}, e: {Me.Read(c, 0, k) == Me.Read(b, 0, k) : Mu()}, e2: {Me.Read(c2, 0, k) == Me.Read(c, 0, k) : Mu()}) -> {Me.Read(c2, 0, k) == Me.Read(b2, 0, k) : Mu()}:
  Equal.trans(Mu(), Me.Read(c2, 0, k), Me.Read(c, 0, k), Me.Read(b2, 0, k), e2, Equal.trans(Mu(), Me.Read(c, 0, k), Me.Read(b, 0, k), Me.Read(b2, 0, k), e, Equal.sym(Mu(), Me.Read(b2, 0, k), Me.Read(b, 0, k), e1)))

def no.more(b: Bool, +k: U32, +cs: Mm.Buffers, +es: Mm.Buffers, h: Gc.Alt(S.Yes(b && False{}), {Me.Read(es, 0, k) == Me.Read(cs, 0, k) : Mu()})) -> {Me.Read(es, 0, k) == Me.Read(cs, 0, k) : Mu()}:
  match b h:
    case True{} Inl{e}:
      K.ff(({Me.Read(es, 0, k) == Me.Read(cs, 0, k) : Mu()}), e)
    case False{} Inl{e}:
      K.ff(({Me.Read(es, 0, k) == Me.Read(cs, 0, k) : Mu()}), e)
    case _ Inr{e}:
      e

def raw.one(+i: Nat, +l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers, +p: Nat, +e: Em.Same(l, two, Nat.add(Sl.Slice.links(two), 17n), yb2, z2), a: Ew.Word.but(Nat.is_eq(i, l), Xs(), Sl.Slice.links(two), Sw.At(i, two), yb, yb2, p),
  h: Gc.Alt(S.Yes(Nat.is_eq(i, l) && Q.Is.loose(r, Sl.Slice.links(two), p)), {Me.Read(z, 0, U32.add(Sw.At(i, two), Gr.U(p))) == Me.Read(yb, 0, U32.add(Sw.At(i, two), Gr.U(p))) : Mu()}), c: Ew.Word.but(Nat.is_eq(i, l), Xs(), Sl.Slice.links(two), Sw.At(i, two), z, z2, p)) ->
  Gc.Alt(S.Yes(Nat.is_eq(i, l) && Q.Is.loose(r, Sl.Slice.links(two), p)), {Me.Read(z2, 0, U32.add(Sw.At(i, two), Gr.U(p))) == Me.Read(yb2, 0, U32.add(Sw.At(i, two), Gr.U(p))) : Mu()}):
  match a h c:
    case _ Inl{x} _:
      Inl{x}
    case Inl{x} Inr{_} _:
      Inr{no.more(Nat.is_eq(i, l), U32.add(Sw.At(i, two), Gr.U(p)), yb2, z2, Em.drop.word(i, l, 16n, Nil{}, two, yb2, z2, p, e, Inl{x}))}
    case Inr{_} Inr{_} Inl{x}:
      Inr{no.more(Nat.is_eq(i, l), U32.add(Sw.At(i, two), Gr.U(p)), yb2, z2, Em.drop.word(i, l, 16n, Nil{}, two, yb2, z2, p, e, Inl{x}))}
    case Inr{a} Inr{h} Inr{c}:
      Inr{chain(yb, z, yb2, z2, U32.add(Sw.At(i, two), Gr.U(p)), a, h, c)}

def raw(n: Nat, +i: Nat, +l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers, +e: Em.Same(l, two, Nat.add(Sl.Slice.links(two), 17n), yb2, z2), a: Ew.Slice.but(n, Nat.is_eq(i, l), Xs(), Sl.Slice.links(two), Sw.At(i, two), yb, yb2), h: Q.Raw.sim(n, Nat.is_eq(i, l), r, Sl.Slice.links(two), Sw.At(i, two), yb, z),
  c: Ew.Slice.but(n, Nat.is_eq(i, l), Xs(), Sl.Slice.links(two), Sw.At(i, two), z, z2)) -> Q.Raw.sim(n, Nat.is_eq(i, l), r, Sl.Slice.links(two), Sw.At(i, two), yb2, z2):
  match n a h c:
    case 0n _ _ _:
      Unit{}
    case 1n++p Tuple{a, a2} Tuple{h, h2} Tuple{c, c2}:
      (raw.one(i, l, r, two, yb, z, yb2, z2, p, e, a, h, c), raw(p, i, l, r, two, yb, z, yb2, z2, e, a2, h2, c2))

# The heads
# ---------

def heads.back(n: Nat, +at: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: S.Words.both(n, cs, 0, at, bs, 0, at)) -> S.Words.both(n, bs, 0, at, cs, 0, at):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{e, t}:
      (Equal.sym(Mu(), Me.Read(cs, 0, Gr.U(Nat.add(at, p))), Me.Read(bs, 0, Gr.U(Nat.add(at, p))), e), heads.back(p, at, bs, cs, t))

def heads.join(n: Nat, +at: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: S.Words.both(n, bs, 0, at, as, 0, at), c: S.Words.both(n, cs, 0, at, bs, 0, at)) -> S.Words.both(n, cs, 0, at, as, 0, at):
  match n a c:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{e, t} Tuple{f, u}:
      (Ne.tr(at, p, as, bs, cs, e, f), heads.join(p, at, as, bs, cs, t, u))

def word.zero(+at: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, h: S.Words.both(5n, cs, 0, at, bs, 0, at), c: S.Control.is(bs, Gr.U(at), x)) -> S.Control.is(cs, Gr.U(at), x):
  match h:
    case (_, (_, (_, (_, (e, _))))):
      Equal.trans(Mu(), Me.Read(cs, 0, Gr.U(at)), Me.Read(bs, 0, Gr.U(at)), Some{x}, (%K.add.zero(at) : {Me.Read(cs, 0, Gr.U(_)) == Me.Read(bs, 0, Gr.U(_)) : Mu()}; e), c)

def status.to(+at: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Q.Status(as, bs, at), +c: S.Words.both(5n, cs, 0, at, bs, 0, at)) -> Q.Status(as, cs, at):
  match h:
    case Inl{x}:
      Inl{heads.join(5n, at, as, bs, cs, x, c)}
    case Inr{Tuple{x, Inl{y}}}:
      Inr{(x, Inl{word.zero(at, 0, bs, cs, c, y)})}
    case Inr{Tuple{x, Inr{y}}}:
      Inr{(x, Inr{word.zero(at, 4, bs, cs, c, y)})}

def status.tos(i: Nat, +at: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Q.Status.of(i, as, bs, at), +c: S.Words.both(5n, cs, 0, at, bs, 0, at)) -> Q.Status.of(i, as, cs, at):
  match i h:
    case 0n h:
      status.to(at, as, bs, cs, h, c)
    case 1n++_ h:
      heads.join(5n, at, as, bs, cs, h, c)

def slices(k: Nat, +l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers, +hk: Gc.Le(k, 64n), +e: Em.Same(l, two, Nat.add(Sl.Slice.links(two), 17n), yb2, z2), +b1: Ew.But(l, Xs(), two, yb, yb2), +b2: Ew.But(l, Xs(), two, z, z2), a: Ew.Slices.but(k, l, Xs(), two, yb, yb2), h: Q.Slices.sim(k, l, r, two, yb, z), c: Ew.Slices.but(k, l, Xs(), two, z, z2)) ->
  Q.Slices.sim(k, l, r, two, yb2, z2):
  match k a h c:
    case 0n _ _ _:
      Unit{}
    case 1n++i Tuple{a, a2} Tuple{Tuple{h, s}, h2} Tuple{c, c2}:
      +at = {Nat.mul(i, Sl.Slice.size(two)) : Nat}
      ((raw(Sl.Slice.size(two), i, l, r, two, yb, z, yb2, z2, e, a, h, c), status.tos(i, at, yb2, z, z2, Ne.status.joins(i, at, yb2, yb, z, heads.back(5n, at, yb, yb2, Ne.heads(5n, i, l, Xs(), two, yb, yb2, hk, {==}, {==}, b1)), s), Ne.heads(5n, i, l, Xs(), two, z, z2, hk, {==}, {==}, b2))),
        slices(i, l, r, two, yb, z, yb2, z2, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), e, b1, b2, a2, h2, c2))

def wish(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers, +a: {S.Link(yb2, two, G.At.short()) == S.Link(yb, two, G.At.short()) : Mu()}, c: {S.Link(z2, two, G.At.short()) == S.Link(z, two, G.At.short()) : Mu()}, h: Q.Wish(two, yb, z)) -> Q.Wish(two, yb2, z2):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Mu(), S.Link(z2, two, G.At.short()), S.Link(z, two, G.At.short()), S.Link(yb2, two, G.At.short()), c, Equal.trans(Mu(), S.Link(z, two, G.At.short()), S.Link(yb, two, G.At.short()), S.Link(yb2, two, G.At.short()), e, Equal.sym(Mu(), S.Link(yb2, two, G.At.short()), S.Link(yb, two, G.At.short()), a)))}
    case Inr{x}:
      Inr{Equal.trans(Mu(), S.Link(yb2, two, G.At.short()), S.Link(yb, two, G.At.short()), Some{1}, a, x)}

def one.same(+c: U32, +yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers, a: Sc.Buffer.same(yb2, yb, c), h: Sc.Buffer.same(z, yb, c), d: Sc.Buffer.same(z2, z, c)) -> Sc.Buffer.same(z2, yb2, c):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z2, c), Mm.Buffers.at(z, c), Mm.Buffers.at(yb2, c), d, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, c), Mm.Buffers.at(yb, c), Mm.Buffers.at(yb2, c), h, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(yb2, c), Mm.Buffers.at(yb, c), a)))

def shared(+yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers, a: Sc.Shared.same(yb2, yb), h: Sc.Shared.same(z, yb), d: Sc.Shared.same(z2, z)) -> Sc.Shared.same(z2, yb2):
  match a h d:
    case Tuple{a1, Tuple{a2, a3}} Tuple{h1, Tuple{h2, h3}} Tuple{d1, Tuple{d2, d3}}:
      (one.same(1, yb, z, yb2, z2, a1, h1, d1), (one.same(2, yb, z, yb2, z2, a2, h2, d2), one.same(3, yb, z, yb2, z2, a3, h3, d3)))

# LEMMA
def ended(+l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +yb2: Mm.Buffers, +z2: Mm.Buffers, p: Put(l, two, yb, yb2), q: Put(l, two, z, z2), an: As.Ended(l, r, two, yb, z)) -> As.Ended(l, r, two, yb2, z2):
  match p q an:
    case Tuple{Tuple{s1, h1}, Tuple{Tuple{f1, _}, +b1}} Tuple{Tuple{s2, h2}, Tuple{Tuple{f2, _}, +b2}} Tuple{sm, Tuple{s, Tuple{h, Tuple{sl, w}}}}:
      (sm, (Equal.trans(Mu(), W.Size(z2, 0), W.Size(z, 0), W.Size(yb2, 0), s2, Equal.trans(Mu(), W.Size(z, 0), W.Size(yb, 0), W.Size(yb2, 0), s, Equal.sym(Mu(), W.Size(yb2, 0), W.Size(yb, 0), s1))), (shared(yb, z, yb2, z2, h1, h, h2),
        (slices(64n, l, r, two, yb, z, yb2, z2, {==}, four.same(l, two, yb2, z2, f1, f2), b1, b2, b1, sl, b2), wish(two, yb, z, yb2, z2, Ne.short.same(l, Xs(), two, yb, yb2, {==}, b1), Ne.short.same(l, Xs(), two, z, z2, {==}, b2), w)))))

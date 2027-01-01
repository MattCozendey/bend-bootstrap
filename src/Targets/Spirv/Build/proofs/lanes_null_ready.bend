# The results of a helper that goes on are cut
# ============================================
#
# Left.code of ./lanes_lane.bend puts the results without the last entry in the word 103 when the save is over and the word 17 is put. ./lanes_null_put.bend has the end of the lane for the word 17. Here is the same end with the other word 103.
#
#   LEMMA cut     what Left.code puts there is one word
#   LEMMA ready   what the lane leaves, with another word 103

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
import ./lanes_ghost.bend as Gh
import ./lanes_null_put.bend as Np

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Xs() -> Ew.Nats():
  [103n]

# The word
# --------

def put.step(+x: U32, +a: U32, +s: U32) -> St.Step:
  St.Step{G.Hold(G.K(103), G.K(x), Ma.End()), Nil{}, [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{s}}], [V.Cell{1n, 103, Ar.Num{a}}], [V.Cell{1n, 103, Ar.Num{x}}], Xs()}

def put.goes(+x: U32, +a: U32, +s: U32, +half: Nat) -> St.Goes(put.step(x, a, s), half):
  ({==}, ((Inr{{==}}, Unit{}), {==}))

def Put(+x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Size(cs, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(cs, bs)), Gc.And(V.All([V.Cell{1n, 103, Ar.Num{x}}], Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs), Ew.But(l, Xs(), two, bs, cs)))

def Hold(+x: U32) -> Sh.Code:
  G.Hold(G.K(103), G.K(x), Ma.End())

def Did(+x: U32, +l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({T.Code(Hold(x), n, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Put(x, l, two, bs, cs))

def put.end(+x: U32, +l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +su: St.Has(put.step(x, a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs), +r: St.Ran(put.step(x, a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs)) -> Did(x, l, two, n, vs, bs, cs):
  match r:
    case (+e, +al):
      (e, ((Sz.sizes(Hold(x), 0, {==})(n)(vs)(bs)(vs)(cs)(e), (Dr.dry(Hold(x), 1, {==})(n)(vs)(bs)(vs)(cs)(e), (Dr.dry(Hold(x), 2, {==})(n)(vs)(bs)(vs)(cs)(e), Dr.dry(Hold(x), 3, {==})(n)(vs)(bs)(vs)(cs)(e)))),
        (al, St.but(put.step(x, a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs, Ln.halves(two), Et.all.fits(two, bs, g), hl, Ln.fine(two, Et.small(two, bs, g)), rm, put.goes(x, a, Ln.Start(l, two), Ln.Halves(two)), su, r))))

def put.ran(+x: U32, +l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +a: U32, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +su: St.Has(put.step(x, a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs), y: Sigma<&2, &2, Mm.Buffers, cs => St.Ran(put.step(x, a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs)>) -> Hp.Ex(Mm.Buffers, cs => Did(x, l, two, n, vs, bs, cs)):
  match y:
    case (+cs, +r):
      (cs, put.end(x, l, two, n, vs, bs, cs, a, hl, rm, g, su, r))

def put.of(+x: U32, +l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), f: Ef.Fix(l, two, b, w, vs), c: Et.Cell(l, two, Ln.Halves(two), bs, 1n, 103)) -> Hp.Ex(Mm.Buffers, cs => Did(x, l, two, n, vs, bs, cs)):
  match f c:
    case Tuple{_, Tuple{+hb, Tuple{_, Tuple{+hr, _}}}} Tuple{+a, +h}:
      +su = {((hr, (hb, Unit{})), ({==}, (hb, (h, Unit{})))) : St.Has(put.step(x, a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs)}
      put.ran(x, l, two, n, vs, bs, a, hl, rm, g, su, St.ran(put.step(x, a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, Ln.fine(two, Et.small(two, bs, g)), rm, put.goes(x, a, Ln.Start(l, two), Ln.Halves(two)), su))

# LEMMA. The code puts the word, and it has a meaning
def put(+x: U32, +l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +f: Ef.Fix(l, two, b, w, vs)) -> Hp.Ex(Mm.Buffers, cs => Did(x, l, two, n, vs, bs, cs)):
  put.of(x, l, two, b, w, n, vs, bs, hl, rm, g, f, Et.link(l, two, Ln.Halves(two), bs, 103n, Ln.halves(two), hl, {==}, {==}, g))

def but.of(+x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(x, l, two, bs, cs)) -> Ew.But(l, Xs(), two, bs, cs):
  match h:
    case (_, (_, b)):
      b

def four.of(+x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(x, l, two, bs, cs)) -> V.Holds(1n, 103, x, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs):
  match h:
    case (_, ((a, _), _)):
      a

def size.of(+x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(x, l, two, bs, cs)) -> {W.Size(cs, 0) == W.Size(bs, 0) : Mu()}:
  match h:
    case ((a, _), _):
      a

def shared.of(+x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(x, l, two, bs, cs)) -> Sc.Shared.same(cs, bs):
  match h:
    case ((_, a), _):
      a

# What Left.code puts there
# -------------------------

def Value() -> Sh.Exp:
  Ma.And(G.V(G.Ready()), Lane.Left.bits())

def Cut() -> Sh.Code:
  G.Hold(G.K(G.At.ready()), Value(), Ma.End())

def At(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Mu():
  Me.Exp.eval(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(103))), n, vs, bs)

def Got(at: Mu(), +m: Mu(), +vs: Vs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Maybe.bind(&2, U32, Me.St, at, +j => Maybe.bind(&2, U32, Me.St, m, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, x), cs => Some{Me.St{vs, cs}})))

def cut.is(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {T.Code(Cut(), n, vs, bs) == Got(At(n, vs, bs), Me.Exp.eval(Value(), n, vs, bs), vs, bs) : Maybe<&2, Me.St>}:
  {==}

def hold.is(+x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {T.Code(Hold(x), n, vs, bs) == Got(At(n, vs, bs), Some{x}, vs, bs) : Maybe<&2, Me.St>}:
  {==}

def some.of(at: Mu(), m: Mu(), +vs: Vs(), +bs: Mm.Buffers, +s: Me.St, e: {Got(at, m, vs, bs) == Some{s} : Maybe<&2, Me.St>}) -> Hp.Ex(U32, x => {Got(at, Some{x}, vs, bs) == Some{s} : Maybe<&2, Me.St>}):
  match at m e:
    case None{} _ e:
      Empty.absurd(Hp.Ex(U32, x => {Got(None{}, Some{x}, vs, bs) == Some{s} : Maybe<&2, Me.St>}), K.none.some(Me.St, Empty, s, e))
    case Some{+j} None{} e:
      Empty.absurd(Hp.Ex(U32, x => {Got(Some{j}, Some{x}, vs, bs) == Some{s} : Maybe<&2, Me.St>}), K.none.some(Me.St, Empty, s, e))
    case Some{+j} Some{+x} e:
      (x, e)

def hold.to(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +s: Me.St, h: Hp.Ex(U32, x => {Got(At(n, vs, bs), Some{x}, vs, bs) == Some{s} : Maybe<&2, Me.St>})) -> Hp.Ex(U32, x => {T.Code(Hold(x), n, vs, bs) == Some{s} : Maybe<&2, Me.St>}):
  match h:
    case (+x, e):
      (x, Equal.trans(Maybe<&2, Me.St>, T.Code(Hold(x), n, vs, bs), Got(At(n, vs, bs), Some{x}, vs, bs), Some{s}, hold.is(x, n, vs, bs), e))

# LEMMA
def cut(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +s: Me.St, e: {T.Code(Cut(), n, vs, bs) == Some{s} : Maybe<&2, Me.St>}) -> Hp.Ex(U32, x => {T.Code(Hold(x), n, vs, bs) == Some{s} : Maybe<&2, Me.St>}):
  +v = Me.Exp.eval(Value(), n, vs, bs)
  hold.to(n, vs, bs, s, some.of(At(n, vs, bs), v, vs, bs, s, Equal.trans(Maybe<&2, Me.St>, Got(At(n, vs, bs), v, vs, bs), T.Code(Cut(), n, vs, bs), Some{s}, Equal.sym(Maybe<&2, Me.St>, T.Code(Cut(), n, vs, bs), Got(At(n, vs, bs), v, vs, bs), cut.is(n, vs, bs)), e)))

# What the lane leaves
# --------------------

def own.pack(+rp: U32, +en: U32, +jo: U32, +sp: U32, +fc: U32, +x: U32, +more: V.Cells(), +rs: Ar.Areas(), +s: U32, +cs: Mm.Buffers, h: V.Holds(1n, 103, x, rs, s, cs), a: V.All(Con{V.Cell{1n, 45, Ar.Num{rp}}, Con{V.Cell{1n, 20, Ar.Num{en}}, Con{V.Cell{1n, 21, Ar.Num{jo}}, Con{V.Cell{1n, 22, Ar.Num{sp}}, Con{V.Cell{1n, 44, Ar.Num{fc}}, more}}}}}, rs, s, cs)) -> V.All(St.Own.cells(St.Own{rp, en, jo, sp, fc, x}, more), rs, s, cs):
  match a:
    case Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, a7}}}}}:
      (a1, (a2, (a3, (a4, (a5, (h, a7))))))

def own.next(r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +x: U32, +more: V.Cells(), +rs: Ar.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: V.Holds(1n, 103, x, rs, s, cs),
  mv: @+ps: V.Cells() -> S.Yes(Em.Clear(ps, Xs())) -> V.All(ps, rs, s, bs) -> V.All(ps, rs, s, cs), +cm: S.Yes(Em.Clear(more, Xs())), a: V.All(St.Own.cells(Shn.Rep.own(r, en, jo, rd), more), rs, s, bs)) -> V.All(St.Own.cells(Shn.Rep.own(r, en, jo, x), more), rs, s, cs):
  match r a:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{_, a7}}}}}}:
      +c = {U32.from_nat(Y.Skip(w, k, rp)) : U32}
      +ps = {Con{V.Cell{1n, 45, Ar.Num{rp}}, Con{V.Cell{1n, 20, Ar.Num{en}}, Con{V.Cell{1n, 21, Ar.Num{jo}}, Con{V.Cell{1n, 22, Ar.Num{sp}}, Con{V.Cell{1n, 44, Ar.Num{c}}, more}}}}} : V.Cells()}
      own.pack(rp, en, jo, sp, c, x, more, rs, s, cs, h, mv(ps)(cm)((a1, (a2, (a3, (a4, (a5, a7)))))))

def rep.clear(r: Er.Rep) -> S.Yes(Em.Clear(Er.Rep.cells(r), Xs())):
  match r:
    case Er.Rep{True{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Er.Rep{False{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def after.clear(r: Er.Rep) -> S.Yes(Em.Clear(R.State.ps(Er.Rep.after(r)), Xs())):
  match r:
    case Er.Rep{True{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Er.Rep{False{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.board(b: Bool) -> S.Yes(Ew.All.in(Con{48n, Er.Board(b)}, Con{103n, Con{48n, Er.Board(b)}})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.more(b: Bool) -> S.Yes(Ew.All.in(Con{103n, Con{48n, Er.Board(b)}}, Con{103n, Con{48n, Er.Board(b)}})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Moves(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  @+ps: V.Cells() -> S.Yes(Em.Clear(ps, Xs())) -> V.All(ps, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), bs) -> V.All(ps, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs)

def moves(+x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +p: Put(x, l, two, bs, cs)) -> Moves(l, two, bs, cs):
  +ps => +c => h => Em.all(ps, l, Xs(), two, Ln.Halves(two), bs, cs, Ln.halves(two), hl, {==}, c, but.of(x, l, two, bs, cs, p), h)

def left(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +x: U32, +l: Nat, +two: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +yb2: Mm.Buffers, +cs2: Mm.Buffers, +q: U32, +hl: Gc.Le(1n+l, 64n), +y: Put(x, l, two, yb, yb2), +c: Put(x, l, two, cs, cs2), h: Tl.Left(r, Shn.Rep.own(r, en, jo, rd), l, two, yb, cs, q)) -> Tl.Left(r, Shn.Rep.own(r, en, jo, x), l, two, yb2, cs2, q):
  match h:
    case Tuple{rc, Tuple{af, Tuple{oc, Tuple{oy, Tuple{hq, Tuple{+bt, Tuple{+sz, +sh}}}}}}}:
      +bk = Er.Rep.bank(r)
      +hv = Ln.halves(two)
      +rs = Ln.Areas(Ln.Halves(two))
      +s = Ln.Start(l, two)
      +xs = {Con{103n, Con{48n, Er.Board(bk)}} : Ew.Nats()}
      (Em.all(Er.Rep.cells(r), l, Xs(), two, Ln.Halves(two), yb, yb2, hv, hl, {==}, rep.clear(r), but.of(x, l, two, yb, yb2, y), rc), (Em.all(R.State.ps(Er.Rep.after(r)), l, Xs(), two, Ln.Halves(two), cs, cs2, hv, hl, {==}, after.clear(r), but.of(x, l, two, cs, cs2, c), af), (own.next(r, en, jo, rd, x, [V.Cell{1n, G.At.parity(), Ar.Num{U32.xor(q, 1)}}], rs, s, cs, cs2, four.of(x, l, two, cs, cs2, c), moves(x, l, two, cs, cs2, hl, c), {==}, oc),
        (own.next(r, en, jo, rd, x, Nil{}, rs, s, yb, yb2, four.of(x, l, two, yb, yb2, y), moves(x, l, two, yb, yb2, hl, y), {==}, oy), (Em.link(l, Xs(), two, Ln.Halves(two), 48n, q, yb, yb2, hv, hl, {==}, {==}, but.of(x, l, two, yb, yb2, y), hq),
          (Em.drop(l, 102n, Con{48n, Er.Board(bk)}, two, Ln.Halves(two), x, yb2, cs2, hv, four.of(x, l, two, yb, yb2, y), four.of(x, l, two, cs, cs2, c),
            Ew.join(l, Xs(), xs, xs, two, yb2, yb, cs2, {==}, in.more(bk), Ew.back(l, Xs(), two, yb, yb2, but.of(x, l, two, yb, yb2, y)), Ew.join(l, Con{48n, Er.Board(bk)}, Xs(), xs, two, yb, cs, cs2, in.board(bk), {==}, bt, but.of(x, l, two, cs, cs2, c)))),
            (Equal.trans(Mu(), W.Size(cs2, 0), W.Size(cs, 0), W.Size(yb2, 0), size.of(x, l, two, cs, cs2, c), Equal.trans(Mu(), W.Size(cs, 0), W.Size(yb, 0), W.Size(yb2, 0), sz, Equal.sym(Mu(), W.Size(yb2, 0), W.Size(yb, 0), size.of(x, l, two, yb, yb2, y)))),
              Re.shared.trans(cs2, cs, yb2, shared.of(x, l, two, cs, cs2, c), Re.shared.trans(cs, yb, yb2, sh, Np.shared.back(yb2, yb, shared.of(x, l, two, yb, yb2, y)))))))))))

def size.left(+r: Er.Rep, +o: St.Own, +l: Nat, +two: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +q: U32, h: Tl.Left(r, o, l, two, yb, cs, q)) -> {W.Size(cs, 0) == W.Size(yb, 0) : Mu()}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{sz, _}}}}}}}:
      sz

def more.on(+x: U32, +l: Nat, +two: Nat, +ds: Mm.Buffers, +yb: Mm.Buffers, +yb2: Mm.Buffers, +y: Put(x, l, two, yb, yb2), +b: Ew.But(l, Np.More.xs(), two, ds, yb)) -> Ew.But(l, Np.More.xs(), two, ds, yb2):
  Ew.join(l, Np.More.xs(), Xs(), Np.More.xs(), two, ds, yb, yb2, {==}, {==}, b, but.of(x, l, two, yb, yb2, y))

def ready.at(+x: U32, +i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32, +yb: Mm.Buffers, +yb2: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +y: Put(x, 1n+i, two, yb, yb2), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +b6: Ew.But(1n+i, Np.More.xs(), two, ds, yb), +f: Gc.And(Ef.Fix(1n+i, two, b, w, us), L.Room(us)), +nu: Gc.And(Gc.Le(Shn.Rep.k(r), 8n), Ra.Numbers(r, 1n+i, two, b, us, ds)),
  +le: Tl.Left(r, Shn.Rep.own(r, en, jo, rd), 1n+i, two, yb, cs, q), h: Hp.Ex(Mm.Buffers, cs2 => Did(x, 1n+i, two, Gr.U(1n+i), us, cs, cs2))) -> Np.Kepts(i, two, b, w, vs, bs, yb2):
  match h:
    case (+cs2, (_, +c)):
      (us, (ds, (r, (en, (jo, (x, (cs2, (q, ((e, more.on(x, 1n+i, two, ds, yb, yb2, y, b6)), (f, (nu, left(r, en, jo, rd, x, 1n+i, two, yb, cs, yb2, cs2, q, hi, y, c, le))))))))))))

# LEMMA
def ready(+x: U32, +i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +yb2: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +g: Et.Longs(two, yb), +y: Put(x, 1n+i, two, yb, yb2), h: Np.Kepts(i, two, b, w, vs, bs, yb)) -> Np.Kepts(i, two, b, w, vs, bs, yb2):
  match h:
    case (+us, (+ds, (+r, (+en, (+jo, (+rd, (+cs, (+q, ((+e, +b6), ((+f, +rm), (+nu, +le))))))))))):
      ready.at(x, i, two, b, w, vs, bs, us, ds, r, en, jo, rd, cs, q, yb, yb2, hi, y, e, b6, (f, rm), nu, le, put(x, 1n+i, two, b, w, Gr.U(1n+i), us, cs, hi, rm, Et.longs.move(two, yb, cs, size.left(r, Shn.Rep.own(r, en, jo, rd), 1n+i, two, yb, cs, q, le), g), f))

# LEMMA. The save leaves yb, the word 17 is put in y2, and the results in y3
def ended(+x: U32, +i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +y2: Mm.Buffers, +y3: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +g: Et.Longs(two, y3), +wh: M.Whole(y3, 1), +va: J.Vars.helper(i, two, Bool.not(r), w, vs, bs), +fx: Ef.Fix(1n+i, two, Bool.not(r), w, vs), +en: Le.Enough(vs), +rn: {T.Code(Lane.Save.code(), Gr.U(1n+i), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +y: Np.Put(1n+i, two, yb, y2), +z: Put(x, 1n+i, two, y2, y3), +few: Ru.Few(1n+i, two, y2)) -> Hp.Ex(Mm.Buffers, z => Np.Ended(i, two, r, w, y3, z)):
  +g2 = {Et.longs.move(two, y3, y2, Equal.sym(Mu(), W.Size(y3, 0), W.Size(y2, 0), size.of(x, 1n+i, two, y2, y3, z)), g) : Et.Longs(two, y2)}
  Np.ended.kept(i, two, r, w, vs, bs, y3, hi, g, wh, va, ready(x, i, two, Bool.not(r), w, vs, bs, y2, y3, hi, g2, z, Np.kept.of(i, two, Bool.not(r), w, vs, bs, yv, yb, y2, hi, y, few, Ru.middle(1n+i, two, Bool.not(r), w, vs, bs, yv, yb, en, fx, Et.longs.move(two, y2, yb, Equal.sym(Mu(), W.Size(y2, 0), W.Size(yb, 0), Np.size.of(1n+i, two, yb, y2, y)), g2), rn))))

def few.back(+x: U32, +l: Nat, +two: Nat, +yb: Mm.Buffers, +yb2: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +y: Put(x, l, two, yb, yb2), h: Ru.Few(l, two, yb2)) -> Ru.Few(l, two, yb):
  match h:
    case (+c, (a, b)):
      (c, (Em.one(1n, 44, c, l, Xs(), two, Ln.Halves(two), yb2, yb, Ln.halves(two), hl, {==}, {==}, Ew.back(l, Xs(), two, yb, yb2, but.of(x, l, two, yb, yb2, y)), a), b))

def put.same(+x: U32, +l: Nat, +two: Nat, +n: U32, +yv: Vs(), +yb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +e: {T.Code(Hold(x), n, yv, yb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, h: Hp.Ex(Mm.Buffers, cs => Did(x, l, two, n, yv, yb, cs))) -> Put(x, l, two, yb, zb):
  match h:
    case (+cs, (+a, p)):
      %Ru.same.bufs(T.Code(Hold(x), n, yv, yb), yv, cs, zv, zb, a, e) : Put(x, l, two, yb, _)
      p

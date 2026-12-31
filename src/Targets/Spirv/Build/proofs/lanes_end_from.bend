# What the lane has in its variables, and what the end needs of them
# ==================================================================
#
# Known of ./lanes_lane.bend says that some codes change nothing: so a variable has the value that its code gives it.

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

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# an expression on the slice of the lane
def X(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

def Eval(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32) -> Data:
  {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}

# as Stays of ./lanes_lane.bend
def Stays(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  {T.Code(c, n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}

# The variables that are always the same
# --------------------------------------

def enough(d: M.Disp, +vs: Vs(), h: {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat}) -> Le.Enough(vs):
  match d:
    case M.Disp{+n, +size, _}:
      %Equal.sym(Nat, List.length(&2, U32, vs), List.length(&2, U32, M.Vars(M.Disp{n, size, 0n})), h) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}
      {==}

def fix.of(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), hb: Ef.Has(vs, G.Bank(), Me.Bit(b)), hw: Ef.Has(vs, G.Vars(), Gr.U(w)), h: Ef.Four(two, l, vs)) -> Ef.Fix(l, two, b, w, vs):
  match h:
    case (h0, (h1, (h2, (h3, h4)))):
      (h0, (h1, (h2, (h3, (h4, (hb, hw))))))

# The words of the first slice
# ----------------------------

def At(+two: Nat, +q: Nat) -> U32:
  Em.At.word(0n, two, Nat.add(Sl.Slice.links(two), q))

def at.is(+two: Nat, +q: Nat) -> {U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)) == At(two, q) : U32}:
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  Equal.trans(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.U(n), Em.At.word(0n, two, n), Equal.sym(U32, Gr.U(n), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.nat(Sl.Slice.links(two), q)), Equal.sym(U32, Em.At.word(0n, two, n), Gr.U(n), Gr.zero.l(Gr.U(n))))

def link.to(+two: Nat, +bs: Mm.Buffers, +q: Nat, +x: U32, h: {Me.Read(bs, 0, At(two, q)) == Some{x} : Maybe<&2, U32>}) -> S.Link.is(bs, two, Gr.U(q), x):
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), At(two, q), at.is(two, q)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  h

def held(+two: Nat, +bs: Mm.Buffers, +q: Nat, +x: U32, +g: {Ar.Has(Areas(two), 1n, Gr.U(q)) == True{} : Bool}, a: {Me.Read(bs, 0, At(two, q)) == Some{x} : Maybe<&2, U32>}) -> V.Holds(1n, Gr.U(q), x, Areas(two), Ln.Start(0n, two), bs):
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  ((%Equal.sym(U32, Ar.Addr(Areas(two), Ln.Start(0n, two), 1n, Gr.U(q)), Gr.U(n), Ln.place(two, 0n, Ln.Halves(two), q, Ln.halves(two))) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; %Equal.sym(U32, Gr.U(n), U32.add(Sw.At(0n, two), Gr.U(n)), Gr.nat(0n, n)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; a), g)

def mode.value(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hm: L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}], Areas(two)), vs), +fi: Ar.Areas.fine(Areas(two)), +rm: L.Room(vs), +x: U32, +h: V.Holds(1n, 49, x, Areas(two), Ln.Start(0n, two), bs)) -> {V.Num(G.M(G.K(G.At.mode())), Gr.U(0n), vs, bs) == Some{x} : Maybe<&2, U32>}:
  +fs = {[V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}] : V.Facts()}
  R.value(G.M(G.K(G.At.mode())), Gr.U(0n), Nil{}, vs, fs, [V.Cell{1n, 49, Ar.Num{x}}], bs, Areas(two), Ln.Start(0n, two), Ar.Num{x}, rm, fi, (hm, ({==}, (V.known(fs, vs, G.Base(), Ar.Num{Ln.Start(0n, two)}, Areas(two), hm, {==}), (h, Unit{})))), {==})

def mode.there(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hm: L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}], Areas(two)), vs), +fi: Ar.Areas.fine(Areas(two)), +rm: L.Room(vs), +y: U32, ev: {V.Num(G.M(G.K(G.At.mode())), Gr.U(0n), vs, bs) == Some{y} : Maybe<&2, U32>}, h: Et.There(0n, two, bs, Nat.add(Sl.Slice.links(two), 49n))) -> S.Link.is(bs, two, G.At.mode(), y):
  match h:
    case (+x, +a):
      %K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, V.Num(G.M(G.K(G.At.mode())), Gr.U(0n), vs, bs), Some{y}, Equal.sym(Maybe<&2, U32>, V.Num(G.M(G.K(G.At.mode())), Gr.U(0n), vs, bs), Some{x}, mode.value(two, vs, bs, hm, fi, rm, x, held(two, bs, 49n, x, {==}, a))), ev)) : S.Link.is(bs, two, G.At.mode(), _)
      link.to(two, bs, 49n, x, a)

def park.value(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hm: L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}], Areas(two)), vs), +fi: Ar.Areas.fine(Areas(two)), +rm: L.Room(vs), +x: U32, +h: V.Holds(1n, 119, x, Areas(two), Ln.Start(0n, two), bs)) -> {V.Num(G.M(G.K(G.At.park())), Gr.U(0n), vs, bs) == Some{x} : Maybe<&2, U32>}:
  +fs = {[V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}] : V.Facts()}
  R.value(G.M(G.K(G.At.park())), Gr.U(0n), Nil{}, vs, fs, [V.Cell{1n, 119, Ar.Num{x}}], bs, Areas(two), Ln.Start(0n, two), Ar.Num{x}, rm, fi, (hm, ({==}, (V.known(fs, vs, G.Base(), Ar.Num{Ln.Start(0n, two)}, Areas(two), hm, {==}), (h, Unit{})))), {==})

def park.there(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hm: L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}], Areas(two)), vs), +fi: Ar.Areas.fine(Areas(two)), +rm: L.Room(vs), +y: U32, ev: {V.Num(G.M(G.K(G.At.park())), Gr.U(0n), vs, bs) == Some{y} : Maybe<&2, U32>}, h: Et.There(0n, two, bs, Nat.add(Sl.Slice.links(two), 119n))) -> S.Link.is(bs, two, G.At.park(), y):
  match h:
    case (+x, +a):
      %K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, V.Num(G.M(G.K(G.At.park())), Gr.U(0n), vs, bs), Some{y}, Equal.sym(Maybe<&2, U32>, V.Num(G.M(G.K(G.At.park())), Gr.U(0n), vs, bs), Some{x}, park.value(two, vs, bs, hm, fi, rm, x, held(two, bs, 119n, x, {==}, a))), ev)) : S.Link.is(bs, two, G.At.park(), _)
      link.to(two, bs, 119n, x, a)

# the first lane has the mode and the place that its slice says
def Aside(+two: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(Ef.Has(vs, G.Aside(), a), S.Link.is(bs, two, G.At.park(), a)))

def W3() -> Sh.Code:
  Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), G.M(G.K(G.At.class()))), Ma.End())

def W2() -> Sh.Code:
  Ma.Let(G.Aside(), G.M(G.K(G.At.park())), W3())

def W1() -> Sh.Code:
  Ma.Let(G.Mode(), G.M(G.K(G.At.mode())), W2())

def two.words.aside(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hm: L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}], Areas(two)), vs), +fi: Ar.Areas.fine(Areas(two)), +rm: L.Room(vs), +g: Et.Longs(two, bs), h: Na.First(G.Aside(), X(G.M(G.K(G.At.park()))), G.Group.slice(W3()), Gr.U(0n), vs, bs)) -> Aside(two, vs, bs):
  match h:
    case (+x, (ev, (b, _))):
      (x, (b, park.there(two, vs, bs, hm, fi, rm, x, ev, Et.there(0n, two, bs, Nat.add(Sl.Slice.links(two), 119n), {==}, Sl.link.word(two, 119n, {==}), g))))

def two.words.mode(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hm: L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(0n, two)}}], Areas(two)), vs), +fi: Ar.Areas.fine(Areas(two)), +rm: L.Room(vs), +g: Et.Longs(two, bs), h: Na.First(G.Mode(), X(G.M(G.K(G.At.mode()))), G.Group.slice(W2()), Gr.U(0n), vs, bs)) -> Gc.And(Re.Mode(two, vs, bs), Aside(two, vs, bs)):
  match h:
    case (+x, (ev, (b, ag))):
      ((x, (b, mode.there(two, vs, bs, hm, fi, rm, x, ev, Et.there(0n, two, bs, Nat.add(Sl.Slice.links(two), 49n), {==}, Sl.link.word(two, 49n, {==}), g)))),
        two.words.aside(two, vs, bs, hm, fi, rm, g, Na.first(G.Aside(), X(G.M(G.K(G.At.park()))), G.Group.slice(W3()), Gr.U(0n), vs, bs, {==}, L.there(vs, G.Aside(), rm, {==}), ag)))

# LEMMA
def two.words(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +rm: L.Room(vs), +g: Et.Longs(two, bs), +fx: Ef.Fix(0n, two, b, w, vs), h: Stays(Lane.Words.code(0n), Gr.U(0n), vs, bs)) -> Gc.And(Re.Mode(two, vs, bs), Aside(two, vs, bs)):
  +e = {X(G.M(G.K(G.At.parity()))) : Sh.Exp}
  two.words.mode(two, vs, bs, Co.two.facts(0n, two, b, w, vs, fx), Ln.fine(two, Et.small(two, bs, g)), rm, g, Na.first(G.Mode(), X(G.M(G.K(G.At.mode()))), G.Group.slice(W2()), Gr.U(0n), vs, bs, {==}, L.there(vs, G.Mode(), rm, {==}),
    Ef.any(G.Bank(), e, G.Group.slice(W1()), Gr.U(0n), vs, bs, Na.first(G.Bank(), e, G.Group.slice(W1()), Gr.U(0n), vs, bs, {==}, L.there(vs, G.Bank(), rm, {==}), h))))

# Where the cells of another lane begin
# -------------------------------------

def Pieces() -> Sh.Exp:
  G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank())))

def Size(+p: U32) -> U32:
  O.Right(64, U32.to_nat(U32.and(O.Right(p, 24n), 31)))

def size.value(+p: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +h: Eval(X(Pieces()), n, vs, bs, p)) -> Eval(X(Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(Pieces(), 24))), n, vs, bs, Size(p)):
  +y = {O.Right(p, 24n) : U32}
  Wd.op(Sh.Bin.shr{}, X(G.K(G.Helper.pages())), X(Ma.And(Ma.Shr(Pieces(), 24), G.K(31))), n, vs, bs, 64, U32.and(y, 31), Size(p), {==},
    Wd.op(Sh.Bin.and{}, X(Ma.Shr(Pieces(), 24)), X(G.K(31)), n, vs, bs, y, 31, U32.and(y, 31), Wd.op(Sh.Bin.shr{}, X(Pieces()), X(G.K(24)), n, vs, bs, p, 24, y, h, {==}, Wo.shr(p, 24)), {==}, {==}), Wo.shr(64, y))

def before(+i: Nat) -> {U32.sub(Gr.U(1n+i), 1) == Gr.U(i) : U32}:
  %Equal.sym(U32, Gr.U(1n+i), U32.add(Gr.U(i), 1), Equal.trans(U32, Gr.U(1n+i), U32.add(1, Gr.U(i)), U32.add(Gr.U(i), 1), Gr.nat(1n, i), Gr.comm(1, Gr.U(i)))) : {U32.sub(_, 1) == Gr.U(i) : U32}
  Gr.forth(Gr.U(i), 1)

def Lo() -> Sh.Exp:
  Ma.Shl(Ma.Add(Ma.And(Pieces(), G.K(65535)), Ma.Mul(Ma.Sub(G.V(G.Me()), G.K(1)), G.V(G.Piece()))), 16)

def lo.value(+p: U32, +i: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +h: Eval(X(Pieces()), n, vs, bs, p), +hm: Ef.Has(vs, G.Me(), Gr.U(1n+i)), +hp: Ef.Has(vs, G.Piece(), Size(p))) -> Eval(X(Lo()), n, vs, bs, Pg.Lo.of(p, i)):
  +a = {U32.and(p, 65535) : U32}
  +m = {U32.mul(Gr.U(i), Size(p)) : U32}
  Wd.op(Sh.Bin.shl{}, X(Ma.Add(Ma.And(Pieces(), G.K(65535)), Ma.Mul(Ma.Sub(G.V(G.Me()), G.K(1)), G.V(G.Piece())))), X(G.K(16)), n, vs, bs, U32.add(a, m), 16, Pg.Lo.of(p, i),
    Wd.op(Sh.Bin.add{}, X(Ma.And(Pieces(), G.K(65535))), X(Ma.Mul(Ma.Sub(G.V(G.Me()), G.K(1)), G.V(G.Piece()))), n, vs, bs, a, m, U32.add(a, m), Wd.op(Sh.Bin.and{}, X(Pieces()), X(G.K(65535)), n, vs, bs, p, 65535, a, h, {==}, {==}),
      Wd.op(Sh.Bin.mul{}, X(Ma.Sub(G.V(G.Me()), G.K(1))), X(G.V(G.Piece())), n, vs, bs, Gr.U(i), Size(p), m, Wd.op(Sh.Bin.sub{}, X(G.V(G.Me())), X(G.K(1)), n, vs, bs, Gr.U(1n+i), 1, Gr.U(i), hm, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(Gr.U(1n+i), 1), Gr.U(i), before(i))), hp, {==}), {==}), {==}, Wo.shl(U32.add(a, m), 16))

def P3() -> Sh.Code:
  Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(Pieces(), 24)), Ma.End())

def P2() -> Sh.Code:
  Ma.Let(G.Aside(), G.K(0), P3())

def piece.has(+p: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +rm: L.Room(vs), +ev: Eval(X(Pieces()), n, vs, bs, p), +h: Stays(Ma.Let(G.Mode(), G.K(G.Mode.none()), P2()), n, vs, bs)) -> Ef.Has(vs, G.Piece(), Size(p)):
  +h2 = {Ef.any(G.Mode(), X(G.K(G.Mode.none())), G.Group.slice(P2()), n, vs, bs, Na.first(G.Mode(), X(G.K(G.Mode.none())), G.Group.slice(P2()), n, vs, bs, {==}, L.there(vs, G.Mode(), rm, {==}), h)) : Na.Again(G.Group.slice(P2()), n, vs, bs)}
  +h3 = {Ef.any(G.Aside(), X(G.K(0)), G.Group.slice(P3()), n, vs, bs, Na.first(G.Aside(), X(G.K(0)), G.Group.slice(P3()), n, vs, bs, {==}, L.there(vs, G.Aside(), rm, {==}), h2)) : Na.Again(G.Group.slice(P3()), n, vs, bs)}
  +e = {X(Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(Pieces(), 24))) : Sh.Exp}
  K.p2.fst(Ef.Has(vs, G.Piece(), Size(p)), Na.Again(Ma.End(), n, vs, bs), Ef.sets(G.Piece(), e, Ma.End(), n, vs, bs, Size(p), {==}, {==}, rm, size.value(p, n, vs, bs, ev), h3))

def told.facts(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), h: Ef.Fix(l, two, b, w, vs)) -> L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Areas(two)), vs):
  match h:
    case (_, (h1, (_, (h3, (_, (h5, _)))))):
      (h3, (h1, (h5, Unit{})))

# LEMMA
def lo(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +p: U32, +rm: L.Room(vs), +g: Et.Longs(two, bs), +fx: Ef.Fix(1n+i, two, b, w, vs), +hm: Ef.Has(vs, G.Me(), Gr.U(1n+i)), +lk: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +wo: Stays(Lane.Words.code(1n+i), Gr.U(1n+i), vs, bs), +lc: Stays(Lane.Lo.code(1n+i), Gr.U(1n+i), vs, bs)) -> Ef.Has(vs, G.Lo(), Pg.Lo.of(p, i)):
  +n = Gr.U(1n+i)
  +ev = {Ln.told(G.At.pieces(), vs, bs, two, Ln.Halves(two), Ln.Start(1n+i, two), n, b, p, Ln.halves(two), Ln.fine(two, Et.small(two, bs, g)), rm, told.facts(1n+i, two, b, w, vs, fx), lk) : Eval(X(Pieces()), n, vs, bs, p)}
  K.p2.fst(Ef.Has(vs, G.Lo(), Pg.Lo.of(p, i)), Na.Again(Ma.End(), n, vs, bs), Ef.sets(G.Lo(), X(Lo()), Ma.End(), n, vs, bs, Pg.Lo.of(p, i), {==}, {==}, rm, lo.value(p, i, n, vs, bs, ev, hm, piece.has(p, n, vs, bs, rm, ev, wo)), lc))

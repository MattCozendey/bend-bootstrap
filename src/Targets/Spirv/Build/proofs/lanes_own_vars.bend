# What a lane saves when the phase of its last entry is 1
# =======================================================
#
# For Own.law of ./lanes_joins_law.bend. L.Knows of ./lanes_lane.bend says that Phase is the word of the last entry, and 0 when there is none that may be on a board. So a lane with the phase 1 has entries, and as many are before the
# first one that it may offer. Save.code writes both numbers, and leaves the word.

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

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# The phase
# ---------

def Many() -> Sh.Exp:
  Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())))

def Entry.word() -> Sh.Exp:
  Fm.X(G.M(G.Last(1)))

def Taken(+q: Bool, m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, m, +b => Some{Me.Pick(Me.Bit(q), b, 0)})

def or.one(q: Bool, m: Maybe<&2, U32>, h: {Taken(q, m) == Some{1} : Maybe<&2, U32>}) -> Gc.And({q == True{} : Bool}, {m == Some{1} : Maybe<&2, U32>}):
  match q m h:
    case +q None{} h:
      K.none.some(U32, Gc.And({q == True{} : Bool}, {None{} == Some{1} : Maybe<&2, U32>}), 1, h)
    case True{} Some{+b} h:
      ({==}, h)
    case False{} Some{+b} h:
      K.ff(Gc.And({False{} == True{} : Bool}, {Some{b} == Some{1} : Maybe<&2, U32>}), Equal.cong(Maybe<&2, U32>, Bool, x => Bool.not(U32.is_eq(Maybe.default(&2, U32, x, 0), 0)), Some{0}, Some{1}, h))

def many.value(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +en: U32, +fc: U32, +h1: Ef.Has(vs, G.Ent(), en), +h2: Ef.Has(vs, G.Fc(), fc)) -> Fm.Eval(Many(), n, vs, bs, Me.Bit(U32.is_ne(en, 0) && U32.is_eq(en, fc))):
  +a = {Me.Bit(U32.is_ne(en, 0)) : U32}
  +b = {Me.Bit(U32.is_eq(en, fc)) : U32}
  Wd.op(Sh.Bin.and{}, Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, vs, bs, a, b, Me.Bit(U32.is_ne(en, 0) && U32.is_eq(en, fc)), Wd.op(Sh.Bin.ne{}, G.V(G.Ent()), G.K(0), n, vs, bs, en, 0, a, h1, {==}, {==}),
    Wd.op(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, vs, bs, en, fc, b, h1, h2, {==}), Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(a, b), Me.Bit(U32.is_ne(en, 0) && U32.is_eq(en, fc)), Wo.bit.and(U32.is_ne(en, 0), U32.is_eq(en, fc))))

def Last.one(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +en: U32, +fc: U32) -> Data:
  Gc.And(Gc.And({U32.is_ne(en, 0) == True{} : Bool}, {en == fc : U32}), Fm.Eval(Entry.word(), n, vs, bs, 1))

def last.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +en: U32, +fc: U32, h: Gc.And({U32.is_ne(en, 0) && U32.is_eq(en, fc) == True{} : Bool}, {Me.Exp.eval(Entry.word(), n, vs, bs) == Some{1} : Maybe<&2, U32>})) -> Last.one(n, vs, bs, en, fc):
  match h:
    case (+a, b):
      ((K.and.l(U32.is_ne(en, 0), U32.is_eq(en, fc), a), No.eq.of(en, fc, K.and.r(U32.is_ne(en, 0), U32.is_eq(en, fc), a))), b)

def last.first(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +en: U32, +fc: U32, +h1: Ef.Has(vs, G.Ent(), en), +h2: Ef.Has(vs, G.Fc(), fc), +hp: Ef.Has(vs, G.Phase(), 1), h: Na.First(G.Phase(), Ma.Or0(Many(), Entry.word()), Ma.End(), n, vs, bs)) -> Last.one(n, vs, bs, en, fc):
  match h:
    case (+y, (+ev, (+hy, _))):
      +q = {U32.is_ne(en, 0) && U32.is_eq(en, fc) : Bool}
      +ey = {K.some.inj(U32, y, 1, Equal.trans(Maybe<&2, U32>, Some{y}, Me.At(U32, vs, G.Phase(), 0), Some{1}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Phase(), 0), Some{y}, hy), hp)) : {y == 1 : U32}}
      last.of(n, vs, bs, en, fc, or.one(q, Me.Exp.eval(Entry.word(), n, vs, bs), (%ey : {Taken(q, Me.Exp.eval(Entry.word(), n, vs, bs)) == Some{_} : Maybe<&2, U32>}; %many.value(n, vs, bs, en, fc, h1, h2) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Entry.word(), n, vs, bs), +b => Some{Me.Pick(a, b, 0)})) == Some{y} : Maybe<&2, U32>}; ev)))

# LEMMA
def last(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +en: U32, +fc: U32, +rm: L.Room(vs), +h1: Ef.Has(vs, G.Ent(), en), +h2: Ef.Has(vs, G.Fc(), fc), +hp: Ef.Has(vs, G.Phase(), 1), +h: Fm.Stays(Lane.Phase.code(), n, vs, bs)) -> Last.one(n, vs, bs, en, fc):
  last.first(n, vs, bs, en, fc, h1, h2, hp, Na.first(G.Phase(), Ma.Or0(Many(), Entry.word()), Ma.End(), n, vs, bs, {==}, L.there(vs, G.Phase(), rm, {==}), h))

# The first piece of the end changes no entry
# -------------------------------------------

def Code(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  T.Code(c, n, vs, bs)

def Lent.test() -> Sh.Exp:
  Ma.Ne(G.Lent(), G.K(0))

def Wrong.word() -> Sh.Exp:
  Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6))

def Wrong.then() -> Sh.Code:
  Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()))

def Fail.then() -> Sh.Code:
  G.Seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End()))))))

def Kept.rest() -> Sh.Code:
  G.Seq(Ma.Machine.save(), Ma.End())

def zero.l(q: Bool) -> {U32.and(0, Me.Bit(q)) == 0 : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def lent.value(+n: U32, +us: Vs(), +ds: Mm.Buffers, x: Hp.Ex(U32, a => Ef.Has(us, G.Me(), a)), y: Hp.Ex(U32, b => Ef.Has(us, G.Aside(), b))) -> Hp.Ex(Bool, q => Fm.Eval(Fm.X(Lent.test()), n, us, ds, Me.Bit(q))):
  match x y:
    case Tuple{+a, +ha} Tuple{+b, +hb}:
      +j = {U32.or(a, b) : U32}
      (U32.is_ne(j, 0), Wd.op(Sh.Bin.ne{}, G.Lent(), G.K(0), n, us, ds, j, 0, Me.Bit(U32.is_ne(j, 0)), Wd.op(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), n, us, ds, a, b, j, ha, hb, {==}), {==}, {==}))

def not.six(q: Bool, h: {U32.is_ne(Me.Bit(q), 0) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      h
    case False{}:
      {==}

def wrong.value(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +rm: L.Room(vs), +hb: Ef.Has(vs, G.Base(), Ln.Start(l, two)), +so: Lane.Sound(Gr.U(l), Me.St{vs, bs}), x: Et.There(l, two, bs, 0n)) -> Fm.Eval(Fm.X(Wrong.word()), Gr.U(l), vs, bs, 0):
  match x:
    case (+y, +hy):
      +n = Gr.U(l)
      +j = {U32.add(Ln.Start(l, two), 0) : U32}
      +ea = {(%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ma.Add(G.V(G.Base()), G.K(0)), n, vs, bs), Some{j}, Wd.op(Sh.Bin.add{}, G.V(G.Base()), G.K(0), n, vs, bs, Ln.Start(l, two), 0, j, hb, {==}, {==})) : {Maybe.bind(&2, U32, U32, _, i => Me.Read(bs, 0, i)) == Some{y} : Maybe<&2, U32>}; hy) :
        Fm.Eval(Fm.X(Sh.Exp.at{0, G.K(0)}), n, vs, bs, y)}
      +q = {U32.is_eq(y, 6) : Bool}
      +ev = {Wd.op(Sh.Bin.eq{}, Fm.X(Sh.Exp.at{0, G.K(0)}), G.K(6), n, vs, bs, y, 6, Me.Bit(q), ea, {==}, {==}) : Fm.Eval(Fm.X(Wrong.word()), n, vs, bs, Me.Bit(q))}
      %not.six(q, (%En.value(Wrong.word(), n, vs, bs, Me.Bit(q), rm, ev) : {U32.is_ne(_, 0) == False{} : Bool}; so)) : Fm.Eval(Fm.X(Wrong.word()), n, vs, bs, Me.Bit(_))
      ev

def front.of(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hf: Ef.Has(vs, G.Fail(), 0), +w: Fm.Eval(Fm.X(Wrong.word()), Gr.U(l), vs, bs, 0), x: Hp.Ex(Bool, q => Fm.Eval(Fm.X(Lent.test()), Gr.U(l), vs, bs, Me.Bit(q)))) -> {Code(Ef.Front(), Gr.U(l), vs, bs) == Code(Kept.rest(), Gr.U(l), vs, bs) : Maybe<&2, Me.St>}:
  match x:
    case (+q, +el):
      +n = Gr.U(l)
      +r2 = {G.Seq(Lane.Fail.code(), Kept.rest()) : Sh.Code}
      +e1 = {Wd.op(Sh.Bin.and{}, Fm.X(Lent.test()), Fm.X(Wrong.word()), n, vs, bs, Me.Bit(q), 0, 0, el, w, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Me.Bit(q), 0), 0, Ru.no.bits(q))) : Fm.Eval(Fm.X(Ma.And(Lent.test(), Wrong.word())), n, vs, bs, 0)}
      +e2 = {Wd.op(Sh.Bin.and{}, G.V(G.Fail()), Fm.X(Lent.test()), n, vs, bs, 0, Me.Bit(q), 0, hf, el, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(0, Me.Bit(q)), 0, zero.l(q))) : Fm.Eval(Fm.X(Ma.And(G.V(G.Fail()), Lent.test())), n, vs, bs, 0)}
      Equal.trans(Maybe<&2, Me.St>, Code(Ef.Front(), n, vs, bs), Code(r2, n, vs, bs), Code(Kept.rest(), n, vs, bs), Ef.next(G.Wrong(), r2, n, vs, bs, vs, bs, Ru.no(Fm.X(Ma.And(Lent.test(), Wrong.word())), G.Group.slice(Wrong.then()), n, vs, bs, e1)),
        Ef.next(Lane.Fail.code(), Kept.rest(), n, vs, bs, vs, bs, Ru.no(Fm.X(Ma.And(G.V(G.Fail()), Lent.test())), G.Group.slice(Fail.then()), n, vs, bs, e2)))

def base.has(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), h: Ef.Fix(l, two, b, w, vs)) -> Ef.Has(vs, G.Base(), Ln.Start(l, two)):
  match h:
    case (_, (a, _)):
      a

# LEMMA. A variable that Machine.save never sets, over the first piece
def front(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +f: Ef.Fix(l, two, b, w, vs), +g: Et.Longs(two, bs), +hf: Ef.Has(vs, G.Fail(), 0), +so: Lane.Sound(Gr.U(l), Me.St{vs, bs}), +e: {T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {Code(Kept.rest(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, Code(Kept.rest(), Gr.U(l), vs, bs), Code(Ef.Front(), Gr.U(l), vs, bs), Some{Me.St{us, ds}}, Equal.sym(Maybe<&2, Me.St>, Code(Ef.Front(), Gr.U(l), vs, bs), Code(Kept.rest(), Gr.U(l), vs, bs),
    front.of(l, two, vs, bs, hf, wrong.value(l, two, vs, bs, rm, base.has(l, two, b, w, vs, f), so, Et.there(l, two, bs, 0n, hl, {==}, g)), lent.value(Gr.U(l), vs, bs, Ru.val(vs, G.Me(), rm, {==}), Ru.val(vs, G.Aside(), rm, {==})))), e)

def stay(+k: U32, +x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +nv: {Na.Never(Kept.rest(), k) == True{} : Bool}, +e: {Code(Kept.rest(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: Ef.Has(vs, k, x)) -> Ef.Has(us, k, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, us, k, 0), Me.At(U32, vs, k, 0), Some{x}, Na.names(Kept.rest(), k, nv)(n)(vs)(bs)(us)(ds)(e), h)

# The word of the last entry
# --------------------------

# the word 1 of the entry k of an owner, or the entry k - 1 that comes after it
def Spot.of(+k: Nat) -> Nat:
  Nat.add(65n, Nat.double(k))

# the word, as the lane finds it, and no word that the end writes
def Fits.at(+k: Nat) -> Data:
  Gc.And({Me.Bin.eval(Sh.Bin.shl{}, Gr.U(1n+k), 1) == Some{Gr.U(Nat.add(2n, Nat.double(k)))} : Maybe<&2, U32>}, Gc.And({U32.add(63, Gr.U(Nat.add(2n, Nat.double(k)))) == Gr.U(Spot.of(k)) : U32}, Gc.And(Gc.Le(1n+Spot.of(k), 128n), Gc.And({Stay.All.fresh(Stay.Written(), Spot.of(k)) == True{} : Bool}, {Q.Has(St.Six.xs(), Spot.of(k)) == False{} : Bool}))))

def fits.at(k: Nat, h: Gc.Le(1n+k, 8n)) -> Fits.at(k):
  match k h:
    case 0n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 2n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 3n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 4n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 5n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 6n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 7n _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 8n+(+p) h:
      K.ff(Fits.at(8n+p), h)

def Word.at(+l: Nat, +two: Nat, +q: Nat) -> U32:
  Em.At.word(l, two, Nat.add(Sl.Slice.links(two), q))

def link.at(+l: Nat, +two: Nat, +q: Nat) -> {U32.add(Ln.Start(l, two), U32.add(Fw.Links(two), Gr.U(q))) == Word.at(l, two, q) : U32}:
  %Gr.nat(Sl.Slice.links(two), q) : {U32.add(Ln.Start(l, two), _) == Word.at(l, two, q) : U32}
  {==}

def entry.read(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +k: Nat, +vs: Vs(), +bs: Mm.Buffers, +he: Ef.Has(vs, G.Ent(), Gr.U(1n+k)), +ev: Fm.Eval(Entry.word(), Gr.U(l), vs, bs, 1), f: Ef.Fix(l, two, b, w, vs), h: Fits.at(k)) -> {Me.Read(bs, 0, Word.at(l, two, Spot.of(k))) == Some{1} : Maybe<&2, U32>}:
  match f h:
    case Tuple{_, Tuple{+hb, Tuple{_, Tuple{+hr, _}}}} Tuple{+h1, Tuple{+h2, _}}:
      +n = Gr.U(l)
      +d = {Gr.U(Nat.add(2n, Nat.double(k))) : U32}
      +q = {Gr.U(Spot.of(k)) : U32}
      +h3 = {(%Va.rel(two) : Ef.Has(vs, G.Rel(), _); hr) : Ef.Has(vs, G.Rel(), Fw.Links(two))}
      +e1 = {Wd.op(Sh.Bin.add{}, G.K(63), Ma.Shl(G.V(G.Ent()), 1), n, vs, bs, 63, d, q, {==}, Wd.op(Sh.Bin.shl{}, G.V(G.Ent()), G.K(1), n, vs, bs, Gr.U(1n+k), 1, d, he, {==}, h1), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(63, d), q, h2)) : Fm.Eval(G.Last(1), n, vs, bs, q)}
      +e2 = {Wd.op(Sh.Bin.add{}, G.V(G.Rel()), G.Last(1), n, vs, bs, Fw.Links(two), q, U32.add(Fw.Links(two), q), h3, e1, {==}) : Fm.Eval(Ma.Add(G.V(G.Rel()), G.Last(1)), n, vs, bs, U32.add(Fw.Links(two), q))}
      +j = {U32.add(Ln.Start(l, two), U32.add(Fw.Links(two), q)) : U32}
      +e3 = {Wd.op(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1)), n, vs, bs, Ln.Start(l, two), U32.add(Fw.Links(two), q), j, hb, e2, {==}) : Fm.Eval(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1))), n, vs, bs, j)}
      %link.at(l, two, Spot.of(k)) : {Me.Read(bs, 0, _) == Some{1} : Maybe<&2, U32>}
      (%e3 : {Maybe.bind(&2, U32, U32, _, i => Me.Read(bs, 0, i)) == Some{1} : Maybe<&2, U32>}; ev)

# it stays when the lane saves its words
def not.own(+x: Ke.Spot, +two: Nat, +q: Nat, +l: Nat, +sm: {Stay.Small(x) == True{} : Bool}, +fr: {Stay.Fresh(x, q) == True{} : Bool}, h: Ew.Placed(l, l, Stay.Pos(x, two), Nat.add(Sl.Slice.links(two), q))) -> Empty:
  match h:
    case (_, e):
      Stay.not.own(x, two, q, 0n, sm, fr, ({==}, e))

def miss(xs: Ke.Spots(), +l: Nat, +two: Nat, +q: Nat, +hl: Gc.Le(1n+l, 64n), +hq: Gc.Le(1n+q, 128n), +f: Ew.All.fits(two), +h: {Stay.All.fresh(xs, q) == True{} : Bool}) -> Ke.Miss(xs, Ln.Start(l, two), Gr.U(Sl.Slice.links(two)), Word.at(l, two, q)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +a = {K.and.l(Stay.Small(x), Stay.Fresh(x, q) && Stay.All.fresh(rest, q), h) : {Stay.Small(x) == True{} : Bool}}
      +b = {K.and.r(Stay.Small(x), Stay.Fresh(x, q) && Stay.All.fresh(rest, q), h) : {(Stay.Fresh(x, q) && Stay.All.fresh(rest, q)) == True{} : Bool}}
      (Stay.not.at(x, l, l, two, Nat.add(Sl.Slice.links(two), q), e => not.own(x, two, q, l, a, K.and.l(Stay.Fresh(x, q), Stay.All.fresh(rest, q), b), Stay.one.place(l, l, two, Stay.Pos(x, two), Nat.add(Sl.Slice.links(two), q), hl, hl, Stay.pos.in(x, two, a), Sl.link.word(two, q, hq), f, e))),
        miss(rest, l, two, q, hl, hq, f, K.and.r(Stay.Fresh(x, q), Stay.All.fresh(rest, q), b)))

def entry.stays(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +k: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +al: Ew.All.fits(two), +f: Ef.Fix(l, two, b, w, vs), +e: Stay.Runs(l, vs, bs, us, ds), +bt: Ew.But(l, St.Six.xs(), two, ds, yb), +rd: {Me.Read(bs, 0, Word.at(l, two, Spot.of(k))) == Some{1} : Maybe<&2, U32>}, h: Fits.at(k)) ->
  {Me.Read(yb, 0, Word.at(l, two, Spot.of(k))) == Some{1} : Maybe<&2, U32>}:
  match h:
    case (_, (_, (+hq, (+fr, +nx)))):
      +q = {Spot.of(k) : Nat}
      +j = {Word.at(l, two, q) : U32}
      Equal.trans(Maybe<&2, U32>, Me.Read(yb, 0, j), Me.Read(ds, 0, j), Some{1}, Em.same(l, St.Six.xs(), two, ds, yb, Nat.add(Sl.Slice.links(two), q), hl, Sl.link.word(two, q, hq), Em.sub.link(two, q, St.Six.xs(), nx), bt),
        Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, j), Me.Read(bs, 0, j), Some{1}, Stay.keep(l, two, b, w, vs, bs, us, ds, j, f, e, miss(Stay.Written(), l, two, q, hl, hq, al, fr)), rd))

# What the lane saved
# -------------------

def Slot(+l: Nat, +two: Nat, +q: Nat, +x: U32, +yb: Mm.Buffers) -> Data:
  Bt.Slot.is(yb, two, l, q, x)

# k + 1 entries, whose first one that it may offer is not the entry 0, and the phase of the last one is 1
def Worded(+l: Nat, +two: Nat, +yb: Mm.Buffers, +k: Nat, +f: U32) -> Data:
  Gc.And({U32.is_eq(f, 0) == False{} : Bool}, Gc.And(Slot(l, two, 20n, Gr.U(1n+k), yb), Gc.And(Slot(l, two, 44n, f, yb), Slot(l, two, Spot.of(k), 1, yb))))

def Words(+l: Nat, +two: Nat, +yb: Mm.Buffers) -> Data:
  Hp.Ex(Nat, k => Gc.And(Gc.Le(1n+k, 8n), Hp.Ex(U32, f => Worded(l, two, yb, k, f))))

def slot.word(+l: Nat, +two: Nat, +q: Nat, +x: U32, +yb: Mm.Buffers, h: {Me.Read(yb, 0, Word.at(l, two, q)) == Some{x} : Maybe<&2, U32>}) -> Slot(l, two, q, x, yb):
  %Equal.sym(U32, P.At(l, two, q), Word.at(l, two, q), Gr.nat(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), q))) : {Me.Read(yb, 0, _) == Some{x} : Maybe<&2, U32>}
  h

def Skips(r: Er.Rep) -> Nat:
  match r:
    case Er.Rep{_, _, _, +rp, +k, _, _, +w, _, _, _, _, _, _, _, _, _, _}:
      Y.Skip(w, k, rp)

def two.slots(r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +yb: Mm.Buffers, +h: V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb)) -> Gc.And(Slot(l, two, 20n, en, yb), Slot(l, two, 44n, U32.from_nat(Skips(r)), yb)):
  match r h:
    case Er.Rep{_, _, _, +rp, +k, +sp, _, +w, _, _, _, _, _, _, _, _, _, _} +h:
      +f = {U32.from_nat(Y.Skip(w, k, rp)) : U32}
      +ps = {St.Own.cells(St.Own{rp, en, jo, sp, f, rd}, Nil{}) : V.Cells()}
      +hf = Ln.Halves(two)
      (Ln.slot(yb, two, l, hf, 20n, en, Ln.halves(two), V.find(ps, 1n, 20, Ar.Num{en}, Areas(two), Ln.Start(l, two), yb, h, {==})),
        Ln.slot(yb, two, l, hf, 44n, f, Ln.halves(two), V.find(ps, 1n, 44, Ar.Num{f}, Areas(two), Ln.Start(l, two), yb, h, {==})))

def next.some(k: Nat, q: Bool, h: Gc.Le(1n+k, 8n)) -> {U32.is_eq(U32.from_nat(Bool.pick(Nat, q, 2n+k, 1n+k)), 0) == False{} : Bool}:
  match k q h:
    case 0n True{} _:
      {==}
    case 0n False{} _:
      {==}
    case 1n True{} _:
      {==}
    case 1n False{} _:
      {==}
    case 2n True{} _:
      {==}
    case 2n False{} _:
      {==}
    case 3n True{} _:
      {==}
    case 3n False{} _:
      {==}
    case 4n True{} _:
      {==}
    case 4n False{} _:
      {==}
    case 5n True{} _:
      {==}
    case 5n False{} _:
      {==}
    case 6n True{} _:
      {==}
    case 6n False{} _:
      {==}
    case 7n True{} _:
      {==}
    case 7n False{} _:
      {==}
    case 8n+(+p) +q h:
      K.ff({U32.is_eq(U32.from_nat(Bool.pick(Nat, q, 10n+p, 9n+p)), 0) == False{} : Bool}, h)

def skips.some(t: Et.Tail, +l: Nat, +b: Bool, +v: Ru.Vals, +p: U32, +c: Y.Recs, +k: Nat, +hk: Gc.Le(1n+k, 8n), e: {U32.to_nat(Ru.Vals.fc(v)) == 1n+k : Nat}) -> {U32.is_eq(U32.from_nat(Skips(Tl.Rep(l, b, v, p, c, t))), 0) == False{} : Bool}:
  match t:
    case Et.Tail{_, _, _, _, _, _, _, _, _}:
      +rp = Tl.Vals.rp(v)
      %Equal.sym(Nat, U32.to_nat(Ru.Vals.fc(v)), 1n+k, e) : {U32.is_eq(U32.from_nat(Y.Skip(c, _, rp)), 0) == False{} : Bool}
      next.some(k, (U32.is_lt(U32.from_nat(1n+k), rp) && U32.is_lt(U32.from_nat(1n+k), 8)) && U32.is_eq(Y.Rec(c, 1n+k), 0), hk)

def words.reads(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +k: Nat, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +v: Ru.Vals, +hl: Gc.Le(1n+l, 64n), +f: Ef.Fix(l, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +has: Ru.Vals.has(v, us), +hk: Gc.Le(1n+k, 8n), +ee: {Tl.Vals.en(v) == Gr.U(1n+k) : U32}, +ef: {U32.to_nat(Ru.Vals.fc(v)) == 1n+k : Nat},
  +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, x: Hp.Ex(U32, p => Tl.Reads(l, two, b, v, us, ds, p))) -> Hp.Ex(U32, f => Gc.And({U32.is_eq(f, 0) == False{} : Bool}, Gc.And(Gc.And(Slot(l, two, 20n, Gr.U(1n+k), yb), Slot(l, two, 44n, f, yb)), Ew.But(l, St.Six.xs(), two, ds, yb)))):
  match x:
    case (+p, (+a, (+c, (+t, +hr)))):
      +r = {Tl.Rep(l, b, v, p, c, t) : Er.Rep}
      +en = Tl.Vals.en(v)
      +jo = Tl.Vals.jo(v)
      +rd = Tl.Vals.rd(v)
      +hm = {Ra.more(t, l, two, b, w, v, us, p, c, f, has) : L.Has.all(V.Un(Tl.More(r, Ln.Start(l, two), en, jo, rd), Areas(two)), us)}
      +sv = {Tl.saves(r, en, jo, rd, l, two, us, ds, yv, yb, hl, g, rm, hr, hm, e2) : Tl.Saves(r, en, jo, rd, l, two, us, ds, yb)}
      +al = {K.p2.fst(V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb), Ew.But(l, St.Six.xs(), two, ds, yb), sv) : V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb)}
      (U32.from_nat(Skips(r)), (skips.some(t, l, b, v, p, c, k, hk, ef), ((%ee : Gc.And(Slot(l, two, 20n, _, yb), Slot(l, two, 44n, U32.from_nat(Skips(r)), yb)); two.slots(r, en, jo, rd, l, two, yb, al)), K.p2.snd(V.All(St.Own.cells(Tl.Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb), Ew.But(l, St.Six.xs(), two, ds, yb), sv))))

def at.one(+us: Vs(), +i: U32, +a: U32, +b: U32, a1: Ef.Has(us, i, a), b1: Ef.Has(us, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, us, i, 0), Some{b}, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, i, 0), Some{a}, a1), b1))

def ent.is(v: Ru.Vals, +us: Vs(), +en: U32, h1: Ef.Has(us, G.Ent(), en), h2: Ef.Has(us, G.Fc(), en), h: Ru.Vals.has(v, us)) -> Gc.And({Tl.Vals.en(v) == en : U32}, {Ru.Vals.fc(v) == en : U32}):
  match v h:
    case Ru.Vals{+as, +rp, +fc, +sp, +lo, +e, +jo, +rd} Tuple{_, Tuple{_, Tuple{b, Tuple{_, Tuple{_, Tuple{a, _}}}}}}:
      (at.one(us, G.Ent(), e, en, a, h1), at.one(us, G.Fc(), fc, en, b, h2))

def some.of(n: Nat, +en: U32, +ne: {U32.is_ne(en, 0) == True{} : Bool}, e: {U32.to_nat(en) == n : Nat}) -> Hp.Ex(Nat, k => {U32.to_nat(en) == 1n+k : Nat}):
  match n e:
    case 0n +e:
      K.ff(Hp.Ex(Nat, k => {U32.to_nat(en) == 1n+k : Nat}), (%Equal.trans(U32, en, Gr.U(U32.to_nat(en)), 0, Equal.sym(U32, Gr.U(U32.to_nat(en)), en, Ar.as.nat(en)), Equal.cong(Nat, U32, z => Gr.U(z), U32.to_nat(en), 0n, e)) : {U32.is_ne(_, 0) == True{} : Bool}; ne))
    case 1n++p e:
      (p, e)

def words.ran(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +k: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +al: Ew.All.fits(two), +fx: Ef.Fix(l, two, b, w, vs), +e: Stay.Runs(l, vs, bs, us, ds), +hk: Gc.Le(1n+k, 8n), +he: Ef.Has(vs, G.Ent(), Gr.U(1n+k)), +ev: Fm.Eval(Entry.word(), Gr.U(l), vs, bs, 1),
  x: Hp.Ex(U32, f => Gc.And({U32.is_eq(f, 0) == False{} : Bool}, Gc.And(Gc.And(Slot(l, two, 20n, Gr.U(1n+k), yb), Slot(l, two, 44n, f, yb)), Ew.But(l, St.Six.xs(), two, ds, yb))))) -> Words(l, two, yb):
  match x:
    case (+f, (+nz, ((+a, +c), +bt))):
      +ft = {fits.at(k, hk) : Fits.at(k)}
      (k, (hk, (f, (nz, (a, (c, slot.word(l, two, Spot.of(k), 1, yb, entry.stays(l, two, b, w, k, vs, bs, us, ds, yb, hl, al, fx, e, bt, entry.read(l, two, b, w, k, vs, bs, he, ev, fx, ft), ft))))))))

def words.vals(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +en: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +al: Ew.All.fits(two), +few: Ru.Few(l, two, yb), +fx: Ef.Fix(l, two, b, w, vs), +he: Ef.Has(vs, G.Ent(), en), +ev: Fm.Eval(Entry.word(), Gr.U(l), vs, bs, 1), +e: Stay.Runs(l, vs, bs, us, ds), +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>},
  +f: Ef.Fix(l, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +v: Ru.Vals, +has: Ru.Vals.has(v, us), ve: Gc.And({Tl.Vals.en(v) == en : U32}, {Ru.Vals.fc(v) == en : U32}), s: Hp.Ex(Nat, k => {U32.to_nat(en) == 1n+k : Nat})) -> Words(l, two, yb):
  match ve s:
    case Tuple{+ee, +ef} Tuple{+k, +ek}:
      +le = {Ru.few(l, two, b, w, v, us, ds, yv, yb, hl, g, rm, f, e2, few, has) : Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n)}
      +en2 = {Equal.trans(Nat, U32.to_nat(Ru.Vals.fc(v)), U32.to_nat(en), 1n+k, Equal.cong(U32, Nat, z => U32.to_nat(z), Ru.Vals.fc(v), en, ef), ek) : {U32.to_nat(Ru.Vals.fc(v)) == 1n+k : Nat}}
      +hk = {(%en2 : Gc.Le(_, 8n); le) : Gc.Le(1n+k, 8n)}
      +eu = {Equal.trans(U32, en, Gr.U(U32.to_nat(en)), Gr.U(1n+k), Equal.sym(U32, Gr.U(U32.to_nat(en)), en, Ar.as.nat(en)), Equal.cong(Nat, U32, z => Gr.U(z), U32.to_nat(en), 1n+k, ek)) : {en == Gr.U(1n+k) : U32}}
      words.ran(l, two, b, w, k, vs, bs, us, ds, yb, hl, al, fx, e, hk, (%eu : Ef.Has(vs, G.Ent(), _); he), ev,
        words.reads(l, two, b, w, k, us, ds, yv, yb, v, hl, f, rm, g, has, hk, Equal.trans(U32, Tl.Vals.en(v), en, Gr.U(1n+k), ee, eu), en2, e2, Tl.reads(l, two, b, w, v, us, ds, hl, g, rm, f, has, le)))

def words.pick(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +en: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +al: Ew.All.fits(two), +few: Ru.Few(l, two, yb), +fx: Ef.Fix(l, two, b, w, vs), +he: Ef.Has(vs, G.Ent(), en), +ev: Fm.Eval(Entry.word(), Gr.U(l), vs, bs, 1), +e: Stay.Runs(l, vs, bs, us, ds), +e2: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>},
  +f: Ef.Fix(l, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +u1: Ef.Has(us, G.Ent(), en), +u2: Ef.Has(us, G.Fc(), en), +ne: {U32.is_ne(en, 0) == True{} : Bool}, x: Hp.Ex(Ru.Vals, v => Ru.Vals.has(v, us))) -> Words(l, two, yb):
  match x:
    case (+v, +has):
      words.vals(l, two, b, w, en, vs, bs, yv, yb, us, ds, hl, al, few, fx, he, ev, e, e2, f, rm, g, v, has, ent.is(v, us, en, u1, u2, has), some.of(U32.to_nat(en), en, ne, {==}))

def words.mid(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +en: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g0: Et.Longs(two, bs), +rm0: L.Room(vs), +few: Ru.Few(l, two, yb), +fx: Ef.Fix(l, two, b, w, vs), +h1: Ef.Has(vs, G.Ent(), en), +h2: Ef.Has(vs, G.Fc(), en), +hf: Ef.Has(vs, G.Fail(), 0), +so: Lane.Sound(Gr.U(l), Me.St{vs, bs}), +ne: {U32.is_ne(en, 0) == True{} : Bool}, +ev: Fm.Eval(Entry.word(), Gr.U(l), vs, bs, 1),
  x: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Ru.Middle(l, two, b, w, vs, bs, yv, yb, us, ds)))) -> Words(l, two, yb):
  match x:
    case (+us, (+ds, (+e, (+e2, (+f, (+rm, +g)))))):
      +n = Gr.U(l)
      +fr = {front(l, two, b, w, vs, bs, us, ds, hl, rm0, fx, g0, hf, so, e) : {Code(Kept.rest(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}}
      words.pick(l, two, b, w, en, vs, bs, yv, yb, us, ds, hl, Et.all.fits(two, bs, g0), few, fx, h1, ev, e, e2, f, rm, g, stay(G.Ent(), en, n, vs, bs, us, ds, {==}, fr, h1), stay(G.Fc(), en, n, vs, bs, us, ds, {==}, fr, h2), ne, Ru.vals(us, rm))

def words.last(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +en: U32, +fc: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +enough: Le.Enough(vs), +g0: Et.Longs(two, bs), +g1: Et.Longs(two, yb), +rm0: L.Room(vs), +few: Ru.Few(l, two, yb), +fx: Ef.Fix(l, two, b, w, vs), +h1: Ef.Has(vs, G.Ent(), en), +h2: Ef.Has(vs, G.Fc(), fc), +hf: Ef.Has(vs, G.Fail(), 0), +so: Lane.Sound(Gr.U(l), Me.St{vs, bs}),
  +r: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, x: Last.one(Gr.U(l), vs, bs, en, fc)) -> Words(l, two, yb):
  match x:
    case ((+ne, +ee), +ev):
      words.mid(l, two, b, w, en, vs, bs, yv, yb, hl, g0, rm0, few, fx, h1, (%Equal.sym(U32, en, fc, ee) : Ef.Has(vs, G.Fc(), _); h2), hf, so, ne, ev, Ru.middle(l, two, b, w, vs, bs, yv, yb, enough, fx, g1, r))

# LEMMA. THE WORDS OF A LANE WITH THE PHASE 1, when it has saved them
def words(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +enough: Le.Enough(vs), +g0: Et.Longs(two, bs), +g1: Et.Longs(two, yb), +rm0: L.Room(vs), +few: Ru.Few(l, two, yb), +fx: Ef.Fix(l, two, b, w, vs), +hf: Ef.Has(vs, G.Fail(), 0), +so: Lane.Sound(Gr.U(l), Me.St{vs, bs}), +hp: Ef.Has(vs, G.Phase(), 1), +ph: Fm.Stays(Lane.Phase.code(), Gr.U(l), vs, bs),
  +r: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, x: Hp.Ex(U32, a => Ef.Has(vs, G.Ent(), a)), y: Hp.Ex(U32, c => Ef.Has(vs, G.Fc(), c))) -> Words(l, two, yb):
  match x y:
    case Tuple{+en, +h1} Tuple{+fc, +h2}:
      words.last(l, two, b, w, en, fc, vs, bs, yv, yb, hl, enough, g0, g1, rm0, few, fx, h1, h2, hf, so, r, last(Gr.U(l), vs, bs, en, fc, rm0, h1, h2, hp, ph))

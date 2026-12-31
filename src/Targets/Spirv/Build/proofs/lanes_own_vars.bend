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

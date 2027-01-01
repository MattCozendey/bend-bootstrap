import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/marks.bend as Mk
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/top_again.bend as Ta
import ../../Machine/proofs/top_text.bend as To
import ./lanes_lane.bend as La
import ./lanes_top_phase.bend as Th
import ../../Machine/proofs/top_many.bend as Tm
import ../../Machine/proofs/top_many_again.bend as Tg

# Right after Top the phase is that of the last entry, with up to 24 entries
# =========================================================================
#
# As ./lanes_top_phase.bend. The links have a word at the place of each of the 24 phases.

# the word of the last entry
def word(k: Nat, +links: Nat, +a: Nat, +s: U32, +n: U32, +w: A.Val, +ph: A.Val, +ys: Th.Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +fi: A.Areas.fine(To.Areas(links, a)), h8: Gc.Le(1n+k, 24n), +ha: L.Has.all(V.Un(Th.Facts(s, 1n+k), To.Areas(links, a)), ys), al: V.All(To.Lasts(1n+k, w, ph), To.Areas(links, a), s, cs)) ->
    {V.Num(G.M(G.Last(1)), n, ys, cs) == Some{A.Real(ph, To.Areas(links, a))} : Maybe<&2, U32>}:
  match k h8 al:
    case 0n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 1n), [V.Cell{1n, 65, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 1n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 1n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 2n), [V.Cell{1n, 67, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 2n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 2n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 3n), [V.Cell{1n, 69, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 3n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 3n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 4n), [V.Cell{1n, 71, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 4n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 4n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 5n), [V.Cell{1n, 73, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 5n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 5n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 6n), [V.Cell{1n, 75, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 6n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 6n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 7n), [V.Cell{1n, 77, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 7n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 7n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 8n), [V.Cell{1n, 79, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 8n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 8n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 9n), [V.Cell{1n, 81, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 9n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 9n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 10n), [V.Cell{1n, 83, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 10n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 10n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 11n), [V.Cell{1n, 85, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 11n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 11n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 12n), [V.Cell{1n, 87, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 12n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 12n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 13n), [V.Cell{1n, 89, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 13n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 13n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 14n), [V.Cell{1n, 91, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 14n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 14n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 15n), [V.Cell{1n, 93, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 15n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 15n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 16n), [V.Cell{1n, 95, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 16n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 16n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 17n), [V.Cell{1n, 97, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 17n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 17n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 18n), [V.Cell{1n, 99, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 18n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 18n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 19n), [V.Cell{1n, 101, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 19n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 19n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 20n), [V.Cell{1n, 103, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 20n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 20n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 21n), [V.Cell{1n, 105, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 21n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 21n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 22n), [V.Cell{1n, 107, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 22n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 22n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 23n), [V.Cell{1n, 109, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 23n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 23n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Th.Facts(s, 24n), [V.Cell{1n, 111, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Th.Facts(s, 24n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 24n+(+q) h8 _:
      K.ff({V.Num(G.M(G.Last(1)), n, ys, cs) == Some{A.Real(ph, To.Areas(links, a))} : Maybe<&2, U32>}, h8)

def some(k: Nat, h8: Gc.Le(1n+k, 24n)) -> {U32.is_ne(U32.from_nat(1n+k), 0) == True{} : Bool}:
  match k h8:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n _:
      {==}
    case 12n _:
      {==}
    case 13n _:
      {==}
    case 14n _:
      {==}
    case 15n _:
      {==}
    case 16n _:
      {==}
    case 17n _:
      {==}
    case 18n _:
      {==}
    case 19n _:
      {==}
    case 20n _:
      {==}
    case 21n _:
      {==}
    case 22n _:
      {==}
    case 23n _:
      {==}
    case 24n+(+q) h8:
      K.ff({U32.is_ne(U32.from_nat(25n+q), 0) == True{} : Bool}, h8)

# LEMMA. The lane has 1 + k entries. w, ph: the frame and the phase of the last one
def still(+k: Nat, +links: Nat, +a: Nat, +s: U32, +n: U32, +f: U32, +w: A.Val, +ph: A.Val, +ys: Th.Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +fi: A.Areas.fine(To.Areas(links, a)), +h8: Gc.Le(1n+k, 24n), +ha: L.Has.all(V.Un(Th.Facts(s, 1n+k), To.Areas(links, a)), ys), +hf: Bt.Vars.has(ys, G.Fc(), f),
    +hp: Bt.Vars.has(ys, G.Phase(), Th.Phase(1n+k, f, A.Real(ph, To.Areas(links, a)))), +al: V.All(To.Lasts(1n+k, w, ph), To.Areas(links, a), s, cs)) -> Ag.Still(G.Group.slice(La.Phase.code()), n, ys, cs):
  +m = U32.from_nat(1n+k)
  +x = A.Real(ph, To.Areas(links, a))
  +he = Th.ent(s, 1n+k, links, a, ys, ha)
  +c1 = {St.two(Sh.Bin.ne{}, G.V(G.Ent()), G.K(0), n, ys, cs, m, 0, he, {==}) : {V.Num(Ma.Ne(G.V(G.Ent()), G.K(0)), n, ys, cs) == Some{Me.Bit(U32.is_ne(m, 0))} : Maybe<&2, U32>}}
  +c2 = {St.two(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, ys, cs, m, f, he, hf) : {V.Num(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, ys, cs) == Some{Me.Bit(U32.is_eq(m, f))} : Maybe<&2, U32>}}
  +c3 = {St.two(Sh.Bin.and{}, Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, ys, cs, Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f)), c1, c2) : {V.Num(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), n, ys, cs) == Some{U32.and(Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f)))} : Maybe<&2, U32>}}
  +e = {St.three(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1)), G.K(0), n, ys, cs, U32.and(Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f))), x, 0, c3, word(k, links, a, s, n, w, ph, ys, cs, r, fi, h8, ha, al), {==}) :
    {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{Me.Pick(U32.and(Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f))), x, 0)} : Maybe<&2, U32>}}
  +p = {(%Th.picked(U32.is_eq(m, f), x) : {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{_} : Maybe<&2, U32>};
    %some(k, h8) : {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{Me.Pick(U32.and(Me.Bit(_), Me.Bit(U32.is_eq(m, f))), x, 0)} : Maybe<&2, U32>}; e) : {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{Th.Phase(1n+k, f, x)} : Maybe<&2, U32>}}
  Ag.still.set(G.Phase(), Mk.X(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1)))), Ma.End(), n, ys, cs, Th.Phase(1n+k, f, x), p, hp, {==})

# LEMMA. The state after Top, as ../../Machine/proofs/top_again.bend has it. n: the entries
def Sets(+n: Nat, +links: Nat, +a: Nat, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> L.Sets():
  V.Un(Tg.Us(n, U32.is_eq(U32.from_nat(n), To.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), To.Areas(links, a))

def looks(q: Bool, +k: Nat, +links: Nat, +a: Nat, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +vs: Th.Xs()) -> K.P2(L.Yes(L.Sets.ok(V.Un(Tg.Us(1n+k, q, w, ph, ag, fc, rp, sp, rd), To.Areas(links, a)))), {L.Look(V.Un(Tg.Us(1n+k, q, w, ph, ag, fc, rp, sp, rd), To.Areas(links, a)), vs, G.Phase()) == Some{Bool.pick(U32, q, A.Real(ph, To.Areas(links, a)), 0)} : Maybe<&2, U32>}):
  match q:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def topped(+k: Nat, +links: Nat, +a: Nat, +s: U32, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Th.Xs(), +cs: Mm.Buffers, +h8: Gc.Le(1n+k, 24n), +fi: A.Areas.fine(To.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(To.Facts(s, 1n+k, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), vs), +ac: V.All(To.Words(1n+k, o0, o1, w, ph), To.Areas(links, a), s, cs)) ->
    Ag.Still(G.Group.slice(La.Phase.code()), t, L.Puts(Sets(1n+k, links, a, w, ph, ag, fc, rp, sp, rd), vs), cs):
  +us = Sets(1n+k, links, a, w, ph, ag, fc, rp, sp, rd)
  +q = U32.is_eq(U32.from_nat(1n+k), To.Less(1n+k, fc))
  +x = A.Real(ph, To.Areas(links, a))
  +ys = L.Puts(us, vs)
  +lk = looks(q, k, links, a, w, ph, ag, fc, rp, sp, rd, vs)
  +ok = K.p2.fst(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Phase()) == Some{Bool.pick(U32, q, x, 0)} : Maybe<&2, U32>}, lk)
  +hp = {L.knows(us, vs, G.Phase(), Bool.pick(U32, q, x, 0), r, ok, K.p2.snd(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Phase()) == Some{Bool.pick(U32, q, x, 0)} : Maybe<&2, U32>}, lk)) : Bt.Vars.has(ys, G.Phase(), Th.Phase(1n+k, To.Less(1n+k, fc), x))}
  +hy = Th.few(links, a, s, 1n+k, me, md, To.Less(1n+k, ag), To.Less(1n+k, fc), To.Less(1n+k, rp), Ta.Spec(1n+k, sp), U32.and(rd, Tm.Mask(1n+k)), ys, Tg.facts(links, a, s, 1n+k, q, me, md, ag, fc, rp, sp, rd, w, ph, vs, r, ha))
  still(k, links, a, s, t, To.Less(1n+k, fc), w, ph, ys, cs, L.room.puts(us, vs, r), fi, h8, K.p2.fst(L.Has.all(V.Un(Th.Facts(s, 1n+k), To.Areas(links, a)), ys), Bt.Vars.has(ys, G.Fc(), To.Less(1n+k, fc)), hy), K.p2.snd(L.Has.all(V.Un(Th.Facts(s, 1n+k), To.Areas(links, a)), ys), Bt.Vars.has(ys, G.Fc(), To.Less(1n+k, fc)), hy), hp, Th.lasts(links, a, s, 1n+k, o0, o1, w, ph, cs, ac))

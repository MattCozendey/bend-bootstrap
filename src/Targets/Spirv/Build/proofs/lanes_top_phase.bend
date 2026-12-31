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

# Right after Top the phase is that of the last entry
# ===================================================
#
# Knows of ./lanes_lane.bend asks that Phase.code changes nothing. Top of ../../Machine/group.bend sets the phase, so this is so right after it, for a lane that has entries.

def Xs() -> Data:
  List<&2, U32>

def Facts(+s: U32, +m: Nat) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Ent(), A.Num{U32.from_nat(m)}}]

# what Top gives it. f: how many entries are offered
def Phase(+m: Nat, +f: U32, +ph: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.from_nat(m), f), ph, 0)

# the word of the last entry
def word(k: Nat, +links: Nat, +a: Nat, +s: U32, +n: U32, +w: A.Val, +ph: A.Val, +ys: Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +fi: A.Areas.fine(To.Areas(links, a)), h8: Gc.Le(1n+k, 8n), +ha: L.Has.all(V.Un(Facts(s, 1n+k), To.Areas(links, a)), ys), al: V.All(To.Lasts(1n+k, w, ph), To.Areas(links, a), s, cs)) ->
    {V.Num(G.M(G.Last(1)), n, ys, cs) == Some{A.Real(ph, To.Areas(links, a))} : Maybe<&2, U32>}:
  match k h8 al:
    case 0n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 1n), [V.Cell{1n, 65, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 1n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 1n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 2n), [V.Cell{1n, 67, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 2n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 2n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 3n), [V.Cell{1n, 69, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 3n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 3n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 4n), [V.Cell{1n, 71, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 4n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 4n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 5n), [V.Cell{1n, 73, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 5n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 5n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 6n), [V.Cell{1n, 75, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 6n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 6n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 7n), [V.Cell{1n, 77, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 7n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 7n _ Tuple{_, Tuple{+c, _}}:
      R.value(G.M(G.Last(1)), n, Nil{}, ys, Facts(s, 8n), [V.Cell{1n, 79, ph}], cs, To.Areas(links, a), s, ph, r, fi, (ha, ({==}, (V.known(Facts(s, 8n), ys, G.Base(), A.Num{s}, To.Areas(links, a), ha, {==}), (c, Unit{})))), {==})
    case 8n+(+q) h8 _:
      K.ff({V.Num(G.M(G.Last(1)), n, ys, cs) == Some{A.Real(ph, To.Areas(links, a))} : Maybe<&2, U32>}, h8)

def some(k: Nat, h8: Gc.Le(1n+k, 8n)) -> {U32.is_ne(U32.from_nat(1n+k), 0) == True{} : Bool}:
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
    case 8n+(+q) h8:
      K.ff({U32.is_ne(U32.from_nat(9n+q), 0) == True{} : Bool}, h8)

def picked(q: Bool, +x: U32) -> {Me.Pick(U32.and(1, Me.Bit(q)), x, 0) == Bool.pick(U32, q, x, 0) : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def ent(+s: U32, +m: Nat, +links: Nat, +a: Nat, +ys: Xs(), h: L.Has.all(V.Un(Facts(s, m), To.Areas(links, a)), ys)) -> Bt.Vars.has(ys, G.Ent(), U32.from_nat(m)):
  (_, (_, (x, _))) = h
  x

# LEMMA. The lane has 1 + k entries. w, ph: the frame and the phase of the last one
def still(+k: Nat, +links: Nat, +a: Nat, +s: U32, +n: U32, +f: U32, +w: A.Val, +ph: A.Val, +ys: Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +fi: A.Areas.fine(To.Areas(links, a)), +h8: Gc.Le(1n+k, 8n), +ha: L.Has.all(V.Un(Facts(s, 1n+k), To.Areas(links, a)), ys), +hf: Bt.Vars.has(ys, G.Fc(), f),
    +hp: Bt.Vars.has(ys, G.Phase(), Phase(1n+k, f, A.Real(ph, To.Areas(links, a)))), +al: V.All(To.Lasts(1n+k, w, ph), To.Areas(links, a), s, cs)) -> Ag.Still(G.Group.slice(La.Phase.code()), n, ys, cs):
  +m = U32.from_nat(1n+k)
  +x = A.Real(ph, To.Areas(links, a))
  +he = ent(s, 1n+k, links, a, ys, ha)
  +c1 = {St.two(Sh.Bin.ne{}, G.V(G.Ent()), G.K(0), n, ys, cs, m, 0, he, {==}) : {V.Num(Ma.Ne(G.V(G.Ent()), G.K(0)), n, ys, cs) == Some{Me.Bit(U32.is_ne(m, 0))} : Maybe<&2, U32>}}
  +c2 = {St.two(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, ys, cs, m, f, he, hf) : {V.Num(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, ys, cs) == Some{Me.Bit(U32.is_eq(m, f))} : Maybe<&2, U32>}}
  +c3 = {St.two(Sh.Bin.and{}, Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, ys, cs, Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f)), c1, c2) : {V.Num(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), n, ys, cs) == Some{U32.and(Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f)))} : Maybe<&2, U32>}}
  +e = {St.three(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1)), G.K(0), n, ys, cs, U32.and(Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f))), x, 0, c3, word(k, links, a, s, n, w, ph, ys, cs, r, fi, h8, ha, al), {==}) :
    {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{Me.Pick(U32.and(Me.Bit(U32.is_ne(m, 0)), Me.Bit(U32.is_eq(m, f))), x, 0)} : Maybe<&2, U32>}}
  +p = {(%picked(U32.is_eq(m, f), x) : {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{_} : Maybe<&2, U32>};
    %some(k, h8) : {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{Me.Pick(U32.and(Me.Bit(_), Me.Bit(U32.is_eq(m, f))), x, 0)} : Maybe<&2, U32>}; e) : {V.Num(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), n, ys, cs) == Some{Phase(1n+k, f, x)} : Maybe<&2, U32>}}
  Ag.still.set(G.Phase(), Mk.X(Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1)))), Ma.End(), n, ys, cs, Phase(1n+k, f, x), p, hp, {==})

# LEMMA. The state after Top, as ../../Machine/proofs/top_again.bend has it. n: the entries
def Sets(+n: Nat, +links: Nat, +a: Nat, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> L.Sets():
  V.Un(Ta.Us(n, U32.is_eq(U32.from_nat(n), To.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), To.Areas(links, a))

def looks(q: Bool, +k: Nat, +links: Nat, +a: Nat, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +vs: Xs()) -> K.P2(L.Yes(L.Sets.ok(V.Un(Ta.Us(1n+k, q, w, ph, ag, fc, rp, sp, rd), To.Areas(links, a)))), {L.Look(V.Un(Ta.Us(1n+k, q, w, ph, ag, fc, rp, sp, rd), To.Areas(links, a)), vs, G.Phase()) == Some{Bool.pick(U32, q, A.Real(ph, To.Areas(links, a)), 0)} : Maybe<&2, U32>}):
  match q:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def few(+links: Nat, +a: Nat, +s: U32, +m: Nat, +me: U32, +md: U32, +ag: U32, +f: U32, +rp: U32, +sp: U32, +rd: U32, +ys: Xs(), h: L.Has.all(V.Un(To.Facts(s, m, me, md, ag, f, rp, sp, rd), To.Areas(links, a)), ys)) -> K.P2(L.Has.all(V.Un(Facts(s, m), To.Areas(links, a)), ys), Bt.Vars.has(ys, G.Fc(), f)):
  match h:
    case Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{_, Tuple{_, Tuple{_, Tuple{+h7, _}}}}}}}:
      ((h1, (h2, (h3, Unit{}))), h7)

def lasts(+links: Nat, +a: Nat, +s: U32, +m: Nat, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +cs: Mm.Buffers, h: V.All(To.Words(m, o0, o1, w, ph), To.Areas(links, a), s, cs)) -> V.All(To.Lasts(m, w, ph), To.Areas(links, a), s, cs):
  (_, (_, (_, x))) = h
  x

def topped(+k: Nat, +links: Nat, +a: Nat, +s: U32, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +cs: Mm.Buffers, +h8: Gc.Le(1n+k, 8n), +fi: A.Areas.fine(To.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(To.Facts(s, 1n+k, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), vs), +ac: V.All(To.Words(1n+k, o0, o1, w, ph), To.Areas(links, a), s, cs)) ->
    Ag.Still(G.Group.slice(La.Phase.code()), t, L.Puts(Sets(1n+k, links, a, w, ph, ag, fc, rp, sp, rd), vs), cs):
  +us = Sets(1n+k, links, a, w, ph, ag, fc, rp, sp, rd)
  +q = U32.is_eq(U32.from_nat(1n+k), To.Less(1n+k, fc))
  +x = A.Real(ph, To.Areas(links, a))
  +ys = L.Puts(us, vs)
  +lk = looks(q, k, links, a, w, ph, ag, fc, rp, sp, rd, vs)
  +ok = K.p2.fst(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Phase()) == Some{Bool.pick(U32, q, x, 0)} : Maybe<&2, U32>}, lk)
  +hp = {L.knows(us, vs, G.Phase(), Bool.pick(U32, q, x, 0), r, ok, K.p2.snd(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Phase()) == Some{Bool.pick(U32, q, x, 0)} : Maybe<&2, U32>}, lk)) : Bt.Vars.has(ys, G.Phase(), Phase(1n+k, To.Less(1n+k, fc), x))}
  +hy = few(links, a, s, 1n+k, me, md, To.Less(1n+k, ag), To.Less(1n+k, fc), To.Less(1n+k, rp), Ta.Spec(1n+k, sp), U32.and(rd, To.Mask(1n+k)), ys, Ta.facts(links, a, s, 1n+k, q, me, md, ag, fc, rp, sp, rd, w, ph, vs, r, ha))
  still(k, links, a, s, t, To.Less(1n+k, fc), w, ph, ys, cs, L.room.puts(us, vs, r), fi, h8, K.p2.fst(L.Has.all(V.Un(Facts(s, 1n+k), To.Areas(links, a)), ys), Bt.Vars.has(ys, G.Fc(), To.Less(1n+k, fc)), hy), K.p2.snd(L.Has.all(V.Un(Facts(s, 1n+k), To.Areas(links, a)), ys), Bt.Vars.has(ys, G.Fc(), To.Less(1n+k, fc)), hy), hp, lasts(links, a, s, 1n+k, o0, o1, w, ph, cs, ac))

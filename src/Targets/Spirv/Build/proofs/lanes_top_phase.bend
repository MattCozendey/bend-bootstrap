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

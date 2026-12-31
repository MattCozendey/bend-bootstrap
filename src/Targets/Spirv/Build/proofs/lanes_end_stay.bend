# The first piece of the end leaves the words of the first lane
# =============================================================
#
# Front of ./lanes_end_facts.bend writes the registers of the machine, the word 17 and the two of the echo. So a link of the first lane stays, but for these: the first lane finds its place (At.park) and its mode where they were. And
# a lane from 1 on writes nothing in the slice of the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_first.bend as Fw
import ./lanes_end_move.bend as Em
import ./lanes_end_vars.bend as Va
import ./lanes_end_words.bend as Ew

# The words that Front writes
# ---------------------------

def Written() -> Ke.Spots():
  [Ke.Spot{False{}, 0}, Ke.Spot{False{}, 6}, Ke.Spot{False{}, 7}, Ke.Spot{False{}, 8}, Ke.Spot{False{}, 9}, Ke.Spot{False{}, 10}, Ke.Spot{True{}, 17}, Ke.Spot{True{}, G.At.echo()}, Ke.Spot{True{}, U32.add(G.At.echo(), 1)}]

def written() -> {Ke.Fine(Ef.Front(), Written()) == True{} : Bool}:
  {==}

# the number of a word in its slice
def Pos(x: Ke.Spot, +two: Nat) -> Nat:
  match x:
    case Ke.Spot{True{}, k}:
      Nat.add(Sl.Slice.links(two), U32.to_nat(k))
    case Ke.Spot{False{}, k}:
      U32.to_nat(k)

def Small(x: Ke.Spot) -> Bool:
  match x:
    case Ke.Spot{_, k}:
      Nat.is_le(1n+U32.to_nat(k), 128n)

def at.is(x: Ke.Spot, +l: Nat, +two: Nat) -> {Ke.At(x, Ln.Start(l, two), Gr.U(Sl.Slice.links(two))) == Em.At.word(l, two, Pos(x, two)) : U32}:
  match x:
    case Ke.Spot{True{}, +k}:
      %Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(k))), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(U32.to_nat(k))), Gr.nat(Sl.Slice.links(two), U32.to_nat(k))) : {U32.add(Ln.Start(l, two), U32.add(Gr.U(Sl.Slice.links(two)), k)) == U32.add(Sw.At(l, two), _) : U32}
      %Ar.as.nat(k) : {U32.add(Ln.Start(l, two), U32.add(Gr.U(Sl.Slice.links(two)), _)) == U32.add(Sw.At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(U32.to_nat(k)))) : U32}
      {==}
    case Ke.Spot{False{}, +k}:
      %Ar.as.nat(k) : {U32.add(Ln.Start(l, two), _) == U32.add(Sw.At(l, two), Gr.U(U32.to_nat(k))) : U32}
      {==}

def pos.in(x: Ke.Spot, +two: Nat, +h: {Small(x) == True{} : Bool}) -> Gc.Le(1n+Pos(x, two), Sl.Slice.size(two)):
  match x:
    case Ke.Spot{True{}, +k}:
      Sl.link.word(two, U32.to_nat(k), h)
    case Ke.Spot{False{}, +k}:
      K.le.trans(1n+U32.to_nat(k), 128n, Sl.Slice.size(two), h, {==})

# two words of the lanes are the same one only when they have the same lane and the same number
def one.place(+l: Nat, +i: Nat, +two: Nat, +a: Nat, +p: Nat, +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 64n), +ha: Gc.Le(1n+a, Sl.Slice.size(two)), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: Ew.All.fits(two), e: {Em.At.word(i, two, p) == Em.At.word(l, two, a) : U32}) -> Ew.Placed(l, i, a, p):
  +z = Sl.Slice.size(two)
  Ew.place(l, i, z, a, p, ha, hp, Equal.trans(Nat, Nat.add(Nat.mul(l, z), a), U32.to_nat(Em.At.word(l, two, a)), Nat.add(Nat.mul(i, z), p), Equal.sym(Nat, U32.to_nat(Em.At.word(l, two, a)), Nat.add(Nat.mul(l, z), a), Ew.number(l, two, a, hl, ha, f)),
    Equal.trans(Nat, U32.to_nat(Em.At.word(l, two, a)), U32.to_nat(Em.At.word(i, two, p)), Nat.add(Nat.mul(i, z), p), Equal.cong(U32, Nat, x => U32.to_nat(x), Em.At.word(l, two, a), Em.At.word(i, two, p), Equal.sym(U32, Em.At.word(i, two, p), Em.At.word(l, two, a), e)), Ew.number(i, two, p, hi, hp, f))))

def not.at.if(q: Bool, +x: Ke.Spot, +l: Nat, +i: Nat, +two: Nat, +p: Nat, +e: {U32.is_eq(Em.At.word(i, two, p), Em.At.word(l, two, Pos(x, two))) == q : Bool}, no: {Em.At.word(i, two, p) == Em.At.word(l, two, Pos(x, two)) : U32} -> Empty) -> {q == False{} : Bool}:
  match q:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no(No.eq.of(Em.At.word(i, two, p), Em.At.word(l, two, Pos(x, two)), e)))
    case False{}:
      {==}

def not.at(+x: Ke.Spot, +l: Nat, +i: Nat, +two: Nat, +p: Nat, no: {Em.At.word(i, two, p) == Em.At.word(l, two, Pos(x, two)) : U32} -> Empty) -> {U32.is_eq(Em.At.word(i, two, p), Ke.At(x, Ln.Start(l, two), Gr.U(Sl.Slice.links(two)))) == False{} : Bool}:
  %Equal.sym(U32, Ke.At(x, Ln.Start(l, two), Gr.U(Sl.Slice.links(two))), Em.At.word(l, two, Pos(x, two)), at.is(x, l, two)) : {U32.is_eq(Em.At.word(i, two, p), _) == False{} : Bool}
  not.at.if(U32.is_eq(Em.At.word(i, two, p), Em.At.word(l, two, Pos(x, two))), x, l, i, two, p, {==}, no)

# A link of the first lane, when that lane ends
# ---------------------------------------------

def Fresh(x: Ke.Spot, +q: Nat) -> Bool:
  match x:
    case Ke.Spot{True{}, k}:
      Bool.not(Nat.is_eq(U32.to_nat(k), q))
    case Ke.Spot{False{}, _}:
      True{}

def not.own(x: Ke.Spot, +two: Nat, +q: Nat, +l: Nat, +sm: {Small(x) == True{} : Bool}, +fr: {Fresh(x, q) == True{} : Bool}, h: Ew.Placed(l, 0n, Pos(x, two), Nat.add(Sl.Slice.links(two), q))) -> Empty:
  match x h:
    case Ke.Spot{True{}, +k} Tuple{_, e}:
      +n = U32.to_nat(k)
      K.ff(Empty, Equal.trans(Bool, False{}, Nat.is_eq(n, q), True{}, Equal.sym(Bool, Nat.is_eq(n, q), False{}, K.not.t(Nat.is_eq(n, q), fr)), (%Ew.left(Sl.Slice.links(two), n, q, e) : {Nat.is_eq(n, _) == True{} : Bool}; K.eq.refl(n))))
    case Ke.Spot{False{}, +k} Tuple{_, e}:
      K.ff(Empty, (%e : Gc.Le(1n+_, 128n); sm))

def All.fresh(xs: Ke.Spots(), +q: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Small(x) && (Fresh(x, q) && All.fresh(rest, q))

def miss.own(xs: Ke.Spots(), +two: Nat, +q: Nat, +hq: Gc.Le(1n+q, 128n), +f: Ew.All.fits(two), +h: {All.fresh(xs, q) == True{} : Bool}) -> Ke.Miss(xs, Ln.Start(0n, two), Gr.U(Sl.Slice.links(two)), Em.At.word(0n, two, Nat.add(Sl.Slice.links(two), q))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +a = {K.and.l(Small(x), Fresh(x, q) && All.fresh(rest, q), h) : {Small(x) == True{} : Bool}}
      +b = K.and.r(Small(x), Fresh(x, q) && All.fresh(rest, q), h)
      (not.at(x, 0n, 0n, two, Nat.add(Sl.Slice.links(two), q), e => not.own(x, two, q, 0n, a, K.and.l(Fresh(x, q), All.fresh(rest, q), b), one.place(0n, 0n, two, Pos(x, two), Nat.add(Sl.Slice.links(two), q), {==}, {==}, pos.in(x, two, a), Sl.link.word(two, q, hq), f, e))),
        miss.own(rest, two, q, hq, f, K.and.r(Fresh(x, q), All.fresh(rest, q), b)))

# A word of the first lane, when another one ends
# -----------------------------------------------

def All.small(xs: Ke.Spots()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Small(x) && All.small(rest)

def other.lane(+l: Nat, +a: Nat, +p: Nat, h: Ew.Placed(1n+l, 0n, a, p)) -> Empty:
  match h:
    case (e, _):
      K.zero.succ(Empty, l, Equal.sym(Nat, 1n+l, 0n, e))

def miss.other(xs: Ke.Spots(), +l: Nat, +two: Nat, +p: Nat, +hl: Gc.Le(2n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: Ew.All.fits(two), +h: {All.small(xs) == True{} : Bool}) -> Ke.Miss(xs, Ln.Start(1n+l, two), Gr.U(Sl.Slice.links(two)), Em.At.word(0n, two, p)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +a = {K.and.l(Small(x), All.small(rest), h) : {Small(x) == True{} : Bool}}
      (not.at(x, 1n+l, 0n, two, p, e => other.lane(l, Pos(x, two), p, one.place(1n+l, 0n, two, Pos(x, two), p, hl, {==}, pos.in(x, two, a), hp, f, e))), miss.other(rest, l, two, p, hl, hp, f, K.and.r(Small(x), All.small(rest), h)))

# Front
# -----

def both(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: List<&2, U32>, h: Ef.Fix(l, two, b, w, vs)) -> Ke.Both(vs, Ln.Start(l, two), Gr.U(Sl.Slice.links(two))):
  match h:
    case (_, (h1, (_, (h3, _)))):
      (h1, (%Va.rel(two) : Ke.Has(vs, G.Rel(), _); h3))

def Runs(+l: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers) -> Data:
  {T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}

def keep(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +f: Ef.Fix(l, two, b, w, vs), +e: Runs(l, vs, bs, us, ds), +m: Ke.Miss(Written(), Ln.Start(l, two), Gr.U(Sl.Slice.links(two)), j)) -> {Me.Read(ds, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(ds, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, Ke.Both(us, Ln.Start(l, two), Gr.U(Sl.Slice.links(two))), Ke.keeps(Ef.Front(), Written(), Ln.Start(l, two), Gr.U(Sl.Slice.links(two)), j, m, written())(Gr.U(l))(vs)(bs)(us)(ds)(both(l, two, b, w, vs, f))(e))

# LEMMA. The link q of the first lane stays in its own end
def own(+two: Nat, +b: Bool, +w: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +fr: {All.fresh(Written(), q) == True{} : Bool}, +al: Ew.All.fits(two), +f: Ef.Fix(0n, two, b, w, vs), +e: Runs(0n, vs, bs, us, ds)) -> Em.Same(0n, two, Nat.add(Sl.Slice.links(two), q), bs, ds):
  keep(0n, two, b, w, vs, bs, us, ds, Em.At.word(0n, two, Nat.add(Sl.Slice.links(two), q)), f, e, miss.own(Written(), two, q, hq, al, fr))

# LEMMA. Each word of the first lane stays in the end of another one
def first(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, +p: Nat, +hl: Gc.Le(2n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +al: Ew.All.fits(two), +f: Ef.Fix(1n+l, two, b, w, vs), +e: Runs(1n+l, vs, bs, us, ds)) -> Em.Same(0n, two, p, bs, ds):
  keep(1n+l, two, b, w, vs, bs, us, ds, Em.At.word(0n, two, p), f, e, miss.other(Written(), l, two, p, hl, hp, al, {==}))

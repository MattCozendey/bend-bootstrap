# Who stops all
# =============
#
# A lane that has a stop due is the first one, there is a checkpoint, and the epoch that the stop begins is not the last one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_behind_cases.bend as Bc
import ./lanes_epoch_top.bend as Et
import ./lanes_halts_arm.bend as Ar

def read.same(+a: Maybe<&2, U32>, +x: U32, +y: U32, +h: {a == Some{x} : Maybe<&2, U32>}, +g: {a == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, a, Some{y}, Equal.sym(Maybe<&2, U32>, a, Some{x}, h), g))

# the wish is not 0
def wish.not(+n: U32, +z: Me.St, +l: Tl.Long(z), +due: {L.Is(G.Due(), n, z) == True{} : Bool}, +h: L.Var(z, G.Wish(), 0)) -> Empty:
  Ar.wish(n, z, l, due, read.same(Me.At(U32, C.St.vs(z), G.Wish(), 0), Vd.D(z, G.Wish()), 0, Bc.held(z, G.Wish(), l, {==}), h))

# LEMMA
def first(l: Nat, +two: Nat, +n: U32, +z: Me.St, +lg: Tl.Long(z), +due: {L.Is(G.Due(), n, z) == True{} : Bool}, h: L.Wants(l, two, z)) -> {l == 0n : Nat}:
  match l h:
    case 0n _:
      {==}
    case 1n+(+p) Tuple{w, _}:
      Empty.absurd({1n+p == 0n : Nat}, wish.not(n, z, lg, due, w))

def Ground(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(S.Link.is(v, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))

# LEMMA
def ground(+two: Nat, +n: U32, +z: Me.St, +lg: Tl.Long(z), +due: {L.Is(G.Due(), n, z) == True{} : Bool}, h: L.Wants(0n, two, z)) -> Ground(two, C.St.bs(z)):
  match h:
    case Tuple{_, Tuple{Inl{Tuple{w, _}}, _}}:
      Empty.absurd(Ground(two, C.St.bs(z)), wish.not(n, z, lg, due, w))
    case Tuple{_, Tuple{Inr{g}, _}}:
      g

# LEMMA: with pieces, or the wish for the last stop, in the mode none
def mode(+two: Nat, +n: U32, +z: Me.St, +lg: Tl.Long(z), +due: {L.Is(G.Due(), n, z) == True{} : Bool}, h: L.Wants(0n, two, z)) -> Gc.Alt(L.Var(z, G.Mode(), G.Mode.many()), Gc.And(L.Var(z, G.Wish(), 2), L.Var(z, G.Mode(), G.Mode.none()))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Inl{m}}}}:
      Inl{m}
    case Tuple{_, Tuple{_, Tuple{_, Inr{Inl{w}}}}}:
      Empty.absurd(Gc.Alt(L.Var(z, G.Mode(), G.Mode.many()), Gc.And(L.Var(z, G.Wish(), 2), L.Var(z, G.Mode(), G.Mode.none()))), wish.not(n, z, lg, due, w))
    case Tuple{_, Tuple{_, Tuple{_, Inr{Inr{w}}}}}:
      Inr{w}

def none.not(+two: Nat, +v: Mm.Buffers, +h: S.Link.is(v, two, G.At.ground(), 0), g: Ground(two, v)) -> Empty:
  (+a, (+k, +ne)) = g
  K.ft(Empty, (%Equal.sym(U32, 0, a, read.same(S.Link(v, two, G.At.ground()), 0, a, h, k)) : {U32.is_eq(_, 0) == False{} : Bool}; ne))

def check.at(ck: Maybe<&2, Ss.Call>, g: N.Prog, +q: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +b: Nat, h: N.Check.at(g, q, cs, v, ck, b), gr: Ground(N.Prog.two(g), v)) -> Hp.Ex(Ss.Call, d => {ck == Some{d} : Maybe<&2, Ss.Call>}):
  match ck g cs h gr:
    case Some{+d} _ _ _ _:
      (d, {==})
    case None{} N.Prog{+bs, +nn, +y, +top, +two, +ms} S.Cells{_, _, _, _} h0 gr:
      Empty.absurd(Hp.Ex(Ss.Call, d => {None{} == Some{d} : Maybe<&2, Ss.Call>}), none.not(two, v, h0, gr))

# LEMMA: there is a checkpoint
def check(+ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +m: U32, h: N.Check.now(g, q, cs, v, m, ck), +gr: Ground(N.Prog.two(g), v)) -> Hp.Ex(Ss.Call, d => {ck == Some{d} : Maybe<&2, Ss.Call>}):
  (+b, (a, _)) = h
  check.at(ck, g, q, cs, v, b, a, gr)

# The number of the epoch
# -----------------------

# The word last behind Halt: 0 when the stop has pieces and the wish is not for the last one, else 1 or 2
def Ends(+x: U32) -> U32:
  Bool.pick(U32, U32.is_eq(x, 0), 4294967289, Bool.pick(U32, U32.is_eq(x, 1), 4294967291, 4294967290))

# with pieces: any last
def ends.many(+x: U32, +e: U32, +h: S.Yes(U32.is_lt(e, 4294967288)), o: Gc.Alt({x == 0 : U32}, Gc.Alt({x == 1 : U32}, {x == 2 : U32}))) -> S.Yes(U32.is_lt(U32.inc(e), Ends(x))):
  match o:
    case Inl{+q}:
      (%Equal.sym(U32, x, 0, q) : S.Yes(U32.is_lt(U32.inc(e), Ends(_))); Et.next(e, 4294967288, 4294967289, {==}, h))
    case Inr{Inl{+q}}:
      (%Equal.sym(U32, x, 1, q) : S.Yes(U32.is_lt(U32.inc(e), Ends(_))); Et.next(e, 4294967288, 4294967291, {==}, h))
    case Inr{Inr{+q}}:
      (%Equal.sym(U32, x, 2, q) : S.Yes(U32.is_lt(U32.inc(e), Ends(_))); Et.next(e, 4294967288, 4294967290, {==}, h))

# without them it is the last one of its turn, or one before it
def ends.last(+x: U32, +e: U32, +h: S.Yes(U32.is_lt(e, 4294967289)), o: Gc.Alt({x == 1 : U32}, {x == 2 : U32})) -> S.Yes(U32.is_lt(U32.inc(e), Ends(x))):
  match o:
    case Inl{+q}:
      (%Equal.sym(U32, x, 1, q) : S.Yes(U32.is_lt(U32.inc(e), Ends(_))); Et.next(e, 4294967289, 4294967291, {==}, h))
    case Inr{+q}:
      (%Equal.sym(U32, x, 2, q) : S.Yes(U32.is_lt(U32.inc(e), Ends(_))); Et.next(e, 4294967289, 4294967290, {==}, h))

# LEMMA: m: the mode before the stop, x: the word last behind it
def epoch(+m: U32, +d: Ss.Call, +x: U32, +e: U32, +h: S.Yes(U32.is_lt(e, N.Epoch.top(m, Some{d}))), o: Gc.Alt(Gc.And({m == G.Mode.many() : U32}, Gc.Alt({x == 0 : U32}, Gc.Alt({x == 1 : U32}, {x == 2 : U32}))), Gc.Alt({x == 1 : U32}, {x == 2 : U32}))) -> S.Yes(U32.is_lt(U32.inc(e), Ends(x))):
  match o:
    case Inl{Tuple{+q, r}}:
      ends.many(x, e, (%q : S.Yes(U32.is_lt(e, N.Epoch.top(_, Some{d}))); h), r)
    case Inr{r}:
      ends.last(x, e, Et.soon.if(U32.is_eq(m, G.Mode.many()), e, h), r)

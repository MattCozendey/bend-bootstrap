import Base
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/questions.bend as Q
import ../../Machine/proofs/takes.bend as Tk
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/find.bend as Fi
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/still.bend as St
import ./lanes_lane.bend as La
import ./lanes_enter_way.bend as Ew

# What Way.leaves says
# ====================
#
# The questions of Way.of of ./lanes_lane.bend, for a lane that said that it leaves: it is not the first one, its link 17 is 4, and its board says nothing or the boards give it no offer.

def Xs() -> Data:
  List<&2, U32>

def Leaves(w: La.Way) -> Bool:
  match w:
    case La.Way.leaves{}:
      True{}
    case La.Way.enters{}:
      False{}
    case La.Way.owner{}:
      False{}
    case La.Way.away{}:
      False{}
    case La.Way.ended{}:
      False{}
    case La.Way.works{}:
      False{}
    case La.Way.idle{}:
      False{}

def no.pick(b: Bool, +a: La.Way, +c: La.Way, +ha: {Leaves(a) == False{} : Bool}, +hc: {Leaves(c) == False{} : Bool}) -> {Leaves(La.Way.pick(b, a, c)) == False{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      hc

# it is the first one of the two, or the other one
def first(b: Bool, +a: La.Way, +c: La.Way, +hc: {Leaves(c) == False{} : Bool}, e: {Leaves(La.Way.pick(b, a, c)) == True{} : Bool}) -> K.P2({b == True{} : Bool}, {Leaves(a) == True{} : Bool}):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {Leaves(a) == True{} : Bool}), Equal.trans(Bool, False{}, Leaves(c), True{}, Equal.sym(Bool, Leaves(c), False{}, hc), e))

def second(b: Bool, +a: La.Way, +c: La.Way, +ha: {Leaves(a) == False{} : Bool}, e: {Leaves(La.Way.pick(b, a, c)) == True{} : Bool}) -> K.P2({b == False{} : Bool}, {Leaves(c) == True{} : Bool}):
  match b:
    case True{}:
      K.ff(K.P2({True{} == False{} : Bool}, {Leaves(c) == True{} : Bool}), Equal.trans(Bool, False{}, Leaves(a), True{}, Equal.sym(Bool, Leaves(a), False{}, ha), e))
    case False{}:
      ({==}, e)

def Shows.exp() -> Sh.Exp:
  Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29))

# what the way says
def Says(+n: U32, +x: Me.St) -> Data:
  K.P2({La.Is(G.V(G.Me()), n, x) == True{} : Bool}, K.P2({(La.Is(Shows.exp(), n, x) && La.Is(La.Given.exp(), n, x)) == False{} : Bool}, {La.Is(La.Doing.exp(4), n, x) == True{} : Bool}))

def lent.says(+n: U32, +x: Me.St, h: K.P2({La.Is(G.V(G.Me()), n, x) == True{} : Bool}, {Leaves(La.Way.lent(n, x)) == True{} : Bool})) -> Says(n, x):
  (a, b) = h
  +w = {La.Way.pick(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{}) : La.Way}
  +i = {La.Way.pick(La.Is(La.Doing.exp(1), n, x), w, La.Way.idle{}) : La.Way}
  +r = {La.Way.pick(La.Is(La.Doing.exp(4), n, x), La.Way.leaves{}, i) : La.Way}
  +ni = {no.pick(La.Is(La.Doing.exp(1), n, x), w, La.Way.idle{}, no.pick(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{}, {==}, {==}), {==}) : {Leaves(i) == False{} : Bool}}
  +q = {La.Is(Shows.exp(), n, x) && La.Is(La.Given.exp(), n, x) : Bool}
  +s = {second(q, La.Way.enters{}, r, {==}, b) : K.P2({q == False{} : Bool}, {Leaves(r) == True{} : Bool})}
  (a, (K.p2.fst({q == False{} : Bool}, {Leaves(r) == True{} : Bool}, s), K.p2.fst({La.Is(La.Doing.exp(4), n, x) == True{} : Bool}, {True{} == True{} : Bool}, first(La.Is(La.Doing.exp(4), n, x), La.Way.leaves{}, i, ni, K.p2.snd({q == False{} : Bool}, {Leaves(r) == True{} : Bool}, s)))))

# LEMMA
def says(+h: La.Here, +x: Me.St, e: {La.Way.of(h, x) == La.Way.leaves{} : La.Way}) -> Says(La.Here.n(h), x):
  +n = La.Here.n(h)
  +o = {La.Way.pick(La.Is(G.V(G.Aside()), n, x), La.Way.away{}, La.Way.owner{}) : La.Way}
  lent.says(n, x, first(La.Is(G.V(G.Me()), n, x), La.Way.lent(n, x), o, no.pick(La.Is(G.V(G.Aside()), n, x), La.Way.away{}, La.Way.owner{}, {==}, {==}), Equal.cong(La.Way, Bool, z => Leaves(z), La.Way.of(h, x), La.Way.leaves{}, e)))

# In words
# --------

# the lane is not the first one
def other(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +hm: Bt.Vars.has(vs, G.Me(), n), h: Says(n, Me.St{vs, bs})) -> {U32.is_ne(n, 0) == True{} : Bool}:
  (a, _) = h
  %Ew.value(G.V(G.Me()), n, vs, bs, n, r, hm) : {U32.is_ne(_, 0) == True{} : Bool}
  a

# d: what the lane does
def does(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +d: U32, +r: L.Room(vs), +hd: {V.Num(G.M(G.K(17)), n, vs, bs) == Some{d} : Maybe<&2, U32>}, h: Says(n, Me.St{vs, bs})) -> {d == 4 : U32}:
  (_, (_, a)) = h
  +v = St.two(Sh.Bin.eq{}, G.M(G.K(17)), G.K(4), n, vs, bs, d, 4, hd, {==})
  No.eq.of(d, 4, (%Ew.bit.ne(U32.is_eq(d, 4)) : {_ == True{} : Bool}; (%Ew.value(La.Doing.exp(4), n, vs, bs, Me.Bit(U32.is_eq(d, 4)), r, v) : {U32.is_ne(_, 0) == True{} : Bool}; a)))

def and.no(a: Bool, b: Bool, +ha: {a == True{} : Bool}, h: {a && b == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == False{} : Bool}, ha)

# w: its own board. When it says something, and the lane read the boards xs, they give it nothing
def quiet(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +two: Nat, +b: Bool, +e: U32, +w: U32, +r: L.Room(vs), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +l64: A.Yes(Nat.is_lt(l, 64n)), +kn: Bt.Knows(vs, bs, two, l, b, e), +bo: Bt.Board.read(vs, xs),
    +hw: {V.Num(G.Board(G.V(G.Me()), G.K(0)), Gr.U(l), vs, bs) == Some{w} : Maybe<&2, U32>}, +nz: {U32.is_ne(U32.and(w, 29), 0) == True{} : Bool}, h: Says(Gr.U(l), Me.St{vs, bs})) -> {X.Goes(xs, l, 0) == False{} : Bool}:
  (_, (a, _)) = h
  +n = Gr.U(l)
  +x = {Me.St{vs, bs} : Me.St}
  +p = {(%Equal.sym(U32, La.Ask(Shows.exp(), n, x), U32.and(w, 29), Ew.value(Shows.exp(), n, vs, bs, U32.and(w, 29), r, St.two(Sh.Bin.and{}, G.Board(G.V(G.Me()), G.K(0)), G.K(29), n, vs, bs, w, 29, hw, {==}))) : {U32.is_ne(_, 0) == True{} : Bool}; nz) : {La.Is(Shows.exp(), n, x) == True{} : Bool}}
  +q = {and.no(La.Is(Shows.exp(), n, x), La.Is(La.Given.exp(), n, x), p, a) : {La.Is(La.Given.exp(), n, x) == False{} : Bool}}
  +g = {(%Ew.bit.ne(Ew.Given(l, xs)) : {_ == False{} : Bool}; (%Ew.value(La.Given.exp(), n, vs, bs, Me.Bit(Ew.Given(l, xs)), r, Ew.given.is(vs, bs, l, xs, len, Q.asks()(vs, bs, two, l, b, e, xs, len, l64, kn, bo))) : {U32.is_ne(_, 0) == False{} : Bool}; q)) : {Ew.Given(l, xs) == False{} : Bool}}
  %Equal.sym(Bool, Ew.Given(l, xs), False{}, g) : {U32.is_ne(U32.or(n, 0), 0) && _ == False{} : Bool}
  K.and.f(U32.is_ne(U32.or(n, 0), 0))

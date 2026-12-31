# When a lane takes an offer
# ==========================
#
# Way.of of ./lanes_lane.bend is enters: then the lane is not the first one, its own board says something, and Goes of ../../Machine/proofs/takes_text.bend is True for the boards that it read.

import Base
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

def Xs() -> Data:
  List<&2, U32>

# What the way says
# -----------------

def Enters(w: La.Way) -> Bool:
  match w:
    case La.Way.enters{}:
      True{}
    case La.Way.owner{}:
      False{}
    case La.Way.away{}:
      False{}
    case La.Way.leaves{}:
      False{}
    case La.Way.ended{}:
      False{}
    case La.Way.works{}:
      False{}
    case La.Way.idle{}:
      False{}

def pick.no(b: Bool, +a: La.Way, +c: La.Way, +ha: {Enters(a) == False{} : Bool}, +hc: {Enters(c) == False{} : Bool}) -> {Enters(La.Way.pick(b, a, c)) == False{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.yes(b: Bool, +a: La.Way, +c: La.Way, +hc: {Enters(c) == False{} : Bool}, e: {Enters(La.Way.pick(b, a, c)) == True{} : Bool}) -> K.P2({b == True{} : Bool}, {Enters(a) == True{} : Bool}):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {Enters(a) == True{} : Bool}), Equal.trans(Bool, False{}, Enters(c), True{}, Equal.sym(Bool, Enters(c), False{}, hc), e))

# the lane is not the first one, its board says something, and the boards give it an offer
def Says(+n: U32, +x: Me.St) -> Data:
  K.P2({La.Is(G.V(G.Me()), n, x) == True{} : Bool}, K.P2({La.Is(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), n, x) == True{} : Bool}, {La.Is(La.Given.exp(), n, x) == True{} : Bool}))

def lent.says(+n: U32, +x: Me.St, h: K.P2({La.Is(G.V(G.Me()), n, x) == True{} : Bool}, {Enters(La.Way.lent(n, x)) == True{} : Bool})) -> Says(n, x):
  (a, b) = h
  +p = La.Is(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), n, x)
  +q = La.Is(La.Given.exp(), n, x)
  +w = {La.Way.pick(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{}) : La.Way}
  +i = {La.Way.pick(La.Is(La.Doing.exp(1), n, x), w, La.Way.idle{}) : La.Way}
  +r = {La.Way.pick(La.Is(La.Doing.exp(4), n, x), La.Way.leaves{}, i) : La.Way}
  +nr = {pick.no(La.Is(La.Doing.exp(4), n, x), La.Way.leaves{}, i, {==}, pick.no(La.Is(La.Doing.exp(1), n, x), w, La.Way.idle{}, pick.no(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{}, {==}, {==}), {==})) : {Enters(r) == False{} : Bool}}
  +t = {K.p2.fst({(p && q) == True{} : Bool}, {True{} == True{} : Bool}, pick.yes(p && q, La.Way.enters{}, r, nr, b)) : {(p && q) == True{} : Bool}}
  (a, (K.and.l(p, q, t), K.and.r(p, q, t)))

def says(+h: La.Here, +x: Me.St, e: {La.Way.of(h, x) == La.Way.enters{} : La.Way}) -> Says(La.Here.n(h), x):
  +n = La.Here.n(h)
  +o = {La.Way.pick(La.Is(G.V(G.Aside()), n, x), La.Way.away{}, La.Way.owner{}) : La.Way}
  lent.says(n, x, pick.yes(La.Is(G.V(G.Me()), n, x), La.Way.lent(n, x), o, pick.no(La.Is(G.V(G.Aside()), n, x), La.Way.away{}, La.Way.owner{}, {==}, {==}), Equal.cong(La.Way, Bool, z => Enters(z), La.Way.of(h, x), La.Way.enters{}, e)))

# Questions
# ---------

# Ask gives the value
def value(+e: Sh.Exp, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +a: U32, +r: L.Room(vs), h: {V.Num(e, n, vs, bs) == Some{a} : Maybe<&2, U32>}) -> {La.Ask(e, n, Me.St{vs, bs}) == a : U32}:
  %Equal.sym(Maybe<&2, U32>, V.Num(e, n, vs, bs), Some{a}, h) : {La.Asked(Maybe.bind(&2, U32, Me.St, _, z => Some{Me.St{Me.With(U32, vs, G.T(), 0, z), bs}})) == a : U32}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, G.T(), 0, a), G.T(), 0), Some{a}, L.knows([L.Known{G.T(), a}], vs, G.T(), a, r, {==}, {==})) : {Maybe.default(&2, U32, _, 0) == a : U32}
  {==}

def bit.ne(b: Bool) -> {U32.is_ne(Me.Bit(b), 0) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bits(a: Bool, b: Bool) -> {U32.and(Me.Bit(a), Me.Bit(b)) == Me.Bit(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# whether the boards give the lane l an offer
def Given(+l: Nat, +xs: Xs()) -> Bool:
  A.Free(Gr.Nth(l, xs)) && Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs))

def given.value(+f: Bool, +i: U32, +o: U32, +q: Bool, +ma: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +mc: Maybe<&2, U32>, +a: {ma == Some{Me.Bit(f)} : Maybe<&2, U32>}, +b: {mb == Some{i} : Maybe<&2, U32>}, +c: {mc == Some{o} : Maybe<&2, U32>}, +e: {U32.is_lt(i, o) == q : Bool}) ->
  {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, ma, +x => Some{Me.Bit(U32.is_ne(x, 0))}), +x => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, mb, +y => Maybe.bind(&2, U32, U32, mc, +z => Some{Me.Bit(U32.is_lt(y, z))})), +y => Some{U32.and(x, y)})) == Some{Me.Bit(f && q)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, ma, Some{Me.Bit(f)}, a) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +x => Some{Me.Bit(U32.is_ne(x, 0))}), +x => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, mb, +y => Maybe.bind(&2, U32, U32, mc, +z => Some{Me.Bit(U32.is_lt(y, z))})), +y => Some{U32.and(x, y)})) == Some{Me.Bit(f && q)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, mb, Some{i}, b) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +y => Maybe.bind(&2, U32, U32, mc, +z => Some{Me.Bit(U32.is_lt(y, z))})), +y => Some{U32.and(Me.Bit(U32.is_ne(Me.Bit(f), 0)), y)}) == Some{Me.Bit(f && q)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, mc, Some{o}, c) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +z => Some{Me.Bit(U32.is_lt(i, z))}), +y => Some{U32.and(Me.Bit(U32.is_ne(Me.Bit(f), 0)), y)}) == Some{Me.Bit(f && q)} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_ne(Me.Bit(f), 0), f, bit.ne(f)) : {Some{U32.and(Me.Bit(_), Me.Bit(U32.is_lt(i, o)))} == Some{Me.Bit(f && q)} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_lt(i, o), q, e) : {Some{U32.and(Me.Bit(f), Me.Bit(_))} == Some{Me.Bit(f && q)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Me.Bit(f), Me.Bit(q)), Me.Bit(f && q), bits(f, q))

# what Asks says of the three numbers
def Asked(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs()) -> Type:
  {Me.Exp.eval(G.Bits.mine(G.V(G.FL()), G.V(G.FH())), Gr.U(l), vs, bs) == Some{Me.Bit(A.Free(Gr.Nth(l, xs)))} : Maybe<&2, U32>} &
    {Me.Exp.eval(G.Bits.before(G.V(G.FL()), G.V(G.FH())), Gr.U(l), vs, bs) == Some{Gr.U(A.Frees(A.First(l, xs)))} : Maybe<&2, U32>} &
      {Me.Exp.eval(G.Offers.all(), Gr.U(l), vs, bs) == Some{Gr.U(A.Opens(xs))} : Maybe<&2, U32>}

def given.is(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), h: Asked(vs, bs, l, xs)) -> {V.Num(La.Given.exp(), Gr.U(l), vs, bs) == Some{Me.Bit(Given(l, xs))} : Maybe<&2, U32>}:
  (+a, (+b, +c)) = h
  +n = Gr.U(l)
  +i = A.Frees(A.First(l, xs))
  +o = A.Opens(xs)
  given.value(A.Free(Gr.Nth(l, xs)), Gr.U(i), Gr.U(o), Nat.is_lt(i, o), Me.Exp.eval(G.Bits.mine(G.V(G.FL()), G.V(G.FH())), n, vs, bs), Me.Exp.eval(G.Bits.before(G.V(G.FL()), G.V(G.FH())), n, vs, bs), Me.Exp.eval(G.Offers.all(), n, vs, bs), a, b, c,
    Fi.lt.small(i, o, Tk.small.rank(l, xs, len), Se.opens.small(xs, len)))

# LEMMA: such a lane goes to Enter
def goes(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +two: Nat, +b: Bool, +e: U32, +r: L.Room(vs), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +l64: A.Yes(Nat.is_lt(l, 64n)), +kn: Bt.Knows(vs, bs, two, l, b, e), +bo: Bt.Board.read(vs, xs), +hm: Bt.Vars.has(vs, G.Me(), Gr.U(l)), s: Says(Gr.U(l), Me.St{vs, bs})) -> {X.Goes(xs, l, 0) == True{} : Bool}:
  (a, (_, c)) = s
  +n = Gr.U(l)
  +x = {Me.St{vs, bs} : Me.St}
  +m = {(%value(G.V(G.Me()), n, vs, bs, n, r, hm) : {U32.is_ne(_, 0) == True{} : Bool}; a) : {U32.is_ne(n, 0) == True{} : Bool}}
  +g = {(%bit.ne(Given(l, xs)) : {_ == True{} : Bool}; (%value(La.Given.exp(), n, vs, bs, Me.Bit(Given(l, xs)), r, given.is(vs, bs, l, xs, len, Q.asks()(vs, bs, two, l, b, e, xs, len, l64, kn, bo))) : {U32.is_ne(_, 0) == True{} : Bool}; c)) : {Given(l, xs) == True{} : Bool}}
  %Equal.sym(U32, U32.or(n, 0), n, Hf.u32.or.zero(n)) : {U32.is_ne(_, 0) && Given(l, xs) == True{} : Bool}
  K.and.i(U32.is_ne(n, 0), Given(l, xs), m, g)

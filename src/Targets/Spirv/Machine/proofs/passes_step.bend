# How many passes of its loop a lane needs: one pass
# ==================================================
#
# What a pass leaves of the count: Need says how many passes are enough from the variables vs on, by the stage, and a pass takes one of them (pass).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./floats/numbers.bend as Fn
import ./operand.bend as O
import ./words.bend as W
import ./touched.bend as To
import ./lets.bend as L
import ./passes_code.bend as P

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vals() -> Data:
  List<&2, U32>

def Held(+vs: Vals(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def Two(+two: Nat) -> Nat:
  Nat.mul(2n, two)

# The parts of a pass
# -------------------

def Boards() -> Sh.Code:
  G.Group.slice(G.Board.pass())

def Decides() -> Sh.Code:
  G.Group.slice(G.Group.decide())

def Parks() -> Sh.Code:
  G.Group.slice(G.Park.pass())

def Turns() -> Sh.Code:
  G.Group.slice(G.Group.turn())

# the first lane walks down its stack
def Learns() -> Sh.Code:
  G.Group.slice(G.Learn.pass())

def Rests() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), Learns(), Parks(), Ma.End()}

def Late() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), Decides(), Rests(), Ma.End()}

def Early() -> Sh.Code:
  Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), Boards(), Late(), Ma.End()}

def Pass() -> Sh.Code:
  Sh.Code.if{G.V(G.Stage()), Early(), Turns(), Ma.End()}

def pass.is() -> {Pass() == G.Group.slice(G.Group.pass()) : Sh.Code}:
  {==}

# How many passes are enough
# --------------------------

# to move the words of the frames from CH on, and then e passes more
def Moves(+e: Nat, +p: Nat, +vs: Vals(), +two: Nat) -> Data:
  Either<&2, &2, Li.Le(Nat.add(e, Nat.add(2n, two)), p), Sigma<&2, &2, U32, c => K.P2(Held(vs, G.CH(), c), K.P2(Li.Le(1n+U32.to_nat(c), Two(two)),
    Sigma<&2, &2, Nat, j => K.P2(Li.Le(Two(two), Nat.add(U32.to_nat(c), Nat.mul(8n, j))), Li.Le(Nat.add(e, j), p))>))>>

# for q turns, and to park then
def Rounds(+q: Nat, +two: Nat) -> Nat:
  Nat.add(3n, Nat.add(two, q))

def Look(+p: Nat, +vs: Vals(), +two: Nat, +q: Nat) -> Data:
  Sigma<&2, &2, Nat, s => K.P2(Held(vs, G.Stage(), Gr.U(s)), K.P2(K.P2(Li.Le(1n, s), Li.Le(s, 9n)), Li.Le(Nat.add(q, Nat.add(15n, Two(two))), Nat.add(p, s))))>

def Phase3(+p: Nat, +vs: Vals(), +two: Nat, +q: Nat) -> Data:
  Either<&2, &2, K.P2(Held(vs, G.Stage(), 11), Moves(Rounds(q, two), p, vs, two)), Either<&2, &2, K.P2(Held(vs, G.Stage(), 0), Li.Le(Rounds(q, two), p)), K.P2(Held(vs, G.Stage(), 10), Moves(0n, p, vs, two))>>

def Phase(+p: Nat, +vs: Vals(), +two: Nat, +q: Nat) -> Data:
  Either<&2, &2, Look(p, vs, two, q), Phase3(p, vs, two, q)>

# the lane walks at most once: it may do so still when Late.var can be 2, and not when it is 0 or 1
def May(+vs: Vals()) -> Data:
  Yes(P.Among([0, 1, 2], Me.At(U32, vs, G.Late.var(), 0)))

def Walked(+vs: Vals()) -> Data:
  Yes(P.Among([0, 1], Me.At(U32, vs, G.Late.var(), 0)))

# the passes of a walk that take none from the count: one goes back to the first frame (J is 0 before it), and one ends the walk
def Extra(m: Maybe<&2, U32>) -> Nat:
  match m:
    case None{}:
      2n
    case Some{x}:
      Bool.pick(Nat, U32.is_eq(x, 0), 2n, 1n)

def Walk(+p: Nat, +vs: Vals(), +two: Nat, +q: Nat) -> Data:
  K.P2(Held(vs, G.Stage(), 12), K.P2(Walked(vs), Li.Le(Nat.add(Extra(Me.At(U32, vs, G.J(), 0)), Rounds(q, two)), p)))

def Need(+p: Nat, +vs: Vals(), +two: Nat) -> Data:
  K.P2(Held(vs, Ma.Two(), Gr.U(two)), Sigma<&2, &2, U32, l => K.P2(Held(vs, Ma.Left(), l),
    Either<&2, &2, K.P2(May(vs), Phase(p, vs, two, Nat.add(2n, U32.to_nat(l)))), Either<&2, &2, K.P2(Walked(vs), Phase3(p, vs, two, U32.to_nat(l))), Walk(p, vs, two, U32.to_nat(l))>>)>)

# the loop ends now, or p passes are enough
def Goes(+p: Nat, +vs: Vals(), +two: Nat) -> Data:
  Either<&2, &2, Held(vs, Ma.Run(), 0), Need(p, vs, two)>

# the same, without Late.var. y: the passes for a walk
def Later(+y: Nat, +p: Nat, +vs: Vals(), +two: Nat) -> Data:
  Either<&2, &2, Held(vs, Ma.Run(), 0), K.P2(Held(vs, Ma.Two(), Gr.U(two)), Sigma<&2, &2, U32, l => K.P2(Held(vs, Ma.Left(), l), Phase3(p, vs, two, Nat.add(y, U32.to_nat(l))))>)>

def later.may(+p: Nat, +vs: Vals(), +two: Nat, h: Later(2n, p, vs, two), m: May(vs)) -> Goes(p, vs, two):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{Tuple{ht, Tuple{+l, Tuple{hl, ph}}}}:
      Inr{(ht, (l, (hl, Inl{(m, Inr{ph})})))}

def later.walked(+p: Nat, +vs: Vals(), +two: Nat, h: Later(0n, p, vs, two), m: Walked(vs)) -> Goes(p, vs, two):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{Tuple{ht, Tuple{+l, Tuple{hl, ph}}}}:
      Inr{(ht, (l, (hl, Inr{Inl{(m, ph)}})))}

# Small steps
# -----------

def Arm(b: Bool, +a: Sh.Code, +d: Sh.Code) -> Sh.Code:
  match b:
    case True{}:
      a
    case False{}:
      d

def arm.of(b: Bool, +a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vals(), +m: Mm.Buffers, +s: Me.St, h: {L.End(Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m))) == Some{s} : Maybe<&2, Me.St>}) -> P.Ran(Arm(b, a, d), n, 0, 0, vs, m, s):
  match b:
    case True{}:
      %L.end(Me.Code.run(a, n, 0, 0, vs, m)) : {_ == Some{s} : Maybe<&2, Me.St>}
      h
    case False{}:
      %L.end(Me.Code.run(d, n, 0, 0, vs, m)) : {_ == Some{s} : Maybe<&2, Me.St>}
      h

# which way a code goes
def arm(+t: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vals(), +m: Mm.Buffers, +s: Me.St, +x: U32, +b: Bool, e: {Me.Exp.eval(t, n, vs, m) == Some{x} : Maybe<&2, U32>}, eb: {U32.is_ne(x, 0) == b : Bool}, h: P.Ran(Sh.Code.if{t, a, d, Sh.Code.end{}}, n, 0, 0, vs, m, s)) ->
  P.Ran(Arm(b, a, d), n, 0, 0, vs, m, s):
  +h1 = {(%e : {Maybe.bind(&2, U32, Me.St, _, y => L.End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)))) == Some{s} : Maybe<&2, Me.St>}; h) :
    {L.End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m))) == Some{s} : Maybe<&2, Me.St>}}
  arm.of(b, a, d, n, vs, m, s, (%eb : {L.End(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m))) == Some{s} : Maybe<&2, Me.St>}; h1))

# a test of the variable i against a number
def test(+o: Sh.Bin, +i: U32, +y: U32, +n: U32, +vs: Vals(), +m: Mm.Buffers, +x: U32, +z: U32, h: Held(vs, i, x), e: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}) -> {Me.Exp.eval(Sh.Exp.op{o, Sh.Exp.var{i}, Sh.Exp.k{y}}, n, vs, m) == Some{z} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{x}, h) : {Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(o, a, y)) == Some{z} : Maybe<&2, U32>}
  e

def held.some(+vs: Vals(), +i: U32, +x: U32, h: Held(vs, i, x)) -> Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0))):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{x}, h) : Yes(Maybe.is_some(&2, U32, _))
  {==}

def held.now(+vs: Vals(), +i: U32, +x: U32, +y: U32, h: Held(vs, i, x)) -> Held(Me.With(U32, vs, i, 0, y), i, y):
  L.with.same(vs, i, 0, y, held.some(vs, i, x, h))

def held.other(+vs: Vals(), +i: U32, +j: U32, +x: U32, +y: U32, +ne: {U32.is_eq(i, j) == False{} : Bool}, h: Held(vs, j, x)) -> Held(Me.With(U32, vs, i, 0, y), j, x):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, i, 0, y), j, 0), Me.At(U32, vs, j, 0), L.with.other(vs, i, j, 0, y, ne)) : {_ == Some{x} : Maybe<&2, U32>}
  h

# a variable that is what it was
def held.kept(+vs: Vals(), +ws: Vals(), +i: U32, +x: U32, e: {Me.At(U32, vs, i, 0) == Me.At(U32, ws, i, 0) : Maybe<&2, U32>}, h: Held(vs, i, x)) -> Held(ws, i, x):
  %e : {_ == Some{x} : Maybe<&2, U32>}
  h

def held.one(+vs: Vals(), +i: U32, +x: U32, +y: U32, h: Held(vs, i, x), g: Held(vs, i, y)) -> {x == y : U32}:
  Tp.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.At(U32, vs, i, 0), Some{y}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{x}, h), g))

def held.eq(+vs: Vals(), +i: U32, +x: U32, +y: U32, e: {x == y : U32}, h: Held(vs, i, x)) -> Held(vs, i, y):
  %e : Held(vs, i, _)
  h

# the variable 0 is Run
def held.zero(vs: Vals(), +i: U32, +x: U32, h: Held(vs, i, x)) -> Held(Me.With(U32, vs, 0, 0, 0), 0, 0):
  match vs:
    case Nil{}:
      Tp.clash(Held(Nil{}, 0, 0), Equal.cong(Maybe<&2, U32>, Bool, m => Bool.not(Maybe.is_some(&2, U32, m)), None{}, Some{x}, h))
    case Con{_, _}:
      {==}

# x is one of two numbers
def mem.two(+x: U32, +a: U32, +b: U32, c: Bool, d: Bool, +ec: {U32.is_eq(x, a) == c : Bool}, +ed: {U32.is_eq(x, b) == d : Bool}, h: Yes(Bool.or(c, Bool.or(d, False{})))) -> Either<&2, &2, {x == a : U32}, {x == b : U32}>:
  match c d:
    case True{} _:
      Inl{Us.u32.eq(x, a, ec)}
    case False{} True{}:
      Inr{Us.u32.eq(x, b, ed)}
    case False{} False{}:
      Tp.clash(Either<&2, &2, {x == a : U32}, {x == b : U32}>, Equal.sym(Bool, False{}, True{}, h))

def among.lift(+x: U32, +a: U32, +b: U32, e: Either<&2, &2, {x == a : U32}, {x == b : U32}>) -> Either<&2, &2, {Some{x} == Some{a} : Maybe<&2, U32>}, {Some{x} == Some{b} : Maybe<&2, U32>}>:
  match e:
    case Inl{p}:
      Inl{Equal.cong(U32, Maybe<&2, U32>, y => Some{y}, x, a, p)}
    case Inr{p}:
      Inr{Equal.cong(U32, Maybe<&2, U32>, y => Some{y}, x, b, p)}

def among.at(m: Maybe<&2, U32>, +a: U32, +b: U32, h: Yes(P.Among([a, b], m))) -> Either<&2, &2, {m == Some{a} : Maybe<&2, U32>}, {m == Some{b} : Maybe<&2, U32>}>:
  match m:
    case None{}:
      Tp.clash(Either<&2, &2, {None{} == Some{a} : Maybe<&2, U32>}, {None{} == Some{b} : Maybe<&2, U32>}>, Equal.sym(Bool, False{}, True{}, h))
    case Some{+x}:
      among.lift(x, a, b, mem.two(x, a, b, U32.is_eq(x, a), U32.is_eq(x, b), {==}, {==}, h))

# The board
# ---------

def Next.exp() -> Sh.Exp:
  Ma.Pick(Ma.Lt(Ma.Add(G.V(G.CH()), G.K(8)), G.V(G.J())), Ma.Add(G.V(G.Stage()), G.K(1)), G.K(9))

def Boards.last() -> Sh.Code:
  Sh.Code.set{G.Stage(), Next.exp(), Sh.Code.end{}}

def Board.vars() -> Vals():
  [G.Stage(), Ma.Two(), Ma.Left()]

def boards.last() -> {P.Rest(14n, Boards()) == Boards.last() : Sh.Code}:
  {==}

def boards.walk() -> Yes(P.Walks(14n, Boards(), Board.vars())):
  {==}

def next.pick(b: Bool, +s: Nat, +x: U32, e: {Bool.pick(U32, b, U32.add(Gr.U(s), 1), 9) == x : U32}) -> Either<&2, &2, {x == Gr.U(1n+s) : U32}, {x == 9 : U32}>:
  match b:
    case True{}:
      Inl{Equal.trans(U32, x, U32.add(Gr.U(s), 1), Gr.U(1n+s), Equal.sym(U32, U32.add(Gr.U(s), 1), x, e), Equal.trans(U32, U32.add(Gr.U(s), 1), U32.add(1, Gr.U(s)), Gr.U(1n+s), Gr.comm(Gr.U(s), 1), Gr.add.nat(1n, s)))}
    case False{}:
      Inr{Equal.sym(U32, 9, x, e)}

def next.val(+us: Vals(), +cs: Mm.Buffers, +n: U32, +s: Nat, +x: U32, +h: Held(us, G.Stage(), Gr.U(s)), p: {Me.Exp.eval(Next.exp(), n, us, cs) == Some{x} : Maybe<&2, U32>}) -> Either<&2, &2, {x == Gr.U(1n+s) : U32}, {x == 9 : U32}>:
  +t = {Ma.Add(G.V(G.Stage()), G.K(1)) : Sh.Exp}
  X.given(U32, U32, Either<&2, &2, {x == Gr.U(1n+s) : U32}, {x == 9 : U32}>, Me.Exp.eval(Ma.Lt(Ma.Add(G.V(G.CH()), G.K(8)), G.V(G.J())), n, us, cs), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(t, n, us, cs), b => Some{Me.Pick(a, b, 9)}), x, p,
    a => _ => q => next.pick(U32.is_ne(a, 0), s, x, Tp.some.inj(U32, Me.Pick(a, U32.add(Gr.U(s), 1), 9), x,
      (%test(Sh.Bin.add{}, G.Stage(), 1, n, us, cs, Gr.U(s), U32.add(Gr.U(s), 1), h, {==}) : {Maybe.bind(&2, U32, U32, _, b => Some{Me.Pick(a, b, 9)}) == Some{x} : Maybe<&2, U32>}; q))))

# what a pass that reads the board leaves
def Looked(+s: Nat, +two: Nat, +l: U32, +ws: Vals()) -> Data:
  K.P2(Held(ws, Ma.Two(), Gr.U(two)), K.P2(Held(ws, Ma.Left(), l), Sigma<&2, &2, Nat, r => K.P2(Held(ws, G.Stage(), Gr.U(r)), K.P2(Li.Le(1n+s, r), Li.Le(r, 9n)))>))

def looked.stage(+us: Vals(), +s: Nat, +x: U32, +le: Li.Le(1n+s, 9n), +h: Held(us, G.Stage(), Gr.U(s)), e: Either<&2, &2, {x == Gr.U(1n+s) : U32}, {x == 9 : U32}>) ->
  Sigma<&2, &2, Nat, r => K.P2(Held(Me.With(U32, us, G.Stage(), 0, x), G.Stage(), Gr.U(r)), K.P2(Li.Le(1n+s, r), Li.Le(r, 9n)))>:
  match e:
    case Inl{p}:
      (1n+s, (held.eq(Me.With(U32, us, G.Stage(), 0, x), G.Stage(), x, Gr.U(1n+s), p, held.now(us, G.Stage(), Gr.U(s), x, h)), (K.le.refl(1n+s), le)))
    case Inr{p}:
      (9n, (held.eq(Me.With(U32, us, G.Stage(), 0, x), G.Stage(), x, 9, p, held.now(us, G.Stage(), Gr.U(s), x, h)), (le, {==})))

def looked.at(+us: Vals(), +cs: Mm.Buffers, +n: U32, +s: Nat, +two: Nat, +l: U32, +le: Li.Le(1n+s, 9n), +hs: Held(us, G.Stage(), Gr.U(s)), +ht: Held(us, Ma.Two(), Gr.U(two)), +hl: Held(us, Ma.Left(), l), +z: Me.St, h: P.Ran(Boards.last(), n, 0, 0, us, cs, z)) -> Looked(s, two, l, C.St.vs(z)):
  X.given(U32, Me.St, Looked(s, two, l, C.St.vs(z)), Me.Exp.eval(Next.exp(), n, us, cs), x => Some{Me.St{Me.With(U32, us, G.Stage(), 0, x), cs}}, z, h,
    x => p => q => (%Tp.some.inj(Me.St, Me.St{Me.With(U32, us, G.Stage(), 0, x), cs}, z, q) : Looked(s, two, l, C.St.vs(_));
      (held.other(us, G.Stage(), Ma.Two(), Gr.U(two), x, {==}, ht), (held.other(us, G.Stage(), Ma.Left(), l, x, {==}, hl), looked.stage(us, s, x, le, hs, next.val(us, cs, n, s, x, hs, p))))))

def looked.of(+vs: Vals(), +n: U32, +s: Nat, +two: Nat, +l: U32, +le: Li.Le(1n+s, 9n), +hs: Held(vs, G.Stage(), Gr.U(s)), +ht: Held(vs, Ma.Two(), Gr.U(two)), +hl: Held(vs, Ma.Left(), l), +z: Me.St, h: P.Comes(P.Rest(14n, Boards()), n, 0, 0, Board.vars(), vs, z)) -> Looked(s, two, l, C.St.vs(z)):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{Tuple{a, Tuple{b, Tuple{c, _}}}, r}}}:
      looked.at(us, cs, n, s, two, l, le, held.kept(vs, us, G.Stage(), Gr.U(s), a, hs), held.kept(vs, us, Ma.Two(), Gr.U(two), b, ht), held.kept(vs, us, Ma.Left(), l, c, hl), z, (%boards.last() : P.Ran(_, n, 0, 0, us, cs, z); r))

def looked(+vs: Vals(), +m: Mm.Buffers, +n: U32, +s: Nat, +two: Nat, +l: U32, +le: Li.Le(1n+s, 9n), +hs: Held(vs, G.Stage(), Gr.U(s)), +ht: Held(vs, Ma.Two(), Gr.U(two)), +hl: Held(vs, Ma.Left(), l), +z: Me.St, h: P.Ran(Boards(), n, 0, 0, vs, m, z)) -> Looked(s, two, l, C.St.vs(z)):
  looked.of(vs, n, s, two, l, le, hs, ht, hl, z, P.comes(14n, Boards(), n, 0, 0, Board.vars(), vs, vs, m, z, h, boards.walk(), To.kept.all(Board.vars(), vs)))

# The choice
# ----------

def decides.stays() -> Yes(P.Stays(P.Rest(1n, Decides()), G.Stage(), [0, 11])):
  {==}

def decides.late() -> Yes(P.Stays(Decides(), G.Late.var(), [0, 1, 2])):
  {==}

def boards.late() -> Yes(To.Code.leaves(Boards(), [G.Late.var()])):
  {==}

def parks.late() -> Yes(To.Code.leaves(Parks(), [G.Late.var()])):
  {==}

def decides.leaves() -> Yes(To.Code.leaves(Decides(), [Ma.Two(), Ma.Left()])):
  {==}

def Same(+vs: Vals(), +ws: Vals()) -> Data:
  To.Kept([Ma.Two(), Ma.Left()], vs, ws)

def decided(+vs: Vals(), +m: Mm.Buffers, +n: U32, +x: U32, +hs: Held(vs, G.Stage(), x), +z: Me.St, +h: P.Ran(Decides(), n, 0, 0, vs, m, z)) -> K.P2(Same(vs, C.St.vs(z)), Either<&2, &2, Held(C.St.vs(z), G.Stage(), 0), Held(C.St.vs(z), G.Stage(), 11)>):
  +ws = Me.With(U32, vs, G.Stage(), 0, 0)
  +g = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Stage(), 0), Some{0}, held.now(vs, G.Stage(), x, 0, hs)) : Yes(P.Among([0, 11], _)); {==}) : Yes(P.Among([0, 11], Me.At(U32, ws, G.Stage(), 0)))}
  (To.kept(Decides(), n, 0, 0, [Ma.Two(), Ma.Left()], vs, vs, m, z, h, decides.leaves(), To.kept.all([Ma.Two(), Ma.Left()], vs)),
    among.at(Me.At(U32, C.St.vs(z), G.Stage(), 0), 0, 11, P.stays(P.Rest(1n, Decides()), n, 0, 0, G.Stage(), [0, 11], ws, m, z, h, decides.stays(), g)))

# A turn
# ------

def Count() -> Sh.Code:
  Sh.Code.if{G.V(Ma.Left()), Sh.Code.set{Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Sh.Code.end{}}, Sh.Code.set{Ma.Run(), G.K(0), Sh.Code.end{}}, Sh.Code.end{}}

def turns.last() -> {P.Rest(19n, Turns()) == Count() : Sh.Code}:
  {==}

def turns.walk() -> Yes(P.Walks(19n, Turns(), [Ma.Left()])):
  {==}

def turns.two() -> Yes(To.Code.leaves(Turns(), [Ma.Two()])):
  {==}

# The words of the frames
# -----------------------

def First(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case _:
      Sh.Code.end{}

def Second(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, b, _}:
      b
    case _:
      Sh.Code.end{}

def Ready() -> Sh.Code:
  First(P.Rest(2n, Parks()))

def Parked() -> Sh.Code:
  First(Ready())

def Returned() -> Sh.Code:
  Second(Ready())

def Frames() -> Sh.Exp:
  Ma.Shl(G.V(Ma.Two()), 1)

def Parks.last() -> Sh.Code:
  Sh.Code.set{G.CH(), Ma.Add(G.V(G.CH()), G.K(8)), Sh.Code.if{Ma.Ge(G.V(G.CH()), Frames()), Ready(), Sh.Code.end{}, Sh.Code.end{}}}

def parks.last() -> {P.Rest(1n, Parks()) == Parks.last() : Sh.Code}:
  {==}

def ready.is() -> {Ready() == Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(10)), Parked(), Returned(), Sh.Code.end{}} : Sh.Code}:
  {==}

def Park.vars() -> Vals():
  [G.CH(), G.Stage(), Ma.Two(), Ma.Left()]

def parks.walk() -> Yes(P.Walks(1n, Parks(), Park.vars())):
  {==}

def parked.last() -> {P.Rest(2n, Parked()) == Sh.Code.set{Ma.Run(), G.K(0), Sh.Code.end{}} : Sh.Code}:
  {==}

def parked.walk() -> Yes(P.Walks(2n, Parked(), [Ma.Left()])):
  {==}

def returned.first() -> {Returned() == Sh.Code.set{G.Stage(), G.K(0), P.Rest(1n, Returned())} : Sh.Code}:
  {==}

def returned.leaves() -> Yes(To.Code.leaves(P.Rest(1n, Returned()), Board.vars())):
  {==}

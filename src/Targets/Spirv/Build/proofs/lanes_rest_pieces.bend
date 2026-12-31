# What stays of the state: the piece of a lane before l
# =====================================================
#
# For ./lanes_rest_boards.bend. A turn of the lane l gives no other lane a space, and takes no note but its own piece. LEMMA free: the piece of a lane before l is as free as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/lanes.bend as La
import ./lanes_state.bend as S
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Ms() -> Data:
  Maybe<&2, S.Space>

def Lanes() -> Data:
  List<&2, S.Lane>

# The other lanes
# ---------------

def pick.no(b: Bool, -A: Data, +x: A, +y: A, h: No(b)) -> {Bool.pick(A, b, x, y) == y : A}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({x == y : A}, h)

def less.if(b: Bool, +k: Nat, +l: Nat, +j: Nat, +s0: S.Space, +rest: Lanes(), +less: Lanes(), +e: {Nat.is_eq(k, l) == b : Bool}, +ne: No(Nat.is_eq(l, j)), ih: {S.Spaces.of(less, j) == S.Spaces.of(rest, j) : Ms()}) ->
  {S.Spaces.of(Bool.pick(Lanes(), b, rest, Con{S.Lane{k, s0}, less}), j) == Bool.pick(Ms(), Nat.is_eq(k, j), Some{s0}, S.Spaces.of(rest, j)) : Ms()}:
  match b:
    case True{}:
      Equal.sym(Ms(), Bool.pick(Ms(), Nat.is_eq(k, j), Some{s0}, S.Spaces.of(rest, j)), S.Spaces.of(rest, j), pick.no(Nat.is_eq(k, j), Ms(), Some{s0}, S.Spaces.of(rest, j), (%Equal.sym(Nat, k, l, K.eq.nat(k, l, e)) : No(Nat.is_eq(_, j)); ne)))
    case False{}:
      Equal.cong(Ms(), Ms(), x => Bool.pick(Ms(), Nat.is_eq(k, j), Some{s0}, x), S.Spaces.of(less, j), S.Spaces.of(rest, j), ih)

def less(ss: Lanes(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(l, j))) -> {S.Spaces.of(P.Lanes.less(ss, l), j) == S.Spaces.of(ss, j) : Ms()}:
  match ss:
    case Nil{}:
      {==}
    case Con{S.Lane{+k, +s0}, +rest}:
      less.if(Nat.is_eq(k, l), k, l, j, s0, rest, P.Lanes.less(rest, l), {==}, ne, less(rest, l, j, ne))

def step.lanes(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, h: Re.Cells.step(y, l, rs, gone, cs, cs2)) -> {P.Lanes.less(N.Cells.lanes(cs), l) == P.Lanes.less(N.Cells.lanes(cs2), l) : Lanes()}:
  match cs cs2 h:
    case S.Cells{_, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{Tuple{_, e}, _}}:
      e

# LEMMA. Another lane has the space that it had
def space(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +j: Nat, +ne: No(Nat.is_eq(l, j)), h: Re.Cells.step(y, l, rs, gone, cs, cs2)) -> {S.Spaces.of(N.Cells.lanes(cs), j) == S.Spaces.of(N.Cells.lanes(cs2), j) : Ms()}:
  K.trans3(Ms(), S.Spaces.of(N.Cells.lanes(cs), j), S.Spaces.of(P.Lanes.less(N.Cells.lanes(cs), l), j), S.Spaces.of(P.Lanes.less(N.Cells.lanes(cs2), l), j), S.Spaces.of(N.Cells.lanes(cs2), j),
    Equal.sym(Ms(), S.Spaces.of(P.Lanes.less(N.Cells.lanes(cs), l), j), S.Spaces.of(N.Cells.lanes(cs), j), less(N.Cells.lanes(cs), l, j, ne)),
    Equal.cong(Lanes(), Ms(), x => S.Spaces.of(x, j), P.Lanes.less(N.Cells.lanes(cs), l), P.Lanes.less(N.Cells.lanes(cs2), l), step.lanes(y, l, rs, gone, cs, cs2, h)), less(N.Cells.lanes(cs2), l, j, ne))

# The notes
# ---------

def step.notes(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, h: Re.Cells.step(y, l, rs, gone, cs, cs2)) -> Re.All.had(N.Cells.notes(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs2), gone)):
  match cs cs2 h:
    case S.Cells{_, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, e}, _}, _}}}:
      e

def had.if(+b: Nat, +k: Nat, +a: Nat, +n: Nat, +qs: Re.Spots(), +q: Gc.Spots.has(qs, b, k), h: Gc.And({b == a : Nat}, {k == n : Nat})) -> Gc.Spots.has(qs, a, n):
  match h:
    case Tuple{e, f}:
      %e : Gc.Spots.has(qs, _, n)
      %f : Gc.Spots.has(qs, b, _)
      q

def had(ps: Re.Spots(), +qs: Re.Spots(), +a: Nat, +n: Nat, h: Re.All.had(ps, qs), g: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(qs, a, n):
  match ps h g:
    case Nil{} _ no:
      Empty.absurd(Gc.Spots.has(qs, a, n), no)
    case Con{Gc.Spot{+b, +k}, _} Tuple{+q, _} Inl{e}:
      had.if(b, k, a, n, qs, q, e)
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, r} Inr{x}:
      had(rest, qs, a, n, r, x)

def app.next(+xs: Re.Spots(), +ys: Re.Spots(), +a: Nat, +n: Nat, -A: Data, -B: Data, h: Gc.Alt(Gc.Spots.has(xs, a, n), Gc.Spots.has(ys, a, n))) -> Gc.Alt(Gc.Alt(Gc.And(A, B), Gc.Spots.has(xs, a, n)), Gc.Spots.has(ys, a, n)):
  match h:
    case Inl{e}:
      Inl{Inr{e}}
    case Inr{e}:
      Inr{e}

def app(xs: Re.Spots(), +ys: Re.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(List.append(&2, Gc.Spot, xs, ys), a, n)) -> Gc.Alt(Gc.Spots.has(xs, a, n), Gc.Spots.has(ys, a, n)):
  match xs h:
    case Nil{} h:
      Inr{h}
    case Con{Gc.Spot{_, _}, _} Inl{e}:
      Inl{Inl{e}}
    case Con{Gc.Spot{+b, +k}, +rest} Inr{r}:
      app.next(rest, ys, a, n, {b == a : Nat}, {k == n : Nat}, app(rest, ys, a, n, r))

# LEMMA. A note of before is one now, or it is what the lane takes
def note(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +a: Nat, +n: Nat, h: Re.Cells.step(y, l, rs, gone, cs, cs2), g: Gc.Spots.has(N.Cells.notes(cs), a, n)) -> Gc.Alt(Gc.Spots.has(N.Cells.notes(cs2), a, n), Gc.Spots.has(gone, a, n)):
  app(N.Cells.notes(cs2), gone, a, n, had(N.Cells.notes(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs2), gone), a, n, step.notes(y, l, rs, gone, cs, cs2, h), g))

def First(s: Gc.Spot) -> Nat:
  match s:
    case Gc.Spot{a, _}:
      a

def Second(s: Gc.Spot) -> Nat:
  match s:
    case Gc.Spot{_, n}:
      n

def have.has(xs: Re.Spots(), +a: Nat, +n: Nat, h: N.Notes.have(xs, Gc.Spot{a, n})) -> Gc.Spots.has(xs, a, n):
  match xs h:
    case Nil{} no:
      no
    case Con{Gc.Spot{+b, +k}, _} Inl{+e}:
      Inl{(Equal.cong(Gc.Spot, Nat, s => First(s), Gc.Spot{b, k}, Gc.Spot{a, n}, e), Equal.cong(Gc.Spot, Nat, s => Second(s), Gc.Spot{b, k}, Gc.Spot{a, n}, e))}
    case Con{Gc.Spot{_, _}, +rest} Inr{r}:
      Inr{have.has(rest, a, n, r)}

def has.have(xs: Re.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(xs, a, n)) -> N.Notes.have(xs, Gc.Spot{a, n}):
  match xs h:
    case Nil{} no:
      no
    case Con{Gc.Spot{+b, +k}, _} Inl{Tuple{e, f}}:
      Inl{(%e : {Gc.Spot{b, k} == Gc.Spot{_, n} : Gc.Spot}; %f : {Gc.Spot{b, k} == Gc.Spot{b, _} : Gc.Spot}; {==})}
    case Con{Gc.Spot{_, _}, +rest} Inr{r}:
      Inr{has.have(rest, a, n, r)}

# The pieces
# ----------

def self.no(n: Nat, h: Gc.Le(1n+n, n)) -> Empty:
  match n:
    case 0n:
      K.ff(Empty, h)
    case 1n+p:
      self.no(p, h)

def four(n: Nat, h: {Nat.is_lt(n, 4n) == True{} : Bool}) -> Gc.Le(1n, N.Piece.pages(U32.from_nat(n))):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+p:
      K.lt.zero(Gc.Le(1n, N.Piece.pages(U32.from_nat(4n+p))), p, h)

# a piece has a page
def some(+c: U32, h: S.Yes(U32.is_lt(c, 4))) -> Gc.Le(1n, N.Piece.pages(c)):
  %Na.from.to(c) : Gc.Le(1n, N.Piece.pages(_))
  four(U32.to_nat(c), Q.lt.nat(c, 4, h))

def Start(+i: Nat, +p: Nat, +n: Nat, +z: Nat) -> Nat:
  Nat.mul(Nat.add(p, Nat.mul(i, n)), z)

# the pieces start in their order
def start.lt(+i: Nat, +j: Nat, +p: Nat, +n: Nat, +z: Nat, +h: Gc.Le(1n+i, j), +hn: Gc.Le(1n, n), +hz: Gc.Le(1n, z)) -> Gc.Le(1n+Start(i, p, n, z), Start(j, p, n, z)):
  +a = Nat.mul(i, n)
  +b = Nat.mul(j, n)
  +e = {Li.le([a, b, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (La.slice.before(i, j, n, 0n, h, hn), Unit{}), {==}) : Gc.Le(1n+Nat.add(p, a), Nat.add(p, b))}
  Li.le([Start(i, p, n, z), Start(j, p, n, z)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (La.slice.before(Nat.add(p, a), Nat.add(p, b), z, 0n, e, hz), Unit{}), {==})

def At(+i: Nat, +p: U32, +c: U32) -> Nat:
  Start(i, U32.to_nat(p), N.Piece.pages(c), N.Page.words())

def Size(+c: U32) -> Nat:
  Nat.mul(N.Piece.pages(c), N.Page.words())

def one.not(+i: Nat, +j: Nat, +p: U32, +c: U32, +n: Nat, +h: Gc.Le(1n+i, j), +hc: S.Yes(U32.is_lt(c, 4)), g: Gc.Spots.has([N.Piece.spot(j, p, c)], At(i, p, c), n)) -> Empty:
  match g:
    case Inl{Tuple{e, _}}:
      self.no(At(i, p, c), (%e : Gc.Le(1n+At(i, p, c), _); start.lt(i, j, U32.to_nat(p), N.Piece.pages(c), N.Page.words(), h, some(c, hc), {==})))
    case Inr{no}:
      no

def same.word(+u: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, h: S.Link.is(u, two, i, x), k: S.Link.is(u, two, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(u, two, i), Some{y}, Equal.sym(Maybe<&2, U32>, S.Link(u, two, i), Some{x}, h), k))

# what the lane takes is no piece of a lane before it
def gone.not(l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +i: Nat, +p: U32, +c: U32, +n: Nat, +h: Gc.Le(2n+i, l), +hc: S.Yes(U32.is_lt(c, 4)), +hp: S.Link.is(u, N.Prog.two(g), G.At.base(), p), +hk: S.Link.is(u, N.Prog.two(g), G.At.class(), c), r: Re.Gone.right(l, g, gone, cs, u), q: Gc.Spots.has(gone, At(i, p, c), n)) -> Empty:
  match l r:
    case _ Inl{+e}:
      %e : Gc.Spots.has(_, At(i, p, c), n)
      q
    case 0n Inr{no}:
      no
    case 1n++j Inr{Tuple{+p2, Tuple{+c2, Tuple{Tuple{+a, +b}, Tuple{+e, _}}}}}:
      one.not(i, j, p, c, n, h, hc, (%same.word(u, N.Prog.two(g), G.At.base(), p2, p, a, hp) : Gc.Spots.has([N.Piece.spot(j, _, c)], At(i, p, c), n); %same.word(u, N.Prog.two(g), G.At.class(), c2, c, b, hk) : Gc.Spots.has([N.Piece.spot(j, p2, _)], At(i, p, c), n); %e : Gc.Spots.has(_, At(i, p, c), n); q))

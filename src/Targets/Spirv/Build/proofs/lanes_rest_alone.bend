# What stays of the state: only the first lane has memory
# =======================================================
#
# LEMMA alone: N.Alone.first holds after a turn, when the first lane has a space after its own turn (Ro.Alone.right), and when another lane took nothing out of the notes: then what it has is in what it had, and that was nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_rest.bend as Re
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_clear.bend as Cl

def Ls() -> Data:
  List<&2, S.Lane>

def Ms() -> Data:
  Maybe<&2, S.Space>

# what the turn gives for it
def Fits(l: Nat, +gone: Re.Spots(), +ss2: Ls()) -> Data:
  match l:
    case 0n:
      Hp.Ex(S.Space, s => {S.Spaces.of(ss2, 0n) == Some{s} : Ms()})
    case 1n+_:
      {gone == Nil{} : Re.Spots()}

def One(+ss: Ls()) -> Data:
  Hp.Ex(S.Space, s => {ss == [S.Lane{0n, s}] : Ls()})

def is_none(ss: Ls()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# The first lane
# --------------

def root.of(k: Nat, +s: S.Space, +rest: Ls(), h: {Nil{} == Bool.pick(Ls(), Nat.is_eq(k, 0n), rest, Con{S.Lane{k, s}, P.Lanes.less(rest, 0n)}) : Ls()}) -> One(Con{S.Lane{k, s}, rest}):
  match k:
    case 0n:
      (s, (%h : {Con{S.Lane{0n, s}, _} == [S.Lane{0n, s}] : Ls()}; {==}))
    case 1n++i:
      K.ft(One(Con{S.Lane{1n+i, s}, rest}), Equal.cong(Ls(), Bool, x => is_none(x), Nil{}, Con{S.Lane{1n+i, s}, P.Lanes.less(rest, 0n)}, h))

def root(ss2: Ls(), +t: S.Space, e: {S.Spaces.of(ss2, 0n) == Some{t} : Ms()}, h: {Nil{} == P.Lanes.less(ss2, 0n) : Ls()}) -> One(ss2):
  match ss2:
    case Nil{}:
      K.none.some(S.Space, One(Nil{}), t, e)
    case Con{S.Lane{+k, +s}, +rest}:
      root.of(k, s, rest, h)

# Another lane
# ------------

def less.if(b: Bool, +k: Nat, +s: S.Space, +rest: Ls(), +l: Nat, h: {Bool.pick(Ms(), b, Some{s}, S.Spaces.of(rest, l)) == None{} : Ms()}, ih: {S.Spaces.of(rest, l) == None{} : Ms()} -> {P.Lanes.less(rest, l) == rest : Ls()}) ->
  {Bool.pick(Ls(), b, rest, Con{S.Lane{k, s}, P.Lanes.less(rest, l)}) == Con{S.Lane{k, s}, rest} : Ls()}:
  match b:
    case True{}:
      K.none.some(S.Space, {rest == Con{S.Lane{k, s}, rest} : Ls()}, s, Equal.sym(Ms(), Some{s}, None{}, h))
    case False{}:
      Equal.cong(Ls(), Ls(), r => Con{S.Lane{k, s}, r}, P.Lanes.less(rest, l), rest, ih(h))

# without a space of l nothing is left out
def less.none(ss: Ls(), +l: Nat, h: {S.Spaces.of(ss, l) == None{} : Ms()}) -> {P.Lanes.less(ss, l) == ss : Ls()}:
  match ss:
    case Nil{}:
      {==}
    case Con{S.Lane{+k, +s}, +rest}:
      less.if(Nat.is_eq(k, l), k, s, rest, l, h, g => less.none(rest, l, g))

def no.space(t: S.Space, +y: Rt.Layout, h: P.Cover(List.append(&2, Gc.Spot, S.Space.spans(y, t), Nil{}), Nil{})) -> Empty:
  match t:
    case S.Space{_, _, _, _, _, _}:
      (a, _) = h
      a

def none(+ss2: Ls(), +l: Nat, +y: Rt.Layout, m: Ms(), +e: {S.Spaces.of(ss2, l) == m : Ms()}, h: P.Cover(Re.Own.spans(ss2, l, y), Nil{})) -> {S.Spaces.of(ss2, l) == None{} : Ms()}:
  match m:
    case None{}:
      e
    case Some{+t}:
      Empty.absurd({S.Spaces.of(ss2, l) == None{} : Ms()}, no.space(t, y, (%Cl.only.some(ss2, l, t, y, e) : P.Cover(_, Nil{}); h)))

def other(+ss2: Ls(), +i: Nat, +s: S.Space, +y: Rt.Layout, +e: {[S.Lane{0n, s}] == P.Lanes.less(ss2, 1n+i) : Ls()}, h: P.Cover(Re.Own.spans(ss2, 1n+i, y), Nil{})) -> One(ss2):
  (s, Equal.trans(Ls(), ss2, P.Lanes.less(ss2, 1n+i), [S.Lane{0n, s}], Equal.sym(Ls(), P.Lanes.less(ss2, 1n+i), ss2, less.none(ss2, 1n+i, none(ss2, 1n+i, y, S.Spaces.of(ss2, 1n+i), {==}, h))), Equal.sym(Ls(), [S.Lane{0n, s}], P.Lanes.less(ss2, 1n+i), e)))

def cover(+gone: Re.Spots(), +ps: Re.Spots(), +y: Rt.Layout, +i: Nat, +s: S.Space, +ss: Ls(), +e: {ss == [S.Lane{0n, s}] : Ls()}, +z: {gone == Nil{} : Re.Spots()}, h: P.Cover(ps, List.append(&2, Gc.Spot, Re.Own.spans(ss, 1n+i, y), gone))) -> P.Cover(ps, Nil{}):
  %z : P.Cover(ps, List.append(&2, Gc.Spot, Re.Own.spans([S.Lane{0n, s}], 1n+i, y), _))
  %e : P.Cover(ps, List.append(&2, Gc.Spot, Re.Own.spans(_, 1n+i, y), gone))
  h

def moved(l: Nat, +g: N.Prog, +q: Ss.Fix, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +ck: Maybe<&2, Ss.Call>, +s: S.Space, +a: {N.Cells.lanes(cs) == [S.Lane{0n, s}] : Ls()}, +e: {P.Lanes.less([S.Lane{0n, s}], l) == P.Lanes.less(N.Cells.lanes(cs2), l) : Ls()}, f: Fits(l, gone, N.Cells.lanes(cs2)),
  gr: Ro.Grows.lane(l, g, q, gone, cs, cs2, ck)) -> N.Alone.first(cs2):
  match l f gr:
    case 0n Tuple{+t, h} _:
      root(N.Cells.lanes(cs2), t, h, e)
    case 1n++i +z Tuple{_, Tuple{c, _}}:
      other(N.Cells.lanes(cs2), i, s, N.Prog.layout(g), e, cover(gone, Re.Own.spans(N.Cells.lanes(cs2), 1n+i, N.Prog.layout(g)), N.Prog.layout(g), i, s, N.Cells.lanes(cs), a, z, c))

# LEMMA
def alone(+l: Nat, +g: N.Prog, +q: Ss.Fix, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +ck: Maybe<&2, Ss.Call>, +e: {P.Lanes.less(N.Cells.lanes(cs), l) == P.Lanes.less(N.Cells.lanes(cs2), l) : Ls()}, f: Fits(l, gone, N.Cells.lanes(cs2)), gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), h: N.Alone.first(cs)) -> N.Alone.first(cs2):
  match gr h:
    case Inl{z} h:
      %z : N.Alone.first(_)
      h
    case Inr{Tuple{_, m}} Tuple{+s, +a}:
      moved(l, g, q, gone, cs, cs2, ck, s, a, (%a : {P.Lanes.less(_, l) == P.Lanes.less(N.Cells.lanes(cs2), l) : Ls()}; e), f, m)

# What a turn gives for it
# ------------------------

# in another mode than many no lane takes a piece
def fits.mode(l: Nat, +g: N.Prog, +r: U32, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +m: U32, +ne: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, +lm: S.Link.is(u, N.Prog.two(g), G.At.mode(), m), b: Re.Back.fine(l, g, rs, gone, cs, u), h: Ro.Alone.right(l, g, r, gone, cs, cs2, u)) -> Fits(l, gone, N.Cells.lanes(cs2)):
  match l b h:
    case 0n _ h:
      h
    case 1n++i Inl{e} _:
      K.ff({gone == Nil{} : Re.Spots()}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+i, 0n, e))
    case 1n+_ Inr{Inl{Tuple{_, Tuple{z, _}}}} _:
      z
    case 1n+_ Inr{Inr{k}} _:
      K.ft({gone == Nil{} : Re.Spots()}, (%Pi.same.word(u, N.Prog.two(g), G.At.mode(), m, G.Mode.many(), lm, k) : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; ne))

# nor when it reads that there are none
def fits.read(l: Nat, +g: N.Prog, +r: U32, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +z: S.Link.is(u, N.Prog.two(g), U32.add(G.At.pieces(), N.Other(r)), 0), h: Ro.Alone.right(l, g, r, gone, cs, cs2, u)) -> Fits(l, gone, N.Cells.lanes(cs2)):
  match l h:
    case 0n h:
      h
    case 1n+_ Inl{e}:
      e
    case 1n+_ Inr{Tuple{+x, Tuple{a, b}}}:
      K.ft({gone == Nil{} : Re.Spots()}, (%Pi.same.word(u, N.Prog.two(g), U32.add(G.At.pieces(), N.Other(r)), x, 0, a, z) : {U32.is_eq(_, 0) == False{} : Bool}; b))

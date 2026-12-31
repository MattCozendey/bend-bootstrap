# A call that is offered now
# ==========================
#
# l: the link with one user more of the node of the call. The call gets a number, a ticket of w, and its parent lists it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./sees.bend as Se
import ./talk_steps.bend as Ts
import ./release_run.bend as Rn
import ./row_start.bend as Rw
import ./left.bend as Gs
import ./build.bend as Nb
import ./going.bend as Go
import ./supply.bend as Su9
import ./fork_rest.bend as Fk
import ./fork_look.bend as Fo
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What one sees of a side
# -----------------------

type Face is Data:
  Face{open: L.Dict(U32), calm: Tc.CalmSide}

def face(+s: L.Side) -> Face:
  Face{L.Side.open(s), Tc.calm.side(s)}

def Same(-l: L.Link, -m: L.Link) -> Data:
  W.Sides(v => {face(L.Link.side(m, v)) == face(L.Link.side(l, v)) : Face})

def Faces(-l: L.Link, -m: L.Link, +w: L.Who, +t: U32, +c: U32) -> Data:
  W.Sides(v => {face(L.Link.side(m, v)) == Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))} : Face})

# m: the link l with the call c, that is y, and has the ticket t of w
def Born(-l: L.Link, -m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call) -> Data:
  K.P2(Fo.Grew(l, m, c, y), K.P2(Faces(l, m, w, t, c), K.P2({Gs.left(m) == Gs.left(l) : Gs.Left}, Rn.Fewer(l, m))))

# steps that change no call
def Calm(-m: L.Link, -n: L.Link) -> Data:
  K.P2({L.Link.calls(n) == L.Link.calls(m) : L.Dict(L.Call)}, K.P2(Same(m, n), K.P2({Gs.left(n) == Gs.left(m) : Gs.Left}, {L.Link.shapes(n) == L.Link.shapes(m) : L.Dict(L.Shape)})))

def same.then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  match a b:
    case W.Three{x, y, z} W.Three{p, q, r}:
      W.Three{Equal.trans(Face, face(L.Link.side(n, L.Who.one{})), face(L.Link.side(m, L.Who.one{})), face(L.Link.side(l, L.Who.one{})), p, x),
        Equal.trans(Face, face(L.Link.side(n, L.Who.two{})), face(L.Link.side(m, L.Who.two{})), face(L.Link.side(l, L.Who.two{})), q, y),
        Equal.trans(Face, face(L.Link.side(n, L.Who.out{})), face(L.Link.side(m, L.Who.out{})), face(L.Link.side(l, L.Who.out{})), r, z)}

def calm.then(-l: L.Link, -m: L.Link, -n: L.Link, a: Calm(l, m), b: Calm(m, n)) -> Calm(l, n):
  match a b:
    case Tuple{a1, Tuple{a2, Tuple{a3, a4}}} Tuple{b1, Tuple{b2, Tuple{b3, b4}}}:
      Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(n), L.Link.calls(m), L.Link.calls(l), b1, a1), Tuple{same.then(l, m, n, a2, b2),
        Tuple{Equal.trans(Gs.Left, Gs.left(n), Gs.left(m), Gs.left(l), b3, a3), Equal.trans(L.Dict(L.Shape), L.Link.shapes(n), L.Link.shapes(m), L.Link.shapes(l), b4, a4)}}}

def faces.then(-l: L.Link, -m: L.Link, -n: L.Link, -w: L.Who, -t: U32, -c: U32, a: Faces(l, m, w, t, c), b: Same(m, n)) -> Faces(l, n, w, t, c):
  match a b:
    case W.Three{x, y, z} W.Three{p, q, r}:
      W.Three{Equal.trans(Face, face(L.Link.side(n, L.Who.one{})), face(L.Link.side(m, L.Who.one{})), Face{Fo.opens(L.Who.is_same(w, L.Who.one{}), L.Side.open(L.Link.side(l, L.Who.one{})), t, c), Tc.calm.side(L.Link.side(l, L.Who.one{}))}, p, x), Equal.trans(Face, face(L.Link.side(n, L.Who.two{})), face(L.Link.side(m, L.Who.two{})), Face{Fo.opens(L.Who.is_same(w, L.Who.two{}), L.Side.open(L.Link.side(l, L.Who.two{})), t, c), Tc.calm.side(L.Link.side(l, L.Who.two{}))}, q, y), Equal.trans(Face, face(L.Link.side(n, L.Who.out{})), face(L.Link.side(m, L.Who.out{})), Face{Fo.opens(L.Who.is_same(w, L.Who.out{}), L.Side.open(L.Link.side(l, L.Who.out{})), t, c), Tc.calm.side(L.Link.side(l, L.Who.out{}))}, r, z)}

type Gr is Data:
  Gr{l: L.Link, m: L.Link, n: L.Link, c: U32, y: L.Call}

def gr.know(q: Gr) -> Data:
  match q:
    case Gr{l, m, n, +c, +y}:
      K.P2(Fo.Grew(l, m, c, y), {L.Link.calls(n) == L.Link.calls(m) : L.Dict(L.Call)})

def gr.goal(q: Gr, +j: U32) -> Data:
  match q:
    case Gr{l, _, n, +c, +y}:
      {Fo.look(n, j) == Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(y), Fo.look(l, j)) : Maybe<&2, L.Call>}

def gr.each(+q: Gr, +h: gr.know(q), +j: U32) -> gr.goal(q, j):
  match q h:
    case Gr{+l, +m, +n, +c, +y} Tuple{+a, +e}:
      Equal.trans(Maybe<&2, L.Call>, Fo.look(n, j), Fo.look(m, j), Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(y), Fo.look(l, j)), Tc.ask.to(L.Call, m, n, j, Fo.bare, e), Ev.out(i => {Fo.look(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Fo.bare(y), Fo.look(l, i)) : Maybe<&2, L.Call>}, a, j))

# LAW: a step that changes no call
def born.calm(+l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, a: Born(l, m, w, t, c, y), b: Calm(m, n)) -> Born(l, n, w, t, c, y):
  match a b:
    case Tuple{+a1, Tuple{a2, Tuple{a3, +a4}}} Tuple{+b1, Tuple{b2, Tuple{b3, +b4}}}:
      Tuple{Ev.in(~Gr, ~gr.know, ~gr.goal, ~gr.each, Gr{l, m, n, c, y}, Tuple{a1, b1}), Tuple{faces.then(l, m, n, w, t, c, a2, b2), Tuple{Equal.trans(Gs.Left, Gs.left(n), Gs.left(m), Gs.left(l), b3, a3), Rn.fewer.then(l, m, n, a4, Rn.fewer.eq(m, n, b4))}}}

# the new call itself changes
type Gr2 is Data:
  Gr2{q: Gr, z: L.Call}

def pt.of(q: Gr2) -> Data:
  match q:
    case Gr2{Gr{l, m, _, +c, +y}, _}:
      Fo.Grew(l, m, c, y)

def pt.goal(q: Gr2, +j: U32) -> Data:
  match q:
    case Gr2{Gr{l, m, _, +c, _}, +z}:
      {Fo.look(L.Link.put(m, c, z), j) == Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(z), Fo.look(l, j)) : Maybe<&2, L.Call>}

def pick.pick(b: Bool, -a: Maybe<&2, L.Call>, -u: Maybe<&2, L.Call>, -v: Maybe<&2, L.Call>) -> {Tb.pick(L.Call, b, a, Tb.pick(L.Call, b, u, v)) == Tb.pick(L.Call, b, a, v) : Maybe<&2, L.Call>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pt.each(+q: Gr2, +h: pt.of(q), +j: U32) -> pt.goal(q, j):
  match q:
    case Gr2{Gr{+l, +m, _, +c, +y}, +z}:
      Equal.trans(Maybe<&2, L.Call>, Fo.look(L.Link.put(m, c, z), j), Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(z), Fo.look(m, j)), Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(z), Fo.look(l, j)), Tc.ask.put(L.Call, m, c, z, j, Fo.bare),
        (%Equal.sym(Maybe<&2, L.Call>, Fo.look(m, j), Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(y), Fo.look(l, j)), Ev.out(i => {Fo.look(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Fo.bare(y), Fo.look(l, i)) : Maybe<&2, L.Call>}, h, j)) : {Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(z), _) == Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(z), Fo.look(l, j)) : Maybe<&2, L.Call>};
          pick.pick(U32.is_eq(c, j), Fo.bare(z), Fo.bare(y), Fo.look(l, j))))

def put.same(l: L.Link, -c: U32, -y: L.Call) -> Same(l, L.Link.put(l, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      W.Three{{==}, {==}, {==}}

def born.put(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, +z: L.Call, a: Born(l, m, w, t, c, y)) -> Born(l, L.Link.put(m, c, z), w, t, c, z):
  match a:
    case Tuple{+a1, Tuple{a2, Tuple{a3, +a4}}}:
      Tuple{Ev.in(~Gr2, ~pt.of, ~pt.goal, ~pt.each, Gr2{Gr{l, m, m, c, y}, z}, a1), Tuple{faces.then(l, m, L.Link.put(m, c, z), w, t, c, a2, put.same(m, c, z)),
        Tuple{Equal.trans(Gs.Left, Gs.left(L.Link.put(m, c, z)), Gs.left(m), Gs.left(l), Gs.put(m, c, z, L.Who.one{}), a3), Rn.fewer.then(l, m, L.Link.put(m, c, z), a4, Rn.fewer.eq(m, L.Link.put(m, c, z), At.put.shapes(m, c, z)))}}}

# The steps
# ---------

def open.face(s: L.Side, -o: L.Dict(U32)) -> {face(L.Side.with_open(s, o)) == Face{o, Tc.calm.side(s)} : Face}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def face.if(b: Bool, +l: L.Link, +s0: L.Supply, +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +v: L.Who, +e: {L.Who.is_same(w, v) == b : Bool}) -> {face(L.Link.side(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), v)) == Face{Fo.opens(b, L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))} : Face}:
  match b:
    case True{}:
      %Se.who.is(w, v, e) : {face(L.Link.side(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), _)) == Face{Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, _)), t, c), Tc.calm.side(L.Link.side(l, _))} : Face}
      %Equal.sym(L.Side, L.Link.side(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), w), L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)), Rw.side.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)))) : {face(_) == Face{Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c), Tc.calm.side(L.Link.side(l, w))} : Face}
      %Equal.sym(L.Side, L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), L.Link.side(l, w), Nb.born.side(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, w)) : {face(L.Side.with_open(_, Tr.Tree.add(~U32, L.Side.open(_), t, c))) == Face{Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c), Tc.calm.side(L.Link.side(l, w))} : Face}
      open.face(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))
    case False{}:
      %Equal.sym(L.Side, L.Link.side(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), v), L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), v), Ts.set.other(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, v, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)), e)) : {face(_) == face(L.Link.side(l, v)) : Face}
      Equal.cong(L.Side, Face, z => face(z), L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), v), L.Link.side(l, v), Nb.born.side(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, v))

def face.at(+l: L.Link, +s0: L.Supply, +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +v: L.Who) -> {face(L.Link.side(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), v)) == Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))} : Face}:
  %Equal.sym(L.Side, L.Link.side(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), v), L.Link.side(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), v), Nb.part.side(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c, v)) : {face(_) == Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))} : Face}
  face.if(L.Who.is_same(w, v), l, s0, c, node, w, t, under, root, v, {==})

def part.bare(x: L.Call, -c: U32) -> {Fo.bare(Nb.part.f(c, x)) == Fo.bare(x) : Maybe<&2, L.Call>}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def part.look(m: Maybe<&2, U32>, +l: L.Link, +c: U32, +j: U32) -> {Fo.look(L.Link.part(l, m, c), j) == Fo.look(l, j) : Maybe<&2, L.Call>}:
  match m:
    case Some{+k}:
      Tc.ask.edit.at(L.Call, I.call(l, k), l, k, x => Nb.part.f(c, x), j, Fo.bare, {==}, +x => part.bare(x, c))
    case None{}:
      {==}

type Bn is Data:
  Bn{l: L.Link, s0: L.Supply, c: U32, node: U32, w: L.Who, t: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>}

def bn.goal(q: Bn, +j: U32) -> Data:
  match q:
    case Bn{+l, +s0, +c, +node, +w, +t, +under, +root}:
      {Fo.look(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), j) == Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Fo.look(l, j)) : Maybe<&2, L.Call>}

def bn.each(+q: Bn, +h: Unit, +j: U32) -> bn.goal(q, j):
  match q:
    case Bn{+l, +s0, +c, +node, +w, +t, +under, +root}:
      Equal.trans(Maybe<&2, L.Call>, Fo.look(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), j), Fo.look(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), j), Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Fo.look(l, j)),
        Equal.trans(Maybe<&2, L.Call>, Fo.look(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), j), Fo.look(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), j), Fo.look(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), j), part.look(under, L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), c, j), Tc.ask.to(L.Call, Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), j, Fo.bare, At.set.calls(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))))),
        (%Equal.sym(L.Dict(L.Call), L.Link.calls(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), Tr.Tree.add(~L.Call, L.Link.calls(l), c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Nb.born.calls(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})) : {I.by(L.Call, L.Call, Tr.Tree.get(~L.Call, _, j), Fo.bare) == Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Fo.look(l, j)) : Maybe<&2, L.Call>};
          %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), j), Tb.pick(L.Call, U32.is_eq(c, j), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}}, I.call(l, j)), Tb.dict.add(~L.Call, L.Link.calls(l), c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, j)) : {I.by(L.Call, L.Call, _, Fo.bare) == Tb.pick(L.Call, U32.is_eq(c, j), Fo.bare(L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Fo.look(l, j)) : Maybe<&2, L.Call>};
          Fo.pick.by(L.Call, U32.is_eq(c, j), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}}, I.call(l, j), Fo.bare)))

def open.old(s: L.Side, -o: L.Dict(U32)) -> {Gs.old(L.Side.with_open(s, o)) == Gs.old(s) : Gs.Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def born.left(l: L.Link, -s0: L.Supply, -c: U32, -y: L.Call) -> {Gs.left(Nb.born(l, s0, c, y)) == Gs.left(l) : Gs.Left}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def part.left(m: Maybe<&2, U32>, +l: L.Link, +c: U32) -> {Gs.left(L.Link.part(l, m, c)) == Gs.left(l) : Gs.Left}:
  match m:
    case Some{+k}:
      Gs.edit(l, k, x => Nb.part.f(c, x), L.Who.one{})
    case None{}:
      {==}

def born.shapes(+l: L.Link, +s0: L.Supply, +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>) -> {L.Link.shapes(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  Equal.trans(L.Dict(L.Shape), L.Link.shapes(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c)), L.Link.shapes(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)))), L.Link.shapes(l), Nb.part.shapes(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), Equal.trans(L.Dict(L.Shape), L.Link.shapes(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)))), L.Link.shapes(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), L.Link.shapes(l), At.set.shapes(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), Nb.born.shapes(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})))

# LAW: the call is there
def born(+l: L.Link, +s0: L.Supply, +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>) -> Born(l, L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}):
  Tuple{Ev.in(~Bn, ~q => Unit, ~bn.goal, ~bn.each, Bn{l, s0, c, node, w, t, under, root}, Unit{}), Tuple{W.Three{face.at(l, s0, c, node, w, t, under, root, L.Who.one{}), face.at(l, s0, c, node, w, t, under, root, L.Who.two{}), face.at(l, s0, c, node, w, t, under, root, L.Who.out{})},
    Tuple{Equal.trans(Gs.Left, Gs.left(L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c)), Gs.left(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)))), Gs.left(l), part.left(under, L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), c), Equal.trans(Gs.Left, Gs.left(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)))), Gs.left(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), Gs.left(l), Gs.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c)), L.Who.one{}, open.old(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), born.left(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}))),
      Rn.fewer.eq(l, L.Link.part(L.Link.set(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, L.Side.with_open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(Nb.born(l, s0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w)), t, c))), under, c), born.shapes(l, s0, c, node, w, t, under, root))}}}

# The counts
# ----------

def rest(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hc: {I.call(l, L.Supply.next(Re.spare(Re.seen(l)))) == None{} : Maybe<&2, L.Call>}, +ne: Su9.Fa(L.Supply.is_full(Re.spare(Re.seen(l)))), hp: Fk.Parent(under, L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), L.Supply.next(Re.spare(Re.seen(l)))), f: Go.Going(l, d, g, h, Nil{}, [node])) ->
  Rs.Rest(L.Link.part(L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), under, L.Supply.next(Re.spare(Re.seen(l)))), Re.Held{h, Nil{}}, 0n, 0n):
  match f:
    case Tuple{_, Tuple{+c, fr}}:
      Fk.rest.part(under, L.Link.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l)))), L.Supply.next(Re.spare(Re.seen(l))), Re.Held{h, Nil{}}, hp, Fk.rest.open(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, L.Supply.next(Re.spare(Re.seen(l))), Re.Held{h, Nil{}}, I.one_if(Maybe.is_some(&2, U32, under)), 0n, Fk.rest.born(l, h, node, w, t, under, root, hc, ne, c, fr)))

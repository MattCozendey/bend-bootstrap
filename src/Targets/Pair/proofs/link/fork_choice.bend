# The choice of the side that gets a call
# =======================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./sees.bend as Se
import ./release_run.bend as Rn
import ./row_start.bend as Rw
import ./left.bend as Gs
import ./alike.bend as Al
import ./look.bend as Lo
import ./build.bend as Nb
import ./relabel.bend as Rb
import ./fork_look.bend as Fo
import ./fork_born.bend as Fb
import ./fork_end.bend as Fe
import ./add_near.bend as Ar
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays as it was before the call
# ------------------------------------

def Face.wait(f: Fb.Face) -> L.Wait:
  match f:
    case Fb.Face{_, Tc.CalmSide{_, _, a, _, _, _, _, _}}:
      a

def Face.dead(f: Fb.Face) -> Bool:
  match f:
    case Fb.Face{_, Tc.CalmSide{_, _, _, _, _, _, _, a}}:
      a

def Face.runs(f: Fb.Face) -> Bool:
  match f:
    case Fb.Face{_, Tc.CalmSide{_, _, _, _, _, _, a, _}}:
      a

def Face.user(f: Fb.Face) -> Maybe<&2, Ro.Say<L.Body>>:
  match f:
    case Fb.Face{_, Tc.CalmSide{_, _, _, _, _, a, _, _}}:
      a

def wait.is(s: L.Side, -o: L.Dict(U32)) -> {Face.wait(Fb.Face{o, Tc.calm.side(s)}) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dead.is(s: L.Side, -o: L.Dict(U32)) -> {Face.dead(Fb.Face{o, Tc.calm.side(s)}) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.is(s: L.Side, -o: L.Dict(U32)) -> {Face.runs(Fb.Face{o, Tc.calm.side(s)}) == L.Side.runs(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.is(s: L.Side, -o: L.Dict(U32)) -> {Face.user(Fb.Face{o, Tc.calm.side(s)}) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def faces(-l: L.Link, -m: L.Link, -w: L.Who, -t: U32, -c: U32, -y: L.Call, b: Fb.Born(l, m, w, t, c, y), v: L.Who) -> {Fb.face(L.Link.side(m, v)) == Fb.Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))} : Fb.Face}:
  match b:
    case Tuple{_, Tuple{a, _}}:
      Ge.side(v2 => {Fb.face(L.Link.side(m, v2)) == Fb.Face{Fo.opens(L.Who.is_same(w, v2), L.Side.open(L.Link.side(l, v2)), t, c), Tc.calm.side(L.Link.side(l, v2))} : Fb.Face}, a, v)

def grew(-l: L.Link, -m: L.Link, -w: L.Who, -t: U32, -c: U32, -y: L.Call, b: Fb.Born(l, m, w, t, c, y)) -> Fo.Grew(l, m, c, y):
  match b:
    case Tuple{a, _}:
      a

def left(-l: L.Link, -m: L.Link, -w: L.Who, -t: U32, -c: U32, -y: L.Call, b: Fb.Born(l, m, w, t, c, y)) -> {Gs.left(m) == Gs.left(l) : Gs.Left}:
  match b:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def wait.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, b: Fb.Born(l, m, w, t, c, y), +v: L.Who) -> {L.Side.wait(L.Link.side(m, v)) == L.Side.wait(L.Link.side(l, v)) : L.Wait}:
  %wait.is(L.Link.side(m, v), L.Side.open(L.Link.side(m, v))) : {_ == L.Side.wait(L.Link.side(l, v)) : L.Wait}
  %wait.is(L.Link.side(l, v), Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)) : {Face.wait(Fb.face(L.Link.side(m, v))) == _ : L.Wait}
  Equal.cong(Fb.Face, L.Wait, z => Face.wait(z), Fb.face(L.Link.side(m, v)), Fb.Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))}, faces(l, m, w, t, c, y, b, v))

def dead.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, b: Fb.Born(l, m, w, t, c, y), +v: L.Who) -> {I.s.dead(m, v) == I.s.dead(l, v) : Bool}:
  %dead.is(L.Link.side(m, v), L.Side.open(L.Link.side(m, v))) : {_ == I.s.dead(l, v) : Bool}
  %dead.is(L.Link.side(l, v), Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)) : {Face.dead(Fb.face(L.Link.side(m, v))) == _ : Bool}
  Equal.cong(Fb.Face, Bool, z => Face.dead(z), Fb.face(L.Link.side(m, v)), Fb.Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))}, faces(l, m, w, t, c, y, b, v))

def runs.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, b: Fb.Born(l, m, w, t, c, y), +v: L.Who) -> {I.s.runs(m, v) == I.s.runs(l, v) : Bool}:
  %runs.is(L.Link.side(m, v), L.Side.open(L.Link.side(m, v))) : {_ == I.s.runs(l, v) : Bool}
  %runs.is(L.Link.side(l, v), Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)) : {Face.runs(Fb.face(L.Link.side(m, v))) == _ : Bool}
  Equal.cong(Fb.Face, Bool, z => Face.runs(z), Fb.face(L.Link.side(m, v)), Fb.Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))}, faces(l, m, w, t, c, y, b, v))

def Left.main(x: Gs.Left) -> Bool:
  match x:
    case Gs.Left{a, _, _, _, _, _}:
      a

def main.is(l: L.Link) -> {Left.main(Gs.left(l)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def main.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, b: Fb.Born(l, m, w, t, c, y)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %main.is(m) : {_ == L.Link.main(l) : Bool}
  %main.is(l) : {Left.main(Gs.left(m)) == _ : Bool}
  Equal.cong(Gs.Left, Bool, z => Left.main(z), Gs.left(m), Gs.left(l), left(l, m, w, t, c, y, b))

def there.ask(m: Maybe<&2, L.Call>, -p: L.Call -> Bool) -> {I.there(L.Call, m, p) == Maybe.default(&2, Bool, I.by(L.Call, Bool, m, x => Some{p(x)}), False{}) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# an old call that is not stopped
def stops.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, b: Fb.Born(l, m, w, t, c, y), +j: U32, hn: Fo.New(l, c), hp: So(I.c.has(l, j))) -> {I.c.stops(m, j) == I.c.stops(l, j) : Bool}:
  %Equal.sym(Bool, I.c.stops(m, j), Maybe.default(&2, Bool, Tc.ask(Bool, m, j, x => Some{I.Runs.stops(L.Call.runs(x))}), False{}), there.ask(I.call(m, j), x => I.Runs.stops(L.Call.runs(x)))) : {_ == I.c.stops(l, j) : Bool}
  %Equal.sym(Bool, I.c.stops(l, j), Maybe.default(&2, Bool, Tc.ask(Bool, l, j, x => Some{I.Runs.stops(L.Call.runs(x))}), False{}), there.ask(I.call(l, j), x => I.Runs.stops(L.Call.runs(x)))) : {Maybe.default(&2, Bool, Tc.ask(Bool, m, j, x => Some{I.Runs.stops(L.Call.runs(x))}), False{}) == _ : Bool}
  Equal.cong(Maybe<&2, Bool>, Bool, z => Maybe.default(&2, Bool, z, False{}), Tc.ask(Bool, m, j, x => Some{I.Runs.stops(L.Call.runs(x))}), Tc.ask(Bool, l, j, x => Some{I.Runs.stops(L.Call.runs(x))}), Fo.ask.old(Bool, l, m, c, y, j, x => Some{I.Runs.stops(L.Call.runs(x))}, grew(l, m, w, t, c, y, b), hn, hp, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}))

# What is known before the call
# -----------------------------

def Ups(-l: L.Link, +under: Maybe<&2, U32>) -> Data:
  Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j) && Bool.not(I.c.stops(l, j)))))

def Known(+l: L.Link, +w: L.Who, +c: U32) -> Data:
  K.P2(Fo.New(l, c), K.P2(So(Bool.not(I.s.named(l, w, c))), So(Bool.not(I.s.dead(l, L.Who.out{})))))

type Up is Data:
  Up{l: L.Link, m: L.Link, w: L.Who, t: U32, c: U32, y: L.Call, under: Maybe<&2, U32>}

def up.know(q: Up) -> Data:
  match q:
    case Up{+l, m, +w, +t, +c, +y, +under}:
      K.P2(Fb.Born(l, m, w, t, c, y), K.P2(Fo.New(l, c), Ups(l, under)))

def up.goal(q: Up, +j: U32) -> Data:
  match q:
    case Up{_, m, _, _, _, _, under}:
      So(Tt.so(I.is_at(under, j), Bool.not(I.c.stops(m, j))))

def up.each(+q: Up, +h: up.know(q), +j: U32) -> up.goal(q, j):
  match q h:
    case Up{+l, +m, +w, +t, +c, +y, +under} Tuple{+b, Tuple{+hn, +a}}:
      Rb.so.map(I.is_at(under, j), I.c.has(l, j) && Bool.not(I.c.stops(l, j)), Bool.not(I.c.stops(m, j)), Ev.out(i => So(Tt.so(I.is_at(under, i), I.c.has(l, i) && Bool.not(I.c.stops(l, i)))), a, j), _ => +i =>
        (%Equal.sym(Bool, I.c.stops(m, j), I.c.stops(l, j), stops.eq(l, m, w, t, c, y, b, j, hn, Se.and.l(I.c.has(l, j), Bool.not(I.c.stops(l, j)), i))) : So(Bool.not(_)); Se.and.r(I.c.has(l, j), Bool.not(I.c.stops(l, j)), i)))

def ups(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, b: Fb.Born(l, m, w, t, c, y), hn: Fo.New(l, c), +under: Maybe<&2, U32>, a: Ups(l, under)) -> Ev.Every(j => So(Tt.so(I.is_at(under, j), Bool.not(I.c.stops(m, j))))):
  Ev.in(~Up, ~up.know, ~up.goal, ~up.each, Up{l, m, w, t, c, y, under}, Tuple{b, Tuple{hn, a}})

# A step that changes no call
# ---------------------------

def mid.born(-l: L.Link, -m: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), -c: U32, -node: U32, -w: L.Who, -t: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -parts: L.Marks(), -away: L.Marks(), x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fb.Born(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}):
  match x:
    case Tuple{_, Tuple{_, Tuple{_, b}}}:
      b

def calm.calls(-m: L.Link, -n: L.Link, a: Fb.Calm(m, n)) -> {L.Link.calls(n) == L.Link.calls(m) : L.Dict(L.Call)}:
  match a:
    case Tuple{e, _}:
      e

def mid.to(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +n: L.Link, +a: Fb.Calm(m, n), s: W.Spots(y => I.Local(m, d, g, I.X{[c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)) -> W.Spots(y => I.Local(n, d, g, I.X{[c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), r: Rs.Rest(m, Re.Held{h, Nil{}}, 0n, 0n) -> Rs.Rest(n, Re.Held{h, Nil{}}, 0n, 0n), x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.Mid(l, n, d, g, h, c, node, w, t, under, root, parts, away):
  match x:
    case Tuple{x1, Tuple{x2, Tuple{x3, x4}}}:
      Tuple{s(x1), Tuple{r(x2), Tuple{St.call.to(m, n, c, Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}}, calm.calls(m, n, a), x3), Fb.born.calm(l, m, n, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, x4, a)}}}

# the list of the choices gets shorter
def placed(l: L.Link, pl: List<&2, L.Who>) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, _, ask, asked, loose, gone}:
      L.Link{main, cap, slots, names, shapes, calls, one, two, out, pl, ask, asked, loose, gone}

def placed.calls(l: L.Link, -pl: List<&2, L.Who>) -> {L.Link.calls(placed(l, pl)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def placed.shapes(l: L.Link, -pl: List<&2, L.Who>) -> {L.Link.shapes(placed(l, pl)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def placed.seen(l: L.Link, -pl: List<&2, L.Who>) -> {Re.seen(placed(l, pl)) == Re.seen(l) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def placed.main(l: L.Link, -pl: List<&2, L.Who>) -> {L.Link.main(placed(l, pl)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def placed.sides(l: L.Link, -pl: List<&2, L.Who>) -> Lo.Same.sides(l, placed(l, pl)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      W.Three{{==}, {==}, {==}}

def placed.same(l: L.Link, -pl: List<&2, L.Who>) -> Fb.Same(l, placed(l, pl)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      W.Three{{==}, {==}, {==}}

def placed.left(l: L.Link, -pl: List<&2, L.Who>) -> {Gs.left(placed(l, pl)) == Gs.left(l) : Gs.Left}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def placed.fitted(l: L.Link, -pl: List<&2, L.Who>, h: Rs.Fitted(l)) -> Rs.Fitted(placed(l, pl)):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} W.Three{a, b, c}:
      W.Three{a, b, c}

def placed.rest(+l: L.Link, +pl: List<&2, L.Who>, +h: Re.Held, r: Rs.Rest(l, h, 0n, 0n)) -> Rs.Rest(placed(l, pl), h, 0n, 0n):
  match r:
    case Tuple{a, b}:
      Rs.rest.keep(l, placed(l, pl), h, 0n, 0n, placed.seen(l, pl), placed.calls(l, pl), placed.fitted(l, pl, b), a)

def placed.mid(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +pl: List<&2, L.Who>, x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.Mid(l, placed(m, pl), d, g, h, c, node, w, t, under, root, parts, away):
  mid.to(l, m, d, g, h, c, node, w, t, under, root, parts, away, placed(m, pl), Tuple{placed.calls(m, pl), Tuple{placed.same(m, pl), Tuple{placed.left(m, pl), placed.shapes(m, pl)}}},
    s => Al.alike(m, d, g, placed(m, pl), [c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, s, Tuple{placed.main(m, pl), Tuple{placed.calls(m, pl), Tuple{placed.sides(m, pl), Tuple{Rn.nodes.eq(m, placed(m, pl), placed.shapes(m, pl)), Rn.kids.eq(m, placed(m, pl), placed.shapes(m, pl))}}}}),
    r => placed.rest(m, pl, Re.Held{h, Nil{}}, r), x)

# who offered it hears when the other role has it
def near.fits(s: L.Side, -t: L.Marks(), h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_near(s, t)):
  Rs.fit.near(s, t, h)

def near.mid(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.Mid(l, L.Link.set(m, w, L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c))), d, g, h, c, node, w, t, under, root, parts, away):
  mid.to(l, m, d, g, h, c, node, w, t, under, root, parts, away, L.Link.set(m, w, L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c))), Fe.near.calm(m, w, L.Marks.add(L.Side.near(L.Link.side(m, w)), c)), s => Ar.add_near(m, d, g, w, c, [c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, s),
    r => Fe.rest.side(m, w, L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c)), Re.Held{h, Nil{}}, Re.far.kept(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c)), z => near.fits(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c), z), r), x)

def nears.mid(b: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.Mid(l, L.Link.nears(b, m, w, c), d, g, h, c, node, w, t, under, root, parts, away):
  match b:
    case True{}:
      near.mid(l, m, d, g, h, c, node, w, t, under, root, parts, away, x)
    case False{}:
      x

def near.is(+m: L.Link, +w: L.Who, +c: U32) -> So(I.s.near(L.Link.set(m, w, L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c))), w, c)):
  %Equal.sym(L.Side, L.Link.side(L.Link.set(m, w, L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c))), w), L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c)), Rw.side.set(m, w, L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c)))) : So(L.Dict.has(~Unit, L.Side.near(_), c))
  %Equal.sym(Bool, L.Dict.has(~Unit, L.Side.near(L.Side.with_near(L.Link.side(m, w), L.Marks.add(L.Side.near(L.Link.side(m, w)), c))), c), Tt.pick(U32.is_eq(c, c), True{}, L.Dict.has(~Unit, L.Side.near(L.Link.side(m, w)), c)), Nb.near.in(L.Link.side(m, w), c, c)) : So(_)
  %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(Tt.pick(_, True{}, L.Dict.has(~Unit, L.Side.near(L.Link.side(m, w)), c)))
  {==}

# A helper that lives
# -------------------

# what a helper w2 is in m, it is in each link of the same call
def helper(w2: L.Who, +l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, +b: Fb.Born(l, m, w, t, c, y), +e: Fb.Born(l, n, w, t, c, y), h: So(L.Link.is_helper(m, w2))) -> K.P2(So(Bool.not(I.s.dead(n, w2))), So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(n))))):
  match w2:
    case L.Who.out{}:
      K.ff(K.P2(So(Bool.not(I.s.dead(n, L.Who.out{}))), So(True{})), h)
    case L.Who.one{}:
      +a = {(%main.eq(l, m, w, t, c, y, b) : So(Bool.not(_) && Bool.not(I.s.dead(l, L.Who.one{}))); %dead.eq(l, m, w, t, c, y, b, L.Who.one{}) : So(Bool.not(L.Link.main(m)) && Bool.not(_)); h) : So(Bool.not(L.Link.main(l)) && Bool.not(I.s.dead(l, L.Who.one{})))}
      Tuple{(%Equal.sym(Bool, I.s.dead(n, L.Who.one{}), I.s.dead(l, L.Who.one{}), dead.eq(l, n, w, t, c, y, e, L.Who.one{})) : So(Bool.not(_)); Se.and.r(Bool.not(L.Link.main(l)), Bool.not(I.s.dead(l, L.Who.one{})), a)),
        (%Equal.sym(Bool, L.Link.main(n), L.Link.main(l), main.eq(l, n, w, t, c, y, e)) : So(Bool.not(_)); Se.and.l(Bool.not(L.Link.main(l)), Bool.not(I.s.dead(l, L.Who.one{})), a))}
    case L.Who.two{}:
      Tuple{(%Equal.sym(Bool, I.s.dead(n, L.Who.two{}), I.s.dead(l, L.Who.two{}), dead.eq(l, n, w, t, c, y, e, L.Who.two{})) : So(Bool.not(_)); %dead.eq(l, m, w, t, c, y, b, L.Who.two{}) : So(Bool.not(_)); h), {==}}

def known.new(+l: L.Link, +w: L.Who, +c: U32, k: Known(l, w, c)) -> Fo.New(l, c):
  match k:
    case Tuple{a, _}:
      a

def known.named(+l: L.Link, +w: L.Who, +c: U32, k: Known(l, w, c)) -> So(Bool.not(I.s.named(l, w, c))):
  match k:
    case Tuple{_, Tuple{a, _}}:
      a

def known.out(+l: L.Link, +w: L.Who, +c: U32, k: Known(l, w, c)) -> So(Bool.not(I.s.dead(l, L.Who.out{}))):
  match k:
    case Tuple{_, Tuple{_, a}}:
      a

def named.no(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, b: Fb.Born(l, m, w, t, c, y), k: So(Bool.not(I.s.named(l, w, c)))) -> So(Bool.not(I.s.named(m, w, c))):
  %Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, w)), L.Side.wait(L.Link.side(l, w)), wait.eq(l, m, w, t, c, y, b, w)) : So(Bool.not(I.has(I.Wait.names(_), c)))
  k

# w2 can have it
def give(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, w, c), +up: Ups(l, under), +w2: L.Who, +hd: So(Bool.not(I.s.dead(m, w2))), +hm: So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(m)))), +hw: So(Bool.not(L.Who.is_same(w, w2))), +hr: So(L.Who.is_same(w2, L.Who.out{}) || (L.Who.is_same(w, L.Who.out{}) || I.s.near(m, w, c))), -other: L.Link -> L.Link, +x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.End(l, L.Link.send(True{}, m, c, w2, other), d, g, h, c, node, w, t, under, root, parts, away):
  Fe.take(l, m, d, g, h, c, node, w, t, under, root, parts, away, w2, hw, hd, hm, hr, ups(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, mid.born(l, m, d, g, h, c, node, w, t, under, root, parts, away, x), known.new(l, w, c, kn), under, up), named.no(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, mid.born(l, m, d, g, h, c, node, w, t, under, root, parts, away, x), known.named(l, w, c, kn)), other, x)

# An offer of a role
# ------------------

def near.can(b: Bool, +m: L.Link, +w: L.Who, +c: U32, h: So(b)) -> So(I.s.near(L.Link.nears(b, m, w, c), w, c)):
  match b:
    case True{}:
      near.is(m, w, c)
    case False{}:
      K.ff(So(I.s.near(m, w, c)), h)

def or.last(a: Bool, b: Bool, h: So(b)) -> So(a || b):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def with.near(+w2: L.Who, +n: L.Link, +w: L.Who, +c: U32, a: K.P2(So(Bool.not(I.s.dead(n, w2))), So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(n))))), b: So(I.s.near(n, w, c))) ->
  K.P2(So(Bool.not(I.s.dead(n, w2))), K.P2(So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(n)))), So(L.Who.is_same(w2, L.Who.out{}) || (L.Who.is_same(w, L.Who.out{}) || I.s.near(n, w, c))))):
  match a:
    case Tuple{x, y}:
      Tuple{x, Tuple{y, or.last(L.Who.is_same(w2, L.Who.out{}), L.Who.is_same(w, L.Who.out{}) || I.s.near(n, w, c), or.last(L.Who.is_same(w, L.Who.out{}), I.s.near(n, w, c), b))}}

def lives.at(w2: L.Who, +l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, +t: U32, +c: U32, +y: L.Call, +b: Fb.Born(l, m, w, t, c, y), +e: Fb.Born(l, n, w, t, c, y), ho: So(Bool.not(I.s.dead(l, L.Who.out{}))), +hc: So(L.Who.is_same(w2, L.Who.out{}) || L.Link.can(m, w2, c)), hr: So(L.Link.can(m, w2, c)) -> So(I.s.near(n, w, c))) ->
  K.P2(So(Bool.not(I.s.dead(n, w2))), K.P2(So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(n)))), So(L.Who.is_same(w2, L.Who.out{}) || (L.Who.is_same(w, L.Who.out{}) || I.s.near(n, w, c))))):
  match w2:
    case L.Who.out{}:
      Tuple{(%Equal.sym(Bool, I.s.dead(n, L.Who.out{}), I.s.dead(l, L.Who.out{}), dead.eq(l, n, w, t, c, y, e, L.Who.out{})) : So(Bool.not(_)); ho), Tuple{{==}, {==}}}
    case L.Who.one{}:
      with.near(L.Who.one{}, n, w, c, helper(L.Who.one{}, l, m, n, w, t, c, y, b, e, Se.and.l(L.Link.is_helper(m, L.Who.one{}), U32.is_lt(c, L.Link.slots(m)), hc)), hr(hc))
    case L.Who.two{}:
      with.near(L.Who.two{}, n, w, c, helper(L.Who.two{}, l, m, n, w, t, c, y, b, e, Se.and.l(L.Link.is_helper(m, L.Who.two{}), U32.is_lt(c, L.Link.slots(m)), hc)), hr(hc))

def lives(+w2: L.Who, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, w, c), +x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away), +hc: So(L.Who.is_same(w2, L.Who.out{}) || L.Link.can(m, w2, c))) ->
  K.P2(So(Bool.not(I.s.dead(L.Link.nears(L.Link.can(m, w2, c), m, w, c), w2))), K.P2(So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(L.Link.nears(L.Link.can(m, w2, c), m, w, c))))), So(L.Who.is_same(w2, L.Who.out{}) || (L.Who.is_same(w, L.Who.out{}) || I.s.near(L.Link.nears(L.Link.can(m, w2, c), m, w, c), w, c))))):
  +b = {mid.born(l, m, d, g, h, c, node, w, t, under, root, parts, away, x) : Fb.Born(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away})}
  +e = {mid.born(l, L.Link.nears(L.Link.can(m, w2, c), m, w, c), d, g, h, c, node, w, t, under, root, parts, away, nears.mid(L.Link.can(m, w2, c), l, m, d, g, h, c, node, w, t, under, root, parts, away, x)) : Fb.Born(l, L.Link.nears(L.Link.can(m, w2, c), m, w, c), w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away})}
  lives.at(w2, l, m, L.Link.nears(L.Link.can(m, w2, c), m, w, c), w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, b, e, known.out(l, w, c, kn), hc, z => near.can(L.Link.can(m, w2, c), m, w, c, z))

def sent.on(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, w, c), +up: Ups(l, under), +w2: L.Who, +hw: So(Bool.not(L.Who.is_same(w, w2))), z: K.P2(So(Bool.not(I.s.dead(L.Link.nears(L.Link.can(m, w2, c), m, w, c), w2))), K.P2(So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(L.Link.nears(L.Link.can(m, w2, c), m, w, c))))), So(L.Who.is_same(w2, L.Who.out{}) || (L.Who.is_same(w, L.Who.out{}) || I.s.near(L.Link.nears(L.Link.can(m, w2, c), m, w, c), w, c))))), +x: Fe.Mid(l, L.Link.nears(L.Link.can(m, w2, c), m, w, c), d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.End(l, L.Link.send(True{}, L.Link.nears(L.Link.can(m, w2, c), m, w, c), c, w2, k => L.Link.no(k, c)), d, g, h, c, node, w, t, under, root, parts, away):
  match z:
    case Tuple{+hd, Tuple{+hm, +hr}}:
      give(l, L.Link.nears(L.Link.can(m, w2, c), m, w, c), d, g, h, c, node, w, t, under, root, parts, away, kn, up, w2, hd, hm, hw, hr, k => L.Link.no(k, c), x)

def sent.if(b: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, w, c), +up: Ups(l, under), +w2: L.Who, +hb: {Bool.not(L.Who.is_same(w, w2)) && (L.Who.is_same(w2, L.Who.out{}) || L.Link.can(m, w2, c)) == b : Bool}, +x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.End(l, L.Link.send(b, L.Link.nears(L.Link.can(m, w2, c), m, w, c), c, w2, k => L.Link.no(k, c)), d, g, h, c, node, w, t, under, root, parts, away):
  match b:
    case True{}:
      sent.on(l, m, d, g, h, c, node, w, t, under, root, parts, away, kn, up, w2, Se.and.l(Bool.not(L.Who.is_same(w, w2)), L.Who.is_same(w2, L.Who.out{}) || L.Link.can(m, w2, c), hb), lives(w2, l, m, d, g, h, c, node, w, t, under, root, parts, away, kn, x, Se.and.r(Bool.not(L.Who.is_same(w, w2)), L.Who.is_same(w2, L.Who.out{}) || L.Link.can(m, w2, c), hb)), nears.mid(L.Link.can(m, w2, c), l, m, d, g, h, c, node, w, t, under, root, parts, away, x))
    case False{}:
      Fe.no(l, L.Link.nears(L.Link.can(m, w2, c), m, w, c), d, g, h, c, node, w, t, under, root, parts, away, nears.mid(L.Link.can(m, w2, c), l, m, d, g, h, c, node, w, t, under, root, parts, away, x))

def places(l: L.Link) -> List<&2, L.Who>:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, pl, _, _, _, _}:
      pl

def take.nil(l: L.Link, -f: L.Who -> L.Link -> L.Link, -n: L.Link -> L.Link, e: {places(l) == Nil{} : List<&2, L.Who>}) -> {L.Place.take(l, f, n) == n(l) : L.Link}:
  match l:
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +pl, +a11, +a12, +a13, +a14}:
      %Equal.sym(List<&2, L.Who>, pl, Nil{}, e) : {L.Place.take(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12, a13, a14}, f, n) == n(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12, a13, a14}) : L.Link}
      {==}

def take.con(l: L.Link, +w2: L.Who, +r: List<&2, L.Who>, -f: L.Who -> L.Link -> L.Link, -n: L.Link -> L.Link, e: {places(l) == Con{w2, r} : List<&2, L.Who>}) -> {L.Place.take(l, f, n) == f(w2)(placed(l, r)) : L.Link}:
  match l:
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +pl, +a11, +a12, +a13, +a14}:
      %Equal.sym(List<&2, L.Who>, pl, Con{w2, r}, e) : {L.Place.take(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12, a13, a14}, f, n) == f(w2)(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, r, a11, a12, a13, a14}) : L.Link}
      {==}

def offer.at(pl: List<&2, L.Who>, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, w, c), +up: Ups(l, under), +ep: {places(m) == pl : List<&2, L.Who>}, +x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.End(l, L.Place.take(m, (+z) => (+k) => L.Link.send(Bool.not(L.Who.is_same(w, z)) && (L.Who.is_same(z, L.Who.out{}) || L.Link.can(k, z, c)), L.Link.nears(L.Link.can(k, z, c), k, w, c), c, z, j => L.Link.no(j, c)), k => L.Link.no(k, c)), d, g, h, c, node, w, t, under, root, parts, away):
  match pl:
    case Nil{}:
      %Equal.sym(L.Link, L.Place.take(m, (+z) => (+k) => L.Link.send(Bool.not(L.Who.is_same(w, z)) && (L.Who.is_same(z, L.Who.out{}) || L.Link.can(k, z, c)), L.Link.nears(L.Link.can(k, z, c), k, w, c), c, z, j => L.Link.no(j, c)), k => L.Link.no(k, c)), L.Link.no(m, c), take.nil(m, (+z) => (+k) => L.Link.send(Bool.not(L.Who.is_same(w, z)) && (L.Who.is_same(z, L.Who.out{}) || L.Link.can(k, z, c)), L.Link.nears(L.Link.can(k, z, c), k, w, c), c, z, j => L.Link.no(j, c)), k => L.Link.no(k, c), ep)) : Fe.End(l, _, d, g, h, c, node, w, t, under, root, parts, away)
      Fe.no(l, m, d, g, h, c, node, w, t, under, root, parts, away, x)
    case Con{+w2, +r}:
      +k = {placed(m, r) : L.Link}
      %Equal.sym(L.Link, L.Place.take(m, (+z) => (+k) => L.Link.send(Bool.not(L.Who.is_same(w, z)) && (L.Who.is_same(z, L.Who.out{}) || L.Link.can(k, z, c)), L.Link.nears(L.Link.can(k, z, c), k, w, c), c, z, j => L.Link.no(j, c)), k => L.Link.no(k, c)), L.Link.send(Bool.not(L.Who.is_same(w, w2)) && (L.Who.is_same(w2, L.Who.out{}) || L.Link.can(k, w2, c)), L.Link.nears(L.Link.can(k, w2, c), k, w, c), c, w2, j => L.Link.no(j, c)), take.con(m, w2, r, (+z) => (+k) => L.Link.send(Bool.not(L.Who.is_same(w, z)) && (L.Who.is_same(z, L.Who.out{}) || L.Link.can(k, z, c)), L.Link.nears(L.Link.can(k, z, c), k, w, c), c, z, j => L.Link.no(j, c)), k => L.Link.no(k, c), ep)) : Fe.End(l, _, d, g, h, c, node, w, t, under, root, parts, away)
      sent.if(Bool.not(L.Who.is_same(w, w2)) && (L.Who.is_same(w2, L.Who.out{}) || L.Link.can(k, w2, c)), l, k, d, g, h, c, node, w, t, under, root, parts, away, kn, up, w2, {==}, placed.mid(l, m, d, g, h, c, node, w, t, under, root, parts, away, r, x))

# LAW: an offer of the role w
def offer(b: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, w, c), up: So(b) -> Ups(l, under), +x: Fe.Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> Fe.End(l, L.Link.offer(b, m, c, w), d, g, h, c, node, w, t, under, root, parts, away):
  match b:
    case True{}:
      offer.at(places(m), l, m, d, g, h, c, node, w, t, under, root, parts, away, kn, up({==}), {==}, x)
    case False{}:
      Fe.no(l, m, d, g, h, c, node, w, t, under, root, parts, away, x)

# A call of the outside
# ---------------------

def nu.goal(+q: L.Link, +j: U32) -> Data:
  So(Tt.so(I.is_at(None{}, j), I.c.has(q, j) && Bool.not(I.c.stops(q, j))))

def nu.each(+q: L.Link, +h: Unit, +j: U32) -> nu.goal(q, j):
  {==}

def helper.other(w2: L.Who, +m: L.Link, h: So(L.Link.is_helper(m, w2))) -> So(Bool.not(L.Who.is_same(L.Who.out{}, w2))):
  match w2:
    case L.Who.out{}:
      h
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}

def none.ups(+l: L.Link) -> Ups(l, None{}):
  Ev.in(~L.Link, ~q => Unit, ~nu.goal, ~nu.each, l, Unit{})

def serve.on(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +t: U32, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, L.Who.out{}, c), +w2: L.Who, -other: L.Link -> L.Link, z: K.P2(So(Bool.not(I.s.dead(m, w2))), So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(m))))), hh: So(L.Link.is_helper(m, w2)), +x: Fe.Mid(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away)) -> Fe.End(l, L.Link.send(True{}, m, c, w2, other), d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away):
  match z:
    case Tuple{+hd, +hm}:
      give(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away, kn, none.ups(l), w2, hd, hm, helper.other(w2, m, hh), or.last(L.Who.is_same(w2, L.Who.out{}), True{}, {==}), other, x)

# other: what comes when w2 can not have it
def serve.if(b: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +t: U32, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, L.Who.out{}, c), +w2: L.Who, +hb: {L.Link.can(m, w2, c) == b : Bool}, -other: L.Link -> L.Link, no: {b == False{} : Bool} -> Fe.End(l, other(m), d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away), +x: Fe.Mid(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away)) -> Fe.End(l, L.Link.send(b, m, c, w2, other), d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away):
  match b:
    case True{}:
      serve.on(l, m, d, g, h, c, node, t, root, parts, away, kn, w2, other, helper(w2, l, m, m, L.Who.out{}, t, c, L.Call{node, L.Who.out{}, t, None{}, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, mid.born(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away, x), mid.born(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away, x), Se.and.l(L.Link.is_helper(m, w2), U32.is_lt(c, L.Link.slots(m)), hb)), Se.and.l(L.Link.is_helper(m, w2), U32.is_lt(c, L.Link.slots(m)), hb), x)
    case False{}:
      no({==})

# LAW: a call of the outside
def serve(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +t: U32, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, L.Who.out{}, c), +w2: L.Who, +x: Fe.Mid(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away)) -> Fe.End(l, L.Link.serve(c, w2, m), d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away):
  serve.if(L.Link.can(m, w2, c), l, m, d, g, h, c, node, t, root, parts, away, kn, w2, {==}, (+j) => L.Link.send(L.Link.can(j, L.Who.two{}, c), j, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, i => L.Link.no(i, c))),
    _ => serve.if(L.Link.can(m, L.Who.two{}, c), l, m, d, g, h, c, node, t, root, parts, away, kn, L.Who.two{}, {==}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, i => L.Link.no(i, c)),
      _ => serve.if(L.Link.can(m, L.Who.one{}, c), l, m, d, g, h, c, node, t, root, parts, away, kn, L.Who.one{}, {==}, i => L.Link.no(i, c), _ => Fe.no(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away, x), x), x), x)

def served(pl: List<&2, L.Who>, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +t: U32, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +kn: Known(l, L.Who.out{}, c), +ep: {places(m) == pl : List<&2, L.Who>}, +x: Fe.Mid(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away)) -> Fe.End(l, L.Place.take(m, w2 => k => L.Link.serve(c, w2, k), k => L.Link.serve(c, L.Who.two{}, k)), d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away):
  match pl:
    case Nil{}:
      %Equal.sym(L.Link, L.Place.take(m, w2 => k => L.Link.serve(c, w2, k), k => L.Link.serve(c, L.Who.two{}, k)), L.Link.serve(c, L.Who.two{}, m), take.nil(m, w2 => k => L.Link.serve(c, w2, k), k => L.Link.serve(c, L.Who.two{}, k), ep)) : Fe.End(l, _, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away)
      serve(l, m, d, g, h, c, node, t, root, parts, away, kn, L.Who.two{}, x)
    case Con{+w2, +r}:
      %Equal.sym(L.Link, L.Place.take(m, w2 => k => L.Link.serve(c, w2, k), k => L.Link.serve(c, L.Who.two{}, k)), L.Link.serve(c, w2, placed(m, r)), take.con(m, w2, r, w2 => k => L.Link.serve(c, w2, k), k => L.Link.serve(c, L.Who.two{}, k), ep)) : Fe.End(l, _, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away)
      serve(l, placed(m, r), d, g, h, c, node, t, root, parts, away, kn, w2, placed.mid(l, m, d, g, h, c, node, L.Who.out{}, t, None{}, root, parts, away, r, x))

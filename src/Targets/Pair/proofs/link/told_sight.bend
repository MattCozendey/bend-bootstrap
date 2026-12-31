# What the talks see of a new offer
# =================================
#
# z has one open call more than l, and nobody has it yet. Without it, z is l. What stays is said of the sides, as only the place where the last call went is not the same.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./edits.bend as Ed
import ./traces.bend as Tc
import ./tokens.bend as Tk
import ./release_run.bend as Rn
import ./firm.bend as Fm
import ./rest_use.bend as Us
import ./block_link.bend as Bk
import ./new_call.bend as Nc
import ./serve.bend as Sv
import ./build.bend as Nb
import ./rows.bend as R
import ./told_law.bend as Tl
import ./told_state.bend as S

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays of the link
# ----------------------

type Hold is Data:
  Hold{main: Bool, cap: Nat, slots: U32, shapes: L.Dict(L.Shape), one: Tc.CalmSide, two: Tc.CalmSide, out: Tc.CalmSide, ask: Maybe<&2, L.Body>, asked: L.Us(), gone: L.Us()}

def hold(l: L.Link) -> Hold:
  match l:
    case L.Link{main, cap, slots, _, shapes, _, one, two, out, _, ask, asked, _, gone}:
      Hold{main, cap, slots, Tc.bones(shapes), Tc.calm.side(one), Tc.calm.side(two), Tc.calm.side(out), ask, asked, gone}

def Same(-l: L.Link, -m: L.Link) -> Data:
  {hold(m) == hold(l) : Hold}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  Equal.trans(Hold, hold(n), hold(m), hold(l), b, a)

def hold.came(l: L.Link, w: L.Who, -t: U32, -x: L.Call) -> Same(l, Nc.came(l, w, t, x)):
  match l w:
    case L.Link{main, cap, slots, +names, shapes, _, +one, two, out, _, ask, asked, _, gone} L.Who.one{}:
      Equal.cong(Tc.CalmSide, Hold, z => Hold{main, cap, slots, Tc.bones(shapes), z, Tc.calm.side(two), Tc.calm.side(out), ask, asked, gone}, Tc.calm.side(L.Side.with_open(one, Tr.Tree.add(~U32, L.Side.open(one), t, L.Supply.next(names)))), Tc.calm.side(one), Tc.calm.open(one, Tr.Tree.add(~U32, L.Side.open(one), t, L.Supply.next(names))))
    case L.Link{main, cap, slots, +names, shapes, _, one, +two, out, _, ask, asked, _, gone} L.Who.two{}:
      Equal.cong(Tc.CalmSide, Hold, z => Hold{main, cap, slots, Tc.bones(shapes), Tc.calm.side(one), z, Tc.calm.side(out), ask, asked, gone}, Tc.calm.side(L.Side.with_open(two, Tr.Tree.add(~U32, L.Side.open(two), t, L.Supply.next(names)))), Tc.calm.side(two), Tc.calm.open(two, Tr.Tree.add(~U32, L.Side.open(two), t, L.Supply.next(names))))
    case L.Link{main, cap, slots, +names, shapes, _, one, two, +out, _, ask, asked, _, gone} L.Who.out{}:
      Equal.cong(Tc.CalmSide, Hold, z => Hold{main, cap, slots, Tc.bones(shapes), Tc.calm.side(one), Tc.calm.side(two), z, ask, asked, gone}, Tc.calm.side(L.Side.with_open(out, Tr.Tree.add(~U32, L.Side.open(out), t, L.Supply.next(names)))), Tc.calm.side(out), Tc.calm.open(out, Tr.Tree.add(~U32, L.Side.open(out), t, L.Supply.next(names))))

def shapes.hold(l: L.Link, +n: U32, +y: L.Shape, e: {Tc.bones(L.Link.shapes(Us.use.link(l, n, y))) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}) -> Same(l, Us.use.link(l, n, y)):
  match l:
    case L.Link{main, cap, slots, _, +shapes, _, one, two, out, _, ask, asked, _, gone}:
      Equal.cong(L.Dict(L.Shape), Hold, z => Hold{main, cap, slots, z, Tc.calm.side(one), Tc.calm.side(two), Tc.calm.side(out), ask, asked, gone}, Tc.bones(Tr.Tree.add(~L.Shape, shapes, n, L.Shape.with_users(y, 1n+L.Shape.users(y)))), Tc.bones(shapes), e)

def looks.bones(-l: L.Link, -m: L.Link, a: Bk.Looks(l, m)) -> {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  match a:
    case Tuple{_, e}:
      e

def hold.use.at(m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32, +hm: {I.shape(l, n) == m : Maybe<&2, L.Shape>}) -> Same(l, L.Link.use.of(m, l, n)):
  match m:
    case Some{+y}:
      shapes.hold(l, n, y, looks.bones(l, Us.use.link(l, n, y), Bk.use.looks(l, n, y, hm)))
    case None{}:
      {==}

def hold.put(l: L.Link, -c: U32, -y: L.Call) -> Same(l, L.Link.put(l, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def hold.edit(b: Bool, l: L.Link, -c: U32, -y: L.Call) -> Same(l, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      hold.put(l, c, y)
    case False{}:
      {==}

def hold.part(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> Same(l, L.Link.part(l, m, c)):
  match m:
    case Some{+k}:
      hold.edit(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, Nb.part.f(c, L.Link.call(l, k)))
    case None{}:
      {==}

def of.firm(f: Fm.Firm) -> Hold:
  match f:
    case Fm.Firm{main, cap, slots, _, shapes, one, two, out, ask, asked, _, gone}:
      Hold{main, cap, slots, Tc.bones(shapes), S.of.still(one), S.of.still(two), S.of.still(out), ask, asked, gone}

def firm.is(l: L.Link) -> {of.firm(Fm.firm(l)) == hold(l) : Hold}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def hold.firm(+l: L.Link, +m: L.Link, e: Fm.Same(l, m)) -> Same(l, m):
  %firm.is(m) : {_ == hold(l) : Hold}
  %firm.is(l) : {of.firm(Fm.firm(m)) == _ : Hold}
  Equal.cong(Fm.Firm, Hold, z => of.firm(z), Fm.firm(m), Fm.firm(l), e)

# What one reads from it
# ----------------------

def Hold.view(h: Hold, +w: L.Who) -> S.View:
  match h:
    case Hold{main, cap, slots, _, +one, +two, +out, ask, asked, gone}:
      S.View{Tl.Aside{main, cap, slots, S.hide(L.Who.one{}, w, one), S.hide(L.Who.two{}, w, two), S.hide(L.Who.out{}, w, out), asked, gone}, S.Own{ask, S.at.who(w, one, two, out)}}

def view.is(l: L.Link, w: L.Who) -> {Hold.view(hold(l), w) == S.view(l, w) : S.View}:
  match l w:
    case L.Link{main, cap, slots, _, _, _, +one, two, out, _, ask, asked, _, gone} L.Who.one{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, S.View, z => S.View{Tl.Aside{main, cap, slots, R.nothing(), R.less(Tc.calm.side(two)), R.less(Tc.calm.side(out)), asked, gone}, S.Own{ask, z}}, S.word.of(Tc.calm.side(one)), L.Side.user(one), S.word.is(one))
    case L.Link{main, cap, slots, _, _, _, one, +two, out, _, ask, asked, _, gone} L.Who.two{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, S.View, z => S.View{Tl.Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.nothing(), R.less(Tc.calm.side(out)), asked, gone}, S.Own{ask, z}}, S.word.of(Tc.calm.side(two)), L.Side.user(two), S.word.is(two))
    case L.Link{main, cap, slots, _, _, _, one, two, +out, _, ask, asked, _, gone} L.Who.out{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, S.View, z => S.View{Tl.Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.less(Tc.calm.side(two)), R.nothing(), asked, gone}, S.Own{ask, z}}, S.word.of(Tc.calm.side(out)), L.Side.user(out), S.word.is(out))

def keep(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> S.Keep(l, m, w):
  %view.is(m, w) : {_ == S.view(l, w) : S.View}
  %view.is(l, w) : {Hold.view(hold(m), w) == _ : S.View}
  Equal.cong(Hold, S.View, z => Hold.view(z, w), hold(m), hold(l), e)

def Hold.side(h: Hold, w: L.Who) -> Tc.CalmSide:
  match h w:
    case Hold{_, _, _, _, a, _, _, _, _, _} L.Who.one{}:
      a
    case Hold{_, _, _, _, _, a, _, _, _, _} L.Who.two{}:
      a
    case Hold{_, _, _, _, _, _, a, _, _, _} L.Who.out{}:
      a

def side.is(l: L.Link, w: L.Who) -> {Hold.side(hold(l), w) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def side(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  %side.is(m, w) : {_ == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}
  %side.is(l, w) : {Hold.side(hold(m), w) == _ : Tc.CalmSide}
  Equal.cong(Hold, Tc.CalmSide, z => Hold.side(z, w), hold(m), hold(l), e)

def Hold.shapes(h: Hold) -> L.Dict(L.Shape):
  match h:
    case Hold{_, _, _, a, _, _, _, _, _, _}:
      a

def shapes.is(l: L.Link) -> {Hold.shapes(hold(l)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def fewer(+l: L.Link, +m: L.Link, e: Same(l, m)) -> Rn.Fewer(l, m):
  R.fewer.bones(l, m, (%shapes.is(m) : {_ == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}; %shapes.is(l) : {Hold.shapes(hold(m)) == _ : L.Dict(L.Shape)}; Equal.cong(Hold, L.Dict(L.Shape), z => Hold.shapes(z), hold(m), hold(l), e)))

# What one asks a call
# --------------------

# l: before it. a: with the call x. b: its node is used. p: its parent lists it. z: somebody has it, and it is y
type Path is Data:
  Path{l: L.Link, a: L.Link, b: L.Link, z: L.Link, c: U32, under: Maybe<&2, U32>, x: L.Call, y: L.Call}

def Path.l(q: Path) -> L.Link:
  match q:
    case Path{r, _, _, _, _, _, _, _}:
      r

def Path.z(q: Path) -> L.Link:
  match q:
    case Path{_, _, _, r, _, _, _, _}:
      r

def Path.c(q: Path) -> U32:
  match q:
    case Path{_, _, _, _, r, _, _, _}:
      r

def Path.y(q: Path) -> L.Call:
  match q:
    case Path{_, _, _, _, _, _, _, r}:
      r

def Calls(+q: Path) -> Data:
  match q:
    case Path{+l, +a, +b, +z, +c, +under, +x, +y}:
      K.P2({L.Link.calls(a) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x) : L.Dict(L.Call)}, K.P2({L.Link.calls(b) == L.Link.calls(a) : L.Dict(L.Call)}, {L.Link.calls(z) == Tr.Tree.add(~L.Call, L.Link.calls(L.Link.part(b, under, c)), c, y) : L.Dict(L.Call)}))

def ask.part(-B: Data, m: Maybe<&2, U32>, +l: L.Link, +c: U32, +k: U32, -q: L.Call -> Maybe<&2, B>, e: @+x: L.Call -> {q(Nb.part.f(c, x)) == q(x) : Maybe<&2, B>}) -> {Tc.ask(B, L.Link.part(l, m, c), k, q) == Tc.ask(B, l, k, q) : Maybe<&2, B>}:
  match m:
    case Some{+u}:
      Tc.ask.edit.at(B, I.call(l, u), l, u, x => Nb.part.f(c, x), k, q, {==}, e)
    case None{}:
      {==}

def asked(-B: Data, +q: Path, +k: U32, -f: L.Call -> Maybe<&2, B>, e: @+x: L.Call -> {f(Nb.part.f(Path.c(q), x)) == f(x) : Maybe<&2, B>}, h: Calls(q)) -> {Tc.ask(B, Path.z(q), k, f) == Tb.pick(B, U32.is_eq(Path.c(q), k), f(Path.y(q)), Tc.ask(B, Path.l(q), k, f)) : Maybe<&2, B>}:
  match q h:
    case Path{+l, +a, +b, +z, +c, +under, +x, +y} Tuple{+h1, Tuple{+h2, +h3}}:
      +p = {L.Link.part(b, under, c) : L.Link}
      +v = {U32.is_eq(c, k) : Bool}
      +e1 = {Equal.trans(Maybe<&2, B>, Tc.ask(B, z, k, f), Tc.ask(B, L.Link.put(p, c, y), k, f), Tb.pick(B, v, f(y), Tc.ask(B, p, k, f)),
          Tc.ask.to(B, L.Link.put(p, c, y), z, k, f, Equal.trans(L.Dict(L.Call), L.Link.calls(z), Tr.Tree.add(~L.Call, L.Link.calls(p), c, y), L.Link.calls(L.Link.put(p, c, y)), h3, Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(p, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(p), c, y), At.put.calls(p, c, y)))),
          Tc.ask.put(B, p, c, y, k, f)) : {Tc.ask(B, z, k, f) == Tb.pick(B, v, f(y), Tc.ask(B, p, k, f)) : Maybe<&2, B>}}
      +e2 = {Equal.trans(Maybe<&2, B>, Tc.ask(B, p, k, f), Tc.ask(B, b, k, f), Tc.ask(B, a, k, f), ask.part(B, under, b, c, k, f, e), Tc.ask.to(B, a, b, k, f, h2)) : {Tc.ask(B, p, k, f) == Tc.ask(B, a, k, f) : Maybe<&2, B>}}
      +e3 = {Equal.trans(Maybe<&2, B>, Tc.ask(B, a, k, f), Tc.ask(B, L.Link.put(l, c, x), k, f), Tb.pick(B, v, f(x), Tc.ask(B, l, k, f)),
          Tc.ask.to(B, L.Link.put(l, c, x), a, k, f, Equal.trans(L.Dict(L.Call), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), L.Link.calls(L.Link.put(l, c, x)), h1, Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, x)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), At.put.calls(l, c, x)))),
          Tc.ask.put(B, l, c, x, k, f)) : {Tc.ask(B, a, k, f) == Tb.pick(B, v, f(x), Tc.ask(B, l, k, f)) : Maybe<&2, B>}}
      %Tb.pick.twice(B, v, f(y), f(x), Tc.ask(B, l, k, f)) : {Tc.ask(B, z, k, f) == _ : Maybe<&2, B>}
      %Equal.trans(Maybe<&2, B>, Tc.ask(B, p, k, f), Tc.ask(B, a, k, f), Tb.pick(B, v, f(x), Tc.ask(B, l, k, f)), e2, e3) : {Tc.ask(B, z, k, f) == Tb.pick(B, v, f(y), _) : Maybe<&2, B>}
      e1

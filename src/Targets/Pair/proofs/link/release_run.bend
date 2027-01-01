# The release of nodes
# ====================
#
# Link.settle, Link.unheld and Link.count keep the invariant, and change nothing that a talk sees (hush).

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./supply.bend as Su
import ./tables.bend as Tb
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs
import ./rest_use.bend as Us
import ./stops.bend as St
import ./traces.bend as Tc
import ./unused.bend as Un
import ./look.bend as Lo
import ./release.bend as Rl
import ./release_rest.bend as Rr
import ./alike.bend as Al
import ./bury.bend as Bu

# What stays
# ----------

type Hush is Data:
  Hush{main: Bool, cap: Nat, slots: U32, names: L.Supply, calls: L.Dict(L.Call), one: L.Side, two: L.Side, out: L.Side, places: List<&2, L.Who>, ask: Maybe<&2, L.Body>, asked: L.Us()}

def hush(l: L.Link) -> Hush:
  match l:
    case L.Link{main, cap, slots, names, _, calls, one, two, out, places, ask, asked, _, _}:
      Hush{main, cap, slots, names, calls, Lo.bare(one), Lo.bare(two), Lo.bare(out), places, ask, asked}

def Hush.main(h: Hush) -> Bool:
  match h:
    case Hush{a, _, _, _, _, _, _, _, _, _, _}:
      a

def Hush.calls(h: Hush) -> L.Dict(L.Call):
  match h:
    case Hush{_, _, _, _, a, _, _, _, _, _, _}:
      a

def Hush.side(h: Hush, v: L.Who) -> L.Side:
  match h v:
    case Hush{_, _, _, _, _, a, _, _, _, _, _} L.Who.one{}:
      a
    case Hush{_, _, _, _, _, _, a, _, _, _, _} L.Who.two{}:
      a
    case Hush{_, _, _, _, _, _, _, a, _, _, _} L.Who.out{}:
      a

def main.is(l: L.Link) -> {Hush.main(hush(l)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calls.is(l: L.Link) -> {Hush.calls(hush(l)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def side.is(l: L.Link, v: L.Who) -> {Hush.side(hush(l), v) == Lo.bare(L.Link.side(l, v)) : L.Side}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def main.eq(+l: L.Link, +m: L.Link, e: {hush(m) == hush(l) : Hush}) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %main.is(m) : {_ == L.Link.main(l) : Bool}
  %main.is(l) : {Hush.main(hush(m)) == _ : Bool}
  Equal.cong(Hush, Bool, z => Hush.main(z), hush(m), hush(l), e)

def calls.eq(+l: L.Link, +m: L.Link, e: {hush(m) == hush(l) : Hush}) -> {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}:
  %calls.is(m) : {_ == L.Link.calls(l) : L.Dict(L.Call)}
  %calls.is(l) : {Hush.calls(hush(m)) == _ : L.Dict(L.Call)}
  Equal.cong(Hush, L.Dict(L.Call), z => Hush.calls(z), hush(m), hush(l), e)

def side.eq(+l: L.Link, +m: L.Link, +v: L.Who, e: {hush(m) == hush(l) : Hush}) -> {Lo.bare(L.Link.side(m, v)) == Lo.bare(L.Link.side(l, v)) : L.Side}:
  %side.is(m, v) : {_ == Lo.bare(L.Link.side(l, v)) : L.Side}
  %side.is(l, v) : {Hush.side(hush(m), v) == _ : L.Side}
  Equal.cong(Hush, L.Side, z => Hush.side(z, v), hush(m), hush(l), e)

def alike(+l: L.Link, +m: L.Link, +e: {hush(m) == hush(l) : Hush}, hn: Lo.Same.nodes(l, m), hk: Lo.Same.kids(l, m)) -> Lo.Alike(l, m):
  Tuple{main.eq(l, m, e), Tuple{calls.eq(l, m, e), Tuple{W.Three{side.eq(l, m, L.Who.one{}, e), side.eq(l, m, L.Who.two{}, e), side.eq(l, m, L.Who.out{}, e)}, Tuple{hn, hk}}}}

# The sides fit
# -------------

def fit.bare(s: L.Side, h: W.Fits.side(s)) -> W.Fits.side(Lo.bare(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def fit.full(s: L.Side, h: W.Fits.side(Lo.bare(s))) -> W.Fits.side(s):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def fit.one(+l: L.Link, +m: L.Link, +v: L.Who, e: {hush(m) == hush(l) : Hush}, h: Rs.Fitted(l)) -> W.Fits.side(L.Link.side(m, v)):
  fit.full(L.Link.side(m, v), (%Equal.sym(L.Side, Lo.bare(L.Link.side(m, v)), Lo.bare(L.Link.side(l, v)), side.eq(l, m, v, e)) : W.Fits.side(_); fit.bare(L.Link.side(l, v), Rs.fitted.at(l, v, h))))

def fitted(+l: L.Link, +m: L.Link, +e: {hush(m) == hush(l) : Hush}, +h: Rs.Fitted(l)) -> Rs.Fitted(m):
  W.Three{fit.one(l, m, L.Who.one{}, e, h), fit.one(l, m, L.Who.two{}, e, h), fit.one(l, m, L.Who.out{}, e, h)}

# The table of the calls
# ----------------------

def Nodes(+s: Re.Seen, -t: L.Dict(L.Call), +h: Re.Held) -> Data:
  Ev.Every(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j))

def table.with(+s: Re.Seen, +s2: Re.Seen, -t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, es: {Re.spare(s2) == Re.spare(s) : L.Supply}, vs: Re.Views(s) -> Re.Views(s2), n: Nodes(s2, t, h), r: Re.Table(s, t, h, p, o)) -> Re.Table(s2, t, h, p, o):
  match r:
    case Tuple{a, Tuple{_, Tuple{c, Tuple{d, e}}}}:
      Tuple{a, Tuple{n, (%Equal.sym(L.Supply, Re.spare(s2), Re.spare(s), es) : K.P2(Re.Count(_, t, p, o), K.P2(Su.Free(~L.Call, _, t), Re.Views(s2))); Tuple{c, Tuple{d, vs(e)}})}}

type Dig is Data:
  Dig{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held, n: U32, y: L.Shape, r: L.Us()}

def dig.know(q: Dig) -> Data:
  match q:
    case Dig{+s, +t, +h, n, y, _}:
      K.P2(Nodes(s, t, h), K.P2({Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, {L.Shape.users(y) == 0n : Nat}))

def dig.goal(q: Dig, +j: U32) -> Data:
  match q:
    case Dig{+s, +t, +h, +n, +y, _}:
      Re.Node.of(Rr.dug(s, n, y), I.sum(~L.Call, ~I.call.uses, t, j), h, j)

def dig.each(+q: Dig, +hs: dig.know(q), +j: U32) -> dig.goal(q, j):
  match q hs:
    case Dig{+s, +t, +h, +n, +y, _} Tuple{+old, Tuple{+hy, +hu}}:
      Rr.node.dug(s, I.sum(~L.Call, ~I.call.uses, t, j), h, n, y, j, hy, hu, Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, i), old, j))

def told.know(q: Dig) -> Data:
  match q:
    case Dig{+s, +t, +h, n, y, r}:
      K.P2(Nodes(s, t, h), K.P2({Rr.loose(s) == Con{n, r} : L.Us()}, {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}))

def told.goal(q: Dig, +j: U32) -> Data:
  match q:
    case Dig{+s, +t, +h, +n, +y, +r}:
      Re.Node.of(Rr.told(s, n, y, r), I.sum(~L.Call, ~I.call.uses, t, j), h, j)

def told.each(+q: Dig, +hs: told.know(q), +j: U32) -> told.goal(q, j):
  match q hs:
    case Dig{+s, +t, +h, +n, +y, +r} Tuple{+old, Tuple{+hl, +hy}}:
      Rr.node.told(s, I.sum(~L.Call, ~I.call.uses, t, j), h, n, y, r, j, hl, hy, Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, i), old, j))

# a node that is not there any longer
def shape.same(s: Re.Seen, -r: L.Us(), -j: U32) -> {Re.shape(Rr.dropped(s, r), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def bodies.same(s: Re.Seen, -r: L.Us(), +j: U32) -> {Re.bodies(Rr.dropped(s, r), j) == Re.bodies(s, j) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def lost.is(b: Bool, -s: Re.Seen, +n: U32, +j: U32, -z: Maybe<&2, Nat>, -u: Nat, +e: {U32.is_eq(n, j) == b : Bool}, +hy: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, h: W.Node.is(Re.shape(s, j), z, Nat.add(I.one_if(b), u))) -> W.Node.is(Re.shape(s, j), z, u):
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : W.Node.is(Re.shape(s, _), z, u)
      %Equal.sym(Maybe<&2, L.Shape>, Re.shape(s, n), None{}, hy) : W.Node.is(_, z, u)
      K.zero.succ({u == 0n : Nat}, u, Equal.sym(Nat, 1n+u, 0n, (%hy : W.Node.is(_, z, 1n+u); %Equal.sym(U32, n, j, Q.eq.of(n, j, e)) : W.Node.is(Re.shape(s, _), z, 1n+u); h)))
    case False{}:
      h

def lost.know(q: Dig) -> Data:
  match q:
    case Dig{+s, +t, +h, n, _, r}:
      K.P2(Nodes(s, t, h), K.P2({Rr.loose(s) == Con{n, r} : L.Us()}, {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}))

def lost.goal(q: Dig, +j: U32) -> Data:
  match q:
    case Dig{+s, +t, +h, _, _, +r}:
      Re.Node.of(Rr.dropped(s, r), I.sum(~L.Call, ~I.call.uses, t, j), h, j)

def lost.node(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +r: L.Us(), +j: U32, +hl: {Rr.loose(s) == Con{n, r} : L.Us()}, +hy: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, h0: Re.Node.of(s, x, h, j)) -> Re.Node.of(Rr.dropped(s, r), x, h, j):
  match h0:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(Rr.dropped(s, r), j), Re.shape(s, j), shape.same(s, r, j)) : W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(Rr.dropped(s, r), Re.owed(h, x, j), j));
          lost.is(U32.is_eq(n, j), s, n, j, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(Rr.dropped(s, r), Re.owed(h, x, j), j), {==}, hy,
            (%Rr.others.dropped(s, n, r, Re.owed(h, x, j), j, hl) : W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), _); a))),
        (%Equal.sym(Nat, Re.bodies(Rr.dropped(s, r), j), Re.bodies(s, j), bodies.same(s, r, j)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}

def lost.each(+q: Dig, +hs: lost.know(q), +j: U32) -> lost.goal(q, j):
  match q hs:
    case Dig{+s, +t, +h, +n, _, +r} Tuple{+old, Tuple{+hl, +hy}}:
      lost.node(s, I.sum(~L.Call, ~I.call.uses, t, j), h, n, r, j, hl, hy, Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, i), old, j))

# The steps
# ---------

# a block that is there was there, with the same children
def Fewer(-l: L.Link, -m: L.Link) -> Data:
  Ev.Every(j => Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(m, j)), Tc.bone(Unit{}, I.shape(l, j))))

type Few is Data:
  Few{l: L.Link, m: L.Link, n: L.Link}

def few.know(q: Few) -> Data:
  match q:
    case Few{l, m, n}:
      K.P2(Fewer(l, m), Fewer(m, n))

def few.goal(q: Few, +j: U32) -> Data:
  match q:
    case Few{l, _, n}:
      Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(n, j)), Tc.bone(Unit{}, I.shape(l, j)))

def few.each(+q: Few, +hs: few.know(q), +j: U32) -> few.goal(q, j):
  match q hs:
    case Few{+l, +m, +n} Tuple{+a, +b}:
      Tc.few.then(L.Shape, Tc.bone(Unit{}, I.shape(n, j)), Tc.bone(Unit{}, I.shape(m, j)), Tc.bone(Unit{}, I.shape(l, j)),
        Ev.out(i => Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(n, i)), Tc.bone(Unit{}, I.shape(m, i))), b, j), Ev.out(i => Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(m, i)), Tc.bone(Unit{}, I.shape(l, i))), a, j))

def fewer.then(+l: L.Link, +m: L.Link, +n: L.Link, +a: Fewer(l, m), +b: Fewer(m, n)) -> Fewer(l, n):
  Ev.in(~Few, ~few.know, ~few.goal, ~few.each, Few{l, m, n}, Tuple{a, b})

def fewer.know(q: Few) -> Data:
  match q:
    case Few{l, m, _}:
      {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}

def fewer.goal(q: Few, +j: U32) -> Data:
  match q:
    case Few{l, m, _}:
      Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(m, j)), Tc.bone(Unit{}, I.shape(l, j)))

def fewer.each(+q: Few, +h: fewer.know(q), +j: U32) -> fewer.goal(q, j):
  match q:
    case Few{+l, +m, _}:
      Tc.few.eq(L.Shape, Tc.bone(Unit{}, I.shape(m, j)), Tc.bone(Unit{}, I.shape(l, j)), Equal.cong(L.Dict(L.Shape), Maybe<&2, L.Shape>, z => Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, z, j)), L.Link.shapes(m), L.Link.shapes(l), h))

def fewer.eq(+l: L.Link, +m: L.Link, +h: {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}) -> Fewer(l, m):
  Ev.in(~Few, ~fewer.know, ~fewer.goal, ~fewer.each, Few{l, m, m}, h)

def Kept(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat) -> Data:
  K.P2(St.Fine(m, q, cs, p, o), K.P2({hush(m) == hush(l) : Hush}, Fewer(l, m)))

def kept.few(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, g: Kept(l, m, q, cs, p, o)) -> Fewer(l, m):
  match g:
    case Tuple{_, Tuple{_, a}}:
      a

def kept.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, e: {hush(a) == hush(l) : Hush}, +w: Fewer(l, a), g: Kept(a, m, q, cs, p, o)) -> Kept(l, m, q, cs, p, o):
  match g:
    case Tuple{f, Tuple{d, +u}}:
      Tuple{f, Tuple{Equal.trans(Hush, hush(m), hush(a), hush(l), d, e), fewer.then(l, a, m, w, u)}}

def kept.fine(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, g: Kept(l, m, q, cs, p, o)) -> St.Fine(m, q, cs, p, o):
  match g:
    case Tuple{f, _}:
      f

def kept.hush(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, g: Kept(l, m, q, cs, p, o)) -> {hush(m) == hush(l) : Hush}:
  match g:
    case Tuple{_, Tuple{e, _}}:
      e

# m looks as l, and its counts are right
def kept.of(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +e: {hush(m) == hush(l) : Hush}, hn: Lo.Same.nodes(l, m), hk: Lo.Same.kids(l, m), +w: Fewer(l, m), f: St.Fine(l, q, cs, p, o), t: Re.Table(Re.seen(l), L.Link.calls(l), St.Mid.h(q), p, o) -> Re.Table(Re.seen(m), L.Link.calls(m), St.Mid.h(q), p, o)) ->
  Kept(l, m, q, cs, p, o):
  match f:
    case Tuple{+old, Tuple{r, g}}:
      Tuple{Tuple{Al.alike(l, St.Mid.d(q), St.Mid.g(q), m, cs, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, alike(l, m, e, hn, hk)), Tuple{t(r), fitted(l, m, e, g)}}, Tuple{e, w}}

# Nothing but fields that nobody asks for
# ---------------------------------------

type Duo is Data:
  Duo{l: L.Link, m: L.Link}

def duo.know(q: Duo) -> Data:
  match q:
    case Duo{l, m}:
      {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}

def nodes.goal(q: Duo, +j: U32) -> Data:
  match q:
    case Duo{l, m}:
      {I.l.node(m, j) == I.l.node(l, j) : Bool}

def nodes.each(+q: Duo, +h: duo.know(q), +j: U32) -> nodes.goal(q, j):
  match q:
    case Duo{+l, +m}:
      At.node.eq(l, m, j, h)

type Trio is Data:
  Trio{l: L.Link, m: L.Link, j: U32}

def trio.know(q: Trio) -> Data:
  match q:
    case Trio{l, m, _}:
      {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}

def kids.goal(q: Trio, +k: U32) -> Data:
  match q:
    case Trio{l, m, j}:
      {I.l.kid(m, j, k) == I.l.kid(l, j, k) : Bool}

def kids.each(+q: Trio, +h: trio.know(q), +k: U32) -> kids.goal(q, k):
  match q:
    case Trio{+l, +m, +j}:
      At.kid.eq(l, m, j, k, h)

def rows.goal(q: Duo, +j: U32) -> Data:
  match q:
    case Duo{l, m}:
      Ev.Every(k => {I.l.kid(m, j, k) == I.l.kid(l, j, k) : Bool})

def rows.each(+q: Duo, +h: duo.know(q), +j: U32) -> rows.goal(q, j):
  match q:
    case Duo{+l, +m}:
      Ev.in(~Trio, ~trio.know, ~kids.goal, ~kids.each, Trio{l, m, j}, h)

def nodes.eq(+l: L.Link, +m: L.Link, +h: {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}) -> Lo.Same.nodes(l, m):
  Ev.in(~Duo, ~duo.know, ~nodes.goal, ~nodes.each, Duo{l, m}, h)

def kids.eq(+l: L.Link, +m: L.Link, +h: {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}) -> Lo.Same.kids(l, m):
  Ev.in(~Duo, ~duo.know, ~rows.goal, ~rows.each, Duo{l, m}, h)

def seen.shapes(s: Re.Seen) -> L.Dict(L.Shape):
  match s:
    case Re.Seen{a, _, _, _, _, _, _, _, _, _, _, _, _}:
      a

def shapes.eq(+l: L.Link, +m: L.Link, e: {Re.seen(m) == Re.seen(l) : Re.Seen}) -> {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  Equal.cong(Re.Seen, L.Dict(L.Shape), z => seen.shapes(z), Re.seen(m), Re.seen(l), e)

def kept.same(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +e: {hush(m) == hush(l) : Hush}, +es: {Re.seen(m) == Re.seen(l) : Re.Seen}, f: St.Fine(l, q, cs, p, o)) -> Kept(l, m, q, cs, p, o):
  +h = {shapes.eq(l, m, es) : {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}}
  kept.of(l, m, q, cs, p, o, e, nodes.eq(l, m, h), kids.eq(l, m, h), fewer.eq(l, m, h), f, t => (%Equal.sym(Re.Seen, Re.seen(m), Re.seen(l), es) : Re.Table(_, L.Link.calls(m), St.Mid.h(q), p, o);
    %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), calls.eq(l, m, e)) : Re.Table(Re.seen(l), _, St.Mid.h(q), p, o); t))

def kept.self(+l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, f: St.Fine(l, q, cs, p, o)) -> Kept(l, l, q, cs, p, o):
  Tuple{f, Tuple{{==}, fewer.eq(l, l, {==})}}

# A node that may be given up
# ---------------------------

def drops.hush(l: L.Link, w: L.Who, -xs: L.Us()) -> {hush(L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), xs))) == hush(l) : Hush}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def drops.kept(s: L.Side, -xs: L.Us()) -> {Re.kept(L.Side.with_drops(s, xs)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def drops(+l: L.Link, +w: L.Who, +xs: L.Us(), +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), xs)), q, cs, p, o):
  kept.same(l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), xs)), q, cs, p, o, drops.hush(l, w, xs), Re.set.seen(l, w, L.Side.with_drops(L.Link.side(l, w), xs), drops.kept(L.Link.side(l, w), xs)), f)

def offer.drop(b: Bool, +l: L.Link, +w: L.Who, +n: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.offer_drop(b, l, w, n), q, cs, p, o):
  match b:
    case True{}:
      drops(l, w, Con{n, L.Side.drops(L.Link.side(l, w))}, q, cs, p, o, f)
    case False{}:
      kept.self(l, q, cs, p, o, f)

def set.shapes(+l: L.Link, b: Bool, +w: L.Who, +n: U32) -> {L.Link.shapes(L.Link.offer_drop(b, l, w, n)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match b:
    case True{}:
      At.set.shapes(l, w, L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}))
    case False{}:
      {==}

def drop.shape(+l: L.Link, +w: L.Who, +n: U32, -m: Maybe<&2, L.Shape>, h: {I.shape(l, n) == m : Maybe<&2, L.Shape>}) -> {I.shape(L.Link.drop_from(l, w, n), n) == m : Maybe<&2, L.Shape>}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(L.Link.drop_from(l, w, n)), L.Link.shapes(l), set.shapes(l, L.Link.holds(l, w, n), w, n)) : {Tr.Tree.get(~L.Shape, _, n) == m : Maybe<&2, L.Shape>}
  h

# A node is buried
# ----------------

def bury.hush(l: L.Link, -n: U32, y: L.Shape) -> {hush(L.Link.bury(Some{y}, l, n)) == hush(l) : Hush}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def dug.spare(s: Re.Seen, -n: U32, -y: L.Shape) -> {Re.spare(Rr.dug(s, n, y)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dug.views(s: Re.Seen, -n: U32, -y: L.Shape, h: Re.Views(s)) -> Re.Views(Rr.dug(s, n, y)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def nodes.of(+s: Re.Seen, -t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, r: Re.Table(s, t, h, p, o)) -> Nodes(s, t, h):
  match r:
    case Tuple{_, Tuple{n, _}}:
      n

type Again is Data:
  Again{l: L.Link, n: U32, y: L.Shape, r: L.Us(), j: U32}

def again.know(q: Again) -> Data:
  match q:
    case Again{l, n, y, _, _}:
      {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}

def few.if(b: Bool, -t: L.Dict(L.Shape), +n: U32, +j: U32, y: L.Shape, -u: Maybe<&2, L.Shape>, m: Maybe<&2, L.Shape>, e: {U32.is_eq(n, j) == b : Bool}, h: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}, hm: {m == Tr.Tree.get(~L.Shape, t, j) : Maybe<&2, L.Shape>}, hu: Tc.Few(L.Shape, Tc.bone(Unit{}, u), Tc.bone(Unit{}, Some{y}))) ->
  Tc.Few(L.Shape, Tc.bone(Unit{}, Tb.pick(L.Shape, b, u, m)), Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, t, j))):
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : Tc.Few(L.Shape, Tc.bone(Unit{}, u), Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, t, _)))
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, t, n), Some{y}, h) : Tc.Few(L.Shape, Tc.bone(Unit{}, u), Tc.bone(Unit{}, _))
      hu
    case False{}:
      Tc.few.eq(L.Shape, Tc.bone(Unit{}, m), Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, t, j)), Equal.cong(Maybe<&2, L.Shape>, Maybe<&2, L.Shape>, z => Tc.bone(Unit{}, z), m, Tr.Tree.get(~L.Shape, t, j), hm))

def bury.shapes(l: L.Link, +n: U32, y: L.Shape) -> {L.Link.shapes(L.Link.bury(Some{y}, l, n)) == Tr.Tree.del(~L.Shape, L.Link.shapes(l), n) : L.Dict(L.Shape)}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def bury.few(q: Again, +j: U32) -> Data:
  match q:
    case Again{+l, +n, +y, _, _}:
      Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(L.Link.bury(Some{y}, l, n), j)), Tc.bone(Unit{}, I.shape(l, j)))

def bury.few.each(+q: Again, +h: again.know(q), +j: U32) -> bury.few(q, j):
  match q:
    case Again{+l, +n, +y, _, _}:
      %Equal.sym(L.Dict(L.Shape), L.Link.shapes(L.Link.bury(Some{y}, l, n)), Tr.Tree.del(~L.Shape, L.Link.shapes(l), n), bury.shapes(l, n, y)) : Tc.Few(L.Shape, Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, _, j)), Tc.bone(Unit{}, I.shape(l, j)))
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tr.Tree.del(~L.Shape, L.Link.shapes(l), n), j), Tb.pick(L.Shape, U32.is_eq(n, j), None{}, I.shape(l, j)), Tb.dict.del(~L.Shape, L.Link.shapes(l), n, j)) :
        Tc.Few(L.Shape, Tc.bone(Unit{}, _), Tc.bone(Unit{}, I.shape(l, j)))
      few.if(U32.is_eq(n, j), L.Link.shapes(l), n, j, y, None{}, I.shape(l, j), {==}, h, {==}, Unit{})

def buried(+l: L.Link, +n: U32, +y: L.Shape, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, +hu: {L.Shape.users(y) == 0n : Nat}, hf: Un.Free(l, n), ha: Un.Alone(l, n), f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.bury(Some{y}, l, n), q, cs, p, o):
  match f:
    case Tuple{+old, Tuple{+r, g}}:
      +m = {L.Link.bury(Some{y}, l, n) : L.Link}
      +e = {bury.hush(l, n, y) : {hush(m) == hush(l) : Hush}}
      +s = {Re.seen(l) : Re.Seen}
      +t = {L.Link.calls(l) : L.Dict(L.Call)}
      Tuple{Tuple{Bu.bury(l, St.Mid.d(q), St.Mid.g(q), n, y, cs, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, hf, ha),
          Tuple{(%Equal.sym(Re.Seen, Re.seen(m), Rr.dug(s, n, y), Rr.bury.seen(l, n, y)) : Re.Table(_, L.Link.calls(m), St.Mid.h(q), p, o);
              %Equal.sym(L.Dict(L.Call), L.Link.calls(m), t, calls.eq(l, m, e)) : Re.Table(Rr.dug(s, n, y), _, St.Mid.h(q), p, o);
              table.with(s, Rr.dug(s, n, y), t, St.Mid.h(q), p, o, dug.spare(s, n, y), v => dug.views(s, n, y, v),
                Ev.in(~Dig, ~dig.know, ~dig.goal, ~dig.each, Dig{s, t, St.Mid.h(q), n, y, Nil{}}, Tuple{nodes.of(s, t, St.Mid.h(q), p, o, r), Tuple{hy, hu}}), r)),
            fitted(l, m, e, g)}}, Tuple{e, Ev.in(~Again, ~again.know, ~bury.few, ~bury.few.each, Again{l, n, y, Nil{}, 0}, hy)}}

def node.at(-l: L.Link, +q: St.Mid, -cs: L.Us(), -p: Nat, -o: Nat, +n: U32, f: St.Fine(l, q, cs, p, o)) -> Re.Node.of(Re.seen(l), Re.users(l, n), St.Mid.h(q), n):
  match f:
    case Tuple{_, Tuple{Tuple{_, Tuple{a, _}}, _}}:
      Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), St.Mid.h(q), j), a, n)

def zero.of(+l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +n: U32, y: L.Shape, hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, hu: {L.Shape.users(y) == 0n : Nat}, f: St.Fine(l, q, cs, p, o)) -> Rl.Zero(Rl.all(l, Re.owed(St.Mid.h(q), Re.users(l, n), n), n)):
  Equal.trans(Nat, Rl.all(l, Re.owed(St.Mid.h(q), Re.users(l, n), n), n), L.Shape.users(y), 0n,
    Equal.sym(Nat, L.Shape.users(y), Rl.all(l, Re.owed(St.Mid.h(q), Re.users(l, n), n), n),
      Rl.users.is(I.shape(l, n), y, Tr.Tree.get(~Nat, Re.Held.h(St.Mid.h(q)), n), Rl.all(l, Re.owed(St.Mid.h(q), Re.users(l, n), n), n), hy,
        K.p2.fst(W.Node.is(I.shape(l, n), Tr.Tree.get(~Nat, Re.Held.h(St.Mid.h(q)), n), Rl.all(l, Re.owed(St.Mid.h(q), Re.users(l, n), n), n)), {Re.bodies(Re.seen(l), n) == I.one_if(L.Dict.has(~Nat, Re.Held.h(St.Mid.h(q)), n)) : Nat}, node.at(l, q, cs, p, o, n, f)))), hu)

def alone.of(a: Bool, b: Bool, c: Bool, h: {(a || b) || c == False{} : Bool}) -> K.P2(Un.So(Bool.not(a)), K.P2(Un.So(Bool.not(b)), Un.So(Bool.not(c)))):
  match a b c:
    case False{} False{} False{}:
      Tuple{{==}, Tuple{{==}, {==}}}
    case True{} _ _:
      K.ft(K.P2(Un.So(False{}), K.P2(Un.So(Bool.not(b)), Un.So(Bool.not(c)))), h)
    case False{} True{} _:
      K.ft(K.P2(Un.So(True{}), K.P2(Un.So(False{}), Un.So(Bool.not(c)))), h)
    case False{} False{} True{}:
      K.ft(K.P2(Un.So(True{}), K.P2(Un.So(True{}), Un.So(False{}))), h)

def alone.is(+l: L.Link, +n: U32, h: K.P2(Un.So(Bool.not(L.Link.holds(l, L.Who.one{}, n))), K.P2(Un.So(Bool.not(L.Link.holds(l, L.Who.two{}, n))), Un.So(Bool.not(L.Link.holds(l, L.Who.out{}, n)))))) -> Un.Alone(l, n):
  match h:
    case Tuple{a, Tuple{b, c}}:
      W.Three{a, b, c}

def settle.if(b: Bool, +l: L.Link, +n: U32, +y: L.Shape, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, +hu: {L.Shape.users(y) == 0n : Nat},
  e: {(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n)) || L.Link.holds(l, L.Who.out{}, n) == b : Bool}, +f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.settle.if(b, l, n), q, cs, p, o):
  match b:
    case True{}:
      kept.self(l, q, cs, p, o, f)
    case False{}:
      %Equal.sym(Maybe<&2, L.Shape>, I.shape(l, n), Some{y}, hy) : Kept(l, L.Link.bury(_, l, n), q, cs, p, o)
      buried(l, n, y, q, cs, p, o, hy, hu, Rl.free(l, St.Mid.h(q), n, zero.of(l, q, cs, p, o, n, y, hy, hu, f)),
        alone.is(l, n, alone.of(L.Link.holds(l, L.Who.one{}, n), L.Link.holds(l, L.Who.two{}, n), L.Link.holds(l, L.Who.out{}, n), e)), f)

# a node with no users is buried when nobody holds it
def settle(+l: L.Link, +n: U32, +y: L.Shape, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, hu: {L.Shape.users(y) == 0n : Nat}, +f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.settle(l, n), q, cs, p, o):
  settle.if((L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n)) || L.Link.holds(l, L.Who.out{}, n), l, n, y, q, cs, p, o, hy, hu, {==}, f)

def unused(b: Bool, +l: L.Link, +n: U32, +y: L.Shape, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, hu: {b == False{} : Bool} -> {L.Shape.users(y) == 0n : Nat}, +f: St.Fine(l, q, cs, p, o)) ->
  Kept(l, L.Link.unused(b, l, n), q, cs, p, o):
  match b:
    case True{}:
      kept.self(l, q, cs, p, o, f)
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b2 = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      +c = {L.Link.drop_from(b2, L.Who.out{}, n) : L.Link}
      +ga = {offer.drop(L.Link.holds(l, L.Who.one{}, n), l, L.Who.one{}, n, q, cs, p, o, f) : Kept(l, a, q, cs, p, o)}
      +gb = {offer.drop(L.Link.holds(a, L.Who.two{}, n), a, L.Who.two{}, n, q, cs, p, o, kept.fine(l, a, q, cs, p, o, ga)) : Kept(a, b2, q, cs, p, o)}
      +gc = {offer.drop(L.Link.holds(b2, L.Who.out{}, n), b2, L.Who.out{}, n, q, cs, p, o, kept.fine(a, b2, q, cs, p, o, gb)) : Kept(b2, c, q, cs, p, o)}
      kept.then(l, a, L.Link.settle(c, n), q, cs, p, o, kept.hush(l, a, q, cs, p, o, ga), kept.few(l, a, q, cs, p, o, ga), kept.then(a, b2, L.Link.settle(c, n), q, cs, p, o, kept.hush(a, b2, q, cs, p, o, gb), kept.few(a, b2, q, cs, p, o, gb),
        kept.then(b2, c, L.Link.settle(c, n), q, cs, p, o, kept.hush(b2, c, q, cs, p, o, gc), kept.few(b2, c, q, cs, p, o, gc),
          settle(c, n, y, q, cs, p, o, drop.shape(b2, L.Who.out{}, n, Some{y}, drop.shape(a, L.Who.two{}, n, Some{y}, drop.shape(l, L.Who.one{}, n, Some{y}, hy))), hu({==}), kept.fine(b2, c, q, cs, p, o, gc)))))

def is.used(y: L.Shape, h: {L.Shape.is_used(Some{y}) == False{} : Bool}) -> {L.Shape.users(y) == 0n : Nat}:
  match y:
    case L.Shape{_, _, 0n}:
      {==}
    case L.Shape{_, _, 1n+k}:
      K.ft({1n+k == 0n : Nat}, h)

def unheld.if(b: Bool, m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hm: {I.shape(l, n) == m : Maybe<&2, L.Shape>}, +e: {L.Shape.is_used(m) == b : Bool}, +f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.unheld.if(b, l, n), q, cs, p, o):
  match b m:
    case True{} _:
      kept.self(l, q, cs, p, o, f)
    case False{} None{}:
      K.ft(Kept(l, L.Link.settle(l, n), q, cs, p, o), e)
    case False{} Some{+y}:
      settle(l, n, y, q, cs, p, o, hm, is.used(y, e), f)

# a side does not hold the node any longer
def unheld(+l: L.Link, +n: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.unheld(l, n), q, cs, p, o):
  unheld.if(L.Shape.is_used(I.shape(l, n)), I.shape(l, n), l, n, q, cs, p, o, {==}, {==}, f)

def unheld.all(ns: L.Us(), +l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.unheld_all(ns, l), q, cs, p, o):
  match ns:
    case Nil{}:
      kept.self(l, q, cs, p, o, f)
    case Con{+n, +rest}:
      +g = {unheld(l, n, q, cs, p, o, f) : Kept(l, L.Link.unheld(l, n), q, cs, p, o)}
      kept.then(l, L.Link.unheld(l, n), L.Link.unheld_all(rest, L.Link.unheld(l, n)), q, cs, p, o, kept.hush(l, L.Link.unheld(l, n), q, cs, p, o, g), kept.few(l, L.Link.unheld(l, n), q, cs, p, o, g), unheld.all(rest, L.Link.unheld(l, n), q, cs, p, o, kept.fine(l, L.Link.unheld(l, n), q, cs, p, o, g)))

# The losses are counted
# ----------------------

def pop(l: L.Link, r: L.Us()) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, _, gone}:
      L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, r, gone}

def next.of(ns: L.Us(), l: L.Link) -> L.Loose:
  match ns:
    case Con{n, r}:
      L.Loose{pop(l, r), Some{n}}
    case Nil{}:
      L.Loose{l, None{}}

def next.is(l: L.Link) -> {L.Link.next_loose(l) == next.of(L.Link.loose(l), l) : L.Loose}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}:
      {==}

def pop.hush(l: L.Link, -r: L.Us()) -> {hush(pop(l, r)) == hush(l) : Hush}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pop.seen(l: L.Link, -r: L.Us()) -> {Re.seen(pop(l, r)) == Rr.dropped(Re.seen(l), r) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pop.shapes(l: L.Link, -r: L.Us()) -> {L.Link.shapes(pop(l, r)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def loose.is(l: L.Link) -> {Rr.loose(Re.seen(l)) == L.Link.loose(l) : L.Us()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dropped.spare(s: Re.Seen, -r: L.Us()) -> {Re.spare(Rr.dropped(s, r)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dropped.views(s: Re.Seen, -r: L.Us(), h: Re.Views(s)) -> Re.Views(Rr.dropped(s, r)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def told.spare(s: Re.Seen, -n: U32, -y: L.Shape, -r: L.Us()) -> {Re.spare(Rr.told(s, n, y, r)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def told.views(s: Re.Seen, -n: U32, -y: L.Shape, -r: L.Us(), h: Re.Views(s)) -> Re.Views(Rr.told(s, n, y, r)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

# n: a node that is gone
def lost(+l: L.Link, +n: U32, +r: L.Us(), +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hl: {L.Link.loose(l) == Con{n, r} : L.Us()}, +hy: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, f: St.Fine(l, q, cs, p, o)) -> Kept(l, pop(l, r), q, cs, p, o):
  +m = {pop(l, r) : L.Link}
  +s = {Re.seen(l) : Re.Seen}
  +t = {L.Link.calls(l) : L.Dict(L.Call)}
  +e = {pop.hush(l, r) : {hush(m) == hush(l) : Hush}}
  kept.of(l, m, q, cs, p, o, e, nodes.eq(l, m, pop.shapes(l, r)), kids.eq(l, m, pop.shapes(l, r)), fewer.eq(l, m, pop.shapes(l, r)), f, +z => (%Equal.sym(Re.Seen, Re.seen(m), Rr.dropped(s, r), pop.seen(l, r)) : Re.Table(_, L.Link.calls(m), St.Mid.h(q), p, o);
    %Equal.sym(L.Dict(L.Call), L.Link.calls(m), t, calls.eq(l, m, e)) : Re.Table(Rr.dropped(s, r), _, St.Mid.h(q), p, o);
    table.with(s, Rr.dropped(s, r), t, St.Mid.h(q), p, o, dropped.spare(s, r), v => dropped.views(s, r, v),
      Ev.in(~Dig, ~lost.know, ~lost.goal, ~lost.each, Dig{s, t, St.Mid.h(q), n, L.Shape{Nil{}, 0n, 0n}, r}, Tuple{nodes.of(s, t, St.Mid.h(q), p, o, z), Tuple{Equal.trans(L.Us(), Rr.loose(s), L.Link.loose(l), Con{n, r}, loose.is(l), hl), hy}}), z)))

def recount(l: L.Link, +n: U32, y: L.Shape, r: L.Us()) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, _, gone}:
      L.Link{main, cap, slots, names, Tr.Tree.add(~L.Shape, shapes, n, Rr.fewer(y)), calls, one, two, out, places, ask, asked, r, gone}

def recount.hush(l: L.Link, -n: U32, -y: L.Shape, -r: L.Us()) -> {hush(recount(l, n, y, r)) == hush(l) : Hush}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def recount.seen(l: L.Link, +n: U32, +y: L.Shape, -r: L.Us()) -> {Re.seen(recount(l, n, y, r)) == Rr.told(Re.seen(l), n, y, r) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def recount.shapes(l: L.Link, +n: U32, +y: L.Shape, -r: L.Us()) -> {L.Link.shapes(recount(l, n, y, r)) == Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y)) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# what a recount leaves of the nodes
def again.node(q: Again, +j: U32) -> Data:
  match q:
    case Again{+l, +n, +y, +r, _}:
      {I.l.node(recount(l, n, y, r), j) == I.l.node(l, j) : Bool}

def again.node.each(+q: Again, +h: again.know(q), +j: U32) -> again.node(q, j):
  match q:
    case Again{+l, +n, +y, +r, _}:
      %Equal.sym(L.Dict(L.Shape), L.Link.shapes(recount(l, n, y, r)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y)), recount.shapes(l, n, y, r)) : {L.Dict.has(~L.Shape, _, j) == I.l.node(l, j) : Bool}
      Rr.some.add(L.Link.shapes(l), n, j, y, Rr.fewer(y), h)

def kids.fewer(y: L.Shape) -> {L.Shape.kids(Rr.fewer(y)) == L.Shape.kids(y) : L.Us()}:
  match y:
    case L.Shape{_, _, _}:
      {==}

def kid.if(b: Bool, -t: L.Dict(L.Shape), +n: U32, +j: U32, -y: L.Shape, -z: L.Shape, -k: U32, e: {U32.is_eq(n, j) == b : Bool}, h: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}, g: {L.Shape.kids(z) == L.Shape.kids(y) : L.Us()}) ->
  {I.there(L.Shape, Tb.pick(L.Shape, b, Some{z}, Tr.Tree.get(~L.Shape, t, j)), x => I.has(L.Shape.kids(x), k)) == I.there(L.Shape, Tr.Tree.get(~L.Shape, t, j), x => I.has(L.Shape.kids(x), k)) : Bool}:
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : {I.has(L.Shape.kids(z), k) == I.there(L.Shape, Tr.Tree.get(~L.Shape, t, _), x => I.has(L.Shape.kids(x), k)) : Bool}
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, t, n), Some{y}, h) : {I.has(L.Shape.kids(z), k) == I.there(L.Shape, _, x => I.has(L.Shape.kids(x), k)) : Bool}
      Equal.cong(L.Us(), Bool, u => I.has(u, k), L.Shape.kids(z), L.Shape.kids(y), g)
    case False{}:
      {==}

def again.kid(q: Again, +k: U32) -> Data:
  match q:
    case Again{+l, +n, +y, +r, +j}:
      {I.l.kid(recount(l, n, y, r), j, k) == I.l.kid(l, j, k) : Bool}

def again.kid.each(+q: Again, +h: again.know(q), +k: U32) -> again.kid(q, k):
  match q:
    case Again{+l, +n, +y, +r, +j}:
      %Equal.sym(L.Dict(L.Shape), L.Link.shapes(recount(l, n, y, r)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y)), recount.shapes(l, n, y, r)) : {I.there(L.Shape, Tr.Tree.get(~L.Shape, _, j), x => I.has(L.Shape.kids(x), k)) == I.l.kid(l, j, k) : Bool}
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y)), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{Rr.fewer(y)}, I.shape(l, j)), Tb.dict.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y), j)) :
        {I.there(L.Shape, _, x => I.has(L.Shape.kids(x), k)) == I.l.kid(l, j, k) : Bool}
      kid.if(U32.is_eq(n, j), L.Link.shapes(l), n, j, y, Rr.fewer(y), k, {==}, h, kids.fewer(y))

def again.row(q: Again, +j: U32) -> Data:
  match q:
    case Again{+l, +n, +y, +r, _}:
      Ev.Every(k => {I.l.kid(recount(l, n, y, r), j, k) == I.l.kid(l, j, k) : Bool})

def again.row.each(+q: Again, +h: again.know(q), +j: U32) -> again.row(q, j):
  match q:
    case Again{+l, +n, +y, +r, _}:
      Ev.in(~Again, ~again.know, ~again.kid, ~again.kid.each, Again{l, n, y, r, j}, h)

def bone.fewer(y: L.Shape) -> {Tc.bone(Unit{}, Some{Rr.fewer(y)}) == Tc.bone(Unit{}, Some{y}) : Maybe<&2, L.Shape>}:
  match y:
    case L.Shape{_, _, _}:
      {==}

def again.few(q: Again, +j: U32) -> Data:
  match q:
    case Again{+l, +n, +y, +r, _}:
      Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(recount(l, n, y, r), j)), Tc.bone(Unit{}, I.shape(l, j)))

def again.few.each(+q: Again, +h: again.know(q), +j: U32) -> again.few(q, j):
  match q:
    case Again{+l, +n, +y, +r, _}:
      %Equal.sym(L.Dict(L.Shape), L.Link.shapes(recount(l, n, y, r)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y)), recount.shapes(l, n, y, r)) : Tc.Few(L.Shape, Tc.bone(Unit{}, Tr.Tree.get(~L.Shape, _, j)), Tc.bone(Unit{}, I.shape(l, j)))
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y)), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{Rr.fewer(y)}, I.shape(l, j)), Tb.dict.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y), j)) :
        Tc.Few(L.Shape, Tc.bone(Unit{}, _), Tc.bone(Unit{}, I.shape(l, j)))
      few.if(U32.is_eq(n, j), L.Link.shapes(l), n, j, y, Some{Rr.fewer(y)}, I.shape(l, j), {==}, h, {==}, Tc.few.eq(L.Shape, Tc.bone(Unit{}, Some{Rr.fewer(y)}), Tc.bone(Unit{}, Some{y}), bone.fewer(y)))

def recounted(+l: L.Link, +n: U32, +y: L.Shape, +r: L.Us(), +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hl: {L.Link.loose(l) == Con{n, r} : L.Us()}, +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, f: St.Fine(l, q, cs, p, o)) -> Kept(l, recount(l, n, y, r), q, cs, p, o):
  +m = {recount(l, n, y, r) : L.Link}
  +s = {Re.seen(l) : Re.Seen}
  +t = {L.Link.calls(l) : L.Dict(L.Call)}
  +e = {recount.hush(l, n, y, r) : {hush(m) == hush(l) : Hush}}
  kept.of(l, m, q, cs, p, o, e, Ev.in(~Again, ~again.know, ~again.node, ~again.node.each, Again{l, n, y, r, 0}, hy), Ev.in(~Again, ~again.know, ~again.row, ~again.row.each, Again{l, n, y, r, 0}, hy), Ev.in(~Again, ~again.know, ~again.few, ~again.few.each, Again{l, n, y, r, 0}, hy), f,
    +z => (%Equal.sym(Re.Seen, Re.seen(m), Rr.told(s, n, y, r), recount.seen(l, n, y, r)) : Re.Table(_, L.Link.calls(m), St.Mid.h(q), p, o);
      %Equal.sym(L.Dict(L.Call), L.Link.calls(m), t, calls.eq(l, m, e)) : Re.Table(Rr.told(s, n, y, r), _, St.Mid.h(q), p, o);
      table.with(s, Rr.told(s, n, y, r), t, St.Mid.h(q), p, o, told.spare(s, n, y, r), v => told.views(s, n, y, r, v),
        Ev.in(~Dig, ~told.know, ~told.goal, ~told.each, Dig{s, t, St.Mid.h(q), n, y, r}, Tuple{nodes.of(s, t, St.Mid.h(q), p, o, z), Tuple{Equal.trans(L.Us(), Rr.loose(s), L.Link.loose(l), Con{n, r}, loose.is(l), hl), hy}}), z)))

def last.user(u: Nat, h: {Nat.is_lt(1n, u) == False{} : Bool}) -> {Nat.sub(u, 1n) == 0n : Nat}:
  match u:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 2n+w:
      K.ft({Nat.sub(2n+w, 1n) == 0n : Nat}, h)

def fewer.users(y: L.Shape, h: {Nat.is_lt(1n, L.Shape.users(y)) == False{} : Bool}) -> {L.Shape.users(Rr.fewer(y)) == 0n : Nat}:
  match y:
    case L.Shape{_, _, users}:
      last.user(users, h)

def fewer.is(y: L.Shape) -> {L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n)) == Rr.fewer(y) : L.Shape}:
  match y:
    case L.Shape{_, _, _}:
      {==}

def recount.is(l: L.Link, +n: U32, +y: L.Shape, -r: L.Us()) -> {L.Link.with_shapes(pop(l, r), Tr.Tree.add(~L.Shape, L.Link.shapes(pop(l, r)), n, Rr.fewer(y))) == recount(l, n, y, r) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def recount.shape(+l: L.Link, +n: U32, +y: L.Shape, -r: L.Us()) -> {I.shape(recount(l, n, y, r), n) == Some{Rr.fewer(y)} : Maybe<&2, L.Shape>}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(recount(l, n, y, r)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y)), recount.shapes(l, n, y, r)) : {Tr.Tree.get(~L.Shape, _, n) == Some{Rr.fewer(y)} : Maybe<&2, L.Shape>}
  Tp.get.same(~L.Shape, L.Link.shapes(l), n, Rr.fewer(y))

def uncount(m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32, +r: L.Us(), +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hl: {L.Link.loose(l) == Con{n, r} : L.Us()}, +hm: {I.shape(l, n) == m : Maybe<&2, L.Shape>}, +f: St.Fine(l, q, cs, p, o)) ->
  Kept(l, L.Link.uncount(m, pop(l, r), n), q, cs, p, o):
  match m:
    case None{}:
      lost(l, n, r, q, cs, p, o, hl, hm, f)
    case Some{+y}:
      +a = {recount(l, n, y, r) : L.Link}
      +b = {Nat.is_lt(1n, L.Shape.users(y)) : Bool}
      +g = {recounted(l, n, y, r, q, cs, p, o, hl, hm, f) : Kept(l, a, q, cs, p, o)}
      %Equal.sym(L.Shape, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n)), Rr.fewer(y), fewer.is(y)) : Kept(l, L.Link.unused(b, L.Link.with_shapes(pop(l, r), Tr.Tree.add(~L.Shape, L.Link.shapes(pop(l, r)), n, _)), n), q, cs, p, o)
      %Equal.sym(L.Link, L.Link.with_shapes(pop(l, r), Tr.Tree.add(~L.Shape, L.Link.shapes(pop(l, r)), n, Rr.fewer(y))), a, recount.is(l, n, y, r)) : Kept(l, L.Link.unused(b, _, n), q, cs, p, o)
      kept.then(l, a, L.Link.unused(b, a, n), q, cs, p, o, kept.hush(l, a, q, cs, p, o, g), kept.few(l, a, q, cs, p, o, g), unused(b, a, n, Rr.fewer(y), q, cs, p, o, recount.shape(l, n, y, r), e => fewer.users(y, e), kept.fine(l, a, q, cs, p, o, g)))

def counted(ns: L.Us(), +l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, more: L.Link -> L.Link, +hl: {L.Link.loose(l) == ns : L.Us()}, +f: St.Fine(l, q, cs, p, o), ih: @+a: L.Link -> St.Fine(a, q, cs, p, o) -> Kept(a, more(a), q, cs, p, o)) ->
  Kept(l, L.Loose.then(next.of(ns, l), more), q, cs, p, o):
  match ns:
    case Nil{}:
      kept.self(l, q, cs, p, o, f)
    case Con{+n, +r}:
      +a = {L.Link.uncount(I.shape(pop(l, r), n), pop(l, r), n) : L.Link}
      +hs = {Equal.cong(L.Dict(L.Shape), Maybe<&2, L.Shape>, z => Tr.Tree.get(~L.Shape, z, n), L.Link.shapes(pop(l, r)), L.Link.shapes(l), pop.shapes(l, r)) : {I.shape(pop(l, r), n) == I.shape(l, n) : Maybe<&2, L.Shape>}}
      +g = {(%Equal.sym(Maybe<&2, L.Shape>, I.shape(pop(l, r), n), I.shape(l, n), hs) : Kept(l, L.Link.uncount(_, pop(l, r), n), q, cs, p, o); uncount(I.shape(l, n), l, n, r, q, cs, p, o, hl, {==}, f)) : Kept(l, a, q, cs, p, o)}
      kept.then(l, a, more(a), q, cs, p, o, kept.hush(l, a, q, cs, p, o, g), kept.few(l, a, q, cs, p, o, g), ih(a, kept.fine(l, a, q, cs, p, o, g)))

def count(n: Nat, +l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.count(n, l), q, cs, p, o):
  match n:
    case 0n:
      kept.self(l, q, cs, p, o, f)
    case 1n++m:
      %Equal.sym(L.Loose, L.Link.next_loose(l), next.of(L.Link.loose(l), l), next.is(l)) : Kept(l, L.Loose.then(_, k => L.Link.count(m, k)), q, cs, p, o)
      counted(L.Link.loose(l), l, q, cs, p, o, k => L.Link.count(m, k), {==}, f, +a => g => count(m, a, q, cs, p, o, g))

# Link.clean
def clean(+l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +f: St.Fine(l, q, cs, p, o)) -> Kept(l, L.Link.clean(l), q, cs, p, o):
  count(L.Link.cap(l), l, q, cs, p, o, f)

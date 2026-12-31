# A side says a block
# ===================
#
# Link.block: the block comes, its key gets it, its children and it have one user more, and the block that the key had before has one user less. All clauses and all counts are right after it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./look.bend as Lo
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./rest_use.bend as Us
import ./stops.bend as St
import ./release_rest.bend as Rr
import ./release_run.bend as Rn
import ./lose.bend as Ls
import ./alike.bend as Al
import ./arrive.bend as Ar
import ./enter.bend as En
import ./key.bend as Ky
import ./unkey.bend as Uk
import ./lag.bend as La
import ./lag_key.bend as Lk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# with other items and other sizes
def mid(+q: St.Mid, d: I.Items(), h: Re.Held) -> St.Mid:
  St.Mid{d, St.Mid.g(q), h, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}

# ds: the nodes whose next user is not counted yet
def Near(+l: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +ds: L.Us()) -> Data:
  K.P2(St.Spots(l, q, Nil{}), K.P2(La.Behind(Re.seen(l), L.Link.calls(l), St.Mid.h(q), p, o, ds), Rs.Fitted(l)))

def near.done(+l: L.Link, +q: St.Mid, -p: Nat, -o: Nat, f: Near(l, q, p, o, Nil{})) -> St.Fine(l, q, Nil{}, p, o):
  match f:
    case Tuple{a, Tuple{b, c}}:
      Tuple{a, Tuple{La.done(Re.seen(l), L.Link.calls(l), St.Mid.h(q), p, o, b), c}}

# Only the counts differ
# ----------------------

def Looks(-l: L.Link, -m: L.Link) -> Data:
  K.P2({Rn.hush(m) == Rn.hush(l) : Rn.Hush}, {Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)})

def looks.self(-l: L.Link) -> Looks(l, l):
  Tuple{{==}, {==}}

def looks.then(-l: L.Link, -m: L.Link, -n: L.Link, a: Looks(l, m), b: Looks(m, n)) -> Looks(l, n):
  match a b:
    case Tuple{e, f} Tuple{g, h}:
      Tuple{Equal.trans(Rn.Hush, Rn.hush(n), Rn.hush(m), Rn.hush(l), g, e), Equal.trans(L.Dict(L.Shape), Tc.bones(L.Link.shapes(n)), Tc.bones(L.Link.shapes(m)), Tc.bones(L.Link.shapes(l)), h, f)}

def looks.hush(-l: L.Link, -m: L.Link, a: Looks(l, m)) -> {Rn.hush(m) == Rn.hush(l) : Rn.Hush}:
  match a:
    case Tuple{e, _}:
      e

def looks.node(+l: L.Link, +m: L.Link, +k: U32, a: Looks(l, m)) -> {I.l.node(m, k) == I.l.node(l, k) : Bool}:
  match a:
    case Tuple{_, e}:
      %Tc.bones.has(L.Link.shapes(m), k) : {_ == I.l.node(l, k) : Bool}
      %Tc.bones.has(L.Link.shapes(l), k) : {L.Dict.has(~L.Shape, Tc.bones(L.Link.shapes(m)), k) == _ : Bool}
      Equal.cong(L.Dict(L.Shape), Bool, z => L.Dict.has(~L.Shape, z, k), Tc.bones(L.Link.shapes(m)), Tc.bones(L.Link.shapes(l)), e)

# One user more
# -------------

def use.hush(l: L.Link, -n: U32, y: L.Shape) -> {Rn.hush(Us.use.link(l, n, y)) == Rn.hush(l) : Rn.Hush}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def bone.more(y: L.Shape) -> {Tc.bone(Unit{}, Some{Us.more(y)}) == Tc.bone(Unit{}, Some{y}) : Maybe<&2, L.Shape>}:
  match y:
    case L.Shape{_, _, _}:
      {==}

def use.looks(+l: L.Link, +n: U32, +y: L.Shape, +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> Looks(l, Us.use.link(l, n, y)):
  Tuple{use.hush(l, n, y), (%Equal.sym(L.Dict(L.Shape), L.Link.shapes(Us.use.link(l, n, y)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, Us.more(y)), Us.use.shapes(l, n, y)) : {Tc.bones(_) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)};
    Tc.bones.add(L.Link.shapes(l), n, y, Us.more(y), hy, bone.more(y)))}

type Uq is Data:
  Uq{l: L.Link, n: U32, y: L.Shape, j: U32}

def uq.know(q: Uq) -> Data:
  match q:
    case Uq{l, n, y, _}:
      {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}

def uq.node(q: Uq, +j: U32) -> Data:
  match q:
    case Uq{+l, +n, +y, _}:
      {I.l.node(Us.use.link(l, n, y), j) == I.l.node(l, j) : Bool}

def uq.node.each(+q: Uq, +h: uq.know(q), +j: U32) -> uq.node(q, j):
  match q:
    case Uq{+l, +n, +y, _}:
      Us.use.node(l, n, y, j, h)

def uq.kid(q: Uq, +k: U32) -> Data:
  match q:
    case Uq{+l, +n, +y, +j}:
      {I.l.kid(Us.use.link(l, n, y), j, k) == I.l.kid(l, j, k) : Bool}

def uq.kid.each(+q: Uq, +h: uq.know(q), +k: U32) -> uq.kid(q, k):
  match q:
    case Uq{+l, +n, +y, +j}:
      Us.use.kid(l, n, y, j, k, h)

def uq.row(q: Uq, +j: U32) -> Data:
  match q:
    case Uq{+l, +n, +y, _}:
      Ev.Every(k => {I.l.kid(Us.use.link(l, n, y), j, k) == I.l.kid(l, j, k) : Bool})

def uq.row.each(+q: Uq, +h: uq.know(q), +j: U32) -> uq.row(q, j):
  match q:
    case Uq{+l, +n, +y, _}:
      Ev.in(~Uq, ~uq.know, ~uq.kid, ~uq.kid.each, Uq{l, n, y, j}, h)

def use.one(+l: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +n: U32, +y: L.Shape, +ds: L.Us(), +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, f: Near(l, q, p, o, Con{n, ds})) -> Near(Us.use.link(l, n, y), q, p, o, ds):
  match f:
    case Tuple{+a, Tuple{b, c}}:
      +m = {Us.use.link(l, n, y) : L.Link}
      Tuple{Al.alike(l, St.Mid.d(q), St.Mid.g(q), m, Nil{}, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), a,
          Rn.alike(l, m, use.hush(l, n, y), Ev.in(~Uq, ~uq.know, ~uq.node, ~uq.node.each, Uq{l, n, y, 0}, hy), Ev.in(~Uq, ~uq.know, ~uq.row, ~uq.row.each, Uq{l, n, y, 0}, hy))),
        Tuple{(%Equal.sym(Re.Seen, Re.seen(m), Us.used(Re.seen(l), n, y), Us.use.seen(l, n, y)) : La.Behind(_, L.Link.calls(m), St.Mid.h(q), p, o, ds);
            %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), Us.use.calls(l, n, y)) : La.Behind(Us.used(Re.seen(l), n, y), _, St.Mid.h(q), p, o, ds);
            La.use(Re.seen(l), L.Link.calls(l), St.Mid.h(q), p, o, n, y, ds, hy, b)), Us.use.fitted(l, n, y, c)}}

def Went(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +ds: L.Us()) -> Data:
  K.P2(Near(m, q, p, o, ds), Looks(l, m))

def went.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +ds: L.Us(), x: Looks(l, a), y: Went(a, m, q, p, o, ds)) -> Went(l, m, q, p, o, ds):
  match y:
    case Tuple{n, z}:
      Tuple{n, looks.then(l, a, m, x, z)}

def went.near(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +ds: L.Us(), y: Went(l, m, q, p, o, ds)) -> Near(m, q, p, o, ds):
  match y:
    case Tuple{n, _}:
      n

def went.looks(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +ds: L.Us(), y: Went(l, m, q, p, o, ds)) -> Looks(l, m):
  match y:
    case Tuple{_, z}:
      z

def use.at(m: Maybe<&2, L.Shape>, +l: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +n: U32, +ds: L.Us(), +hm: {I.shape(l, n) == m : Maybe<&2, L.Shape>}, hn: So(Maybe.is_some(&2, L.Shape, m)), f: Near(l, q, p, o, Con{n, ds})) -> Went(l, L.Link.use.of(m, l, n), q, p, o, ds):
  match m:
    case Some{+y}:
      Tuple{use.one(l, q, p, o, n, y, ds, hm, f), use.looks(l, n, y, hm)}
    case None{}:
      K.ff(Went(l, L.Link.use.of(None{}, l, n), q, p, o, ds), hn)

# LAW: the next user of a node that is there
def use(+l: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +n: U32, +ds: L.Us(), hn: So(I.l.node(l, n)), f: Near(l, q, p, o, Con{n, ds})) -> Went(l, L.Link.use(l, n), q, p, o, ds):
  use.at(I.shape(l, n), l, q, p, o, n, ds, {==}, hn, f)

# all of them are there
def There(ns: L.Us(), -l: L.Link) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+n, rest}:
      K.P2(So(I.l.node(l, n)), There(rest, l))

def there.looks(ns: L.Us(), +l: L.Link, +m: L.Link, +e: Looks(l, m), h: There(ns, l)) -> There(ns, m):
  match ns h:
    case Nil{} _:
      Unit{}
    case Con{+n, +rest} Tuple{a, b}:
      Tuple{(%Equal.sym(Bool, I.l.node(m, n), I.l.node(l, n), looks.node(l, m, n, e)) : So(_); a), there.looks(rest, l, m, e, b)}

def use.all(ns: L.Us(), +l: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +ds: L.Us(), h: There(ns, l), f: Near(l, q, p, o, List.append(&2, U32, ns, ds))) -> Went(l, L.Link.use_all(ns, l), q, p, o, ds):
  match ns h:
    case Nil{} _:
      Tuple{f, looks.self(l)}
    case Con{+n, +rest} Tuple{a, b}:
      +m = {L.Link.use(l, n) : L.Link}
      +g = {use(l, q, p, o, n, List.append(&2, U32, rest, ds), a, f) : Went(l, m, q, p, o, List.append(&2, U32, rest, ds))}
      +e = {went.looks(l, m, q, p, o, List.append(&2, U32, rest, ds), g) : Looks(l, m)}
      went.then(l, m, L.Link.use_all(rest, m), q, p, o, ds, e, use.all(rest, m, q, p, o, ds, there.looks(rest, l, m, e, b), went.near(l, m, q, p, o, List.append(&2, U32, rest, ds), g)))

# One user less
# -------------

def lose.looks(+l: L.Link, +n: U32) -> Looks(l, L.Link.lose(l, n)):
  Tuple{Ls.lose.hush(l, n), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(L.Link.lose(l, n)), L.Link.shapes(l), Ls.lose.shapes(l, n))}

# what is owed is said
def lose(m: Maybe<&2, U32>, +l: L.Link, +q: St.Mid, +e: I.Items(), +h: I.Ranks(), -p: Nat, -o: Nat, f: St.Fine(l, mid(q, e, Re.Held{h, Lk.owe(m, Nil{})}), Nil{}, p, o)) -> K.P2(St.Fine(L.Link.lose_maybe(l, m), mid(q, e, Re.Held{h, Nil{}}), Nil{}, p, o), Looks(l, L.Link.lose_maybe(l, m))):
  match m:
    case Some{+n}:
      Tuple{Ls.lose.one(l, n, Nil{}, mid(q, e, Re.Held{h, Nil{}}), h, Nil{}, p, o, f), lose.looks(l, n)}
    case None{}:
      Tuple{f, looks.self(l)}

# The block and its key
# ---------------------

def with_key(+l: L.Link, +w: L.Who, +k: U32, +n: U32) -> L.Link:
  L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n)))

def placed(+l: L.Link, +w: L.Who, +k: U32, +n: U32, +y: L.Shape) -> L.Link:
  with_key(Ar.entered(l, n, y), w, k, n)

def fits.key(s: L.Side, +k: U32, +n: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_keys(s, Tr.Tree.add(~U32, L.Side.keys(s), k, n))):
  match s h:
    case L.Side{_, +keys, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{c, d}}}:
      Tuple{a, Tuple{b, Tuple{Ks.fit.add(~U32, keys, k, n, c), d}}}

def fits.unkey(s: L.Side, +k: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k))):
  match s h:
    case L.Side{_, +keys, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{c, d}}}:
      Tuple{a, Tuple{b, Tuple{Ks.fit.del(~U32, keys, k, c), d}}}

def enter.seen(l: L.Link, -n: U32, -y: L.Shape) -> {Re.seen(Ar.entered(l, n, y)) == La.came(Re.seen(l), n, y) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Kids(-l: L.Link, -d: I.Items(), -ns: L.Us()) -> Data:
  Ev.Every(j => {Tt.so(I.has(ns, j), I.l.node(l, j) && I.d.value(d, j)) == True{} : Bool})

type Kq is Data:
  Kq{l: L.Link, d: I.Items(), ns: L.Us()}

def kid.know(q: Kq) -> Data:
  match q:
    case Kq{l, d, ns}:
      Kids(l, d, ns)

def kid.goal(q: Kq, +j: U32) -> Data:
  match q:
    case Kq{+l, _, +ns}:
      So(Tt.so(I.has(ns, j), I.l.node(l, j)))

def so.left(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, b && c))) -> So(Tt.so(a, b)):
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      h

def kid.each(+q: Kq, +h: kid.know(q), +j: U32) -> kid.goal(q, j):
  match q:
    case Kq{+l, +d, +ns}:
      so.left(I.has(ns, j), I.l.node(l, j), I.d.value(d, j), Ev.out(i => {Tt.so(I.has(ns, i), I.l.node(l, i) && I.d.value(d, i)) == True{} : Bool}, h, j))

def so.or.r(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a || b, c))) -> So(Tt.so(b, c)):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} True{}:
      h
    case False{} False{}:
      {==}

def head.is(+n: U32, +rest: L.Us(), -c: Bool, h: So(Tt.so(U32.is_eq(n, n) || I.has(rest, n), c))) -> So(c):
  Tt.so.get(U32.is_eq(n, n) || I.has(rest, n), c, (%Equal.sym(Bool, U32.is_eq(n, n), True{}, At.eq.refl(n)) : So(_ || I.has(rest, n)); {==}), h)

type Tq is Data:
  Tq{l: L.Link, n: U32, rest: L.Us()}

def tail.know(q: Tq) -> Data:
  match q:
    case Tq{+l, +n, +rest}:
      Ev.Every(j => So(Tt.so(I.has(Con{n, rest}, j), I.l.node(l, j))))

def tail.goal(q: Tq, +j: U32) -> Data:
  match q:
    case Tq{+l, _, +rest}:
      So(Tt.so(I.has(rest, j), I.l.node(l, j)))

def tail.each(+q: Tq, +h: tail.know(q), +j: U32) -> tail.goal(q, j):
  match q:
    case Tq{+l, +n, +rest}:
      so.or.r(U32.is_eq(n, j), I.has(rest, j), I.l.node(l, j), Ev.out(i => So(Tt.so(I.has(Con{n, rest}, i), I.l.node(l, i))), h, j))

def there.of(ns: L.Us(), +l: L.Link, +h: Ev.Every(j => So(Tt.so(I.has(ns, j), I.l.node(l, j))))) -> There(ns, l):
  match ns:
    case Nil{}:
      Unit{}
    case Con{+n, +rest}:
      Tuple{head.is(n, rest, I.l.node(l, n), Ev.out(j => So(Tt.so(I.has(Con{n, rest}, j), I.l.node(l, j))), h, n)), there.of(rest, l, Ev.in(~Tq, ~tail.know, ~tail.goal, ~tail.each, Tq{l, n, rest}, h))}

def not.is(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def no.node(m: Maybe<&2, L.Shape>, h: {m == None{} : Maybe<&2, L.Shape>}) -> So(Bool.not(Maybe.is_some(&2, L.Shape, m))):
  %Equal.sym(Maybe<&2, L.Shape>, m, None{}, h) : So(Bool.not(Maybe.is_some(&2, L.Shape, _)))
  {==}

def came.there(s: Re.Seen, +n: U32, +y: L.Shape) -> So(Maybe.is_some(&2, L.Shape, Re.shape(La.came(s, n, y), n))):
  %Equal.sym(Maybe<&2, L.Shape>, Re.shape(La.came(s, n, y), n), Tb.pick(L.Shape, U32.is_eq(n, n), Some{y}, Re.shape(s, n)), La.came.shape(s, n, y, n)) : So(Maybe.is_some(&2, L.Shape, _))
  %Equal.sym(Bool, U32.is_eq(n, n), True{}, At.eq.refl(n)) : So(Maybe.is_some(&2, L.Shape, Tb.pick(L.Shape, _, Some{y}, Re.shape(s, n))))
  {==}

# the children, as the counts ask for them
def kids.seen(+l: L.Link, +d: I.Items(), +ns: L.Us(), +size: Nat, +hk: Kids(l, d, ns)) -> La.Kids(Re.seen(l), L.Shape{ns, size, 0n}):
  Ev.in(~Kq, ~kid.know, ~kid.goal, ~kid.each, Kq{l, d, ns}, hk)

def enter.fitted(+l: L.Link, +n: U32, +y: L.Shape, h: Rs.Fitted(l)) -> Rs.Fitted(Ar.entered(l, n, y)):
  Rs.fitted.same(l, Ar.entered(l, n, y), L.Link.side(l, L.Who.one{}), Ar.enter.side(l, n, y, L.Who.one{}), Ar.enter.side(l, n, y, L.Who.two{}), Ar.enter.side(l, n, y, L.Who.out{}), h)

# the block n is there, with its key
def place(+l: L.Link, +q: St.Mid, +h: I.Ranks(), -p: Nat, -o: Nat, +w: L.Who, +k: U32, +n: U32, +ns: L.Us(), +size: Nat, +it: Bo.Item, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hk: Kids(l, St.Mid.d(q), ns), +hd: So(Bool.not(I.s.dead(l, w))), f: St.Fine(l, mid(q, St.Mid.d(q), Re.Held{h, Nil{}}), Nil{}, p, o)) ->
  Near(placed(l, w, k, n, L.Shape{ns, size, 0n}), mid(q, Ar.items(St.Mid.d(q), n, it), Re.Held{Tr.Tree.add(~Nat, h, n, size), Lk.owe(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), Nil{})}), p, o, Con{n, ns}):
  match f:
    case Tuple{+a, Tuple{b, +c}}:
      +y = {L.Shape{ns, size, 0n} : L.Shape}
      +l1 = {Ar.entered(l, n, y) : L.Link}
      +d1 = {Ar.items(St.Mid.d(q), n, it) : I.Items()}
      +s1 = {La.came(Re.seen(l), n, y) : Re.Seen}
      +ks = {L.Side.keys(L.Link.side(l1, w)) : L.Dict(U32)}
      +eside = {Ar.enter.side(l, n, y, w) : {L.Link.side(l1, w) == L.Link.side(l, w) : L.Side}}
      +hn1 = {(%Equal.sym(Bool, I.l.node(l1, n), Tt.pick(U32.is_eq(n, n), True{}, I.l.node(l, n)), Ar.enter.node(l, n, y, n)) : So(_); %Equal.sym(Bool, U32.is_eq(n, n), True{}, At.eq.refl(n)) : So(Tt.pick(_, True{}, I.l.node(l, n))); {==}) : So(I.l.node(l1, n))}
      Tuple{Ky.key(l1, d1, St.Mid.g(q), w, k, n, Nil{}, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q),
          En.enter(l, St.Mid.d(q), St.Mid.g(q), n, y, it, Nil{}, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), a, no.node(I.shape(l, n), hs), hk),
          hn1, (%Equal.sym(L.Side, L.Link.side(l1, w), L.Link.side(l, w), eside) : So(Bool.not(L.Side.is_dead(_))); hd)),
        Tuple{(%Equal.sym(Re.Seen, Re.seen(with_key(l1, w, k, n)), Lk.keyed(Re.seen(l1), w, Tr.Tree.add(~U32, ks, k, n)), Lk.keyed.seen(l1, w, Tr.Tree.add(~U32, ks, k, n))) : La.Behind(_, L.Link.calls(with_key(l1, w, k, n)), Re.Held{Tr.Tree.add(~Nat, h, n, size), Lk.owe(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), Nil{})}, p, o, Con{n, ns});
            %Equal.sym(L.Dict(L.Call), L.Link.calls(with_key(l1, w, k, n)), L.Link.calls(l1), At.set.calls(l1, w, L.Side.with_keys(L.Link.side(l1, w), Tr.Tree.add(~U32, ks, k, n)))) : La.Behind(Lk.keyed(Re.seen(l1), w, Tr.Tree.add(~U32, ks, k, n)), _, Re.Held{Tr.Tree.add(~Nat, h, n, size), Lk.owe(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), Nil{})}, p, o, Con{n, ns});
            %Equal.sym(L.Dict(L.Call), L.Link.calls(l1), L.Link.calls(l), Ar.enter.calls(l, n, y)) : La.Behind(Lk.keyed(Re.seen(l1), w, Tr.Tree.add(~U32, ks, k, n)), _, Re.Held{Tr.Tree.add(~Nat, h, n, size), Lk.owe(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), Nil{})}, p, o, Con{n, ns});
            %eside : La.Behind(Lk.keyed(Re.seen(l1), w, Tr.Tree.add(~U32, ks, k, n)), L.Link.calls(l), Re.Held{Tr.Tree.add(~Nat, h, n, size), Lk.owe(Tr.Tree.get(~U32, L.Side.keys(_), k), Nil{})}, p, o, Con{n, ns});
            %Lk.keys.is(l1, w) : La.Behind(Lk.keyed(Re.seen(l1), w, Tr.Tree.add(~U32, _, k, n)), L.Link.calls(l), Re.Held{Tr.Tree.add(~Nat, h, n, size), Lk.owe(Tr.Tree.get(~U32, _, k), Nil{})}, p, o, Con{n, ns});
            %Equal.sym(Re.Seen, Re.seen(l1), s1, enter.seen(l, n, y)) : La.Behind(Lk.keyed(_, w, Tr.Tree.add(~U32, Lk.keys.of(_, w), k, n)), L.Link.calls(l), Re.Held{Tr.Tree.add(~Nat, h, n, size), Lk.owe(Tr.Tree.get(~U32, Lk.keys.of(_, w), k), Nil{})}, p, o, Con{n, ns});
            Lk.key(s1, L.Link.calls(l), Tr.Tree.add(~Nat, h, n, size), Nil{}, p, o, w, k, n, ns, came.there(Re.seen(l), n, y), La.block(Re.seen(l), L.Link.calls(l), h, Nil{}, p, o, n, y, hs, hh, {==}, kids.seen(l, St.Mid.d(q), ns, size, hk), b))),
          Rs.fitted.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), Tr.Tree.add(~U32, ks, k, n)), fits.key(L.Link.side(l1, w), k, n, Rs.fitted.at(l1, w, enter.fitted(l, n, y, c))), enter.fitted(l, n, y, c))}}

def pick.true(b: Bool, -a: Bool, h: So(a)) -> So(Tt.pick(b, True{}, a)):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def placed.kids(ns: L.Us(), +l: L.Link, +w: L.Who, +k: U32, +n: U32, +y: L.Shape, h: There(ns, l)) -> There(ns, placed(l, w, k, n, y)):
  match ns h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{a, b}:
      +l1 = {Ar.entered(l, n, y) : L.Link}
      Tuple{(%Equal.sym(Bool, I.l.node(placed(l, w, k, n, y), j), I.l.node(l1, j), At.node.eq(l1, placed(l, w, k, n, y), j, At.set.shapes(l1, w, L.Side.with_keys(L.Link.side(l1, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l1, w)), k, n))))) : So(_);
          %Equal.sym(Bool, I.l.node(l1, j), Tt.pick(U32.is_eq(n, j), True{}, I.l.node(l, j)), Ar.enter.node(l, n, y, j)) : So(_); pick.true(U32.is_eq(n, j), I.l.node(l, j), a)), placed.kids(rest, l, w, k, n, y, b)}

def placed.new(+l: L.Link, +w: L.Who, +k: U32, +n: U32, +y: L.Shape) -> So(I.l.node(placed(l, w, k, n, y), n)):
  +l1 = {Ar.entered(l, n, y) : L.Link}
  %Equal.sym(Bool, I.l.node(placed(l, w, k, n, y), n), I.l.node(l1, n), At.node.eq(l1, placed(l, w, k, n, y), n, At.set.shapes(l1, w, L.Side.with_keys(L.Link.side(l1, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l1, w)), k, n))))) : So(_)
  %Equal.sym(Bool, I.l.node(l1, n), Tt.pick(U32.is_eq(n, n), True{}, I.l.node(l, n)), Ar.enter.node(l, n, y, n)) : So(_)
  %Equal.sym(Bool, U32.is_eq(n, n), True{}, At.eq.refl(n)) : So(Tt.pick(_, True{}, I.l.node(l, n)))
  {==}

# the block as Link.block makes it
def made(+l: L.Link, +w: L.Who, +k: U32, +n: U32, +ns: L.Us(), +size: Nat) -> L.Link:
  L.Link.lose_maybe(L.Link.use(L.Link.use_all(ns, placed(l, w, k, n, L.Shape{ns, size, 0n})), n), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k))

def made.is(+l: L.Link, +w: L.Who, +k: U32, +kids: L.Us(), +n: U32, +size: Nat) -> {L.Link.block(l, w, Ro.Slice{k, kids, L.Body{n, size}}) == made(l, w, k, n, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size) : L.Link}:
  +ns = {L.Us.map(kids, L.Side.keys(L.Link.side(l, w))) : L.Us()}
  +l1 = {Ar.entered(l, n, L.Shape{ns, size, 0n}) : L.Link}
  Equal.cong(L.Side, L.Link, z => L.Link.lose_maybe(L.Link.use(L.Link.use_all(ns, L.Link.set(l1, w, L.Side.with_keys(z, Tr.Tree.add(~U32, L.Side.keys(z), k, n)))), n), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k)), L.Link.side(l, w), L.Link.side(l1, w),
    Equal.sym(L.Side, L.Link.side(l1, w), L.Link.side(l, w), Ar.enter.side(l, n, L.Shape{ns, size, 0n}, w)))

# in which order the users are counted does not matter
type Oq is Data:
  Oq{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held, n: U32, ns: L.Us()}

def order.know(q: Oq) -> Data:
  match q:
    case Oq{+s, +t, +h, +n, +ns}:
      La.Lags(s, t, h, Con{n, ns})

def order.goal(q: Oq, +j: U32) -> Data:
  match q:
    case Oq{+s, +t, +h, +n, +ns}:
      La.Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, List.append(&2, U32, ns, [n]), j)

def order.add(+a: Nat, +b: Nat) -> {Nat.add(a, Nat.add(b, 0n)) == Nat.add(b, a) : Nat}:
  Li.eq([a, b], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}, {==})

def order.times(+ns: L.Us(), +n: U32, +j: U32) -> {I.times(Con{n, ns}, j) == I.times(List.append(&2, U32, ns, [n]), j) : Nat}:
  Equal.sym(Nat, I.times(List.append(&2, U32, ns, [n]), j), I.times(Con{n, ns}, j), Equal.trans(Nat, I.times(List.append(&2, U32, ns, [n]), j), Nat.add(I.times(ns, j), Nat.add(I.one_if(U32.is_eq(n, j)), 0n)), Nat.add(I.one_if(U32.is_eq(n, j)), I.times(ns, j)), Rr.times.append(ns, [n], j), order.add(I.times(ns, j), I.one_if(U32.is_eq(n, j)))))

def order.each(+q: Oq, +hs: order.know(q), +j: U32) -> order.goal(q, j):
  match q:
    case Oq{+s, +t, +h, +n, +ns}:
      %order.times(ns, n, j) : K.P2(La.Lag.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, I.sum(~L.Call, ~I.call.uses, t, j), j), j), _), {Re.bodies(s, j) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat})
      Ev.out(i => La.Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, Con{n, ns}, i), hs, j)

def near.turn(+l: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +n: U32, +ns: L.Us(), f: Near(l, q, p, o, Con{n, ns})) -> Near(l, q, p, o, List.append(&2, U32, ns, [n])):
  match f:
    case Tuple{a, Tuple{Tuple{b, Tuple{+c, d}}, e}}:
      Tuple{a, Tuple{Tuple{b, Tuple{Ev.in(~Oq, ~order.know, ~order.goal, ~order.each, Oq{Re.seen(l), L.Link.calls(l), St.Mid.h(q), n, ns}, c), d}}, e}}

def block.end(-a: L.Link, -b: L.Link, -c: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, x: Looks(a, b), y: Looks(b, c), z: K.P2(St.Fine(m, q, Nil{}, p, o), Looks(c, m))) -> K.P2(St.Fine(m, q, Nil{}, p, o), Looks(a, m)):
  match z:
    case Tuple{f, w}:
      Tuple{f, looks.then(a, b, m, x, looks.then(b, c, m, y, w))}

# LAW: the block n of w, under the key k. Nothing but the counts differs from the link where it is placed
def block(+l: L.Link, +q: St.Mid, +h: I.Ranks(), -p: Nat, -o: Nat, +w: L.Who, +k: U32, +n: U32, +ns: L.Us(), +size: Nat, +it: Bo.Item, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hk: Kids(l, St.Mid.d(q), ns), +hd: So(Bool.not(I.s.dead(l, w))), f: St.Fine(l, mid(q, St.Mid.d(q), Re.Held{h, Nil{}}), Nil{}, p, o)) ->
  K.P2(St.Fine(made(l, w, k, n, ns, size), mid(q, Ar.items(St.Mid.d(q), n, it), Re.Held{Tr.Tree.add(~Nat, h, n, size), Nil{}}), Nil{}, p, o), Looks(placed(l, w, k, n, L.Shape{ns, size, 0n}), made(l, w, k, n, ns, size))):
  +a = {placed(l, w, k, n, L.Shape{ns, size, 0n}) : L.Link}
  +d1 = {Ar.items(St.Mid.d(q), n, it) : I.Items()}
  +h1 = {Tr.Tree.add(~Nat, h, n, size) : I.Ranks()}
  +u = {Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k) : Maybe<&2, U32>}
  +q1 = {mid(q, d1, Re.Held{h1, Lk.owe(u, Nil{})}) : St.Mid}
  +b = {L.Link.use_all(ns, a) : L.Link}
  +c = {L.Link.use(b, n) : L.Link}
  +x = {use.all(ns, a, q1, p, o, [n], placed.kids(ns, l, w, k, n, L.Shape{ns, size, 0n}, there.of(ns, l, Ev.in(~Kq, ~kid.know, ~kid.goal, ~kid.each, Kq{l, St.Mid.d(q), ns}, hk))), near.turn(a, q1, p, o, n, ns, place(l, q, h, p, o, w, k, n, ns, size, it, hs, hh, hk, hd, f))) : Went(a, b, q1, p, o, [n])}
  +e1 = {went.looks(a, b, q1, p, o, [n], x) : Looks(a, b)}
  +y = {use(b, q1, p, o, n, Nil{}, (%Equal.sym(Bool, I.l.node(b, n), I.l.node(a, n), looks.node(a, b, n, e1)) : So(_); placed.new(l, w, k, n, L.Shape{ns, size, 0n})), went.near(a, b, q1, p, o, [n], x)) : Went(b, c, q1, p, o, Nil{})}
  block.end(a, b, c, L.Link.lose_maybe(c, u), mid(q, d1, Re.Held{h1, Nil{}}), p, o, e1, went.looks(b, c, q1, p, o, Nil{}, y), lose(u, c, q, d1, h1, p, o, near.done(c, q1, p, o, went.near(b, c, q1, p, o, Nil{}, y))))

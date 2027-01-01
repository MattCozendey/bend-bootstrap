# No number for a role goes past its slots
# ========================================
#
# Written by mkbelow.py out of grows.bend. A role has a slot for each block and for each call below `slots`. A block gets its cell only below it (Cut.step), and a role gets a call only below it (Link.can).
# So it is with every step: a cell of a role, or a call that it has, was there before, or is below `slots`.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./tables.bend as Tb
import ./atoms.bend as At

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The relation
# ------------

def is.role(w: L.Who) -> Bool:
  Bool.not(L.Who.is_same(w, L.Who.out{}))

# a call that a role has, or will hear of
def Runs.role(r: L.Runs) -> Bool:
  match r:
    case L.Runs.new{w}:
      is.role(w)
    case L.Runs.at{w}:
      is.role(w)
    case L.Runs.stop{w}:
      is.role(w)
    case L.Runs.none{}:
      False{}

def news(x: L.Call) -> Bool:
  Runs.role(L.Call.runs(x))

def has(s: L.Side) -> L.Dict(U32):
  L.View.has(L.Side.view(s))

type Bw is Data:
  Bw{one: L.Dict(U32), two: L.Dict(U32), calls: L.Dict(L.Call), slots: U32}

def bw(+l: L.Link) -> Bw:
  Bw{has(L.Link.side(l, L.Who.one{})), has(L.Link.side(l, L.Who.two{})), L.Link.calls(l), L.Link.slots(l)}

def Bw.slots(a: Bw) -> U32:
  match a:
    case Bw{_, _, _, s}:
      s

def Bw.one(a: Bw) -> L.Dict(U32):
  match a:
    case Bw{x, _, _, _}:
      x

def Bw.two(a: Bw) -> L.Dict(U32):
  match a:
    case Bw{_, x, _, _}:
      x

def Bw.calls(a: Bw) -> L.Dict(L.Call):
  match a:
    case Bw{_, _, x, _}:
      x

# the cell a was the cell b, or is below s
def few(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +s: U32) -> Bool:
  match a:
    case Some{+k}:
      U32.is_lt(k, s) || I.is_at(b, k)
    case None{}:
      True{}

def new.in(cs: L.Dict(L.Call), n: U32) -> Bool:
  I.there(L.Call, Tr.Tree.get(~L.Call, cs, n), x => news(x))

def new.at(l: L.Link, n: U32) -> Bool:
  new.in(L.Link.calls(l), n)

def On.at(a: Bw, b: Bw, +n: U32) -> Bool:
  match a b:
    case Bw{a1, a2, ac, +s} Bw{b1, b2, bc, _}:
      few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s) && (few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)))

def Of(+a: Bw, +b: Bw) -> Data:
  K.P2({Bw.slots(b) == Bw.slots(a) : U32}, Ev.Every(n => So(On.at(a, b, n))))

def On(+l: L.Link, +m: L.Link) -> Data:
  Of(bw(l), bw(m))

def or.right(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def few.self(a: Maybe<&2, U32>, +s: U32) -> So(few(a, a, s)):
  match a:
    case Some{+k}:
      or.right(U32.is_lt(k, s), U32.is_eq(k, k), At.eq.refl(k))
    case None{}:
      {==}

def and.of(a: Bool, -b: Bool, x: So(a), y: So(b)) -> So(a && b):
  match a:
    case True{}:
      y
    case False{}:
      K.ff(So(False{}), x)

def so.left(a: Bool, -b: Bool) -> So(Tt.so(a, a || b)):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def self.goal(q: Bw, +n: U32) -> Data:
  match q:
    case Bw{+a, +b, +c, +s}:
      So(On.at(Bw{a, b, c, s}, Bw{a, b, c, s}, n))

def self.each(+q: Bw, +h: Unit, +n: U32) -> self.goal(q, n):
  match q:
    case Bw{+a, +b, +c, +s}:
      and.of(few(Tr.Tree.get(~U32, a, n), Tr.Tree.get(~U32, a, n), s), few(Tr.Tree.get(~U32, b, n), Tr.Tree.get(~U32, b, n), s) && Tt.so(new.in(c, n), new.in(c, n) || U32.is_lt(n, s)), few.self(Tr.Tree.get(~U32, a, n), s),
        and.of(few(Tr.Tree.get(~U32, b, n), Tr.Tree.get(~U32, b, n), s), Tt.so(new.in(c, n), new.in(c, n) || U32.is_lt(n, s)), few.self(Tr.Tree.get(~U32, b, n), s), so.left(new.in(c, n), U32.is_lt(n, s))))

def of.self(+q: Bw) -> Of(q, q):
  match q:
    case Bw{+a, +b, +c, +s}:
      Tuple{{==}, Ev.in(~Bw, ~(z => Unit), ~self.goal, ~self.each, Bw{a, b, c, s}, Unit{})}

def self(+l: L.Link) -> On(l, l):
  of.self(bw(l))

# the same cells, calls and slots
def same(+l: L.Link, +m: L.Link, e: {bw(m) == bw(l) : Bw}) -> On(l, m):
  %Equal.sym(Bw, bw(m), bw(l), e) : Of(bw(l), _)
  of.self(bw(l))

# two steps
def few.eq(-c: Maybe<&2, U32>, +k: U32, +j: U32, +s: U32, e: {U32.is_lt(k, s) == False{} : Bool}, x: So(U32.is_lt(j, s) || I.is_at(c, j)), y: So(U32.is_eq(j, k))) -> So(I.is_at(c, k)):
  %e : So(_ || I.is_at(c, k))
  %Q.eq.of(j, k, y) : So(U32.is_lt(_, s) || I.is_at(c, _))
  x

def few.at(g: Bool, b: Maybe<&2, U32>, -c: Maybe<&2, U32>, +k: U32, +s: U32, e: {U32.is_lt(k, s) == g : Bool}, x: So(few(b, c, s)), y: So(g || I.is_at(b, k))) -> So(g || I.is_at(c, k)):
  match g b:
    case True{} _:
      {==}
    case False{} Some{+j}:
      few.eq(c, k, j, s, e, x, y)
    case False{} None{}:
      K.ff(So(I.is_at(c, k)), y)

def few.then(a: Maybe<&2, U32>, +b: Maybe<&2, U32>, -c: Maybe<&2, U32>, +s: U32, x: So(few(b, c, s)), y: So(few(a, b, s))) -> So(few(a, c, s)):
  match a:
    case Some{+k}:
      few.at(U32.is_lt(k, s), b, c, k, s, {==}, x, y)
    case None{}:
      {==}

type Tri is Data:
  Tri{a: Bw, b: Bw, c: Bw}

def then.know(q: Tri) -> Data:
  match q:
    case Tri{+a, +b, +c}:
      K.P2(Of(a, b), Of(b, c))

def then.goal(q: Tri, +n: U32) -> Data:
  match q:
    case Tri{a, _, c}:
      So(On.at(a, c, n))

def fst(a: Bool, -b: Bool, h: So(a && b)) -> So(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def snd(a: Bool, -b: Bool, h: So(a && b)) -> So(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(So(b), h)

def new.then(a: Bool, b: Bool, c: Bool, g: Bool, x: So(Tt.so(b, c || g)), y: So(Tt.so(a, b || g))) -> So(Tt.so(a, c || g)):
  Tt.by(4n, [Tt.F.so{Tt.F.v{1n}, Tt.F.or{Tt.F.v{2n}, Tt.F.v{3n}}}, Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{3n}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.v{3n}}}, [a, b, c, g], Tuple{x, Tuple{y, Unit{}}}, Unit{}, {==})

def then.eq(+a1: L.Dict(U32), +a2: L.Dict(U32), +ac: L.Dict(L.Call), +b1: L.Dict(U32), +b2: L.Dict(U32), +bc: L.Dict(L.Call), +c1: L.Dict(U32), +c2: L.Dict(U32), +cc: L.Dict(L.Call), +u: U32, +s: U32, +n: U32, +x: So(On.at(Bw{a1, a2, ac, s}, Bw{b1, b2, bc, s}, n)), +y: So(On.at(Bw{b1, b2, bc, s}, Bw{c1, c2, cc, u}, n))) -> So(On.at(Bw{a1, a2, ac, s}, Bw{c1, c2, cc, u}, n)):
  +x2 = {snd(few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x) : So(few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)))}
  +y2 = {snd(few(Tr.Tree.get(~U32, c1, n), Tr.Tree.get(~U32, b1, n), s), few(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, b2, n), s) && Tt.so(new.in(cc, n), new.in(bc, n) || U32.is_lt(n, s)), y) : So(few(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, b2, n), s) && Tt.so(new.in(cc, n), new.in(bc, n) || U32.is_lt(n, s)))}
  and.of(few(Tr.Tree.get(~U32, c1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(cc, n), new.in(ac, n) || U32.is_lt(n, s)), few.then(Tr.Tree.get(~U32, c1, n), Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s, fst(few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x), fst(few(Tr.Tree.get(~U32, c1, n), Tr.Tree.get(~U32, b1, n), s), few(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, b2, n), s) && Tt.so(new.in(cc, n), new.in(bc, n) || U32.is_lt(n, s)), y)),
    and.of(few(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(new.in(cc, n), new.in(ac, n) || U32.is_lt(n, s)), few.then(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s, fst(few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x2), fst(few(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, b2, n), s), Tt.so(new.in(cc, n), new.in(bc, n) || U32.is_lt(n, s)), y2)),
      new.then(new.in(cc, n), new.in(bc, n), new.in(ac, n), U32.is_lt(n, s), snd(few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x2), snd(few(Tr.Tree.get(~U32, c2, n), Tr.Tree.get(~U32, b2, n), s), Tt.so(new.in(cc, n), new.in(bc, n) || U32.is_lt(n, s)), y2))))

def then.at(+a: Bw, +b: Bw, +c: Bw, +n: U32, e: {Bw.slots(b) == Bw.slots(a) : U32}, +x: So(On.at(a, b, n)), +y: So(On.at(b, c, n))) -> So(On.at(a, c, n)):
  match a b c:
    case Bw{+a1, +a2, +ac, +s} Bw{+b1, +b2, +bc, +t} Bw{+c1, +c2, +cc, +u}:
      then.eq(a1, a2, ac, b1, b2, bc, c1, c2, cc, u, s, n, x, (%e : So(On.at(Bw{b1, b2, bc, _}, Bw{c1, c2, cc, u}, n)); y))

def then.each(+q: Tri, +h: then.know(q), +n: U32) -> then.goal(q, n):
  match q h:
    case Tri{+a, +b, +c} Tuple{Tuple{+e, +x}, Tuple{_, +y}}:
      then.at(a, b, c, n, e, Ev.out(j => So(On.at(a, b, j)), x, n), Ev.out(j => So(On.at(b, c, j)), y, n))

def eq.on(+l: L.Link, +m: L.Link, a: On(l, m)) -> {L.Link.slots(m) == L.Link.slots(l) : U32}:
  match a:
    case Tuple{e, _}:
      e

def then(+l: L.Link, +m: L.Link, +n: L.Link, +a: On(l, m), +b: On(m, n)) -> On(l, n):
  Tuple{Equal.trans(U32, L.Link.slots(n), L.Link.slots(m), L.Link.slots(l), eq.on(m, n, b), eq.on(l, m, a)), Ev.in(~Tri, ~then.know, ~then.goal, ~then.each, Tri{bw(l), bw(m), bw(n)}, Tuple{a, b})}

# The parts of a link
# -------------------

def bw.link(l: L.Link) -> Bw:
  match l:
    case L.Link{_, _, +slots, _, _, calls, one, two, _, _, _, _, _, _}:
      Bw{has(one), has(two), calls, slots}

def bw.is(l: L.Link) -> {bw.link(l) == bw(l) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# all of the link but the cells, the calls and the slots
def like(+l: L.Link, +m: L.Link, e: {bw.link(m) == bw.link(l) : Bw}) -> On(l, m):
  same(l, m, (%bw.is(m) : {_ == bw(l) : Bw}; %bw.is(l) : {bw.link(m) == _ : Bw}; e))

def set.is(l: L.Link, w: L.Who, -s: L.Side, e: {has(s) == has(L.Link.side(l, w)) : L.Dict(U32)}) -> {bw.link(L.Link.set(l, w, s)) == bw.link(l) : Bw}:
  match l w:
    case L.Link{_, _, slots, _, _, calls, one, two, _, _, _, _, _, _} L.Who.one{}:
      Equal.cong(L.Dict(U32), Bw, z => Bw{z, has(two), calls, slots}, has(s), has(one), e)
    case L.Link{_, _, slots, _, _, calls, one, two, _, _, _, _, _, _} L.Who.two{}:
      Equal.cong(L.Dict(U32), Bw, z => Bw{has(one), z, calls, slots}, has(s), has(two), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def set(+l: L.Link, +w: L.Who, +s: L.Side, e: {has(s) == has(L.Link.side(l, w)) : L.Dict(U32)}) -> On(l, L.Link.set(l, w, s)):
  like(l, L.Link.set(l, w, s), set.is(l, w, s, e))

# What a step writes into a call
# ------------------------------

type Pt is Data:
  Pt{a: Bw, b: Bw, c: U32, y: L.Call}

# no role has the call y at c, or one had it before, or it is below the slots
def New.of(+a: Bw, +c: U32, y: L.Call) -> Data:
  So(Tt.so(news(y), new.in(Bw.calls(a), c) || U32.is_lt(c, Bw.slots(a))))

def New(+l: L.Link, +c: U32, y: L.Call) -> Data:
  So(Tt.so(news(y), new.at(l, c) || U32.is_lt(c, L.Link.slots(l))))

def with_calls(b: Bw, cs: L.Dict(L.Call)) -> Bw:
  match b:
    case Bw{x, y, _, s}:
      Bw{x, y, cs, s}

def put.know(q: Pt) -> Data:
  match q:
    case Pt{+a, +b, +c, +y}:
      K.P2(Of(a, b), New.of(a, c, y))

def put.goal(q: Pt, +n: U32) -> Data:
  match q:
    case Pt{a, +b, +c, +y}:
      So(On.at(a, with_calls(b, Tr.Tree.add(~L.Call, Bw.calls(b), c, y)), n))

def put.new(b: Bool, +c: U32, +n: U32, +y: L.Call, -m: Maybe<&2, L.Call>, +ac: L.Dict(L.Call), +s: U32, e: {U32.is_eq(c, n) == b : Bool}, h: So(Tt.so(news(y), new.in(ac, c) || U32.is_lt(c, s))), g: So(Tt.so(I.there(L.Call, m, x => news(x)), new.in(ac, n) || U32.is_lt(n, s)))) ->
  So(Tt.so(I.there(L.Call, Tb.pick(L.Call, b, Some{y}, m), x => news(x)), new.in(ac, n) || U32.is_lt(n, s))):
  match b:
    case True{}:
      %Q.eq.of(c, n, e) : So(Tt.so(news(y), new.in(ac, _) || U32.is_lt(_, s)))
      h
    case False{}:
      g

def put.at(+a1: L.Dict(U32), +a2: L.Dict(U32), +ac: L.Dict(L.Call), +s: U32, +b1: L.Dict(U32), +b2: L.Dict(U32), +bc: L.Dict(L.Call), +u: U32, +c: U32, +y: L.Call, +n: U32, +x: So(On.at(Bw{a1, a2, ac, s}, Bw{b1, b2, bc, u}, n)), h: So(Tt.so(news(y), new.in(ac, c) || U32.is_lt(c, s)))) -> So(On.at(Bw{a1, a2, ac, s}, Bw{b1, b2, Tr.Tree.add(~L.Call, bc, c, y), u}, n)):
  +x2 = {snd(few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x) : So(few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)))}
  and.of(few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(Tr.Tree.add(~L.Call, bc, c, y), n), new.in(ac, n) || U32.is_lt(n, s)), fst(few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x),
    and.of(few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(new.in(Tr.Tree.add(~L.Call, bc, c, y), n), new.in(ac, n) || U32.is_lt(n, s)), fst(few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x2),
      (%Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, bc, c, y), n), Tb.pick(L.Call, U32.is_eq(c, n), Some{y}, Tr.Tree.get(~L.Call, bc, n)), Tb.dict.add(~L.Call, bc, c, y, n)) : So(Tt.so(I.there(L.Call, _, z => news(z)), new.in(ac, n) || U32.is_lt(n, s)));
        put.new(U32.is_eq(c, n), c, n, y, Tr.Tree.get(~L.Call, bc, n), ac, s, {==}, h, snd(few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), x2)))))

def put.each(+q: Pt, +h: put.know(q), +n: U32) -> put.goal(q, n):
  match q h:
    case Pt{Bw{+a1, +a2, +ac, +s}, Bw{+b1, +b2, +bc, +u}, +c, +y} Tuple{Tuple{_, +x}, +g}:
      put.at(a1, a2, ac, s, b1, b2, bc, u, c, y, n, Ev.out(j => So(On.at(Bw{a1, a2, ac, s}, Bw{b1, b2, bc, u}, j)), x, n), g)

def put.slots(-a: Bw, b: Bw, -cs: L.Dict(L.Call), e: {Bw.slots(b) == Bw.slots(a) : U32}) -> {Bw.slots(with_calls(b, cs)) == Bw.slots(a) : U32}:
  match b:
    case Bw{_, _, _, _}:
      e

def put.of(+a: Bw, +b: Bw, +c: U32, +y: L.Call, +h: Of(a, b), +g: New.of(a, c, y)) -> Of(a, with_calls(b, Tr.Tree.add(~L.Call, Bw.calls(b), c, y))):
  Tuple{put.slots(a, b, Tr.Tree.add(~L.Call, Bw.calls(b), c, y), K.p2.fst({Bw.slots(b) == Bw.slots(a) : U32}, Ev.Every(n => So(On.at(a, b, n))), h)), Ev.in(~Pt, ~put.know, ~put.goal, ~put.each, Pt{a, b, c, y}, Tuple{h, g})}

def put.is(l: L.Link, -c: U32, -y: L.Call) -> {bw.link(L.Link.put(l, c, y)) == with_calls(bw.link(l), Tr.Tree.add(~L.Call, Bw.calls(bw.link(l)), c, y)) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# LAW: a call that is written
def put(+l: L.Link, +m: L.Link, +c: U32, +y: L.Call, +h: On(l, m), +g: New(l, c, y)) -> On(l, L.Link.put(m, c, y)):
  %bw.is(L.Link.put(m, c, y)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(L.Link.put(m, c, y)), with_calls(bw.link(m), Tr.Tree.add(~L.Call, Bw.calls(bw.link(m)), c, y)), put.is(m, c, y)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(m), bw(m), bw.is(m)) : Of(bw(l), with_calls(_, Tr.Tree.add(~L.Call, Bw.calls(_), c, y)))
  put.of(bw(l), bw(m), c, y, h, g)

# A call that goes
# ----------------

def del.goal(q: Pt, +n: U32) -> Data:
  match q:
    case Pt{+a, _, +c, _}:
      So(On.at(a, with_calls(a, Tr.Tree.del(~L.Call, Bw.calls(a), c)), n))

def del.new(b: Bool, m: Maybe<&2, L.Call>, -g: Bool) -> So(Tt.so(I.there(L.Call, Tb.pick(L.Call, b, None{}, m), x => news(x)), I.there(L.Call, m, x => news(x)) || g)):
  match b m:
    case True{} _:
      {==}
    case False{} Some{+x}:
      so.left(news(x), g)
    case False{} None{}:
      {==}

def del.each(+q: Pt, +h: Unit, +n: U32) -> del.goal(q, n):
  match q:
    case Pt{Bw{+a, +b, +c, +s}, _, +k, _}:
      and.of(few(Tr.Tree.get(~U32, a, n), Tr.Tree.get(~U32, a, n), s), few(Tr.Tree.get(~U32, b, n), Tr.Tree.get(~U32, b, n), s) && Tt.so(new.in(Tr.Tree.del(~L.Call, c, k), n), new.in(c, n) || U32.is_lt(n, s)), few.self(Tr.Tree.get(~U32, a, n), s),
        and.of(few(Tr.Tree.get(~U32, b, n), Tr.Tree.get(~U32, b, n), s), Tt.so(new.in(Tr.Tree.del(~L.Call, c, k), n), new.in(c, n) || U32.is_lt(n, s)), few.self(Tr.Tree.get(~U32, b, n), s),
          (%Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, c, k), n), Tb.pick(L.Call, U32.is_eq(k, n), None{}, Tr.Tree.get(~L.Call, c, n)), Tb.dict.del(~L.Call, c, k, n)) : So(Tt.so(I.there(L.Call, _, z => news(z)), new.in(c, n) || U32.is_lt(n, s)));
            del.new(U32.is_eq(k, n), Tr.Tree.get(~L.Call, c, n), U32.is_lt(n, s)))))

def del.of(+a: Bw, +c: U32) -> Of(a, with_calls(a, Tr.Tree.del(~L.Call, Bw.calls(a), c))):
  Tuple{put.slots(a, a, Tr.Tree.del(~L.Call, Bw.calls(a), c), {==}), Ev.in(~Pt, ~(z => Unit), ~del.goal, ~del.each, Pt{a, a, c, L.Call.none()}, Unit{})}

# No news
# -------

def none.new(x: L.Call) -> {news(L.Call.with_runs(x, L.Runs.none{})) == False{} : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def stop.new(x: L.Call, +w: L.Who, e: {L.Runs.at{w} == L.Call.runs(x) : L.Runs}) -> {news(L.Call.with_runs(x, L.Runs.stop{w})) == news(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      %e : {is.role(w) == Runs.role(_) : Bool}
      {==}

def at.new(x: L.Call, +w: L.Who, e: {L.Runs.new{w} == L.Call.runs(x) : L.Runs}) -> {news(L.Call.with_runs(x, L.Runs.at{w})) == news(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      %e : {is.role(w) == Runs.role(_) : Bool}
      {==}

def answer.new(x: L.Call, -a: L.Answer) -> {news(L.Call.with_answer(x, a)) == news(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def parts.new(x: L.Call, -a: L.Marks()) -> {news(L.Call.with_parts(x, a)) == news(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def away.new(x: L.Call, -a: L.Marks()) -> {news(L.Call.with_away(x, a)) == news(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def closed.new(x: L.Call) -> {news(L.Call.closed(x)) == news(x) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

# y is news when x is
def like.new(+l: L.Link, +c: U32, +x: L.Call, +y: L.Call, e: {news(y) == news(x) : Bool}, h: New(l, c, x)) -> New(l, c, y):
  %Equal.sym(Bool, news(y), news(x), e) : So(Tt.so(_, new.at(l, c) || U32.is_lt(c, L.Link.slots(l))))
  h

# y is no news
def no.new(+l: L.Link, +c: U32, +y: L.Call, e: {news(y) == False{} : Bool}) -> New(l, c, y):
  %Equal.sym(Bool, news(y), False{}, e) : So(Tt.so(_, new.at(l, c) || U32.is_lt(c, L.Link.slots(l))))
  {==}

def old.at(m: Maybe<&2, L.Call>, -g: Bool) -> So(Tt.so(news(Maybe.default(&2, L.Call, m, L.Call.none())), I.there(L.Call, m, x => news(x)) || g)):
  match m:
    case Some{+x}:
      so.left(news(x), g)
    case None{}:
      {==}

# the call as it stands
def old(+l: L.Link, +c: U32) -> New(l, c, L.Link.call(l, c)):
  old.at(Tr.Tree.get(~L.Call, L.Link.calls(l), c), U32.is_lt(c, L.Link.slots(l)))

# A side with other cells
# -----------------------

type Cl is Data:
  Cl{a: Bw, b: Bw, x: L.Dict(U32)}

# the cells x are cells that w had in a, or below the slots. The outside may have any
def Cells(+a: Bw, w: L.Who, +x: L.Dict(U32)) -> Data:
  match w:
    case L.Who.one{}:
      Ev.Every(n => So(few(Tr.Tree.get(~U32, x, n), Tr.Tree.get(~U32, Bw.one(a), n), Bw.slots(a))))
    case L.Who.two{}:
      Ev.Every(n => So(few(Tr.Tree.get(~U32, x, n), Tr.Tree.get(~U32, Bw.two(a), n), Bw.slots(a))))
    case L.Who.out{}:
      Unit

def with_one(b: Bw, x: L.Dict(U32)) -> Bw:
  match b:
    case Bw{_, y, c, s}:
      Bw{x, y, c, s}

def with_two(b: Bw, x: L.Dict(U32)) -> Bw:
  match b:
    case Bw{y, _, c, s}:
      Bw{y, x, c, s}

def one.know(q: Cl) -> Data:
  match q:
    case Cl{+a, +b, +x}:
      K.P2(Of(a, b), Cells(a, L.Who.one{}, x))

def one.goal(q: Cl, +n: U32) -> Data:
  match q:
    case Cl{a, b, x}:
      So(On.at(a, with_one(b, x), n))

def one.each(+q: Cl, +h: one.know(q), +n: U32) -> one.goal(q, n):
  match q h:
    case Cl{Bw{+a1, +a2, +ac, +s}, Bw{+b1, +b2, +bc, +u}, +x} Tuple{Tuple{_, +o}, +g}:
      and.of(few(Tr.Tree.get(~U32, x, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), Ev.out(j => So(few(Tr.Tree.get(~U32, x, j), Tr.Tree.get(~U32, a1, j), s)), g, n),
        snd(few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), Ev.out(j => So(On.at(Bw{a1, a2, ac, s}, Bw{b1, b2, bc, u}, j)), o, n)))

def two.know(q: Cl) -> Data:
  match q:
    case Cl{+a, +b, +x}:
      K.P2(Of(a, b), Cells(a, L.Who.two{}, x))

def two.goal(q: Cl, +n: U32) -> Data:
  match q:
    case Cl{a, b, x}:
      So(On.at(a, with_two(b, x), n))

def two.at(+a: Bool, b: Bool, +b2: Bool, -c: Bool, h: So(a && (b && c)), g: So(b2)) -> So(a && (b2 && c)):
  match a b b2:
    case True{} True{} True{}:
      h
    case True{} True{} False{}:
      K.ff(So(False{}), g)
    case True{} False{} _:
      K.ff(So(b2 && c), h)
    case False{} _ _:
      h

def two.each(+q: Cl, +h: two.know(q), +n: U32) -> two.goal(q, n):
  match q h:
    case Cl{Bw{+a1, +a2, +ac, +s}, Bw{+b1, +b2, +bc, +u}, +x} Tuple{Tuple{_, +o}, +g}:
      two.at(few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), few(Tr.Tree.get(~U32, x, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(new.in(bc, n), new.in(ac, n) || U32.is_lt(n, s)), Ev.out(j => So(On.at(Bw{a1, a2, ac, s}, Bw{b1, b2, bc, u}, j)), o, n), Ev.out(j => So(few(Tr.Tree.get(~U32, x, j), Tr.Tree.get(~U32, a2, j), s)), g, n))

def one.slots(-a: Bw, b: Bw, -x: L.Dict(U32), e: {Bw.slots(b) == Bw.slots(a) : U32}) -> {Bw.slots(with_one(b, x)) == Bw.slots(a) : U32}:
  match b:
    case Bw{_, _, _, _}:
      e

def two.slots(-a: Bw, b: Bw, -x: L.Dict(U32), e: {Bw.slots(b) == Bw.slots(a) : U32}) -> {Bw.slots(with_two(b, x)) == Bw.slots(a) : U32}:
  match b:
    case Bw{_, _, _, _}:
      e

def with_side(w: L.Who, b: Bw, x: L.Dict(U32)) -> Bw:
  match w:
    case L.Who.one{}:
      with_one(b, x)
    case L.Who.two{}:
      with_two(b, x)
    case L.Who.out{}:
      b

def side.of(w: L.Who, +a: Bw, +b: Bw, +x: L.Dict(U32), +h: Of(a, b), +g: Cells(a, w, x)) -> Of(a, with_side(w, b, x)):
  match w:
    case L.Who.one{}:
      Tuple{one.slots(a, b, x, K.p2.fst({Bw.slots(b) == Bw.slots(a) : U32}, Ev.Every(n => So(On.at(a, b, n))), h)), Ev.in(~Cl, ~one.know, ~one.goal, ~one.each, Cl{a, b, x}, Tuple{h, g})}
    case L.Who.two{}:
      Tuple{two.slots(a, b, x, K.p2.fst({Bw.slots(b) == Bw.slots(a) : U32}, Ev.Every(n => So(On.at(a, b, n))), h)), Ev.in(~Cl, ~two.know, ~two.goal, ~two.each, Cl{a, b, x}, Tuple{h, g})}
    case L.Who.out{}:
      h

def side.is(l: L.Link, w: L.Who, -s: L.Side) -> {bw.link(L.Link.set(l, w, s)) == with_side(w, bw.link(l), has(s)) : Bw}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# LAW: a side that is written
def side(+l: L.Link, +m: L.Link, +w: L.Who, +s: L.Side, +h: On(l, m), +g: Cells(bw(l), w, has(s))) -> On(l, L.Link.set(m, w, s)):
  %bw.is(L.Link.set(m, w, s)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(L.Link.set(m, w, s)), with_side(w, bw.link(m), has(s)), side.is(m, w, s)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(m), bw(m), bw.is(m)) : Of(bw(l), with_side(w, _, has(s)))
  side.of(w, bw(l), bw(m), has(s), h, g)

# A side with other parts
# -----------------------

def keep.near(s: L.Side, -x: L.Marks()) -> {has(L.Side.with_near(s, x)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.open(s: L.Side, -x: L.Dict(U32)) -> {has(L.Side.with_open(s, x)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.add_work(s: L.Side, -c: U32) -> {has(L.Side.add_work(s, c)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.keys(s: L.Side, -x: L.Dict(U32)) -> {has(L.Side.with_keys(s, x)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.rests(s: L.Side, -x: L.Wait, -a: L.Marks(), -f: L.Us()) -> {has(L.Side.rests(s, x, a, f)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.user(s: L.Side, -u: Maybe<&2, Ro.Say<L.Body>>) -> {has(L.Side.with_user(s, u)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.runs(s: L.Side, -r: Bool) -> {has(L.Side.with_runs(s, r)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.news(s: L.Side, -n: L.News) -> {has(L.Side.with_news(s, n)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.first(s: L.Side, -n: L.Us()) -> {has(L.Side.with_first(s, n)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.drops(s: L.Side, -n: L.Us()) -> {has(L.Side.with_drops(s, n)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.wait(s: L.Side, -n: L.Wait) -> {has(L.Side.with_wait(s, n)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.waits(s: L.Side, w: L.Waits) -> {has(L.Side.waits(s, w)) == has(s) : L.Dict(U32)}:
  match s w:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Waits{_, _, _}:
      {==}

def keep.push(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {has(L.Side.push(s, b, x, c)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.del_work(b: Bool, s: L.Side, -c: U32) -> {has(L.Side.del_work.if(b, s, c)) == has(s) : L.Dict(U32)}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

# The end of calls
# ----------------

def edit.if(b: Bool, +l: L.Link, +c: U32, +y: L.Call, +hy: New(l, c, y)) -> On(l, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      put(l, l, c, y, self(l), hy)
    case False{}:
      self(l)

def edit(+l: L.Link, +c: U32, -f: L.Call -> L.Call, +y: L.Call, e: {y == f(L.Link.call(l, c)) : L.Call}, +hy: New(l, c, y)) -> On(l, L.Link.edit(l, c, f)):
  %e : On(l, L.Link.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, _))
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, y, hy)

def push.if(b: Bool, +l: L.Link, +w: L.Who, +s: L.Side, e: {has(s) == has(L.Link.side(l, w)) : L.Dict(U32)}) -> On(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      self(l)
    case False{}:
      set(l, w, s, e)

def push(+l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +c: U32) -> On(l, L.Link.push(l, w, b, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, c), keep.push(L.Link.side(l, w), b, x, c))

def far(+l: L.Link, +w: L.Who, +c: U32) -> On(l, L.Link.far(l, w, c)):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)), keep.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def local.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +hx: New(l, c, x)) -> On(l, L.Link.answer.if(b, l, c, x, L.Answer.local{})):
  match b:
    case False{}:
      self(l)
    case True{}:
      +p = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      then(l, m, L.Link.push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c), then(l, p, m, put(l, l, c, L.Call.with_answer(x, L.Answer.local{}), self(l), like.new(l, c, x, L.Call.with_answer(x, L.Answer.local{}), answer.new(x, L.Answer.local{}), hx)), far(p, L.Call.from(x), c)),
        push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c), L.What.answer{}, c))

def local(+l: L.Link, +c: U32) -> On(l, L.Link.answer(l, c, L.Answer.local{})):
  local.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), old(l, c))

def del_work(+l: L.Link, +w: L.Who, +c: U32) -> On(l, L.Link.del_work(l, w, c)):
  set(l, w, L.Side.del_work(L.Link.side(l, w), c), keep.del_work(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c))

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def stop.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call, e: {r == L.Call.runs(x) : L.Runs}, +hx: New(l, c, x)) -> On(l, Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      +p = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.none{})) : L.Link}
      then(l, p, L.Link.del_work(p, w, c), put(l, l, c, L.Call.with_runs(x, L.Runs.none{}), self(l), no.new(l, c, L.Call.with_runs(x, L.Runs.none{}), none.new(x))), del_work(p, w, c))
    case L.Runs.at{+w}:
      +p = {L.Link.put(l, c, L.Call.with_runs(x, L.Runs.stop{w})) : L.Link}
      then(l, p, L.Link.push(p, w, False{}, L.What.cancel{}, c), put(l, l, c, L.Call.with_runs(x, L.Runs.stop{w}), self(l), like.new(l, c, x, L.Call.with_runs(x, L.Runs.stop{w}), stop.new(x, w, e), hx)), push(p, w, False{}, L.What.cancel{}, c))
    case L.Runs.none{}:
      self(l)
    case L.Runs.stop{_}:
      self(l)

def stops.then(s: L.Stop, +l: L.Link, +rest: L.Us(), next: L.Us() -> L.Link -> L.Link, h: On(l, Stop.link(s)), ih: @more: L.Us() -> @+k: L.Link -> On(k, next(more)(k))) -> On(l, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      then(l, m, next(List.append(&2, U32, more, rest))(m), h, ih(List.append(&2, U32, more, rest))(m))

def stops(n: Nat, cs: L.Us(), +l: L.Link) -> On(l, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      self(l)
    case 1n+_ Nil{}:
      self(l)
    case 1n+(+m) Con{+c, rest}:
      +a = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      stops.then(L.Link.stop(a, c), l, rest, more => k => L.Link.stops(m, more, k), then(l, a, Stop.link(L.Link.stop(a, c)), local(l, c), stop.by(L.Call.runs(L.Link.call(a, c)), a, c, L.Link.call(a, c), {==}, old(a, c))), more => +k => stops(m, more, k))

def stop_all(+l: L.Link, cs: L.Us()) -> On(l, L.Link.stop_all(l, cs)):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l)

def lose.is(l: L.Link, +n: U32) -> {bw.link(L.Link.lose(l, n)) == bw.link(l) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def lose(+l: L.Link, +n: U32) -> On(l, L.Link.lose(l, n)):
  like(l, L.Link.lose(l, n), lose.is(l, n))

def answer.lose(a: L.Answer, l: L.Link) -> On(l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{n}:
      lose(l, n)
    case L.Answer.none{}:
      self(l)
    case L.Answer.local{}:
      self(l)

def tidied(l: L.Link, +c: U32) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}

def tidied.is2(l: L.Link, -c: U32) -> {bw.link(tidied(l, c)) == with_calls(bw.link(l), Tr.Tree.del(~L.Call, Bw.calls(bw.link(l)), c)) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidied.same(+l: L.Link, +c: U32) -> On(l, tidied(l, c)):
  %bw.is(tidied(l, c)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(tidied(l, c)), with_calls(bw.link(l), Tr.Tree.del(~L.Call, Bw.calls(bw.link(l)), c)), tidied.is2(l, c)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(l), bw(l), bw.is(l)) : Of(bw(l), with_calls(_, Tr.Tree.del(~L.Call, Bw.calls(_), c)))
  del.of(bw(l), c)

def tidied.is(l: L.Link, -c: U32, -x: L.Call) -> {L.Answer.lose(L.Call.answer(x), L.Link.lose(tidied(l, c), L.Call.node(x))) == L.Link.tidy.if(True{}, l, c, x) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidy.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> On(l, L.Link.tidy.if(b, l, c, x)):
  match b:
    case False{}:
      self(l)
    case True{}:
      +m = {tidied(l, c) : L.Link}
      +n = {L.Link.lose(m, L.Call.node(x)) : L.Link}
      %tidied.is(l, c, x) : On(l, _)
      then(l, n, L.Answer.lose(L.Call.answer(x), n), then(l, m, n, tidied.same(l, c), lose(m, L.Call.node(x))), answer.lose(L.Call.answer(x), n))

def tidy(+l: L.Link, +c: U32) -> On(l, L.Link.tidy(l, c)):
  tidy.if(L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(L.Link.call(l, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(l, c))), l, c, L.Link.call(l, c))

def back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> On(l, L.Link.back(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      edit(l, r, (+x) => L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c)), L.Call.with_away(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c)), {==}, like.new(l, r, L.Link.call(l, r), L.Call.with_away(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c)), away.new(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c)), old(l, r)))
    case L.Who.out{} None{}:
      self(l)
    case L.Who.one{} _:
      self(l)
    case L.Who.two{} _:
      self(l)

def unrun(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>, +hy: New(l, c, y)) -> On(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, y), w, c), w, root, c)):
  +m = {L.Link.put(l, c, y) : L.Link}
  +k = {L.Link.del_work(m, w, c) : L.Link}
  then(l, k, L.Link.back(k, w, root, c), then(l, m, k, put(l, l, c, y, self(l), hy), del_work(m, w, c)), back(k, w, root, c))

def free.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call) -> On(l, L.Runs.free(r, l, c, x)):
  match r:
    case L.Runs.none{}:
      self(l)
    case L.Runs.new{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x), no.new(l, c, L.Call.with_runs(x, L.Runs.none{}), none.new(x)))
    case L.Runs.at{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x), no.new(l, c, L.Call.with_runs(x, L.Runs.none{}), none.new(x)))
    case L.Runs.stop{+w}:
      unrun(l, c, L.Call.with_runs(x, L.Runs.none{}), w, L.Call.root(x), no.new(l, c, L.Call.with_runs(x, L.Runs.none{}), none.new(x)))

def free(+l: L.Link, +c: U32) -> On(l, L.Link.free(l, c)):
  free.by(L.Call.runs(L.Link.call(l, c)), l, c, L.Link.call(l, c))

def free_all(cs: L.Us(), +l: L.Link) -> On(l, L.Link.free_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      +m = {L.Link.tidy(L.Link.free(l, c), c) : L.Link}
      then(l, m, L.Link.free_all(rest, m), then(l, L.Link.free(l, c), m, free(l, c), tidy(L.Link.free(l, c), c)), free_all(rest, m))

def unpart(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> On(l, L.Link.unpart(l, m, c)):
  match m:
    case Some{+k}:
      edit(l, k, (+x) => L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)), L.Call.with_parts(L.Link.call(l, k), Tr.Tree.del(~Unit, L.Call.parts(L.Link.call(l, k)), c)), {==}, like.new(l, k, L.Link.call(l, k), L.Call.with_parts(L.Link.call(l, k), Tr.Tree.del(~Unit, L.Call.parts(L.Link.call(l, k)), c)), parts.new(L.Link.call(l, k), Tr.Tree.del(~Unit, L.Call.parts(L.Link.call(l, k)), c)), old(l, k)))
    case None{}:
      self(l)

def close.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +hx: New(l, c, x)) -> On(l, L.Link.close.if(b, l, c, x)):
  match b:
    case False{}:
      self(l)
    case True{}:
      +m1 = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +m2 = {L.Link.put(m1, c, L.Call.closed(x)) : L.Link}
      +m3 = {L.Link.far(m2, L.Call.from(x), c) : L.Link}
      +m4 = {L.Link.unopen(m3, L.Call.from(x), L.Call.t(x)) : L.Link}
      +m5 = {L.Link.unpart(m4, L.Call.under(x), c) : L.Link}
      +m6 = {L.Link.stop_all(m5, [c]) : L.Link}
      then(l, m6, L.Link.tidy(m6, c), then(l, m5, m6, then(l, m4, m5, then(l, m3, m4, then(l, m2, m3, put(l, m1, c, L.Call.closed(x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), like.new(l, c, x, L.Call.closed(x), closed.new(x), hx)), far(m2, L.Call.from(x), c)),
        set(m3, L.Call.from(x), L.Side.with_open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))), keep.open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))))),
        unpart(m4, L.Call.under(x), c)), stop_all(m5, [c])), tidy(m6, c))

def close(+l: L.Link, +c: U32) -> On(l, L.Link.close(l, c)):
  close.if(L.Call.is_open(L.Link.call(l, c)), l, c, L.Link.call(l, c), old(l, c))

def close_all(cs: L.Us(), +l: L.Link) -> On(l, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      then(l, L.Link.close(l, c), L.Link.close_all(rest, L.Link.close(l, c)), close(l, c), close_all(rest, L.Link.close(l, c)))

def over(+l: L.Link, +c: U32) -> On(l, L.Link.over(l, c)):
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +n = {L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m) : L.Link}
  then(l, n, L.Link.free(n, c), then(l, m, n, edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), {==}, like.new(l, c, L.Link.call(l, c), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), parts.new(L.Link.call(l, c), Tr.Tree.none{}), old(l, c))), close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))), m)), free(n, c))

# Users
# -----

def use.is(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {bw.link(L.Link.use.of(m, l, n)) == bw.link(l) : Bw}:
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def use.of(+m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32) -> On(l, L.Link.use.of(m, l, n)):
  like(l, L.Link.use.of(m, l, n), use.is(m, l, n))

def use(+l: L.Link, +n: U32) -> On(l, L.Link.use(l, n)):
  use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def use_all(ns: L.Us(), +l: L.Link) -> On(l, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      self(l)
    case Con{+n, +rest}:
      then(l, L.Link.use(l, n), L.Link.use_all(rest, L.Link.use(l, n)), use(l, n), use_all(rest, L.Link.use(l, n)))

def lose_maybe(+l: L.Link, m: Maybe<&2, U32>) -> On(l, L.Link.lose_maybe(l, m)):
  match m:
    case Some{+k}:
      lose(l, k)
    case None{}:
      self(l)

def lose_all(ns: L.Us(), +l: L.Link) -> On(l, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      self(l)
    case Con{+n, +rest}:
      then(l, L.Link.lose(l, n), L.Link.lose_all(rest, L.Link.lose(l, n)), lose(l, n), lose_all(rest, L.Link.lose(l, n)))

# Answers
# -------

def answer.use(a: L.Answer, +l: L.Link) -> On(l, L.Answer.use(a, l)):
  match a:
    case L.Answer.value{+n}:
      use(l, n)
    case L.Answer.none{}:
      self(l)
    case L.Answer.local{}:
      self(l)

def answer.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, +hx: New(l, c, x)) -> On(l, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}:
      self(l)
    case True{}:
      +p = {L.Link.put(l, c, L.Call.with_answer(x, a)) : L.Link}
      +u = {L.Answer.use(a, p) : L.Link}
      +m = {L.Link.far(u, L.Call.from(x), c) : L.Link}
      +f = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c) : Bool}
      then(l, p, L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c), put(l, l, c, L.Call.with_answer(x, a), self(l), like.new(l, c, x, L.Call.with_answer(x, a), answer.new(x, a), hx)), then(p, u, L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c), answer.use(a, p),
        then(u, m, L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c), far(u, L.Call.from(x), c), push(m, L.Call.from(x), f, L.What.answer{}, c))))

def answer(+l: L.Link, +c: U32, +a: L.Answer) -> On(l, L.Link.answer(l, c, a)):
  answer.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), a, old(l, c))

def ended(+l: L.Link, +c: U32, +a: L.Answer) -> On(l, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  +n = {L.Link.answer(m, c, a) : L.Link}
  then(l, m, L.Link.tidy(n, c), over(l, c), then(m, n, L.Link.tidy(n, c), answer(m, c, a), tidy(n, c)))

def end_all(cs: L.Us(), +l: L.Link) -> On(l, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      self(l)
    case Con{+c, +rest}:
      +m = {L.Link.ended(l, c, L.Answer.local{}) : L.Link}
      then(l, m, L.Link.end_all(rest, m), ended(l, c, L.Answer.local{}), end_all(rest, m))

# New calls
# ---------

def Named.link(n: L.Named) -> L.Link:
  match n:
    case L.Named{l, _}:
      l

def add.is(l: L.Link, -x: L.Call) -> {bw.link(Named.link(L.Link.add(l, x))) == with_calls(bw.link(l), Tr.Tree.add(~L.Call, Bw.calls(bw.link(l)), L.Supply.next(L.Link.names(l)), x)) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def add(+l: L.Link, +x: L.Call, +e: {news(x) == False{} : Bool}) -> On(l, Named.link(L.Link.add(l, x))):
  +c = {L.Supply.next(L.Link.names(l)) : U32}
  %bw.is(Named.link(L.Link.add(l, x))) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(Named.link(L.Link.add(l, x))), with_calls(bw.link(l), Tr.Tree.add(~L.Call, Bw.calls(bw.link(l)), c, x)), add.is(l, x)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(l), bw(l), bw.is(l)) : Of(bw(l), with_calls(_, Tr.Tree.add(~L.Call, Bw.calls(_), c, x)))
  put.of(bw(l), bw(l), c, x, self(l), no.new(l, c, x, e))

def nears(b: Bool, +l: L.Link, +v: L.Who, +c: U32) -> On(l, L.Link.nears(b, l, v, c)):
  match b:
    case True{}:
      set(l, v, L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)), keep.near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c)))
    case False{}:
      self(l)

def no(+l: L.Link, +c: U32) -> On(l, L.Link.no(l, c)):
  answer(l, c, L.Answer.local{})

def sent.new(x: L.Call, w: L.Who) -> {news(L.Call.with_runs(x, L.Runs.new{w})) == Bool.not(L.Who.is_same(w, L.Who.out{})) : Bool}:
  match x w:
    case L.Call{_, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Call{_, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Call{_, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# the outside gets it, or its number is below the slots
def Fits(+l: L.Link, +c: U32, +w: L.Who) -> Bool:
  L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, L.Link.slots(l))

def sent.fits(o: Bool, b: Bool, g: Bool, h: So(o || g)) -> So(Tt.so(Bool.not(o), b || g)):
  match o:
    case True{}:
      {==}
    case False{}:
      or.right(b, g, h)

def sent(+l: L.Link, +c: U32, +w: L.Who, h: So(Fits(l, c, w))) -> New(l, c, L.Call.with_runs(L.Link.call(l, c), L.Runs.new{w})):
  %Equal.sym(Bool, news(L.Call.with_runs(L.Link.call(l, c), L.Runs.new{w})), Bool.not(L.Who.is_same(w, L.Who.out{})), sent.new(L.Link.call(l, c), w)) : So(Tt.so(_, new.at(l, c) || U32.is_lt(c, L.Link.slots(l))))
  sent.fits(L.Who.is_same(w, L.Who.out{}), new.at(l, c), U32.is_lt(c, L.Link.slots(l)), h)

def send(b: Bool, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, g: So(Tt.so(b, Fits(l, c, w))), h: On(l, other(l))) -> On(l, L.Link.send(b, l, c, w, other)):
  match b:
    case True{}:
      +m = {L.Link.edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w})) : L.Link}
      +n = {L.Link.set(m, w, L.Side.add_work(L.Link.side(m, w), c)) : L.Link}
      then(l, m, L.Link.push(n, w, False{}, L.What.submit{}, c), edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w}), L.Call.with_runs(L.Link.call(l, c), L.Runs.new{w}), {==}, sent(l, c, w, g)), then(m, n, L.Link.push(n, w, False{}, L.What.submit{}, c), set(m, w, L.Side.add_work(L.Link.side(m, w), c), keep.add_work(L.Link.side(m, w), c)), push(n, w, False{}, L.What.submit{}, c)))
    case False{}:
      h

def fewer(-main: Bool, -cap: Nat, -slots: U32, -names: L.Supply, -shapes: L.Dict(L.Shape), -calls: L.Dict(L.Call), -one: L.Side, -two: L.Side, -out: L.Side, -w: L.Who, -places: List<&2, L.Who>, -ask: Maybe<&2, L.Body>, -asked: L.Us(), -loose: L.Us(), -gone: L.Us()) -> {bw.link(L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}) == bw.link(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, places}, ask, asked, loose, gone}) : Bw}:
  {==}

def place(l: L.Link, next: L.Who -> L.Link -> L.Link, -none: L.Link -> L.Link, h: @+w: L.Who -> @+m: L.Link -> On(m, next(w)(m)), g: @+m: L.Link -> On(m, none(m))) -> On(l, L.Place.take(l, next, none)):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +places}, +ask, +asked, +loose, +gone}:
      +m = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone} : L.Link}
      +k = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, places}, ask, asked, loose, gone} : L.Link}
      then(k, m, next(w)(m), like(k, m, fewer(main, cap, slots, names, shapes, calls, one, two, out, w, places, ask, asked, loose, gone)), h(w)(m))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      g(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone})

def can.of(a: Bool, b: Bool, o: Bool) -> So(Tt.so(a && b, o || b)):
  match a b o:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      {==}
    case False{} _ _:
      {==}

def can.fits(+l: L.Link, +w: L.Who, +c: U32) -> So(Tt.so(L.Link.can(l, w, c), Fits(l, c, w))):
  can.of(L.Link.is_helper(l, w), U32.is_lt(c, L.Link.slots(l)), L.Who.is_same(w, L.Who.out{}))

def goes.of(a: Bool, o: Bool, h: Bool, b: Bool) -> So(Tt.so(a && (o || (h && b)), o || b)):
  match a o h b:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      {==}
    case True{} False{} False{} _:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}

def goes.fits(+m: L.Link, +w: L.Who, +v: L.Who, +c: U32) -> So(Tt.so(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), Fits(L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w))):
  %Equal.sym(U32, L.Link.slots(L.Link.nears(L.Link.can(m, w, c), m, v, c)), L.Link.slots(m), eq.on(m, L.Link.nears(L.Link.can(m, w, c), m, v, c), nears(L.Link.can(m, w, c), m, v, c))) : So(Tt.so(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, _)))
  goes.of(Bool.not(L.Who.is_same(v, w)), L.Who.is_same(w, L.Who.out{}), L.Link.is_helper(m, w), U32.is_lt(c, L.Link.slots(m)))

def offer(b: Bool, +l: L.Link, +c: U32, +v: L.Who) -> On(l, L.Link.offer(b, l, c, v)):
  match b:
    case False{}:
      no(l, c)
    case True{}:
      place(l, (+w) => (+m) => L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)), m => L.Link.no(m, c),
        +w => +m => then(m, L.Link.nears(L.Link.can(m, w, c), m, v, c), L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)), nears(L.Link.can(m, w, c), m, v, c),
          send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c), goes.fits(m, w, v, c), no(L.Link.nears(L.Link.can(m, w, c), m, v, c), c))),
        +m => no(m, c))

def serve(+c: U32, +w: L.Who, +l: L.Link) -> On(l, L.Link.serve(c, w, l)):
  send(L.Link.can(l, w, c), l, c, w, (+m) => L.Link.send(L.Link.can(m, L.Who.two{}, c), m, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c))), can.fits(l, w, c),
    send(L.Link.can(l, L.Who.two{}, c), l, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c)), can.fits(l, L.Who.two{}, c),
      send(L.Link.can(l, L.Who.one{}, c), l, c, L.Who.one{}, j => L.Link.no(j, c), can.fits(l, L.Who.one{}, c), no(l, c))))

def part(+l: L.Link, p: Maybe<&2, U32>, +c: U32) -> On(l, L.Link.part(l, p, c)):
  match p:
    case Some{+k}:
      edit(l, k, (+x) => L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c)), L.Call.with_parts(L.Link.call(l, k), L.Marks.add(L.Call.parts(L.Link.call(l, k)), c)), {==}, like.new(l, k, L.Link.call(l, k), L.Call.with_parts(L.Link.call(l, k), L.Marks.add(L.Call.parts(L.Link.call(l, k)), c)), parts.new(L.Link.call(l, k), L.Marks.add(L.Call.parts(L.Link.call(l, k)), c)), old(l, k)))
    case None{}:
      self(l)

def open(+l: L.Link, +w: L.Who, +t: U32, +c: U32) -> On(l, L.Link.open(l, w, t, c)):
  set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)), keep.open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)))

def fork.named(n: L.Named, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool) -> On(Named.link(n), L.Named.fork(n, w, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      +m = {L.Link.open(l, w, t, c) : L.Link}
      +k = {L.Link.part(m, p, c) : L.Link}
      then(l, m, L.Link.offer(b, k, c, w), open(l, w, t, c), then(m, k, L.Link.offer(b, k, c, w), part(m, p, c), offer(b, k, c, w)))

def fork(+l: L.Link, +w: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32) -> On(l, L.Link.fork(l, w, p, t, at)):
  +m = {L.Link.use(l, L.Link.node(l, w, at)) : L.Link}
  +n = {L.Link.add(m, L.Call{L.Link.node(l, w, at), w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}) : L.Named}
  then(l, m, L.Link.fork(l, w, p, t, at), use(l, L.Link.node(l, w, at)), then(m, Named.link(n), L.Link.fork(l, w, p, t, at), add(m, L.Call{L.Link.node(l, w, at), w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, {==}),
    fork.named(n, w, t, p, L.Under.is_ok(p, l, w))))

def serve.named(n: L.Named, +t: U32) -> On(Named.link(n), L.Named.serve(n, t)):
  match n:
    case L.Named{+l, +c}:
      then(l, L.Link.open(l, L.Who.out{}, t, c), L.Named.serve(L.Named{l, c}, t), open(l, L.Who.out{}, t, c), place(L.Link.open(l, L.Who.out{}, t, c), w => m => L.Link.serve(c, w, m), m => L.Link.serve(c, L.Who.two{}, m), +w => +m => serve(c, w, m), +m => serve(c, L.Who.two{}, m)))

def submit(+l: L.Link, +t: U32, +root: U32) -> On(l, L.Link.submit(l, t, root)):
  +m = {L.Link.use(l, L.Link.node(l, L.Who.out{}, root)) : L.Link}
  +n = {L.Link.add(m, L.Call{L.Link.node(l, L.Who.out{}, root), L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}) : L.Named}
  then(l, m, L.Link.submit(l, t, root), use(l, L.Link.node(l, L.Who.out{}, root)), then(m, Named.link(n), L.Link.submit(l, t, root), add(m, L.Call{L.Link.node(l, L.Who.out{}, root), L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, {==}), serve.named(n, t)))

# What a side says
# ----------------

def with_shapes.is(l: L.Link, +x: L.Dict(L.Shape)) -> {bw.link(L.Link.with_shapes(l, x)) == bw.link(l) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with_shapes(+l: L.Link, +x: L.Dict(L.Shape)) -> On(l, L.Link.with_shapes(l, x)):
  like(l, L.Link.with_shapes(l, x), with_shapes.is(l, x))

def shapes.side(l: L.Link, -t: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, t), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def key.same(+l: L.Link, +t: L.Dict(L.Shape), +w: L.Who, +k: U32, +n: U32) -> {has(L.Side.key(L.Link.side(l, w), k, n)) == has(L.Link.side(L.Link.with_shapes(l, t), w)) : L.Dict(U32)}:
  %Equal.sym(L.Side, L.Link.side(L.Link.with_shapes(l, t), w), L.Link.side(l, w), shapes.side(l, t, w)) : {has(L.Side.key(L.Link.side(l, w), k, n)) == has(_) : L.Dict(U32)}
  keep.keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))

def block(+l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>) -> On(l, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +v = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(v)) : L.Us()}
      +a = {L.Link.with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n})) : L.Link}
      +b = {L.Link.set(a, w, L.Side.key(v, k, n)) : L.Link}
      +c = {L.Link.use_all(ns, b) : L.Link}
      +d = {L.Link.use(c, n) : L.Link}
      +e = {L.Link.lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(v), k)) : L.Link}
      then(l, a, e, with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n})), then(a, b, e, set(a, w, L.Side.key(v, k, n), key.same(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}), w, k, n)), then(b, c, e, use_all(ns, b), then(c, d, e, use(c, n), lose_maybe(d, Tr.Tree.get(~U32, L.Side.keys(v), k))))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +w: L.Who, +l: L.Link) -> On(l, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      self(l)
    case Con{+s, +rest}:
      then(l, L.Link.block(l, w, s), L.Link.blocks(rest, w, L.Link.block(l, w, s)), block(l, w, s), blocks(rest, w, L.Link.block(l, w, s)))

def unkeys(ks: L.Us(), +w: L.Who, +l: L.Link) -> On(l, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}:
      self(l)
    case Con{+k, +rest}:
      +s = {L.Link.side(l, w) : L.Side}
      +m = {L.Link.set(l, w, L.Side.unkey(s, k)) : L.Link}
      +n = {L.Link.lose_maybe(m, Tr.Tree.get(~U32, L.Side.keys(s), k)) : L.Link}
      then(l, m, L.Link.unkeys(rest, w, n), set(l, w, L.Side.unkey(s, k), keep.keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k))), then(m, n, L.Link.unkeys(rest, w, n), lose_maybe(m, Tr.Tree.get(~U32, L.Side.keys(s), k)), unkeys(rest, w, n)))

def parts(ps: List<&2, L.Part>, +w: L.Who, +l: L.Link) -> On(l, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}:
      self(l)
    case Con{L.Part.block{+s}, +rest}:
      then(l, L.Link.block(l, w, s), L.Link.parts(rest, w, L.Link.block(l, w, s)), block(l, w, s), parts(rest, w, L.Link.block(l, w, s)))
    case Con{L.Part.retire{+k}, +rest}:
      then(l, L.Link.unkeys([k], w, l), L.Link.parts(rest, w, L.Link.unkeys([k], w, l)), unkeys([k], w, l), parts(rest, w, L.Link.unkeys([k], w, l)))

def drop(+l: L.Link, m: Maybe<&2, U32>) -> On(l, L.Link.drop(l, m)):
  match m:
    case Some{+k}:
      close(l, k)
    case None{}:
      self(l)

def note(n: Ro.Note, +w: L.Who, +l: L.Link) -> On(l, L.Link.note(n, w, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(l, w, p, t, at)
    case Ro.Note.ready{+c, +at}:
      ended(l, c, L.Answer.value{L.Link.node(l, w, at)})
    case Ro.Note.none{+c}:
      ended(l, c, L.Answer.local{})
    case Ro.Note.drop{+t}:
      drop(l, L.Link.by_ticket(l, w, t))

def notes(ns: List<&2, Ro.Note>, +w: L.Who, +l: L.Link) -> On(l, L.Link.notes(ns, w, l)):
  match ns:
    case Nil{}:
      self(l)
    case Con{+n, +rest}:
      then(l, L.Link.note(n, w, l), L.Link.notes(rest, w, L.Link.note(n, w, l)), note(n, w, l), notes(rest, w, L.Link.note(n, w, l)))

def with_ask.is(l: L.Link, +q: Maybe<&2, L.Body>) -> {bw.link(L.Link.with_ask(l, q)) == bw.link(l) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with_ask(+l: L.Link, +q: Maybe<&2, L.Body>) -> On(l, L.Link.with_ask(l, q)):
  like(l, L.Link.with_ask(l, q), with_ask.is(l, q))

def last(x: Ro.Last, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>) -> On(l, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}:
      set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}), keep.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      then(l, m, L.Link.with_ask(m, q), set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}), keep.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})), with_ask(m, q))
    case Ro.Last.wait{Nil{}}:
      set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}), keep.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.wait{Con{+t, +ts}}:
      set(l, w, L.Side.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})), keep.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})))

# LAW: what a role said
def told(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>) -> On(l, L.Link.told(l, w, ps, ns, x, q)):
  +m = {L.Link.parts(ps, w, l) : L.Link}
  +n = {L.Link.notes(ns, w, m) : L.Link}
  then(l, m, L.Link.last(x, w, n, q), parts(ps, w, l), then(m, n, L.Link.last(x, w, n, q), notes(ns, w, m), last(x, w, n, q)))

def user(+l: L.Link, +s: Ro.Say<L.Body>) -> On(l, L.Link.user(l, s)):
  set(l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}), keep.user(L.Link.side(l, L.Who.one{}), Some{s}))

def say(s: Ro.Say<L.Body>, +l: L.Link) -> On(l, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      user(l, Ro.Say.begin{i})
    case Ro.Say.response{+r}:
      user(l, Ro.Say.response{r})
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}}:
      then(l, L.Link.blocks(ss, L.Who.out{}, l), L.Link.submit(L.Link.blocks(ss, L.Who.out{}, l), t, root), blocks(ss, L.Who.out{}, l), submit(L.Link.blocks(ss, L.Who.out{}, l), t, root))
    case Ro.Say.cancel{+t}:
      drop(l, L.Link.by_ticket(l, L.Who.out{}, t))
    case Ro.Say.local{+c}:
      ended(l, c, L.Answer.local{})
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      then(l, m, L.Link.ended(m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}), blocks(ss, L.Who.out{}, l), ended(m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}))
    case Ro.Say.evict{+cells}:
      unkeys(cells, L.Who.out{}, l)
    case Ro.Say.welcome{_}:
      self(l)

# LAW: what the outside said
def says(ss: List<&2, Ro.Say<L.Body>>, +l: L.Link) -> On(l, L.Link.says(ss, l)):
  match ss:
    case Nil{}:
      self(l)
    case Con{+s, +rest}:
      then(l, L.Link.say(s, l), L.Link.says(rest, L.Link.say(s, l)), say(s, l), says(rest, L.Link.say(s, l)))

def next.is(l: L.Link, +places: List<&2, L.Who>) -> {bw.link(L.Link.next(l, places)) == bw.link(l) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def next(+l: L.Link, +places: List<&2, L.Who>) -> On(l, L.Link.next(l, places)):
  like(l, L.Link.next(l, places), next.is(l, places))

def wake(+l: L.Link, +c: U32) -> On(l, L.Link.wake(l, c)):
  stop_all(l, [c])

def taken(+l: L.Link, +w: L.Who) -> On(l, L.Link.taken(l, w)):
  set(l, w, L.Side.with_runs(L.Link.side(l, w), False{}), keep.runs(L.Link.side(l, w), False{}))

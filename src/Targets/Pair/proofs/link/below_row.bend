# No number in a row of a role goes past its slots
# ================================================
#
# With below.bend: when all cells and calls of the roles are below `slots`, then so is each cell and each ticket in the next row of a role, and all are so after it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./sees.bend as Se
import ./blocks.bend as Bl
import ./below.bend as Be9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Small numbers
# -------------

def low(m: Maybe<&2, U32>, +s: U32) -> Bool:
  match m:
    case Some{+k}:
      U32.is_lt(k, s)
    case None{}:
      True{}

def Low.at(a: Be9.Bw, +n: U32) -> Bool:
  match a:
    case Be9.Bw{one, two, cs, +s}:
      low(Tr.Tree.get(~U32, one, n), s) && (low(Tr.Tree.get(~U32, two, n), s) && Tt.so(Be9.new.in(cs, n), U32.is_lt(n, s)))

def Low.of(a: Be9.Bw) -> Data:
  Ev.Every(n => So(Low.at(a, n)))

# each cell of a role, and each call that a role has, is below the slots
def Low(+l: L.Link) -> Data:
  Low.of(Be9.bw(l))

def low.few.at(g: Bool, b: Maybe<&2, U32>, +k: U32, +s: U32, e: {U32.is_lt(k, s) == g : Bool}, h: So(low(b, s)), x: So(g || I.is_at(b, k))) -> So(g):
  match g b:
    case True{} _:
      {==}
    case False{} Some{+j}:
      %e : So(_)
      %Q.eq.of(j, k, x) : So(U32.is_lt(_, s))
      h
    case False{} None{}:
      x

def low.few(a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +s: U32, h: So(low(b, s)), g: So(Be9.few(a, b, s))) -> So(low(a, s)):
  match a:
    case Some{+k}:
      low.few.at(U32.is_lt(k, s), b, k, s, {==}, h, g)
    case None{}:
      {==}

type Lo2 is Data:
  Lo2{a: Be9.Bw, b: Be9.Bw}

def on.know(q: Lo2) -> Data:
  match q:
    case Lo2{+a, +b}:
      K.P2(Be9.Of(a, b), Low.of(a))

def on.goal(q: Lo2, +n: U32) -> Data:
  match q:
    case Lo2{_, b}:
      So(Low.at(b, n))

def new.low(a: Bool, b: Bool, g: Bool, x: So(Tt.so(b, g)), y: So(Tt.so(a, b || g))) -> So(Tt.so(a, g)):
  Tt.by(3n, [Tt.F.so{Tt.F.v{1n}, Tt.F.v{2n}}, Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{2n}}, [a, b, g], Tuple{x, Tuple{y, Unit{}}}, Unit{}, {==})

def on.eq(+a1: L.Dict(U32), +a2: L.Dict(U32), +ac: L.Dict(L.Call), +b1: L.Dict(U32), +b2: L.Dict(U32), +bc: L.Dict(L.Call), +s: U32, +n: U32, +x: So(Low.at(Be9.Bw{a1, a2, ac, s}, n)), +y: So(Be9.On.at(Be9.Bw{a1, a2, ac, s}, Be9.Bw{b1, b2, bc, s}, n))) -> So(Low.at(Be9.Bw{b1, b2, bc, s}, n)):
  +x2 = {Be9.snd(low(Tr.Tree.get(~U32, a1, n), s), low(Tr.Tree.get(~U32, a2, n), s) && Tt.so(Be9.new.in(ac, n), U32.is_lt(n, s)), x) : So(low(Tr.Tree.get(~U32, a2, n), s) && Tt.so(Be9.new.in(ac, n), U32.is_lt(n, s)))}
  +y2 = {Be9.snd(Be9.few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), Be9.few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(Be9.new.in(bc, n), Be9.new.in(ac, n) || U32.is_lt(n, s)), y) : So(Be9.few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(Be9.new.in(bc, n), Be9.new.in(ac, n) || U32.is_lt(n, s)))}
  Be9.and.of(low(Tr.Tree.get(~U32, b1, n), s), low(Tr.Tree.get(~U32, b2, n), s) && Tt.so(Be9.new.in(bc, n), U32.is_lt(n, s)), low.few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s, Be9.fst(low(Tr.Tree.get(~U32, a1, n), s), low(Tr.Tree.get(~U32, a2, n), s) && Tt.so(Be9.new.in(ac, n), U32.is_lt(n, s)), x), Be9.fst(Be9.few(Tr.Tree.get(~U32, b1, n), Tr.Tree.get(~U32, a1, n), s), Be9.few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s) && Tt.so(Be9.new.in(bc, n), Be9.new.in(ac, n) || U32.is_lt(n, s)), y)),
    Be9.and.of(low(Tr.Tree.get(~U32, b2, n), s), Tt.so(Be9.new.in(bc, n), U32.is_lt(n, s)), low.few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s, Be9.fst(low(Tr.Tree.get(~U32, a2, n), s), Tt.so(Be9.new.in(ac, n), U32.is_lt(n, s)), x2), Be9.fst(Be9.few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(Be9.new.in(bc, n), Be9.new.in(ac, n) || U32.is_lt(n, s)), y2)),
      new.low(Be9.new.in(bc, n), Be9.new.in(ac, n), U32.is_lt(n, s), Be9.snd(low(Tr.Tree.get(~U32, a2, n), s), Tt.so(Be9.new.in(ac, n), U32.is_lt(n, s)), x2), Be9.snd(Be9.few(Tr.Tree.get(~U32, b2, n), Tr.Tree.get(~U32, a2, n), s), Tt.so(Be9.new.in(bc, n), Be9.new.in(ac, n) || U32.is_lt(n, s)), y2))))

def on.each(+q: Lo2, +h: on.know(q), +n: U32) -> on.goal(q, n):
  match q h:
    case Lo2{Be9.Bw{+a1, +a2, +ac, +s}, Be9.Bw{+b1, +b2, +bc, +t}} Tuple{Tuple{+e, +y}, +x}:
      %Equal.sym(U32, t, s, e) : So(Low.at(Be9.Bw{b1, b2, bc, _}, n))
      on.eq(a1, a2, ac, b1, b2, bc, s, n, Ev.out(j => So(Low.at(Be9.Bw{a1, a2, ac, s}, j)), x, n), (%e : So(Be9.On.at(Be9.Bw{a1, a2, ac, s}, Be9.Bw{b1, b2, bc, s}, n)); Ev.out(j => So(Be9.On.at(Be9.Bw{a1, a2, ac, s}, Be9.Bw{b1, b2, bc, t}, j)), y, n)))

# LAW: a step keeps the numbers small
def low.on(+l: L.Link, +m: L.Link, +a: Be9.On(l, m), +h: Low(l)) -> Low(m):
  Ev.in(~Lo2, ~on.know, ~on.goal, ~on.each, Lo2{Be9.bw(l), Be9.bw(m)}, Tuple{a, h})

# What a row says
# ---------------

def Keys.low(ks: L.Us(), +s: U32) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, r}:
      U32.is_lt(k, s) && Keys.low(r, s)

def Slices.low(ss: Bl.Slices(), +s: U32) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Ro.Slice{+k, ks, _}, r}:
      (U32.is_lt(k, s) && Keys.low(ks, s)) && Slices.low(r, s)

# each ticket and each cell that a command names. A ticket of a value is one that the role made itself
def Put.low(p: L.Put, +s: U32) -> Bool:
  match p:
    case L.Put.say{_}:
      True{}
    case L.Put.call{_, +c, +cell, ss}:
      U32.is_lt(c, s) && (U32.is_lt(cell, s) && Slices.low(ss, s))
    case L.Put.stop{+c}:
      U32.is_lt(c, s)
    case L.Put.value{_, +cell, ss}:
      U32.is_lt(cell, s) && Slices.low(ss, s)
    case L.Put.local{_}:
      True{}
    case L.Put.evict{ks}:
      Keys.low(ks, s)

def Puts.low(ps: List<&2, L.Put>, +s: U32) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{p, r}:
      Put.low(p, s) && Puts.low(r, s)

# the outside has no slots
def Rev(+w: L.Who, ps: List<&2, L.Put>, +s: U32) -> Bool:
  L.Who.is_same(w, L.Who.out{}) || Puts.low(ps, s)

def rev.con(o: Bool, p: Bool, -r: Bool, h: So(o || p), g: So(o || r)) -> So(o || (p && r)):
  match o p:
    case True{} _:
      {==}
    case False{} True{}:
      g
    case False{} False{}:
      h

# The cut
# -------

def get.low(+h: L.Dict(U32), +s: U32) -> Data:
  Ev.Every(n => So(low(Tr.Tree.get(~U32, h, n), s)))

def default.low(m: Maybe<&2, U32>, +s: U32, h: So(low(m, s)), p: So(U32.is_lt(0, s))) -> So(U32.is_lt(Maybe.default(&2, U32, m, 0), s)):
  match m:
    case Some{+k}:
      h
    case None{}:
      p

def map.low(ks: L.Us(), +t: L.Dict(U32), +s: U32, +h: get.low(t, s), +p: So(U32.is_lt(0, s))) -> So(Keys.low(L.Us.map(ks, t), s)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, r}:
      Be9.and.of(U32.is_lt(Maybe.default(&2, U32, Tr.Tree.get(~U32, t, k), 0), s), Keys.low(L.Us.map(r, t), s), default.low(Tr.Tree.get(~U32, t, k), s, Ev.out(j => So(low(Tr.Tree.get(~U32, t, j), s)), h, k), p), map.low(r, t, s, h, p))

type Ad is Data:
  Ad{t: L.Dict(U32), s: U32, n: U32, k: U32}

def add.know(q: Ad) -> Data:
  match q:
    case Ad{+t, +s, _, +k}:
      K.P2(get.low(t, s), So(U32.is_lt(k, s)))

def add.goal(q: Ad, +j: U32) -> Data:
  match q:
    case Ad{+t, +s, +n, +k}:
      So(low(Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, n, k), j), s))

def add.if(b: Bool, +k: U32, -m: Maybe<&2, U32>, +s: U32, h: So(low(m, s)), g: So(U32.is_lt(k, s))) -> So(low(Tb.pick(U32, b, Some{k}, m), s)):
  match b:
    case True{}:
      g
    case False{}:
      h

def add.each(+q: Ad, +h: add.know(q), +j: U32) -> add.goal(q, j):
  match q h:
    case Ad{+t, +s, +n, +k} Tuple{+x, +g}:
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, n, k), j), Tb.pick(U32, U32.is_eq(n, j), Some{k}, Tr.Tree.get(~U32, t, j)), Tb.dict.add(~U32, t, n, k, j)) : So(low(_, s))
      add.if(U32.is_eq(n, j), k, Tr.Tree.get(~U32, t, j), s, Ev.out(i => So(low(Tr.Tree.get(~U32, t, i), s)), x, j), g)

def add.low(+t: L.Dict(U32), +s: U32, +n: U32, +k: U32, +h: get.low(t, s), +g: So(U32.is_lt(k, s))) -> get.low(Tr.Tree.add(~U32, t, n, k), s):
  Ev.in(~Ad, ~add.know, ~add.goal, ~add.each, Ad{t, s, n, k}, Tuple{h, g})

# a cut for a role
def Cut.low(c: L.Cut, +s: U32) -> Data:
  match c:
    case L.Cut{+v, +rev, _}:
      K.P2(get.low(L.View.has(v), s), So(Slices.low(rev, s)))

def CutM.low(m: Maybe<&2, L.Cut>, +s: U32) -> Data:
  match m:
    case Some{c}:
      Cut.low(c, s)
    case None{}:
      Unit

def Cutting.low(m: Maybe<&2, L.Cutting>, +s: U32) -> Data:
  match m:
    case Some{L.Cutting{_, c}}:
      Cut.low(c, s)
    case None{}:
      Unit

def weigh.low(b: Bool, -w: Nat, -n: U32, +x: L.Shape, -r: List<&2, L.Job>, c: L.Cut, +s: U32, h: Cut.low(c, s)) -> Cutting.low(L.Cut.weigh(b, w, n, x, r, c), s):
  match b c:
    case True{} L.Cut{_, _, _}:
      h
    case False{} _:
      Unit{}

def visit.low(b: Bool, m: Maybe<&2, L.Shape>, -n: U32, -r: List<&2, L.Job>, +c: L.Cut, +s: U32, h: Cut.low(c, s)) -> Cutting.low(L.Cut.visit(b, m, n, r, c), s):
  match b m:
    case False{} Some{+y}:
      weigh.low(Nat.is_le(L.Shape.weight(y), L.Cut.room(c)), L.Shape.weight(y), n, y, r, c, s, h)
    case False{} None{}:
      h
    case True{} _:
      h

def cell.new(-h: L.Dict(U32), +t: L.Dict(U32), +n: U32, +s: U32, +g: get.low(t, s), +p: So(U32.is_lt(0, s))) -> So(U32.is_lt(Maybe.default(&2, U32, Tr.Tree.get(~U32, t, n), 0), s)):
  default.low(Tr.Tree.get(~U32, t, n), s, Ev.out(j => So(low(Tr.Tree.get(~U32, t, j), s)), g, n), p)

def emit.at(+has: L.Dict(U32), +cells: L.Dict(U32), +names: L.Supply, +rev: Bl.Slices(), +room: Nat, +n: U32, +ks: L.Us(), +size: Nat, +users: Nat, +s: U32, +p: So(U32.is_lt(0, s)), +h: get.low(has, s), +hr: So(Slices.low(rev, s)), +g: So(U32.is_lt(L.Supply.next(names), s))) -> Cut.low(L.Cut.emit(L.Cut{L.View{has, cells, names}, rev, room}, False{}, n, L.Shape{ks, size, users}), s):
  +t = {Tr.Tree.add(~U32, has, n, L.Supply.next(names)) : L.Dict(U32)}
  +ht = {add.low(has, s, n, L.Supply.next(names), h, g) : get.low(t, s)}
  Tuple{ht, Be9.and.of(U32.is_lt(Maybe.default(&2, U32, Tr.Tree.get(~U32, t, n), 0), s) && Keys.low(L.Us.map(ks, t), s), Slices.low(rev, s), Be9.and.of(U32.is_lt(Maybe.default(&2, U32, Tr.Tree.get(~U32, t, n), 0), s), Keys.low(L.Us.map(ks, t), s), cell.new(has, t, n, s, ht, p), map.low(ks, t, s, ht, p)), hr)}

def emit.low(c: L.Cut, +n: U32, x: L.Shape, +s: U32, +p: So(U32.is_lt(0, s)), h: Cut.low(c, s), +g: So(U32.is_lt(L.View.next(L.Cut.view(c), False{}, n), s))) -> Cut.low(L.Cut.emit(c, False{}, n, x), s):
  match c x h:
    case L.Cut{L.View{+has, +cells, +names}, +rev, +room} L.Shape{+ks, +size, +users} Tuple{+a, +b}:
      emit.at(has, cells, names, rev, room, n, ks, size, users, s, p, a, b, g)

def emit.if(b: Bool, -r: List<&2, L.Job>, +c: L.Cut, +n: U32, +x: L.Shape, +s: U32, +p: So(U32.is_lt(0, s)), h: Cut.low(c, s), e: {U32.is_lt(L.View.next(L.Cut.view(c), False{}, n), s) == b : Bool}) -> Cutting.low(L.Cutting.if(b, L.Cutting{r, L.Cut.emit(c, False{}, n, x)}), s):
  match b:
    case True{}:
      emit.low(c, n, x, s, p, h, e)
    case False{}:
      Unit{}

def step.low(j: L.Job, +r: List<&2, L.Job>, +t: L.Dict(L.Shape), +s: U32, +c: L.Cut, +p: So(U32.is_lt(0, s)), h: Cut.low(c, s)) -> Cutting.low(L.Cut.step(j, r, t, False{}, s, c), s):
  match j:
    case L.Job.visit{+n}:
      visit.low(L.Dict.has(~U32, L.View.has(L.Cut.view(c)), n), Tr.Tree.get(~L.Shape, t, n), n, r, c, s, h)
    case L.Job.emit{+n, +x}:
      emit.if(U32.is_lt(L.View.next(L.Cut.view(c), False{}, n), s), r, c, n, x, s, p, h, {==})

def then.low(m: Maybe<&2, L.Cutting>, -next: List<&2, L.Job> -> L.Cut -> Maybe<&2, L.Cut>, +s: U32, h: Cutting.low(m, s), ih: @+js: List<&2, L.Job> -> @+d: L.Cut -> Cut.low(d, s) -> CutM.low(next(js)(d), s)) -> CutM.low(L.Cutting.then(m, next), s):
  match m:
    case Some{L.Cutting{+js, +d}}:
      ih(js)(d)(h)
    case None{}:
      Unit{}

def go.low(n: Nat, js: List<&2, L.Job>, +t: L.Dict(L.Shape), +s: U32, +c: L.Cut, +p: So(U32.is_lt(0, s)), h: Cut.low(c, s)) -> CutM.low(L.Cut.go(n, js, t, False{}, s, c), s):
  match n js:
    case 0n Nil{}:
      h
    case 1n+_ Nil{}:
      h
    case 0n Con{_, _}:
      Unit{}
    case 1n+(+m) Con{+j, +r}:
      then.low(L.Cut.step(j, r, t, False{}, s, c), more => d => L.Cut.go(m, more, t, False{}, s, d), s, step.low(j, r, t, s, c, p, h), +js => +d => g => go.low(m, js, t, s, d, p, g))

# One command
# -----------

def Ok(+l0: L.Link, +w: L.Who, x: L.Line) -> Data:
  match x:
    case L.Line{+l, rev, _, _}:
      K.P2(Be9.On(l0, l), So(Rev(w, rev, L.Link.slots(l0))))

def OkM(+l0: L.Link, +w: L.Who, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{x}:
      Ok(l0, w, x)
    case None{}:
      Unit

# what the outside gets has no bound
def Unless(+w: L.Who, b: Bool) -> Data:
  So(L.Who.is_same(w, L.Who.out{}) || b)

def ok.on(+l0: L.Link, +w: L.Who, x: L.Line, h: Ok(l0, w, x)) -> Be9.On(l0, L.Line.link(x)):
  match x h:
    case L.Line{_, _, _, _} Tuple{a, _}:
      a

def ok.link(+l0: L.Link, +w: L.Who, x: L.Line, +l: L.Link, +h: Ok(l0, w, x), a: Be9.On(L.Line.link(x), l)) -> Ok(l0, w, L.Line.with_link(x, l)):
  match x h:
    case L.Line{+k, _, _, _} Tuple{+b, c}:
      Tuple{Be9.then(l0, k, l, b, a), c}

def short.if(b: Bool, +l0: L.Link, +w: L.Who, x: L.Line, -e: Bool, f: L.Link -> L.Link, +q: L.Put, h: Ok(l0, w, x), hf: Be9.On(L.Line.link(x), f(L.Line.link(x))), hq: Unless(w, Put.low(q, L.Link.slots(l0)))) -> OkM(l0, w, L.Line.short.if(b, x, e, f, q)):
  match b x h:
    case True{} L.Line{+l, +rev, _, _} Tuple{+a, r}:
      Tuple{Be9.then(l0, l, f(l), a, hf), rev.con(L.Who.is_same(w, L.Who.out{}), Put.low(q, L.Link.slots(l0)), Puts.low(rev, L.Link.slots(l0)), hq, r)}
    case False{} _ _:
      Unit{}

def short(+l0: L.Link, +w: L.Who, +x: L.Line, -e: Bool, f: L.Link -> L.Link, +q: L.Put, h: Ok(l0, w, x), hf: Be9.On(L.Line.link(x), f(L.Line.link(x))), hq: Unless(w, Put.low(q, L.Link.slots(l0)))) -> OkM(l0, w, L.Line.short(x, e, f, q)):
  short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), l0, w, x, e, f, q, h, hf, hq)

# the cells of a side
def fst.know(q: Lo2) -> Data:
  match q:
    case Lo2{+a, _}:
      Low.of(a)

def fst.goal(q: Lo2, +n: U32) -> Data:
  match q:
    case Lo2{Be9.Bw{+one, _, _, +s}, _}:
      So(low(Tr.Tree.get(~U32, one, n), s))

def fst.each(+q: Lo2, +h: fst.know(q), +n: U32) -> fst.goal(q, n):
  match q:
    case Lo2{Be9.Bw{+one, +two, +cs, +s}, _}:
      Be9.fst(low(Tr.Tree.get(~U32, one, n), s), low(Tr.Tree.get(~U32, two, n), s) && Tt.so(Be9.new.in(cs, n), U32.is_lt(n, s)), Ev.out(j => So(Low.at(Be9.Bw{one, two, cs, s}, j)), h, n))

def snd.goal(q: Lo2, +n: U32) -> Data:
  match q:
    case Lo2{Be9.Bw{_, +two, _, +s}, _}:
      So(low(Tr.Tree.get(~U32, two, n), s))

def snd.each(+q: Lo2, +h: fst.know(q), +n: U32) -> snd.goal(q, n):
  match q:
    case Lo2{Be9.Bw{+one, +two, +cs, +s}, _}:
      Be9.fst(low(Tr.Tree.get(~U32, two, n), s), Tt.so(Be9.new.in(cs, n), U32.is_lt(n, s)), Be9.snd(low(Tr.Tree.get(~U32, one, n), s), low(Tr.Tree.get(~U32, two, n), s) && Tt.so(Be9.new.in(cs, n), U32.is_lt(n, s)), Ev.out(j => So(Low.at(Be9.Bw{one, two, cs, s}, j)), h, n)))

def low.side(w: L.Who, +l: L.Link, +h: Low(l), e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> get.low(Be9.has(L.Link.side(l, w)), L.Link.slots(l)):
  match w:
    case L.Who.one{}:
      Ev.in(~Lo2, ~fst.know, ~fst.goal, ~fst.each, Lo2{Be9.bw(l), Be9.bw(l)}, h)
    case L.Who.two{}:
      Ev.in(~Lo2, ~fst.know, ~snd.goal, ~snd.each, Lo2{Be9.bw(l), Be9.bw(l)}, h)
    case L.Who.out{}:
      K.ff(get.low(Be9.has(L.Link.side(l, L.Who.out{})), L.Link.slots(l)), Equal.sym(Bool, True{}, False{}, e))

def or.left(a: Bool, b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(So(b), h)

# small cells may come
type Sm is Data:
  Sm{x: L.Dict(U32), o: L.Dict(U32), s: U32}

def few.low(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +s: U32, h: So(low(a, s))) -> So(Be9.few(a, b, s)):
  match a:
    case Some{+k}:
      or.left(U32.is_lt(k, s), I.is_at(b, k), h)
    case None{}:
      {==}

def small.know(q: Sm) -> Data:
  match q:
    case Sm{x, _, +s}:
      get.low(x, s)

def small.goal(q: Sm, +n: U32) -> Data:
  match q:
    case Sm{x, o, +s}:
      So(Be9.few(Tr.Tree.get(~U32, x, n), Tr.Tree.get(~U32, o, n), s))

def small.each(+q: Sm, +h: small.know(q), +n: U32) -> small.goal(q, n):
  match q:
    case Sm{+x, +o, +s}:
      few.low(Tr.Tree.get(~U32, x, n), Tr.Tree.get(~U32, o, n), s, Ev.out(j => So(low(Tr.Tree.get(~U32, x, j), s)), h, n))

def cells(w: L.Who, +l0: L.Link, +x: L.Dict(U32), h: W.Unless(L.Who.is_same(w, L.Who.out{}), get.low(x, L.Link.slots(l0)))) -> Be9.Cells(Be9.bw(l0), w, x):
  match w h:
    case L.Who.one{} +g:
      Ev.in(~Sm, ~small.know, ~small.goal, ~small.each, Sm{x, Be9.has(L.Link.side(l0, L.Who.one{})), L.Link.slots(l0)}, g)
    case L.Who.two{} +g:
      Ev.in(~Sm, ~small.know, ~small.goal, ~small.each, Sm{x, Be9.has(L.Link.side(l0, L.Who.two{})), L.Link.slots(l0)}, g)
    case L.Who.out{} _:
      Unit{}

# the cut for a command
def cut.role(+w: L.Who, +l: L.Link, +h: Low(l), +n: U32, +room: Nat, +p: So(U32.is_lt(0, L.Link.slots(l))), +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> CutM.low(L.Link.cut(l, w, n, room), L.Link.slots(l)):
  %Equal.sym(Bool, L.Who.is_same(w, L.Who.out{}), False{}, e) : CutM.low(L.Cut.go(2n+room, [L.Job.visit{n}], L.Link.shapes(l), _, L.Link.slots(l), L.Cut{L.Side.view(L.Link.side(l, w)), Nil{}, room}), L.Link.slots(l))
  go.low(2n+room, [L.Job.visit{n}], L.Link.shapes(l), L.Link.slots(l), L.Cut{L.Side.view(L.Link.side(l, w)), Nil{}, room}, p, Tuple{low.side(w, l, h, e), {==}})

def cut.if(b: Bool, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +l: L.Link, +a: Be9.On(l0, l), +n: U32, +room: Nat, e: {L.Who.is_same(w, L.Who.out{}) == b : Bool}) -> W.Unless(b, CutM.low(L.Link.cut(l, w, n, room), L.Link.slots(l0))):
  match b:
    case True{}:
      Unit{}
    case False{}:
      %Be9.eq.on(l0, l, a) : CutM.low(L.Link.cut(l, w, n, room), _)
      cut.role(w, l, low.on(l0, l, a, lw), n, room, (%Equal.sym(U32, L.Link.slots(l), L.Link.slots(l0), Be9.eq.on(l0, l, a)) : So(U32.is_lt(0, _)); p), e)

def rev.low(ss: Bl.Slices(), +ts: Bl.Slices(), +s: U32, +h: So(Slices.low(ss, s)), g: So(Slices.low(ts, s))) -> So(Slices.low(List.reverse.go(&2, Ro.Slice<L.Body>, ss, ts), s)):
  match ss:
    case Nil{}:
      g
    case Con{Ro.Slice{+k, +ks, +b}, +r}:
      rev.low(r, Con{Ro.Slice{k, ks, b}, ts}, s, Be9.snd(U32.is_lt(k, s) && Keys.low(ks, s), Slices.low(r, s), h), Be9.and.of(U32.is_lt(k, s) && Keys.low(ks, s), Slices.low(ts, s), Be9.fst(U32.is_lt(k, s) && Keys.low(ks, s), Slices.low(r, s), h), g))

def with_view.has(s: L.Side, -v: L.View) -> {Be9.has(L.Side.with_view(s, v)) == L.View.has(v) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cut.has(b: Bool, +v: L.View, +rev: Bl.Slices(), +room: Nat, +s: U32, h: W.Unless(b, Cut.low(L.Cut{v, rev, room}, s))) -> W.Unless(b, get.low(L.View.has(v), s)):
  match b h:
    case True{} _:
      Unit{}
    case False{} Tuple{a, _}:
      a

def cut.says(b: Bool, +v: L.View, +rev: Bl.Slices(), +room: Nat, +s: U32, +n: U32, +p: So(U32.is_lt(0, s)), h: W.Unless(b, Cut.low(L.Cut{v, rev, room}, s))) -> W.Unless(b, K.P2(So(U32.is_lt(L.View.cell(v, n), s)), So(Slices.low(List.reverse(&2, Ro.Slice<L.Body>, rev), s)))):
  match b h:
    case True{} _:
      Unit{}
    case False{} Tuple{+a, c}:
      Tuple{cell.new(L.View.has(v), L.View.has(v), n, s, a, p), rev.low(rev, Nil{}, s, c, {==})}

def long.some(+l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +l: L.Link, +rev: List<&2, L.Put>, +v: L.View, +ss: Bl.Slices(), +room: Nat, +n: U32, f: L.Link -> L.Link, q: U32 -> Bl.Slices() -> L.Put, +a: Be9.On(l0, l), r: So(Rev(w, rev, L.Link.slots(l0))), +hc: W.Unless(L.Who.is_same(w, L.Who.out{}), Cut.low(L.Cut{v, ss, room}, L.Link.slots(l0))),
  hf: @+v: L.View -> Be9.On(L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v)), f(L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v)))), hq: @+cell: U32 -> @+ss: Bl.Slices() -> W.Unless(L.Who.is_same(w, L.Who.out{}), K.P2(So(U32.is_lt(cell, L.Link.slots(l0))), So(Slices.low(ss, L.Link.slots(l0))))) -> Unless(w, Put.low(q(cell)(ss), L.Link.slots(l0)))) ->
  K.P2(Be9.On(l0, f(L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v)))), So(Rev(w, Con{q(L.View.cell(v, n))(List.reverse(&2, Ro.Slice<L.Body>, ss)), rev}, L.Link.slots(l0)))):
  Tuple{Be9.then(l0, L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v)), f(L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v))), Be9.side(l0, l, w, L.Side.with_view(L.Link.side(l, w), v), a, (%Equal.sym(L.Dict(U32), Be9.has(L.Side.with_view(L.Link.side(l, w), v)), L.View.has(v), with_view.has(L.Link.side(l, w), v)) : Be9.Cells(Be9.bw(l0), w, _); cells(w, l0, L.View.has(v), cut.has(L.Who.is_same(w, L.Who.out{}), v, ss, room, L.Link.slots(l0), hc)))), hf(v)),
    rev.con(L.Who.is_same(w, L.Who.out{}), Put.low(q(L.View.cell(v, n))(List.reverse(&2, Ro.Slice<L.Body>, ss)), L.Link.slots(l0)), Puts.low(rev, L.Link.slots(l0)), hq(L.View.cell(v, n))(List.reverse(&2, Ro.Slice<L.Body>, ss))(cut.says(L.Who.is_same(w, L.Who.out{}), v, ss, room, L.Link.slots(l0), n, p, hc)), r)}

# a command with the blocks for a node
def long(c: Maybe<&2, L.Cut>, b: Bool, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +x: L.Line, -e: Bool, +n: U32, f: L.Link -> L.Link, q: U32 -> Bl.Slices() -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, +h: Ok(l0, w, x), hc: W.Unless(L.Who.is_same(w, L.Who.out{}), CutM.low(c, L.Link.slots(l0))),
  hf: @+v: L.View -> Be9.On(L.Link.set(L.Line.link(x), w, L.Side.with_view(L.Link.side(L.Line.link(x), w), v)), f(L.Link.set(L.Line.link(x), w, L.Side.with_view(L.Link.side(L.Line.link(x), w), v)))),
  hq: @+cell: U32 -> @+ss: Bl.Slices() -> W.Unless(L.Who.is_same(w, L.Who.out{}), K.P2(So(U32.is_lt(cell, L.Link.slots(l0))), So(Slices.low(ss, L.Link.slots(l0))))) -> Unless(w, Put.low(q(cell)(ss), L.Link.slots(l0))), hn: OkM(l0, w, none(x))) -> OkM(l0, w, L.Line.long(c, b, x, e, w, n, f, q, none)):
  match c b x h:
    case Some{L.Cut{+v, +ss, +room}} _ L.Line{+l, +rev, _, _} Tuple{+a, r}:
      long.some(l0, w, p, lw, l, rev, v, ss, room, n, f, q, a, r, hc, hf, hq)
    case None{} True{} _ _:
      hn
    case None{} False{} _ _:
      Unit{}

# What is due
# -----------

def is.new(r: L.Runs, +w: L.Who, h: So(L.Runs.is_new(r, w))) -> {L.Runs.new{w} == r : L.Runs}:
  match r:
    case L.Runs.new{+v}:
      Equal.cong(L.Who, L.Runs, z => L.Runs.new{z}, w, v, Equal.sym(L.Who, v, w, Se.who.is(v, w, h)))
    case L.Runs.at{u}:
      K.ff({L.Runs.new{w} == L.Runs.at{u} : L.Runs}, h)
    case L.Runs.stop{u}:
      K.ff({L.Runs.new{w} == L.Runs.stop{u} : L.Runs}, h)
    case L.Runs.none{}:
      K.ff({L.Runs.new{w} == L.Runs.none{} : L.Runs}, h)

def is.stop(r: L.Runs, +w: L.Who, h: So(L.Runs.is_stop(r, w))) -> {L.Runs.stop{w} == r : L.Runs}:
  match r:
    case L.Runs.stop{+v}:
      Equal.cong(L.Who, L.Runs, z => L.Runs.stop{z}, w, v, Equal.sym(L.Who, v, w, Se.who.is(v, w, h)))
    case L.Runs.at{u}:
      K.ff({L.Runs.stop{w} == L.Runs.at{u} : L.Runs}, h)
    case L.Runs.new{u}:
      K.ff({L.Runs.stop{w} == L.Runs.new{u} : L.Runs}, h)
    case L.Runs.none{}:
      K.ff({L.Runs.stop{w} == L.Runs.none{} : L.Runs}, h)

type Nw2 is Data:
  Nw2{a: Be9.Bw}

def held.know(q: Nw2) -> Data:
  match q:
    case Nw2{+a}:
      Low.of(a)

def held.goal(q: Nw2, +n: U32) -> Data:
  match q:
    case Nw2{Be9.Bw{_, _, +cs, +s}}:
      So(Tt.so(Be9.new.in(cs, n), U32.is_lt(n, s)))

def held.each(+q: Nw2, +h: held.know(q), +n: U32) -> held.goal(q, n):
  match q:
    case Nw2{Be9.Bw{+one, +two, +cs, +s}}:
      Be9.snd(low(Tr.Tree.get(~U32, two, n), s), Tt.so(Be9.new.in(cs, n), U32.is_lt(n, s)), Be9.snd(low(Tr.Tree.get(~U32, one, n), s), low(Tr.Tree.get(~U32, two, n), s) && Tt.so(Be9.new.in(cs, n), U32.is_lt(n, s)), Ev.out(j => So(Low.at(Be9.Bw{one, two, cs, s}, j)), h, n)))

def held.if(o: Bool, a: Bool, g: Bool, h: So(Tt.so(Bool.not(o), a || g)), k: So(Tt.so(a, g))) -> So(o || g):
  Tt.by(3n, [Tt.F.so{Tt.F.not{Tt.F.v{0n}}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.so{Tt.F.v{1n}, Tt.F.v{2n}}], Tt.F.or{Tt.F.v{0n}, Tt.F.v{2n}}, [o, a, g], Tuple{h, Tuple{k, Unit{}}}, Unit{}, {==})

# a call that w has is below the slots
def held(+l: L.Link, +w: L.Who, +c: U32, +h: Low(l), e: {Be9.news(L.Link.call(l, c)) == Bool.not(L.Who.is_same(w, L.Who.out{})) : Bool}) -> So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, L.Link.slots(l))):
  held.if(L.Who.is_same(w, L.Who.out{}), Be9.new.at(l, c), U32.is_lt(c, L.Link.slots(l)), (%e : So(Tt.so(_, Be9.new.at(l, c) || U32.is_lt(c, L.Link.slots(l)))); Be9.old(l, c)), Ev.out(n => So(Tt.so(Be9.new.in(L.Link.calls(l), n), U32.is_lt(n, L.Link.slots(l)))), Ev.in(~Nw2, ~held.know, ~held.goal, ~held.each, Nw2{Be9.bw(l)}, h), c))

def news.is(x: L.Call) -> {Be9.news(x) == Be9.Runs.role(L.Call.runs(x)) : Bool}:
  {==}

def new.held(+l: L.Link, +w: L.Who, +c: U32, +h: Low(l), +e: So(L.Runs.is_new(L.Call.runs(L.Link.call(l, c)), w))) -> So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, L.Link.slots(l))):
  held(l, w, c, h, (%is.new(L.Call.runs(L.Link.call(l, c)), w, e) : {Be9.Runs.role(_) == Bool.not(L.Who.is_same(w, L.Who.out{})) : Bool}; {==}))

def stop.held(+l: L.Link, +w: L.Who, +c: U32, +h: Low(l), +e: So(L.Runs.is_stop(L.Call.runs(L.Link.call(l, c)), w))) -> So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, L.Link.slots(l))):
  held(l, w, c, h, (%is.stop(L.Call.runs(L.Link.call(l, c)), w, e) : {Be9.Runs.role(_) == Bool.not(L.Who.is_same(w, L.Who.out{})) : Bool}; {==}))

def away(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> Be9.On(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      Be9.edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)), L.Call.with_away(L.Link.call(l, r), L.Marks.add(L.Call.away(L.Link.call(l, r)), c)), {==}, Be9.like.new(l, r, L.Link.call(l, r), L.Call.with_away(L.Link.call(l, r), L.Marks.add(L.Call.away(L.Link.call(l, r)), c)), Be9.away.new(L.Link.call(l, r), L.Marks.add(L.Call.away(L.Link.call(l, r)), c)), Be9.old(l, r)))
    case L.Who.out{} None{}:
      Be9.self(l)
    case L.Who.one{} _:
      Be9.self(l)
    case L.Who.two{} _:
      Be9.self(l)

# w has the call now
def begun(+l: L.Link, +w: L.Who, +c: U32, +root: Maybe<&2, U32>, +e: {L.Runs.new{w} == L.Call.runs(L.Link.call(l, c)) : L.Runs}) -> Be9.On(l, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, root, c)):
  +m = {L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})) : L.Link}
  Be9.then(l, m, L.Link.away(m, w, root, c), Be9.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w}), L.Call.with_runs(L.Link.call(l, c), L.Runs.at{w}), {==}, Be9.like.new(l, c, L.Link.call(l, c), L.Call.with_runs(L.Link.call(l, c), L.Runs.at{w}), Be9.at.new(L.Link.call(l, c), w, e), Be9.old(l, c))), away(m, w, root, c))

# The commands of a row
# ---------------------

def call.low(o: Bool, -t: Maybe<&2, U32>, +c: U32, +cell: U32, +ss: Bl.Slices(), +s: U32, h: So(o || U32.is_lt(c, s)), g: W.Unless(o, K.P2(So(U32.is_lt(cell, s)), So(Slices.low(ss, s))))) -> So(o || Put.low(L.Put.call{t, c, cell, ss}, s)):
  match o g:
    case True{} _:
      {==}
    case False{} Tuple{a, b}:
      Be9.and.of(U32.is_lt(c, s), U32.is_lt(cell, s) && Slices.low(ss, s), h, Be9.and.of(U32.is_lt(cell, s), Slices.low(ss, s), a, b))

def value.low(o: Bool, -t: U32, +cell: U32, +ss: Bl.Slices(), +s: U32, g: W.Unless(o, K.P2(So(U32.is_lt(cell, s)), So(Slices.low(ss, s))))) -> So(o || Put.low(L.Put.value{t, cell, ss}, s)):
  match o g:
    case True{} _:
      {==}
    case False{} Tuple{a, b}:
      Be9.and.of(U32.is_lt(cell, s), Slices.low(ss, s), a, b)

def or.true(o: Bool) -> So(o || True{}):
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def back(+l: L.Link, +c: U32) -> Be9.On(l, L.Link.no(L.Link.free(l, c), c)):
  Be9.then(l, L.Link.free(l, c), L.Link.no(L.Link.free(l, c), c), Be9.free(l, c), Be9.no(L.Link.free(l, c), c))

def set.call(+l: L.Link, +w: L.Who, +s: L.Side, +c: U32) -> {L.Link.call(l, c) == L.Link.call(L.Link.set(l, w, s), c) : L.Call}:
  Equal.cong(L.Dict(L.Call), L.Call, z => Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, z, c), L.Call.none()), L.Link.calls(l), L.Link.calls(L.Link.set(l, w, s)), Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.set(l, w, s)), L.Link.calls(l), At.set.calls(l, w, s)))

def submit(b: Bool, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +x: L.Line, +c: U32, +h: Ok(l0, w, x), +e: {L.Runs.is_new(L.Call.runs(L.Link.call(L.Line.link(x), c)), w) == b : Bool}) -> OkM(l0, w, L.Line.submit(b, x, w, c, L.Link.call(L.Line.link(x), c))):
  match b:
    case False{}:
      h
    case True{}:
      +a = {ok.on(l0, w, x, h) : Be9.On(l0, L.Line.link(x))}
      long(L.Link.cut(L.Line.link(x), w, L.Call.node(L.Link.call(L.Line.link(x), c)), L.Line.room(x)), L.Line.is_empty(x), l0, w, p, lw, x, True{}, L.Call.node(L.Link.call(L.Line.link(x), c)), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(L.Link.call(L.Line.link(x), c)), c),
        cell => ss => L.Put.call{L.Root.ticket(L.Call.root(L.Link.call(L.Line.link(x), c)), L.Line.link(x)), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))}, h, cut.if(L.Who.is_same(w, L.Who.out{}), l0, w, p, lw, L.Line.link(x), a, L.Call.node(L.Link.call(L.Line.link(x), c)), L.Line.room(x), {==}),
        +v => begun(L.Link.set(L.Line.link(x), w, L.Side.with_view(L.Link.side(L.Line.link(x), w), v)), w, c, L.Call.root(L.Link.call(L.Line.link(x), c)), (%set.call(L.Line.link(x), w, L.Side.with_view(L.Link.side(L.Line.link(x), w), v), c) : {L.Runs.new{w} == L.Call.runs(_) : L.Runs}; is.new(L.Call.runs(L.Link.call(L.Line.link(x), c)), w, e))),
        +cell => +ss => g => call.low(L.Who.is_same(w, L.Who.out{}), L.Root.ticket(L.Call.root(L.Link.call(L.Line.link(x), c)), L.Line.link(x)), c, cell, ss, L.Link.slots(l0), (%Be9.eq.on(l0, L.Line.link(x), a) : So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, _)); new.held(L.Line.link(x), w, c, low.on(l0, L.Line.link(x), a, lw), e)), g),
        ok.link(l0, w, x, L.Link.no(L.Link.free(L.Line.link(x), c), c), h, back(L.Line.link(x), c)))

def cancel(b: Bool, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +x: L.Line, +c: U32, +h: Ok(l0, w, x), +e: {L.Runs.is_stop(L.Call.runs(L.Link.call(L.Line.link(x), c)), w) == b : Bool}) -> OkM(l0, w, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      +a = {ok.on(l0, w, x, h) : Be9.On(l0, L.Line.link(x))}
      short(l0, w, x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, h, Be9.then(L.Line.link(x), L.Link.over(L.Line.link(x), c), L.Link.tidy(L.Link.over(L.Line.link(x), c), c), Be9.over(L.Line.link(x), c), Be9.tidy(L.Link.over(L.Line.link(x), c), c)),
        (%Be9.eq.on(l0, L.Line.link(x), a) : So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, _)); stop.held(L.Line.link(x), w, c, low.on(l0, L.Line.link(x), a, lw), e)))

def shut(+l0: L.Link, +w: L.Who, +x: L.Line, +e: Bool, +c: U32, +t: U32, +h: Ok(l0, w, x)) -> OkM(l0, w, L.Line.short(x, e, l => L.Link.close(l, c), L.Put.local{t})):
  short(l0, w, x, e, l => L.Link.close(l, c), L.Put.local{t}, h, Be9.close(L.Line.link(x), c), or.true(L.Who.is_same(w, L.Who.out{})))

def answer(b: Bool, a: L.Answer, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +x: L.Line, +e: Bool, +c: U32, +t: U32, +h: Ok(l0, w, x)) -> OkM(l0, w, L.Line.answer(b, a, x, e, w, c, t)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      shut(l0, w, x, e, c, t, h)
    case True{} L.Answer.value{+n}:
      long(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), l0, w, p, lw, x, e, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, e, l => L.Link.close(l, c), L.Put.local{t}), h,
        cut.if(L.Who.is_same(w, L.Who.out{}), l0, w, p, lw, L.Line.link(x), ok.on(l0, w, x, h), n, L.Line.room(x), {==}), +v => Be9.close(L.Link.set(L.Line.link(x), w, L.Side.with_view(L.Link.side(L.Line.link(x), w), v)), c), +cell => +ss => g => value.low(L.Who.is_same(w, L.Who.out{}), t, cell, ss, L.Link.slots(l0), g), shut(l0, w, x, e, c, t, h))

def one(d: L.What, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +x: L.Line, +c: U32, +h: Ok(l0, w, x)) -> OkM(l0, w, L.Line.one(d, w, x, c)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(L.Link.call(L.Line.link(x), c)), w), l0, w, p, lw, x, c, h, {==})
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(L.Link.call(L.Line.link(x), c)), w), l0, w, p, lw, x, c, h, {==})
    case L.What.answer{}:
      answer(L.Call.is_open(L.Link.call(L.Line.link(x), c)) && L.Who.is_same(L.Call.from(L.Link.call(L.Line.link(x), c)), w), L.Call.answer(L.Link.call(L.Line.link(x), c)), l0, w, p, lw, x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), c, L.Call.t(L.Link.call(L.Line.link(x), c)), h)

# The queues
# ----------

def OkW(+l0: L.Link, +w: L.Who, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      Ok(l0, w, x)

def OkT(+l0: L.Link, +w: L.Who, g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      Ok(l0, w, x)

def went(m: Maybe<&2, L.Line>, +l0: L.Link, +w: L.Who, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: OkM(l0, w, m), k: Ok(l0, w, x), ih: @+z: L.Line -> Ok(l0, w, z) -> OkW(l0, w, more(z))) -> OkW(l0, w, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(h)
    case None{}:
      k

def go(cs: L.Us(), +d: L.What, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +x: L.Line, +h: Ok(l0, w, x)) -> OkW(l0, w, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      went(L.Line.one(d, w, x, c), l0, w, x, Con{c, rest}, y => L.Line.go(rest, d, w, y), one(d, l0, w, p, lw, x, c, h), h, +z => k => go(rest, d, l0, w, p, lw, z, k))

def done(g: L.Went, +l0: L.Link, +w: L.Who, h: OkW(l0, w, g)) -> OkT(l0, w, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(g: L.Went, +ls: L.Us(), +d: L.What, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), h: OkW(l0, w, g)) -> OkT(l0, w, L.Went.late(g, ls, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      done(L.Line.go(List.reverse(&2, U32, ls), d, w, x), l0, w, go(List.reverse(&2, U32, ls), d, l0, w, p, lw, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(q: L.Queue, +x: L.Line, +d: L.What, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +h: Ok(l0, w, x)) -> OkT(l0, w, L.Line.queue(q, x, d, w)):
  match q:
    case L.Queue{+todo, +ls}:
      late(L.Line.go(todo, d, w, x), ls, d, l0, w, p, lw, go(todo, d, l0, w, p, lw, x, h))

def queue.if(b: Bool, +q: L.Queue, +x: L.Line, +d: L.What, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +h: Ok(l0, w, x)) -> OkT(l0, w, L.Line.queue.if(b, q, x, d, w)):
  match b:
    case True{}:
      queue(q, x, d, l0, w, p, lw, h)
    case False{}:
      h

def keep(x: L.Line, +l0: L.Link, +w: L.Who, +n: L.News, h: Ok(l0, w, x)) -> Ok(l0, w, L.Line.keep(x, w, n)):
  match x h:
    case L.Line{+l, _, _, _} Tuple{+a, r}:
      +q = {L.News.join(n, L.Side.news(L.Link.side(l, w))) : L.News}
      Tuple{Be9.then(l0, l, L.Link.set(l, w, L.Side.with_news(L.Link.side(l, w), q)), a, Be9.set(l, w, L.Side.with_news(L.Link.side(l, w), q), Be9.keep.news(L.Link.side(l, w), q))), r}

def cancels(t: L.Taken, +l0: L.Link, +w: L.Who, +a: L.Queue, +s: L.Queue, h: OkT(l0, w, t)) -> Ok(l0, w, L.Taken.cancels(t, w, a, s)):
  match t:
    case L.Taken{x, +c}:
      keep(x, l0, w, L.News{a, s, c}, h)

def answers(t: L.Taken, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +s: L.Queue, +c: L.Queue, h: OkT(l0, w, t)) -> Ok(l0, w, L.Taken.answers(t, w, s, c)):
  match t:
    case L.Taken{+x, +a}:
      cancels(L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), l0, w, a, s, queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, l0, w, p, lw, h))

def submits(t: L.Taken, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +a: L.Queue, +c: L.Queue, h: OkT(l0, w, t)) -> Ok(l0, w, L.Taken.submits(t, w, a, c)):
  match t:
    case L.Taken{+x, +s}:
      answers(L.Line.queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, w), l0, w, p, lw, s, c, queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, l0, w, p, lw, h))

def first(g: L.Went, +l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), n: L.News, h: OkW(l0, w, g)) -> Ok(l0, w, L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits(L.Line.queue(s, x, L.What.submit{}, w), l0, w, p, lw, a, c, queue(s, x, L.What.submit{}, l0, w, p, lw, h))
    case L.Went{x, Con{_, _}} +n:
      keep(x, l0, w, n, h)

def gone_too.is(l: L.Link, -ns: L.Us()) -> {Be9.bw.link(L.Link.gone_too(l, ns)) == Be9.bw.link(l) : Be9.Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user(x: L.Line, m: Maybe<&2, Ro.Say<L.Body>>, +l0: L.Link, +w: L.Who, h: Ok(l0, w, x)) -> Ok(l0, w, L.Line.user(x, m)):
  match x m h:
    case L.Line{+l, +rev, _, _} Some{+u} Tuple{+a, r}:
      Tuple{Be9.then(l0, l, L.Link.gone_too(l, L.Say.body(u)), a, Be9.like(l, L.Link.gone_too(l, L.Say.body(u)), gone_too.is(l, L.Say.body(u)))), rev.con(L.Who.is_same(w, L.Who.out{}), True{}, Puts.low(rev, L.Link.slots(l0)), or.true(L.Who.is_same(w, L.Who.out{})), r)}
    case _ None{} g:
      g

def unheard.has(s: L.Side) -> {Be9.has(L.Side.unheard(s)) == Be9.has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# LAW: all that the side hears
def line(+l0: L.Link, +w: L.Who, +p: So(U32.is_lt(0, L.Link.slots(l0))), +lw: Low(l0), +x: L.Line, +h: Ok(l0, w, x)) -> Ok(l0, w, L.Link.line(w, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, w) : L.Side}
  +m = {L.Link.set(l, w, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  first(L.Line.go(L.Side.first(s), L.What.answer{}, w, y), l0, w, p, lw, L.Side.news(s), go(L.Side.first(s), L.What.answer{}, l0, w, p, lw, y, user(L.Line.with_link(x, m), L.Side.user(s), l0, w, ok.link(l0, w, x, m, h, Be9.set(l, w, L.Side.unheard(s), unheard.has(s))))))
